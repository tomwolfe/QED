"""Isolated Lean compiler and process invocation layer for QED."""
from __future__ import annotations

import hashlib
import os
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from lean_audit import _output_line_for_match, _validate_clean_axiom_report

_ANSI_ESCAPE_RE = re.compile(
    r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07]*(?:\x07|\x1b\\)|[@-Z\\-_])"
)


class LeanInvocationMixin:
    def _find_lean(self) -> Optional[str]:
        """Find lean executable in PATH."""
        env = os.environ.copy()
        env["PATH"] = str(Path.home() / ".elan" / "bin") + ":" + env.get("PATH", "")
        
        try:
            result = subprocess.run(
                ["which", "lean"],
                capture_output=True,
                text=True,
                env=env,
                timeout=5
            )
            if result.returncode == 0:
                lean_path = result.stdout.strip()
                # Verify lean is actually usable (not just a stub that downloads)
                # Check if toolchain directory exists
                toolchain_dir = Path.home() / ".elan" / "toolchains"
                if toolchain_dir.exists():
                    # Check if there's at least one toolchain installed
                    toolchains = [d for d in toolchain_dir.iterdir() if d.is_dir() and not d.name.endswith('.lock')]
                    if toolchains:
                        return lean_path
                return None
        except Exception:
            pass
        return None

    def _find_lake_root(self) -> Optional[Path]:
        """Walk up from CWD to find a directory containing lakefile.lean."""
        d = Path.cwd()
        while d != d.parent:
            if (d / "lakefile.lean").exists():
                return d
            d = d.parent
        if (d / "lakefile.lean").exists():
            return d
        return None

    def _build_lake_env_lean_cmd(self) -> Optional[List[str]]:
        """If a Lake root is detected, return the command prefix for
        invoking Lean directly (bypassing ``lake env``).

        NOTE: ``lake env`` SIGTRAP-crashes under some Lake/Lean version
        combinations even though the toolchain's ``lean`` is healthy, so
        we invoke the elan-shimmed ``lean`` directly (it resolves the
        pinned toolchain via the lake root's ``lean-toolchain`` file) and
        supply ``LEAN_PATH`` explicitly via :meth:`_compile_env`.
        """
        if self._lake_root is None:
            return None
        elan_bin = str(Path.home() / ".elan" / "bin")
        lean_bin = os.path.join(elan_bin, "lean")
        if not os.path.isfile(lean_bin):
            return None
        return [lean_bin]

    def _compile_env(self) -> dict:
        """Environment for Lean invocations: explicit LEAN_PATH over the
        Lake root's olean roots (project + all dependency packages)."""
        env = os.environ.copy()
        if self._lake_root is not None:
            parts = [str(self._lake_root / ".lake" / "build" / "lib" / "lean")]
            pkgs = self._lake_root / ".lake" / "packages"
            if pkgs.is_dir():
                for pkg in sorted(pkgs.iterdir()):
                    cand = pkg / ".lake" / "build" / "lib" / "lean"
                    if cand.is_dir():
                        parts.append(str(cand))
            prev = env.get("LEAN_PATH", "")
            env["LEAN_PATH"] = os.pathsep.join(parts) + (os.pathsep + prev if prev else "")
        return env

    def _compile_lean_cmd(self, lean_file: str) -> List[str]:
        """Return the full command list to compile *lean_file*.

        When a Lake root with ``lakefile.lean`` is detected, invoke the
        elan-shimmed ``lean`` directly (bypassing crash-prone ``lake env``)
        with ``LEAN_PATH`` from :meth:`_compile_env`.  Otherwise fall back
        to the bare ``lean`` executable.
        """
        if self._lake_env_lean is not None:
            return self._lake_env_lean + [lean_file]
        return [self.lean_path or 'lean', lean_file]

    def _check_mathlib_available(self) -> bool:
        """Check if Mathlib is available in the Lean environment."""
        if type(self)._mathlib_probe_cache is not None:
            cached = type(self)._mathlib_probe_cache
            return bool(cached.get("available", 0))
        if not self.lean_path:
            type(self)._mathlib_probe_cache = {"available": 0}
            return False
        
        env = os.environ.copy()
        env["PATH"] = str(Path.home() / ".elan" / "bin") + ":" + env.get("PATH", "")
        
        try:
            # Create a temporary file to test Mathlib import
            import tempfile
            with tempfile.NamedTemporaryFile(mode='w', suffix='.lean', delete=False) as f:
                f.write("import Mathlib.Tactic\n")
                temp_path = f.name
            
            # Prefer `lake env lean` when a lakefile is present, so Mathlib
            # imports resolve through the hermetic Lake build graph.
            compile_cmd = self._compile_lean_cmd(temp_path)
            
            try:
                env = self._compile_env()
                result = subprocess.run(
                    compile_cmd,
                    capture_output=True,
                    text=True,
                    timeout=60,
                    env=env
                )
                available = result.returncode == 0
                type(self)._mathlib_probe_cache = {"available": available}
                return available
            except Exception:
                type(self)._mathlib_probe_cache = {"available": 0}
                return False
            finally:
                try:
                    os.unlink(temp_path)
                except Exception:
                    pass
        except Exception:
            type(self)._mathlib_probe_cache = {"available": 0}
            return False

    def _lean_elaborated_statement_oracle(
        self, temp_path: str, target: str
    ) -> Tuple[bool, str, Optional[Dict[str, str]]]:
        """Ask Lean to elaborate the theorem statement via ``#check @target``.

        Fail-closed: returns ``(False, reason, None)`` on a non-zero exit,
        timeout/exception, missing target line, empty statement, or ambiguous
        multiple target lines.  On success returns the normalized elaborated
        statement and its SHA-256 hash.
        """
        oracle_path = temp_path + ".oracle.lean"
        try:
            with open(temp_path, 'r') as f:
                original_content = f.read()
            oracle_code = (
                original_content.rstrip()
                + "\n\n#check @"
                + target
                + "\n"
            )
            with open(oracle_path, 'w') as f:
                f.write(oracle_code)

            result = subprocess.run(
                self._compile_lean_cmd(oracle_path),
                capture_output=True,
                text=True,
                timeout=self.lean_compile_timeout,
                env=self._compile_env(),
            )
            if result.returncode != 0:
                return False, (
                    "Lean-elaborated statement oracle failed (fail-closed): "
                    f"oracle check did not compile (exit {result.returncode})"
                ), None
            output = (result.stdout or "") + "\n" + (result.stderr or "")
            output = _ANSI_ESCAPE_RE.sub("", output)
            target_pattern = re.compile(
                r"^\s*(?:info:\s*)?"
                + re.escape(target)
                + r"\s*:\s*(.+?)\s*$"
            )
            matches = [
                match.group(1)
                for line in output.splitlines()
                for match in [target_pattern.match(line)]
                if match is not None
            ]
            if not matches:
                return False, (
                    "Lean-elaborated statement oracle failed (fail-closed): "
                    f"no #check line for target '{target}' was produced"
                ), None
            if len(matches) > 1:
                return False, (
                    "Lean-elaborated statement oracle failed (fail-closed): "
                    f"ambiguous multiple #check lines for target '{target}'"
                ), None
            normalized = " ".join(matches[0].split())
            if not normalized:
                return False, (
                    "Lean-elaborated statement oracle failed (fail-closed): "
                    f"empty elaborated statement for target '{target}'"
                ), None
            return True, "", {
                "statement": normalized,
                "statement_hash": hashlib.sha256(
                    normalized.encode("utf-8")
                ).hexdigest(),
            }
        except subprocess.TimeoutExpired:
            return False, (
                "Lean-elaborated statement oracle failed (fail-closed): "
                "oracle check timed out"
            ), None
        except Exception as e:
            return False, (
                "Lean-elaborated statement oracle failed (fail-closed): "
                f"{e}"
            ), None
        finally:
            try:
                os.unlink(oracle_path)
            except Exception:
                pass

    def _verified_axiom_report(
        self, temp_path: str
    ) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        """Fail-closed axiom-report check returning the parsed report dict."""
        verify_path = temp_path + ".verify.lean"
        self._last_axiom_report = None
        try:
            with open(temp_path, 'r') as f:
                original_content = f.read()

            names = self._declared_theorem_names(original_content)
            if not names:
                return False, (
                    "Axiom verification failed (fail-closed): the file "
                    "declares no theorem, so no axiom set could be checked"
                ), None
            target = (
                self.GOAL_THEOREM_NAME
                if self.GOAL_THEOREM_NAME in names
                else names[0]
            )

            verify_code = original_content + f"\n#print axioms {target}\n"
            with open(verify_path, 'w') as f:
                f.write(verify_code)

            result = subprocess.run(
                self._compile_lean_cmd(verify_path),
                capture_output=True,
                text=True,
                timeout=self.lean_compile_timeout,
                env=self._compile_env()
            )
            output = result.stdout + result.stderr
            if result.returncode != 0:
                return False, (
                    "Axiom verification failed (fail-closed): the axioms "
                    f"check did not compile (exit {result.returncode})"
                ), None

            depends = re.search(
                r"'%s' depends on axioms:\s*\[([^\]]*)\]" % re.escape(target),
                output,
            )
            if depends:
                raw_line = _output_line_for_match(
                    output, depends.start(), depends.end())
                raw_axioms = depends.group(1).strip()
                if not raw_axioms:
                    return False, "malformed axioms report (empty dependency list)", None
                axioms = [
                    a.strip() for a in raw_axioms.split(',') if a.strip()
                ]
                if not axioms:
                    return False, "malformed axioms report (empty dependency list)", None
                report = {
                    "target": target,
                    "axioms": axioms,
                    "clean": True,
                    "raw_line": raw_line,
                }
                ok, reason = _validate_clean_axiom_report(report)
                if not ok:
                    return False, reason, None
                if self.check_for_sorry('', output)[0]:
                    return False, "#print axioms shows sorry", None
                self._last_axiom_report = report
                return True, "", report

            no_dep = re.search(
                r"'%s' does not depend on any axioms" % re.escape(target),
                output,
            )
            if no_dep:
                raw_line = _output_line_for_match(
                    output, no_dep.start(), no_dep.end())
                report = {
                    "target": target,
                    "axioms": [],
                    "clean": True,
                    "raw_line": raw_line,
                }
                ok, reason = _validate_clean_axiom_report(report)
                if not ok:
                    return False, reason, None
                if self.check_for_sorry('', output)[0]:
                    return False, "#print axioms shows sorry", None
                self._last_axiom_report = report
                return True, "", report

            return False, (
                "Axiom verification failed (fail-closed): no axioms report "
                f"for '{target}' was produced"
            ), None
        except Exception as e:
            return False, f"Axiom verification failed (fail-closed): {e}", None
        finally:
            try:
                os.unlink(verify_path)
            except Exception:
                pass

    def _verify_no_sorry_axioms(self, temp_path: str) -> Tuple[bool, str]:
        """Compatibility 2-tuple wrapper; stores report on self."""
        ok, reason, report = self._verified_axiom_report(temp_path)
        self._last_axiom_report = report if ok else None
        return ok, reason

    def _source_on_disk_is_clean(self, temp_path: str) -> Tuple[bool, str]:
        """Re-read the compiled file and confirm it still has no sorry.

        The in-memory string that was handed to the compiler is not proof of
        what is on disk. The file is the artefact a reviewer will re-check
        and re-compile, so the gate has to be evaluated on the file itself.

        Returns ``(is_clean, reason)`` -- ``is_clean`` is True only when the
        bytes on disk were read AND contain no sorry, matching the convention
        of :meth:`_verify_no_sorry_axioms`.  Fails closed: a file that cannot
        be read is not a file that has been shown to be sorry-free.
        """
        try:
            with open(temp_path, 'r') as f:
                disk_source = f.read()
        except Exception as e:
            return False, (
                f"Post-compilation source re-read failed (fail-closed): {e}"
            )
        has_sorry, reason = self.check_for_sorry(disk_source, '')
        return (not has_sorry), reason
