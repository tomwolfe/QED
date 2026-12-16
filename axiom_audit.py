#!/usr/bin/env python3
"""Generic fail-closed multi-theorem axiom audit for Lean 4 source files.

The audit is domain-agnostic: it discovers every top-level ``theorem`` /
``lemma`` declaration in a Lean file, appends ``#print axioms <name>`` for
each one, compiles the instrumented file with the repository's pinned Lean
toolchain, and checks every report against an allowlist.

It fails closed on:
  * source containing ``sorry``, ``admit`` or ``sorryAx``;
  * a compile error (non-zero exit or Lean ``error:`` output);
  * a missing ``#print axioms`` report for any declared theorem;
  * any theorem that depends on ``sorryAx``;
  * any theorem that depends on an axiom outside the allowlist.

The existing single-goal no-sorry gate in ``agentic_pipeline.py`` is not
modified or weakened by this module.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Iterable

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
_FORBIDDEN_SOURCE_RE = re.compile(r"\b(?:sorry|sorryAx|admit)\b")
_SORRY_AXIOM_RE = re.compile(r"\bsorry", re.IGNORECASE)


def _strip_comments(text: str) -> str:
    """Remove Lean line and block comments before declaration discovery."""
    text = re.sub(r"/-.*?-/", " ", text, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", text)


def discover_declarations(source: str) -> list[str]:
    """Return every theorem/lemma name declared in *source*, in file order."""
    names: list[str] = []
    for name in _DECL_RE.findall(_strip_comments(source)):
        if name not in names:
            names.append(name)
    return names


def _report_regex(name: str) -> re.Pattern[str]:
    esc = re.escape(name)
    return re.compile(
        r"'" + esc + r"'\s+depends on axioms:\s*\[([^\]]*)\]"
    )


def _no_axioms_regex(name: str) -> re.Pattern[str]:
    esc = re.escape(name)
    return re.compile(r"'" + esc + r"'\s+does not depend on any axioms")


def parse_axiom_reports(
    output: str, names: Iterable[str]
) -> tuple[dict[str, list[str]], list[str]]:
    """Parse ``#print axioms`` reports for every requested declaration.

    Returns ``(reports, missing)``. ``reports`` maps theorem name to the
    sorted axiom list (empty for "does not depend on any axioms").
    """
    reports: dict[str, list[str]] = {}
    missing: list[str] = []
    for name in names:
        m = _report_regex(name).search(output)
        if m is not None:
            reports[name] = sorted(
                {a.strip() for a in m.group(1).split(",") if a.strip()}
            )
            continue
        if _no_axioms_regex(name).search(output):
            reports[name] = []
            continue
        missing.append(name)
    return reports, missing


def check_reports(
    reports: dict[str, list[str]],
    names: Iterable[str],
    allowed: frozenset[str] = ALLOWED_AXIOMS,
) -> list[str]:
    """Return fail-closed violations for parsed axiom reports."""
    violations: list[str] = []
    for name in names:
        if name not in reports:
            violations.append(f"missing_report:{name}")
            continue
        axioms = reports[name]
        for ax in axioms:
            if _SORRY_AXIOM_RE.search(ax):
                violations.append(f"sorry_dependent:{name}:{ax}")
            elif ax not in allowed:
                violations.append(f"unapproved_axiom:{name}:{ax}")
    return violations


def _toolchain_version(repo_root: Path, lean_cmd: list[str]) -> str | None:
    try:
        p = subprocess.run(
            [*lean_cmd, "--version"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=120,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if p.returncode != 0:
        return None
    return (p.stdout or p.stderr).strip()


def audit_file(
    path: Path,
    *,
    repo_root: Path,
    allowed: frozenset[str] = ALLOWED_AXIOMS,
    lean_cmd: list[str] | None = None,
    timeout: int = 600,
    write_json: Path | None = None,
) -> dict[str, Any]:
    """Run the generic multi-theorem axiom audit on one Lean file.

    Never raises for mathematical/compile failures; those are returned in
    the result's ``ok``/``violations`` fields. Filesystem errors propagate.
    """
    path = Path(path)
    repo_root = Path(repo_root)
    source = path.read_text(encoding="utf-8")
    names = discover_declarations(source)
    lean_cmd = list(lean_cmd or ["lake", "env", "lean"])
    result: dict[str, Any] = {
        "file": str(path),
        "sha256": hashlib.sha256(source.encode("utf-8")).hexdigest(),
        "lean_cmd": lean_cmd,
        "toolchain": _toolchain_version(repo_root, lean_cmd),
        "allowed_axioms": sorted(allowed),
        "declarations": names,
        "reports": {},
        "violations": [],
        "ok": False,
    }
    if not names:
        result["violations"].append("no_declarations")
        _maybe_write(write_json, result)
        return result
    forbidden = sorted(
        {m.group(0) for m in _FORBIDDEN_SOURCE_RE.finditer(source)}
    )
    if forbidden:
        result["violations"].append(
            "forbidden_source_tokens:" + ",".join(forbidden)
        )
    instrumented = source + "\n" + "\n".join(
        f"#print axioms {name}" for name in names
    ) + "\n"
    fd, tmp_name = tempfile.mkstemp(
        prefix=".axiom_audit_", suffix=".lean", dir=str(path.parent)
    )
    tmp_path = Path(tmp_name)
    try:
        with open(fd, "w", encoding="utf-8") as fh:
            fh.write(instrumented)
        try:
            proc = subprocess.run(
                [*lean_cmd, str(tmp_path)],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                timeout=timeout,
            )
            output = (proc.stdout or "") + (proc.stderr or "")
            result["compile_exit_code"] = proc.returncode
            result["compile_output_tail"] = output[-4000:]
            if proc.returncode != 0:
                result["violations"].append(
                    f"compile_failed:exit_{proc.returncode}"
                )
            if re.search(r"(?m)^\s*error:", output):
                result["violations"].append("compile_error_in_output")
        except subprocess.TimeoutExpired:
            result["compile_exit_code"] = None
            result["violations"].append("compile_timeout")
            output = ""
    finally:
        try:
            tmp_path.unlink()
        except OSError:
            pass

    reports, missing = parse_axiom_reports(output, names)
    result["reports"] = reports
    result["missing_reports"] = missing
    if "compile_timeout" not in result["violations"]:
        result["violations"].extend(check_reports(reports, names, allowed))
        if "sorryAx" in output and not any(
            v.startswith("sorry_dependent:") for v in result["violations"]
        ):
            result["violations"].append("sorryAx_in_output")
    result["ok"] = not result["violations"]
    _maybe_write(write_json, result)
    return result


def _maybe_write(path: Path | None, payload: dict[str, Any]) -> None:
    if path is None:
        return
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("lean_file", type=Path)
    ap.add_argument("--repo-root", type=Path,
                    default=Path(__file__).resolve().parent)
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--timeout", type=int, default=600)
    args = ap.parse_args(argv)
    result = audit_file(
        args.lean_file,
        repo_root=args.repo_root,
        timeout=args.timeout,
        write_json=args.json_out,
    )
    print(json.dumps(result, indent=2, sort_keys=True))
    if not result["ok"]:
        print(
            "AXIOM AUDIT FAILED: " + "; ".join(result["violations"]),
            file=sys.stderr,
        )
        return 1
    print(
        f"AXIOM AUDIT OK: {len(result['declarations'])} theorem(s), "
        f"axioms within {sorted(ALLOWED_AXIOMS)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
