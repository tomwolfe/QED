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
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Iterable

from claim_binding import (
    claims_for_source,
    discover_statements,
    load_claims,
    strip_comments as _strip_comments,
)

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)


def _default_lean_env(repo_root: Path) -> dict[str, str]:
    """Explicit LEAN_PATH for the pinned toolchain (bypasses `lake env`)."""
    parts = [str(repo_root / ".lake" / "build" / "lib" / "lean")]
    packages = repo_root / ".lake" / "packages"
    if packages.is_dir():
        for pkg in sorted(packages.iterdir()):
            cand = pkg / ".lake" / "build" / "lib" / "lean"
            if cand.is_dir():
                parts.append(str(cand))
    env = dict(os.environ)
    prev = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = os.pathsep.join(parts) + (os.pathsep + prev if prev else "")
    return env


def _default_lean_cmd() -> list[str]:
    found = shutil.which("lean")
    if found:
        return [found]
    if shutil.which("elan"):
        return ["elan", "show", "lean"]
    return ["lean"]

_FORBIDDEN_SOURCE_RE = re.compile(r"\b(?:sorry|sorryAx|admit)\b")
_SORRY_AXIOM_RE = re.compile(r"\bsorry", re.IGNORECASE)


def discover_declarations(source: str) -> list[str]:
    """Return every theorem/lemma name declared in *source*, in file order."""
    return list(discover_statements(source).keys())


def _report_regex(name: str) -> re.Pattern[str]:
    esc = re.escape(name)
    return re.compile(
        r"['\"]?" + esc + r"['\"]?\s+depends on axioms:\s*\[([^\]]*)\]"
    )


def _no_axioms_regex(name: str) -> re.Pattern[str]:
    esc = re.escape(name)
    return re.compile(r"['\"]?" + esc + r"['\"]?\s+does not depend on any axioms")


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


def _toolchain_version(repo_root: Path, lean_cmd: list[str],
                       lean_env: dict[str, str] | None = None) -> str | None:
    try:
        p = subprocess.run(
            [*lean_cmd, "--version"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=120,
            env=lean_env,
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
    expected_claims: dict[str, Any] | None = None,
    lean_env: dict[str, str] | None = None,
) -> dict[str, Any]:
    """Run the generic multi-theorem axiom audit on one Lean file.

    When ``expected_claims`` is supplied (mapping theorem name to either a
    statement-hash string or a claim dict with ``statement_hash`` and optional
    ``claim_id``), every declared theorem's normalized statement hash must
    match the registered claim, every expected claim must be present, and no
    unclaimed theorem may appear. Any mismatch fails closed as
    ``statement_drift`` / ``missing_claim`` / ``unclaimed_theorem``.

    Never raises for mathematical/compile failures; those are returned in
    the result's ``ok``/``violations`` fields. Filesystem errors propagate.
    """
    path = Path(path).resolve()
    repo_root = Path(repo_root).resolve()
    source = path.read_text(encoding="utf-8")
    statements = discover_statements(source)
    names = list(statements)
    if lean_cmd is None:
        lean_cmd = _default_lean_cmd()
        if lean_env is None:
            lean_env = _default_lean_env(repo_root)
    else:
        lean_cmd = list(lean_cmd)
    result: dict[str, Any] = {
        "file": str(path),
        "sha256": hashlib.sha256(source.encode("utf-8")).hexdigest(),
        "lean_cmd": lean_cmd,
        "toolchain": _toolchain_version(repo_root, lean_cmd, lean_env),
        "allowed_axioms": sorted(allowed),
        "declarations": names,
        "statements": statements,
        "statement_hashes": {
            n: rec["statement_hash"] for n, rec in statements.items()
        },
        "reports": {},
        "violations": [],
        "ok": False,
    }
    if expected_claims is not None:
        expected_hashes: dict[str, str] = {}
        expected_ids: dict[str, str | None] = {}
        for name, spec in expected_claims.items():
            if isinstance(spec, dict):
                expected_hashes[name] = str(spec.get("statement_hash", ""))
                cid = spec.get("claim_id")
                expected_ids[name] = str(cid) if cid is not None else None
            else:
                expected_hashes[name] = str(spec)
                expected_ids[name] = None
        result["expected_claims"] = expected_hashes
        bindings: list[dict[str, Any]] = []
        for name, want_hash in expected_hashes.items():
            actual = (
                statements[name]["statement_hash"] if name in statements else None
            )
            if name not in statements:
                result["violations"].append(f"missing_claim:{name}")
            elif actual != want_hash:
                result["violations"].append(f"statement_drift:{name}")
            bindings.append({
                "claim_id": expected_ids.get(name),
                "theorem": name,
                "expected_statement_hash": want_hash,
                "actual_statement_hash": actual,
                "statement_hash_ok": name in statements and actual == want_hash,
            })
        for name in names:
            if name not in expected_hashes:
                result["violations"].append(f"unclaimed_theorem:{name}")
        result["claim_bindings"] = bindings
    if not names:
        result["violations"].append("no_declarations")
        _maybe_write(write_json, result)
        return result
    forbidden = sorted(
        {m.group(0) for m in _FORBIDDEN_SOURCE_RE.finditer(_strip_comments(source))}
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
                env=lean_env,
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
        except OSError as exc:
            result["compile_exit_code"] = None
            result["violations"].append(f"compile_failed:oserror:{exc}")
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
    ap.add_argument("--claims-file", type=Path, default=None,
                    help="portfolio claims YAML/JSON; binds claim IDs and "
                         "statement hashes for the audited Lean file")
    ap.add_argument("--claim-id", default=None,
                    help="restrict the claims-file check to one claim ID")
    args = ap.parse_args(argv)
    expected_claims = None
    if args.claims_file is not None:
        try:
            claims = load_claims(args.claims_file)
            expected_claims = claims_for_source(
                claims, args.lean_file, args.claim_id
            )
        except Exception as exc:  # fail closed on unreadable claims
            print(f"AXIOM AUDIT FAILED: claims binding error: {exc}",
                  file=sys.stderr)
            return 1
        if not expected_claims:
            print(
                "AXIOM AUDIT FAILED: no registered claim matches "
                f"{args.lean_file} (or claim-id {args.claim_id!r})",
                file=sys.stderr,
            )
            return 1
        if args.claim_id is not None and len(expected_claims) != 1:
            print(
                "AXIOM AUDIT FAILED: claim-id did not resolve to exactly one "
                f"claim ({len(expected_claims)} matched)",
                file=sys.stderr,
            )
            return 1
    result = audit_file(
        args.lean_file,
        repo_root=args.repo_root,
        timeout=args.timeout,
        write_json=args.json_out,
        expected_claims=expected_claims,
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
