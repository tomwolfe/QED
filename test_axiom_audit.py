"""Fail-closed tests for the generic multi-theorem axiom audit."""
from __future__ import annotations

import sys
from pathlib import Path

from axiom_audit import (
    ALLOWED_AXIOMS,
    audit_file,
    check_reports,
    parse_axiom_reports,
)

QED_ROOT = Path(__file__).resolve().parent


def _audit(tmp_path: Path, source: str):
    target = tmp_path / "Sample.lean"
    target.write_text(source, encoding="utf-8")
    return audit_file(target, repo_root=QED_ROOT, timeout=180)


def test_clean_multi_theorem_file(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "theorem clean_a : 1 = 1 := rfl\n"
        "theorem clean_b (n : Nat) : n + 0 = n := rfl\n",
    )
    assert result["ok"] is True, result["violations"]
    assert result["declarations"] == ["clean_a", "clean_b"]
    assert set(result["reports"]) == {"clean_a", "clean_b"}
    for axioms in result["reports"].values():
        assert set(axioms) <= ALLOWED_AXIOMS


def test_file_with_one_sorry_theorem_fails_closed(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "theorem clean_a : 1 = 1 := rfl\n"
        "theorem sorry_t : 1 = 1 := by sorry\n",
    )
    assert result["ok"] is False
    assert any(
        v.startswith(("forbidden_source_tokens", "sorry_dependent"))
        for v in result["violations"]
    ), result["violations"]


def test_missing_axiom_report_fails_closed() -> None:
    output = "'a' depends on axioms: [propext]\n"
    reports, missing = parse_axiom_reports(output, ["a", "b"])
    assert reports == {"a": ["propext"]}
    assert missing == ["b"]
    violations = check_reports({"a": ["propext"]}, ["a", "b"])
    assert "missing_report:b" in violations


def test_missing_report_from_compiler_fails_closed(tmp_path: Path) -> None:
    fake_lean = tmp_path / "fake_lean.py"
    fake_lean.write_text(
        "import sys\n"
        "if '--version' in sys.argv:\n"
        "    print('Lean (fake)')\n"
        "    raise SystemExit(0)\n"
        "print(\"'a' does not depend on any axioms\")\n",
        encoding="utf-8",
    )
    target = tmp_path / "Missing.lean"
    target.write_text(
        "theorem a : 1 = 1 := rfl\n"
        "theorem b : 1 = 1 := rfl\n",
        encoding="utf-8",
    )
    result = audit_file(
        target,
        repo_root=QED_ROOT,
        lean_cmd=[sys.executable, str(fake_lean)],
        timeout=60,
    )
    assert result["ok"] is False
    assert result["declarations"] == ["a", "b"]
    assert "b" in result["missing_reports"]
    assert "missing_report:b" in result["violations"]


def test_unapproved_axiom_fails_closed(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "axiom evil : False\n"
        "theorem uses_evil : False := evil\n",
    )
    assert result["ok"] is False
    assert any(
        v == "unapproved_axiom:uses_evil:evil" for v in result["violations"]
    ), result["violations"]


def test_non_compiling_file_fails_closed(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "theorem broken : 1 = := by rfl\n",
    )
    assert result["ok"] is False
    assert any(
        v.startswith(("compile_failed", "compile_error_in_output"))
        for v in result["violations"]
    ), result["violations"]


def test_artifact_guard_covers_export_and_audit_files(tmp_path: Path) -> None:
    from artifact_guard import ADDITIONAL_ARTIFACT_NAMES, preserved_artifact

    export = tmp_path / "AureliusExport.lean"
    audit = tmp_path / "aurelius_export_axioms.json"
    export.write_text("ORIGINAL\n", encoding="utf-8")
    audit.write_text("{\"ok\": true}\n", encoding="utf-8")
    with preserved_artifact(tmp_path):
        export.write_text("DIRTIED\n", encoding="utf-8")
        audit.write_text("{\"ok\": false}\n", encoding="utf-8")
    assert export.read_text(encoding="utf-8") == "ORIGINAL\n"
    assert audit.read_text(encoding="utf-8") == "{\"ok\": true}\n"
    assert {"AureliusExport.lean", "aurelius_export_axioms.json"} <= set(
        ADDITIONAL_ARTIFACT_NAMES)
