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


def test_admit_injection_fails_closed(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "theorem admitted : 1 = 1 := by admit\n",
    )
    assert result["ok"] is False
    assert any(
        v.startswith("forbidden_source_tokens") and "admit" in v
        for v in result["violations"]
    ), result["violations"]


def test_statement_drift_fails_closed(tmp_path: Path) -> None:
    from claim_binding import statement_hash

    # The claim was registered for `1 = 1`; the file now proves `2 = 2`
    # under the same theorem name. Even though the proof is real and
    # sorry-free, accepting it for the old claim would be unsound.
    registered = statement_hash("theorem drift_t : 1 = 1")
    result = audit_file(
        _write(tmp_path, "theorem drift_t : 2 = 2 := rfl\n"),
        repo_root=QED_ROOT,
        timeout=180,
        expected_claims={"drift_t": registered},
    )
    assert result["ok"] is False
    assert "statement_drift:drift_t" in result["violations"]
    assert result["claim_bindings"][0]["statement_hash_ok"] is False


def _write(tmp_path: Path, source: str) -> Path:
    target = tmp_path / "Drift.lean"
    target.write_text(source, encoding="utf-8")
    return target


def test_matching_statement_hash_and_claim_id_are_recorded(tmp_path: Path) -> None:
    from claim_binding import statement_hash

    source = "theorem bound_t : 1 = 1 := rfl\n"
    digest = statement_hash("theorem bound_t : 1 = 1")
    target = tmp_path / "Bound.lean"
    target.write_text(source, encoding="utf-8")
    result = audit_file(
        target,
        repo_root=QED_ROOT,
        timeout=180,
        expected_claims={
            "bound_t": {"claim_id": "QED-BOUND", "statement_hash": digest}
        },
    )
    assert result["ok"] is True, result["violations"]
    assert result["claim_bindings"] == [{
        "claim_id": "QED-BOUND",
        "theorem": "bound_t",
        "expected_statement_hash": digest,
        "actual_statement_hash": digest,
        "statement_hash_ok": True,
    }]


def test_missing_or_unclaimed_theorem_fails_closed(tmp_path: Path) -> None:
    from claim_binding import statement_hash

    target = tmp_path / "Two.lean"
    target.write_text(
        "theorem a : 1 = 1 := rfl\n"
        "theorem b : 1 = 1 := rfl\n",
        encoding="utf-8",
    )
    result = audit_file(
        target,
        repo_root=QED_ROOT,
        timeout=180,
        expected_claims={
            "a": statement_hash("theorem a : 1 = 1"),
            "missing": statement_hash("theorem missing : 1 = 1"),
        },
    )
    assert result["ok"] is False
    assert "missing_claim:missing" in result["violations"]
    assert "unclaimed_theorem:b" in result["violations"]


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


# ---------------------------------------------------------------------------
# claim_binding.py behavioral coverage tests (mutation hardening).
# ---------------------------------------------------------------------------

def test_claim_binding_strip_comments_preserves_line_count() -> None:
    from claim_binding import strip_comments
    src = "line1\n/- block\nstill block -/\nline4 -- tail\nline5\n"
    out = strip_comments(src)
    assert out.count("\n") == src.count("\n")
    assert "block" not in out and "tail" not in out
    assert out.splitlines()[0] == "line1"
    assert out.splitlines()[3] == "line4 "


def test_claim_binding_namespace_map_handles_nested_and_end_names() -> None:
    from claim_binding import _namespace_map
    src = (
        "theorem top : 1 = 1 := by rfl\n"       # line 0: ()
        "namespace A.B\n"                          # line 1: ()
        "theorem t : 1 = 1 := by rfl\n"          # line 2: (A,B)
        "end B\n"                                  # line 3: (A,B)
        "theorem u : 1 = 1 := by rfl\n"          # line 4: (A,)
        "end A.B\n"                                # line 5: (A,) -- name not in stack; no-op
        "theorem mid : 1 = 1 := by rfl\n"        # line 6: (A,)
        "end A\n"                                  # line 7: (A,)
        "theorem after : 1 = 1 := by rfl\n"      # line 8: ()
    )
    stacks = _namespace_map(src)
    assert stacks[0] == ()
    assert stacks[2] == ("A", "B")
    assert stacks[4] == ("A",)
    assert stacks[6] == ("A",)
    assert stacks[8] == ()
    full = (
        "namespace A.B\n"
        "theorem t : 1 = 1 := by rfl\n"
        "end A.B\n"
        "theorem out : 1 = 1 := by rfl\n"
    )
    assert _namespace_map(full)[3] == ()


def test_claim_binding_discover_statements_line_numbers_and_raw_qualified_name() -> None:
    from claim_binding import discover_statements, statement_hashes
    src = (
        "\n"
        "namespace A\n"
        "theorem A.t : 1 = 1 := by rfl\n"
        "theorem u : 2 = 2 := by rfl\n"
        "end A\n"
        "theorem no_proof : 3 = 3\n"
        "theorem next : 4 = 4 := by rfl\n"
    )
    found = discover_statements(src)
    assert found["A.t"]["line"] == 3
    assert found["A.t"]["name"] == "A.t"
    assert found["A.u"]["line"] == 4
    assert found["no_proof"]["line"] == 6
    assert found["next"]["line"] == 7
    assert statement_hashes(src) == {
        n: rec["statement_hash"] for n, rec in found.items()
    }


def test_claim_binding_load_claims_json_and_yaml_and_errors(tmp_path) -> None:
    import json
    from claim_binding import load_claims
    jp = tmp_path / "claims.json"
    jp.write_text(json.dumps({"claims": [{"claim_id": "C1", "theorem": "t"}]}))
    assert load_claims(jp) == [{"claim_id": "C1", "theorem": "t"}]
    yp = tmp_path / "claims.yaml"
    yp.write_text("claims:\n  - claim_id: C2\n    theorem: u\n")
    assert load_claims(yp) == [{"claim_id": "C2", "theorem": "u"}]
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps({"claims": "not-a-list"}))
    import pytest as _pytest
    with _pytest.raises(ValueError):
        load_claims(bad)


def test_claim_binding_claims_for_source_filtering_paths_and_errors(tmp_path, monkeypatch) -> None:
    from claim_binding import claims_for_source
    lean = tmp_path / "Export.lean"
    lean.write_text("theorem t : 1 = 1 := by rfl\n")
    target = str(lean)
    base = tmp_path / "sub"
    base.mkdir()
    claims = [
        {"claim_id": "C1", "theorem": "t", "source": target},
        {"claim_id": "C2", "theorem": "u", "source": "elsewhere/Export.lean"},
        {"claim_id": "C3", "theorem": "v"},  # missing source ignored
        {"claim_id": "C1", "theorem": "dup", "source": target},
    ]
    selected = claims_for_source(claims, lean, claim_id="C1")
    assert set(selected) == {"t", "dup"}
    assert selected["t"]["claim_id"] == "C1"

    # Relative path resolved against cwd.
    monkeypatch.chdir(tmp_path)
    rel = claims_for_source(
        [{"claim_id": "R", "theorem": "rel", "source": "Export.lean"}],
        lean,
    )
    assert set(rel) == {"rel"}

    # Suffix match for workspace-rooted source path in clean-room checkout.
    suffix = claims_for_source(
        [{"claim_id": "S", "theorem": "suffix", "source": "QED/Export.lean"}],
        lean,
    )
    assert set(suffix) == {"suffix"}

    # Non-matching source is ignored; missing theorem on a matching claim fails closed.
    assert claims_for_source(
        [{"claim_id": "N", "theorem": "n", "source": "QED/Other.lean"}],
        lean,
    ) == {}
    import pytest as _pytest
    with _pytest.raises(ValueError):
        claims_for_source(
            [{"claim_id": "M", "source": "QED/Export.lean"}], lean)
