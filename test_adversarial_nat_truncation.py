"""Real-Lean adversarial tests for Nat truncation in the QED pipeline.

These tests run the real Lean toolchain (no monkeypatching of subprocess,
compiler, oracle, or Lean paths) and keep trace/artifact files under
pytest's ``tmp_path``.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

from agentic_pipeline import (
    LeanAgenticPipeline,
    _extract_theorem_header,
    _validate_clean_axiom_report,
)
from parser import canonical_form, parse_statement_strict


def _run_pipeline(tmp_path: Path, expression: str) -> dict:
    """Run the real pipeline with bounded iterations and tmp_path outputs."""
    pipeline = LeanAgenticPipeline(
        use_mathlib=True,
        trace_path=str(tmp_path / "t.json"),
        artifact_path=str(tmp_path / "out.lean"),
    )
    return pipeline.run(expression, max_iterations=5)


def _assert_successful_real_proof(tmp_path: Path, input_text: str) -> dict:
    """Run the real pipeline and assert every required proof binding holds."""
    result = _run_pipeline(tmp_path, input_text)

    assert result["success"] is True
    lean_code = result["lean_code"]
    assert isinstance(lean_code, str)
    assert "sorry" not in lean_code
    assert "sorryAx" not in lean_code

    node, _free_vars, parse_error = parse_statement_strict(input_text)
    assert parse_error is None
    assert node is not None
    expected_input_ast_hash = hashlib.sha256(
        canonical_form(node).encode("utf-8")
    ).hexdigest()
    assert result["input_ast_hash"] == expected_input_ast_hash

    assert result["statement_hash"] == hashlib.sha256(
        result["statement_canonical"].encode("utf-8")
    ).hexdigest()
    assert result["proof_sha256"] == hashlib.sha256(
        lean_code.encode("utf-8")
    ).hexdigest()

    header, header_error = _extract_theorem_header(lean_code)
    assert header_error == ""
    assert header is not None
    assert result["binders"] == header["binders"]
    assert isinstance(result["positivity_assumptions"], list)

    elaborated = result["lean_elaborated_statement"]
    assert isinstance(elaborated, str)
    assert elaborated
    assert result["lean_elaborated_statement_hash"] == hashlib.sha256(
        elaborated.encode("utf-8")
    ).hexdigest()

    report_ok, report_reason = _validate_clean_axiom_report(
        result["axiom_report"]
    )
    assert report_ok, report_reason

    return result


def test_signed_negative_literal_proves_at_signed_type(tmp_path: Path) -> None:
    """``-1 + 1 = 0`` must be proved as the exact signed claim, not as Nat."""
    result = _assert_successful_real_proof(tmp_path, "-1 + 1 = 0")
    assert result["inferred_type"] in ("Int", "Rat", "Real")
    assert result["inferred_type"] != "Nat"


def test_truncating_nat_division_claim_fails_closed(tmp_path: Path) -> None:
    """``2 * (1 / 2) < 1`` is true only under truncated Nat division.

    The exact rational reading is false (1 < 1), so the pipeline must not
    report success on a truncated Nat reading.
    """
    result = _run_pipeline(tmp_path, "2 * (1 / 2) < 1")
    assert result["success"] is False
    assert "sorry" not in (result.get("lean_code") or "")
