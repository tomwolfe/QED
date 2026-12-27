"""Focused tests for derivative_ode consequence semantics in the pipeline."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

from agentic_pipeline import (
    ALLOWED_AXIOMS,
    LeanAgenticPipeline,
    _verify_statement_binding,
    build_statement_binding,
)
from parser import canonical_form, parse_statement_strict


def _parse(expression: str):
    node, free_vars, error = parse_statement_strict(expression)
    assert error is None, f"unexpected parse error for {expression!r}: {error}"
    assert node is not None
    return node, free_vars


def test_ast_to_lean_ode_is_none() -> None:
    from parser import ODE, ast_to_lean

    node, _free_vars = _parse("dA_1/dt = -k * A_1")
    assert isinstance(node, ODE)
    assert ast_to_lean(node) is None


def test_identical_hypothesis_and_goal_is_rejected() -> None:
    expression = "dA_1/dt = -k * A_1"
    node, free_vars = _parse(expression)
    goal = "deriv A_1 t = ((-k) * (A_1 t))"

    non_ode_node, non_ode_vars = _parse("0 = 0")
    non_ode_code = "theorem qed_goal (h : 0 = 0) : 0 = 0 := by\n  exact h\n"
    with pytest.raises(ValueError, match="hypothesis"):
        build_statement_binding(
            "0 = 0", non_ode_node, non_ode_code, "Nat", non_ode_vars, [],
        )
    ok, reason = _verify_statement_binding(non_ode_node, "Nat", non_ode_code)
    assert ok is False
    assert "hypothesis" in reason.lower()

    ode_code = (
        "theorem qed_goal (A_1 : ℝ → ℝ) (k : ℝ) (t : ℝ) "
        f"(hODE : {goal}) : {goal} := by\n  exact hODE\n"
    )
    with pytest.raises(ValueError, match="hypothesis"):
        build_statement_binding(
            expression, node, ode_code, "Real", free_vars, [],
        )
    ok, reason = _verify_statement_binding(node, "Real", ode_code)
    assert ok is False
    assert "hypothesis" in reason.lower()


def test_real_lean_derivative_ode_consequence_proof(tmp_path: Path) -> None:
    expression = "dA_1/dt = -k * A_1"
    trace_path = tmp_path / "traces.json"
    artifact_path = tmp_path / "output.lean"
    pipeline = LeanAgenticPipeline(
        use_mathlib=True,
        trace_path=str(trace_path),
        artifact_path=str(artifact_path),
    )

    if pipeline.use_mathlib is True:
        result = pipeline.run(expression)

        assert result["success"] is True, result.get("error")
        assert result["tactic"] in ("exact hODE.deriv", "simpa using hODE.deriv")

        goal = "deriv A_1 t = ((-k) * (A_1 t))"
        hypothesis = "HasDerivAt A_1 ((-k) * (A_1 t)) t"
        binders = (
            "(A_1 : ℝ → ℝ) (k : ℝ) (t : ℝ) (hODE : "
            + hypothesis + ")"
        )
        lean_code = result["lean_code"]

        assert f": {goal} := by" in lean_code
        assert f"(hODE : {hypothesis})" in lean_code
        assert "dA_1/dt" not in lean_code
        assert "dA_1 / dt" not in lean_code
        assert "sorry" not in lean_code
        assert "sorryAx" not in lean_code
        assert "admit" not in lean_code
        assert "axiom" not in lean_code

        report = result["axiom_report"]
        assert report["clean"] is True
        assert report["target"] == "qed_goal"
        assert set(report["axioms"]) <= ALLOWED_AXIOMS

        node, free_vars = _parse(expression)
        assert result["statement_canonical"] == goal
        assert result["statement_hash"] == hashlib.sha256(
            goal.encode("utf-8")
        ).hexdigest()
        assert result["hypotheses"] == [hypothesis]
        assert result["binders"] == binders
        assert result["positivity_assumptions"] == []
        assert result["denominator_assumptions"] == []
        assert result["proof_sha256"] == hashlib.sha256(
            lean_code.encode("utf-8")
        ).hexdigest()
        assert result["input_ast_hash"] == hashlib.sha256(
            canonical_form(node).encode("utf-8")
        ).hexdigest()
        assert result["lean_elaborated_statement_hash"] == hashlib.sha256(
            result["lean_elaborated_statement"].encode("utf-8")
        ).hexdigest()

        assert artifact_path.read_text(encoding="utf-8") == lean_code
        trace = json.loads(trace_path.read_text(encoding="utf-8"))
        for field in (
            "hypotheses",
            "binders",
            "positivity_assumptions",
            "lean_elaborated_statement_hash",
            "proof_sha256",
            "axiom_report",
            "input_ast_hash",
        ):
            assert trace[field] == result[field]
    else:
        result = pipeline.run(expression)
        assert result["success"] is False
        lean_code = result.get("lean_code") or ""
        assert "sorry" not in lean_code
        assert "sorryAx" not in lean_code
        assert "admit" not in lean_code
        assert "axiom" not in lean_code
