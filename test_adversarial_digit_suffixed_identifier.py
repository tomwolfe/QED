"""Real-Lean adversarial tests for digit-suffixed identifiers in QED.

The tests use only the real Lean toolchain: no monkeypatching of subprocess,
compiler, oracle, or Lean paths.  All trace and artifact outputs stay under
pytest's ``tmp_path``, and every raw pipeline run is bounded to five
iterations.  No host checkout or gitignored cache directory is consulted.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

from agentic_pipeline import (
    LeanAgenticPipeline,
    _extract_theorem_header,
    _validate_clean_axiom_report,
    build_statement_binding,
)
from parser import (
    ODE,
    ast_to_latex,
    ast_to_lean,
    canonical_form,
    extract_free_variables,
    ode_to_lean_consequence,
    parse_ode,
    parse_statement_strict,
)

_A1_EQ = "A_1 + A_2 = A_3"
_Q10_EQ = "Q10 = Q10"
_Q10_ODE = "dQ10/dt = -k * Q10"


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _pipeline_for(tmp_path: Path, name: str) -> LeanAgenticPipeline:
    return LeanAgenticPipeline(
        use_mathlib=True,
        trace_path=str(tmp_path / f"{name}_traces.json"),
        artifact_path=str(tmp_path / f"{name}_output.lean"),
    )


def _iter_lean_codes(value: object):
    """Yield every ``lean_code`` string returned anywhere in a result."""
    if isinstance(value, dict):
        for key, item in value.items():
            if key == "lean_code" and isinstance(item, str):
                yield item
            else:
                yield from _iter_lean_codes(item)
    elif isinstance(value, list):
        for item in value:
            yield from _iter_lean_codes(item)


def _assert_no_sorry_in_any_lean_code(result: dict) -> None:
    for lean_code in _iter_lean_codes(result):
        assert "sorry" not in lean_code
        assert "sorryAx" not in lean_code


def _assert_ast_bindings(
    expression: str,
    expected_free_vars: list[str],
    forbidden_free_vars: tuple[str, ...] = (),
) -> dict:
    """Check parsed identifiers, canonical rendering, and pure AST binding."""
    node, free_vars, parse_error = parse_statement_strict(expression)
    assert parse_error is None
    assert node is not None
    assert free_vars == expected_free_vars
    for forbidden in forbidden_free_vars:
        assert forbidden not in free_vars

    canonical = ast_to_lean(node)
    if isinstance(node, ODE):
        assert canonical is None
        canonical_ast = canonical_form(node)
        assert canonical_ast
        assert canonical_ast != "<none>"
        expected_ast_hash = _sha256(canonical_ast)
        latex = ast_to_latex(node)
        assert latex
        consequence = ode_to_lean_consequence(node)
        assert consequence is not None
        assert "Q10" in consequence["goal"]
        assert "k" in consequence["goal"]
        assert "dQ10/dt" not in consequence["goal"]
        return {
            "node": node,
            "free_vars": free_vars,
            "canonical": latex,
            "canonical_ast": canonical_ast,
            "input_ast_hash": expected_ast_hash,
            "consequence": consequence,
        }

    assert canonical is not None
    canonical_ast = canonical_form(node)
    assert canonical_ast
    assert canonical_ast != "<none>"
    expected_ast_hash = _sha256(canonical_ast)

    params = " ".join(f"({var} : ℝ)" for var in free_vars)
    pure_lean_code = (
        f"theorem qed_goal {params} : {canonical} := by\n"
        "  rfl\n"
    )
    binding = build_statement_binding(
        expression,
        node,
        pure_lean_code,
        "Real",
        free_vars,
        [],
    )
    assert binding["free_vars"] == expected_free_vars
    assert binding["statement_canonical"] == canonical
    assert binding["input_ast_hash"] == expected_ast_hash
    assert binding["input_ast_hash"] == _sha256(canonical_form(node))
    assert binding["statement_hash"] == _sha256(canonical)
    assert binding["proof_sha256"] == _sha256(pure_lean_code)

    return {
        "node": node,
        "free_vars": free_vars,
        "canonical": canonical,
        "canonical_ast": canonical_ast,
        "input_ast_hash": expected_ast_hash,
    }


def test_digit_suffixed_identifiers_parse_and_canonicalize() -> None:
    """Digits in identifier tails are part of the name, never split off."""
    a1 = _assert_ast_bindings(
        _A1_EQ,
        ["A_1", "A_2", "A_3"],
        forbidden_free_vars=("A", "_1", "_2", "_3", "1", "2", "3"),
    )
    assert a1["canonical"] == "(A_1 + A_2) = A_3"
    assert a1["canonical_ast"] == "((A_1 + A_2)=A_3)"
    for name in ("A_1", "A_2", "A_3"):
        assert name in a1["canonical"]
    assert "A * _1" not in a1["canonical"]
    assert "A * _1" not in a1["canonical_ast"]

    q10 = _assert_ast_bindings(
        _Q10_EQ,
        ["Q10"],
        forbidden_free_vars=("Q", "10", "Q1", "0"),
    )
    assert q10["canonical"] == "Q10 = Q10"
    assert q10["canonical_ast"] == "(Q10=Q10)"
    assert "Q * 10" not in q10["canonical"]
    assert "Q * 10" not in q10["canonical_ast"]

    ode_info = _assert_ast_bindings(
        _Q10_ODE,
        ["Q10", "k"],
        forbidden_free_vars=("Q", "10", "Q1", "dQ10", "dt", "d"),
    )
    ode_node = ode_info["node"]
    assert isinstance(ode_node, ODE)
    assert ode_node.var == "Q10"
    assert extract_free_variables(ode_node.rhs) == ["Q10", "k"]
    assert ode_info["canonical"].startswith("dQ10/dt = ")
    assert ode_info["canonical_ast"].startswith("dQ10/dt=")
    assert "Q10" in ode_info["canonical"]
    assert "k" in ode_info["canonical"]

    parsed_ode, ode_free_vars = parse_ode(_Q10_ODE)
    assert isinstance(parsed_ode, ODE)
    assert parsed_ode.var == "Q10"
    assert sorted(ode_free_vars or []) == ["Q10", "k"]


def test_real_lean_q10_identity_proves_and_binds(tmp_path: Path) -> None:
    """The real Lean pipeline proves ``Q10 = Q10`` with intact Q10 binding."""
    pipeline = _pipeline_for(tmp_path, "q10_identity")
    result = pipeline.run(_Q10_EQ, max_iterations=5)

    assert result["success"] is True, result.get("error")
    _assert_no_sorry_in_any_lean_code(result)

    lean_code = result["lean_code"]
    assert isinstance(lean_code, str)
    assert lean_code

    node, free_vars, parse_error = parse_statement_strict(_Q10_EQ)
    assert parse_error is None
    assert node is not None
    assert free_vars == ["Q10"]
    assert result["free_vars"] == ["Q10"]
    assert result["input_ast_hash"] == _sha256(canonical_form(node))

    statement_canonical = result["statement_canonical"]
    assert isinstance(statement_canonical, str)
    assert statement_canonical == ast_to_lean(node) == "Q10 = Q10"
    assert result["statement_hash"] == _sha256(statement_canonical)
    assert result["proof_sha256"] == _sha256(lean_code)

    header, header_error = _extract_theorem_header(lean_code)
    assert header_error == ""
    assert header is not None
    assert result["binders"] == header["binders"]
    assert "Q10" in result["binders"]
    assert "Q10" in header["binders"]

    elaborated = result["lean_elaborated_statement"]
    assert isinstance(elaborated, str)
    assert elaborated
    assert result["lean_elaborated_statement_hash"] == _sha256(elaborated)

    report_ok, report_reason = _validate_clean_axiom_report(
        result["axiom_report"]
    )
    assert report_ok, report_reason


def test_real_lean_unprovable_a1_equation_fails_closed(tmp_path: Path) -> None:
    """The unprovable ``A_1 + A_2 = A_3`` fails closed without sorry."""
    pipeline = _pipeline_for(tmp_path, "a1_unprovable")
    result = pipeline.run(_A1_EQ, max_iterations=5)

    assert result.get("success") is not True
    assert isinstance(result.get("lean_code"), str)
    _assert_no_sorry_in_any_lean_code(result)

    ast_info = _assert_ast_bindings(
        _A1_EQ,
        ["A_1", "A_2", "A_3"],
        forbidden_free_vars=("A", "_1", "_2", "_3", "1", "2", "3"),
    )
    node = ast_info["node"]
    free_vars = ast_info["free_vars"]
    canonical = ast_info["canonical"]
    assert canonical == "(A_1 + A_2) = A_3"
    assert ast_info["canonical_ast"] == "((A_1 + A_2)=A_3)"

    lean_code = result["lean_code"]
    assert lean_code
    header, header_error = _extract_theorem_header(lean_code)
    assert header_error == ""
    assert header is not None

    binding = build_statement_binding(
        _A1_EQ,
        node,
        lean_code,
        "Nat",
        free_vars,
        [],
    )
    assert binding["free_vars"] == ["A_1", "A_2", "A_3"]
    assert binding["statement_canonical"] == canonical
    assert binding["generated_statement"] == header["statement"]
    assert binding["input_ast_hash"] == _sha256(canonical_form(node))
    assert binding["statement_hash"] == _sha256(canonical)
    assert binding["proof_sha256"] == _sha256(lean_code)
    assert binding["binders"] == header["binders"]
    for name in ("A_1", "A_2", "A_3"):
        assert name in binding["binders"]
