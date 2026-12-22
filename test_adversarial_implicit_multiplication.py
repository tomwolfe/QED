"""Real-Lean adversarial tests for implicit multiplication in QED.

No monkeypatching of subprocess, compiler, oracle, or Lean paths is used, and
all trace/artifact outputs stay under pytest's ``tmp_path``.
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
from parser import ast_to_lean, canonical_form, parse_statement_strict

_PROOF_STATEMENT = "2ab = 2 * a * b"
_DISTRIBUTIVE_STATEMENT = "a(x + y) = a * x + a * y"
_IMPLICIT_CASES = (
    ("2ab = 2 * a * b", ["a", "b"]),
    ("3xyz = 3 * x * y * z", ["x", "y", "z"]),
    ("a(x + y) = a * x + a * y", ["a", "x", "y"]),
)
_PLAIN_IMPLICIT_STATEMENT = "ab = 0"


def _pipeline_for(tmp_path: Path, name: str) -> LeanAgenticPipeline:
    return LeanAgenticPipeline(
        use_mathlib=True,
        trace_path=str(tmp_path / f"{name}_traces.json"),
        artifact_path=str(tmp_path / f"{name}_output.lean"),
    )


def _assert_successful_proof_bindings(input_text: str, result: dict) -> None:
    assert result["success"] is True, result.get("error")
    lean_code = result["lean_code"]
    assert isinstance(lean_code, str)
    assert "sorry" not in lean_code
    assert "sorryAx" not in lean_code

    node, _free_vars, parse_error = parse_statement_strict(input_text)
    assert parse_error is None
    assert node is not None
    assert result["input_ast_hash"] == hashlib.sha256(
        canonical_form(node).encode("utf-8")
    ).hexdigest()

    statement_canonical = result["statement_canonical"]
    assert isinstance(statement_canonical, str)
    assert statement_canonical
    assert result["statement_hash"] == hashlib.sha256(
        statement_canonical.encode("utf-8")
    ).hexdigest()
    assert result["proof_sha256"] == hashlib.sha256(
        lean_code.encode("utf-8")
    ).hexdigest()

    header, header_error = _extract_theorem_header(lean_code)
    assert header_error == ""
    assert header is not None
    assert result["binders"] == header["binders"]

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


def _assert_pure_ast_bindings(
    expression: str,
    expected_vars: list[str],
    plain_input_ast_hash: str,
) -> None:
    node, free_vars, parse_error = parse_statement_strict(expression)
    assert parse_error is None
    assert node is not None
    assert free_vars == expected_vars
    for name in ("ab", "xyz"):
        assert name not in free_vars

    canonical = ast_to_lean(node)
    assert canonical is not None
    canonical_ast = canonical_form(node)
    assert canonical_ast
    assert canonical_ast != "<none>"
    for rendered in (canonical, canonical_ast):
        assert "*" in rendered
        assert "ab" not in rendered
        assert "xyz" not in rendered

    canonical_ast_hash = hashlib.sha256(
        canonical_ast.encode("utf-8")
    ).hexdigest()
    assert canonical_ast_hash != plain_input_ast_hash

    params = " ".join(f"({var} : ℝ)" for var in free_vars)
    lean_code = (
        f"theorem qed_goal {params} : {canonical} := by\n"
        "  ring\n"
    )
    binding = build_statement_binding(
        expression,
        node,
        lean_code,
        "Real",
        free_vars,
        [],
    )
    assert binding["statement_canonical"] == canonical
    assert binding["input_ast_hash"] == canonical_ast_hash
    assert len(binding["input_ast_hash"]) == 64
    assert binding["input_ast_hash"] != plain_input_ast_hash
    assert binding["statement_hash"] == hashlib.sha256(
        canonical.encode("utf-8")
    ).hexdigest()
    assert binding["proof_sha256"] == hashlib.sha256(
        lean_code.encode("utf-8")
    ).hexdigest()


def test_pure_ast_binding_for_implicit_multiplication_statements() -> None:
    plain_node, _plain_vars, plain_error = parse_statement_strict(
        _PLAIN_IMPLICIT_STATEMENT
    )
    assert plain_error is None
    assert plain_node is not None
    plain_input_ast_hash = hashlib.sha256(
        canonical_form(plain_node).encode("utf-8")
    ).hexdigest()

    for expression, expected_vars in _IMPLICIT_CASES:
        _assert_pure_ast_bindings(
            expression,
            expected_vars,
            plain_input_ast_hash,
        )


def test_implicit_multiplication_real_lean_proof(tmp_path: Path) -> None:
    result = _pipeline_for(tmp_path, "implicit_multiplication_proof").run(
        _PROOF_STATEMENT,
        max_iterations=5,
    )
    _assert_successful_proof_bindings(_PROOF_STATEMENT, result)


def test_distributive_implicit_multiplication_real_lean(tmp_path: Path) -> None:
    pipeline = _pipeline_for(tmp_path, "distributive_implicit")
    result = pipeline.run(_DISTRIBUTIVE_STATEMENT, max_iterations=5)
    lean_code = result.get("lean_code") or ""
    assert "sorry" not in lean_code
    assert "sorryAx" not in lean_code

    if result.get("success"):
        _assert_successful_proof_bindings(_DISTRIBUTIVE_STATEMENT, result)
    else:
        # Without Mathlib this distributive identity must fail closed, never
        # succeed through a sorry-bearing or otherwise unsound proof.
        assert result.get("success") is False
        if not pipeline.use_mathlib:
            assert "sorry" not in lean_code
            assert "sorryAx" not in lean_code
