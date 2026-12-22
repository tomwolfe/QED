"""Real-Lean adversarial tests for deterministic binder order in QED.

Mathlib availability is detected only through ``pipeline.use_mathlib``.  No
host checkout, gitignored cache, or monkeypatch is consulted, and all
trace/artifact outputs stay under pytest's ``tmp_path``.
"""

from __future__ import annotations

import hashlib
import re
from pathlib import Path

from agentic_pipeline import (
    LeanAgenticPipeline,
    _extract_theorem_header,
    _validate_clean_axiom_report,
    build_statement_binding,
)
from parser import canonical_form, parse_statement_strict

_ORDERED_AB = "a + b = b + a"
_ORDERED_BA = "b + a = a + b"


def _pipeline_for(tmp_path: Path, name: str) -> LeanAgenticPipeline:
    return LeanAgenticPipeline(
        use_mathlib=True,
        trace_path=str(tmp_path / f"{name}_traces.json"),
        artifact_path=str(tmp_path / f"{name}_output.lean"),
    )


def _assert_sorted_ab_binders(binders: str) -> None:
    assert binders
    a_pos = re.search(r"\ba\b", binders)
    b_pos = re.search(r"\bb\b", binders)
    assert a_pos is not None and b_pos is not None, binders
    assert a_pos.start() < b_pos.start(), binders


def _assert_bound_success(input_text: str, result: dict) -> None:
    assert result["success"] is True, result.get("error")
    lean_code = result["lean_code"]
    assert isinstance(lean_code, str)
    assert lean_code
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
    _assert_sorted_ab_binders(result["binders"])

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


def test_binder_order_is_deterministic_and_sorted(tmp_path: Path) -> None:
    """Equivalent additions keep sorted binders but distinct input hashes."""
    pipeline = _pipeline_for(tmp_path, "binder_order")
    bindings_by_expression: dict[str, dict] = {}
    canonical_asts: dict[str, str] = {}

    for expression in (_ORDERED_AB, _ORDERED_BA):
        node, free_vars, parse_error = parse_statement_strict(expression)
        assert parse_error is None
        assert node is not None
        assert free_vars == ["a", "b"]

        lean_code_first = pipeline.generate_lean_code(expression)
        lean_code_second = pipeline.generate_lean_code(expression)
        assert lean_code_first == lean_code_second
        assert lean_code_first

        header, header_error = _extract_theorem_header(lean_code_first)
        assert header_error == ""
        assert header is not None
        _assert_sorted_ab_binders(header["binders"])

        inferred_type = pipeline._get_var_type(free_vars, expression)
        binding_first = build_statement_binding(
            expression,
            node,
            lean_code_first,
            inferred_type,
            free_vars,
            [],
        )
        binding_second = build_statement_binding(
            expression,
            node,
            lean_code_first,
            inferred_type,
            free_vars,
            [],
        )
        assert binding_first == binding_second

        binders = binding_first["binders"]
        assert binders == header["binders"]
        _assert_sorted_ab_binders(binders)

        statement_canonical = binding_first["statement_canonical"]
        assert isinstance(statement_canonical, str)
        assert statement_canonical
        assert binding_first["statement_hash"]
        assert binding_first["proof_sha256"]
        assert binding_first["statement_hash"] == hashlib.sha256(
            statement_canonical.encode("utf-8")
        ).hexdigest()
        assert binding_first["proof_sha256"] == hashlib.sha256(
            lean_code_first.encode("utf-8")
        ).hexdigest()

        canonical_ast = canonical_form(node)
        canonical_asts[expression] = canonical_ast
        assert binding_first["input_ast_hash"] == hashlib.sha256(
            canonical_ast.encode("utf-8")
        ).hexdigest()

        assert isinstance(binding_first["positivity_assumptions"], list)
        assert binding_first["positivity_assumptions"] == []
        bindings_by_expression[expression] = binding_first

    ab_binding = bindings_by_expression[_ORDERED_AB]
    ba_binding = bindings_by_expression[_ORDERED_BA]
    assert canonical_asts[_ORDERED_AB] != canonical_asts[_ORDERED_BA]
    assert ab_binding["statement_canonical"] != ba_binding["statement_canonical"]
    assert ab_binding["input_ast_hash"] != ba_binding["input_ast_hash"]


def test_real_lean_addition_commutativity_binding(tmp_path: Path) -> None:
    """The real Lean pipeline binds every field or fails closed without sorry."""
    pipeline = _pipeline_for(tmp_path, "addition_commutativity")
    result = pipeline.run(_ORDERED_AB, max_iterations=5)
    lean_code = result.get("lean_code") or ""

    assert "sorry" not in lean_code
    assert "sorryAx" not in lean_code

    if pipeline.use_mathlib:
        assert result.get("success") is True, result.get("error")

    if result.get("success"):
        _assert_bound_success(_ORDERED_AB, result)
    else:
        assert result.get("success") is False
