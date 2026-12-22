"""Real-Lean adversarial tests for symbolic denominators in the QED pipeline.

Availability is detected only through ``LeanAgenticPipeline.use_mathlib``.
No host checkout, gitignored Lake cache, or monkeypatch is consulted, and all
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
from parser import ast_to_lean, canonical_form, parse_statement_strict

_SYMBOLIC_IDENTITY = "(x + 1) / y = x / y + 1 / y"
_OPEN_EQUATION = "x / y = z"
_POSITIVE_Y_RE = re.compile(
    r"(?:0\s*<\s*y(?![A-Za-z0-9_'.])|(?<![A-Za-z0-9_'.])y\s*>\s*0\b)"
)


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


def test_pure_ast_binding_for_symbolic_denominator_statements() -> None:
    """The AST statement binding is pure and does not depend on Mathlib."""
    for expression in (_SYMBOLIC_IDENTITY, _OPEN_EQUATION):
        node, free_vars, parse_error = parse_statement_strict(expression)
        assert parse_error is None
        assert node is not None

        canonical = ast_to_lean(node)
        assert canonical is not None
        canonical_ast = canonical_form(node)
        assert canonical_ast
        assert canonical_ast != "<none>"
        expected_input_ast_hash = hashlib.sha256(
            canonical_ast.encode("utf-8")
        ).hexdigest()

        # This test never invokes Lean; a well-formed header exercises the
        # pure statement/proof binding path regardless of Mathlib availability.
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
        assert binding["input_ast_hash"] == expected_input_ast_hash
        assert binding["input_ast_hash"]
        assert len(binding["input_ast_hash"]) == 64
        assert binding["statement_hash"] == hashlib.sha256(
            canonical.encode("utf-8")
        ).hexdigest()
        assert binding["proof_sha256"] == hashlib.sha256(
            lean_code.encode("utf-8")
        ).hexdigest()


def test_symbolic_denominator_real_lean_identity(tmp_path: Path) -> None:
    """A true symbolic-denominator identity proves or fails closed on Lean."""
    probe = LeanAgenticPipeline(
        use_mathlib=True,
        trace_path=str(tmp_path / "probe_traces.json"),
        artifact_path=str(tmp_path / "probe_output.lean"),
    )

    if probe.use_mathlib:
        result = probe.run(_SYMBOLIC_IDENTITY, max_iterations=5)
        _assert_successful_proof_bindings(_SYMBOLIC_IDENTITY, result)

        positivity_assumptions = result["positivity_assumptions"]
        assert isinstance(positivity_assumptions, list)
        assert positivity_assumptions
        assert all(
            assumption in result["binders"]
            for assumption in positivity_assumptions
        )
        y_positivity = [
            assumption
            for assumption in positivity_assumptions
            if _POSITIVE_Y_RE.search(assumption)
        ]
        assert y_positivity, positivity_assumptions
        assert _POSITIVE_Y_RE.search(result["binders"])
    else:
        result = probe.run(_SYMBOLIC_IDENTITY, max_iterations=5)
        assert result["success"] is False
        lean_code = result.get("lean_code") or ""
        assert "sorry" not in lean_code
        assert "sorryAx" not in lean_code


def test_open_symbolic_denominator_equation_never_succeeds(
    tmp_path: Path,
) -> None:
    """The unprovable open equation ``x / y = z`` must fail closed."""
    pipeline = _pipeline_for(tmp_path, "open_equation")
    result = pipeline.run(_OPEN_EQUATION, max_iterations=5)
    lean_code = result.get("lean_code") or ""

    assert "sorry" not in lean_code
    assert "sorryAx" not in lean_code
    assert result.get("success") is False
    assert not (
        result.get("success") is True
        and "sorry" not in lean_code
        and "sorryAx" not in lean_code
    )
