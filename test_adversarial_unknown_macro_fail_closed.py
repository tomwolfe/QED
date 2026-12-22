"""Real-Lean adversarial tests for unknown LaTeX macros failing closed.

The tests use only the real Lean toolchain: no monkeypatching of subprocess,
compiler, oracle, or Lean paths.  All trace and artifact outputs stay under
pytest's ``tmp_path``, and every pipeline run is bounded to five iterations.
No host checkout or gitignored cache directory is consulted.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

from agentic_pipeline import (
    LeanAgenticPipeline,
    _extract_theorem_header,
    _validate_clean_axiom_report,
)
from parser import ast_to_lean, canonical_form, parse_statement_strict

_UNKNOWN_MACRO_STATEMENTS = (
    r"\sqrt{x} = y",
    r"\pm x = y",
    r"\alpha + \beta = \gamma",
)
_FRACTION_IDENTITY = r"\frac{1}{2} = \frac{1}{2}"
_BINDING_HASH_KEYS = (
    "proof_sha256",
    "statement_hash",
    "input_ast_hash",
    "lean_elaborated_statement_hash",
)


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


def test_unknown_macros_fail_closed_in_real_lean_pipeline(
    tmp_path: Path,
) -> None:
    """Undeclared macros never parse, validate, prove, or fabricate bindings."""
    pipeline = _pipeline_for(tmp_path, "unknown_macros")
    for statement in _UNKNOWN_MACRO_STATEMENTS:
        node, free_vars, parse_error = parse_statement_strict(statement)
        assert node is None
        assert free_vars == []
        assert isinstance(parse_error, str)
        assert parse_error.strip()
        assert "unsupported LaTeX macro" in parse_error

        is_valid, validation_error = pipeline.validate_input(statement)
        assert is_valid is False
        assert isinstance(validation_error, str)
        assert validation_error.strip()

        result = pipeline.run(statement, max_iterations=5)
        assert result.get("success") is False
        assert result.get("error")
        assert not result.get("proof")
        assert not result.get("verification")
        _assert_no_sorry_in_any_lean_code(result)
        for key in _BINDING_HASH_KEYS:
            assert result.get(key) in (None, "")


def test_declared_fraction_macro_real_lean_proof_binds(
    tmp_path: Path,
) -> None:
    """The declared ``\\frac`` macro still proves and binds in real Lean."""
    pipeline = _pipeline_for(tmp_path, "fraction_identity")
    result = pipeline.run(_FRACTION_IDENTITY, max_iterations=5)

    assert result.get("success") is True, result.get("error")
    _assert_no_sorry_in_any_lean_code(result)

    lean_code = result.get("lean_code")
    assert isinstance(lean_code, str)
    assert lean_code.strip()
    assert result.get("proof_sha256") == _sha256(lean_code)

    node, free_vars, parse_error = parse_statement_strict(
        _FRACTION_IDENTITY
    )
    assert parse_error is None
    assert node is not None
    assert free_vars == []
    canonical = ast_to_lean(node)
    assert isinstance(canonical, str)
    assert canonical
    assert result.get("free_vars") == free_vars
    assert result.get("statement_canonical") == canonical
    assert result.get("statement_hash") == _sha256(canonical)
    assert result.get("input_ast_hash") == _sha256(canonical_form(node))

    header, header_error = _extract_theorem_header(lean_code)
    assert header_error == ""
    assert header is not None
    assert result.get("binders") == header["binders"]
    assert result.get("generated_statement") == header["statement"]

    elaborated = result.get("lean_elaborated_statement")
    assert isinstance(elaborated, str)
    assert elaborated.strip()
    assert result.get("lean_elaborated_statement_hash") == _sha256(
        elaborated
    )

    report_ok, report_reason = _validate_clean_axiom_report(
        result.get("axiom_report")
    )
    assert report_ok, report_reason

    canonical_ast = canonical_form(node)
    assert canonical.count("1 / 2") == 2
    assert canonical_ast.count("1 / 2") == 2
    for text in (canonical, canonical_ast, header["statement"], elaborated):
        assert "1 / 2" in text
        assert "\\frac" not in text
        assert "frac" not in text
    assert "\\frac" not in lean_code
    assert "frac" not in lean_code
