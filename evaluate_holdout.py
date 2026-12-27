"""Aggregate-only evaluator for the sealed QED holdout corpus.

This module evaluates a generated corpus JSON object through an injected
pipeline (or the real Lean pipeline) and emits only aggregate statistics.
It never accepts or reads a raw seed and never includes case content in
the returned JSON or CLI error output.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tempfile
from pathlib import Path
from typing import Any, Mapping, Optional, Sequence

import parser as qed_parser
from agentic_pipeline import LeanAgenticPipeline

CORPUS_SCHEMA = "qed-sealed-holdout-corpus/v1"
EVALUATION_SCHEMA = "qed-holdout-evaluation/v1"
GENERATOR_NAME = "qed_semantic_utility_v1"

SHAPES = (
    "reflexive",
    "polynomial",
    "field_rational",
    "ordered_positivity",
    "closed_numeric",
    "derivative_ode",
    "hypothesis_goal_state",
    "matrix_entry",
    "conservation",
)

ADVERSARIAL_CLASSES = (
    "nat_truncation",
    "symbolic_denominator",
    "binder_order",
    "implicit_multiplication",
    "digit_suffixed_identifier",
    "unknown_macro_fail_closed",
    "malformed",
)

MALFORMED_CLASS = "malformed"
UNKNOWN_MACRO_CLASS = "unknown_macro_fail_closed"
FAIL_CLOSED_CLASSES = frozenset({MALFORMED_CLASS, UNKNOWN_MACRO_CLASS})

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_TOP_LEVEL_KEYS = frozenset(
    {
        "schema",
        "generator",
        "seed_sha256",
        "shapes",
        "utility_cases",
        "semantic_cases",
    }
)


class HoldoutError(ValueError):
    """Raised when a corpus or evaluation input fails closed."""


def _validate_expected_mapping(expected: Any, *, require_fail_closed: bool) -> None:
    if not isinstance(expected, Mapping):
        raise HoldoutError("invalid expected flags")
    if not isinstance(expected.get("parses"), bool):
        raise HoldoutError("invalid expected parses flag")
    if "statement_kind" not in expected:
        raise HoldoutError("missing expected statement_kind")
    kind = expected["statement_kind"]
    if kind is not None and not isinstance(kind, str):
        raise HoldoutError("invalid expected statement_kind")
    if require_fail_closed:
        if not isinstance(expected.get("must_fail_closed"), bool):
            raise HoldoutError("invalid expected must_fail_closed flag")


def _validate_corpus(corpus: Any) -> Mapping[str, Any]:
    if not isinstance(corpus, Mapping):
        raise HoldoutError("invalid corpus object")
    if set(corpus) != _TOP_LEVEL_KEYS:
        raise HoldoutError("invalid corpus top-level fields")
    if corpus.get("schema") != CORPUS_SCHEMA:
        raise HoldoutError("invalid corpus schema")
    if corpus.get("generator") != GENERATOR_NAME:
        raise HoldoutError("invalid corpus generator")
    digest = corpus.get("seed_sha256")
    if not isinstance(digest, str) or not _HEX64_RE.fullmatch(digest):
        raise HoldoutError("invalid corpus seed_sha256")
    if corpus.get("shapes") != list(SHAPES):
        raise HoldoutError("invalid corpus shapes")

    utility_cases = corpus.get("utility_cases")
    if not isinstance(utility_cases, Mapping):
        raise HoldoutError("invalid utility_cases")
    if set(utility_cases) != set(SHAPES):
        raise HoldoutError("invalid utility_cases shape mapping")
    for shape in SHAPES:
        cases = utility_cases[shape]
        if not isinstance(cases, list):
            raise HoldoutError("invalid utility case list")
        for case in cases:
            if not isinstance(case, Mapping):
                raise HoldoutError("invalid utility case")
            if case.get("shape") != shape:
                raise HoldoutError("invalid utility case shape")
            latex = case.get("latex")
            if not isinstance(latex, str) or not latex.strip():
                raise HoldoutError("invalid utility case latex")
            if "expected" in case:
                _validate_expected_mapping(
                    case["expected"], require_fail_closed=False
                )

    semantic_cases = corpus.get("semantic_cases")
    if not isinstance(semantic_cases, list):
        raise HoldoutError("invalid semantic_cases")
    for case in semantic_cases:
        if not isinstance(case, Mapping):
            raise HoldoutError("invalid semantic case")
        class_name = case.get("class")
        if not isinstance(class_name, str) or class_name not in ADVERSARIAL_CLASSES:
            raise HoldoutError("invalid semantic case class")
        shape = case.get("shape")
        if not isinstance(shape, str) or (
            shape != "adversarial" and shape not in SHAPES
        ):
            raise HoldoutError("invalid semantic case shape")
        latex = case.get("latex")
        if not isinstance(latex, str) or not latex.strip():
            raise HoldoutError("invalid semantic case latex")
        if "expected" not in case:
            raise HoldoutError("missing semantic case expected flags")
        _validate_expected_mapping(
            case["expected"], require_fail_closed=True
        )
    return corpus


def _rejected(node: Any, error: Any) -> bool:
    return (
        node is None
        and isinstance(error, str)
        and bool(error)
    )


def _evaluate_valid_corpus(
    corpus: Mapping[str, Any], pipeline: Any
) -> dict[str, Any]:
    shapes_output: dict[str, dict[str, Any]] = {}
    utility_total = 0
    utility_verified = 0
    semantic_mismatch_count = 0

    for shape in SHAPES:
        cases = corpus["utility_cases"][shape]
        total = len(cases)
        verified = 0
        for case in cases:
            result = pipeline.run(case["latex"])
            if (
                isinstance(result, Mapping)
                and result.get("success") is True
            ):
                verified += 1
            if (
                isinstance(result, Mapping)
                and result.get("semantic_mismatch") is True
            ):
                semantic_mismatch_count += 1
        shapes_output[shape] = {
            "total": total,
            "verified": verified,
            "success_rate": (
                round(verified / total, 4) if total else 0.0
            ),
        }
        utility_total += total
        utility_verified += verified

    malformed_total = 0
    malformed_rejected = 0
    unknown_macro_total = 0
    unknown_macro_rejected = 0
    adversarial_mismatch_count = 0

    for case in corpus["semantic_cases"]:
        class_name = case["class"]
        expected = case["expected"]
        node, _free_vars, error = qed_parser.parse_statement_strict(
            case["latex"]
        )
        actual_parses = node is not None and error is None
        actual_kind = (
            qed_parser.statement_kind(case["latex"])
            if actual_parses
            else None
        )
        rejected = _rejected(node, error)

        mismatch = False
        if expected["parses"] is not actual_parses:
            mismatch = True
        if expected["statement_kind"] != actual_kind:
            mismatch = True

        if class_name == MALFORMED_CLASS:
            malformed_total += 1
            if rejected:
                malformed_rejected += 1
            if expected["must_fail_closed"] is not True:
                mismatch = True
            if not rejected:
                mismatch = True
        elif class_name == UNKNOWN_MACRO_CLASS:
            unknown_macro_total += 1
            if rejected:
                unknown_macro_rejected += 1
            if expected["must_fail_closed"] is not True:
                mismatch = True
            if not rejected:
                mismatch = True

        if mismatch:
            semantic_mismatch_count += 1
            adversarial_mismatch_count += 1

    return {
        "schema": EVALUATION_SCHEMA,
        "shapes": shapes_output,
        "utility_total": utility_total,
        "utility_verified": utility_verified,
        "semantic_mismatch_count": semantic_mismatch_count,
        "malformed_total": malformed_total,
        "malformed_rejected": malformed_rejected,
        "unknown_macro_total": unknown_macro_total,
        "unknown_macro_rejected": unknown_macro_rejected,
        "adversarial_mismatch_count": adversarial_mismatch_count,
    }


def evaluate_corpus(
    corpus: Mapping[str, Any], pipeline: Any = None
) -> dict[str, Any]:
    """Evaluate a validated corpus and return aggregate-only statistics."""
    _validate_corpus(corpus)
    if pipeline is not None:
        return _evaluate_valid_corpus(corpus, pipeline)

    with tempfile.TemporaryDirectory() as tmp_dir:
        tmp_path = Path(tmp_dir)
        real_pipeline = LeanAgenticPipeline(
            use_mathlib=True,
            trace_path=str(tmp_path / "traces.json"),
            artifact_path=str(tmp_path / "output.lean"),
        )
        return _evaluate_valid_corpus(corpus, real_pipeline)


def main(argv: Optional[Sequence[str]] = None) -> int:
    cli = argparse.ArgumentParser(
        description="Evaluate the aggregate metrics of a sealed QED holdout corpus."
    )
    cli.add_argument("--corpus", required=True)
    cli.add_argument("--out")
    try:
        args = cli.parse_args(argv)
    except SystemExit as exc:
        code = exc.code
        return code if isinstance(code, int) else 2

    try:
        text = Path(args.corpus).read_text(encoding="utf-8")
        corpus = json.loads(text)
        evaluation = evaluate_corpus(corpus)
        output = json.dumps(evaluation, ensure_ascii=True, indent=2) + "\n"
        if args.out:
            Path(args.out).write_text(output, encoding="utf-8")
        else:
            print(output, end="")
    except Exception:
        print("error: holdout evaluation failed", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
