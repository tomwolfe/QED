"""Deterministic generator for the sealed QED holdout corpus.

The raw seed is supplied out-of-band through ``--seed-file``.  It is never
written to the corpus, stdout, stderr, or any error message; only its
SHA-256 commitment appears in the generated JSON.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import json
import re
import string
import sys
from pathlib import Path
from typing import Any, Mapping, Optional, Sequence

import parser

CORPUS_SCHEMA = "qed-sealed-holdout-corpus/v1"
COMMITMENT_SCHEMA = "qed-sealed-holdout-seed-hashes/v1"
REQUIRED_MODEL = "opencode-go/deepseek-v4.1-flash"
DEFAULT_GENERATOR = "qed_semantic_utility_v1"
GENERATOR_MODULE = "sealed_holdout_generator.py"
DEFAULT_COMMITMENT_PATH = Path(__file__).resolve().parent / "HOLDOUT_SEED_HASHES.json"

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

FAIL_CLOSED_ADVERSARIAL_CLASSES = frozenset(
    {"unknown_macro_fail_closed", "malformed"}
)
UTILITY_PARAMETER_VARIANTS = 10
UTILITY_CASES_PER_SHAPE_FLOOR = 30
ADVERSARIAL_CASES_PER_CLASS_FLOOR = 10
_VARIANT_MODULUS = 100

_ALLOWED_ENTRY_KEYS = frozenset(
    {"generator", "generator_module", "purpose", "seed_sha256"}
)
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_FORMATTER = string.Formatter()


class HoldoutError(ValueError):
    """Raised when any sealed-holdout invariant fails closed."""


def _require_shape(shape: str) -> str:
    if shape not in SHAPES:
        raise HoldoutError(f"unknown shape: {shape!r}")
    return shape


def _require_class(class_name: str) -> str:
    if class_name not in ADVERSARIAL_CLASSES:
        raise HoldoutError(f"unknown adversarial class: {class_name!r}")
    return class_name


def _validate_entry(
    entry: Any,
    *,
    index: int,
    seen_generators: set[str],
    requested_generator: str,
) -> dict[str, Any]:
    if not isinstance(entry, dict):
        raise HoldoutError(f"malformed seed entry at index {index}")
    unknown_keys = set(entry) - _ALLOWED_ENTRY_KEYS
    if unknown_keys:
        raise HoldoutError(
            f"unknown seed entry field(s) at index {index}: "
            f"{sorted(unknown_keys)!r}"
        )
    generator = entry.get("generator")
    if not isinstance(generator, str) or not generator.strip():
        raise HoldoutError(f"missing generator at seed entry {index}")
    if generator != DEFAULT_GENERATOR:
        raise HoldoutError(f"unknown generator entry: {generator!r}")
    if generator in seen_generators:
        raise HoldoutError(f"duplicate generator entry: {generator!r}")
    seen_generators.add(generator)
    if generator != requested_generator:
        raise HoldoutError(f"unknown generator entry: {generator!r}")

    digest = entry.get("seed_sha256")
    if not isinstance(digest, str) or not _HEX64_RE.fullmatch(digest):
        raise HoldoutError(
            f"seed_sha256 must be exactly 64 lowercase hex characters "
            f"at index {index}"
        )
    if "generator_module" in entry:
        module = entry["generator_module"]
        if not isinstance(module, str) or module != GENERATOR_MODULE:
            raise HoldoutError(
                f"unexpected generator_module at seed entry {index}"
            )
    if "purpose" in entry:
        purpose = entry["purpose"]
        if not isinstance(purpose, str) or not purpose.strip():
            raise HoldoutError(f"malformed purpose at seed entry {index}")
    return dict(entry)


def _validate_commitment_data(
    data: Any, generator: str
) -> dict[str, Any]:
    if not isinstance(generator, str) or generator != DEFAULT_GENERATOR:
        raise HoldoutError(f"unknown generator: {generator!r}")
    if not isinstance(data, dict):
        raise HoldoutError("malformed commitment: top-level value must be an object")
    expected_keys = {"schema", "required_model", "seeds"}
    if set(data) != expected_keys:
        raise HoldoutError("malformed commitment: unexpected or missing top-level fields")
    if data.get("schema") != COMMITMENT_SCHEMA:
        raise HoldoutError("malformed commitment: unsupported schema")
    if data.get("required_model") != REQUIRED_MODEL:
        raise HoldoutError("malformed commitment: unsupported required_model")
    seeds = data.get("seeds")
    if not isinstance(seeds, list) or not seeds:
        raise HoldoutError("malformed commitment: seeds must be a nonempty list")

    seen_generators: set[str] = set()
    selected: Optional[dict[str, Any]] = None
    for index, entry in enumerate(seeds):
        validated = _validate_entry(
            entry,
            index=index,
            seen_generators=seen_generators,
            requested_generator=generator,
        )
        if validated["generator"] == generator:
            if selected is not None:
                raise HoldoutError(f"duplicate generator entry: {generator!r}")
            selected = validated
    if selected is None:
        raise HoldoutError(f"missing generator entry: {generator!r}")
    return selected


def load_commitment(
    path: str | Path = DEFAULT_COMMITMENT_PATH,
    generator: str = DEFAULT_GENERATOR,
) -> dict[str, Any]:
    """Load and strictly validate the seed commitment, returning one entry."""
    commitment_path = Path(path)
    try:
        text = commitment_path.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as exc:
        raise HoldoutError(
            f"cannot read commitment file: {commitment_path}"
        ) from exc
    try:
        data = json.loads(text)
    except (json.JSONDecodeError, TypeError) as exc:
        raise HoldoutError("malformed commitment JSON") from exc
    return _validate_commitment_data(data, generator)


def _expected_sha256(
    commitment: Mapping[str, Any] | str,
    generator: str,
) -> str:
    if isinstance(commitment, str):
        if not _HEX64_RE.fullmatch(commitment):
            raise HoldoutError("invalid committed seed_sha256")
        return commitment
    if not isinstance(commitment, Mapping):
        raise HoldoutError("malformed commitment entry")
    if "seeds" in commitment:
        entry = _validate_commitment_data(dict(commitment), generator)
        return str(entry["seed_sha256"])

    unknown_keys = set(commitment) - _ALLOWED_ENTRY_KEYS
    if unknown_keys:
        raise HoldoutError("unknown field(s) in commitment entry")
    digest = commitment.get("seed_sha256")
    if not isinstance(digest, str) or not _HEX64_RE.fullmatch(digest):
        raise HoldoutError("invalid committed seed_sha256")
    if "generator" in commitment:
        if commitment["generator"] != generator:
            raise HoldoutError("commitment entry generator mismatch")
    if "generator_module" in commitment:
        if commitment["generator_module"] != GENERATOR_MODULE:
            raise HoldoutError("commitment entry generator_module mismatch")
    if "purpose" in commitment:
        purpose = commitment["purpose"]
        if not isinstance(purpose, str) or not purpose.strip():
            raise HoldoutError("malformed commitment entry purpose")
    return digest


def verify_seed(
    raw_seed: str,
    commitment: Mapping[str, Any] | str,
    generator: str = DEFAULT_GENERATOR,
) -> str:
    """Verify a raw seed against its commitment and return its SHA-256 digest."""
    if not isinstance(raw_seed, str):
        raise HoldoutError("seed must be text")
    raw = raw_seed.rstrip()
    if not raw:
        raise HoldoutError("empty seed")
    expected = _expected_sha256(commitment, generator)
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    if digest != expected:
        raise HoldoutError("seed does not match committed seed_sha256")
    return digest


def derive_hmac(raw_seed_bytes: bytes, label: str) -> bytes:
    """Derive keyed randomness from the raw seed bytes for a label."""
    if not isinstance(raw_seed_bytes, bytes) or not raw_seed_bytes:
        raise HoldoutError("raw seed must be non-empty bytes")
    if not isinstance(label, str) or not label:
        raise HoldoutError("malformed derivation label")
    return hmac.new(
        raw_seed_bytes, label.encode("utf-8"), hashlib.sha256
    ).digest()


def _derive_int(
    raw_seed_bytes: bytes, label: str, low: int, high: int
) -> int:
    if high < low:
        raise HoldoutError("malformed parameter range")
    raw = int.from_bytes(derive_hmac(raw_seed_bytes, label)[:8], "big")
    return low + (raw % (high - low + 1))


def _derive_params(raw_seed_bytes: bytes) -> dict[str, int]:
    a = _derive_int(raw_seed_bytes, "a", 1, 9)
    b = _derive_int(raw_seed_bytes, "b", 1, 9)
    if b == a:
        b = 1 + (b % 9)
    n1 = _derive_int(raw_seed_bytes, "n1", 3, 19)
    n2 = _derive_int(raw_seed_bytes, "n2", 3, 19)
    if n2 == n1:
        n2 = 3 + ((n2 - 2) % 17)
    return {
        "a": a,
        "b": b,
        "c": _derive_int(raw_seed_bytes, "c", 2, 12),
        "k": _derive_int(raw_seed_bytes, "k", 1, 9),
        "n1": n1,
        "n2": n2,
        "m": _derive_int(raw_seed_bytes, "m", 4, 9),
    }


def _derive_variant_params(
    raw_seed_bytes: bytes,
    shape: str,
    variant_index: int,
) -> dict[str, int]:
    """Derive one HMAC-keyed utility parameter variant for a shape."""
    _require_shape(shape)
    if not isinstance(variant_index, int) or not (
        0 <= variant_index < UTILITY_PARAMETER_VARIANTS
    ):
        raise HoldoutError("invalid utility parameter variant index")

    def scaled(name: str, low: int, high: int) -> int:
        base = _derive_int(
            raw_seed_bytes,
            f"utility:{shape}:v{variant_index}:{name}",
            low,
            high,
        )
        return base * _VARIANT_MODULUS + variant_index

    a = scaled("a", 1, 9)
    b = scaled("b", 1, 9)
    if b == a:
        b += _VARIANT_MODULUS
    n1 = scaled("n1", 3, 19)
    n2 = scaled("n2", 3, 19)
    if n2 == n1:
        n2 += _VARIANT_MODULUS
    return {
        "a": a,
        "b": b,
        "c": scaled("c", 2, 12),
        "k": scaled("k", 1, 9),
        "n1": n1,
        "n2": n2,
        "m": scaled("m", 4, 9),
    }


def _offset_variant_params(
    p: Mapping[str, int],
    variant_index: int,
) -> dict[str, int]:
    """Deterministic fallback variant derivation for an existing param map."""
    if not isinstance(variant_index, int) or not (
        0 <= variant_index < UTILITY_PARAMETER_VARIANTS
    ):
        raise HoldoutError("invalid utility parameter variant index")
    try:
        a = int(p["a"]) * _VARIANT_MODULUS + variant_index
        b = int(p["b"]) * _VARIANT_MODULUS + variant_index
        n1 = int(p["n1"]) * _VARIANT_MODULUS + variant_index
        n2 = int(p["n2"]) * _VARIANT_MODULUS + variant_index
        return {
            "a": a,
            "b": b if b != a else b + _VARIANT_MODULUS,
            "c": int(p["c"]) * _VARIANT_MODULUS + variant_index,
            "k": int(p["k"]) * _VARIANT_MODULUS + variant_index,
            "n1": n1,
            "n2": n2 if n2 != n1 else n2 + _VARIANT_MODULUS,
            "m": int(p["m"]) * _VARIANT_MODULUS + variant_index,
        }
    except (KeyError, TypeError, ValueError) as exc:
        raise HoldoutError("malformed utility parameter map") from exc


def _render(template: str, values: Mapping[str, Any]) -> str:
    if not isinstance(template, str) or not template:
        raise HoldoutError("malformed template")
    try:
        parsed = list(_FORMATTER.parse(template))
    except ValueError as exc:
        raise HoldoutError("malformed template") from exc
    for _literal, field_name, format_spec, conversion in parsed:
        if field_name is None:
            continue
        if (
            not field_name
            or field_name not in values
            or format_spec
            or conversion is not None
        ):
            raise HoldoutError("malformed template placeholder")
    try:
        rendered = template.format(**values)
    except (KeyError, IndexError, ValueError) as exc:
        raise HoldoutError("malformed template") from exc
    if not isinstance(rendered, str) or not rendered.strip():
        raise HoldoutError("empty rendered template")
    return rendered


def _expected_parse(latex: str) -> dict[str, Any]:
    node, _free_vars, error = parser.parse_statement_strict(latex)
    parses = error is None and node is not None
    kind = parser.statement_kind(latex) if parses else None
    return {"parses": bool(parses), "statement_kind": kind}


def _utility_case(
    case_id: str,
    shape: str,
    latex: str,
    hypotheses: Sequence[str],
) -> dict[str, Any]:
    _require_shape(shape)
    if not isinstance(latex, str) or not latex.strip():
        raise HoldoutError("malformed utility case latex")
    hyps = list(hypotheses)
    if any(not isinstance(h, str) or not h.strip() for h in hyps):
        raise HoldoutError("malformed utility hypotheses")
    return {
        "id": case_id,
        "shape": shape,
        "latex": latex,
        "hypotheses": hyps,
        "expected": _expected_parse(latex),
    }


def _semantic_case(
    case_id: str,
    class_name: str,
    shape: str,
    latex: str,
    *,
    must_fail_closed: bool,
) -> dict[str, Any]:
    _require_class(class_name)
    if shape != "adversarial":
        _require_shape(shape)
    if not isinstance(latex, str) or not latex.strip():
        raise HoldoutError("malformed semantic case latex")
    expected = _expected_parse(latex)
    if class_name in FAIL_CLOSED_ADVERSARIAL_CLASSES:
        strict_node, _free_vars, strict_error = parser.parse_statement_strict(
            latex
        )
        if strict_error is None or strict_node is not None:
            raise HoldoutError(
                f"{class_name} case was not rejected by the strict parser"
            )
        if (
            expected["parses"]
            or expected["statement_kind"] is not None
            or not must_fail_closed
        ):
            raise HoldoutError(
                f"{class_name} case did not fail closed as required"
            )
    return {
        "id": case_id,
        "shape": shape,
        "class": class_name,
        "latex": latex,
        "expected": {
            "parses": expected["parses"],
            "statement_kind": expected["statement_kind"],
            "must_fail_closed": bool(must_fail_closed),
        },
    }


def _utility_specs(
    p: Mapping[str, int],
) -> dict[str, list[tuple[str, Sequence[str]]]]:
    a, b, c = p["a"], p["b"], p["c"]
    n1, n2 = p["n1"], p["n2"]
    values: dict[str, Any] = {
        **p,
        "sum": n1 + n2,
        "prod": n1 * n2,
        "goal": a + b,
    }
    templates: dict[str, list[tuple[str, Sequence[str]]]] = {
        "reflexive": [
            ("x + {c} = x + {c}", []),
            ("(y + {b}) = (y + {b})", []),
            ("{a} * x = {a} * x", []),
        ],
        "polynomial": [
            ("(x + {a})^2 = x^2 + 2 * {a} * x + {a}^2", []),
            ("(x - {b}) * (x + {b}) = x^2 - {b}^2", []),
            ("{a} * x + {b} * x = ({a} + {b}) * x", []),
        ],
        "field_rational": [
            (
                r"\frac{{x}}{{y}} + \frac{{{a}}}{{y}} = \frac{{x + {a}}}{{y}}",
                [],
            ),
            ("(x / {b}) * {b} = x", []),
            ("x / {b} + {a} / {b} = (x + {a}) / {b}", []),
        ],
        "ordered_positivity": [
            ("x^2 + {a} > 0", ["x > 0"]),
            ("(x - {b})^2 >= 0", []),
            (
                r"\frac{{{a}}}{{x^2 + {b}}} > 0",
                ["x^2 + {b} > 0"],
            ),
        ],
        "closed_numeric": [
            ("{n1} + {n2} = {sum}", []),
            ("({n1} + {n2}) - {n2} = {n1}", []),
            ("{n1} * {n2} - {prod} = 0", []),
        ],
        "derivative_ode": [
            ("dA_1/dt = -{k} * A_1", []),
            ("dQ10/dt = {a} - {b} * Q10", []),
            ("dV/dt = {k} * (V - {c})", []),
        ],
        "hypothesis_goal_state": [
            (
                "x^2 + y^2 + {a} > 0",
                ["x > 0", "y > 0"],
            ),
            (
                "(x - {b})^2 + {a} > 0",
                ["x > 0"],
            ),
            (
                "z^2 + {a} > 0",
                ["z > 0"],
            ),
        ],
        "matrix_entry": [
            ("K11 + K{a}2 = K{a}2 + K11", []),
            ("K{m}1 + K{m}2 = K{m}2 + K{m}1", []),
            ("B{a}{b} = B{a}{b}", []),
        ],
        "conservation": [
            (
                "S + E + I + R + {a} - (S + E + I + R + {a}) = 0",
                [],
            ),
            ("x + y + {b} - (x + y + {b}) = 0", []),
            ("A_1 + A_2 + {c} - (A_1 + A_2 + {c}) = 0", []),
        ],
    }
    if set(templates) != set(SHAPES):
        raise HoldoutError("utility shape registry is incomplete")
    rendered: dict[str, list[tuple[str, Sequence[str]]]] = {}
    for shape in SHAPES:
        rows: list[tuple[str, Sequence[str]]] = []
        for template, hypotheses in templates[shape]:
            latex = _render(template, values)
            # Hypotheses are literal goal-context statements; render any
            # template placeholders they contain as well.
            hyps = [_render(h, values) for h in hypotheses]
            rows.append((latex, hyps))
        rendered[shape] = rows
    return rendered


def _build_utility_cases(
    p: Mapping[str, int],
    raw_seed_bytes: bytes | None = None,
) -> dict[str, list[dict[str, Any]]]:
    result: dict[str, list[dict[str, Any]]] = {}
    for shape in SHAPES:
        cases: list[dict[str, Any]] = []
        for variant_index in range(UTILITY_PARAMETER_VARIANTS):
            if raw_seed_bytes is None:
                variant_params = _offset_variant_params(p, variant_index)
            else:
                variant_params = _derive_variant_params(
                    raw_seed_bytes, shape, variant_index
                )
            specs = _utility_specs(variant_params)
            for latex, hypotheses in specs[shape]:
                cases.append(
                    _utility_case(
                        f"utility_{shape}_{len(cases) + 1:02d}",
                        shape,
                        latex,
                        hypotheses,
                    )
                )
        if len(cases) < UTILITY_CASES_PER_SHAPE_FLOOR:
            raise HoldoutError(
                f"shape {shape!r} has fewer than "
                f"{UTILITY_CASES_PER_SHAPE_FLOOR} cases"
            )
        unique_latex = {
            case["latex"]
            for case in cases
            if isinstance(case["latex"], str) and case["latex"].strip()
        }
        if len(unique_latex) < UTILITY_CASES_PER_SHAPE_FLOOR:
            raise HoldoutError(
                f"shape {shape!r} has fewer than "
                f"{UTILITY_CASES_PER_SHAPE_FLOOR} unique statements"
            )
        if not any(case["expected"]["parses"] for case in cases):
            raise HoldoutError(f"shape {shape!r} has no parse-true case")
        result[shape] = cases
    return result


def _semantic_specs(
    p: Mapping[str, int],
) -> list[tuple[str, str, str]]:
    values: dict[str, Any] = dict(p)
    specs: list[tuple[str, str, str]] = [
        ("nat_truncation", "closed_numeric", "-1 + 1 = 0"),
        ("nat_truncation", "closed_numeric", "x / 2 = y"),
        ("nat_truncation", "closed_numeric", "0 - {a} = 0"),
        ("nat_truncation", "closed_numeric", "1 - 2 = 0"),
        ("nat_truncation", "closed_numeric", "x - {b} = 0"),
        ("nat_truncation", "closed_numeric", "3 / 2 = 1"),
        ("nat_truncation", "closed_numeric", "n / 2 = m"),
        ("nat_truncation", "closed_numeric", "-{a} + {b} = 0"),
        ("nat_truncation", "closed_numeric", "(x + 1) - 2 = x"),
        ("nat_truncation", "closed_numeric", "0 - 1 = 0"),
        ("nat_truncation", "closed_numeric", "m - {c} = 0"),
        ("nat_truncation", "closed_numeric", "7 / 3 = 2"),
        ("symbolic_denominator", "field_rational", "x / y = z"),
        (
            "symbolic_denominator",
            "field_rational",
            "(x + {a}) / (y - {b}) > 0",
        ),
        ("symbolic_denominator", "field_rational", "a / b = c"),
        ("symbolic_denominator", "field_rational", "x / (y + z) = 1"),
        ("symbolic_denominator", "field_rational", "(x + 1) / y = z"),
        (
            "symbolic_denominator",
            "field_rational",
            "x / y + z / y = (x + z) / y",
        ),
        ("symbolic_denominator", "field_rational", "1 / x = y"),
        ("symbolic_denominator", "field_rational", "(a + b) / (c - d) > 0"),
        ("symbolic_denominator", "field_rational", "x / (y - 1) = z"),
        ("symbolic_denominator", "field_rational", "A_1 / y = z"),
        ("symbolic_denominator", "field_rational", "x / (2 * y) = z"),
        (
            "symbolic_denominator",
            "field_rational",
            "(x + 2) / (y + 3) = 4",
        ),
        ("binder_order", "polynomial", "a + b = b + a"),
        ("binder_order", "derivative_ode", "dA_1/dt = -{k} * A_1"),
        ("binder_order", "polynomial", "a + b + c = c + b + a"),
        ("binder_order", "polynomial", "x * y = y * x"),
        ("binder_order", "derivative_ode", "dA_1/dt = -{a} * A_1"),
        ("binder_order", "polynomial", "(a + b)^2 = (b + a)^2"),
        ("binder_order", "derivative_ode", "dQ10/dt = -{k} * Q10"),
        ("binder_order", "polynomial", "a - b = -b + a"),
        ("binder_order", "polynomial", "x + y + z = z + y + x"),
        (
            "binder_order",
            "derivative_ode",
            "dA_1/dt = {b} - {k} * A_1",
        ),
        ("binder_order", "polynomial", "a + b * c = c * b + a"),
        ("implicit_multiplication", "polynomial", "2ab = 2 * a * b"),
        ("implicit_multiplication", "polynomial", "3xyz = 3 * x * y * z"),
        (
            "implicit_multiplication",
            "polynomial",
            "{a}(x + y) = {a} * x + {a} * y",
        ),
        (
            "implicit_multiplication",
            "polynomial",
            "2(x + y) = 2 * x + 2 * y",
        ),
        ("implicit_multiplication", "polynomial", "3ab = 3 * a * b"),
        ("implicit_multiplication", "polynomial", "4pq = 4 * p * q"),
        ("implicit_multiplication", "polynomial", "2x = x + x"),
        ("implicit_multiplication", "polynomial", "{b}ab = {b} * a * b"),
        ("implicit_multiplication", "polynomial", "5xy = 5 * x * y"),
        (
            "implicit_multiplication",
            "polynomial",
            "(a + b)(c + d) = (a + b) * (c + d)",
        ),
        (
            "implicit_multiplication",
            "polynomial",
            "3(a + b) = 3 * a + 3 * b",
        ),
        (
            "implicit_multiplication",
            "polynomial",
            "2(a - b) = 2 * a - 2 * b",
        ),
        (
            "implicit_multiplication",
            "polynomial",
            "k(x + y) = k * x + k * y",
        ),
        (
            "implicit_multiplication",
            "polynomial",
            "2a(b + c) = 2 * a * (b + c)",
        ),
        ("digit_suffixed_identifier", "matrix_entry", "A_1 + A_2 = A_3"),
        ("digit_suffixed_identifier", "matrix_entry", "Q10 = Q10"),
        (
            "digit_suffixed_identifier",
            "derivative_ode",
            "dQ10/dt = -{k} * Q10",
        ),
        ("digit_suffixed_identifier", "matrix_entry", "A_1 = A_1"),
        ("digit_suffixed_identifier", "matrix_entry", "B2 = B2"),
        ("digit_suffixed_identifier", "matrix_entry", "x_1 + x_2 = x_3"),
        ("digit_suffixed_identifier", "matrix_entry", "Q10 + Q20 = Q30"),
        (
            "digit_suffixed_identifier",
            "derivative_ode",
            "dA_1/dt = -{a} * A_1",
        ),
        ("digit_suffixed_identifier", "matrix_entry", "K11 + K12 = K13"),
        ("digit_suffixed_identifier", "matrix_entry", "V1 = V2"),
        (
            "digit_suffixed_identifier",
            "derivative_ode",
            "dQ10/dt = {k} * Q10",
        ),
        ("digit_suffixed_identifier", "matrix_entry", "T1 + T2 = T3"),
        ("digit_suffixed_identifier", "matrix_entry", "M1 + M2 = M3"),
        ("digit_suffixed_identifier", "matrix_entry", "P10 = P10"),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\sqrt{x} = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\pm x = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\alpha + \beta = \gamma",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\infty = x",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\sum_{i=0}^{n} x_i = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\int x dx = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\forall x = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\exists x = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\lim x = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\sin x = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\cos x = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\log x = y",
        ),
        (
            "unknown_macro_fail_closed",
            "adversarial",
            r"\prod_{i=1}^{n} x = y",
        ),
        ("malformed", "adversarial", "x + = 1"),
        ("malformed", "adversarial", "= x + 1"),
        ("malformed", "adversarial", "x + 1 ="),
        ("malformed", "adversarial", "(x + 1 = y"),
        ("malformed", "adversarial", "x + 1) = y"),
        ("malformed", "adversarial", "x + y = z = w"),
        ("malformed", "adversarial", "x + y"),
        ("malformed", "adversarial", "x + @ = y"),
        ("malformed", "adversarial", "x + 1"),
        ("malformed", "adversarial", "x + * y = z"),
        ("malformed", "adversarial", "dA_1/dt ="),
        ("malformed", "adversarial", "dA_1/dt = x +"),
        ("malformed", "adversarial", "x + (y = z"),
        ("malformed", "adversarial", "x + y = "),
        ("malformed", "adversarial", "x + y = z +"),
        ("malformed", "adversarial", "x + y < z < w"),
        ("malformed", "adversarial", "x + { } = y"),
        ("malformed", "adversarial", "x + y >= "),
        ("malformed", "adversarial", "<= x + y"),
        ("malformed", "adversarial", "x +/ y = z"),
    ]
    rendered: list[tuple[str, str, str]] = []
    for class_name, shape, template in specs:
        if class_name in {"unknown_macro_fail_closed", "malformed"}:
            # These are literal LaTeX probes or malformed strings; braces
            # are not template placeholders and must pass through unchanged.
            latex = template
        else:
            latex = _render(template, values)
        rendered.append((class_name, shape, latex))
    return rendered


def _build_semantic_cases(p: Mapping[str, int]) -> list[dict[str, Any]]:
    specs = _semantic_specs(p)
    cases: list[dict[str, Any]] = []
    per_class: dict[str, int] = {name: 0 for name in ADVERSARIAL_CLASSES}
    for class_name, shape, latex in specs:
        _require_class(class_name)
        per_class[class_name] += 1
        index = per_class[class_name]
        cases.append(
            _semantic_case(
                f"semantic_{class_name}_{index:02d}",
                class_name,
                shape,
                latex,
                must_fail_closed=True,
            )
        )
    for class_name in ADVERSARIAL_CLASSES:
        if per_class[class_name] < ADVERSARIAL_CASES_PER_CLASS_FLOOR:
            raise HoldoutError(
                f"adversarial class {class_name!r} has fewer than "
                f"{ADVERSARIAL_CASES_PER_CLASS_FLOOR} cases"
            )
    return cases


def _validate_corpus(corpus: Mapping[str, Any]) -> None:
    if corpus.get("schema") != CORPUS_SCHEMA:
        raise HoldoutError("invalid corpus schema")
    if corpus.get("generator") != DEFAULT_GENERATOR:
        raise HoldoutError("invalid corpus generator")
    if not isinstance(corpus.get("seed_sha256"), str) or not _HEX64_RE.fullmatch(
        corpus["seed_sha256"]
    ):
        raise HoldoutError("invalid corpus seed_sha256")
    if corpus.get("shapes") != list(SHAPES):
        raise HoldoutError("invalid corpus shapes")
    if set(corpus) != {
        "schema",
        "generator",
        "seed_sha256",
        "shapes",
        "semantic_cases",
        "utility_cases",
    }:
        raise HoldoutError("invalid corpus top-level fields")

    utility_cases = corpus.get("utility_cases")
    if not isinstance(utility_cases, dict) or set(utility_cases) != set(SHAPES):
        raise HoldoutError("invalid utility_cases shape mapping")
    for shape in SHAPES:
        cases = utility_cases[shape]
        if (
            not isinstance(cases, list)
            or len(cases) < UTILITY_CASES_PER_SHAPE_FLOOR
        ):
            raise HoldoutError(
                f"shape {shape!r} needs at least "
                f"{UTILITY_CASES_PER_SHAPE_FLOOR} utility cases"
            )
        unique_latex: set[str] = set()
        has_parse_true = False
        for case in cases:
            if not isinstance(case, dict):
                raise HoldoutError("malformed utility case")
            if case.get("shape") != shape:
                raise HoldoutError("utility case shape mismatch")
            _require_shape(case["shape"])
            latex = case.get("latex")
            if not isinstance(latex, str) or not latex.strip():
                raise HoldoutError("malformed utility case latex")
            unique_latex.add(latex)
            expected = case.get("expected")
            if not isinstance(expected, dict):
                raise HoldoutError("malformed utility case expected")
            if expected.get("parses"):
                has_parse_true = True
        if len(unique_latex) < UTILITY_CASES_PER_SHAPE_FLOOR:
            raise HoldoutError(
                f"shape {shape!r} needs at least "
                f"{UTILITY_CASES_PER_SHAPE_FLOOR} unique utility statements"
            )
        if not has_parse_true:
            raise HoldoutError(f"shape {shape!r} has no parse-true utility case")

    semantic_cases = corpus.get("semantic_cases")
    if not isinstance(semantic_cases, list):
        raise HoldoutError("invalid semantic_cases list")
    counts: dict[str, int] = {name: 0 for name in ADVERSARIAL_CLASSES}
    for case in semantic_cases:
        if not isinstance(case, dict):
            raise HoldoutError("malformed semantic case")
        class_name = _require_class(case["class"])
        counts[class_name] += 1
        shape = case["shape"]
        if shape != "adversarial":
            _require_shape(shape)
        latex = case.get("latex")
        if not isinstance(latex, str) or not latex.strip():
            raise HoldoutError("malformed semantic case latex")
        expected = case.get("expected")
        if not isinstance(expected, dict):
            raise HoldoutError("malformed semantic case expected")
        if not isinstance(expected.get("parses"), bool) or not isinstance(
            expected.get("must_fail_closed"), bool
        ):
            raise HoldoutError("malformed semantic case expected flags")
        if class_name in FAIL_CLOSED_ADVERSARIAL_CLASSES:
            node, _free_vars, error = parser.parse_statement_strict(latex)
            if error is None or node is not None:
                raise HoldoutError(
                    f"{class_name} case was not rejected by the strict parser"
                )
            if (
                expected["parses"] is not False
                or expected.get("statement_kind") is not None
                or expected["must_fail_closed"] is not True
            ):
                raise HoldoutError(f"{class_name} case must fail closed")
    for class_name in ADVERSARIAL_CLASSES:
        if counts[class_name] < ADVERSARIAL_CASES_PER_CLASS_FLOOR:
            raise HoldoutError(
                f"adversarial class {class_name!r} needs at least "
                f"{ADVERSARIAL_CASES_PER_CLASS_FLOOR} cases"
            )


def generate_corpus(
    raw_seed: str,
    commitment: Mapping[str, Any] | str,
    generator: str = DEFAULT_GENERATOR,
) -> dict[str, Any]:
    """Generate the deterministic holdout corpus for a verified raw seed."""
    if not isinstance(generator, str) or generator != DEFAULT_GENERATOR:
        raise HoldoutError(f"unknown generator: {generator!r}")
    seed_sha256 = verify_seed(raw_seed, commitment, generator)
    raw_seed_bytes = raw_seed.rstrip().encode("utf-8")
    params = _derive_params(raw_seed_bytes)
    utility_cases = _build_utility_cases(params, raw_seed_bytes)
    semantic_cases = _build_semantic_cases(params)
    corpus: dict[str, Any] = {
        "schema": CORPUS_SCHEMA,
        "generator": generator,
        "seed_sha256": seed_sha256,
        "shapes": list(SHAPES),
        "semantic_cases": semantic_cases,
        "utility_cases": utility_cases,
    }
    _validate_corpus(corpus)
    return corpus


def _read_seed_file(path: str | Path) -> str:
    seed_path = Path(path)
    try:
        return seed_path.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as exc:
        raise HoldoutError(f"cannot read seed file: {seed_path}") from exc


def main(argv: Optional[Sequence[str]] = None) -> int:
    cli = argparse.ArgumentParser(
        description="Generate the deterministic sealed QED holdout corpus."
    )
    cli.add_argument("--seed-file", required=True)
    cli.add_argument("--out", required=True)
    cli.add_argument(
        "--commitment-file",
        default=str(DEFAULT_COMMITMENT_PATH),
    )
    cli.add_argument("--generator", default=DEFAULT_GENERATOR)
    try:
        args = cli.parse_args(argv)
    except SystemExit as exc:
        code = exc.code
        return code if isinstance(code, int) else 2

    try:
        entry = load_commitment(args.commitment_file, args.generator)
        raw_seed = _read_seed_file(args.seed_file)
        corpus = generate_corpus(raw_seed, entry, args.generator)
        text = json.dumps(corpus, ensure_ascii=True, indent=2) + "\n"
        Path(args.out).write_text(text, encoding="utf-8")
    except (HoldoutError, OSError, UnicodeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
