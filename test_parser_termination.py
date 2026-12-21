"""Bounded-termination tests for parser.py normalization and macro loops.

Each call runs in an isolated subprocess with a short timeout so that a
non-terminating mutation of a parser loop is killed instead of hanging the
test suite.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

REPO_DIR = Path(__file__).resolve().parent
TIMEOUT_SECONDS = 3


def _run_bounded(code: str) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            [sys.executable, "-c", code],
            cwd=REPO_DIR,
            capture_output=True,
            text=True,
            timeout=TIMEOUT_SECONDS,
            shell=False,
        )
    except subprocess.TimeoutExpired as exc:
        raise AssertionError(
            "parser normalization/macro scan did not terminate within "
            f"{TIMEOUT_SECONDS}s (possible loop mutation): "
            f"stdout={exc.stdout!r} stderr={exc.stderr!r}"
        ) from exc


def _assert_ok(proc: subprocess.CompletedProcess[str]) -> None:
    assert proc.returncode == 0, (
        f"subprocess failed with returncode={proc.returncode}; "
        f"stdout={proc.stdout!r}; stderr={proc.stderr!r}"
    )
    assert "OK" in proc.stdout, (
        f"subprocess did not report OK; stdout={proc.stdout!r}; "
        f"stderr={proc.stderr!r}"
    )


PARSER_LOOPS_CODE = r"""
from parser import (
    normalize_implicit_multiplication,
    normalize_implicit_multiplication_expression,
    parse_statement_strict,
)

digit_prefix = normalize_implicit_multiplication_expression("2a = b")
assert isinstance(digit_prefix, str), digit_prefix
assert "*" in digit_prefix, digit_prefix
for name in ("2", "a", "b"):
    assert name in digit_prefix, (name, digit_prefix)

letter_pair = normalize_implicit_multiplication_expression("ab = c")
assert isinstance(letter_pair, str), letter_pair
assert "*" in letter_pair, letter_pair
for name in ("a", "b", "c"):
    assert name in letter_pair, (name, letter_pair)

tokens = normalize_implicit_multiplication(["2", "a"])
assert tokens == ["2", "*", "a"], tokens

node, _free_vars, error = parse_statement_strict("x = y")
assert error is None, error
assert node is not None, node

node, _free_vars, error = parse_statement_strict(r"\frac{a}{b} = c")
assert error is None, error

node, _free_vars, error = parse_statement_strict(r"a \sqrt{b} = c")
assert node is None, node
assert error is not None, error
assert "unsupported LaTeX macro" in error, error

print("OK")
"""


def test_parser_normalization_and_macro_scan_terminate() -> None:
    _assert_ok(_run_bounded(PARSER_LOOPS_CODE))
