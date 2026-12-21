"""Bounded-termination tests for claim_binding.discover_statements.

Each call runs in an isolated subprocess with a short timeout so that a
non-terminating mutation of the line_of binary search is killed instead of
hanging the test suite.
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
            "discover_statements did not terminate within "
            f"{TIMEOUT_SECONDS}s (possible binary-search mutation): "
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


MULTILINE_CODE = """
from claim_binding import discover_statements

source = '''theorem root : True := trivial
namespace Foo
theorem a : True := trivial
namespace Bar
lemma b : True := trivial
end Bar
end Foo
namespace Baz
theorem c : True := trivial
lemma final : True := trivial
'''
found = discover_statements(source)
expected = {
    "root": 1,
    "Foo.a": 3,
    "Foo.Bar.b": 5,
    "Baz.c": 9,
    "Baz.final": 10,
}
assert set(found) == set(expected), (sorted(found), sorted(expected))
for name, line in expected.items():
    assert found[name]["name"] == name, (name, found[name])
    assert found[name]["line"] == line, (name, line, found[name])
assert found["Foo.a"]["kind"] == "theorem"
assert found["Foo.Bar.b"]["kind"] == "lemma"
print("OK")
"""


SINGLE_LINE_CODE = """
from claim_binding import discover_statements

source = "theorem solo : True := trivial"
found = discover_statements(source)
assert set(found) == {"solo"}, found
assert found["solo"]["name"] == "solo", found
assert found["solo"]["line"] == 1, found
print("OK")
"""


def test_discover_statements_terminates_multiline() -> None:
    _assert_ok(_run_bounded(MULTILINE_CODE))


def test_discover_statements_terminates_single_line() -> None:
    _assert_ok(_run_bounded(SINGLE_LINE_CODE))
