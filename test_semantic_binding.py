"""Deterministic adversarial tests for statement/proof/axiom binding.

These tests pin the binding data produced for a verified theorem, the
fail-closed statement-vs-AST check, the structured axiom-report validator,
and the final success gate in ``LeanAgenticPipeline.run``.
"""

from __future__ import annotations

import hashlib
import json
import types
from pathlib import Path

import pytest

import agentic_pipeline
from agentic_pipeline import (
    ALLOWED_AXIOMS,
    LeanAgenticPipeline,
    _validate_clean_axiom_report,
    _verify_statement_binding,
    build_statement_binding,
)
from parser import ast_to_lean, canonical_form, parse_statement_strict


_BINDING_FIELDS = (
    "inferred_type",
    "free_vars",
    "denominator_assumptions",
    "positivity_assumptions",
    "binders",
    "generated_statement",
    "input_ast_hash",
    "statement_canonical",
    "statement_hash",
    "proof_sha256",
    "lean_elaborated_statement",
    "lean_elaborated_statement_hash",
    "axiom_report",
)


def _oracle_result(statement: str):
    normalized = " ".join(statement.split())
    return (
        True,
        "",
        {
            "statement": normalized,
            "statement_hash": hashlib.sha256(
                normalized.encode("utf-8")
            ).hexdigest(),
        },
    )


def _patch_oracle(
    monkeypatch: pytest.MonkeyPatch,
    pipeline: LeanAgenticPipeline,
    statement: str = "0 = 0",
):
    calls: list[tuple[str, str]] = []

    def _oracle(temp_path: str, target: str):
        calls.append((temp_path, target))
        return _oracle_result(statement)

    monkeypatch.setattr(
        pipeline, "_lean_elaborated_statement_oracle", _oracle,
    )
    return calls


def _parse(expression: str):
    node, free_vars, error = parse_statement_strict(expression)
    assert error is None, f"unexpected parse error for {expression!r}: {error}"
    assert node is not None
    return node, free_vars


def _pipeline(tmp_path: Path, **kwargs) -> LeanAgenticPipeline:
    kwargs.setdefault("use_mathlib", False)
    kwargs.setdefault("lean_path", "lean")
    kwargs.setdefault("trace_path", str(tmp_path / "traces.json"))
    kwargs.setdefault("artifact_path", str(tmp_path / "output.lean"))
    return LeanAgenticPipeline(**kwargs)


def _fake_lean_result(returncode: int = 0, stdout: str = "", stderr: str = ""):
    return types.SimpleNamespace(
        returncode=returncode, stdout=stdout, stderr=stderr,
    )


def test_build_statement_binding_returns_canonical_statement_and_exact_hashes():
    expression = "x / y > 0"
    node, free_vars = _parse(expression)
    assert free_vars == ["x", "y"]
    lean_code = (
        "theorem qed_goal (x y : ℝ) (hy : 0 < y) : "
        "(x : ℝ) / y > (0 : ℝ) := by\n"
        "  positivity\n"
    )

    binding = build_statement_binding(
        expression, node, lean_code, "Real", free_vars, [],
    )

    canonical = ast_to_lean(node)
    assert canonical is not None
    assert canonical == "(x / y) > 0"
    assert binding == {
        "inferred_type": "Real",
        "free_vars": ["x", "y"],
        # Derived from the emitted theorem binders, not from the caller's
        # (here empty) hypothesis list.
        "denominator_assumptions": ["(hy : 0 < y)"],
        "positivity_assumptions": ["(hy : 0 < y)"],
        "binders": "(x y : ℝ) (hy : 0 < y)",
        "generated_statement": "(x : ℝ) / y > (0 : ℝ)",
        "input_ast_hash": hashlib.sha256(
            canonical_form(node).encode("utf-8")
        ).hexdigest(),
        "statement_canonical": canonical,
        "statement_hash": hashlib.sha256(canonical.encode("utf-8")).hexdigest(),
        "proof_sha256": hashlib.sha256(lean_code.encode("utf-8")).hexdigest(),
        "lean_elaborated_statement": None,
        "lean_elaborated_statement_hash": None,
    }

    # The proof hash binds the exact source bytes: adding a newline changes it
    # while the statement hash stays anchored to the canonical statement.
    child = build_statement_binding(
        expression, node, lean_code + "\n", "Real", free_vars, [],
    )
    assert child["proof_sha256"] != binding["proof_sha256"]
    assert child["statement_hash"] == binding["statement_hash"]

    # An explicit Lean-elaborated oracle statement is normalized and hashed.
    oracle_binding = build_statement_binding(
        expression, node, lean_code, "Real", free_vars, [],
        lean_elaborated_statement="  (x : ℝ) / y\n  > (0 : ℝ)  ",
    )
    assert oracle_binding["lean_elaborated_statement"] == (
        "(x : ℝ) / y > (0 : ℝ)"
    )
    assert oracle_binding["lean_elaborated_statement_hash"] == hashlib.sha256(
        "(x : ℝ) / y > (0 : ℝ)".encode("utf-8")
    ).hexdigest()
    assert oracle_binding["statement_hash"] == binding["statement_hash"]


def test_two_different_statements_have_distinct_statement_hashes():
    node_zero, free_zero = _parse("0 = 0")
    node_one, free_one = _parse("1 = 1")
    lean_zero = "theorem qed_goal : 0 = 0 := by\n  rfl\n"
    lean_one = "theorem qed_goal : 1 = 1 := by\n  rfl\n"

    zero = build_statement_binding(
        "0 = 0", node_zero, lean_zero, "Nat", free_zero, [],
    )
    one = build_statement_binding(
        "1 = 1", node_one, lean_one, "Nat", free_one, [],
    )

    assert zero["statement_canonical"] == "0 = 0"
    assert one["statement_canonical"] == "1 = 1"
    assert zero["statement_hash"] != one["statement_hash"]
    assert zero["statement_hash"] == hashlib.sha256(b"0 = 0").hexdigest()
    assert one["statement_hash"] == hashlib.sha256(b"1 = 1").hexdigest()


def test_tampered_theorem_statement_fails_statement_vs_ast_check_with_precise_reason():
    node, _free_vars = _parse("0 = 0")
    clean_code = "theorem qed_goal : 0 = 0 := by\n  rfl\n"
    tampered_code = "theorem qed_goal : 1 = 1 := by\n  rfl\n"

    ok, reason = _verify_statement_binding(node, "Nat", tampered_code)
    assert ok is False
    assert "theorem binding check failed" in reason
    assert "theorem statement mismatch" in reason
    assert "'1 = 1'" in reason and "'0 = 0'" in reason

    clean_ok, clean_reason = _verify_statement_binding(node, "Nat", clean_code)
    assert (clean_ok, clean_reason) == (True, "")


def test_tactic_loop_rejects_tampered_generated_statement_before_success(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    pipeline = _pipeline(tmp_path)
    tampered_code = "theorem qed_goal : 1 = 1 := by\n  rfl\n"
    monkeypatch.setattr(
        pipeline, "generate_lean_code",
        lambda expression, free_vars=None: tampered_code,
    )
    monkeypatch.setattr(
        agentic_pipeline.subprocess, "run",
        lambda *args, **kwargs: _fake_lean_result(),
    )

    result = pipeline.execute_tactic_loop("0 = 0", max_iterations=1)

    assert result["success"] is False
    assert result["attempts"]
    binding_error = result["attempts"][0].get("binding_error", "")
    assert "theorem statement mismatch" in binding_error
    assert "'1 = 1'" in binding_error and "'0 = 0'" in binding_error
    assert "inferred_type" not in result
    assert "axiom_report" not in result


@pytest.mark.parametrize(
    ("report", "expected_reason"),
    [
        (None, "missing parsed axiom report"),
        ({}, "missing the target theorem name"),
        (
            {
                "target": "",
                "axioms": [],
                "clean": True,
                "raw_line": "'qed_goal' does not depend on any axioms",
            },
            "missing the target theorem name",
        ),
        (
            {
                "target": "qed_goal",
                "axioms": "propext",
                "clean": True,
                "raw_line": "'qed_goal' depends on axioms: [propext]",
            },
            "missing the axiom list",
        ),
        (
            {
                "target": "qed_goal",
                "axioms": [""],
                "clean": True,
                "raw_line": "'qed_goal' depends on axioms: [ ]",
            },
            "invalid axiom entry",
        ),
        (
            {
                "target": "qed_goal",
                "axioms": [],
                "clean": False,
                "raw_line": "'qed_goal' does not depend on any axioms",
            },
            "not marked clean",
        ),
        (
            {
                "target": "qed_goal",
                "axioms": [],
                "clean": True,
                "raw_line": "",
            },
            "missing the raw report line",
        ),
    ],
)
def test_malformed_axiom_reports_fail_closed(report, expected_reason: str) -> None:
    ok, reason = _validate_clean_axiom_report(report)
    assert ok is False
    assert expected_reason in reason


@pytest.mark.parametrize(
    ("compiler_output", "expected_reason"),
    [
        ("", "no axioms report for 'qed_goal' was produced"),
        (
            "'qed_goal' depends on axioms: []\n",
            "malformed axioms report (empty dependency list)",
        ),
    ],
)
def test_missing_or_malformed_compiler_axiom_report_fails_closed(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    compiler_output: str,
    expected_reason: str,
) -> None:
    lean_file = tmp_path / "goal.lean"
    lean_file.write_text(
        "theorem qed_goal : 0 = 0 := by\n  rfl\n", encoding="utf-8",
    )
    pipeline = _pipeline(tmp_path)
    monkeypatch.setattr(
        agentic_pipeline.subprocess, "run",
        lambda *args, **kwargs: _fake_lean_result(stdout=compiler_output),
    )

    ok, reason, report = pipeline._verified_axiom_report(str(lean_file))
    assert ok is False
    assert report is None
    assert expected_reason in reason


@pytest.mark.parametrize(
    ("axiom", "expected_reason"),
    [
        ("sorry", "shows sorry"),
        ("sorryAx", "shows sorry"),
        ("admit", "shows forbidden axiom"),
        ("axiom", "shows forbidden axiom"),
        ("evil", "unapproved axiom"),
    ],
)
def test_forbidden_and_unapproved_axioms_fail_closed(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    axiom: str,
    expected_reason: str,
) -> None:
    lean_file = tmp_path / "goal.lean"
    lean_file.write_text(
        "theorem qed_goal : 0 = 0 := by\n  rfl\n", encoding="utf-8",
    )
    direct_ok, direct_reason = _validate_clean_axiom_report({
        "target": "qed_goal",
        "axioms": [axiom],
        "clean": True,
        "raw_line": f"'qed_goal' depends on axioms: [{axiom}]",
    })
    assert direct_ok is False
    assert expected_reason in direct_reason

    pipeline = _pipeline(tmp_path)
    output = f"'qed_goal' depends on axioms: [{axiom}]\n"
    monkeypatch.setattr(
        agentic_pipeline.subprocess, "run",
        lambda *args, **kwargs: _fake_lean_result(stdout=output),
    )

    ok, reason, report = pipeline._verified_axiom_report(str(lean_file))
    assert ok is False
    assert report is None
    assert expected_reason in reason


@pytest.mark.parametrize("token", ["sorry", "sorryAx", "admit", "axiom"])
def test_forbidden_source_tokens_fail_closed_in_final_run_gate(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    token: str,
) -> None:
    pipeline = _pipeline(tmp_path)
    lean_code = f"theorem qed_goal : 0 = 0 := by\n  {token}\n"
    result = _bound_success_result("0 = 0", lean_code)
    _patch_oracle(monkeypatch, pipeline)
    monkeypatch.setattr(
        pipeline, "execute_tactic_loop",
        lambda *args, **kwargs: dict(result),
    )

    final = pipeline.run("0 = 0")

    assert final["success"] is False
    assert token in final["error"]
    assert final["lean_code"] == ""


def test_allowlisted_axioms_are_accepted_by_the_report_validator() -> None:
    ok, reason = _validate_clean_axiom_report({
        "target": "qed_goal",
        "axioms": sorted(ALLOWED_AXIOMS),
        "clean": True,
        "raw_line": "'qed_goal' depends on axioms: [propext, Classical.choice, Quot.sound]",
    })
    assert (ok, reason) == (True, "")


def _bound_success_result(
    expression: str,
    lean_code: str,
    lean_elaborated_statement: str = "0 = 0",
) -> dict:
    node, free_vars = _parse(expression)
    binding = build_statement_binding(
        expression, node, lean_code, "Nat", free_vars, [],
        lean_elaborated_statement=lean_elaborated_statement,
    )
    return {
        "success": True,
        "lean_code": lean_code,
        "tactic": "rfl",
        "attempts": [{
            "iteration": 0,
            "tactic": "rfl",
            "exit_code": 0,
            "has_sorry": False,
            "sorry_reason": "",
            "stdout": "",
            "stderr": "",
        }],
        "verification": {
            "source_check": "passed",
            "compiler_check": "passed",
            "axioms_check": "passed",
        },
        **binding,
        "axiom_report": {
            "target": "qed_goal",
            "axioms": [],
            "clean": True,
            "raw_line": "'qed_goal' does not depend on any axioms",
        },
    }


def test_final_run_gate_rejects_proof_source_hash_mismatch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    pipeline = _pipeline(tmp_path)
    lean_code = "theorem qed_goal : 0 = 0 := by\n  rfl\n"
    result = _bound_success_result("0 = 0", lean_code)
    # Tamper with the proof hash so it no longer matches the exact source.
    tampered_hash = hashlib.sha256((lean_code + "\n").encode("utf-8")).hexdigest()
    assert tampered_hash != hashlib.sha256(lean_code.encode("utf-8")).hexdigest()
    result["proof_sha256"] = tampered_hash
    _patch_oracle(monkeypatch, pipeline)
    monkeypatch.setattr(
        pipeline, "execute_tactic_loop",
        lambda *args, **kwargs: dict(result),
    )

    final = pipeline.run("0 = 0")

    assert final["success"] is False
    assert "proof source/hash mismatch" in final["error"]
    assert final["lean_code"] == ""
    for field in _BINDING_FIELDS:
        assert field not in final
    assert not (tmp_path / "output.lean").exists()


def test_final_run_gate_accepts_consistent_binding_control(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    pipeline = _pipeline(tmp_path)
    lean_code = "theorem qed_goal : 0 = 0 := by\n  rfl\n"
    result = _bound_success_result("0 = 0", lean_code)
    oracle_calls = _patch_oracle(monkeypatch, pipeline)
    monkeypatch.setattr(
        pipeline, "execute_tactic_loop",
        lambda *args, **kwargs: dict(result),
    )

    final = pipeline.run("0 = 0")

    assert final["success"] is True
    assert len(oracle_calls) == 1
    assert oracle_calls[0][1] == "qed_goal"
    assert final["proof_sha256"] == hashlib.sha256(
        lean_code.encode("utf-8")
    ).hexdigest()
    assert final["binders"] == ""
    assert final["generated_statement"] == "0 = 0"
    assert final["positivity_assumptions"] == []
    assert final["input_ast_hash"] == hashlib.sha256(
        canonical_form(_parse("0 = 0")[0]).encode("utf-8")
    ).hexdigest()
    assert final["lean_elaborated_statement"] == "0 = 0"
    assert final["lean_elaborated_statement_hash"] == hashlib.sha256(
        b"0 = 0"
    ).hexdigest()
    trace = json.loads((tmp_path / "traces.json").read_text(encoding="utf-8"))
    for field in _BINDING_FIELDS:
        assert field in final
        assert trace[field] == final[field]
    artifact = tmp_path / "output.lean"
    assert artifact.read_text(encoding="utf-8") == lean_code


@pytest.mark.parametrize(
    "tamper",
    ["oracle_hash", "oracle_statement", "binders", "input_ast_hash"],
)
def test_final_run_gate_rejects_tampered_new_binding_fields(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    tamper: str,
) -> None:
    pipeline = _pipeline(tmp_path)
    lean_code = "theorem qed_goal : 0 = 0 := by\n  rfl\n"
    result = _bound_success_result("0 = 0", lean_code)
    if tamper == "oracle_hash":
        result["lean_elaborated_statement_hash"] = hashlib.sha256(
            b"1 = 1"
        ).hexdigest()
    elif tamper == "oracle_statement":
        result["lean_elaborated_statement"] = "1 = 1"
        result["lean_elaborated_statement_hash"] = hashlib.sha256(
            b"1 = 1"
        ).hexdigest()
    elif tamper == "binders":
        result["binders"] = "(x : Nat)"
    elif tamper == "input_ast_hash":
        result["input_ast_hash"] = hashlib.sha256(b"tampered").hexdigest()
    _patch_oracle(monkeypatch, pipeline)
    monkeypatch.setattr(
        pipeline, "execute_tactic_loop",
        lambda *args, **kwargs: dict(result),
    )

    final = pipeline.run("0 = 0")

    assert final["success"] is False
    assert final["lean_code"] == ""
    assert "final gate rejected" in final["error"]
    for field in _BINDING_FIELDS:
        assert field not in final
    assert not (tmp_path / "output.lean").exists()


def _oracle_goal_file(tmp_path: Path) -> Path:
    goal = tmp_path / "goal.lean"
    goal.write_text(
        "theorem qed_goal : 0 = 0 := by\n  rfl\n\n", encoding="utf-8",
    )
    return goal


def test_oracle_helper_strips_ansi_writes_oracle_and_cleans_up(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    pipeline = _pipeline(tmp_path)
    goal = _oracle_goal_file(tmp_path)
    oracle_path = str(goal) + ".oracle.lean"
    seen: dict = {}

    def fake_run(cmd, **kwargs):
        seen["cmd"] = cmd
        seen["kwargs"] = kwargs
        with open(oracle_path, encoding="utf-8") as fh:
            seen["oracle_text"] = fh.read()
        return _fake_lean_result(
            stdout="\x1b[1minfo:\x1b[0m \x1b[32mqed_goal\x1b[0m : 0 = 0\n",
        )

    monkeypatch.setattr(agentic_pipeline.subprocess, "run", fake_run)

    ok, reason, report = pipeline._lean_elaborated_statement_oracle(
        str(goal), "qed_goal",
    )

    assert (ok, reason) == (True, "")
    assert report == {
        "statement": "0 = 0",
        "statement_hash": hashlib.sha256(b"0 = 0").hexdigest(),
    }
    assert seen["oracle_text"] == (
        goal.read_text(encoding="utf-8").rstrip()
        + "\n\n#check @qed_goal\n"
    )
    assert oracle_path in [str(part) for part in seen["cmd"]]
    assert seen["kwargs"]["capture_output"] is True
    assert seen["kwargs"]["timeout"] == pipeline.lean_compile_timeout
    assert seen["kwargs"]["env"] == pipeline._compile_env()
    assert not Path(oracle_path).exists()


def test_oracle_helper_normalizes_whitespace_and_hashes_normalized_value(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    pipeline = _pipeline(tmp_path)
    goal = _oracle_goal_file(tmp_path)
    raw_statement = "0    =\t0"
    monkeypatch.setattr(
        agentic_pipeline.subprocess, "run",
        lambda *args, **kwargs: _fake_lean_result(
            stdout=f"qed_goal : {raw_statement}   \n",
        ),
    )

    ok, reason, report = pipeline._lean_elaborated_statement_oracle(
        str(goal), "qed_goal",
    )

    assert (ok, reason) == (True, "")
    assert report is not None
    assert report["statement"] == "0 = 0"
    assert report["statement_hash"] == hashlib.sha256(b"0 = 0").hexdigest()
    assert report["statement_hash"] != hashlib.sha256(
        raw_statement.encode("utf-8")
    ).hexdigest()
    assert not Path(str(goal) + ".oracle.lean").exists()


@pytest.mark.parametrize(
    ("fake_result", "expected_reason"),
    [
        (_fake_lean_result(returncode=1, stdout="qed_goal : 0 = 0\n"),
         "did not compile"),
        (_fake_lean_result(stdout=""), "no #check line"),
        (_fake_lean_result(stdout="other_goal : 0 = 0\n"), "no #check line"),
        (_fake_lean_result(stdout="qed_goal : 0 = 0\nqed_goal : 1 = 1\n"),
         "ambiguous"),
        (_fake_lean_result(stdout="qed_goal :   \n"),
         "empty elaborated statement"),
    ],
)
def test_oracle_helper_fail_closed_cases(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    fake_result,
    expected_reason: str,
) -> None:
    pipeline = _pipeline(tmp_path)
    goal = _oracle_goal_file(tmp_path)
    monkeypatch.setattr(
        agentic_pipeline.subprocess, "run",
        lambda *args, **kwargs: fake_result,
    )

    ok, reason, report = pipeline._lean_elaborated_statement_oracle(
        str(goal), "qed_goal",
    )

    assert ok is False
    assert report is None
    assert expected_reason in reason
    assert not Path(str(goal) + ".oracle.lean").exists()


def test_oracle_helper_fails_closed_on_timeout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    pipeline = _pipeline(tmp_path)
    goal = _oracle_goal_file(tmp_path)

    def _timeout(*args, **kwargs):
        raise agentic_pipeline.subprocess.TimeoutExpired(
            cmd="lean", timeout=pipeline.lean_compile_timeout,
        )

    monkeypatch.setattr(agentic_pipeline.subprocess, "run", _timeout)

    ok, reason, report = pipeline._lean_elaborated_statement_oracle(
        str(goal), "qed_goal",
    )

    assert ok is False
    assert report is None
    assert "timed out" in reason
    assert not Path(str(goal) + ".oracle.lean").exists()


def test_build_statement_binding_fails_closed_without_theorem_header() -> None:
    node, free_vars = _parse("0 = 0")
    with pytest.raises(ValueError):
        build_statement_binding(
            "0 = 0", node, "def helper := 1\n", "Nat", free_vars, [],
        )


def test_minimal_real_run_reports_binding_and_clean_axiom_report(tmp_path: Path) -> None:
    trace_path = tmp_path / "traces.json"
    artifact_path = tmp_path / "output.lean"
    pipeline = _pipeline(tmp_path)

    result = pipeline.run("0 = 0")

    assert result["success"] is True, result.get("error")
    for field in _BINDING_FIELDS:
        assert field in result, f"missing binding field {field!r}"

    node, free_vars = _parse("0 = 0")
    canonical = ast_to_lean(node)
    assert canonical is not None
    assert result["statement_canonical"] == canonical
    assert result["statement_hash"] == hashlib.sha256(
        canonical.encode("utf-8")
    ).hexdigest()
    assert result["free_vars"] == free_vars
    assert isinstance(result["inferred_type"], str) and result["inferred_type"]
    assert isinstance(result["denominator_assumptions"], list)
    assert isinstance(result["positivity_assumptions"], list)
    assert result["binders"] == ""
    assert result["generated_statement"] == "0 = 0"
    assert result["input_ast_hash"] == hashlib.sha256(
        canonical_form(node).encode("utf-8")
    ).hexdigest()
    assert isinstance(result["lean_elaborated_statement"], str)
    assert result["lean_elaborated_statement"]
    assert result["lean_elaborated_statement_hash"] == hashlib.sha256(
        result["lean_elaborated_statement"].encode("utf-8")
    ).hexdigest()

    proof_source = result["lean_code"]
    assert result["proof_sha256"] == hashlib.sha256(
        proof_source.encode("utf-8")
    ).hexdigest()
    artifact_source = artifact_path.read_text(encoding="utf-8")
    assert artifact_source == proof_source
    assert hashlib.sha256(
        artifact_source.encode("utf-8")
    ).hexdigest() == result["proof_sha256"]

    report = result["axiom_report"]
    assert isinstance(report, dict)
    assert report["target"] == "qed_goal"
    assert report["clean"] is True
    assert isinstance(report["axioms"], list)
    assert set(report["axioms"]) <= ALLOWED_AXIOMS
    assert isinstance(report["raw_line"], str) and report["raw_line"].strip()
    assert "qed_goal" in report["raw_line"]
    assert trace_path.exists()
    trace = json.loads(trace_path.read_text(encoding="utf-8"))
    for field in _BINDING_FIELDS:
        assert field in trace
        assert trace[field] == result[field]


def test_artifact_guard_repository_root_is_the_module_directory():
    """Pin the default artifact root used by preserved_artifact()."""
    import artifact_guard
    from pathlib import Path as _Path
    assert artifact_guard.repository_root() == _Path(artifact_guard.__file__).resolve().parent
