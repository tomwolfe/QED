"""Fail-closed tests for the generic multi-theorem axiom audit."""
from __future__ import annotations

import sys
from pathlib import Path

from axiom_audit import (
    ALLOWED_AXIOMS,
    audit_file,
    check_reports,
    parse_axiom_reports,
)

QED_ROOT = Path(__file__).resolve().parent


def _audit(tmp_path: Path, source: str):
    target = tmp_path / "Sample.lean"
    target.write_text(source, encoding="utf-8")
    return audit_file(target, repo_root=QED_ROOT, timeout=180)


def test_clean_multi_theorem_file(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "theorem clean_a : 1 = 1 := rfl\n"
        "theorem clean_b (n : Nat) : n + 0 = n := rfl\n",
    )
    assert result["ok"] is True, result["violations"]
    assert result["declarations"] == ["clean_a", "clean_b"]
    assert set(result["reports"]) == {"clean_a", "clean_b"}
    for axioms in result["reports"].values():
        assert set(axioms) <= ALLOWED_AXIOMS


def test_file_with_one_sorry_theorem_fails_closed(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "theorem clean_a : 1 = 1 := rfl\n"
        "theorem sorry_t : 1 = 1 := by sorry\n",
    )
    assert result["ok"] is False
    assert any(
        v.startswith(("forbidden_source_tokens", "sorry_dependent"))
        for v in result["violations"]
    ), result["violations"]


def test_missing_axiom_report_fails_closed() -> None:
    output = "'a' depends on axioms: [propext]\n"
    reports, missing = parse_axiom_reports(output, ["a", "b"])
    assert reports == {"a": ["propext"]}
    assert missing == ["b"]
    violations = check_reports({"a": ["propext"]}, ["a", "b"])
    assert "missing_report:b" in violations


def test_missing_report_from_compiler_fails_closed(tmp_path: Path) -> None:
    fake_lean = tmp_path / "fake_lean.py"
    fake_lean.write_text(
        "import sys\n"
        "if '--version' in sys.argv:\n"
        "    print('Lean (fake)')\n"
        "    raise SystemExit(0)\n"
        "print(\"'a' does not depend on any axioms\")\n",
        encoding="utf-8",
    )
    target = tmp_path / "Missing.lean"
    target.write_text(
        "theorem a : 1 = 1 := rfl\n"
        "theorem b : 1 = 1 := rfl\n",
        encoding="utf-8",
    )
    result = audit_file(
        target,
        repo_root=QED_ROOT,
        lean_cmd=[sys.executable, str(fake_lean)],
        timeout=60,
    )
    assert result["ok"] is False
    assert result["declarations"] == ["a", "b"]
    assert "b" in result["missing_reports"]
    assert "missing_report:b" in result["violations"]


def test_unapproved_axiom_fails_closed(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "axiom evil : False\n"
        "theorem uses_evil : False := evil\n",
    )
    assert result["ok"] is False
    assert any(
        v == "unapproved_axiom:uses_evil:evil" for v in result["violations"]
    ), result["violations"]


def test_non_compiling_file_fails_closed(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "theorem broken : 1 = := by rfl\n",
    )
    assert result["ok"] is False
    assert any(
        v.startswith(("compile_failed", "compile_error_in_output"))
        for v in result["violations"]
    ), result["violations"]


def test_admit_injection_fails_closed(tmp_path: Path) -> None:
    result = _audit(
        tmp_path,
        "theorem admitted : 1 = 1 := by admit\n",
    )
    assert result["ok"] is False
    assert any(
        v.startswith("forbidden_source_tokens") and "admit" in v
        for v in result["violations"]
    ), result["violations"]


def test_statement_drift_fails_closed(tmp_path: Path) -> None:
    from claim_binding import statement_hash

    # The claim was registered for `1 = 1`; the file now proves `2 = 2`
    # under the same theorem name. Even though the proof is real and
    # sorry-free, accepting it for the old claim would be unsound.
    registered = statement_hash("theorem drift_t : 1 = 1")
    result = audit_file(
        _write(tmp_path, "theorem drift_t : 2 = 2 := rfl\n"),
        repo_root=QED_ROOT,
        timeout=180,
        expected_claims={"drift_t": registered},
    )
    assert result["ok"] is False
    assert "statement_drift:drift_t" in result["violations"]
    assert result["claim_bindings"][0]["statement_hash_ok"] is False


def _write(tmp_path: Path, source: str) -> Path:
    target = tmp_path / "Drift.lean"
    target.write_text(source, encoding="utf-8")
    return target


def test_matching_statement_hash_and_claim_id_are_recorded(tmp_path: Path) -> None:
    from claim_binding import statement_hash

    source = "theorem bound_t : 1 = 1 := rfl\n"
    digest = statement_hash("theorem bound_t : 1 = 1")
    target = tmp_path / "Bound.lean"
    target.write_text(source, encoding="utf-8")
    result = audit_file(
        target,
        repo_root=QED_ROOT,
        timeout=180,
        expected_claims={
            "bound_t": {"claim_id": "QED-BOUND", "statement_hash": digest}
        },
    )
    assert result["ok"] is True, result["violations"]
    assert result["claim_bindings"] == [{
        "claim_id": "QED-BOUND",
        "theorem": "bound_t",
        "expected_statement_hash": digest,
        "actual_statement_hash": digest,
        "statement_hash_ok": True,
    }]


def test_missing_or_unclaimed_theorem_fails_closed(tmp_path: Path) -> None:
    from claim_binding import statement_hash

    target = tmp_path / "Two.lean"
    target.write_text(
        "theorem a : 1 = 1 := rfl\n"
        "theorem b : 1 = 1 := rfl\n",
        encoding="utf-8",
    )
    result = audit_file(
        target,
        repo_root=QED_ROOT,
        timeout=180,
        expected_claims={
            "a": statement_hash("theorem a : 1 = 1"),
            "missing": statement_hash("theorem missing : 1 = 1"),
        },
    )
    assert result["ok"] is False
    assert "missing_claim:missing" in result["violations"]
    assert "unclaimed_theorem:b" in result["violations"]


def test_artifact_guard_covers_export_and_audit_files(tmp_path: Path) -> None:
    from artifact_guard import ADDITIONAL_ARTIFACT_NAMES, preserved_artifact

    export = tmp_path / "AureliusExport.lean"
    audit = tmp_path / "aurelius_export_axioms.json"
    export.write_text("ORIGINAL\n", encoding="utf-8")
    audit.write_text("{\"ok\": true}\n", encoding="utf-8")
    with preserved_artifact(tmp_path):
        export.write_text("DIRTIED\n", encoding="utf-8")
        audit.write_text("{\"ok\": false}\n", encoding="utf-8")
    assert export.read_text(encoding="utf-8") == "ORIGINAL\n"
    assert audit.read_text(encoding="utf-8") == "{\"ok\": true}\n"
    assert {"AureliusExport.lean", "aurelius_export_axioms.json"} <= set(
        ADDITIONAL_ARTIFACT_NAMES)


# ---------------------------------------------------------------------------
# claim_binding.py behavioral coverage tests (mutation hardening).
# ---------------------------------------------------------------------------

def test_claim_binding_strip_comments_preserves_line_count() -> None:
    from claim_binding import strip_comments
    src = "line1\n/- block\nstill block -/\nline4 -- tail\nline5\n"
    out = strip_comments(src)
    assert out.count("\n") == src.count("\n")
    assert "block" not in out and "tail" not in out
    assert out.splitlines()[0] == "line1"
    assert out.splitlines()[3] == "line4 "


def test_claim_binding_namespace_map_handles_nested_and_end_names() -> None:
    from claim_binding import _namespace_map
    src = (
        "theorem top : 1 = 1 := by rfl\n"       # line 0: ()
        "namespace A.B\n"                          # line 1: ()
        "theorem t : 1 = 1 := by rfl\n"          # line 2: (A,B)
        "end B\n"                                  # line 3: (A,B)
        "theorem u : 1 = 1 := by rfl\n"          # line 4: (A,)
        "end A.B\n"                                # line 5: (A,) -- name not in stack; no-op
        "theorem mid : 1 = 1 := by rfl\n"        # line 6: (A,)
        "end A\n"                                  # line 7: (A,)
        "theorem after : 1 = 1 := by rfl\n"      # line 8: ()
    )
    stacks = _namespace_map(src)
    assert stacks[0] == ()
    assert stacks[2] == ("A", "B")
    assert stacks[4] == ("A",)
    assert stacks[6] == ("A",)
    assert stacks[8] == ()
    full = (
        "namespace A.B\n"
        "theorem t : 1 = 1 := by rfl\n"
        "end A.B\n"
        "theorem out : 1 = 1 := by rfl\n"
    )
    assert _namespace_map(full)[3] == ()


def test_claim_binding_discover_statements_line_numbers_and_raw_qualified_name() -> None:
    from claim_binding import discover_statements, statement_hashes
    src = (
        "\n"
        "namespace A\n"
        "theorem A.t : 1 = 1 := by rfl\n"
        "theorem u : 2 = 2 := by rfl\n"
        "end A\n"
        "theorem no_proof : 3 = 3\n"
        "theorem next : 4 = 4 := by rfl\n"
    )
    found = discover_statements(src)
    assert found["A.t"]["line"] == 3
    assert found["A.t"]["name"] == "A.t"
    assert found["A.u"]["line"] == 4
    assert found["no_proof"]["line"] == 6
    assert found["next"]["line"] == 7
    assert statement_hashes(src) == {
        n: rec["statement_hash"] for n, rec in found.items()
    }


def test_claim_binding_load_claims_json_and_yaml_and_errors(tmp_path) -> None:
    import json
    from claim_binding import load_claims
    jp = tmp_path / "claims.json"
    jp.write_text(json.dumps({"claims": [{"claim_id": "C1", "theorem": "t"}]}))
    assert load_claims(jp) == [{"claim_id": "C1", "theorem": "t"}]
    yp = tmp_path / "claims.yaml"
    yp.write_text("claims:\n  - claim_id: C2\n    theorem: u\n")
    assert load_claims(yp) == [{"claim_id": "C2", "theorem": "u"}]
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps({"claims": "not-a-list"}))
    import pytest as _pytest
    with _pytest.raises(ValueError):
        load_claims(bad)


def test_claim_binding_claims_for_source_filtering_paths_and_errors(tmp_path, monkeypatch) -> None:
    from claim_binding import claims_for_source
    lean = tmp_path / "Export.lean"
    lean.write_text("theorem t : 1 = 1 := by rfl\n")
    target = str(lean)
    base = tmp_path / "sub"
    base.mkdir()
    claims = [
        {"claim_id": "C1", "theorem": "t", "source": target},
        {"claim_id": "C2", "theorem": "u", "source": "elsewhere/Export.lean"},
        {"claim_id": "C3", "theorem": "v"},  # missing source ignored
        {"claim_id": "C1", "theorem": "dup", "source": target},
    ]
    selected = claims_for_source(claims, lean, claim_id="C1")
    assert set(selected) == {"t", "dup"}
    assert selected["t"]["claim_id"] == "C1"

    # Relative path resolved against cwd.
    monkeypatch.chdir(tmp_path)
    rel = claims_for_source(
        [{"claim_id": "R", "theorem": "rel", "source": "Export.lean"}],
        lean,
    )
    assert set(rel) == {"rel"}

    # Suffix match for workspace-rooted source path in clean-room checkout.
    suffix = claims_for_source(
        [{"claim_id": "S", "theorem": "suffix", "source": "QED/Export.lean"}],
        lean,
    )
    assert set(suffix) == {"suffix"}

    # Non-matching source is ignored; missing theorem on a matching claim fails closed.
    assert claims_for_source(
        [{"claim_id": "N", "theorem": "n", "source": "QED/Other.lean"}],
        lean,
    ) == {}
    import pytest as _pytest
    with _pytest.raises(ValueError):
        claims_for_source(
            [{"claim_id": "M", "source": "QED/Export.lean"}], lean)


def test_claim_binding_strip_comments_multiline_block_and_line_comments() -> None:
    from claim_binding import strip_comments
    src = (
        "first -- tail\n"
        "/- one\n"
        "two\n"
        "three\n"
        "four -/\n"
        "last\n"
    )
    out = strip_comments(src)
    assert out.count("\n") == src.count("\n") == 6
    assert len(out.splitlines()) == len(src.splitlines()) == 6
    assert out.splitlines()[0] == "first "
    assert out.splitlines()[-1] == "last"
    assert "one" not in out and "tail" not in out


def test_claim_binding_namespace_map_dotted_end_and_bare_pop() -> None:
    from claim_binding import _namespace_map
    src = (
        "namespace A.B\n"
        "theorem in_ab : 1 = 1 := by rfl\n"
        "end A\n"
        "theorem out_ab : 1 = 1 := by rfl\n"
        "namespace C.D\n"
        "theorem in_cd : 1 = 1 := by rfl\n"
        "end D\n"
        "theorem in_c : 1 = 1 := by rfl\n"
        "end\n"
        "theorem out_c : 1 = 1 := by rfl\n"
        "namespace E\n"
        "theorem in_e : 1 = 1 := by rfl\n"
        "end E\n"
        "theorem out_e : 1 = 1 := by rfl\n"
    )
    stacks = _namespace_map(src)
    assert stacks[1] == ("A", "B")
    assert stacks[2] == ("A", "B")
    assert stacks[3] == ()
    assert stacks[5] == ("C", "D")
    assert stacks[6] == ("C", "D")
    assert stacks[7] == ("C",)
    assert stacks[8] == ("C",)
    assert stacks[9] == ()
    assert stacks[11] == ("E",)
    assert stacks[12] == ("E",)
    assert stacks[13] == ()


def test_claim_binding_normalize_statement_whitespace() -> None:
    from claim_binding import normalize_statement
    assert normalize_statement(
        " \t theorem  foo :\n\n\t1  =  1\t:= by rfl \n"
    ) == "theorem foo : 1 = 1 := by rfl"
    assert normalize_statement("\n\r\t a \t b \n") == "a b"
    assert normalize_statement(" \t\n ") == ""


def test_claim_binding_discover_statements_edge_cases() -> None:
    from claim_binding import discover_statements, statement_hash
    src = (
        "theorem first : 0 = 0 := by rfl\n"          # line 1
        "\n"
        "\n"
        "\n"
        "/- c1\n"
        "c2\n"
        "c3 -/\n"
        "lemma second : 1 = 1 := by rfl\n"            # line 8
        "namespace Outer.Inner\n"
        "theorem InnerX : 2 = 2 := by rfl\n"          # line 10
        "theorem Inner : 3 = 3 := by rfl\n"           # line 11
        "theorem Inner.raw : 4 = 4 := by rfl\n"       # line 12
        "end Outer.Inner\n"
        "theorem Outer.qual : 5 = 5 := by rfl\n"      # line 14
        "theorem dup : 6 = 6 := by rfl\n"             # line 15
        "theorem dup : 7 = 7 := by rfl\n"             # line 16
        "theorem no_proof : 8 = 8\n"                  # line 17
        "lemma eof_decl : 9 = 9\n"                    # line 18
    )
    found = discover_statements(src)
    assert set(found) == {
        "first", "second", "Outer.Inner.InnerX", "Outer.Inner.Inner",
        "Inner.raw", "Outer.qual", "dup", "no_proof", "eof_decl",
    }
    assert found["first"]["line"] == 1
    assert found["first"]["kind"] == "theorem"
    assert found["first"]["statement"] == "theorem first : 0 = 0"
    assert found["first"]["statement_hash"] == statement_hash(
        "theorem first : 0 = 0")
    assert found["second"]["line"] == 8
    assert found["second"]["kind"] == "lemma"
    assert found["second"]["statement"] == "lemma second : 1 = 1"
    assert found["Outer.Inner.InnerX"]["line"] == 10
    assert found["Outer.Inner.InnerX"]["name"] == "Outer.Inner.InnerX"
    assert found["Outer.Inner.Inner"]["name"] == "Outer.Inner.Inner"
    assert found["Inner.raw"]["name"] == "Inner.raw"
    assert found["Outer.qual"]["name"] == "Outer.qual"
    assert found["dup"]["line"] == 15
    assert found["dup"]["statement"] == "theorem dup : 6 = 6"
    assert found["no_proof"]["line"] == 17
    assert found["no_proof"]["kind"] == "theorem"
    assert found["no_proof"]["statement"] == "theorem no_proof : 8 = 8"
    assert found["eof_decl"]["line"] == 18
    assert found["eof_decl"]["kind"] == "lemma"
    assert found["eof_decl"]["statement"] == "lemma eof_decl : 9 = 9"


def test_claim_binding_load_claims_uppercase_json_and_value_errors(
        tmp_path, monkeypatch) -> None:
    import json
    import pytest as _pytest
    import yaml
    from claim_binding import load_claims
    upper = tmp_path / "CLAIMS.JSON"
    payload = [{"claim_id": "J", "theorem": "t"}]
    upper.write_text(json.dumps({"claims": payload}))

    def _forbid_yaml(*args, **kwargs):
        raise AssertionError("yaml parser used for JSON suffix")

    monkeypatch.setattr(yaml, "safe_load", _forbid_yaml)
    assert load_claims(upper) == payload

    array = tmp_path / "array.json"
    array.write_text("[]")
    with _pytest.raises(ValueError) as exc_array:
        load_claims(array)
    assert "expected a 'claims:' list" in str(exc_array.value)

    missing = tmp_path / "missing.json"
    missing.write_text(json.dumps({"other": []}))
    with _pytest.raises(ValueError) as exc_missing:
        load_claims(missing)
    assert "expected a 'claims:' list" in str(exc_missing.value)


def test_claim_binding_claims_for_source_windows_and_bare_name(
        tmp_path, monkeypatch) -> None:
    import pytest as _pytest
    from claim_binding import claims_for_source
    lean = tmp_path / "Window.lean"
    lean.write_text("theorem t : 1 = 1 := by rfl\n")
    win = claims_for_source(
        [{"claim_id": "W", "theorem": "w",
          "source": "QED\\sub\\Window.lean"}],
        lean,
    )
    assert set(win) == {"w"}

    other = tmp_path / "other"
    other.mkdir()
    monkeypatch.chdir(other)
    bare = claims_for_source(
        [{"claim_id": "B", "theorem": "b", "source": "Window.lean"}],
        lean,
    )
    assert set(bare) == {"b"}
    assert claims_for_source(
        [{"claim_id": "B", "theorem": "b", "source": "Window.lean"}],
        lean,
        claim_id="OTHER",
    ) == {}
    with _pytest.raises(ValueError, match="claim missing theorem"):
        claims_for_source(
            [{"claim_id": "M", "source": "QED\\Window.lean"}], lean)


def test_claim_binding_discover_statements_single_line_no_trailing_newline() -> None:
    from claim_binding import discover_statements
    found = discover_statements("theorem solo : 1 = 1 := by rfl")
    assert set(found) == {"solo"}
    assert found["solo"]["line"] == 1
    assert found["solo"]["kind"] == "theorem"
    assert found["solo"]["statement"] == "theorem solo : 1 = 1"


def test_claim_binding_discover_statements_binary_search_line_numbers() -> None:
    from claim_binding import discover_statements
    lines = [
        "theorem d1 : 1 = 1 := by rfl",          # line 1
        "theorem d2 : 2 = 2 := by rfl",          # line 2
        "theorem d3 : 3 = 3 := by rfl",          # line 3
        "",                                      # line 4
        "/- block comment start",                # line 5
        "   still in block comment -/",          # line 6
        "theorem d4 : 4 = 4 := by rfl",          # line 7
        "",                                      # line 8
        "-- line comment gap",                   # line 9
        "",                                      # line 10
        "/- second block",                       # line 11
        "   comment body",                       # line 12
        "   spans several lines -/",             # line 13
        "",                                      # line 14
        "theorem d5 : 5 = 5 := by rfl",          # line 15
        "",                                      # line 16
        "",                                      # line 17
        "-- another gap comment",                # line 18
        "",                                      # line 19
        "",                                      # line 20
        "-- pre d6 comment",                     # line 21
        "",                                      # line 22
        "theorem d6 : 6 = 6 := by rfl",          # line 23
        "theorem d7 : 7 = 7 := by rfl",          # line 24
    ]
    assert len(lines) == 24
    found = discover_statements("\n".join(lines))
    assert set(found) == {"d1", "d2", "d3", "d4", "d5", "d6", "d7"}
    assert found["d1"]["line"] == 1
    assert found["d2"]["line"] == 2
    assert found["d3"]["line"] == 3
    assert found["d4"]["line"] == 7
    assert found["d5"]["line"] == 15
    assert found["d6"]["line"] == 23
    assert found["d7"]["line"] == 24


def test_claim_binding_claims_for_source_requires_slash_boundary(
        tmp_path, monkeypatch) -> None:
    from claim_binding import claims_for_source
    lean = tmp_path / "Export.lean"
    lean.write_text("theorem t : 1 = 1 := by rfl\n")
    monkeypatch.chdir(tmp_path)
    for source in (
        "prefixExport.lean",
        "NotExport.lean",
        "QED/prefixExport.lean",
    ):
        assert claims_for_source(
            [{"claim_id": "X", "theorem": "x", "source": source}],
            lean,
        ) == {}
    suffix = claims_for_source(
        [{"claim_id": "S", "theorem": "suffix", "source": "QED/Export.lean"}],
        lean,
    )
    assert set(suffix) == {"suffix"}


def test_claim_binding_docstrings_are_present() -> None:
    import claim_binding
    assert claim_binding.__doc__ and claim_binding.__doc__.strip()
    for name in (
        "strip_comments",
        "_namespace_map",
        "normalize_statement",
        "discover_statements",
        "load_claims",
        "claims_for_source",
    ):
        doc = getattr(claim_binding, name).__doc__
        assert doc and doc.strip()


# ---------------------------------------------------------------------------
# axiom_audit.py helper/CLI coverage (clean mutation hardening).
# ---------------------------------------------------------------------------

def test_default_lean_env_and_cmd_helpers(tmp_path, monkeypatch) -> None:
    import axiom_audit as aa
    root = tmp_path / "repo"
    (root / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
    p1 = root / ".lake" / "packages" / "p1" / ".lake" / "build" / "lib" / "lean"
    p2 = root / ".lake" / "packages" / "p2" / ".lake" / "build" / "lib" / "lean"
    p1.mkdir(parents=True)
    p2.mkdir(parents=True)
    monkeypatch.setenv("LEAN_PATH", "prevpath")
    env = aa._default_lean_env(root)
    parts = env["LEAN_PATH"].split(aa.os.pathsep)
    assert parts[0] == str(root / ".lake" / "build" / "lib" / "lean")
    assert str(p1) in parts and str(p2) in parts
    assert parts[-1] == "prevpath"
    monkeypatch.delenv("LEAN_PATH", raising=False)
    env2 = aa._default_lean_env(root)
    assert not env2["LEAN_PATH"].endswith(aa.os.pathsep)

    def _which(mapping):
        return lambda name: mapping.get(name)
    monkeypatch.setattr(aa.shutil, "which", _which({"lean": "/bin/lean"}))
    assert aa._default_lean_cmd() == ["/bin/lean"]
    monkeypatch.setattr(aa.shutil, "which", _which({"elan": "/bin/elan"}))
    assert aa._default_lean_cmd() == ["elan", "show", "lean"]
    monkeypatch.setattr(aa.shutil, "which", _which({}))
    assert aa._default_lean_cmd() == ["lean"]


def test_discover_declarations_and_toolchain_version(monkeypatch, tmp_path) -> None:
    import types
    import axiom_audit as aa
    assert aa.discover_declarations(
        "theorem a : 1 = 1 := rfl\nlemma b : 2 = 2 := rfl\n") == ["a", "b"]
    calls = []
    def fake_run(cmd, **kwargs):
        calls.append((cmd, kwargs))
        return types.SimpleNamespace(returncode=0, stdout="Lean 4.33", stderr="")
    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    assert aa._toolchain_version(tmp_path, ["lean"], {"X": "1"}) == "Lean 4.33"
    assert calls[0][0] == ["lean", "--version"]
    assert calls[0][1]["text"] is True
    assert calls[0][1]["env"] == {"X": "1"}
    monkeypatch.setattr(aa.subprocess, "run",
                        lambda *a, **k: types.SimpleNamespace(returncode=1, stdout="", stderr="bad"))
    assert aa._toolchain_version(tmp_path, ["lean"], {}) is None
    monkeypatch.setattr(aa.subprocess, "run",
                        lambda *a, **k: types.SimpleNamespace(returncode=0, stdout="", stderr="errout"))
    assert aa._toolchain_version(tmp_path, ["lean"], {}) == "errout"
    def raise_os(*a, **k):
        raise OSError("no lean")
    monkeypatch.setattr(aa.subprocess, "run", raise_os)
    assert aa._toolchain_version(tmp_path, ["lean"], {}) is None


def test_audit_file_no_declarations_and_maybe_write(tmp_path, monkeypatch) -> None:
    import axiom_audit as aa
    target = tmp_path / "Empty.lean"
    target.write_text("def x := 1\n", encoding="utf-8")
    out = tmp_path / "nested" / "deeper" / "audit.json"
    result = audit_file(target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}, write_json=out)
    assert result["ok"] is False
    assert "no_declarations" in result["violations"]
    text = out.read_text(encoding="utf-8")
    import json as _json
    assert text == _json.dumps(result, indent=2, sort_keys=True) + "\n"
    # Second write to the same existing parent must succeed (exist_ok=True).
    result2 = audit_file(target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}, write_json=out)
    assert result2["ok"] is False
    assert out.read_text(encoding="utf-8") == _json.dumps(result2, indent=2, sort_keys=True) + "\n"


def test_audit_file_sorryax_warning_in_output(tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa
    target = tmp_path / "A.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' does not depend on any axioms\nsorryAx warning\n",
            stderr="",
        )
    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={})
    assert result["ok"] is False
    assert "sorryAx_in_output" in result["violations"]
    def fake_sorry_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' depends on axioms: [sorryAx]\nsorryAx warning\n",
            stderr="",
        )
    monkeypatch.setattr(aa.subprocess, "run", fake_sorry_run)
    result2 = audit_file(target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={})
    assert any(v.startswith("sorry_dependent:t") for v in result2["violations"])
    assert "sorryAx_in_output" not in result2["violations"]


def test_axiom_audit_main_cli_paths(tmp_path, monkeypatch, capsys) -> None:
    import axiom_audit as aa
    lean = tmp_path / "A.lean"
    lean.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    # Claims-binding errors fail closed
    bad = tmp_path / "bad.json"
    bad.write_text('{"claims": "not-list"}', encoding="utf-8")
    assert aa.main([str(lean), "--claims-file", str(bad)]) == 1
    empty = tmp_path / "empty.json"
    empty.write_text('{"claims": [{"claim_id": "C0", "theorem": "t", "source": "Other.lean"}]}', encoding="utf-8")
    assert aa.main([str(lean), "--claims-file", str(empty)]) == 1
    err_empty = capsys.readouterr().err
    assert "no registered claim matches" in err_empty
    dup = tmp_path / "dup.json"
    dup.write_text('{"claims": [{"claim_id": "C1", "theorem": "t", "source": "A.lean"}, {"claim_id": "C1", "theorem": "u", "source": "A.lean"}]}', encoding="utf-8")
    assert aa.main([str(lean), "--claims-file", str(dup), "--claim-id", "C1"]) == 1
    err_dup = capsys.readouterr().err
    assert "did not resolve to exactly one" in err_dup
    # audit_file success/failure branches
    monkeypatch.setattr(aa, "audit_file", lambda *a, **k: {"z": 1, "ok": True, "declarations": ["t"], "violations": [], "reports": {}})
    assert aa.main([str(lean)]) == 0
    out_ok = capsys.readouterr().out
    import json as _json2
    assert _json2.dumps({"z": 1, "ok": True, "declarations": ["t"], "violations": [], "reports": {}}, indent=2, sort_keys=True) in out_ok
    assert '"ok": true' in out_ok and "AXIOM AUDIT OK" in out_ok
    monkeypatch.setattr(aa, "audit_file", lambda *a, **k: {"ok": False, "declarations": ["t"], "violations": ["bad_reason"], "reports": {}})
    assert aa.main([str(lean)]) == 1
    captured = capsys.readouterr()
    assert '"ok": false' in captured.out
    assert "AXIOM AUDIT FAILED: bad_reason" in captured.err


# ---------------------------------------------------------------------------
# axiom_audit.py operator-v2 survivor hardening tests.
# ---------------------------------------------------------------------------

def test_axiom_audit_docstrings_and_allowed_axioms_exact() -> None:
    import axiom_audit as aa
    assert aa.__doc__ and aa.__doc__.strip()
    for name in (
        "_default_lean_env",
        "discover_declarations",
        "parse_axiom_reports",
        "check_reports",
        "audit_file",
    ):
        doc = getattr(aa, name).__doc__
        assert doc and doc.strip()
    assert isinstance(aa.ALLOWED_AXIOMS, frozenset)
    assert aa.ALLOWED_AXIOMS == frozenset(
        {"propext", "Classical.choice", "Quot.sound"}
    )


def test_default_lean_env_exact_parts_and_prev_path(tmp_path, monkeypatch) -> None:
    import axiom_audit as aa
    root = tmp_path / "repo"
    base = root / ".lake" / "build" / "lib" / "lean"
    p1 = root / ".lake" / "packages" / "alpha" / ".lake" / "build" / "lib" / "lean"
    p2 = root / ".lake" / "packages" / "zeta" / ".lake" / "build" / "lib" / "lean"
    skip_pkg = root / ".lake" / "packages" / "beta"
    base.mkdir(parents=True)
    p1.mkdir(parents=True)
    p2.mkdir(parents=True)
    skip_pkg.mkdir(parents=True)
    expected = [str(base), str(p1), str(p2)]

    monkeypatch.delenv("LEAN_PATH", raising=False)
    env = aa._default_lean_env(root)
    assert env["LEAN_PATH"] == aa.os.pathsep.join(expected)

    monkeypatch.setenv("LEAN_PATH", "/prev/path")
    env_prev = aa._default_lean_env(root)
    assert env_prev["LEAN_PATH"] == aa.os.pathsep.join(
        expected + ["/prev/path"]
    )


def test_parse_axiom_reports_regexes_and_check_reports_exact_violations() -> None:
    output = (
        "'quoted' depends on axioms: [Quot.sound, propext, Quot.sound]\n"
        "unquoted depends on axioms: [Classical.choice,  propext ]\n"
        '"double" does not depend on any axioms\n'
        "noax does not depend on any axioms\n"
    )
    reports, missing = parse_axiom_reports(
        output, ["quoted", "unquoted", "double", "noax", "absent"]
    )
    assert reports == {
        "quoted": ["Quot.sound", "propext"],
        "unquoted": ["Classical.choice", "propext"],
        "double": [],
        "noax": [],
    }
    assert missing == ["absent"]

    violations = check_reports(
        {
            "a": ["propext", "evil"],
            "s": ["sorryAx"],
            "ok": ["Classical.choice", "Quot.sound", "propext"],
        },
        ["a", "s", "ok", "gone"],
    )
    assert violations == [
        "unapproved_axiom:a:evil",
        "sorry_dependent:s:sorryAx",
        "missing_report:gone",
    ]
    assert check_reports({"ok": ["propext"]}, ["ok"]) == []


def test_toolchain_version_timeout_argument_and_failures(
        monkeypatch, tmp_path) -> None:
    import subprocess
    import types
    import axiom_audit as aa
    calls = []

    def fake_run(cmd, **kwargs):
        calls.append((cmd, kwargs))
        return types.SimpleNamespace(
            returncode=0, stdout="  Lean 4.99 \n", stderr="ignored"
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    assert aa._toolchain_version(tmp_path, ["lean"], {"E": "1"}) == "Lean 4.99"
    assert calls[0][0] == ["lean", "--version"]
    assert calls[0][1]["timeout"] == 120
    assert calls[0][1]["cwd"] == str(tmp_path)
    assert calls[0][1]["capture_output"] is True
    assert calls[0][1]["text"] is True
    assert calls[0][1]["env"] == {"E": "1"}

    monkeypatch.setattr(
        aa.subprocess, "run",
        lambda *a, **k: types.SimpleNamespace(
            returncode=0, stdout="", stderr=" fallback \n"
        ),
    )
    assert aa._toolchain_version(tmp_path, ["lean"], {}) == "fallback"

    monkeypatch.setattr(
        aa.subprocess, "run",
        lambda *a, **k: types.SimpleNamespace(
            returncode=1, stdout="x", stderr="y"
        ),
    )
    assert aa._toolchain_version(tmp_path, ["lean"], {}) is None

    for exc in (
        OSError("bad"),
        subprocess.TimeoutExpired(cmd=["lean"], timeout=120),
    ):
        def raiser(*a, _exc=exc, **k):
            raise _exc
        monkeypatch.setattr(aa.subprocess, "run", raiser)
        assert aa._toolchain_version(tmp_path, ["lean"], {}) is None


def test_audit_file_shape_and_instrumentation_with_mocked_compile(
        tmp_path, monkeypatch) -> None:
    import hashlib
    import types
    import axiom_audit as aa
    from claim_binding import discover_statements

    source = "theorem t : 1 = 1 := rfl\n"
    target = tmp_path / "Shape.lean"
    target.write_text(source, encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")
    seen = {}

    def fake_run(cmd, **kwargs):
        assert cmd[0] == "lean"
        tmp = Path(cmd[1])
        seen["path"] = tmp
        seen["content"] = tmp.read_bytes().decode("utf-8")
        seen["bytes"] = tmp.read_bytes()
        seen["kwargs"] = kwargs
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' depends on axioms: [propext]\n",
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target,
        repo_root=tmp_path,
        lean_cmd=["lean"],
        lean_env={"X": "1"},
        timeout=42,
    )
    expected_instrumented = source + "\n" + "#print axioms t\n"
    assert seen["content"] == expected_instrumented
    assert seen["bytes"] == expected_instrumented.encode("utf-8")
    assert seen["path"].name.startswith(".axiom_audit_")
    assert seen["path"].name.endswith(".lean")
    assert seen["path"].parent == target.resolve().parent
    assert seen["kwargs"]["timeout"] == 42
    assert seen["kwargs"]["cwd"] == str(tmp_path.resolve())
    assert seen["kwargs"]["env"] == {"X": "1"}
    assert seen["kwargs"]["text"] is True
    assert seen["kwargs"]["capture_output"] is True
    assert not seen["path"].exists()

    assert set(result) == {
        "file",
        "sha256",
        "lean_cmd",
        "toolchain",
        "allowed_axioms",
        "declarations",
        "statements",
        "statement_hashes",
        "reports",
        "violations",
        "ok",
        "compile_exit_code",
        "compile_output_tail",
        "missing_reports",
    }
    assert result["file"] == str(target.resolve())
    assert result["sha256"] == hashlib.sha256(
        source.encode("utf-8")
    ).hexdigest()
    assert result["lean_cmd"] == ["lean"]
    assert result["toolchain"] == "Lean test"
    assert result["allowed_axioms"] == sorted(ALLOWED_AXIOMS)
    assert result["declarations"] == ["t"]
    statements = discover_statements(source)
    assert result["statements"] == statements
    assert result["statement_hashes"] == {
        name: rec["statement_hash"] for name, rec in statements.items()
    }
    assert result["reports"] == {"t": ["propext"]}
    assert result["missing_reports"] == []
    assert result["violations"] == []
    assert result["compile_exit_code"] == 0
    assert result["compile_output_tail"] == "'t' depends on axioms: [propext]\n"
    assert result["ok"] is True


def test_audit_file_no_declarations_shape_and_write_json(
        tmp_path, monkeypatch) -> None:
    import hashlib
    import json
    import axiom_audit as aa

    source = "def x := 1\n"
    target = tmp_path / "Empty.lean"
    target.write_text(source, encoding="utf-8")
    out = tmp_path / "out" / "audit.json"
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def no_compile(*a, **k):
        raise AssertionError("compile must not run with no declarations")

    monkeypatch.setattr(aa.subprocess, "run", no_compile)
    result = audit_file(
        target,
        repo_root=tmp_path,
        lean_cmd=["lean"],
        lean_env={},
        write_json=out,
    )
    assert set(result) == {
        "file",
        "sha256",
        "lean_cmd",
        "toolchain",
        "allowed_axioms",
        "declarations",
        "statements",
        "statement_hashes",
        "reports",
        "violations",
        "ok",
    }
    assert result["file"] == str(target.resolve())
    assert result["sha256"] == hashlib.sha256(source.encode("utf-8")).hexdigest()
    assert result["lean_cmd"] == ["lean"]
    assert result["toolchain"] == "Lean test"
    assert result["allowed_axioms"] == sorted(ALLOWED_AXIOMS)
    assert result["declarations"] == []
    assert result["statements"] == {}
    assert result["statement_hashes"] == {}
    assert result["reports"] == {}
    assert result["violations"] == ["no_declarations"]
    assert result["ok"] is False
    assert out.read_text(encoding="utf-8") == (
        json.dumps(result, indent=2, sort_keys=True) + "\n"
    )


def test_audit_file_expected_claims_bindings_and_mismatches(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa
    from claim_binding import statement_hash

    source = (
        "theorem a : 1 = 1 := rfl\n"
        "theorem b : 2 = 2 := rfl\n"
        "theorem c : 3 = 3 := rfl\n"
        "theorem drift_t : 2 = 2 := rfl\n"
    )
    target = tmp_path / "Claims.lean"
    target.write_text(source, encoding="utf-8")
    hash_a = statement_hash("theorem a : 1 = 1")
    hash_c = statement_hash("theorem c : 3 = 3")
    hash_drift = statement_hash("theorem drift_t : 1 = 1")
    hash_missing = statement_hash("theorem missing : 1 = 1")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout=(
                "'a' does not depend on any axioms\n"
                "'b' does not depend on any axioms\n"
                "'c' does not depend on any axioms\n"
                "'drift_t' does not depend on any axioms\n"
            ),
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target,
        repo_root=tmp_path,
        lean_cmd=["lean"],
        lean_env={},
        expected_claims={
            "a": {"claim_id": "C-A", "statement_hash": hash_a},
            "c": hash_c,
            "drift_t": {"statement_hash": hash_drift},
            "missing": {"claim_id": "C-M", "statement_hash": hash_missing},
        },
    )
    assert result["expected_claims"] == {
        "a": hash_a,
        "c": hash_c,
        "drift_t": hash_drift,
        "missing": hash_missing,
    }
    statements = result["statements"]
    assert result["claim_bindings"] == [
        {
            "claim_id": "C-A",
            "theorem": "a",
            "expected_statement_hash": hash_a,
            "actual_statement_hash": statements["a"]["statement_hash"],
            "statement_hash_ok": True,
        },
        {
            "claim_id": None,
            "theorem": "c",
            "expected_statement_hash": hash_c,
            "actual_statement_hash": statements["c"]["statement_hash"],
            "statement_hash_ok": True,
        },
        {
            "claim_id": None,
            "theorem": "drift_t",
            "expected_statement_hash": hash_drift,
            "actual_statement_hash": statements["drift_t"]["statement_hash"],
            "statement_hash_ok": False,
        },
        {
            "claim_id": "C-M",
            "theorem": "missing",
            "expected_statement_hash": hash_missing,
            "actual_statement_hash": None,
            "statement_hash_ok": False,
        },
    ]
    assert result["violations"] == [
        "statement_drift:drift_t",
        "missing_claim:missing",
        "unclaimed_theorem:b",
    ]
    assert result["ok"] is False


def test_audit_file_forbidden_tokens_and_output_tail_truncation(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    source = (
        "theorem t : 1 = 1 := by sorry\n"
        "theorem u : 1 = 1 := by admit\n"
    )
    target = tmp_path / "Tokens.lean"
    target.write_text(source, encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout=(
                "'t' does not depend on any axioms\n"
                "'u' does not depend on any axioms\n"
            ),
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    assert result["violations"] == ["forbidden_source_tokens:admit,sorry"]
    assert result["ok"] is False

    long_output = "x" * 5000 + "\n" + (
        "'t' does not depend on any axioms\n"
    )
    monkeypatch.setattr(
        aa.subprocess, "run",
        lambda *a, **k: types.SimpleNamespace(
            returncode=0, stdout=long_output, stderr=""
        ),
    )
    result_tail = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    assert len(result_tail["compile_output_tail"]) == 4000
    assert result_tail["compile_output_tail"] == long_output[-4000:]


def test_audit_file_compile_error_and_exit_violations(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    target = tmp_path / "Broken.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")
    stdout = "'t' does not depend on any axioms\n error: boom\n"

    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(returncode=2, stdout=stdout, stderr="")

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    assert result["compile_exit_code"] == 2
    assert result["compile_output_tail"] == stdout[-4000:]
    assert result["violations"] == [
        "compile_failed:exit_2",
        "compile_error_in_output",
    ]
    assert result["ok"] is False


def test_audit_file_compile_timeout_oserror_and_unlink_failure(
        tmp_path, monkeypatch) -> None:
    import subprocess
    import types
    import axiom_audit as aa

    target = tmp_path / "X.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def raise_timeout(*a, **k):
        raise subprocess.TimeoutExpired(cmd=["lean"], timeout=5)

    monkeypatch.setattr(aa.subprocess, "run", raise_timeout)
    timed = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    assert timed["compile_exit_code"] is None
    assert "compile_timeout" in timed["violations"]
    assert timed["reports"] == {}
    assert timed["missing_reports"] == ["t"]
    assert timed["violations"] == ["compile_timeout"]
    assert timed["ok"] is False

    def raise_oserror(*a, **k):
        raise OSError("boom")

    monkeypatch.setattr(aa.subprocess, "run", raise_oserror)
    oserr = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    assert oserr["compile_exit_code"] is None
    assert "compile_failed:oserror:boom" in oserr["violations"]
    assert oserr["violations"] == [
        "compile_failed:oserror:boom",
        "missing_report:t",
    ]
    assert oserr["ok"] is False

    def fake_ok_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' does not depend on any axioms\n",
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_ok_run)

    def raise_unlink(self, *a, **k):
        raise OSError("cleanup denied")

    monkeypatch.setattr(aa.Path, "unlink", raise_unlink)
    cleaned = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    assert cleaned["ok"] is True
    assert cleaned["reports"] == {"t": []}
    assert cleaned["violations"] == []


def test_maybe_write_none_and_nested_json(tmp_path) -> None:
    import json
    import axiom_audit as aa

    assert aa._maybe_write(None, {"a": 1}) is None
    out = tmp_path / "nested" / "deeper" / "out.json"
    assert not out.parent.exists()
    payload = {"z": 1, "a": {"b": [1, 2]}}
    aa._maybe_write(out, payload)
    assert out.parent.is_dir()
    text = out.read_text(encoding="utf-8")
    assert text.endswith("\n")
    assert text == json.dumps(payload, indent=2, sort_keys=True) + "\n"
    assert json.loads(text) == payload


def test_axiom_audit_main_cli_exact_messages(
        tmp_path, monkeypatch, capsys) -> None:
    import json
    import axiom_audit as aa

    lean = tmp_path / "A.lean"
    lean.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")

    unreadable = tmp_path / "missing-claims.json"
    assert aa.main([str(lean), "--claims-file", str(unreadable)]) == 1
    assert (
        "AXIOM AUDIT FAILED: claims binding error:"
        in capsys.readouterr().err
    )

    invalid = tmp_path / "invalid.json"
    invalid.write_text('{"claims": "not-list"}', encoding="utf-8")
    assert aa.main([str(lean), "--claims-file", str(invalid)]) == 1
    assert (
        "AXIOM AUDIT FAILED: claims binding error:"
        in capsys.readouterr().err
    )

    no_match = tmp_path / "no-match.json"
    no_match.write_text(
        json.dumps({"claims": [{
            "claim_id": "C0",
            "theorem": "t",
            "source": str(tmp_path / "Other.lean"),
        }]}),
        encoding="utf-8",
    )
    assert aa.main([str(lean), "--claims-file", str(no_match)]) == 1
    assert "no registered claim matches" in capsys.readouterr().err

    dup = tmp_path / "dup.json"
    dup.write_text(
        json.dumps({"claims": [
            {"claim_id": "C1", "theorem": "t", "source": str(lean)},
            {"claim_id": "C1", "theorem": "u", "source": str(lean)},
        ]}),
        encoding="utf-8",
    )
    assert aa.main(
        [str(lean), "--claims-file", str(dup), "--claim-id", "C1"]
    ) == 1
    assert (
        "claim-id did not resolve to exactly one claim (2 matched)"
        in capsys.readouterr().err
    )

    monkeypatch.setattr(aa, "audit_file", lambda *a, **k: {
        "ok": False,
        "declarations": ["t"],
        "violations": ["bad_one", "bad_two"],
        "reports": {},
    })
    assert aa.main([str(lean)]) == 1
    assert (
        capsys.readouterr().err.strip()
        == "AXIOM AUDIT FAILED: bad_one; bad_two"
    )

    monkeypatch.setattr(aa, "audit_file", lambda *a, **k: {
        "ok": True,
        "declarations": ["t", "u"],
        "violations": [],
        "reports": {},
    })
    assert aa.main([str(lean)]) == 0
    out = capsys.readouterr().out
    assert (
        f"AXIOM AUDIT OK: 2 theorem(s), axioms within {sorted(ALLOWED_AXIOMS)}"
        in out
    )


# ---------------------------------------------------------------------------
# axiom_audit.py operator-v2 residual survivor hardening tests.
# ---------------------------------------------------------------------------

def test_parse_axiom_reports_quoted_and_unquoted_forms_exact() -> None:
    output = (
        "'t' depends on axioms: [propext]\n"
        "unquoted depends on axioms: [Quot.sound]\n"
        '"t2" depends on axioms: [Quot.sound]\n'
        "'t3' does not depend on any axioms\n"
        "t3_unquoted does not depend on any axioms\n"
        '"t4" does not depend on any axioms\n'
    )
    reports, missing = parse_axiom_reports(
        output,
        ["t", "unquoted", "t2", "t3", "t3_unquoted", "t4"],
    )
    assert reports == {
        "t": ["propext"],
        "unquoted": ["Quot.sound"],
        "t2": ["Quot.sound"],
        "t3": [],
        "t3_unquoted": [],
        "t4": [],
    }
    assert missing == []


def test_audit_file_default_timeout_is_600(tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    target = tmp_path / "Timeout.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")
    calls = []

    def fake_run(cmd, **kwargs):
        calls.append((cmd, kwargs))
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' does not depend on any axioms\n",
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    assert result["ok"] is True
    assert len(calls) == 1
    assert calls[0][1]["timeout"] == 600


def test_audit_file_resolves_relative_paths_and_repo_root(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    repo = tmp_path / "repo"
    nested = repo / "nested"
    nested.mkdir(parents=True)
    target = nested / "Rel.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    other_cwd = tmp_path / "elsewhere"
    other_cwd.mkdir()
    monkeypatch.chdir(other_cwd)
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")
    seen = {}

    def fake_run(cmd, **kwargs):
        tmp_file = Path(cmd[1])
        seen["tmp_path"] = tmp_file
        seen["cwd"] = kwargs["cwd"]
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' does not depend on any axioms\n",
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        Path("..") / "repo" / "nested" / "Rel.lean",
        repo_root=Path("..") / "repo",
        lean_cmd=["lean"],
        lean_env={},
    )
    assert result["ok"] is True
    assert result["file"] == str(target.resolve())
    assert seen["cwd"] == str(repo.resolve())
    assert seen["tmp_path"].parent == target.resolve().parent


def test_audit_file_default_lean_env_and_cmd_sentinels(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    target = tmp_path / "Env.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    sentinel_cmd = ["sentinel-lean"]
    sentinel_env = {"LEAN_PATH": "/sentinel/path"}
    monkeypatch.setattr(aa, "_default_lean_cmd", lambda: list(sentinel_cmd))
    monkeypatch.setattr(aa, "_default_lean_env", lambda root: sentinel_env)
    calls = []

    def fake_run(cmd, **kwargs):
        calls.append((cmd, kwargs))
        if "--version" in cmd:
            return types.SimpleNamespace(
                returncode=0, stdout="Lean sentinel\n", stderr=""
            )
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' does not depend on any axioms\n",
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(target, repo_root=tmp_path)
    assert result["ok"] is True
    assert result["lean_cmd"] == sentinel_cmd
    compile_calls = [
        call for call in calls
        if call[0][0] == "sentinel-lean" and "--version" not in call[0]
    ]
    assert len(compile_calls) == 1
    assert compile_calls[0][1]["env"] is sentinel_env
    assert calls[-1][1]["env"] is sentinel_env


def test_audit_file_claim_dict_missing_statement_hash_defaults_empty(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    target = tmp_path / "Claim.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' does not depend on any axioms\n",
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target,
        repo_root=tmp_path,
        lean_cmd=["lean"],
        lean_env={},
        expected_claims={"t": {"claim_id": "C"}},
    )
    assert result["expected_claims"] == {"t": ""}
    assert result["violations"] == ["statement_drift:t"]
    assert result["claim_bindings"] == [{
        "claim_id": "C",
        "theorem": "t",
        "expected_statement_hash": "",
        "actual_statement_hash": result["statements"]["t"]["statement_hash"],
        "statement_hash_ok": False,
    }]
    assert result["ok"] is False


def test_audit_file_instrumented_source_multi_theorem_exact_newlines(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    source = (
        "theorem a : 1 = 1 := rfl\n"
        "theorem b : 2 = 2 := rfl\n"
    )
    target = tmp_path / "Multi.lean"
    target.write_text(source, encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")
    seen = {}

    def fake_run(cmd, **kwargs):
        seen["content"] = Path(cmd[1]).read_text(encoding="utf-8")
        return types.SimpleNamespace(
            returncode=0,
            stdout=(
                "'a' does not depend on any axioms\n"
                "'b' does not depend on any axioms\n"
            ),
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    expected = (
        "theorem a : 1 = 1 := rfl\n"
        "theorem b : 2 = 2 := rfl\n"
        "\n"
        "#print axioms a\n"
        "#print axioms b\n"
    )
    assert seen["content"] == expected
    assert result["ok"] is True


def test_audit_file_none_stdout_uses_stderr_only(tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    target = tmp_path / "StdoutNone.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0, stdout=None, stderr="only-stderr"
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    tail = result["compile_output_tail"]
    assert tail == "only-stderr"
    assert "None" not in tail
    assert "mutated" not in tail
    assert "missing_report:t" in result["violations"]
    assert result["ok"] is False


def test_audit_file_unapproved_axiom_with_sorryax_substring_both_violations(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    target = tmp_path / "Axiom.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' depends on axioms: [evil]\nsorryAx appears here\n",
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target, repo_root=tmp_path, lean_cmd=["lean"], lean_env={}
    )
    assert result["ok"] is False
    assert "unapproved_axiom:t:evil" in result["violations"]
    assert "sorryAx_in_output" in result["violations"]
    assert not any(
        v.startswith("sorry_dependent:") for v in result["violations"]
    )


def test_audit_file_write_json_on_normal_completion(
        tmp_path, monkeypatch) -> None:
    import json
    import types
    import axiom_audit as aa

    target = tmp_path / "Write.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    out = tmp_path / "normal-result.json"
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' does not depend on any axioms\n",
            stderr="",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = audit_file(
        target,
        repo_root=tmp_path,
        lean_cmd=["lean"],
        lean_env={},
        write_json=out,
    )
    assert result["ok"] is True
    assert out.is_file()
    text = out.read_text(encoding="utf-8")
    assert json.loads(text) == result
    assert text == json.dumps(result, indent=2, sort_keys=True) + "\n"


def test_maybe_write_accepts_string_path_and_creates_parent(tmp_path) -> None:
    import json
    import axiom_audit as aa

    out = tmp_path / "string-parent" / "deeper" / "audit.json"
    assert not out.parent.exists()
    payload = {"ok": True, "value": 3}
    assert aa._maybe_write(str(out), payload) is None
    assert out.is_file()
    text = out.read_text(encoding="utf-8")
    assert json.loads(text) == payload
    assert text == json.dumps(payload, indent=2, sort_keys=True) + "\n"


def test_axiom_audit_main_help_exact_strings_and_default_timeout(
        tmp_path, monkeypatch, capsys) -> None:
    import pytest
    import axiom_audit as aa

    monkeypatch.setenv("COLUMNS", "200")
    with pytest.raises(SystemExit) as exc_info:
        aa.main(["--help"])
    assert exc_info.value.code == 0
    help_out = capsys.readouterr().out
    assert (
        "portfolio claims YAML/JSON; binds claim IDs and statement hashes "
        "for the audited Lean file"
    ) in help_out
    assert "restrict the claims-file check to one claim ID" in help_out

    lean = tmp_path / "Default.lean"
    lean.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    captured = {}

    def fake_audit(path, **kwargs):
        captured["path"] = path
        captured.update(kwargs)
        return {
            "ok": True,
            "declarations": ["t"],
            "violations": [],
            "reports": {},
        }

    monkeypatch.setattr(aa, "audit_file", fake_audit)
    assert aa.main([str(lean)]) == 0
    assert captured["timeout"] == 600


def test_axiom_audit_main_no_match_message_exact_claim_ids(
        tmp_path, capsys) -> None:
    import json
    import axiom_audit as aa

    lean = tmp_path / "NoMatch.lean"
    lean.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    claims_file = tmp_path / "claims.json"
    claims_file.write_text(
        json.dumps({"claims": [{
            "claim_id": "C0",
            "theorem": "t",
            "source": str(tmp_path / "Other.lean"),
        }]}),
        encoding="utf-8",
    )
    assert aa.main([str(lean), "--claims-file", str(claims_file)]) == 1
    assert (
        f"{lean} (or claim-id None)" in capsys.readouterr().err
    )
    assert aa.main(
        [str(lean), "--claims-file", str(claims_file), "--claim-id", "C9"]
    ) == 1
    assert (
        f"{lean} (or claim-id 'C9')" in capsys.readouterr().err
    )


def test_axiom_audit_cli_entrypoint_help_runs_main_guard() -> None:
    import subprocess

    script = Path(__file__).resolve().parent / "axiom_audit.py"
    proc = subprocess.run(
        [sys.executable, str(script), "--help"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0
    combined = proc.stdout + proc.stderr
    assert "usage" in combined.lower()

def test_axiom_audit_no_axioms_double_trailing_quote_rejected_and_output_order(
        tmp_path, monkeypatch) -> None:
    import types
    import axiom_audit as aa

    reports, missing = parse_axiom_reports(
        "ghost'' does not depend on any axioms\n", ["ghost"]
    )
    assert reports == {}
    assert missing == ["ghost"]

    target = tmp_path / "Order.lean"
    target.write_text("theorem t : 1 = 1 := rfl\n", encoding="utf-8")
    monkeypatch.setattr(aa, "_toolchain_version", lambda *a, **k: "Lean test")

    def fake_run(cmd, **kwargs):
        return types.SimpleNamespace(
            returncode=0,
            stdout="'t' depends on axioms: [propext]\n",
            stderr="stderr-tail",
        )

    monkeypatch.setattr(aa.subprocess, "run", fake_run)
    result = aa.audit_file(
        target,
        repo_root=tmp_path,
        lean_cmd=["lean"],
        lean_env={"X": "1"},
        timeout=42,
    )
    assert result["ok"] is True
    assert result["reports"] == {"t": ["propext"]}
    assert result["compile_output_tail"] == (
        "'t' depends on axioms: [propext]\nstderr-tail"
    )
