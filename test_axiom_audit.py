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
