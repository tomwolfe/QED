"""Tests for the sealed QED holdout corpus generator.

All seeds used here are TEST-ONLY seeds created under ``tmp_path``.  The
sealed holdout seed is never read, guessed, or referenced by these tests.
"""

from __future__ import annotations

import copy
import hashlib
import hmac
import json
from pathlib import Path

import pytest

import evaluate_holdout as evaluator
import parser as qed_parser
import sealed_holdout_generator as gen

REPO_ROOT = Path(__file__).resolve().parent
COMMITMENT_PATH = REPO_ROOT / "HOLDOUT_SEED_HASHES.json"

TEST_SEED = "TEST_ONLY_SEED_qed_holdout_7c1e"
TEST_SEED_OTHER = "TEST_ONLY_SEED_qed_holdout_other_2b9d"
ALLOWED_ENTRY_KEYS = {
    "generator",
    "generator_module",
    "purpose",
    "seed_sha256",
}
PINNED_SEED_SHA256 = (
    "034edfcf9fe54594d234f80abac397a1bee3eaf6bb62bb50aca0393968f761bd"
)


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _entry_for(seed: str) -> dict[str, str]:
    return {
        "generator": gen.DEFAULT_GENERATOR,
        "generator_module": gen.GENERATOR_MODULE,
        "purpose": "test-only holdout commitment",
        "seed_sha256": _sha256(seed),
    }


def _write_commitment(path: Path, entries: list[dict], **overrides: object) -> Path:
    data: dict[str, object] = {
        "schema": gen.COMMITMENT_SCHEMA,
        "required_model": gen.REQUIRED_MODEL,
        "seeds": entries,
    }
    data.update(overrides)
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return path


def _write_seed(path: Path, text: str) -> Path:
    path.write_text(text, encoding="utf-8")
    return path


@pytest.fixture()
def test_env(tmp_path: Path) -> dict[str, Path | str]:
    seed_file = _write_seed(tmp_path / "seed.txt", TEST_SEED + "\n")
    commitment_file = _write_commitment(
        tmp_path / "commitment.json", [_entry_for(TEST_SEED)]
    )
    return {
        "seed_file": seed_file,
        "commitment_file": commitment_file,
        "out": tmp_path / "corpus.json",
        "seed": TEST_SEED,
    }


def _run_cli(
    seed_file: Path,
    out: Path,
    commitment_file: Path,
    *extra: str,
) -> int:
    return gen.main(
        [
            "--seed-file",
            str(seed_file),
            "--out",
            str(out),
            "--commitment-file",
            str(commitment_file),
            *extra,
        ]
    )


def test_determinism_same_seed_byte_identical(test_env, tmp_path, capsys):
    out1 = tmp_path / "corpus1.json"
    out2 = tmp_path / "corpus2.json"
    assert (
        _run_cli(
            test_env["seed_file"],
            out1,
            test_env["commitment_file"],
        )
        == 0
    )
    assert capsys.readouterr().out == ""
    assert (
        _run_cli(
            test_env["seed_file"],
            out2,
            test_env["commitment_file"],
        )
        == 0
    )
    assert out1.read_bytes() == out2.read_bytes()


def test_different_seed_changes_generated_corpus(tmp_path):
    seed_a = TEST_SEED
    seed_b = TEST_SEED_OTHER
    commitment_a = _entry_for(seed_a)
    commitment_b = _entry_for(seed_b)
    corpus_a = gen.generate_corpus(seed_a, commitment_a)
    corpus_b = gen.generate_corpus(seed_b, commitment_b)
    assert corpus_a["seed_sha256"] != corpus_b["seed_sha256"]
    assert corpus_a["utility_cases"] != corpus_b["utility_cases"]
    assert corpus_a["semantic_cases"] != corpus_b["semantic_cases"]


def test_cli_output_has_hash_and_never_raw_seed(test_env, capsys):
    out = test_env["out"]
    assert (
        _run_cli(
            test_env["seed_file"],
            out,
            test_env["commitment_file"],
        )
        == 0
    )
    captured = capsys.readouterr()
    text = out.read_text(encoding="utf-8")
    corpus = json.loads(text)
    expected_hash = _sha256(TEST_SEED)
    assert corpus["schema"] == gen.CORPUS_SCHEMA
    assert corpus["generator"] == gen.DEFAULT_GENERATOR
    assert corpus["seed_sha256"] == expected_hash
    assert expected_hash in text
    assert TEST_SEED not in text
    assert TEST_SEED not in captured.out
    assert TEST_SEED not in captured.err


def test_utility_coverage_for_all_shapes(test_env):
    corpus = gen.generate_corpus(TEST_SEED, _entry_for(TEST_SEED))
    assert corpus["shapes"] == list(gen.SHAPES)
    assert len(gen.SHAPES) == 9
    assert list(corpus["utility_cases"]) == list(gen.SHAPES)

    for shape in gen.SHAPES:
        cases = corpus["utility_cases"][shape]
        assert len(cases) >= gen.UTILITY_CASES_PER_SHAPE_FLOOR == 30
        unique_latex = {
            case["latex"]
            for case in cases
            if isinstance(case["latex"], str) and case["latex"].strip()
        }
        assert len(unique_latex) >= gen.UTILITY_CASES_PER_SHAPE_FLOOR
        parse_true_latex = set()
        for case in cases:
            assert case["shape"] == shape
            assert isinstance(case["latex"], str) and case["latex"].strip()
            assert isinstance(case["hypotheses"], list)
            node, _free, error = qed_parser.parse_statement_strict(case["latex"])
            parses = error is None and node is not None
            kind = qed_parser.statement_kind(case["latex"]) if parses else None
            assert case["expected"] == {
                "parses": parses,
                "statement_kind": kind,
            }
            assert parses is True
            parse_true_latex.add(case["latex"])
        assert len(parse_true_latex) >= gen.UTILITY_CASES_PER_SHAPE_FLOOR

    total_utility = sum(
        len(corpus["utility_cases"][shape]) for shape in gen.SHAPES
    )
    assert total_utility >= 270

    conservation_cases = corpus["utility_cases"]["conservation"]
    assert all(case["hypotheses"] == [] for case in conservation_cases)

    goal_cases = corpus["utility_cases"]["hypothesis_goal_state"]
    assert all(case["hypotheses"] for case in goal_cases)


def test_semantic_coverage_for_all_adversarial_classes(test_env):
    corpus = gen.generate_corpus(TEST_SEED, _entry_for(TEST_SEED))
    semantic_cases = corpus["semantic_cases"]
    assert isinstance(semantic_cases, list)
    allowed_shapes = set(gen.SHAPES) | {"adversarial"}

    for class_name in gen.ADVERSARIAL_CLASSES:
        cases = [c for c in semantic_cases if c["class"] == class_name]
        assert len(cases) >= gen.ADVERSARIAL_CASES_PER_CLASS_FLOOR == 10, class_name
        for case in cases:
            assert case["shape"] in allowed_shapes
            node, _free, error = qed_parser.parse_statement_strict(case["latex"])
            parses = error is None and node is not None
            kind = qed_parser.statement_kind(case["latex"]) if parses else None
            assert case["expected"]["parses"] is parses
            assert case["expected"]["statement_kind"] == kind
            assert isinstance(case["expected"]["must_fail_closed"], bool)

    assert "malformed" in gen.ADVERSARIAL_CLASSES
    unknown_macro_cases = [
        c
        for c in semantic_cases
        if c["class"] == "unknown_macro_fail_closed"
    ]
    assert len(unknown_macro_cases) >= gen.ADVERSARIAL_CASES_PER_CLASS_FLOOR
    for case in unknown_macro_cases:
        assert case["expected"]["parses"] is False
        assert case["expected"]["statement_kind"] is None
        assert case["expected"]["must_fail_closed"] is True
        node, _free, error = qed_parser.parse_statement_strict(case["latex"])
        assert error is not None
        assert node is None
        for declared in qed_parser.SUPPORTED_MACROS:
            assert declared not in case["latex"]

    malformed_cases = [
        c for c in semantic_cases if c["class"] == "malformed"
    ]
    assert len(malformed_cases) >= gen.ADVERSARIAL_CASES_PER_CLASS_FLOOR
    for case in malformed_cases:
        assert case["expected"]["parses"] is False
        assert case["expected"]["statement_kind"] is None
        assert case["expected"]["must_fail_closed"] is True
        node, _free, error = qed_parser.parse_statement_strict(case["latex"])
        assert error is not None
        assert node is None

    by_class = {name: [] for name in gen.ADVERSARIAL_CLASSES}
    for case in semantic_cases:
        by_class[case["class"]].append(case["latex"])

    assert any("A_1" in latex for latex in by_class["digit_suffixed_identifier"])
    assert any("Q10" in latex for latex in by_class["digit_suffixed_identifier"])
    implicit = by_class["implicit_multiplication"]
    assert any("2ab" in latex for latex in implicit)
    assert any("x / y = z" in latex for latex in by_class["symbolic_denominator"])
    nat = by_class["nat_truncation"]
    assert any("-1 + 1 = 0" in latex for latex in nat)
    assert any("x / 2 = y" in latex for latex in nat)


@pytest.mark.parametrize(
    "failure_kind",
    [
        "missing_seed",
        "empty_seed",
        "wrong_seed",
        "malformed_commitment",
        "wrong_schema",
        "bad_hex_hash",
        "duplicate_generator",
        "unknown_generator_entry",
    ],
)
def test_fail_closed_cases_write_no_output(tmp_path, capsys, failure_kind):
    seed_file = _write_seed(tmp_path / "seed.txt", TEST_SEED + "\n")
    commitment_file = _write_commitment(
        tmp_path / "commitment.json", [_entry_for(TEST_SEED)]
    )
    out = tmp_path / "should_not_exist.json"
    extra: tuple[str, ...] = ()

    if failure_kind == "missing_seed":
        seed_file = tmp_path / "does_not_exist.txt"
    elif failure_kind == "empty_seed":
        seed_file = _write_seed(tmp_path / "empty_seed.txt", " \n\t\n")
    elif failure_kind == "wrong_seed":
        seed_file = _write_seed(tmp_path / "wrong_seed.txt", TEST_SEED_OTHER)
    elif failure_kind == "malformed_commitment":
        commitment_file = tmp_path / "malformed.json"
        commitment_file.write_text("{not valid json", encoding="utf-8")
    elif failure_kind == "wrong_schema":
        commitment_file = _write_commitment(
            tmp_path / "wrong_schema.json",
            [_entry_for(TEST_SEED)],
            schema="qed-sealed-holdout-seed-hashes/v0",
        )
    elif failure_kind == "bad_hex_hash":
        bad_entry = _entry_for(TEST_SEED)
        bad_entry["seed_sha256"] = "z" * 64
        commitment_file = _write_commitment(
            tmp_path / "bad_hex.json", [bad_entry]
        )
    elif failure_kind == "duplicate_generator":
        commitment_file = _write_commitment(
            tmp_path / "duplicate.json",
            [_entry_for(TEST_SEED), _entry_for(TEST_SEED)],
        )
    elif failure_kind == "unknown_generator_entry":
        commitment_file = _write_commitment(
            tmp_path / "unknown.json",
            [_entry_for(TEST_SEED)],
            seeds=[
                _entry_for(TEST_SEED),
                {
                    **_entry_for(TEST_SEED),
                    "generator": "some_other_generator",
                },
            ],
        )

    rc = _run_cli(seed_file, out, commitment_file, *extra)
    assert rc != 0
    assert not out.exists()


def test_unknown_generator_name_fails_closed(tmp_path, test_env):
    out = tmp_path / "unknown_generator_out.json"
    rc = _run_cli(
        test_env["seed_file"],
        out,
        test_env["commitment_file"],
        "--generator",
        "not_a_real_generator",
    )
    assert rc != 0
    assert not out.exists()


def test_derive_hmac_matches_hmac_sha256_vector():
    raw_seed = TEST_SEED
    label = "label"
    expected = hmac.new(
        raw_seed.encode("utf-8"), label.encode("utf-8"), hashlib.sha256
    ).digest()
    assert gen.derive_hmac(raw_seed.encode("utf-8"), label) == expected
    assert gen.derive_hmac(raw_seed.encode("utf-8"), "label") == hmac.new(
        raw_seed.encode("utf-8"), b"label", hashlib.sha256
    ).digest()


def test_derivation_uses_raw_seed_not_seed_sha256():
    raw_seed = TEST_SEED
    digest_as_seed = _sha256(raw_seed)
    corpus_from_raw = gen.generate_corpus(raw_seed, _entry_for(raw_seed))
    corpus_from_digest = gen.generate_corpus(
        digest_as_seed, _entry_for(digest_as_seed)
    )
    assert corpus_from_raw["seed_sha256"] == _sha256(raw_seed)
    assert corpus_from_digest["seed_sha256"] == _sha256(digest_as_seed)
    assert corpus_from_raw["utility_cases"] != corpus_from_digest["utility_cases"]
    assert corpus_from_raw["semantic_cases"] != corpus_from_digest["semantic_cases"]
    raw_params = gen._derive_params(raw_seed.encode("utf-8"))
    digest_params = gen._derive_params(digest_as_seed.encode("utf-8"))
    assert raw_params != digest_params
    assert raw_params != gen._derive_params(_sha256(raw_seed).encode("utf-8"))
    assert raw_seed not in json.dumps(corpus_from_raw, ensure_ascii=True)


def test_changing_raw_seed_changes_derived_parameters():
    params_a = gen._derive_params(TEST_SEED.encode("utf-8"))
    params_b = gen._derive_params(TEST_SEED_OTHER.encode("utf-8"))
    assert params_a != params_b
    corpus_a = gen.generate_corpus(TEST_SEED, _entry_for(TEST_SEED))
    corpus_b = gen.generate_corpus(
        TEST_SEED_OTHER, _entry_for(TEST_SEED_OTHER)
    )
    assert corpus_a["utility_cases"] != corpus_b["utility_cases"]
    assert corpus_a["semantic_cases"] != corpus_b["semantic_cases"]
    assert TEST_SEED not in json.dumps(corpus_a, ensure_ascii=True)
    assert TEST_SEED_OTHER not in json.dumps(corpus_b, ensure_ascii=True)


def test_committed_holdout_seed_hashes_file_is_valid():
    data = json.loads(COMMITMENT_PATH.read_text(encoding="utf-8"))
    assert set(data) == {"schema", "required_model", "seeds"}
    assert data["schema"] == "qed-sealed-holdout-seed-hashes/v1"
    assert data["required_model"] == "opencode-go/deepseek-v4.1-flash"
    seeds = data["seeds"]
    assert isinstance(seeds, list) and len(seeds) == 1
    entry = seeds[0]
    assert isinstance(entry, dict)
    assert set(entry) <= ALLOWED_ENTRY_KEYS
    assert set(entry) == ALLOWED_ENTRY_KEYS
    assert entry["generator"] == "qed_semantic_utility_v1"
    assert entry["generator_module"] == "sealed_holdout_generator.py"
    assert entry["seed_sha256"] == PINNED_SEED_SHA256
    assert "seed" not in entry
    assert "raw_seed" not in entry
    for value in entry.values():
        assert isinstance(value, str)
    assert gen.load_commitment(COMMITMENT_PATH) == entry


class _FakeHoldoutPipeline:
    def __init__(
        self,
        *,
        fail_substring: str | None = None,
        semantic_mismatch: bool = False,
    ) -> None:
        self.fail_substring = fail_substring
        self.semantic_mismatch = semantic_mismatch
        self.seen: list[str] = []

    def run(self, latex: str) -> dict[str, bool]:
        self.seen.append(latex)
        success = not (
            self.fail_substring is not None
            and self.fail_substring in latex
        )
        result: dict[str, bool] = {"success": success}
        if self.semantic_mismatch:
            result["semantic_mismatch"] = True
        return result


def _generated_test_corpus() -> dict:
    return gen.generate_corpus(TEST_SEED, _entry_for(TEST_SEED))


def test_evaluate_corpus_aggregate_utility_metrics():
    corpus = _generated_test_corpus()
    pipeline = _FakeHoldoutPipeline(fail_substring="dt =")
    evaluation = evaluator.evaluate_corpus(corpus, pipeline)

    assert evaluation["schema"] == "qed-holdout-evaluation/v1"
    assert set(evaluation) == {
        "schema",
        "shapes",
        "utility_total",
        "utility_verified",
        "semantic_mismatch_count",
        "malformed_total",
        "malformed_rejected",
        "unknown_macro_total",
        "unknown_macro_rejected",
        "adversarial_mismatch_count",
    }
    assert set(evaluation["shapes"]) == set(gen.SHAPES)
    for shape in gen.SHAPES:
        stats = evaluation["shapes"][shape]
        expected_verified = 0 if shape == "derivative_ode" else 30
        assert stats == {
            "total": 30,
            "verified": expected_verified,
            "success_rate": round(expected_verified / 30, 4),
        }
    assert evaluation["utility_total"] == 270
    assert evaluation["utility_verified"] == 240
    assert evaluation["semantic_mismatch_count"] == 0


def test_evaluate_corpus_counts_pipeline_semantic_mismatch():
    corpus = _generated_test_corpus()
    evaluation = evaluator.evaluate_corpus(
        corpus, _FakeHoldoutPipeline(semantic_mismatch=True)
    )
    assert evaluation["utility_total"] == 270
    assert evaluation["semantic_mismatch_count"] == evaluation["utility_total"]


def test_evaluate_corpus_fail_closed_classes_and_semantic_mutation():
    corpus = _generated_test_corpus()
    baseline = evaluator.evaluate_corpus(corpus, _FakeHoldoutPipeline())
    assert baseline["malformed_total"] > 0
    assert baseline["malformed_rejected"] == baseline["malformed_total"]
    assert baseline["unknown_macro_total"] > 0
    assert (
        baseline["unknown_macro_rejected"]
        == baseline["unknown_macro_total"]
    )
    assert baseline["semantic_mismatch_count"] == 0
    assert baseline["adversarial_mismatch_count"] == 0

    mutated = copy.deepcopy(corpus)
    target = next(
        case
        for case in mutated["semantic_cases"]
        if case["class"] == "malformed"
    )
    target["expected"]["parses"] = not target["expected"]["parses"]
    evaluation = evaluator.evaluate_corpus(
        mutated, _FakeHoldoutPipeline()
    )
    assert evaluation["semantic_mismatch_count"] > 0
    assert evaluation["adversarial_mismatch_count"] > 0


def test_evaluate_corpus_empty_shape_success_rate_is_zero():
    corpus = _generated_test_corpus()
    corpus["utility_cases"]["reflexive"] = []
    evaluation = evaluator.evaluate_corpus(
        corpus, _FakeHoldoutPipeline()
    )
    assert evaluation["shapes"]["reflexive"] == {
        "total": 0,
        "verified": 0,
        "success_rate": 0.0,
    }
    assert evaluation["utility_total"] == 240


def test_evaluate_no_case_leakage_serialized_and_cli_failure(
    tmp_path, capsys, monkeypatch
):
    marked_id = "SYNTHETIC_MARKED_CASE_ID_9f3a7c"
    marked_latex = "SYNTHETIC_MARKED_LATEX_7c1e = 0"
    corpus = _generated_test_corpus()
    corpus["utility_cases"]["reflexive"][0]["id"] = marked_id
    corpus["utility_cases"]["reflexive"][0]["latex"] = marked_latex

    evaluation = evaluator.evaluate_corpus(
        corpus, _FakeHoldoutPipeline()
    )
    serialized = json.dumps(evaluation, ensure_ascii=True)
    assert marked_id not in serialized
    assert marked_latex not in serialized

    valid_corpus_path = tmp_path / "corpus.json"
    valid_corpus_path.write_text(
        json.dumps(corpus, ensure_ascii=True), encoding="utf-8"
    )

    class _RaisingPipeline:
        def __init__(self, **kwargs):
            self.kwargs = kwargs

        def run(self, latex: str):
            raise RuntimeError(f"{marked_id}:{marked_latex}")

    monkeypatch.setattr(evaluator, "LeanAgenticPipeline", _RaisingPipeline)
    failed_out = tmp_path / "failed.json"
    rc = evaluator.main(
        [
            "--corpus",
            str(valid_corpus_path),
            "--out",
            str(failed_out),
        ]
    )
    captured = capsys.readouterr()
    assert rc != 0
    assert not failed_out.exists()
    assert marked_id not in captured.out
    assert marked_latex not in captured.out
    assert marked_id not in captured.err
    assert marked_latex not in captured.err

    invalid = copy.deepcopy(corpus)
    invalid["schema"] = "not-the-corpus-schema"
    invalid_corpus_path = tmp_path / "invalid_corpus.json"
    invalid_corpus_path.write_text(
        json.dumps(invalid, ensure_ascii=True), encoding="utf-8"
    )
    invalid_out = tmp_path / "invalid_out.json"
    rc = evaluator.main(
        [
            "--corpus",
            str(invalid_corpus_path),
            "--out",
            str(invalid_out),
        ]
    )
    captured = capsys.readouterr()
    assert rc != 0
    assert not invalid_out.exists()
    assert marked_id not in captured.out
    assert marked_latex not in captured.out
    assert marked_id not in captured.err
    assert marked_latex not in captured.err


@pytest.mark.parametrize(
    "mutation",
    [
        lambda c: c.pop("schema"),
        lambda c: c.__setitem__("schema", "wrong"),
        lambda c: c.__setitem__("generator", "wrong"),
        lambda c: c.__setitem__("seed_sha256", "z" * 64),
        lambda c: c.__setitem__("shapes", list(reversed(c["shapes"]))),
        lambda c: c.__setitem__("utility_cases", []),
        lambda c: c["utility_cases"].pop("reflexive"),
        lambda c: c["utility_cases"]["reflexive"][0].__setitem__(
            "shape", "polynomial"
        ),
        lambda c: c["utility_cases"]["reflexive"][0].pop("latex"),
        lambda c: c.__setitem__("semantic_cases", {}),
        lambda c: c["semantic_cases"][0].pop("class"),
        lambda c: c["semantic_cases"][0].__setitem__(
            "class", "unknown_class"
        ),
        lambda c: c["semantic_cases"][0]["expected"].__setitem__(
            "parses", "yes"
        ),
        lambda c: c["semantic_cases"][0]["expected"].pop(
            "must_fail_closed"
        ),
    ],
)
def test_invalid_corpus_fails_closed(mutation):
    corpus = copy.deepcopy(_generated_test_corpus())
    mutation(corpus)
    with pytest.raises((evaluator.HoldoutError, ValueError)):
        evaluator.evaluate_corpus(corpus, _FakeHoldoutPipeline())


def test_invalid_corpus_cli_writes_no_output(tmp_path, capsys):
    corpus = copy.deepcopy(_generated_test_corpus())
    corpus["schema"] = "invalid"
    corpus_path = tmp_path / "invalid.json"
    corpus_path.write_text(json.dumps(corpus), encoding="utf-8")
    out = tmp_path / "should_not_exist.json"
    rc = evaluator.main(["--corpus", str(corpus_path), "--out", str(out)])
    captured = capsys.readouterr()
    assert rc != 0
    assert not out.exists()
    assert captured.out == ""

    malformed_path = tmp_path / "malformed.json"
    malformed_path.write_text("{not valid json", encoding="utf-8")
    out2 = tmp_path / "should_not_exist_2.json"
    rc = evaluator.main(["--corpus", str(malformed_path), "--out", str(out2)])
    captured = capsys.readouterr()
    assert rc != 0
    assert not out2.exists()
    assert captured.out == ""
