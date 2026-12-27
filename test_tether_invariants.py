"""Axiom-audit and statement-binding tests for TetherInvariants.lean."""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

from axiom_audit import ALLOWED_AXIOMS, audit_file
from claim_binding import discover_statements

SOURCE_PATH = Path("TetherInvariants.lean")
EXPECTED_THEOREMS = [
    "tether_budget_accounting",
    "tether_retry_bounds",
    "tether_objective_vector_computation",
    "tether_kill_rate_arithmetic",
    "tether_retry_allowed_iff",
    "tether_retry_allowed_succ",
    "tether_kill_rate_denominator_ge_killed",
    "tether_budget_remaining_zero_when_spent_exceeds",
    "tether_oscillation_count_monotone",
    "tether_wall_budget_breached_iff",
    "tether_send_budget_breached_iff",
    "tether_usage_budget_breached_iff",
    "tether_oscillation_repeated_iff",
]
EXPECTED_DEFS = [
    "tetherRetryAllowed",
    "tetherKillRateDenominator",
    "tetherBudgetRemaining",
    "tetherOscillationCount",
    "tetherWallBudgetBreached",
    "tetherSendBudgetBreached",
    "tetherUsageBudgetBreached",
    "tetherOscillationRepeated",
]
HEX64 = re.compile(r"^[0-9a-f]{64}$")


def test_tether_invariants_axiom_audit_and_statement_binding() -> None:
    source = SOURCE_PATH.read_text(encoding="utf-8")
    result = audit_file(SOURCE_PATH, repo_root=Path("."), timeout=180)

    assert result["ok"] is True
    assert result["violations"] == []
    assert result["declarations"] == EXPECTED_THEOREMS
    assert result["missing_reports"] == []

    for def_name in EXPECTED_DEFS:
        assert re.search(
            rf"^\s*def\s+{re.escape(def_name)}\b", source, re.MULTILINE
        ), f"missing def {def_name}"

    source_sha256 = hashlib.sha256(SOURCE_PATH.read_bytes()).hexdigest()
    assert result["sha256"] == source_sha256

    reports = result["reports"]
    assert set(reports) == set(EXPECTED_THEOREMS)
    for name in EXPECTED_THEOREMS:
        axioms = reports[name]
        assert isinstance(axioms, list)
        assert set(axioms) <= ALLOWED_AXIOMS
        assert not any(
            "sorry" in axiom.lower() for axiom in axioms
        ), f"{name} depends on a sorry axiom: {axioms!r}"

    discovered = discover_statements(source)
    assert list(discovered) == EXPECTED_THEOREMS
    result_hashes = result["statement_hashes"]
    assert set(result_hashes) == set(EXPECTED_THEOREMS)

    recomputed_hashes: dict[str, str] = {}
    for name in EXPECTED_THEOREMS:
        statement_hash = discovered[name]["statement_hash"]
        assert isinstance(statement_hash, str)
        assert statement_hash
        assert HEX64.fullmatch(statement_hash)
        assert statement_hash in result_hashes.values()
        assert result_hashes[name] == statement_hash
        recomputed_hashes[name] = statement_hash

    statements = [discovered[name]["statement"] for name in EXPECTED_THEOREMS]
    assert len(set(statements)) == len(statements)
    assert len(set(recomputed_hashes.values())) == len(recomputed_hashes)
    assert len(set(result_hashes.values())) == len(EXPECTED_THEOREMS)
    assert len(set(reports.keys())) == len(EXPECTED_THEOREMS)
