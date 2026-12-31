#!/usr/bin/env python3
"""Claim-ID and statement-hash binding for the canonical QED axiom audit.

A proof is only evidence for the statement it actually proves.  This module
extracts every ``theorem`` / ``lemma`` declaration from a Lean source file,
computes a deterministic SHA-256 over its normalized statement (the
declaration header and type, up to the ``:=`` proof term), and lets the audit
compare those hashes against the portfolio claims registry.  Changing a
theorem's statement while keeping its name changes the hash and fails closed as
``statement_drift``.

Namespaces are tracked so declarations inside ``namespace Compartmental`` are
reported under their fully-qualified Lean names.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any, Dict, List, Optional, Sequence, Tuple

from parser import (
    ASTNode, ODE, ast_to_lean, canonical_form,
    ode_to_lean_consequence, parse_statement_strict,
)

_NESTED_BLOCK_COMMENT_RE = re.compile(r"/-.*?-/", re.DOTALL)
_LINE_COMMENT_RE = re.compile(r"--[^\n]*")
_DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*"
    r"(?P<kind>theorem|lemma)[ \t]+(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
_NAMESPACE_RE = re.compile(r"^[ \t]*namespace[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)[ \t]*$")
_END_RE = re.compile(r"^[ \t]*end(?:[ \t]+([A-Za-z_][A-Za-z0-9_'.]*))?[ \t]*$")


def strip_comments(text: str) -> str:
    """Remove Lean line/block comments while preserving line numbers."""
    text = _NESTED_BLOCK_COMMENT_RE.sub(
        lambda m: "\n" * m.group(0).count("\n"), text
    )
    return _LINE_COMMENT_RE.sub("", text)


def _namespace_map(cleaned: str) -> List[Tuple[str, ...]]:
    """Namespace stack active at the start of each line (0-based)."""
    stacks: List[Tuple[str, ...]] = []
    stack: List[str] = []
    for line in cleaned.splitlines():
        stacks.append(tuple(stack))
        ns = _NAMESPACE_RE.match(line)
        if ns:
            stack.extend(part for part in ns.group(1).split(".") if part)
            continue
        end = _END_RE.match(line)
        if end:
            name = end.group(1)
            if name:
                parts = [p for p in name.split(".") if p]
                if len(stack) >= len(parts) and stack[-len(parts):] == parts:
                    del stack[-len(parts):]
                elif name in stack:
                    del stack[stack.index(name):]
            elif stack:
                stack.pop()
    return stacks


def normalize_statement(text: str) -> str:
    """Canonical single-space statement text for hashing."""
    return re.sub(r"\s+", " ", text).strip()


def statement_hash(statement: str) -> str:
    return hashlib.sha256(
        normalize_statement(statement).encode("utf-8")
    ).hexdigest()


def discover_statements(source: str) -> Dict[str, Dict[str, Any]]:
    """Map fully-qualified theorem/lemma name to statement metadata.

    Each value is ``{"kind", "name", "statement", "statement_hash", "line"}``.
    The statement is the normalized declaration header/type before the first
    top-level ``:=`` proof term.
    """
    cleaned = strip_comments(source)
    stacks = _namespace_map(cleaned)
    # Line number lookup for each character offset.
    line_starts = [0]
    for match in re.finditer("\n", cleaned):
        line_starts.append(match.end())

    def line_of(offset: int) -> int:
        lo, hi = 0, len(line_starts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if line_starts[mid] <= offset:
                lo = mid
            else:
                hi = mid - 1
        return lo

    out: Dict[str, Dict[str, Any]] = {}
    for match in _DECL_RE.finditer(cleaned):
        raw_name = match.group("name")
        line_idx = line_of(match.start())
        stack = stacks[line_idx] if line_idx < len(stacks) else ()
        if stack and not raw_name.startswith(stack[-1] + "."):
            full_name = ".".join((*stack, raw_name))
        else:
            full_name = raw_name
        assign = cleaned.find(":=", match.end())
        if assign == -1:
            statement = cleaned[match.start():]
            # Stop at next declaration if malformed/term-mode without ':='
            nxt = _DECL_RE.search(cleaned, match.end())
            if nxt is not None:
                statement = cleaned[match.start():nxt.start()]
        else:
            statement = cleaned[match.start():assign]
        statement = normalize_statement(statement)
        if full_name not in out:
            out[full_name] = {
                "kind": match.group("kind"),
                "name": full_name,
                "statement": statement,
                "statement_hash": statement_hash(statement),
                "line": line_idx + 1,
            }
    return out


def statement_hashes(source: str) -> Dict[str, str]:
    return {name: rec["statement_hash"]
            for name, rec in discover_statements(source).items()}


def load_claims(claims_file: Any) -> List[Dict[str, Any]]:
    """Load the ``claims:`` list from a portfolio claims YAML/JSON file."""
    import json
    from pathlib import Path

    path = Path(claims_file)
    text = path.read_text(encoding="utf-8")
    if path.suffix.lower() == ".json":
        data = json.loads(text)
    else:
        import yaml

        data = yaml.safe_load(text)
    claims = data.get("claims") if isinstance(data, dict) else None
    if not isinstance(claims, list):
        raise ValueError(f"{path}: expected a 'claims:' list")
    return claims


def claims_for_source(claims: List[Dict[str, Any]], lean_file: Any,
                      claim_id: str | None = None) -> Dict[str, Dict[str, Any]]:
    """Return theorem -> claim mapping for claims bound to *lean_file*."""
    from pathlib import Path

    target = Path(lean_file).resolve()
    selected: Dict[str, Dict[str, Any]] = {}
    for claim in claims:
        if claim_id is not None and claim.get("claim_id") != claim_id:
            continue
        source = claim.get("source")
        if not source:
            continue
        src_path = Path(str(source))
        # Match either the exact resolved path or a unique suffix path.
        if not src_path.is_absolute():
            # Claims use workspace-relative paths (e.g. QED/AureliusExport.lean).
            candidates = [Path.cwd() / src_path, src_path]
        else:
            candidates = [src_path]
        matched = any(c.resolve() == target for c in candidates)
        if not matched:
            # Also allow matching by path suffix when claims are workspace-rooted
            # while audit runs from a clean-room checkout.
            norm = str(source).replace("\\", "/")
            if norm.endswith("/" + target.name) or norm == target.name:
                matched = True
        if matched:
            theorem = claim.get("theorem")
            if not theorem:
                raise ValueError(f"claim missing theorem: {claim!r}")
            selected[str(theorem)] = claim
    return selected


_THEOREM_DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)

_POSITIVITY_BINDER_RE = re.compile(
    r"^\(\s*[A-Za-z_]\w*\s*:\s*0\s*(?:<|≤)\s*.+\)$"
)

_PLAIN_BINDER_TYPES = frozenset({
    "ℝ", "ℝ → ℝ", "Real", "Nat", "Int", "Rat", "Bool", "ℕ", "ℤ", "ℚ",
})

_CORE_TYPE_ROOTS = frozenset({
    "ℝ", "Real", "Nat", "Int", "Rat", "Bool", "ℕ", "ℤ", "ℚ",
})

_DOTTED_IDENTIFIER_RE = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+")

_RAW_ODE_DERIVATIVE_RE = re.compile(r"\bd[A-Za-z_]\w*\s*/\s*dt\b")

def _normalize_statement_whitespace(text: str) -> str:
    """Collapse all whitespace runs so structural comparisons are stable."""
    return " ".join(text.split())

def _canonical_statement_for_node(node: Optional[ASTNode]) -> Optional[str]:
    """The canonical consequence statement for *node* (ODE-aware)."""
    if isinstance(node, ODE):
        consequence = ode_to_lean_consequence(node)
        if consequence is None:
            return None
        return consequence["goal"]
    return ast_to_lean(node)

def _hypothesis_matches_goal(
    hypotheses: Sequence[str],
    goals: Sequence[Optional[str]],
) -> bool:
    """True when any emitted hypothesis proposition equals a goal statement.

    Comparison is performed after whitespace normalization.  Such a theorem
    would assume its own conclusion as a hypothesis -- a circular binding --
    so every validation path rejects it fail-closed.
    """
    normalized_goals = {
        _normalize_statement_whitespace(goal)
        for goal in goals
        if isinstance(goal, str) and goal.strip()
    }
    if not normalized_goals:
        return False
    for hypothesis in hypotheses:
        if not isinstance(hypothesis, str) or not hypothesis.strip():
            continue
        if _normalize_statement_whitespace(hypothesis) in normalized_goals:
            return True
    return False

def build_statement_binding(
    expression: str,
    node: Optional[ASTNode],
    lean_code: str,
    inferred_type: str,
    free_vars: Sequence[str],
    hypotheses: Sequence[str],
    lean_elaborated_statement: Optional[str] = None,
) -> Dict[str, Any]:
    """Build the canonical statement/proof binding for a verified theorem.

    The statement hash is taken over the parser's canonical Lean rendering
    of the AST (never over the raw input text), and the proof hash is taken
    over the exact source string handed to the compiler.  This function is
    pure: the Lean-elaborated oracle statement is passed in by the caller.
    """
    canonical = _canonical_statement_for_node(node)
    if canonical is None:
        raise ValueError(
            f"cannot build statement binding: unsupported statement "
            f"{expression!r}"
        )
    if not isinstance(lean_code, str):
        raise ValueError("cannot build statement binding: lean_code is not a string")
    header, header_error = _extract_theorem_header(lean_code)
    if header_error or header is None:
        raise ValueError(
            "cannot build statement binding: "
            f"{header_error or 'missing theorem header'}"
        )
    emitted_hypotheses = _extract_emitted_hypotheses(lean_code)
    if _hypothesis_matches_goal(
        emitted_hypotheses, [header["statement"], canonical],
    ):
        raise ValueError(
            "cannot build statement binding: emitted hypothesis is "
            "identical to the theorem goal"
        )
    # Record what the theorem actually declares, not an un-emitted guess.
    denominator_assumptions = _extract_emitted_positivity_binders(lean_code)
    positivity_assumptions = list(denominator_assumptions)
    if lean_elaborated_statement is None:
        normalized_oracle: Optional[str] = None
        oracle_hash: Optional[str] = None
    else:
        normalized_oracle = " ".join(lean_elaborated_statement.split())
        oracle_hash = hashlib.sha256(
            normalized_oracle.encode("utf-8")
        ).hexdigest()
    return {
        "inferred_type": inferred_type,
        "free_vars": list(free_vars or []),
        "denominator_assumptions": denominator_assumptions,
        "positivity_assumptions": positivity_assumptions,
        "hypotheses": emitted_hypotheses,
        "binders": header["binders"],
        "generated_statement": header["statement"],
        "input_ast_hash": hashlib.sha256(
            canonical_form(node).encode("utf-8")
        ).hexdigest(),
        "statement_canonical": canonical,
        "statement_hash": hashlib.sha256(canonical.encode("utf-8")).hexdigest(),
        "proof_sha256": hashlib.sha256(lean_code.encode("utf-8")).hexdigest(),
        "lean_elaborated_statement": normalized_oracle,
        "lean_elaborated_statement_hash": oracle_hash,
    }

def _extract_theorem_header(lean_code: str) -> Tuple[Optional[Dict[str, str]], str]:
    """Extract the unique theorem declaration, its binders and its statement.

    Returns ``(parts, error)`` where ``parts`` has ``name``, ``binders`` and
    ``statement``.  Anything ambiguous or malformed fails closed with a
    precise reason.
    """
    if not isinstance(lean_code, str) or not lean_code.strip():
        return None, "theorem binding check failed: empty or non-string lean_code"
    decls = list(_THEOREM_DECL_RE.finditer(lean_code))
    if not decls:
        return None, "theorem binding check failed: no theorem declaration found"
    if len(decls) != 1:
        return None, (
            "theorem binding check failed: expected exactly one theorem "
            f"declaration, found {len(decls)}"
        )
    decl = decls[0]
    assign = re.search(r":=\s*by\b", lean_code[decl.end():])
    if assign is None:
        return None, (
            "theorem binding check failed: missing ' := by' proof block"
        )
    assign_start = decl.end() + assign.start()
    header = lean_code[decl.end():assign_start]
    depth = 0
    colon = None
    for idx, ch in enumerate(header):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
            if depth < 0:
                return None, (
                    "theorem binding check failed: unbalanced binder delimiters"
                )
        elif ch == ":" and depth == 0:
            colon = idx
            break
    if depth != 0:
        return None, (
            "theorem binding check failed: unbalanced binder delimiters"
        )
    if colon is None:
        return None, (
            "theorem binding check failed: missing ':' theorem statement "
            "separator"
        )
    binders = header[:colon].strip()
    statement = header[colon + 1:].strip()
    if not statement:
        return None, (
            "theorem binding check failed: empty theorem statement"
        )
    return {
        "name": decl.group(1),
        "binders": binders,
        "statement": statement,
    }, ""

def _scan_parenthesized_groups(text: str) -> Optional[List[str]]:
    """Extract top-level ``(...)`` binder groups, or None if unbalanced."""
    groups: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] != "(":
            i += 1
            continue
        depth = 0
        start = i
        while i < n:
            if text[i] == "(":
                depth += 1
            elif text[i] == ")":
                depth -= 1
                if depth == 0:
                    i += 1
                    break
            i += 1
        if depth != 0:
            return None
        groups.append(text[start:i].strip())
    return groups

def _extract_emitted_binder_groups(lean_code: str) -> List[str]:
    """The emitted top-level ``(...)`` binder groups in source order."""
    header, error = _extract_theorem_header(lean_code)
    if error or header is None:
        return []
    groups = _scan_parenthesized_groups(header["binders"])
    return groups if groups is not None else []

def _split_binder_group(group: str) -> Optional[Tuple[str, str]]:
    """Split ``(names : type_or_prop)`` into ``(names, proposition_text)``."""
    if not (group.startswith("(") and group.endswith(")")):
        return None
    inner = group[1:-1]
    depth = 0
    colon = None
    for idx, ch in enumerate(inner):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            colon = idx
            break
    if colon is None:
        return None
    names = inner[:colon].strip()
    proposition = inner[colon + 1:].strip()
    if not names or not proposition:
        return None
    return names, proposition

def _is_plain_type_binder(type_text: str) -> bool:
    """True when *type_text* is a plain core type, not a hypothesis prop."""
    normalized = _normalize_statement_whitespace(type_text)
    if normalized in _PLAIN_BINDER_TYPES:
        return True
    if normalized.replace(" ", "") == "ℝ→ℝ":
        return True
    if _DOTTED_IDENTIFIER_RE.fullmatch(normalized):
        return normalized.split(".", 1)[0] in _CORE_TYPE_ROOTS
    return False

def _extract_emitted_binder_propositions(lean_code: str) -> List[str]:
    """Every emitted binder's text after the colon, in source order."""
    propositions: List[str] = []
    for group in _extract_emitted_binder_groups(lean_code):
        split = _split_binder_group(group)
        if split is None:
            continue
        _names, proposition = split
        propositions.append(proposition)
    return propositions

def _extract_emitted_hypotheses(lean_code: str) -> List[str]:
    """Emitted non-type hypothesis propositions, preserving binder order."""
    hypotheses: List[str] = []
    for group in _extract_emitted_binder_groups(lean_code):
        split = _split_binder_group(group)
        if split is None:
            continue
        _names, proposition = split
        if not _is_plain_type_binder(proposition):
            hypotheses.append(proposition)
    return hypotheses

def _extract_emitted_positivity_binders(lean_code: str) -> List[str]:
    """The positivity/non-strict binders actually emitted in the theorem."""
    return [
        group for group in _extract_emitted_binder_groups(lean_code)
        if _POSITIVITY_BINDER_RE.match(group)
    ]

def _strip_exact_type_ascriptions(text: str, lean_type: str) -> Optional[str]:
    """Remove only ``(inner : lean_type)`` wrappers from *text*."""
    out: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] != "(":
            out.append(text[i])
            i += 1
            continue
        depth = 0
        j = i
        while j < n:
            if text[j] == "(":
                depth += 1
            elif text[j] == ")":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if j >= n:
            return None
        inner = text[i + 1:j]
        inner_depth = 0
        colon = None
        for k, ch in enumerate(inner):
            if ch in "([{":
                inner_depth += 1
            elif ch in ")]}":
                inner_depth -= 1
            elif ch == ":" and inner_depth == 0:
                colon = k
                break
        if colon is not None:
            left = inner[:colon].strip()
            right = inner[colon + 1:].strip()
            if right == lean_type and left:
                out.append(left)
                i = j + 1
                continue
        out.append(text[i:j + 1])
        i = j + 1
    return "".join(out)

def _verify_ode_statement_binding(
    node: ASTNode,
    lean_code: str,
) -> Tuple[bool, str]:
    """Fail-closed check that *lean_code* has the ODE consequence statement."""
    consequence = ode_to_lean_consequence(node)
    if consequence is None:
        return False, (
            "theorem binding check failed: unsupported ODE has no canonical "
            "consequence statement"
        )
    header, error = _extract_theorem_header(lean_code)
    if error or header is None:
        return False, error or "theorem binding check failed: missing theorem header"
    statement = header["statement"]
    if not statement.strip():
        return False, "theorem binding check failed: missing theorem statement"
    if (_RAW_ODE_DERIVATIVE_RE.search(statement)
            or _RAW_ODE_DERIVATIVE_RE.search(lean_code)):
        return False, (
            "theorem binding check failed: unbound derivative token "
            "d<var>/dt in theorem"
        )
    expected_goal = consequence["goal"]
    if (_normalize_statement_whitespace(statement)
            != _normalize_statement_whitespace(expected_goal)):
        return False, (
            "theorem binding check failed: theorem statement mismatch "
            f"(found {statement!r}, expected {expected_goal!r})"
        )
    emitted_hypotheses = _extract_emitted_hypotheses(lean_code)
    if _hypothesis_matches_goal(emitted_hypotheses, [statement, expected_goal]):
        return False, (
            "theorem binding check failed: emitted hypothesis is identical "
            "to the theorem goal"
        )
    expected_hypothesis = _normalize_statement_whitespace(
        consequence["hypothesis"])
    binder_propositions = _extract_emitted_binder_propositions(lean_code)
    if not any(
        _normalize_statement_whitespace(prop) == expected_hypothesis
        for prop in binder_propositions
    ):
        return False, (
            "theorem binding check failed: missing HasDerivAt hypothesis "
            "binder matching the ODE consequence"
        )
    return True, ""

def _verify_statement_binding(
    node: Optional[ASTNode],
    inferred_type: str,
    lean_code: str,
) -> Tuple[bool, str]:
    """Fail-closed check that *lean_code* states the canonical AST *node*.

    Extracts the theorem statement text, reparses it strictly through the
    parser, and requires the reparsed canonical rendering to equal
    ``ast_to_lean(node)``.  Closed statements may carry the exact generated
    type-ascription wrapper for the inferred type; any other difference,
    malformed text, or parse failure fails closed.
    """
    if isinstance(node, ODE):
        return _verify_ode_statement_binding(node, lean_code)
    expected = ast_to_lean(node)
    if expected is None:
        return False, (
            "theorem binding check failed: unsupported AST has no canonical "
            "Lean statement"
        )
    header, error = _extract_theorem_header(lean_code)
    if error or header is None:
        return False, error or "theorem binding check failed: missing theorem header"
    statement = header["statement"]
    if not statement.strip():
        return False, "theorem binding check failed: missing theorem statement"
    emitted_hypotheses = _extract_emitted_hypotheses(lean_code)
    if _hypothesis_matches_goal(emitted_hypotheses, [statement, expected]):
        return False, (
            "theorem binding check failed: emitted hypothesis is identical "
            "to the theorem goal"
        )

    # Fast path: the statement text strict-parses.  Its reparsed canonical
    # AST must equal the canonical AST of the original expression.
    parsed, _free_vars, parse_error = parse_statement_strict(statement)
    if parse_error is None and parsed is not None:
        reparsed_canonical = ast_to_lean(parsed)
        if reparsed_canonical is None:
            return False, (
                "theorem binding check failed: reparsed theorem statement "
                "has no canonical Lean rendering"
            )
        if reparsed_canonical != expected:
            return False, (
                "theorem binding check failed: theorem statement mismatch "
                f"(found {reparsed_canonical!r}, expected {expected!r})"
            )
        return True, ""

    # Closed statements are emitted with both sides ascribed at the inferred
    # type.  Accept ONLY the exact generated ascription form, then reparse
    # the underlying statement to prove its canonical AST matches.
    lean_type = "ℝ" if inferred_type == "Real" else inferred_type
    ascribed = _ascribe_sides(expected, lean_type) if lean_type else None
    if ascribed is not None and re.sub(r"\s+", " ", statement).strip() == re.sub(
        r"\s+", " ", ascribed
    ).strip():
        plain = _strip_exact_type_ascriptions(statement, lean_type)
        if plain is None:
            return False, (
                "theorem binding check failed: could not strip ascribed "
                "theorem statement"
            )
        parsed_plain, _free_vars, plain_error = parse_statement_strict(plain)
        if plain_error is not None or parsed_plain is None:
            return False, (
                "theorem binding check failed: could not reparse ascribed "
                f"theorem statement: {plain_error or 'unparseable'}"
            )
        reparsed_canonical = ast_to_lean(parsed_plain)
        if reparsed_canonical != expected:
            return False, (
                "theorem binding check failed: ascribed statement reparses "
                f"to {reparsed_canonical!r}, expected {expected!r}"
            )
        return True, ""

    return False, (
        "theorem binding check failed: theorem statement is missing, "
        f"malformed, or does not parse canonically ({parse_error or 'parse error'})"
    )

_TYPE_ALIASES = {
    "ℝ": "ℝ",
    "Real": "ℝ",
    "ℕ": "ℕ",
    "Nat": "ℕ",
    "ℤ": "ℤ",
    "Int": "ℤ",
    "ℚ": "ℚ",
    "Rat": "ℚ",
    "Bool": "Bool",
}

_BINDER_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

_EXPR_OP_TOKENS = frozenset({
    "(", ")", "+", "-", "*", "/", "^", "=", "<", ">", "≤", "≥", "≠",
    "<=", ">=", "!=", "==", ":", ",", "→", "->", "←", "↔", "∧", "∨",
})

_COMPARISON_TOKEN_MAP = {
    "=": "=", "<": "<", ">": ">", "≤": "≤", "≥": "≥", "≠": "≠",
    "<=": "≤", ">=": "≥", "!=": "≠",
}

def _canonicalize_type_text(text: Any) -> Optional[str]:
    """Parse a restricted Lean type with right-associative ``→``.

    Arrow nesting is preserved canonically: ``(ℝ → ℝ) → ℝ`` and
    ``ℝ → ℝ → ℝ`` (which is ``ℝ → (ℝ → ℝ)``) are distinct.  Type aliases
    (``Real``/``ℝ`` etc.) normalize to their unicode form.  Returns None on
    anything outside the restricted type language.
    """
    if not isinstance(text, str):
        return None
    tokens: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch in "()":
            tokens.append(ch)
            i += 1
            continue
        if ch == "→":
            tokens.append("→")
            i += 1
            continue
        if ch == "-" and i + 1 < n and text[i + 1] == ">":
            tokens.append("→")
            i += 2
            continue
        start = i
        while i < n:
            cur = text[i]
            if cur.isspace() or cur in "()→":
                break
            if cur == "-" and i + 1 < n and text[i + 1] == ">":
                break
            i += 1
        if i == start:
            return None
        tokens.append(text[start:i])
    if not tokens:
        return None

    def parse_atom(idx: int):
        if idx >= len(tokens):
            return None
        tok = tokens[idx]
        if tok == "(":
            res = parse_type(idx + 1)
            if res is None:
                return None
            inner, nxt = res
            if nxt >= len(tokens) or tokens[nxt] != ")":
                return None
            return inner, nxt + 1
        if tok in (")", "→"):
            return None
        canon = _TYPE_ALIASES.get(tok)
        if canon is None:
            if _DOTTED_IDENTIFIER_RE.fullmatch(tok):
                root, rest = tok.split(".", 1)
                root_canon = _TYPE_ALIASES.get(root)
                if root_canon is not None:
                    return ("atom", root_canon + "." + rest), idx + 1
            return None
        return ("atom", canon), idx + 1

    def parse_type(idx: int):
        res = parse_atom(idx)
        if res is None:
            return None
        left, idx = res
        if idx < len(tokens) and tokens[idx] == "→":
            right_res = parse_type(idx + 1)
            if right_res is None:
                return None
            right, idx = right_res
            return ("arrow", left, right), idx
        return left, idx

    parsed = parse_type(0)
    if parsed is None:
        return None
    node, end = parsed
    if end != len(tokens):
        return None

    def render(node) -> str:
        if node[0] == "atom":
            return node[1]
        left, right = node[1], node[2]
        left_text = render(left)
        if left[0] == "arrow":
            left_text = "(" + left_text + ")"
        return left_text + " → " + render(right)

    return render(node)

def _tokenize_lean_expression(text: str) -> Optional[List[str]]:
    """Tokenize the restricted Lean expression language used by statements."""
    tokens: List[str] = []
    i = 0
    n = len(text)

    def is_ident_start(ch: str) -> bool:
        return ch.isalpha() or ch == "_" or ch in "ℝℕℤℚℂ"

    def is_ident_continue(ch: str) -> bool:
        return ch.isalnum() or ch in "_.'ℝℕℤℚℂ"

    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch in "(),":
            tokens.append(ch)
            i += 1
            continue
        if ch == ":":
            tokens.append(ch)
            i += 1
            continue
        two = text[i:i + 2]
        if two in ("<=", ">=", "!=", "==", "->"):
            tokens.append(two)
            i += 2
            continue
        if ch in "+-*/^=<>":
            tokens.append(ch)
            i += 1
            continue
        if ch in "≤≥≠∧∨→←↔":
            tokens.append(ch)
            i += 1
            continue
        if ch.isdigit():
            start = i
            i += 1
            while i < n and text[i].isdigit():
                i += 1
            if i < n and text[i] == "." and i + 1 < n and text[i + 1].isdigit():
                i += 1
                while i < n and text[i].isdigit():
                    i += 1
            tokens.append(text[start:i])
            continue
        if is_ident_start(ch):
            start = i
            i += 1
            while i < n and is_ident_continue(text[i]):
                i += 1
            tokens.append(text[start:i])
            continue
        return None
    return tokens

def _normalize_lean_expression(text: Any, inferred_type: str) -> Optional[str]:
    """Canonically normalize a restricted Lean expression or return None.

    Precedence follows Lean's parsing of generated statements: function
    application > ``^`` > unary minus > ``*``/``/`` > ``+``/``-`` >
    comparisons.  Redundant parentheses, whitespace, and type ascriptions
    whose type equals *inferred_type* (modulo Real/ℝ etc. aliases) are
    accepted; every other ascription/coercion is rejected fail-closed.
    """
    if not isinstance(text, str) or not text.strip():
        return None
    inferred_canon = _canonicalize_type_text(inferred_type)
    if inferred_canon is None:
        return None
    tokens = _tokenize_lean_expression(text)
    if tokens is None or not tokens:
        return None

    def parse_atom(toks: List[str], i: int):
        if i >= len(toks):
            return None
        tok = toks[i]
        if tok == "(":
            depth = 0
            j = i
            while j < len(toks):
                if toks[j] == "(":
                    depth += 1
                elif toks[j] == ")":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            if j >= len(toks) or depth != 0:
                return None
            inner = toks[i + 1:j]
            if not inner:
                return None
            colon_idx = None
            d = 0
            for k, t in enumerate(inner):
                if t == "(":
                    d += 1
                elif t == ")":
                    d -= 1
                    if d < 0:
                        return None
                elif t == ":" and d == 0:
                    if colon_idx is not None:
                        return None
                    colon_idx = k
            if d != 0:
                return None
            if colon_idx is not None:
                expr_toks = inner[:colon_idx]
                type_toks = inner[colon_idx + 1:]
                if not expr_toks or not type_toks:
                    return None
                val = parse_full(expr_toks)
                if val is None:
                    return None
                ascribed = _canonicalize_type_text(" ".join(type_toks))
                if ascribed is None or ascribed != inferred_canon:
                    return None
                return val, j + 1
            val = parse_full(inner)
            if val is None:
                return None
            return val, j + 1
        if tok in _EXPR_OP_TOKENS:
            return None
        return ("atom", tok), i + 1

    def parse_application(toks: List[str], i: int):
        res = parse_atom(toks, i)
        if res is None:
            return None
        node, i = res
        while i < len(toks):
            tok = toks[i]
            if tok == "(" or tok not in _EXPR_OP_TOKENS:
                nxt = parse_atom(toks, i)
                if nxt is None:
                    return None
                arg, i = nxt
                node = ("app", node, arg)
            else:
                break
        return node, i

    def parse_power(toks: List[str], i: int):
        res = parse_application(toks, i)
        if res is None:
            return None
        base, i = res
        if i < len(toks) and toks[i] == "^":
            exp_res = parse_unary(toks, i + 1)
            if exp_res is None:
                return None
            exp, i = exp_res
            base = ("bin", "^", base, exp)
        return base, i

    def parse_unary(toks: List[str], i: int):
        if i < len(toks) and toks[i] == "-":
            res = parse_unary(toks, i + 1)
            if res is None:
                return None
            inner, i = res
            return ("neg", inner), i
        return parse_power(toks, i)

    def parse_multiplicative(toks: List[str], i: int):
        res = parse_unary(toks, i)
        if res is None:
            return None
        left, i = res
        while i < len(toks) and toks[i] in ("*", "/"):
            op = toks[i]
            nxt = parse_unary(toks, i + 1)
            if nxt is None:
                return None
            right, i = nxt
            left = ("bin", op, left, right)
        return left, i

    def parse_additive(toks: List[str], i: int):
        res = parse_multiplicative(toks, i)
        if res is None:
            return None
        left, i = res
        while i < len(toks) and toks[i] in ("+", "-"):
            op = toks[i]
            nxt = parse_multiplicative(toks, i + 1)
            if nxt is None:
                return None
            right, i = nxt
            left = ("bin", op, left, right)
        return left, i

    def parse_comparison(toks: List[str], i: int):
        res = parse_additive(toks, i)
        if res is None:
            return None
        left, i = res
        while i < len(toks) and toks[i] in _COMPARISON_TOKEN_MAP:
            op = _COMPARISON_TOKEN_MAP[toks[i]]
            nxt = parse_additive(toks, i + 1)
            if nxt is None:
                return None
            right, i = nxt
            left = ("bin", op, left, right)
        return left, i

    def parse_full(toks: List[str]):
        res = parse_comparison(toks, 0)
        if res is None:
            return None
        node, idx = res
        if idx != len(toks):
            return None
        return node

    node = parse_full(tokens)
    if node is None:
        return None

    def render(node) -> str:
        kind = node[0]
        if kind == "atom":
            return node[1]
        if kind == "neg":
            return "(neg " + render(node[1]) + ")"
        if kind == "app":
            return "(app " + render(node[1]) + " " + render(node[2]) + ")"
        return (
            "(" + node[1] + " " + render(node[2]) + " "
            + render(node[3]) + ")"
        )

    return render(node)

def _strict_scan_binder_groups(text: str) -> Optional[List[str]]:
    """Extract top-level ``(...)`` groups, rejecting any other content."""
    if not isinstance(text, str):
        return None
    groups: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text[i].isspace():
            i += 1
            continue
        if text[i] != "(":
            return None
        depth = 0
        start = i
        while i < n:
            if text[i] == "(":
                depth += 1
            elif text[i] == ")":
                depth -= 1
                if depth == 0:
                    i += 1
                    break
            i += 1
        if depth != 0:
            return None
        groups.append(text[start:i])
    return groups

def _binder_group_parts(group: str) -> Optional[Tuple[List[str], str]]:
    split = _split_binder_group(group)
    if split is None:
        return None
    names_text, proposition = split
    names = names_text.split()
    if not names:
        return None
    if any(not _BINDER_NAME_RE.fullmatch(name) for name in names):
        return None
    return names, proposition

def _expected_statement_parts(
    header_binders: str, inferred_type: str
) -> Tuple[Optional[List[Tuple[str, str]]],
           Optional[List[Tuple[str, str]]], str]:
    groups = _strict_scan_binder_groups(header_binders)
    if groups is None:
        return None, None, "malformed emitted binder groups"
    binders: List[Tuple[str, str]] = []
    hyps: List[Tuple[str, str]] = []
    for group in groups:
        parts = _binder_group_parts(group)
        if parts is None:
            return None, None, "malformed emitted binder group"
        names, proposition = parts
        type_canon = _canonicalize_type_text(proposition)
        if type_canon is not None:
            for name in names:
                binders.append((name, type_canon))
        else:
            prop_canon = _normalize_lean_expression(proposition, inferred_type)
            if prop_canon is None:
                return None, None, (
                    "cannot normalize emitted binder proposition "
                    f"{proposition!r}"
                )
            for name in names:
                hyps.append((name, prop_canon))
    return binders, hyps, ""

def _split_top_level_arrows(text: str) -> Optional[List[str]]:
    segments: List[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
            if depth < 0:
                return None
        elif depth == 0 and ch == "→":
            seg = text[start:i].strip()
            if not seg:
                return None
            segments.append(seg)
            start = i + 1
        elif depth == 0 and text[i:i + 2] == "->":
            seg = text[start:i].strip()
            if not seg:
                return None
            segments.append(seg)
            start = i + 2
            i += 1
        i += 1
    if depth != 0:
        return None
    last = text[start:].strip()
    if not last:
        return None
    segments.append(last)
    return segments

def _parse_oracle_statement_type(
    text: str,
) -> Optional[Tuple[List[Tuple[List[str], str]], List[str]]]:
    """Parse optional ``∀ binders,`` prefixes and top-level ``→`` segments."""
    if not isinstance(text, str) or not text.strip():
        return None
    s = text.strip()
    entries: List[Tuple[List[str], str]] = []
    while s:
        if s.startswith("∀"):
            after = s[1:]
        elif re.match(r"^forall\b", s):
            after = s[6:]
        else:
            break
        pos = 0
        n = len(after)
        groups: List[str] = []
        while True:
            while pos < n and after[pos].isspace():
                pos += 1
            if pos >= n:
                return None
            if after[pos] == ",":
                if not groups:
                    return None
                pos += 1
                break
            if after[pos] != "(":
                return None
            depth = 0
            start = pos
            while pos < n:
                ch = after[pos]
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        pos += 1
                        break
                pos += 1
            if depth != 0:
                return None
            groups.append(after[start:pos])
        if not groups:
            return None
        for group in groups:
            parts = _binder_group_parts(group)
            if parts is None:
                return None
            entries.append(parts)
        s = after[pos:].lstrip()
        if not s:
            return None
    segments = _split_top_level_arrows(s)
    if segments is None:
        return None
    return entries, segments

def compare_oracle_statement(
    oracle_statement: Any,
    lean_code: Any,
    node: Optional[ASTNode],
    inferred_type: Any,
) -> Tuple[bool, str]:
    """Fail-closed semantic comparison of the elaborated oracle statement.

    Compares expected binders/hypotheses/goal derived from *lean_code* and
    *node* with the Lean-elaborated *oracle_statement*, accepting only
    pretty-printer normalization (grouped binders, redundant parentheses,
    whitespace, and type ascriptions matching *inferred_type*).
    """
    if not isinstance(oracle_statement, str) or not oracle_statement.strip():
        return False, "oracle semantic comparison failed: empty oracle statement"
    if not isinstance(lean_code, str) or not lean_code.strip():
        return False, "oracle semantic comparison failed: empty lean_code"
    if node is None:
        return False, "oracle semantic comparison failed: missing AST node"
    if not isinstance(inferred_type, str) or not inferred_type.strip():
        return False, "oracle semantic comparison failed: missing inferred type"
    if _canonicalize_type_text(inferred_type) is None:
        return False, (
            "oracle semantic comparison failed: unsupported inferred type "
            f"{inferred_type!r}"
        )
    header, header_error = _extract_theorem_header(lean_code)
    if header_error or header is None:
        return False, (
            "oracle semantic comparison failed: "
            + (header_error or "missing theorem header")
        )
    if isinstance(node, ODE):
        consequence = ode_to_lean_consequence(node)
        if consequence is None:
            return False, (
                "oracle semantic comparison failed: unsupported ODE has no "
                "canonical consequence"
            )
        if (_normalize_statement_whitespace(header["statement"])
                != _normalize_statement_whitespace(consequence["goal"])):
            return False, (
                "oracle semantic comparison failed: ODE theorem statement "
                "does not match its canonical consequence"
            )
        expected_goal_text = consequence["goal"]
    else:
        expected_goal_text = header["statement"]

    expected_binders, expected_hyps, parts_error = _expected_statement_parts(
        header["binders"], inferred_type)
    if expected_binders is None or expected_hyps is None:
        return False, "oracle semantic comparison failed: " + parts_error
    expected_goal = _normalize_lean_expression(
        expected_goal_text, inferred_type)
    if expected_goal is None:
        return False, (
            "oracle semantic comparison failed: cannot normalize expected "
            f"goal {expected_goal_text!r}"
        )

    parsed = _parse_oracle_statement_type(oracle_statement)
    if parsed is None:
        return False, (
            "oracle semantic comparison failed: cannot parse oracle "
            "statement type"
        )
    entries, segments = parsed
    oracle_binders: List[Tuple[str, str]] = []
    oracle_hyps: List[Tuple[Optional[str], str]] = []
    for names, proposition in entries:
        type_canon = _canonicalize_type_text(proposition)
        if type_canon is not None:
            for name in names:
                oracle_binders.append((name, type_canon))
        else:
            prop_canon = _normalize_lean_expression(proposition, inferred_type)
            if prop_canon is None:
                return False, (
                    "oracle semantic comparison failed: cannot normalize "
                    f"oracle binder proposition {proposition!r}"
                )
            for name in names:
                oracle_hyps.append((name, prop_canon))
    for antecedent in segments[:-1]:
        canon = _normalize_lean_expression(antecedent, inferred_type)
        if canon is None:
            return False, (
                "oracle semantic comparison failed: cannot normalize oracle "
                f"hypothesis {antecedent!r}"
            )
        oracle_hyps.append((None, canon))
    oracle_goal = _normalize_lean_expression(segments[-1], inferred_type)
    if oracle_goal is None:
        return False, (
            "oracle semantic comparison failed: cannot normalize oracle "
            f"goal {segments[-1]!r}"
        )

    if oracle_binders != expected_binders:
        return False, (
            "oracle semantic comparison failed: binder sequence mismatch "
            f"(oracle {oracle_binders!r}, expected {expected_binders!r})"
        )
    if len(oracle_hyps) != len(expected_hyps):
        return False, (
            "oracle semantic comparison failed: hypothesis count mismatch "
            f"(oracle {len(oracle_hyps)}, expected {len(expected_hyps)})"
        )
    for (oracle_name, oracle_prop), (expected_name, expected_prop) in zip(
        oracle_hyps, expected_hyps,
    ):
        if oracle_prop != expected_prop:
            return False, (
                "oracle semantic comparison failed: hypothesis mismatch "
                f"(oracle {oracle_prop!r}, expected {expected_prop!r})"
            )
        if oracle_name is not None and oracle_name != expected_name:
            return False, (
                "oracle semantic comparison failed: hypothesis binder name "
                f"mismatch (oracle {oracle_name!r}, expected {expected_name!r})"
            )
    if oracle_goal != expected_goal:
        return False, (
            "oracle semantic comparison failed: goal mismatch "
            f"(oracle {oracle_goal!r}, expected {expected_goal!r})"
        )
    return True, ""

def _split_relation(expression: str) -> Optional[Tuple[str, str, str]]:
    """Split a statement at its top-level relation operator.

    Returns ``(left, right, operator)`` -- the two sides with the text they
    were written with, so ascribing them does not change the statement, and
    the operator itself so an ascribed statement keeps its RELATION (a
    ``!=`` must not come back as an ``=``) -- or None when the statement has
    no top-level relation.
    """
    depth = 0
    i = 0
    n = len(expression)
    while i < n:
        ch = expression[i]
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        elif depth == 0:
            two = expression[i:i + 2]
            if two in ('!=', '<=', '>='):
                return expression[:i].strip(), expression[i + 2:].strip(), two
            if ch in ('=', '<', '>', '≠'):
                return expression[:i].strip(), expression[i + 1:].strip(), ch
        i += 1
    return None

def _ascribe_sides(lean_expression: str, lean_type: str) -> Optional[str]:
    """The statement with BOTH sides of its relation ascribed at *lean_type*.

    Returns None when the statement has no top-level relation: there is
    nothing to ascribe then, and the statement is elaborated as written.
    The relation itself is preserved, so a ``!=`` does not come back as an
    ``=``.
    """
    sides = _split_relation(lean_expression)
    if sides is None:
        return None
    lhs, rhs, operator = sides
    return f"({lhs} : {lean_type}) {operator} ({rhs} : {lean_type})"
