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
from typing import Any, Dict, List, Tuple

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
_SECTION_RE = re.compile(r"^[ \t]*(?:section|noncomputable section|open[ \t]+.*)[ \t]*$")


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
