"""Isolated audit-trail and axiom-report helpers for QED."""
from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

def _output_line_for_match(output: str, start: int, end: int) -> str:
    """Return the complete stripped output line containing a regex match."""
    line_start = output.rfind("\n", 0, start) + 1
    line_end = output.find("\n", end)
    if line_end == -1:
        line_end = len(output)
    return output[line_start:line_end].strip()

def _validate_clean_axiom_report(
    report: Any,
) -> Tuple[bool, str]:
    """Fail-closed revalidation of a parsed axiom report structure."""
    if not isinstance(report, dict):
        return False, "missing parsed axiom report"
    target = report.get("target")
    if not isinstance(target, str) or not target.strip():
        return False, "axiom report is missing the target theorem name"
    axioms = report.get("axioms")
    if not isinstance(axioms, list):
        return False, "axiom report is missing the axiom list"
    for ax in axioms:
        if not isinstance(ax, str) or not ax.strip():
            return False, "axiom report contains an invalid axiom entry"
        if re.search(r"\bsorry", ax, re.IGNORECASE):
            return False, f"axiom report shows sorry ({ax})"
        if re.search(r"\b(?:admit|axiom)\b", ax):
            return False, f"axiom report shows forbidden axiom ({ax})"
        if ax not in ALLOWED_AXIOMS:
            return False, f"axiom report contains unapproved axiom ({ax})"
    if report.get("clean") is not True:
        return False, "axiom report is not marked clean"
    raw_line = report.get("raw_line")
    if not isinstance(raw_line, str) or not raw_line.strip():
        return False, "axiom report is missing the raw report line"
    return True, ""


class LeanAuditMixin:
    def check_for_sorry(self, lean_source: str, compiler_output: str) -> Tuple[bool, str]:
        """
        Check if output contains sorry or sorryAx.
        
        Uses word-boundary matching to avoid false positives from identifiers
        containing "sorry" as a substring.
        
        Args:
            lean_source: The Lean source code
            compiler_output: Compiler stdout/stderr
            
        Returns:
            (has_sorry, reason)
        """
        # Check source for sorry or sorryAx (word boundary match)
        # Check fully-qualified patterns first to get specific reason
        if re.search(r'\bLean\.Elab\.Tactic\.sorry\b', lean_source):
            return True, "Lean source contains 'Lean.Elab.Tactic.sorry'"
        if re.search(r'\bTactic\.sorry\b', lean_source):
            return True, "Lean source contains 'Tactic.sorry'"
        if re.search(r'\bsorryAx\b', lean_source):
            return True, "Lean source contains 'sorryAx'"
        if re.search(r'\badmit\b', lean_source):
            return True, "Lean source contains 'admit'"
        if re.search(r'\baxiom\b', lean_source):
            return True, "Lean source contains 'axiom'"
        if re.search(r'\bsorry\b', lean_source):
            return True, "Lean source contains 'sorry'"
        
        # Check compiler output for sorry or sorryAx (word boundary match)
        if re.search(r'\bsorryAx\b', compiler_output):
            return True, "Compiler output mentions 'sorryAx'"
        if re.search(r'\badmit\b', compiler_output):
            return True, "Compiler output mentions 'admit'"
        if re.search(r'\baxiom\b', compiler_output):
            return True, "Compiler output mentions 'axiom'"
        
        # Check for Lean 4 warning patterns indicating sorry usage.
        #
        # Lean 4.33 reports a sorry proof as
        #     warning: declaration uses `sorry`
        # -- the token is BACKTICK-quoted, so the literal substring
        # "uses sorry" never appears and a detector written for the bare
        # form matches nothing. Those detectors were therefore dead code:
        # only the generic catch-all below could ever fire, and the precise
        # reasons they were written to produce were unreachable.
        #
        # Match the quoted AND the bare form so the specific detectors are
        # live again; the generic catch-all stays as the backstop.
        if re.search(r'declaration uses\s+[`\'"]?sorry\b', compiler_output):
            return True, "Compiler output indicates declaration uses sorry"
        if re.search(r'warning:.*uses\s+[`\'"]?sorry\b', compiler_output):
            return True, "Compiler output warning indicates sorry usage"
        if re.search(r'uses\s+sorryAx\b', compiler_output):
            return True, "Compiler output indicates uses sorryAx"
        
        if re.search(r'\bsorry\b', compiler_output):
            return True, "Compiler output mentions 'sorry'"
        
        return False, ""

    @staticmethod
    def _declared_theorem_names(lean_source: str) -> List[str]:
        """Names of the theorems/lemmas declared in *lean_source*.

        Used to bind the axioms check to the declaration that is really in
        the file, instead of assuming a fixed name. Attributes and the
        standard modifiers are tolerated so that a decorated declaration is
        still recognised.
        """
        return re.findall(
            r'^[ \t]*(?:@\[[^\]]*\][ \t]*)*'
            r'(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*'
            r'(?:theorem|lemma)[ \t]+([A-Za-z_][A-Za-z0-9_\'.]*)',
            lean_source,
            re.MULTILINE,
        )

    def write_trace(self, result: Dict[str, Any],
                    path: Optional[str] = None) -> bool:
        """Write the audit trail for *result* to the trace file.

        The trace is a REQUIRED output (the README promises it on both
        success and failure), so it is written by ``run()`` -- the public
        entry point -- rather than only by the CLI.  A programmatic caller
        that forgets to write it would otherwise leave the check "was
        traces.json written?" satisfied by whatever file happened to be on
        disk already, which is how a stale trace passes for a fresh one.

        Writing the trace must never turn a VERIFIED proof into a crash:
        an unwritable path is reported in the result (``trace_error``) and
        the run's verdict is left untouched.

        Returns:
            True when the trace was written, False when it could not be.
        """
        target = Path(path or self.trace_path)
        try:
            target.write_text(
                json.dumps(result, indent=2, default=str), encoding='utf-8')
        except (OSError, TypeError, ValueError) as e:
            result['trace_error'] = f"Failed to write {target}: {e}"
            return False
        return True

    def write_artifact(self, result: Dict[str, Any],
                       path: Optional[str] = None) -> bool:
        """Write the VERIFIED Lean source to the artefact file.

        Only a successful run produces an artefact: a failed run must not
        leave a stale proof behind that a reader could mistake for the
        current one.  The bytes written are exactly the source that was
        compiled, so the artefact recompiles on its own.

        Defense in depth: even when the caller claims success, a source
        carrying a sorry placeholder (`sorry`, `sorryAx`, `admit`, `axiom`)
        is never written.  The gate in `execute_tactic_loop` should already
        have rejected it; this keeps a future success-path bug from
        producing a sorry-bearing artefact.

        Returns:
            True when the artefact was written, False when it could not be
            (or when the run did not succeed).
        """
        if not result.get('success'):
            return False
        source = result.get('lean_code') or ''
        if not source.strip():
            return False
        has_sorry, sorry_reason = self.check_for_sorry(source, '')
        if has_sorry:
            result['artifact_error'] = (
                f"Refused to write artefact with sorry placeholder: {sorry_reason}"
            )
            return False
        target = Path(path or self.artifact_path)
        try:
            target.write_text(source, encoding='utf-8')
        except OSError as e:
            result['artifact_error'] = f"Failed to write {target}: {e}"
            return False
        return True
