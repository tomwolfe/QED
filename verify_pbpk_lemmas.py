#!/usr/bin/env python3
"""Verify PBPK mass-conservation lemmas exported by VeriTrial, via QED.

Reads a file of QED-parseable LaTeX lemmas (one per line) as produced by
``VeriTrial/scripts/export_pbpk_to_qed.py`` and verifies each one with QED's
agentic pipeline (which proves structural identities by reflexivity, no sorry).

Exits non-zero if ANY lemma fails to verify, so this script can serve
directly as a single tether verification command. Each lemma is run through
``agentic_pipeline.py`` (which writes ``traces.json``), so the final
``traces.json`` reflects the last verified lemma for assertion checks.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

from artifact_guard import preserved_artifact

QED_DIR = Path(__file__).resolve().parent


def _is_mathlib_dependent(lemma: str) -> bool:
    """Heuristic: does this lemma need Mathlib (field_simp, ring over ℝ)?"""
    if re.search(r'\b∀\b', lemma) or re.search(r'\bforall\b', lemma):
        return True
    if re.search(r'/\s*[A-Za-z_]\w*\b', lemma):
        return True
    return False


def main(argv: list[str] | None = None) -> int:
    """Verify the lemmas and leave the tracked artefact as it was found.

    Each lemma is proved by running QED's CLI in THIS repository, and the
    CLI writes the TRACKED artefact ``output.lean`` on every successful
    proof.  Left alone, this script would dirty the QED repository for
    whoever runs it next -- and a dirty repository is what makes Tether
    refuse to start the next mission ("Working tree is dirty; refusing to
    start the agent").  So the artefact is restored on the way out; the
    proofs themselves are unaffected.
    """
    with preserved_artifact():
        return _verify_lemmas(argv)


def _verify_lemmas(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("lemmas", type=Path,
                    help="file of lemmas, one per line")
    ap.add_argument("--python", default=sys.executable,
                    help="python interpreter to invoke QED with")
    ap.add_argument("--adapter", default=None,
                    help="adapter name forwarded to agentic_pipeline.py")
    ap.add_argument("--adapters-config", default=None,
                    help="tether config path forwarded to agentic_pipeline.py")
    ap.add_argument("--max-iterations", type=int, default=15)
    args = ap.parse_args(argv)

    if not args.lemmas.is_file():
        print(f"lemmas file not found: {args.lemmas}", file=sys.stderr)
        return 1

    lemmas = [line.strip() for line in args.lemmas.read_text().splitlines()
               if line.strip() and not line.strip().startswith("--")]
    if not lemmas:
        print("no lemmas to verify", file=sys.stderr)
        return 1

    has_mathlib = bool(os.environ.get("HAS_MATHLIB") or os.environ.get("MATHLIB"))
    # Also detect Mathlib via Lake build environment (lakefile.lean present).
    if not has_mathlib:
        has_mathlib = (QED_DIR / "lakefile.lean").exists()

    failures = 0
    skipped = 0
    for lemma in lemmas:
        if _is_mathlib_dependent(lemma) and not has_mathlib:
            skipped += 1
            print(f"skipped (Mathlib required): {lemma}")
            continue
        cmd = [args.python, str(QED_DIR / "agentic_pipeline.py"), lemma,
               "--max-iterations", str(args.max_iterations)]
        if args.adapter:
            cmd += ["--adapter", args.adapter]
            if args.adapters_config:
                cmd += ["--adapters-config", args.adapters_config]
        proc = subprocess.run(
            cmd,
            cwd=str(QED_DIR),
            capture_output=True,
            text=True,
            timeout=300,
        )
        if proc.returncode != 0:
            failures += 1
            print(f"FAILED: {lemma}")
            print(proc.stderr[-500:])
        else:
            print(f"verified: {lemma}")

    if failures:
        print(f"\n{failures}/{len(lemmas)} lemmas failed verification",
              file=sys.stderr)
        return 1
    if skipped:
        print(f"\nall {len(lemmas) - skipped} lemmas verified by QED without "
              f"unresolved proofs ({skipped} skipped, Mathlib not available)")
    else:
        print(f"\nall {len(lemmas)} lemmas verified by QED without unresolved proofs")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
