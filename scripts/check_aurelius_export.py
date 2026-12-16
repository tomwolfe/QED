#!/usr/bin/env python3
"""Standalone export gate for QED/AureliusExport.lean.

Compiles the export file through the generic multi-theorem axiom audit:
every theorem/lemma gets a ``#print axioms`` report, every report is parsed,
missing reports fail, sorry-dependent theorems fail, and axioms outside
``{propext, Classical.choice, Quot.sound}`` fail. The checker also records
the file hash and optional generated audit artifact.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

QED_ROOT = Path(__file__).resolve().parent.parent
if str(QED_ROOT) not in sys.path:
    sys.path.insert(0, str(QED_ROOT))

from axiom_audit import ALLOWED_AXIOMS, audit_file  # noqa: E402

DEFAULT_EXPORT = QED_ROOT / "AureliusExport.lean"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--export", type=Path, default=DEFAULT_EXPORT)
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--timeout", type=int, default=600)
    args = ap.parse_args(argv)
    result = audit_file(
        args.export,
        repo_root=QED_ROOT,
        allowed=ALLOWED_AXIOMS,
        timeout=args.timeout,
        write_json=args.json_out,
    )
    print(json.dumps(result, indent=2, sort_keys=True))
    if not result["ok"]:
        print("AURELIUS EXPORT GATE FAILED: " + "; ".join(result["violations"]),
              file=sys.stderr)
        return 1
    print(
        f"AURELIUS EXPORT GATE OK: {len(result['declarations'])} theorems, "
        f"all axiom reports parsed and within {sorted(ALLOWED_AXIOMS)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
