# QED: Lean 4 Agentic Pipeline

A CLI-based agentic pipeline that converts constrained mathematical statements in a declared LaTeX-like syntax into verified Lean 4 code, using iterative tactic search to resolve proof errors.

## Features

- **Input Validation**: Strictly parses the declared statement grammar and rejects malformed, unsupported, bare, or non-mathematical input with a precise reason
- **Lean 4 Integration**: Compiles and executes Lean 4 code automatically
- **Canonical AST Translation**: The parsed AST is the sole source for type inference, tactic selection, statement hashing, and Lean statement generation. A canonical AST printer renders the theorem statement (implicit multiplication `2ab` → `((2 * a) * b)`, declared macros such as `\frac`, `\cdot`, `\le`, `!=` → `≠`); the printed Lean statement is reparsed/canonically compared against the input AST before success is accepted. Only the declared macro vocabulary (`parser.SUPPORTED_MACROS`) is supported; unknown macros, malformed input, and unsupported statements fail closed. This is not an arbitrary LaTeX translator.
- **Agentic Tactic Search**: Automatically selects and applies proof tactics based on AST analysis
- **Audit Trail**: Maintains detailed traces of all attempts and corrections
- **Sorry Detection**: Regex-based detection of `sorry` and `sorryAx` in compiler output and source
- **Max Iteration Control**: Prevents token spiraling with configurable iteration limits
- **Strict No-Sorry Verification**: Success only when final Lean file contains no `sorry`
- **AST-Aware Tactic Selection**: The policy is decided from the statement's AST (a reflexive statement, a field division, a polynomial, an ordered claim, a closed numeric equality), never from the text of the statement
- **Goal-State-Aware Selection**: `select_tactic` also reads the local hypotheses and the ambient type: a goal that is already in the context is closed by `assumption`, a claim about the signs of the factors by `positivity`
- **Composed Tactic Chains**: Candidate chains are built from atomic steps, so `intros; field_simp; ring` is derived from the statement rather than written as one literal
- **ODE / Rate-of-Change Awareness**: Recognizes `d<var>/dt = <rhs>` ODEs (`parser.is_ode`, `parser.parse_ode`) and derivative notation anywhere (`parser.is_derivative` — a division by the time variable); `get_tactic_candidates` prioritizes `dsimp` / `field_simp` / `ring` for derivative / rate-of-change inputs
- **Comprehensive Sorry Detection**: Detects `sorry`, `sorryAx`, `Tactic.sorry`, and `Lean.Elab.Tactic.sorry`
- **Fail-Closed Axiom Verification**: Parses the `#print axioms` report for the target theorem; compile errors, missing reports, `sorry`/`sorryAx`/`admit`/`axiom`, or axioms outside `{propext, Classical.choice, Quot.sound}` fail closed
- **Statement/Proof Binding**: Every successful result and trace binds inferred type, free-variable binders, denominator/positivity assumptions, canonical statement + SHA-256 statement hash, exact proof source SHA-256, and the parsed axiom report

## Requirements

- Python 3.11+
- Lean 4 (v4.33.0, pinned in `lean-toolchain`; mathlib at matching tag `v4.33.0`) via elan (optional - pipeline handles missing Lean gracefully)
- Mathlib4 (automatically downloaded by Lean compiler)

## Installation

1. Install elan (Lean package manager):
```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
```

2. Set elan to your PATH:
```bash
export PATH="$HOME/.elan/bin:$PATH"
```

3. Install Lean 4 (automatically downloaded on first use):
```bash
elan show
```

## Usage

### Basic Usage

```bash
python3 agentic_pipeline.py "your LaTeX theorem statement"
```

Example:
```bash
python3 agentic_pipeline.py "(a+b)^2 = a^2 + 2ab + b^2"
```

### Advanced Usage

```bash
python3 agentic_pipeline.py "(a+b)^2 = a^2 + 2*a*b + b^2"
```

### Test the Pipeline

Run the built-in tests:
```bash
python3 run_tests.py
```

## Pipeline Workflow

1. **Input Validation**: Strictly parses one complete declared statement (relations/ODE and declared macros); rejects unknown macros, malformed input, and bare expressions fail-closed
2. **Translation**: Builds the Lean 4 theorem statement from the parsed AST via the canonical AST printer, reparses/canonically compares it to the input AST, and binds the statement hash/proof source/axiom report
3. **Agentic Tactic Search**:
   - Calls the Lean compiler
   - Checks exit code and detects `sorry`/`sorryAx` in output
   - Tries ordered tactic candidates (rfl, simp, ring, etc.) based on AST analysis
   - Repeats until success or max iterations
   - **Strict**: Only reports success if final proof contains no `sorry`, the statement round-trips to the input AST, and the parsed axiom report is clean
4. **Audit Trail**: Logs all attempts in `traces.json`
5. **Success Criteria**: Returns exit code 0 only when verified without `sorries`

## Supported Tactic Types

The pipeline automatically orders tactics based on the AST structure of the input expression:

- **rfl**: For reflexive equalities (e.g., `0 = 0`, `Nat.succ 0 = 1`)
- **simp**: For simplification with annotated hypotheses
- **norm_num**: For normalization of number literals
- **decide**: For decision procedures
- **ring**: For algebraic simplifications (requires Mathlib)
- **linarith**: For inequality and arithmetic proofs (requires Mathlib)
- **omega**: For quantifier-free nonlinear arithmetic (requires Mathlib)
- **field_simp**: For field operations (required for PBPK perfusion terms with division, e.g. `C_p = A_central / V_central`)
- **dsimp**: For simplifying derivative / rate-of-change heads in formal-ODE inputs

### How the tactics are chosen

The policy is decided from the statement's AST, never from its text:

1. the statement is parsed once into a **shape** — the facts its AST carries
   (reflexive? field division? polynomial? ordered? closed numeric?);
2. the shape selects a **plan** — the tactic chains worth trying, in order;
3. each chain is **composed** from atomic steps, so `intros; field_simp; ring`
   is derived from the statement rather than pasted in as a literal.

`select_tactic` reads the same shape plus the *goal state*: a goal that is
already one of the local hypotheses is closed by `assumption`, a claim about
the signs of the factors of a product or a ratio by `positivity`, and a
`Bool`-typed goal by `decide`.

## Output

Every run produces two deliverables, written by `run()` — so the CLI and a
programmatic caller (`LeanAgenticPipeline.run(...)`) get the same files:

| File | Content | When |
|------|---------|------|
| `traces.json` | The audit trail: the verdict, the winning tactic, and every attempt with its exit code and sorry verdict | Always — success **and** failure |
| `output.lean` | The verified Lean 4 source, byte for byte as it was compiled | Only on success |

On success:
- Prints verification status
- Shows the winning tactic
- Writes the verified Lean 4 code to `output.lean`
- Writes `traces.json` with the complete execution history
- **No `sorry` in the output**

On failure:
- Prints failure message
- Shows the attempt log (tactic, exit code and reason per attempt)
- Writes `traces.json` with the complete execution history
- Leaves `output.lean` untouched, so a stale proof is never mistaken for
  the current one

Neither deliverable can turn a verified proof into a crash: a failure to
write them is reported in the result (`trace_error` / `artifact_error`) and
the verdict is left untouched.

## File Structure

```
.
├── agentic_pipeline.py        # Main pipeline implementation
├── parser.py                  # Strict AST parser and canonical printer
├── axiom_audit.py             # Fail-closed theorem axiom report audit
├── claim_binding.py           # Declaration discovery and statement hashing
├── artifact_guard.py          # Snapshot/restore tracked runtime artifacts
├── test_pipeline.py           # Pipeline unit tests
├── test_semantic_closure.py   # Parser and semantic closure tests
├── test_semantic_binding.py   # Statement binding tests
├── test_axiom_audit.py        # Axiom audit tests
├── test_parser_mutation.py    # Parser mutation tests
├── test_adversarial_*.py      # Adversarial parser and pipeline tests
├── test_tether_invariants.py  # Lean invariant binding tests
├── run_tests.py               # End-to-end test suite
├── TetherInvariants.lean      # Lean bindings for Tether kernel invariants
├── check_sorry.py             # Helper script for sorry detection verification
├── check_parser.py            # Helper script for parser verification
├── check_type.py              # Helper script for type inference verification
├── check_tactic.py            # Helper script for tactic selection verification
├── check_integration.py       # Integration check with real Lean compiler
├── README.md                  # This file
├── IMPLEMENTATION_SUMMARY.md  # Implementation status report
├── traces.json                # Generated audit trail
└── output.lean                # Generated verified Lean 4 source
```

## Safety Protocol

The system follows deterministic verification only. All generated code is verified by the Lean compiler before being considered complete. The maximum recursion depth prevents infinite loops in the tactic search. **Critical**: Success requires the final Lean file to contain no `sorry` placeholders.

## Known Limitations

- Requires Mathlib4 to be available for certain tactics (ring, linarith, omega)
- May fail on complex theorems requiring deep tactic sequences
- Does not handle dependent type theory proofs without Mathlib
- Limited to standard tactics; advanced tactics require manual intervention

## Troubleshooting

If the pipeline fails:
1. Check if Lean 4 is properly installed: `lean --version`
2. Verify Mathlib4 is accessible
3. Review the audit trail in `traces.json`
4. Try with a simpler theorem first

## Example Commands

### Simple Equality

```bash
python3 agentic_pipeline.py "0 = 0"
```
Generates verified proof without `sorry`.

### Variable Identity

```bash
python3 agentic_pipeline.py "x + 0 = x"
```
Generates: `theorem qed_goal (x : Nat) : x + 0 = x := by` + `rfl` (no `sorry`).

### Polynomial Identity (Mathlib required)

```bash
python3 agentic_pipeline.py "(a+b)^2 = a^2 + 2ab + b^2"
```
Generates: `import Mathlib.Tactic` + theorem with `ring` tactic (no `sorry`).
The parsed implicit product `2ab` is rendered by the canonical AST printer
as `((2 * a) * b)`, so Lean checks the statement represented by the AST.

### LaTeX-like input

```bash
python3 agentic_pipeline.py "\frac{a}{b} = c"
```
Declared macros are expanded only through the parser's declared vocabulary
(`parser.SUPPORTED_MACROS`) and the theorem is printed from the resulting
AST (`(a / b) = c`), then reparsed and canonically compared with the input
AST before success. Unknown macros and malformed input fail closed; QED does
not claim arbitrary LaTeX support.

## Example of Verified Output

**Input:** `0 = 0`

**Generated Lean file (`output.lean`):**
```lean
import Mathlib.Tactic

theorem qed_goal : 0 = 0 := by
  simp
```

**Result:** ✓ Verification Successful! (no `sorry`)

**Input:** `x + 0 = x`

**Generated Lean file (`output.lean`):**
```lean
import Mathlib.Tactic

theorem qed_goal (x : Nat) : x + 0 = x := by
  rfl
```

**Result:** ✓ Verification Successful! (no `sorry`)

**Input:** `-1 + 1 = 0`

**Generated Lean file (`output.lean`):**
```lean
import Mathlib.Tactic

theorem qed_goal : (-1 + 1 : Int) = (0 : Int) := by
  simp
```

**Result:** ✓ Verification Successful! (no `sorry`)

The closed statement is ascribed at ℤ on both sides: without the
ascription Lean would elaborate the numerals at ℕ, where subtraction
truncates, and would be checking a different statement.  A closed statement
read at ℝ is ascribed at ℝ for the same reason, and where Mathlib is absent
a closed rational statement is read at ℕ only when ℕ and ℚ say the same
thing -- otherwise it keeps its rational type and the run fails closed.

## Running Tests

```bash
python3 -m pytest test_pipeline.py -v  # all unit tests
python3 run_tests.py  # End-to-end tests (18 tests, requires Lean 4)
python3 check_integration.py  # Integration check with real Lean compiler
```

A test run leaves the repository exactly as it found it. `output.lean` is a
tracked file, and every successful proof rewrites it, so the artefact's
bytes are snapshotted before each test and restored after it (see
`conftest.py` and `artifact_guard.py`). The pipeline is not silenced: a run
still writes the artefact, and `check_integration.py` still finds it.

## Tether Integration

This project uses Tether for orchestration and verification. Missions are defined in the `missions/` directory:

- `qed-unit-tests-pass.yaml`: Verifies all unit tests pass
- `qed-01-no-sorry-gate.yaml`: Hardens sorry detection
- `qed-02-parser-hardening.yaml`: Improves parser capabilities
- `qed-03-type-inference.yaml`: Verifies type inference
- `qed-04-tactic-policy.yaml`: Refactors tactic selection
- `qed-05-integration-validation.yaml`: End-to-end verification
- `veritrial-formal-gate.yaml` (in `tether/missions`): Enforced clean-room PBPK formal-verification gate (runs the VeriTrial->QED bridge, then `verify_pbpk_lemmas.py`, with required review + retry-on-rejection)

### Formal ODE verification (VeriTrial PBPK)

The pipeline recognizes PBPK ODEs of the form `d<var>/dt = <rhs>` and derivative
notation anywhere in the input (`parser.is_ode`, `parser.involves_derivative`).
For such inputs `get_tactic_candidates` leads with `dsimp`, then `field_simp`,
then `ring` — the tactic chain QED uses (with Mathlib) to prove the
perfusion-limited uptake distributive law:

```
Q * (C_p - C_tissue / Kp) = Q * C_p - Q * C_tissue / Kp
```

In a Mathlib-free environment the bridge still emits *instantiated numeric
witnesses* of this law (e.g. `3 * (5 - 4 / 2) = 3 * 5 - 3 * 4 / 2`) which the
pipeline proves with the core `decide` tactic — a genuine, non-reflexive proof
under the strict no-`sorry` policy. See `tether/missions/veritrial-formal-gate.yaml`.

To run a mission:
```bash
./tether/.venv/bin/tether run missions/<mission>.yaml --project-dir . --adapter opencode
```

Test results verify:
- Validation correctly accepts/rejects inputs
- Lean code generation produces syntactically valid theorems
- Tactic search loop attempts multiple candidates
- No `sorry` appears in successful output
- `traces.json` is written for both success and failure