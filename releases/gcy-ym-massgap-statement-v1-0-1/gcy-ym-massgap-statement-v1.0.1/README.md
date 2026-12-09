# gcy-ym-massgap-statement (Lean 4 Formal Statement)

**Version:** v1.0.1

## Scope Notice: Statement Only, Not a Solution

This archive formalizes the **Yang-Mills existence and mass gap problem statement**
in Lean 4 (`leanprover/lean4:v4.34.1` with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`).
It is **a problem statement only, not a proof or solution** of the Clay Millennium
Prize Problem (Arthur Jaffe and Edward Witten).

## Mathematical Summary & Explicit `INTERPRETATION` Clause

- **Main statement (`YangMillsStatement.lean`):** `GcyYm.Statement.YangMillsMassGapStatement`
  (`YangMillsStatement.lean:346`) quantifies over every compact gauge group `g : GaugeGroup`
  satisfying non-abelian simplicity `g.IsSimple` (`YangMillsStatement.lean:57`)
  and asks for a `Nonempty (YangMillsWitness g)` (`YangMillsStatement.lean:332`).
- **Non-abelian requirement:** `u1_not_isSimple` (`YangMillsStatement.lean:445`) proves
  that abelian `U(1)` fails `GaugeGroup.IsSimple` because its Lie bracket vanishes identically.
- **Explicit `INTERPRETATION` clause (`TraceTest`):** `TraceTest`
  (`YangMillsStatement.lean:321`) is an explicit **`INTERPRETATION`** clause
  representing the interacting short-distance stress/field behavior beyond pure algebraic
  Wightman/Osterwalder-Schrader fields: it combines a small-separation radial power bound
  (`shortDistance`) with an `excludes` clause ruling out every finite Wick-contracted
  free-field two-point profile (`wickProfile`).
- **Constructive sanity checks proved in Lean (no `sorry`, standard axioms only):**
  - `u1_not_isSimple` (`YangMillsStatement.lean:445`)
  - `wickProfile_fails_traceTest` (`YangMillsStatement.lean:449`)
  - `pure_power8_fails_shortDistance` (`YangMillsStatement.lean:459`)
  - `free_field_not_witness` (`YangMillsStatement.lean:490`)

All five exported declarations (`YangMillsMassGapStatement`, `u1_not_isSimple`,
`wickProfile_fails_traceTest`, `pure_power8_fails_shortDistance`, and
`free_field_not_witness`) depend strictly on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` and pass `lake env leanchecker --fresh`.
Planted faults dropping non-commutativity from `IsSimple` or deleting `excludes` from
`TraceTest` cause `u1_not_isSimple` and `free_field_not_witness` respectively to fail compilation.

## Package Files

- `YangMillsStatement.lean`: formal Lean 4 statement and sanity theorems.
- `lakefile.toml`: Lake build configuration pinning Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- `lean-toolchain`: pinned `leanprover/lean4:v4.34.1` toolchain.
- `FINDINGS-CLOSURE.md`: 3-row closure ledger mapping review fixes to declarations and checks.
- `NOTICE`: attribution and licensing notice (Jaffe-Witten, Lean 4, Mathlib, Sonny).
- `SHA256SUMS.txt`: canonical LF sorted SHA-256 manifest.
- `verify.py`: pure-stdlib verifier enforcing B13-R13 isolation, Stage-0 integrity, static Lean AST/axiom rules, closure parity, and planted-fault controls (`--lean` optional when Lake/`.lake` is available).

## Verification Hardening (v1.0.1)

`verify.py` implements B13-R13 verification hardening: run strictly via
`python3 -B -O -I -S verify.py` (invoking without `-I` or `-S` exits `3` with
`INCOMPATIBLE_ENVIRONMENT`, and preset `GCY_TRUSTED_START=1` exits `1`).
Stage 0 verifies canonical `SHA256SUMS.txt`, pinned file SHA-256 digests,
flat directory structure, and planted-fault/tamper/environment controls.

**Threat Model (`B13-R13`):** Trust root: obtain the archive SHA-256 digest from a trusted channel (Zenodo record or `.sha256` sidecar), because the root verifier cannot authenticate itself, plus a clean (`Python 3.12+`) interpreter invoked with `python3 -B -O -I -S verify.py`. Startup hooks (`.pth`, `sitecustomize.py`, `usercustomize.py`) are excluded when `-S` is given; omitting `-I` or `-S` exits `3` with `INCOMPATIBLE_ENVIRONMENT: run python3 -B -O -I -S verify.py on a clean interpreter`. In scope: a clean interpreter invoked with `-B -O -I -S` (the verifier retains defense-in-depth `-I -S -B` / `PYTHON*`-scrubbing re-exec and prints `INTERPRETER:` before Stage 0). Out of scope: plain `python3` or `-I` without `-S`, hostile `site-packages` or `.pth` files when `-S` is omitted, and a modified interpreter. Verification succeeds on exit `0` and the exact terminal receipt line `YM_STATEMENT_V101_VERIFIED_OK`.
