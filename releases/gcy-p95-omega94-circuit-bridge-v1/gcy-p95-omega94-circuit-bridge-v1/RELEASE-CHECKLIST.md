# Release Checklist: `gcy-p95-omega94-circuit-bridge-v1`

- **Slug:** `gcy-p95-omega94-circuit-bridge-v1`
- **Target upstream pin:** `https://github.com/openai/math` @ `231fff3d84657fd4e36282e32c099d048bbe6b68`
- **Upstream preprint (`paper.pdf`):** `1,075,142` bytes, `111` pages, SHA-256 `ddde9ab7755596c6f0210c148985f9761f2c291582e4d0a045987ad1766e5a01`
- **License:** CC BY 4.0 (`LICENSE`, `CITATION.cff`)
- **Author:** Sonny (`https://gocheckyourself.org`)

## Pre-Release Verification Gate
1. **Clean-room Lean `4.34.1` build (zero upstream `lakefile.lean` execution):**
   - Pinned `Mathlib` rev: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lean-toolchain`: `leanprover/lean4:v4.34.1`).
   - `lake build GcyCircuitBridge GcyCircuitUpperBound`: `3,356` jobs, `BUILD_RC=0`, `0` warnings, `0` `sorry`.
   - `lake env lean -DwarningAsError=true GcyCircuitUpperBound.lean`: `LEAN_WARN_AS_ERR_RC=0`.
2. **Dual-kernel replay:**
   - `ExactExponent` (`592` modules, `9,517` jobs, `BUILD_RC=0`): `lake env leanchecker` on `ExactExponent`, `BatchDescent.Hard`, and `GcyCheck` (all `RC=0`, `logs/WSL-LEAN-RECEIPT.txt`), plus `nanoda_bin` (`95,910` declarations, `NANODA_RC=0`, `logs/nanoda.log`).
   - `lake env leanchecker GcyCircuitBridge`: `LEANCHECKER_BRIDGE_RC=0`.
   - `lake env leanchecker GcyCircuitUpperBound`: `LEANCHECKER_UPPER_BOUND_RC=0`.
   - `lean4export` + Rust `nanoda_bin` on `GcyCircuitBridge` (`logs/nanoda_bridge.log`): `Checked 45556 declarations with no errors`, axioms strictly `[propext, Classical.choice, Quot.sound]`.
   - `lean4export` + Rust `nanoda_bin` on `GcyCircuitUpperBound` (`logs/nanoda_upper_bound.log`): `Checked 45676 declarations with no errors`, `NANODA_UB_RC=0`, axioms strictly `[propext, Classical.choice, Quot.sound]`.
   - Planted negative controls (`logs/negative_control.log`): arity-4 `Net.table` rejected (`NEG1_RC=1`); `sorryAx` rejected by `nanoda_bin` (`NEG2_NANODA_RC=1`).
3. **Non-vacuity & boundary completeness:**
   - `GcyCircuitUpperBound.exists_boolCircuit_computesDistinctness` (`w ≥ 1`) & `exists_boolCircuit_computesDistinctness_poly` (`c.size ≤ 4 * (listBits w)^2`): `PROVED`.
   - `GcyCircuitUpperBound.eventually_exists_boolCircuit_computesDistinctness` & `nonvacuous_boolean_element_distinctness_lower_bound`: `PROVED`.
   - `GcyCircuitUpperBound.empty_boolCircuit_zero` (`listBits 0 = 0`, `IsEmpty (BoolCircuit 0)`): `PROVED`.
4. **Release hygiene & offline verifier:**
   - Zero redistribution of `openai/math` source files (upstream pinned by commit hash and `manifests/` SHA-256 lists only).
   - Zero AST `assert` statements (`scripts/verify_bundle.py`).
   - Zero local filesystem paths, zero banned hype words, zero AI credits in public bundle files.
   - `sha256sum -c SHA256SUMS.txt` and `python3 -B -O -I scripts/verify_bundle.py` pass with `zero_write=True` and `ALL_STAGES_PASSED`.
