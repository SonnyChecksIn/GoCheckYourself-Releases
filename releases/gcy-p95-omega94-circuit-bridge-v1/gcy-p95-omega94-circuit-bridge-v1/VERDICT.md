# Verdict: Fan-In-2 Boolean Circuit Element Distinctness Bridge & Non-Vacuity Witness

Timestamp (UTC): `2026-12-05T20:32:30Z`
Target: `openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68` (`preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf`, SHA-256 `ddde9ab7755596c6f0210c148985f9761f2c291582e4d0a045987ad1766e5a01`)

## House Verdict
**`PROVED` (conditional on OpenAI's `309`-module `OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard`; verified in Lean `4.34.1`, `leanchecker`, and `nanoda_bin`): Independent clean-room rebuild and dual-kernel checks confirm OpenAI's `BatchDescent.Hard` closure compiles from strictly `Lean` and unmodified pinned `Mathlib` (with zero `sorry`, zero custom axioms, zero `OAI` opaques), and GCY's formal bridge plus polynomial-size non-vacuity witness for every $w \ge 1$ establish the super-linear lower bound for general fan-in-2 Boolean circuits (full binary basis $B_2$, unbounded fan-out) computing Element Distinctness, with Traps `(a)`–`(f)` audited clean.**

1. **Circuit Lower-Bound Bridge (`lean/GcyCircuitBridge.lean`):**
   Defines `BoolCircuit` over $B_2$ (`op : Bool → Bool → Bool`, unbounded fan-out via `Fin (n + s)` indices), proves linear-size compilation to `Net (ZMod 2)` (`boolCircuit_net`: `v ≤ n + 3 * c.size + 2`), and composes with `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full (ZMod 2)` at `t = 1` to prove:
   ```lean
   theorem GcyCircuitBridge.boolean_element_distinctness_lower_bound :
       ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in Filter.atTop,
         ∀ c : BoolCircuit (listBits w), ComputesDistinctness w c →
           ((listBits w : ℝ) * (w : ℝ) ^ η - 3 * (listBits w : ℝ)) / 4 < (c.size : ℝ)
   ```
   where `listBits w = 2 * w * 2 ^ w` ($n_w$ bits for $2^w$ words of $2w$ bits), giving $\Omega(n_w (\log n_w)^\eta)$ gates.

2. **Non-Vacuity Upper-Bound Witness (`lean/GcyCircuitUpperBound.lean`, `PROVED`):**
   Without modifying `GcyCircuitBridge.lean`, constructs an explicit pairwise-word XOR-OR-AND `BoolCircuit (listBits w)` for every $w \ge 1$ of size $\le 4 (\mathrm{listBits}\; w)^2$ deciding Element Distinctness (`exists_boolCircuit_computesDistinctness`, `exists_boolCircuit_computesDistinctness_poly`, `eventually_exists_boolCircuit_computesDistinctness`, and `nonvacuous_boolean_element_distinctness_lower_bound`, conditional on `BatchDescent.Hard` for the lower-bound half). At the degenerate boundary $w = 0$ ($\mathrm{listBits}\; 0 = 0$), `empty_boolCircuit_zero` proves `IsEmpty (BoolCircuit (listBits 0))` because `BoolCircuit` has no constant wires (`BoolGate 0` requires wire indices in `Fin 0`), which is harmless because the lower bound holds asymptotically (`∀ᶠ w`).

## Scope & Evidence Ledger
1. **What IS `PROVED` / `COMPUTED` in Lean:**
   - **OpenAI's upstream `ExactExponent` & `BatchDescent.Hard` cones (`592` / `309` OAI modules, `manifests/exact_exponent_manifest.sha256` & `manifests/batch_descent_hard_manifest.sha256`):** Rebuilt cleanly (`9,517` jobs, `BUILD_RC=0`), checked by `leanchecker` on `ExactExponent`, `BatchDescent.Hard`, and `GcyCheck` (all `RC=0`, `logs/WSL-LEAN-RECEIPT.txt`), and checked by `nanoda_bin` (`95,910` declarations, `NANODA_RC=0`, `logs/nanoda.log`). Does NOT depend on external `[oaG]`/`[oaP]` prose or external Lean libraries (imports strictly `Lean` and unmodified pinned `Mathlib` rev `d13f23b723b8a846827a245b89c10fc7d3f11612`). All `6` traps `(a)`–`(f)` checked clean (`COMPUTED` / `PROVED` / `REVIEWED`).
   - **GCY's formal circuit bridge (`lean/GcyCircuitBridge.lean`, SHA-256 `f9c9f25b2f8af798a867db9950d3404ab3209fce8c5dbf3dac55d33461bcd3f1`):**
     - `lake build GcyCircuitBridge`: `3,354` jobs exit `0`, zero warnings, zero `sorry` (`COMPUTED`).
     - `#print axioms GcyCircuitBridge.boolean_element_distinctness_lower_bound`: strictly `[propext, Classical.choice, Quot.sound]` (`COMPUTED`).
     - `lake env leanchecker GcyCircuitBridge`: exit `0` (`COMPUTED`).
     - `lean4export` + `nanoda_bin` (`logs/nanoda_bridge.log`): **`Checked 45556 declarations with no errors`**, `NANODA_BRIDGE_RC=0`, strictly `[propext, Classical.choice, Quot.sound]` (`COMPUTED`).
   - **GCY's non-vacuity upper-bound witness (`lean/GcyCircuitUpperBound.lean`, SHA-256 `a275afda47cddb3423c44b4705c221c1d6c6300673a1575fc54fb4fb1f22dd0d`):**
     - `lake build GcyCircuitBridge GcyCircuitUpperBound`: `3,356` jobs exit `0`; `lake env lean -DwarningAsError=true GcyCircuitUpperBound.lean` exit `0` (`0` warnings, `0` `sorry`) (`COMPUTED`).
     - `#print axioms` on all 6 exported theorems (`empty_boolCircuit_zero`, `not_exists_boolCircuit_zero`, `exists_boolCircuit_computesDistinctness`, `exists_boolCircuit_computesDistinctness_poly`, `eventually_exists_boolCircuit_computesDistinctness`, `nonvacuous_boolean_element_distinctness_lower_bound`): strictly `⊆ [propext, Classical.choice, Quot.sound]` (`COMPUTED`).
     - `lake env leanchecker GcyCircuitUpperBound`: exit `0` (`logs/upper_bound_leanchecker.log`, `COMPUTED`).
     - `lean4export` + `nanoda_bin` (`logs/nanoda_upper_bound.log`): **`Checked 45676 declarations with no errors`**, `NANODA_UB_RC=0`, strictly `[propext, Classical.choice, Quot.sound]` (`COMPUTED`).
   - **Planted negative controls (`logs/negative_control.log`):** arity-4 `Net.table` rejected by Lean `decide` (`NEG1_RC=1`), and planted `sorryAx` rejected by `nanoda_bin` (`NEG2_NANODA_RC=1`) (`COMPUTED`).
2. **Exact mathematical scope & remaining `OPEN` items:**
   - **Non-explicit exponent (`PROVED`):** `η > 0` is purely existential (`Diagonal.hard_of_resists` uses `by_contra` + `Classical.choice`; `η = σ / 15`). No explicit numerical lower bound on `η` is extracted.
   - **Model alignment (`REVIEWED`):** `BoolCircuit` models non-uniform fan-in-2 Boolean circuits over full basis $B_2$ with unbounded fan-out, evaluating total Element Distinctness (`ComputesDistinctness w c`) on $n_w = 2w \cdot 2^w$ bits ($2^w$ words of $2w$ bits, input bits bijected canonically with `slots (lists w 1)`). Because `BoolCircuit` indices `Fin (listBits w)` are invariant under input bit permutation, any ordering of the $n_w$ input bits incurs identical circuit size.
   - **Companion PDF & human review (`CITED` / `CLAIMED` / `OPEN`):** In `paper.pdf` (24 November 2026; `build/list.tex` and `build/obstruction.tex` Proposition 2.3 `prop:finitefield`), the prose proof of Theorem 2.2 (`thm:many`) cites `[oaG]` and `[oaP]` rather than the internal `Processor`/`BatchDescent` route formalized in Lean. Public *New Scientist* reporting (4 December 2026, quoting Or Zamir and Ryan Williams, `CITED`) highlights this Element Distinctness consequence as a long-standing barrier in circuit complexity; no erratum or formal peer-review sign-off exists yet (`formalization.yaml` `review.status: unchecked`, `CITED` / `OPEN`).
