# gcy-p95-omega94-circuit-bridge-v1

**GCY Clean-Room Lean 4 Bridge & Non-Vacuity Witness: Fan-In-2 Boolean Circuit Element Distinctness Lower Bound from OpenAI `BatchDescent.Hard`**

## Summary
In November 2026 (preprint dated 24 November 2026), OpenAI published *The matrix multiplication exponent is nine fourths* (`openai/math` commit `231fff3d84657fd4e36282e32c099d048bbe6b68`, `paper.pdf` SHA-256 `ddde9ab7755596c6f0210c148985f9761f2c291582e4d0a045987ad1766e5a01`) and a Lean `4.34.1` formalization. Section 2 proves a super-linear lower bound (`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full`) for trivalent tensor networks (`Net F`) computing Element Distinctness, while leaving the translation from arbitrary fan-in-2 Boolean circuits unformalized in Lean (sketched in prose inside Proposition 2.3, `prop:finitefield`).

This self-contained clean-room bundle seals GCY's formal Lean `4.34.1` bridge and non-vacuity upper-bound witness:
1. **`lean/GcyCircuitBridge.lean` (`PROVED`):** Defines general fan-in-2 Boolean circuits (`BoolCircuit` over the full binary basis $B_2$, unbounded fan-out), proves exact linear-size compilation to `Net (ZMod 2)` (`boolCircuit_net`: $v \le n + 3s + 2$), and proves `boolean_element_distinctness_lower_bound` directly from `BatchDescent.manyList_full (ZMod 2)` at $t = 1$:
   $$s > \frac{n_w w^\eta - 3 n_w}{4} = \Omega\bigl(n_w (\log n_w)^\eta\bigr)$$
   for some existential $\eta > 0$ and all sufficiently large $w$, where $n_w = \mathrm{listBits}(w) = 2w \cdot 2^w$.
2. **`lean/GcyCircuitUpperBound.lean` (`PROVED`):** Without modifying `GcyCircuitBridge.lean`, proves that for every $w \ge 1$ there exists an explicit pairwise-word XOR-OR-AND `BoolCircuit (listBits w)` of size $\le 4 (\mathrm{listBits}\; w)^2$ satisfying `ComputesDistinctness w c` (`exists_boolCircuit_computesDistinctness`, `exists_boolCircuit_computesDistinctness_poly`, `eventually_exists_boolCircuit_computesDistinctness`, and `nonvacuous_boolean_element_distinctness_lower_bound`), confirming that `boolean_element_distinctness_lower_bound` is strictly non-vacuous. At $w = 0$ ($\mathrm{listBits}\; 0 = 0$), `empty_boolCircuit_zero` proves `IsEmpty (BoolCircuit (listBits 0))`.
3. **Dual-Kernel & Clean-Room Verification (`COMPUTED`):**
   - `BatchDescent.Hard` (`309` OAI modules, `168,333` lines) and `ExactExponent` (`592` OAI modules, `257,771` lines) pinned by SHA-256 manifests (`manifests/`).
   - Both `GcyCircuitBridge` (`45,556` declarations) and `GcyCircuitUpperBound` (`45,676` declarations) pass Lean `4.34.1` (`-DwarningAsError=true`), C++ `lake env leanchecker`, and Rust external kernel `nanoda_bin` using strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry` and `2/2` planted negative controls rejected (`logs/negative_control.log`).
4. **Open Scope (`OPEN` / `CITED`):** `η > 0` is existential (`Classical.choice` / `by_contra` in `Diagonal.hard_of_resists`); OpenAI's companion PDF `thm:many` cites `[oaG]`/`[oaP]` while Lean formalizes the internal `BatchDescent` route; `formalization.yaml` lists `review.status: unchecked`, and human peer review remains `OPEN`.

*Note on upstream redistribution:* This bundle redistributes only GCY's original Lean bridge/witness modules, verification logs, documentation, and SHA-256 manifests pinning OpenAI's upstream commit `231fff3d84657fd4e36282e32c099d048bbe6b68` (it does not redistribute `openai/math` source files).

## Verify Offline
```bash
python3 -B -O -I scripts/verify_bundle.py
```
Pure Python stdlib, zero AST `assert` statements, zero writes (`zero_write=True`). Checks `SHA256SUMS.txt` 1-to-1, validates upstream manifest subset consistency (`309 ⊂ 592`), statically audits both Lean modules, checks all `nanoda_bin`/`leanchecker`/negative-control receipts, checks release hygiene, and runs `5/5` in-memory planted tamper controls. Prints `ALL_STAGES_PASSED` and exits `0`.

To replay Lean from source, clone `openai/math` at `231fff3d84657fd4e36282e32c099d048bbe6b68`, verify `manifests/batch_descent_hard_manifest.sha256` (`7c43b9c7...`), drop `lean/GcyCircuitBridge.lean` and `lean/GcyCircuitUpperBound.lean` into a clean `lakefile.toml` against pinned `mathlib` `d13f23b723b8a846827a245b89c10fc7d3f11612`, and run `lake build GcyCircuitBridge GcyCircuitUpperBound` + `lake env leanchecker GcyCircuitUpperBound`.

## Files
- `README.md`, `VERDICT.md`, `PAPER-BRIDGE.md`, `DEFINITIONS-AUDIT.md`, `MILESTONE-1.md`, `MILESTONE-2.md`, `RELEASE-CHECKLIST.md`
- `lean/GcyCircuitBridge.lean` (SHA-256 `f9c9f25b2f8af798a867db9950d3404ab3209fce8c5dbf3dac55d33461bcd3f1`)
- `lean/GcyCircuitUpperBound.lean` (SHA-256 `a275afda47cddb3423c44b4705c221c1d6c6300673a1575fc54fb4fb1f22dd0d`)
- `manifests/batch_descent_hard_manifest.sha256` (SHA-256 `7c43b9c70e67d42eafcfa69801de3e9e0c87a4b3b7da7bcc04f49adbb9958927`)
- `manifests/exact_exponent_manifest.sha256` (SHA-256 `61618faf8fbd6b09d050dc36aae41d5d760eb61505d84f761cf5d25f8d53a013`)
- `logs/WSL-LEAN-RECEIPT.txt`, `logs/nanoda.log`, `logs/nanoda_bridge.log`, `logs/nanoda_upper_bound.log`, `logs/upper_bound_leanchecker.log`, `logs/negative_control.log`
- `scripts/verify_bundle.py`
- `CITATION.cff`, `LICENSE`, `SHA256SUMS.txt`

Author: Sonny (`https://gocheckyourself.org`). License: CC-BY-4.0.
