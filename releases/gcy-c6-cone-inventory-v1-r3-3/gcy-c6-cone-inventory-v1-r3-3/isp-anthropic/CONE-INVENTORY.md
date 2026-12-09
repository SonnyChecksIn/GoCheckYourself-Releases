# Cone Inventory: `anthropics/formal-math` `isp-hilbert-spaces`

- **Release:** `anthropics/formal-math`, project `isp-hilbert-spaces` (November 14, 2026)
- **Local snapshot:** local pinned snapshot of `anthropics/formal-math` `isp-hilbert-spaces/` (git commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`)
- **Attribution:** All Lean modules, proofs, and manuscript in this project are the work of `anthropics/formal-math` (Anthropic).
- **Headline entry points (`Solution.lean`):** `Solution.onL2`, `Solution.not_ISP`, `Solution.hilbert_space_form` ([Solution.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean)) — constructing a bounded linear operator on `ℓ²(ℕ, ℂ)` with no nontrivial closed invariant subspace.
- **Pinned toolchain & Mathlib baseline:** Lean `4.34.1` / `mathlib4` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.

---

## 1. Enumeration Summary (COMPUTED, Windows Python)

Enumerating all non-`Challenge` `.lean` files in `isp-hilbert-spaces`:

- **Files scanned:** `14` (`Solution.lean`, `Statement.lean`, `Minimal.lean`, and `11` files in `Minimal/`).
- **Total `theorem`/`lemma` declarations:** `229`.
- **File breakdown:**
  - `Minimal/Slots.lean`: `53`
  - `Minimal/Blocks.lean`: `42`
  - `Minimal/Tower.lean`: `31`
  - `Minimal/Limit.lean`: `26`
  - `Minimal/Lemma2Split.lean`: `22`
  - `Minimal/Lemma2Setup.lean`: `20`
  - `Minimal/Lemma1.lean`: `19`
  - `Minimal/Main.lean`: `4`
  - `Minimal/Construction.lean`: `3`
  - `Minimal/Lemma2.lean`: `3`
  - `Minimal/Lemma2Reach.lean`: `3`
  - `Solution.lean`: `3`

Unlike the multi-paper `openai/math` cones, `isp-hilbert-spaces` is a lean, single-purpose formalization (`229` theorems total) built tightly around its target theorem.

---

## 2. Inventoried Declarations

### 2.1 Headline Results (`PROVED` via Prior GCY Audit `gcy-anthropic-isp-audit-v1`, `CITED` summary here)

| # | Declaration & Link | Reference Match | Anthropic Docs Status | Status | What it is |
|---|---|---|---|---|---|
| 1 | `Solution.not_ISP` ([Solution.lean:22](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L22)), `Solution.onL2` ([L18](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L18)), `Solution.hilbert_space_form` ([L32](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L32)), `IspMinimal.exists_no_invariant_subspace` ([Minimal/Main.lean:30](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Main.lean#L30)) | **Invariant Subspace Problem on separable infinite-dimensional complex Hilbert space** (`Statement.ISP` / Theorem 1.1) | Main result claimed in `README.md` & `paper.pdf` (§1.1, §6); `DEVIATIONS.md` notes strong-limit construction in place of norm limit of `T̂ₙ` | **`PROVED`** (prior audit; logs not bundled in `c6`) | Refutes the invariant subspace problem by constructing `T : ℓ² →L[ℂ] ℓ²` with only `{0}` and `ℓ²` as closed `T`-invariant subspaces. |

**Statement & verification record (from prior GCY audit `gcy-anthropic-isp-audit-v1`):**
- **Verbatim check (`Minimal/Main.lean:30` & `Statement.lean`):**
  ```lean
  theorem exists_no_invariant_subspace :
      ∃ T : ℓ2 →L[ℂ] ℓ2, ∀ M : Submodule ℂ ℓ2,
        IsClosed (M : Set ℓ2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤
  ```
  where `ℓ2 := lp (fun _ : ℕ => ℂ) 2`, plus `IspMinimal.ℓ2_separable` (`L45`) and `IspMinimal.ℓ2_not_finiteDimensional` (`L59`) discharging the `Statement.ISP` typeclass hypotheses cleanly.
- **Verification (prior audit, not re-run in `c6`):** Comparator/kernel audit verified standard axioms `{propext, Classical.choice, Quot.sound}` and acceptance across `leanchecker`, `nanoda_bin`, and `lean4lean --fresh` (upstream `paper.pdf` §6 also reports kernel checking).

---

### 2.2 Standalone Reusable Infrastructure in the `isp-hilbert-spaces` Cone (`OPEN` for sub-cone replay)

All internal lemmas below are **documented explicitly** by Anthropic in `paper.pdf` (§2–§6) and `DEVIATIONS.md`, and live directly inside the verified `229`-theorem cone. This deposit inventories the two most self-contained reusable mathematical lemmas (both **`OPEN`** individually for isolated sub-cone replay — this package does not run separate sub-cone checks on them, though their parent module `Solution` is already verified):

| # | Declaration & Link | Reference Match | Anthropic Docs Status | Status | What it is |
|---|---|---|---|---|---|
| 2 | `IspMinimal.exists_embed` ([Minimal/Limit.lean:128](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Limit.lean#L128)) | **Isometric inductive-limit embedding of finite-dim Hilbert towers into `ℓ²`** (Halmos/Riesz–Fischer style separable Hilbert isomorphism for increasing towers) | Explicitly documented in `paper.pdf` §4 & docstring; modified vs. `DEVIATIONS.md` via nested orthonormal bases | **`OPEN`** | Any ascending tower of finite-dimensional complex Hilbert spaces `V n : K n →ₗᵢ[ℂ] K (n+1)` with strictly increasing finite dimension embeds isometrically with dense union into `ℓ²(ℕ, ℂ)`. |
| 3 | `IspMinimal.exists_multipliers` ([Minimal/Lemma1.lean:297](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Lemma1.lean#L297)) | Elementary complex polynomial-truncation multiplier construction (Lemma 3.1 of paper) | Claimed & proved in `paper.pdf` §3 (Lemma 3.1) & docstring | **`OPEN`** | For any `q ≥ 1` and `r > 0`, produces `u : Fin (d+1) → ℂ` with endpoints `-1, 1`, interior `‖u t‖ ≤ r`, and `X^q ∣ ∏ (1 - C(u t) * X) - 1`. |
| 4 | `IspMinimal.IsBlock.reach` ([Minimal/Blocks.lean:445](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Blocks.lean#L445)) & `exists_coeffBound` ([L333](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Blocks.lean#L333)) | Cyclic nilpotent block orbit characterization & `ℓ¹` coefficient norm equivalence on finite-dim `Alg2 T` | Claimed & proved in `paper.pdf` §2 (fact `(B)` and `(1)`) | **`OPEN`** | For a cyclic nilpotent operator `T` of order `Q`, vectors outside `ran(T^k)` map into `ker(T^k)` via `T² ℂ[T]` whenever `2k + 1 ≤ Q`, and coefficient norms on `t² ℂ[t]` are operator-norm bounded. |

**Verbatim signature check (`Minimal/Limit.lean:128`):**
```lean
theorem exists_embed (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (hV : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))) :
    ∃ J : ∀ n, K n →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, IsEmbed V J
```
Clean binders with no hidden structural assumptions beyond finite-dimensionality and strictly growing dimensions.
