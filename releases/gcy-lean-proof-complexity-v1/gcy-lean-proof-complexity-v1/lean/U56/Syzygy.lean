import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-!
# Theorem 1 of prove-r56-u56-syzygy-lane-008: the two Boolean syzygy identities

24 October 2026.

Written source: `outputs\2026-10-24-prove-r56-u56-syzygy-lane-008\FINDING.md`, Section 2, Theorem 1, accepted in
`outputs\2026-10-24-replay-prove-r56-u56-syzygy-lane-008\REVIEW.md` (row G2).

A *Boolean ring* is a commutative ring in which every element is idempotent.  It is stated here as the hypothesis
`hB : ∀ z : 𝔅, z * z = z` on a `CommRing`, so that it applies directly to the model ring `Poly α` through
`Poly.mul_self` (Subst.lean), with no second ring structure.  Characteristic 2 follows (`two_eq_zero`).

* `Omega g₁ g₂ g₃ = (1 + g₁)(1 + g₂)(1 + g₃)` (the paper's `Ω_g`); `c₁ = (1 + g₂)(1 + g₃)`, `c₂ = 1 + g₃`.
* `omega_mul_mem` : `Ω_g z = 0` for every `z ∈ I_g = (g₁, g₂, g₃)` (Step 1 of the written proof).
* `syzygy_identity_one`, `syzygy_identity_two` : Identities 1 and 2.
-/

namespace ENS.U56

variable {𝔅 : Type*} [CommRing 𝔅]

/-- `Ω_g = (1 + g₁)(1 + g₂)(1 + g₃)`. -/
def Omega (g₁ g₂ g₃ : 𝔅) : 𝔅 := (1 + g₁) * (1 + g₂) * (1 + g₃)

/-- `α_ℓ = g_ℓ u + (1 + g_ℓ) v_ℓ`. -/
def alpha (g u v : 𝔅) : 𝔅 := g * u + (1 + g) * v

/-- `δ_{ℓℓ'} = g_ℓ v_{ℓ'} + g_{ℓ'} v_ℓ + (1 + g_ℓ + g_{ℓ'}) w_{ℓℓ'}`. -/
def delta (g g' v v' w : 𝔅) : 𝔅 := g * v' + g' * v + (1 + g + g') * w

/-- `ε_{123} = g₁ w₂₃ + g₂ w₁₃ + g₃ w₁₂`. -/
def epsilon (g₁ g₂ g₃ w₁₂ w₁₃ w₂₃ : 𝔅) : 𝔅 := g₁ * w₂₃ + g₂ * w₁₃ + g₃ * w₁₂

/-- In a ring where every element is idempotent, `2 = 0`. -/
theorem two_eq_zero (hB : ∀ z : 𝔅, z * z = z) : (2 : 𝔅) = 0 := by
  linear_combination hB (1 + 1)

/-- `g (1 + g) = 0` in a Boolean ring. -/
theorem mul_one_add_self (hB : ∀ z : 𝔅, z * z = z) (g : 𝔅) : g * (1 + g) = 0 := by
  linear_combination hB g + g * two_eq_zero hB

/-- **Step 1** of the written proof: `Ω_g` annihilates the ideal `I_g = (g₁, g₂, g₃)`. -/
theorem omega_mul_mem (hB : ∀ z : 𝔅, z * z = z) {g₁ g₂ g₃ z : 𝔅}
    (hz : z ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) : Omega g₁ g₂ g₃ * z = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    unfold Omega
    rcases hx with rfl | rfl | rfl
    · linear_combination (1 + g₂) * (1 + g₃) * mul_one_add_self hB x
    · linear_combination (1 + g₁) * (1 + g₃) * mul_one_add_self hB x
    · linear_combination (1 + g₁) * (1 + g₂) * mul_one_add_self hB x
  | zero => simp
  | add x y _ _ hx hy => linear_combination hx + hy
  | smul a x _ hx => rw [smul_eq_mul]; linear_combination a * hx

/-- **Theorem 1, Identity 1 (syzygy identity for `𝓡_v`).**  For `v_ℓ, w_{ℓℓ'} ∈ I_g` in a Boolean ring,
`Ω_g v₁ + c₁ v₂ + c₂ v₃ = c₁ (δ₁₂ + δ₁₃ + ε₁₂₃) + c₂ δ₂₃`. -/
theorem syzygy_identity_one (hB : ∀ z : 𝔅, z * z = z) (g₁ g₂ g₃ v₁ v₂ v₃ w₁₂ w₁₃ w₂₃ : 𝔅)
    (hv₁ : v₁ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) (hv₂ : v₂ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅))
    (hv₃ : v₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) (hw₁₂ : w₁₂ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅))
    (hw₁₃ : w₁₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) (hw₂₃ : w₂₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) :
    (1 + g₁) * (1 + g₂) * (1 + g₃) * v₁ + (1 + g₂) * (1 + g₃) * v₂ + (1 + g₃) * v₃ =
      (1 + g₂) * (1 + g₃) * (delta g₁ g₂ v₁ v₂ w₁₂ + delta g₁ g₃ v₁ v₃ w₁₃ + epsilon g₁ g₂ g₃ w₁₂ w₁₃ w₂₃)
        + (1 + g₃) * delta g₂ g₃ v₂ v₃ w₂₃ := by
  have two := two_eq_zero hB
  have h₁ := hB g₁
  have h₂ := hB g₂
  have h₃ := hB g₃
  have a₁ := omega_mul_mem hB hv₁
  have a₂ := omega_mul_mem hB hv₂
  have a₃ := omega_mul_mem hB hv₃
  have b₁₂ := omega_mul_mem hB hw₁₂
  have b₁₃ := omega_mul_mem hB hw₁₃
  have b₂₃ := omega_mul_mem hB hw₂₃
  simp only [Omega, delta, epsilon] at *
  grind

/-- `Π_g = c₁ g₁ + c₂ g₂ + g₃` fixes every element of `I_g`. -/
theorem pi_mul_mem (hB : ∀ z : 𝔅, z * z = z) {g₁ g₂ g₃ z : 𝔅}
    (hz : z ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) :
    ((1 + g₂) * (1 + g₃) * g₁ + (1 + g₃) * g₂ + g₃) * z = z := by
  have two := two_eq_zero hB
  have h := omega_mul_mem hB hz
  simp only [Omega] at h
  linear_combination h - z * two

/-- **Theorem 1, Identity 2 (one-block recovery of `u`).**  For `u, v_ℓ, w_{ℓℓ'} ∈ I_g` in a Boolean ring,
`u = c₁ (α₁ + δ₁₂ + δ₁₃ + ε₁₂₃) + c₂ (α₂ + δ₂₃) + α₃`. -/
theorem syzygy_identity_two (hB : ∀ z : 𝔅, z * z = z) (g₁ g₂ g₃ u v₁ v₂ v₃ w₁₂ w₁₃ w₂₃ : 𝔅)
    (hu : u ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅))
    (hv₁ : v₁ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) (hv₂ : v₂ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅))
    (hv₃ : v₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) (hw₁₂ : w₁₂ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅))
    (hw₁₃ : w₁₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) (hw₂₃ : w₂₃ ∈ Ideal.span ({g₁, g₂, g₃} : Set 𝔅)) :
    u = (1 + g₂) * (1 + g₃) * (alpha g₁ u v₁ + delta g₁ g₂ v₁ v₂ w₁₂ + delta g₁ g₃ v₁ v₃ w₁₃
          + epsilon g₁ g₂ g₃ w₁₂ w₁₃ w₂₃)
        + (1 + g₃) * (alpha g₂ u v₂ + delta g₂ g₃ v₂ v₃ w₂₃) + alpha g₃ u v₃ := by
  have two := two_eq_zero hB
  have h₁ := hB g₁
  have h₂ := hB g₂
  have h₃ := hB g₃
  have p := omega_mul_mem hB hu
  have a₁ := omega_mul_mem hB hv₁
  have a₂ := omega_mul_mem hB hv₂
  have a₃ := omega_mul_mem hB hv₃
  have b₁₂ := omega_mul_mem hB hw₁₂
  have b₁₃ := omega_mul_mem hB hw₁₃
  have b₂₃ := omega_mul_mem hB hw₂₃
  simp only [Omega, alpha, delta, epsilon] at *
  grind

end ENS.U56
