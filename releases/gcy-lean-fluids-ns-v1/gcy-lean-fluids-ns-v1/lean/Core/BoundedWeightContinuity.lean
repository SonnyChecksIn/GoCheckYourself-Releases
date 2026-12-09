import DirectBootstrap
import ProductDecay
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open Set
open scoped BigOperators
namespace ForcedBreakdown

theorem boundedWeightSum_continuousOn {G : Type*} (S : Set ℝ)
    (ell : G → ℝ) (f : ℝ → G → ℝ) (ρ : ℝ → ℝ) (D : G → ℝ) (R : ℝ)
    (hD : Summable D) (hD0 : ∀ k, 0 ≤ D k) (hR : 0 ≤ R)
    (hell : ∀ k, 0 ≤ ell k) (hf : ∀ k, ContinuousOn (fun t => f t k) S)
    (hρ : ContinuousOn ρ S) (hρR : ∀ t ∈ S, ρ t ≤ R)
    (hb : ∀ t ∈ S, ∀ k, ‖f t k‖ ≤ D k) (N : ℕ) :
    ContinuousOn (boundedWeightSum ell f ρ N) S := by
  change ContinuousOn (fun t => ∑' k, Real.exp (ρ t*min (ell k) (N:ℝ))*f t k) S
  apply continuousOn_tsum
    (fun k => (Real.continuous_exp.comp_continuousOn (hρ.mul continuousOn_const)).mul (hf k))
    (hD.mul_left (Real.exp (R*(N:ℝ))))
  intro k t ht
  change ‖Real.exp (ρ t*min (ell k) (N:ℝ))*f t k‖ ≤ Real.exp (R*(N:ℝ))*D k
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hw : Real.exp (ρ t*min (ell k) (N:ℝ)) ≤ Real.exp (R*(N:ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ R*min (ell k) (N:ℝ) :=
        mul_le_mul_of_nonneg_right (hρR t ht) (le_min (hell k) (by positivity))
      _ ≤ R*(N:ℝ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hR
  exact mul_le_mul hw (hb t ht k) (norm_nonneg _) (Real.exp_pos _).le

theorem lattice_coefficient_sum_continuousOn (S : Set ℝ)
    (f : ℝ → (Fin 3 → ℤ) → ℝ) (ρ : ℝ → ℝ) (ell : (Fin 3 → ℤ) → ℝ)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hf : ∀ k, ContinuousOn (fun t => f t k) S) (hρ : ContinuousOn ρ S)
    (hρR : ∀ t ∈ S, ρ t ≤ R) (hell : ∀ k, 0 ≤ ell k)
    (hb : ∀ t ∈ S, ∀ k, ‖f t k‖ ≤
      C*(integerDecay (k 0)*integerDecay (k 1)*integerDecay (k 2))) :
    ∀ N : ℕ, ContinuousOn (boundedWeightSum ell f ρ N) S := by
  intro N
  apply boundedWeightSum_continuousOn S ell f ρ _ R
    (three_coordinate_decay_summable.mul_left C) _ hR hell hf hρ hρR hb N
  intro k
  dsimp [integerDecay]
  positivity

#print axioms boundedWeightSum_continuousOn
#print axioms lattice_coefficient_sum_continuousOn
end ForcedBreakdown
