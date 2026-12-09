import IntegralBootstrap
import RemoveWeightCap

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ForcedBreakdown

def boundedWeightSum {G : Type*} (ell : G → ℝ) (f : ℝ → G → ℝ)
    (ρ : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑' k, Real.exp (ρ t*min (ell k) (N : ℝ))*f t k

theorem exponential_summable_of_bootstrap {G : Type*}
    (ell : G → ℝ) (f : ℝ → G → ℝ) (ρ : ℝ → ℝ) (T A C : ℝ)
    (hell : ∀ k, 0 ≤ ell k) (hf : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ f t k)
    (hsum : ∀ t ∈ Icc 0 T, Summable (f t)) (hρ : ∀ t ∈ Icc 0 T, 0 ≤ ρ t)
    (hT : 0 ≤ T) (hA : 0 < A) (hC : 0 ≤ C)
    (hsmall : (2*C*Real.sqrt T)*(2*A) ≤ 1/4)
    (hcont : ∀ N : ℕ, ContinuousOn (boundedWeightSum ell f ρ N) (Icc 0 T))
    (hzero : ∀ N : ℕ, boundedWeightSum ell f ρ N 0 ≤ A)
    (hQ : ∀ (N : ℕ) t, t ∈ Icc 0 T →
      boundedWeightSum ell f ρ N t ≤ A+C*(∫ s in (0:ℝ)..t,
        (t-s)^(-(1:ℝ)/2)*(boundedWeightSum ell f ρ N s)^2)) :
    ∀ t ∈ Icc 0 T,
      Summable (fun k => Real.exp (ρ t*ell k)*f t k) ∧
      (∑' k, Real.exp (ρ t*ell k)*f t k) ≤ 2*A := by
  intro t ht
  apply remove_weight_cap ell (f t) hell (hf t ht) (ρ t) (2*A)
  intro N
  have hnonneg : ∀ s ∈ Icc (0:ℝ) T, 0 ≤ boundedWeightSum ell f ρ N s := by
    intro s hs
    exact tsum_nonneg (fun k => mul_nonneg (Real.exp_pos _).le (hf s hs k))
  have hb := integral_quadratic_bootstrap (boundedWeightSum ell f ρ N)
    T A C hT hA hC hsmall (hcont N) hnonneg (hzero N) (hQ N)
  exact ⟨bounded_weight_summable ell (f t) (hf t ht) (hsum t ht) (ρ t) N (hρ t ht),
    (hb t ht).le⟩

theorem component_weighted_summable {G J : Type*} (ell a : G → ℝ) (b : J → G → ℝ)
    (ρ : ℝ) (ha : Summable (fun k => Real.exp (ρ*ell k)*a k))
    (hb0 : ∀ j k, 0 ≤ b j k) (hba : ∀ j k, b j k ≤ a k) :
    ∀ j, Summable (fun k => Real.exp (ρ*ell k)*b j k) := by
  intro j
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.exp_pos _).le (hb0 j k))
    (fun k => mul_le_mul_of_nonneg_left (hba j k) (Real.exp_pos _).le) ha

theorem positive_midpoint_radius (α κ T : ℝ) (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) :
    T/2 ∈ Ioo (0:ℝ) T ∧ 0 < α*Real.sqrt (κ*(T/2)) := by
  constructor
  · constructor <;> linarith
  · exact mul_pos hα (Real.sqrt_pos.mpr (mul_pos hκ (by linarith)))

#print axioms exponential_summable_of_bootstrap
#print axioms component_weighted_summable
#print axioms positive_midpoint_radius
end ForcedBreakdown
