import GrowingRadius
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem weighted_pair_heat_bound (α κ s t x y z A B : ℝ)
    (hα : 0 ≤ α) (hκ : 0 < κ) (hs : 0 ≤ s) (hst : s < t)
    (hz : 0 ≤ z) (hxyz : z ≤ x+y) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    z * Real.exp (α*Real.sqrt (κ*t)*z-κ*(t-s)*z^2) * A * B
      ≤ (Real.exp (α^2/2)/Real.sqrt (κ*(t-s))) *
        (Real.exp (α*Real.sqrt (κ*s)*x)*A) *
        (Real.exp (α*Real.sqrt (κ*s)*y)*B) := by
  let r := α*Real.sqrt (κ*s)
  let R := α*Real.sqrt (κ*t)
  let C := Real.exp (α^2/2)/Real.sqrt (κ*(t-s))
  have hr : 0 ≤ r := mul_nonneg hα (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hheat : z * Real.exp ((R-r)*z-κ*(t-s)*z^2) ≤ C :=
    growing_radius_heat_bound α κ s t z hα hκ hs hst hz
  have hw : Real.exp (r*z) ≤ Real.exp (r*x)*Real.exp (r*y) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hxyz hr]
  have heq : Real.exp (R*z-κ*(t-s)*z^2) =
      Real.exp ((R-r)*z-κ*(t-s)*z^2) * Real.exp (r*z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change z * Real.exp (R*z-κ*(t-s)*z^2) * A * B ≤ _
  rw [heq]
  calc
    z * (Real.exp ((R-r)*z-κ*(t-s)*z^2) * Real.exp (r*z)) * A * B
        = (z * Real.exp ((R-r)*z-κ*(t-s)*z^2)) * Real.exp (r*z) * A * B := by ring
    _ ≤ C * Real.exp (r*z) * A * B := by
      gcongr
    _ ≤ C * (Real.exp (r*x)*Real.exp (r*y)) * A * B := by
      gcongr
    _ = C * (Real.exp (r*x)*A) * (Real.exp (r*y)*B) := by ring

theorem summable_pair_majorant {I J : Type*} (f : I → ℝ) (g : J → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j)
    (C : ℝ) : Summable (fun p : I × J => C * (f p.1 * g p.2)) := by
  exact (hf.mul_of_nonneg hg hf0 hg0).mul_left C

theorem pair_majorant_tsum {I J : Type*} (f : I → ℝ) (g : J → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j)
    (C : ℝ) :
    (∑' p : I × J, C * (f p.1 * g p.2)) = C * (∑' i, f i) * (∑' j, g j) := by
  rw [tsum_mul_left, ← hf.tsum_mul_tsum hg (hf.mul_of_nonneg hg hf0 hg0)]
  ring

theorem dominated_pair_sum {I J : Type*} (f : I → ℝ) (g : J → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j)
    (C : ℝ) (hC : 0 ≤ C) (v : I × J → ℝ) (hv0 : ∀ p, 0 ≤ v p)
    (hv : ∀ p, v p ≤ C * (f p.1 * g p.2)) :
    Summable v ∧ (∑' p, v p) ≤ C * (∑' i, f i) * (∑' j, g j) := by
  have hmaj := summable_pair_majorant f g hf hg hf0 hg0 C
  have hsv : Summable v := Summable.of_nonneg_of_le hv0 hv hmaj
  refine ⟨hsv, ?_⟩
  calc
    (∑' p, v p) ≤ ∑' p : I × J, C * (f p.1*g p.2) := hsv.tsum_le_tsum hv hmaj
    _ = C * (∑' i, f i) * (∑' j, g j) := pair_majorant_tsum f g hf hg hf0 hg0 C

#print axioms weighted_pair_heat_bound
#print axioms summable_pair_majorant
#print axioms pair_majorant_tsum
#print axioms dominated_pair_sum
end ForcedBreakdown
