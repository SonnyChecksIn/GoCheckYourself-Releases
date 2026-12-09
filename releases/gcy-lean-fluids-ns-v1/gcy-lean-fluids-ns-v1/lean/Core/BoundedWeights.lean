import WeightedConvolution

noncomputable section
namespace ForcedBreakdown

theorem min_length_subadditive (x y z N : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hN : 0 ≤ N) (hxyz : z ≤ x+y) :
    min z N ≤ min x N+min y N := by
  by_cases hxN : x ≤ N
  · by_cases hyN : y ≤ N
    · simpa only [min_eq_left hxN, min_eq_left hyN] using (min_le_left z N).trans hxyz
    · rw [min_eq_left hxN, min_eq_right (le_of_not_ge hyN)]
      exact (min_le_right z N).trans (by linarith)
  · rw [min_eq_right (le_of_not_ge hxN)]
    have hymin : 0 ≤ min y N := le_min hy hN
    exact (min_le_right z N).trans (by linarith)

theorem growing_radius_mono (α κ s t : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hst : s ≤ t) : α*Real.sqrt (κ*s) ≤ α*Real.sqrt (κ*t) := by
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hst hκ)) hα

theorem mixed_length_heat_bound (α κ s t d z : ℝ) (hα : 0 ≤ α)
    (hκ : 0 < κ) (hs : 0 ≤ s) (hst : s < t) (hd : 0 ≤ d) (hzd : z ≤ d) :
    d*Real.exp ((α*Real.sqrt (κ*t)-α*Real.sqrt (κ*s))*z-κ*(t-s)*d^2)
      ≤ Real.exp (α^2/2)/Real.sqrt (κ*(t-s)) := by
  have hδ : 0 ≤ α*Real.sqrt (κ*t)-α*Real.sqrt (κ*s) :=
    sub_nonneg.mpr (growing_radius_mono α κ s t hα hκ.le hst.le)
  calc
    _ ≤ d*Real.exp ((α*Real.sqrt (κ*t)-α*Real.sqrt (κ*s))*d-κ*(t-s)*d^2) := by
      apply mul_le_mul_of_nonneg_left _ hd
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hzd hδ]
    _ ≤ _ := growing_radius_heat_bound α κ s t d hα hκ hs hst hd

theorem bounded_weight_pair_heat_bound (α κ s t x y d N A B : ℝ)
    (hα : 0 ≤ α) (hκ : 0 < κ) (hs : 0 ≤ s) (hst : s < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) (htri : d ≤ x+y)
    (hN : 0 ≤ N) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    d*Real.exp (α*Real.sqrt (κ*t)*min d N-κ*(t-s)*d^2)*A*B
      ≤ (Real.exp (α^2/2)/Real.sqrt (κ*(t-s))) *
        (Real.exp (α*Real.sqrt (κ*s)*min x N)*A) *
        (Real.exp (α*Real.sqrt (κ*s)*min y N)*B) := by
  let r := α*Real.sqrt (κ*s)
  let R := α*Real.sqrt (κ*t)
  let C := Real.exp (α^2/2)/Real.sqrt (κ*(t-s))
  have hr : 0 ≤ r := mul_nonneg hα (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hh : d*Real.exp ((R-r)*min d N-κ*(t-s)*d^2) ≤ C :=
    mixed_length_heat_bound α κ s t d (min d N) hα hκ hs hst hd (min_le_left _ _)
  have hw : Real.exp (r*min d N) ≤ Real.exp (r*min x N)*Real.exp (r*min y N) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (min_length_subadditive x y d N hx hy hN htri) hr]
  have heq : Real.exp (R*min d N-κ*(t-s)*d^2) =
      Real.exp ((R-r)*min d N-κ*(t-s)*d^2)*Real.exp (r*min d N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change d*Real.exp (R*min d N-κ*(t-s)*d^2)*A*B ≤ _
  rw [heq]
  calc
    d*(Real.exp ((R-r)*min d N-κ*(t-s)*d^2)*Real.exp (r*min d N))*A*B
      = (d*Real.exp ((R-r)*min d N-κ*(t-s)*d^2))*Real.exp (r*min d N)*A*B := by ring
    _ ≤ C*Real.exp (r*min d N)*A*B := by gcongr
    _ ≤ C*(Real.exp (r*min x N)*Real.exp (r*min y N))*A*B := by gcongr
    _ = C*(Real.exp (r*min x N)*A)*(Real.exp (r*min y N)*B) := by ring

#print axioms min_length_subadditive
#print axioms growing_radius_mono
#print axioms mixed_length_heat_bound
#print axioms bounded_weight_pair_heat_bound
end ForcedBreakdown
