import HeatSmoothing

noncomputable section
namespace ForcedBreakdown

theorem sqrt_increment (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.sqrt t - Real.sqrt s ≤ Real.sqrt (t-s) := by
  have ht : 0 ≤ t := le_trans hs hst
  have hd : 0 ≤ t-s := sub_nonneg.mpr hst
  have hs2 := Real.sq_sqrt hs
  have ht2 := Real.sq_sqrt ht
  have hd2 := Real.sq_sqrt hd
  have hpos := mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg (t-s))
  have hroot : Real.sqrt t ≤ Real.sqrt s + Real.sqrt (t-s) := by
    nlinarith [Real.sqrt_nonneg t, Real.sqrt_nonneg s, Real.sqrt_nonneg (t-s)]
  linarith

theorem growing_radius_increment (α κ s t : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    α * Real.sqrt (κ*t) - α * Real.sqrt (κ*s) ≤ α * Real.sqrt (κ*(t-s)) := by
  have h := sqrt_increment (κ*s) (κ*t) (mul_nonneg hκ hs)
    (mul_le_mul_of_nonneg_left hst hκ)
  have heq : κ*t-κ*s = κ*(t-s) := by ring
  rw [heq] at h
  nlinarith [mul_le_mul_of_nonneg_left h hα]

theorem growing_radius_heat_bound (α κ s t r : ℝ) (hα : 0 ≤ α)
    (hκ : 0 < κ) (hs : 0 ≤ s) (hst : s < t) (hr : 0 ≤ r) :
    r * Real.exp ((α*Real.sqrt (κ*t)-α*Real.sqrt (κ*s))*r-κ*(t-s)*r^2)
      ≤ Real.exp (α^2/2)/Real.sqrt (κ*(t-s)) := by
  have hd : 0 < κ*(t-s) := mul_pos hκ (sub_pos.mpr hst)
  have h := heat_derivative_bound α (Real.sqrt (κ*(t-s))) r
    (α*Real.sqrt (κ*t)-α*Real.sqrt (κ*s)) (Real.sqrt_pos.mpr hd) hr
    (growing_radius_increment α κ s t hα hκ.le hs hst.le)
  simpa only [Real.sq_sqrt hd.le] using h

theorem heat_weight_bound (α z : ℝ) :
    Real.exp (α*z-z^2) ≤ Real.exp (α^2/4) := by
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (z-α/2)]

#print axioms sqrt_increment
#print axioms growing_radius_increment
#print axioms growing_radius_heat_bound
#print axioms heat_weight_bound
end ForcedBreakdown
