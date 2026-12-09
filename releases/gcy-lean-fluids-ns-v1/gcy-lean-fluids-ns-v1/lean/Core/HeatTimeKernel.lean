import SingularKernel

noncomputable section
open Set MeasureTheory
namespace ForcedBreakdown

theorem sqrt_kernel_factor (ν δ : ℝ) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) :
    4*(Real.exp (1/2)/Real.sqrt (ν*δ)) =
      (4*Real.exp (1/2)/Real.sqrt ν)*δ^(-(1:ℝ)/2) := by
  have he : (-(1:ℝ)/2) = -(1/2:ℝ) := by ring
  rw [he,Real.rpow_neg hδ,← Real.sqrt_eq_rpow,Real.sqrt_mul hν]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem quadratic_kernel_integrable (W : ℝ → ℝ) (t C : ℝ) (ht : 0 ≤ t)
    (hW : ContinuousOn W (Icc 0 t)) :
    IntervalIntegrable (fun s => C*((t-s)^(-(1:ℝ)/2)*(W s)^2)) volume 0 t := by
  have hc : ContinuousOn (fun s => (W s)^2) (Set.uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact hW.pow 2
  exact ((integrable_shifted_half_power t).mul_continuousOn hc).const_mul C

#print axioms sqrt_kernel_factor
#print axioms quadratic_kernel_integrable
end ForcedBreakdown
