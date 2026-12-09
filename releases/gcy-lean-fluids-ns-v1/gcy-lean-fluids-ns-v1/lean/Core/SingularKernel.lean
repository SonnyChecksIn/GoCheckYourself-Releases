import FirstHit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory
namespace ForcedBreakdown

theorem integrable_half_power (t : ℝ) :
    IntervalIntegrable (fun s : ℝ => s ^ (-(1:ℝ)/2)) volume 0 t := by
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem integral_half_power (t : ℝ) :
    (∫ s in (0:ℝ)..t, s ^ (-(1:ℝ)/2)) = 2*Real.sqrt t := by
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1:ℝ)/2))]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  ring

theorem integral_shifted_half_power (t : ℝ) :
    (∫ s in (0:ℝ)..t, (t-s) ^ (-(1:ℝ)/2)) = 2*Real.sqrt t := by
  have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1:ℝ)/2))
    (a := 0) (b := t) t
  simpa using h.trans (by simpa using integral_half_power t)

theorem integrable_shifted_half_power (t : ℝ) :
    IntervalIntegrable (fun s : ℝ => (t-s) ^ (-(1:ℝ)/2)) volume 0 t := by
  have h := (integrable_half_power t).comp_sub_left t
  simpa using h.symm

#print axioms integrable_half_power
#print axioms integral_half_power
#print axioms integral_shifted_half_power
#print axioms integrable_shifted_half_power
end ForcedBreakdown
