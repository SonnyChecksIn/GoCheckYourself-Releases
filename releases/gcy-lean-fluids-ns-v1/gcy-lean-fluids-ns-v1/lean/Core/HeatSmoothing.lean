import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace ForcedBreakdown

theorem frequency_le_gaussian (z : ℝ) : z ≤ Real.exp (z^2/2) := by
  have h := Real.add_one_le_exp (z^2/2)
  have hs := sq_nonneg (z-1)
  linarith

theorem scaled_heat_derivative_bound (a z : ℝ) (hz : 0 ≤ z) :
    z * Real.exp (-z^2+a*z) ≤ Real.exp (a^2/2) := by
  have hq : -z^2+a*z ≤ a^2/2-z^2/2 := by
    nlinarith [sq_nonneg (a-z)]
  calc
    z * Real.exp (-z^2+a*z) ≤ z * Real.exp (a^2/2-z^2/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) hz
    _ = (z * Real.exp (-z^2/2)) * Real.exp (a^2/2) := by
      rw [show a^2/2-z^2/2 = -z^2/2+a^2/2 by ring, Real.exp_add]
      ring
    _ ≤ 1 * Real.exp (a^2/2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        z * Real.exp (-z^2/2) ≤ Real.exp (z^2/2) * Real.exp (-z^2/2) :=
          mul_le_mul_of_nonneg_right (frequency_le_gaussian z) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; convert Real.exp_zero using 1 <;> ring
    _ = Real.exp (a^2/2) := one_mul _

theorem heat_derivative_bound (a b r δ : ℝ) (hb : 0 < b) (hr : 0 ≤ r)
    (hδ : δ ≤ a*b) :
    r * Real.exp (δ*r-b^2*r^2) ≤ Real.exp (a^2/2)/b := by
  apply (le_div_iff₀ hb).mpr
  calc
    r * Real.exp (δ*r-b^2*r^2) * b = (b*r) * Real.exp (δ*r-b^2*r^2) := by ring
    _ ≤ (b*r) * Real.exp (-(b*r)^2+a*(b*r)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb.le hr)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hδ hr]
    _ ≤ Real.exp (a^2/2) := scaled_heat_derivative_bound a (b*r) (mul_nonneg hb.le hr)

#print axioms frequency_le_gaussian
#print axioms scaled_heat_derivative_bound
#print axioms heat_derivative_bound
end ForcedBreakdown
