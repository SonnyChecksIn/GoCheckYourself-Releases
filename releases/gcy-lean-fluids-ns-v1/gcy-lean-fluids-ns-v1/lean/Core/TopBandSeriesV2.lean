import TopBandBoundsV2
import Mathlib.Analysis.SpecificLimits.Normed

                                                                                          
set_option autoImplicit false
namespace TopBandSeriesV2
open ShearRecurrenceV2 TopBandBoundsV2

noncomputable def c (k : Nat) : Real := (coeff k k 0 2 (2+(k:Int)):Real)

theorem c_positive (k : Nat) : 0<c k := by
  unfold c
  exact_mod_cast top_positive k

theorem c_exponential_bound (k : Nat) : c k≤1/(Nat.factorial k : Real) := by
  unfold c
  have h := top_exponential_bound k
  have hc : ((coeff k k 0 2 (2+(k:Int)) : Rat):Real)≤((1/(Nat.factorial k : Rat):Rat):Real) :=
    Rat.cast_le.mpr h
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hc

theorem absolute_summability (z : Real) : Summable (fun k => c k*z^k) := by
  apply (Real.summable_pow_div_factorial |z|).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (c_positive k),abs_pow]
  have h := mul_le_mul_of_nonneg_right (c_exponential_bound k) (pow_nonneg (abs_nonneg z) k)
  simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using h

#print axioms c_positive
#print axioms c_exponential_bound
#print axioms absolute_summability
end TopBandSeriesV2
