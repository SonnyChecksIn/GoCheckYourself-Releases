import ShearRecurrenceV2
import Mathlib.Data.Nat.Factorial.Basic

                                                                                  
set_option autoImplicit false
namespace TopBandBoundsV2
open ShearRecurrenceV2

theorem denominator_positive (k : Nat) : 0<denominator k := by
  induction k with
  | zero => norm_num [denominator]
  | succ k ih =>
    unfold denominator
    apply mul_pos ih
    positivity

theorem denominator_factorial (k : Nat) :
    (Nat.factorial k : Rat)^2≤denominator k := by
  induction k with
  | zero => norm_num [denominator]
  | succ k ih =>
    have hs : ((k+1:Nat):Rat)^2≤((k+1:Nat):Rat)^2+5*((k+1:Nat):Rat)+10 := by
      have hp : (0:Rat)≤((k+1:Nat):Rat) := by positivity
      nlinarith
    have hm := mul_le_mul ih hs (sq_nonneg (((k+1:Nat):Rat))) (le_of_lt (denominator_positive k))
    rw [Nat.factorial_succ,Nat.cast_mul,mul_pow]
    unfold denominator
    nlinarith

theorem top_factorial_bound (k : Nat) :
    coeff k k 0 2 (2+(k:Int))≤1/(Nat.factorial k : Rat)^2 := by
  rw [top_formula]
  have hf : 0<(Nat.factorial k : Rat)^2 := by positivity
  exact one_div_le_one_div_of_le hf (denominator_factorial k)

theorem top_exponential_bound (k : Nat) :
    coeff k k 0 2 (2+(k:Int))≤1/(Nat.factorial k : Rat) := by
  have hf : (1:Rat)≤(Nat.factorial k : Rat) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hs : (Nat.factorial k : Rat)≤(Nat.factorial k : Rat)^2 := by nlinarith
  exact (top_factorial_bound k).trans
    (one_div_le_one_div_of_le (by positivity) hs)

#print axioms denominator_positive
#print axioms denominator_factorial
#print axioms top_factorial_bound
#print axioms top_exponential_bound
end TopBandBoundsV2
