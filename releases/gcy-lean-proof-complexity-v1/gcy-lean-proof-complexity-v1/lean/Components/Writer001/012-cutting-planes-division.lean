import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
namespace CPRestriction
def ceilDiv (b c : ℤ) : ℤ := -((-b) / c)

theorem ceilDiv_le_iff (b c q : ℤ) (hc : 0 < c) :
    ceilDiv b c ≤ q ↔ b ≤ c*q := by
  unfold ceilDiv
  calc
    -((-b)/c) ≤ q ↔ -q ≤ (-b)/c := by omega
    _ ↔ (-q)*c ≤ -b := Int.le_ediv_iff_mul_le hc
    _ ↔ b ≤ c*q := by rw [Int.neg_mul,Int.mul_comm q c]; omega

theorem ceil_shift (b c k : ℤ) (hc : 0 < c) :
    ceilDiv (b-c*k) c = ceilDiv b c - k := by
  unfold ceilDiv
  rw [show -(b-c*k) = -b+c*k by omega]
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt hc)]
  omega

theorem divisible_restriction (b s c : ℤ) (hc : 0 < c) (hs : c ∣ s) :
    ceilDiv (b-s) c = ceilDiv b c - s/c := by
  obtain ⟨k,rfl⟩ := hs
  rw [ceil_shift b c k hc,Int.mul_ediv_cancel_left k (Int.ne_of_gt hc)]

#print axioms CPRestriction.ceilDiv_le_iff
#print axioms CPRestriction.ceil_shift
#print axioms CPRestriction.divisible_restriction
end CPRestriction
