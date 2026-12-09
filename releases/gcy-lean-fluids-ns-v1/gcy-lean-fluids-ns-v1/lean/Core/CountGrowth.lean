import CountBoundsV2

                                                                                    
set_option autoImplicit false
namespace CountGrowth
open CenteredBridge CountBoundsV2

theorem count_floor_lower (q M : Nat) (hq : 0<q) :
    (2*(M/q)+1)^q≤Fintype.card (CenteredTuple (q+1) M) := by
  apply count_lower q (M/q) M hq
  exact Nat.mul_div_le M q

theorem array_upper (q d M : Nat) :
    Fintype.card (CenteredArray (q+1) d M)≤((2*M+1)^q)^d := by
  rw [centered_array_card,← centered_card]
  exact Nat.pow_le_pow_left (count_upper q M) d

theorem array_lower (q d m M : Nat) (hq : 0<q) (hM : q*m≤M) :
    ((2*m+1)^q)^d≤Fintype.card (CenteredArray (q+1) d M) := by
  rw [centered_array_card,← centered_card]
  exact Nat.pow_le_pow_left (count_lower q m M hq hM) d

#print axioms count_floor_lower
#print axioms array_upper
#print axioms array_lower
end CountGrowth
