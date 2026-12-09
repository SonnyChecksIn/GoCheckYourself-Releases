import ClosedCountsV4
                                                                            
set_option autoImplicit false
namespace CountCorollaries
open CenteredBridge ClosedCountsV4
theorem triple_array_count (d M : Nat) :
    Fintype.card (CenteredArray 3 d M)=(3*M^2+3*M+1)^d := by
  rw [centered_array_card,triple_count]
theorem quartet_array_count (d M : Nat) :
    Fintype.card (CenteredArray 4 d M)=((2*M+1)*(8*M^2+8*M+3)/3)^d := by
  rw [centered_array_card,← centered_card 4 M,centered_quartet_count]
#print axioms triple_array_count
#print axioms quartet_array_count
end CountCorollaries
