import CenteredBridge
import Mathlib.Order.Interval.Finset.Nat

                                                
                                                                           
set_option autoImplicit false
open scoped BigOperators
namespace LeafCountsV3

abbrev PairSum (L t : Nat) :=
  {p : Fin L × Fin L // p.1.val+p.2.val=t}

def pairEquiv (L t : Nat) (hL : 0<L) :
    PairSum L t ≃ ↥(Finset.Icc (t+1-L) (min t (L-1))) where
  toFun p := ⟨p.val.1.val, by
    have h1 := p.val.1.isLt
    have h2 := p.val.2.isLt
    have hp := p.property
    simp only [Finset.mem_Icc, le_min_iff]
    omega⟩
  invFun i := ⟨(⟨i.val, by
        have hi := Finset.mem_Icc.mp i.property
        have hu := (le_min_iff.mp hi.2).2
        omega⟩,
      ⟨t-i.val, by
        have hi := Finset.mem_Icc.mp i.property
        have hu := le_min_iff.mp hi.2
        omega⟩), by
      change i.val+(t-i.val)=t
      have hi := Finset.mem_Icc.mp i.property
      have hu := le_min_iff.mp hi.2
      omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; rfl
    · apply Fin.ext
      change t-p.val.1.val=p.val.2.val
      have hp := p.property
      omega
  right_inv i := by apply Subtype.ext; rfl

theorem pair_card (L t : Nat) (hL : 0<L) :
    Fintype.card (PairSum L t)=min t (L-1)+1-(t+1-L) := by
  rw [Fintype.card_congr (pairEquiv L t hL)]
  simp

theorem pair_count_below (L t : Nat) (hL : 0<L) (ht : t<L) :
    Fintype.card (PairSum L t)=t+1 := by
  rw [pair_card L t hL]
  omega

theorem pair_count_above (L t : Nat) (hL : 0<L) (ht : L≤t) :
    Fintype.card (PairSum L t)=2*L-1-t := by
  rw [pair_card L t hL]
  omega

#print axioms pairEquiv
#print axioms pair_card
#print axioms pair_count_below
#print axioms pair_count_above
end LeafCountsV3
