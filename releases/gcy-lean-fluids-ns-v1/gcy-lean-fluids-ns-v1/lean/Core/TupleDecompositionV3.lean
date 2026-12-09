import PairCountsV3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

                                                                              
set_option autoImplicit false
open scoped BigOperators
namespace TupleDecompositionV3
open CenteredBridge LeafCountsV3

abbrev TripleFiber (M : Nat) :=
  (i : Fin (2*M+1)) × PairSum (2*M+1) (3*M-i.val)

def tripleEquiv (M : Nat) : IndexTuple 3 M ≃ TripleFiber M where
  toFun v := ⟨v.val 0, ⟨(v.val 1,v.val 2), by
    change (v.val 1).val+(v.val 2).val=3*M-(v.val 0).val
    have hv := v.property
    simp [Fin.sum_univ_succ] at hv
    omega⟩⟩
  invFun w := ⟨![w.1,w.2.val.1,w.2.val.2], by
    have hw := w.2.property
    have hi := w.1.isLt
    simp [Fin.sum_univ_succ]
    omega⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv w := by
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    apply Subtype.ext
    rfl

theorem triple_card_sum (M : Nat) :
    Fintype.card (IndexTuple 3 M)=
      ∑ i : Fin (2*M+1), Fintype.card (PairSum (2*M+1) (3*M-i.val)) := by
  rw [Fintype.card_congr (tripleEquiv M)]
  exact Fintype.card_sigma

abbrev QuartetFiber (M : Nat) :=
  (t : Fin (4*M+1)) × (PairSum (2*M+1) t.val × PairSum (2*M+1) (4*M-t.val))

def quartetEquiv (M : Nat) : IndexTuple 4 M ≃ QuartetFiber M where
  toFun v := ⟨⟨(v.val 0).val+(v.val 1).val, by
      have h0 := (v.val 0).isLt
      have h1 := (v.val 1).isLt
      omega⟩,
    ⟨(v.val 0,v.val 1), rfl⟩,
    ⟨(v.val 2,v.val 3), by
      have hv := v.property
      simp [Fin.sum_univ_succ] at hv
      change (v.val 2).val+(v.val 3).val=4*M-((v.val 0).val+(v.val 1).val)
      omega⟩⟩
  invFun w := ⟨![w.2.1.val.1,w.2.1.val.2,w.2.2.val.1,w.2.2.val.2], by
    have h1 := w.2.1.property
    have h2 := w.2.2.property
    have ht := w.1.isLt
    simp [Fin.sum_univ_succ]
    omega⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv w := by
    rcases w with ⟨⟨t,ht⟩,⟨⟨⟨a,b⟩,hab⟩,⟨⟨c,d⟩,hcd⟩⟩⟩
    dsimp at hab
    subst t
    rfl

theorem quartet_card_sum (M : Nat) :
    Fintype.card (IndexTuple 4 M)=
      ∑ t : Fin (4*M+1),
        Fintype.card (PairSum (2*M+1) t.val) *
        Fintype.card (PairSum (2*M+1) (4*M-t.val)) := by
  rw [Fintype.card_congr (quartetEquiv M), Fintype.card_sigma]
  simp

#print axioms tripleEquiv
#print axioms triple_card_sum
#print axioms quartetEquiv
#print axioms quartet_card_sum
end TupleDecompositionV3
