import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

                                                
                                                                      
                                                          
set_option autoImplicit false
open scoped BigOperators
namespace CenteredBridge

abbrev IndexTuple (q M : Nat) :=
  {v : Fin q → Fin (2*M+1) // (∑ i, (v i).val)=q*M}

abbrev CenteredTuple (q M : Nat) :=
  {h : Fin q → Int // (∀ i, |h i|≤(M:Int)) ∧ (∑ i, h i)=0}

def toIndex (q M : Nat) (h : CenteredTuple q M) : IndexTuple q M := by
  let v : Fin q → Fin (2*M+1) := fun i =>
    ⟨(h.val i+(M:Int)).toNat, by
      have hi := abs_le.mp (h.property.1 i)
      omega⟩
  refine ⟨v, ?_⟩
  have hv : ∀ i, ((v i).val:Int)=h.val i+(M:Int) := by
    intro i
    have hi := abs_le.mp (h.property.1 i)
    change ((h.val i+(M:Int)).toNat:Int)=h.val i+(M:Int)
    exact Int.toNat_of_nonneg (by omega)
  have hz : (∑ i, ((v i).val:Int))=(q:Int)*(M:Int) := by
    simp_rw [hv]
    rw [Finset.sum_add_distrib, h.property.2]
    simp
  have hz' : ((∑ i, (v i).val : Nat):Int)=((q*M:Nat):Int) := by
    simpa only [Nat.cast_sum, Nat.cast_mul] using hz
  exact Int.ofNat_inj.mp hz'

def toCentered (q M : Nat) (v : IndexTuple q M) : CenteredTuple q M := by
  refine ⟨fun i => ((v.val i).val:Int)-(M:Int), ?_, ?_⟩
  · intro i
    apply abs_le.mpr
    change -(M:Int)≤((v.val i).val:Int)-(M:Int) ∧
      ((v.val i).val:Int)-(M:Int)≤(M:Int)
    have hi : (v.val i).val<2*M+1 := (v.val i).isLt
    constructor <;> omega
  · have hv : (∑ i, ((v.val i).val:Int))=(q:Int)*(M:Int) := by
      have hcast := congrArg (fun n : Nat => (n:Int)) v.property
      simpa only [Nat.cast_sum, Nat.cast_mul] using hcast
    rw [Finset.sum_sub_distrib, hv]
    simp

def centeredEquiv (q M : Nat) : CenteredTuple q M ≃ IndexTuple q M where
  toFun := toIndex q M
  invFun := toCentered q M
  left_inv h := by
    apply Subtype.ext
    funext i
    change ((h.val i+(M:Int)).toNat:Int)-(M:Int)=h.val i
    have hi := abs_le.mp (h.property.1 i)
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  right_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (((v.val i).val:Int)-(M:Int)+(M:Int)).toNat=(v.val i).val
    simp

noncomputable instance centeredFintype (q M : Nat) : Fintype (CenteredTuple q M) :=
  Fintype.ofEquiv (IndexTuple q M) (centeredEquiv q M).symm

theorem centered_card (q M : Nat) :
    Fintype.card (CenteredTuple q M)=Fintype.card (IndexTuple q M) :=
  Fintype.card_congr (centeredEquiv q M)

abbrev CenteredArray (q d M : Nat) :=
  {h : Fin q → Fin d → Int // ∀ j, (∀ i, |h i j|≤(M:Int)) ∧ (∑ i, h i j)=0}

def coordinateEquiv (q d M : Nat) :
    CenteredArray q d M ≃ (Fin d → CenteredTuple q M) where
  toFun h j := ⟨fun i => h.val i j, h.property j⟩
  invFun h := ⟨fun i j => (h j).val i, fun j => (h j).property⟩
  left_inv h := by apply Subtype.ext; rfl
  right_inv h := by funext j; apply Subtype.ext; rfl

noncomputable instance arrayFintype (q d M : Nat) : Fintype (CenteredArray q d M) :=
  Fintype.ofEquiv (Fin d → CenteredTuple q M) (coordinateEquiv q d M).symm

theorem centered_array_card (q d M : Nat) :
    Fintype.card (CenteredArray q d M)=Fintype.card (IndexTuple q M)^d := by
  rw [Fintype.card_congr (coordinateEquiv q d M)]
  simp [centered_card]

theorem small_centered_card : Fintype.card (CenteredTuple 2 1)=3 := by
  rw [centered_card]
  decide

#print axioms toIndex
#print axioms toCentered
#print axioms centeredEquiv
#print axioms centered_card
#print axioms coordinateEquiv
#print axioms centered_array_card
#print axioms small_centered_card
end CenteredBridge
