import CenteredBridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

                                                                                       
set_option autoImplicit false
open scoped BigOperators
namespace CountBoundsV2
open CenteredBridge

def tailInjection (q M : Nat) : IndexTuple (q+1) M ↪ (Fin q → Fin (2*M+1)) where
  toFun v i := v.val i.succ
  inj' v w h := by
    apply Subtype.ext
    have hs : (∑ i : Fin q, (v.val i.succ).val)=
        ∑ i : Fin q, (w.val i.succ).val := by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg Fin.val (congrFun h i)
    have hv := v.property
    have hw := w.property
    rw [Fin.sum_univ_succ] at hv hw
    have h0 : (v.val 0).val=(w.val 0).val := by omega
    funext i
    refine Fin.cases (Fin.ext h0) (fun j => congrFun h j) i

theorem count_upper (q M : Nat) :
    Fintype.card (CenteredTuple (q+1) M)≤(2*M+1)^q := by
  rw [centered_card]
  have h := Fintype.card_le_of_injective _ (tailInjection q M).injective
  simpa using h

def smallOffsets (q m : Nat) (v : Fin q → Fin (2*m+1)) : Fin q → Int :=
  fun i => ((v i).val:Int)-(m:Int)

theorem small_offset_bound (q m : Nat) (v : Fin q → Fin (2*m+1)) (i : Fin q) :
    |smallOffsets q m v i|≤(m:Int) := by
  apply abs_le.mpr
  have hi := (v i).isLt
  unfold smallOffsets
  omega

theorem small_sum_bound (q m : Nat) (v : Fin q → Fin (2*m+1)) :
    |∑ i, smallOffsets q m v i|≤((q*m:Nat):Int) := by
  calc
    _ ≤ ∑ i : Fin q, |smallOffsets q m v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin q, (m:Int) := by
      apply Finset.sum_le_sum
      intro i hi
      exact small_offset_bound q m v i
    _ = _ := by simp

def fillCentered (q m M : Nat) (hq : 0<q) (hM : q*m≤M)
    (v : Fin q → Fin (2*m+1)) : CenteredTuple (q+1) M := by
  let h := smallOffsets q m v
  refine ⟨Fin.cons (-(∑ i, h i)) h, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change |-(∑ j, h j)|≤(M:Int)
      rw [abs_neg]
      change |∑ j, smallOffsets q m v j|≤(M:Int)
      have hs := small_sum_bound q m v
      omega
    · change |h j|≤(M:Int)
      change |smallOffsets q m v j|≤(M:Int)
      have hj := small_offset_bound q m v j
      have hm : m≤M := (Nat.le_mul_of_pos_left m hq).trans hM
      omega
  · rw [Fin.sum_univ_succ]
    simp

theorem fill_injective (q m M : Nat) (hq : 0<q) (hM : q*m≤M) :
    Function.Injective (fillCentered q m M hq hM) := by
  intro v w hvw
  funext i
  apply Fin.ext
  have hi := congrArg (fun h : CenteredTuple (q+1) M => h.val i.succ) hvw
  change ((v i).val:Int)-(m:Int)=((w i).val:Int)-(m:Int) at hi
  omega

theorem count_lower (q m M : Nat) (hq : 0<q) (hM : q*m≤M) :
    (2*m+1)^q≤Fintype.card (CenteredTuple (q+1) M) := by
  have h := Fintype.card_le_of_injective _ (fill_injective q m M hq hM)
  simpa using h

#print axioms tailInjection
#print axioms count_upper
#print axioms small_offset_bound
#print axioms small_sum_bound
#print axioms fillCentered
#print axioms fill_injective
#print axioms count_lower
end CountBoundsV2
