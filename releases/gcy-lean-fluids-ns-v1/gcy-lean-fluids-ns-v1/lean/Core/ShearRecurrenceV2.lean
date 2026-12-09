import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

                                                                                    
set_option autoImplicit false
namespace ShearRecurrenceV2

def heat (k : Nat) (j l : Int) : Rat :=
  (k:Rat)+2+(j:Rat)^2+(l:Rat)^2

def coeff : Nat → Nat → Nat → Int → Int → Rat
  | 0,a,b,j,l => if a=0 ∧ b=0 ∧ j=l ∧ (j=2 ∨ j= -2) then 1 else 0
  | k+1,a,b,j,l =>
      ((if a=0 then 0 else coeff k (a-1) b j (l-1)-coeff k (a-1) b (j+1) l)+
       (if b=0 then 0 else coeff k a (b-1) j (l+1)-coeff k a (b-1) (j-1) l)) /
        heat (k+1) j l

theorem heat_positive (k : Nat) (j l : Int) : 0<heat k j l := by
  unfold heat
  have hk : 0≤(k:Rat) := by positivity
  nlinarith [sq_nonneg (j:Rat),sq_nonneg (l:Rat)]

theorem upper_sum_support (k a b : Nat) (j l : Int) (h : 4+(k:Int)<j+l) :
    coeff k a b j l=0 := by
  induction k generalizing a b j l with
  | zero =>
    unfold coeff
    split_ifs with hc
    · rcases hc with ⟨ha,hb,hjl,hj⟩
      rcases hj with hj | hj <;> omega
    · rfl
  | succ k ih =>
    have h1 := ih (a-1) b j (l-1) (by omega)
    have h2 := ih (a-1) b (j+1) l (by omega)
    have h3 := ih a (b-1) j (l+1) (by omega)
    have h4 := ih a (b-1) (j-1) l (by omega)
    simp only [coeff,h1,h2,h3,h4,sub_self,ite_self,zero_add,zero_div]

theorem far_diagonal_zero (k a b : Nat) (hk : 0<k) :
    coeff k a b (2+(k:Int)) (2+(k:Int))=0 := by
  apply upper_sum_support
  omega

theorem top_recurrence (k : Nat) :
    coeff (k+1) (k+1) 0 2 (2+(((k+1:Nat):Int)))=
      coeff k k 0 2 (2+(k:Int))/heat (k+1) 2 (2+(((k+1:Nat):Int))) := by
  have hz : coeff k k 0 3 (2+(((k+1:Nat):Int)))=0 := by
    apply upper_sum_support
    omega
  have hl : 2+(((k+1:Nat):Int))-1=2+(k:Int) := by omega
  simp only [coeff,Nat.add_sub_cancel,Nat.add_eq_zero_iff,one_ne_zero,and_false,
    ite_false,ite_true,hl,show (2:Int)+1=3 by rfl,hz,sub_zero,add_zero]

theorem top_positive (k : Nat) : 0<coeff k k 0 2 (2+(k:Int)) := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih =>
    rw [top_recurrence]
    exact div_pos ih (heat_positive _ _ _)

theorem heat_top (k : Nat) :
    heat k 2 (2+(k:Int))=(k:Rat)^2+5*(k:Rat)+10 := by
  simp only [heat,Int.cast_ofNat,Int.cast_add,Int.cast_natCast]
  ring

def denominator : Nat → Rat
  | 0 => 1
  | k+1 => denominator k * (((k+1:Nat):Rat)^2+5*((k+1:Nat):Rat)+10)

theorem top_formula (k : Nat) :
    coeff k k 0 2 (2+(k:Int))=1/denominator k := by
  induction k with
  | zero => norm_num [coeff,denominator]
  | succ k ih =>
    rw [top_recurrence,ih,heat_top]
    simp only [denominator,div_div]

#print axioms heat_positive
#print axioms upper_sum_support
#print axioms far_diagonal_zero
#print axioms top_recurrence
#print axioms top_positive
#print axioms heat_top
#print axioms top_formula
end ShearRecurrenceV2
