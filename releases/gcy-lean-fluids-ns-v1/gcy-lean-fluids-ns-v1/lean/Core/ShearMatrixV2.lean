import ShearStructure
import Mathlib.Algebra.BigOperators.Ring.Finset

                                                                                         
set_option autoImplicit false
open scoped BigOperators
namespace ShearMatrixV2
open ShearRecurrenceV2 ShearStructure Finset

theorem coefficient_swap (k a b : Nat) (j l : Int) :
    coeff k a b j l=(-1:Rat)^k*coeff k b a l j := by
  induction k generalizing a b j l with
  | zero =>
    have hp : (a=0 ∧ b=0 ∧ j=l ∧ (j=2 ∨ j= -2)) ↔
        (b=0 ∧ a=0 ∧ l=j ∧ (l=2 ∨ l= -2)) := by
      constructor
      · rintro ⟨ha,hb,hjl,hj⟩
        exact ⟨hb,ha,hjl.symm,by simpa [hjl] using hj⟩
      · rintro ⟨hb,ha,hlj,hl⟩
        exact ⟨ha,hb,hlj.symm,by simpa [hlj] using hl⟩
    simp only [coeff,pow_zero,one_mul]
    simp only [hp]
  | succ k ih =>
    have h1 := ih (a-1) b j (l-1)
    have h2 := ih (a-1) b (j+1) l
    have h3 := ih a (b-1) j (l+1)
    have h4 := ih a (b-1) (j-1) l
    have hh : heat (k+1) j l=heat (k+1) l j := by unfold heat; ring
    conv_lhs => rw [coeff,h1,h2,h3,h4,hh]
    rw [coeff,pow_succ]
    by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp only [ha,hb,ite_true,ite_false] <;> ring

def matrix (k : Nat) (j l : Int) : Rat :=
  ∑ a ∈ range (k+1), ∑ b ∈ range (k+1), coeff k a b j l

theorem matrix_top (k : Nat) :
    matrix k 2 (2+(k:Int))=coeff k k 0 2 (2+(k:Int)) := by
  unfold matrix
  calc
    _ = ∑ b ∈ range (k+1), coeff k k b 2 (2+(k:Int)) := by
      apply sum_eq_single k
      · intro a ha hne
        apply sum_eq_zero
        intro b hb
        exact top_only k a b (Or.inl hne)
      · intro hn
        exact False.elim (hn (by simp))
    _ = _ := by
      apply sum_eq_single 0
      · intro b hb hne
        exact top_only k k b (Or.inr hne)
      · intro hn
        exact False.elim (hn (by simp))

theorem matrix_top_positive (k : Nat) : 0<matrix k 2 (2+(k:Int)) := by
  rw [matrix_top]
  exact top_positive k

theorem matrix_far_zero (k : Nat) (hk : 0<k) :
    matrix k (2+(k:Int)) (2+(k:Int))=0 := by
  unfold matrix
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  exact far_diagonal_zero k a b hk

theorem matrix_swap (k : Nat) (j l : Int) :
    matrix k j l=(-1:Rat)^k*matrix k l j := by
  unfold matrix
  calc
    _ = ∑ a ∈ range (k+1), ∑ b ∈ range (k+1), (-1:Rat)^k*coeff k b a l j := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      exact coefficient_swap k a b j l
    _ = _ := by
      simp only [mul_sum]
      exact sum_comm

theorem matrix_odd_diagonal_zero (k : Nat) (j : Int) (hk : Odd k) :
    matrix k j j=0 := by
  unfold matrix
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  exact odd_diagonal_zero k a b j hk

#print axioms coefficient_swap
#print axioms matrix_top
#print axioms matrix_top_positive
#print axioms matrix_far_zero
#print axioms matrix_swap
#print axioms matrix_odd_diagonal_zero
end ShearMatrixV2
