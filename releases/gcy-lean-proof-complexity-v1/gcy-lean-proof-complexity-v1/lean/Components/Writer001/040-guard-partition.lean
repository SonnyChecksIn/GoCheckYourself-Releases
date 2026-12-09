import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/- Author: Sonny. -/
set_option autoImplicit false
namespace GuardPartition
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
def bit (b : Bool) : K := if b then 1 else 0
def guard (a z : I → Bool) : K :=
  ∏ i, if a i then bit (z i) else 1-bit (z i)

theorem diagonal (a z : I → Bool) : guard (K:=K) a z = if a=z then 1 else 0 := by
  classical
  by_cases h : a=z
  · subst z
    simp only [if_pos rfl,guard]
    apply Finset.prod_eq_one
    intro i hi
    cases a i <;> simp [bit]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ z i := by
      by_contra hn
      apply h
      funext i
      by_contra hd
      exact hn ⟨i,hd⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases ha : a i <;> cases hz : z i <;> simp_all [bit]

theorem partition (z : I → Bool) : ∑ a, guard (K:=K) a z = 1 := by
  classical
  simp [diagonal]

theorem duplicate (z : I → Bool) (s d : K) (h : s+d=1) :
    (∑ a, s * guard (K:=K) a z) + d = 1 := by
  rw [← Finset.mul_sum,partition,mul_one]
  exact h

#print axioms GuardPartition.diagonal
#print axioms GuardPartition.partition
#print axioms GuardPartition.duplicate
end GuardPartition
