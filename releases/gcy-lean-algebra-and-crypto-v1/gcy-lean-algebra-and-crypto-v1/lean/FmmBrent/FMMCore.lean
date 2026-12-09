import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Sonny
General theorem for bilinear matrix multiplication rules: if the integer coefficient tensor
satisfies the coefficient (Brent) condition, the rule equals the matrix product for every pair of
rational matrices. Each specific rule then only needs a kernel-checked proof of the condition.
-/

namespace GCY.FMM

open Matrix BigOperators

/-- A rule with `R` products for `m x k` times `k x n`, with integer coefficients. -/
structure Scheme (m k n R : ℕ) where
  U : Fin R → Fin m → Fin k → ℤ
  V : Fin R → Fin k → Fin n → ℤ
  W : Fin R → Fin m → Fin n → ℤ

variable {m k n R : ℕ}

/-- Evaluate the rule on rational matrices. -/
def Scheme.eval (S : Scheme m k n R) (A : Matrix (Fin m) (Fin k) ℚ)
    (B : Matrix (Fin k) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j => ∑ r : Fin R, (S.W r i j : ℚ) *
    ((∑ a : Fin m, ∑ l : Fin k, (S.U r a l : ℚ) * A a l) *
     (∑ l : Fin k, ∑ b : Fin n, (S.V r l b : ℚ) * B l b))

/-- The coefficient condition: every coefficient of A a l * B l' b in output (i, j). -/
def Scheme.Brent (S : Scheme m k n R) : Prop :=
  ∀ (a : Fin m) (l : Fin k) (l' : Fin k) (b : Fin n) (i : Fin m) (j : Fin n),
    (∑ r : Fin R, S.U r a l * S.V r l' b * S.W r i j) =
      if l = l' ∧ a = i ∧ b = j then 1 else 0

instance (S : Scheme m k n R) : Decidable S.Brent := by
  unfold Scheme.Brent; infer_instance

theorem sum_swap5 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f : α → β → γ → δ → ε → ℚ) :
    (∑ r, ∑ a, ∑ l, ∑ l', ∑ b, f r a l l' b) = ∑ a, ∑ l, ∑ l', ∑ b, ∑ r, f r a l l' b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [Finset.sum_comm]

theorem Scheme.eval_eq_mul (S : Scheme m k n R) (h : S.Brent)
    (A : Matrix (Fin m) (Fin k) ℚ) (B : Matrix (Fin k) (Fin n) ℚ) :
    S.eval A B = A * B := by
  ext i j
  have per_r : ∀ r : Fin R, (S.W r i j : ℚ) *
      ((∑ a : Fin m, ∑ l : Fin k, (S.U r a l : ℚ) * A a l) *
       (∑ l : Fin k, ∑ b : Fin n, (S.V r l b : ℚ) * B l b)) =
      ∑ l' : Fin k, ∑ b : Fin n, ∑ a : Fin m, ∑ l : Fin k,
        ((S.U r a l : ℚ) * (S.V r l' b : ℚ) * (S.W r i j : ℚ)) * (A a l * B l' b) := by
    intro r
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_; intro l' _
    refine Finset.sum_congr rfl ?_; intro b _
    refine Finset.sum_congr rfl ?_; intro a _
    refine Finset.sum_congr rfl ?_; intro l _
    ring
  have hc : ∀ (a : Fin m) (l l' : Fin k) (b : Fin n),
      (∑ r : Fin R, (S.U r a l : ℚ) * (S.V r l' b : ℚ) * (S.W r i j : ℚ)) =
        if l = l' ∧ a = i ∧ b = j then 1 else 0 := by
    intro a l l' b
    have := congrArg (fun z : ℤ => (z : ℚ)) (h a l l' b i j)
    simpa [Int.cast_sum, Int.cast_mul, apply_ite] using this
  calc S.eval A B i j
      = ∑ r : Fin R, ∑ l' : Fin k, ∑ b : Fin n, ∑ a : Fin m, ∑ l : Fin k,
          ((S.U r a l : ℚ) * (S.V r l' b : ℚ) * (S.W r i j : ℚ)) * (A a l * B l' b) := by
        simp only [Scheme.eval]
        exact Finset.sum_congr rfl fun r _ => per_r r
    _ = ∑ l' : Fin k, ∑ b : Fin n, ∑ a : Fin m, ∑ l : Fin k, ∑ r : Fin R,
          ((S.U r a l : ℚ) * (S.V r l' b : ℚ) * (S.W r i j : ℚ)) * (A a l * B l' b) :=
        sum_swap5 (fun r l' b a l =>
          ((S.U r a l : ℚ) * (S.V r l' b : ℚ) * (S.W r i j : ℚ)) * (A a l * B l' b))
    _ = ∑ l' : Fin k, ∑ b : Fin n, ∑ a : Fin m, ∑ l : Fin k,
          (if l = l' ∧ a = i ∧ b = j then (1 : ℚ) else 0) * (A a l * B l' b) := by
        refine Finset.sum_congr rfl ?_; intro l' _
        refine Finset.sum_congr rfl ?_; intro b _
        refine Finset.sum_congr rfl ?_; intro a _
        refine Finset.sum_congr rfl ?_; intro l _
        rw [← Finset.sum_mul, hc]
    _ = (A * B) i j := by
        rw [Matrix.mul_apply]
        simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

end GCY.FMM

#print axioms GCY.FMM.Scheme.eval_eq_mul
