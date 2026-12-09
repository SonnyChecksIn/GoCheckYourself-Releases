import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin

/- Sonny. The original points and ordered cubic monomials. -/
namespace P02
open scoped BigOperators Matrix

def points : Fin 5 → ℕ × ℕ := ![(1,2), (2,4), (3,1), (4,3), (5,5)]
def monomials : Fin 10 → ℕ × ℕ :=
  ![(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), (0,3), (1,2), (2,1), (3,0)]

def entry (r : Fin 5) (j : Fin 10) : ℤ :=
  (points r).1 ^ (monomials j).1 * (points r).2 ^ (monomials j).2

abbrev Support := Fin 4 → Fin 10
def block (s : Support) : Matrix (Fin 5) (Fin 4) ℤ := fun r j => entry r (s j)
def scale : ℤ := 346500000

structure Certificate where
  support : Support
  inverse : Matrix (Fin 4) (Fin 5) ℤ

def certValid (c : Certificate) : Prop := c.inverse * block c.support = scale • (1 : Matrix (Fin 4) (Fin 4) ℤ)

def value {K : Type*} [CommRing K] (a : Fin 10 → K) (x y : K) : K :=
  ∑ j, a j * x ^ (monomials j).1 * y ^ (monomials j).2

noncomputable def sparse {K : Type*} [Zero K] (a : Fin 10 → K) (n : ℕ) : Prop := by
  classical
  exact (Finset.univ.filter fun j => a j ≠ 0).card ≤ n

def Hits (K : Type*) [Field K] : Prop :=
  ∀ a : Fin 10 → K, sparse a 4 →
    (∀ r : Fin 5, value a ((points r).1 : K) ((points r).2 : K) = 0) → a = 0

theorem entry_cast {K : Type*} [CommRing K] (r : Fin 5) (j : Fin 10) :
    (entry r j : K) = ((points r).1 : K) ^ (monomials j).1 *
      ((points r).2 : K) ^ (monomials j).2 := by simp [entry]

theorem monomials_injective : Function.Injective monomials := by decide +kernel
theorem monomial_domain : ∀ a b : ℕ, a+b ≤ 3 ↔ ∃ j : Fin 10, monomials j = (a,b) := by
  intro a b
  constructor
  · intro h
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> norm_num [monomials, Fin.exists_fin_succ] at *
  · rintro ⟨j, hj⟩
    have h : (monomials j).1 + (monomials j).2 ≤ 3 := by fin_cases j <;> decide
    simpa [hj] using h
end P02
