import P02Defs

/- Sonny. Five-term cubic detection on a prescribed integer grid. -/
namespace P03
open scoped BigOperators Matrix

abbrev Point := ℕ × ℕ
abbrev monomials := P02.monomials
abbrev value := @P02.value
abbrev sparse := @P02.sparse

def entry (z : Point) (j : Fin 10) : ℤ := z.1 ^ (monomials j).1 * z.2 ^ (monomials j).2

def Hits {n : ℕ} (points : Fin n → Point) (K : Type*) [Field K] : Prop :=
  ∀ a : Fin 10 → K, sparse a 5 →
    (∀ r, value a ((points r).1 : K) ((points r).2 : K) = 0) → a = 0

def InGrid {n : ℕ} (points : Fin n → Point) : Prop := ∀ r, (points r).1 ≤ 5 ∧ (points r).2 ≤ 5

def baseline : Fin 10 → Point :=
  ![(0,0),(1,0),(2,0),(3,0),(0,1),(1,1),(2,1),(0,2),(1,2),(0,3)]

def extended (z : Point) : Fin 6 → Point :=
  ![(1,2),(2,4),(3,1),(4,3),(5,5),z]

def evalMatrix {n : ℕ} (points : Fin n → Point) : Matrix (Fin n) (Fin 10) ℤ :=
  fun r j => entry (points r) j

theorem entry_cast {K : Type*} [CommRing K] (z : Point) (j : Fin 10) :
    (entry z j : K) = (z.1 : K) ^ (monomials j).1 * (z.2 : K) ^ (monomials j).2 := by
  simp [entry]

theorem monomials_injective : Function.Injective monomials := P02.monomials_injective
theorem monomial_domain : ∀ a b : ℕ, a+b ≤ 3 ↔ ∃ j : Fin 10, monomials j = (a,b) :=
  P02.monomial_domain

theorem value_eq_mulVec {K : Type*} [Field K] {n : ℕ} (points : Fin n → Point)
    (a : Fin 10 → K) (r : Fin n) :
    value a ((points r).1 : K) ((points r).2 : K) =
      ((evalMatrix points).map (Int.castRingHom K)).mulVec a r := by
  simp [value, P02.value, evalMatrix, Matrix.mulVec, dotProduct, entry_cast, mul_assoc, mul_comm, mul_left_comm]
end P03
