import P02Proof

/- Sonny. Exact characteristic classification of the fixed P02 set. -/
namespace P02
open scoped BigOperators Matrix

def witness2 : Fin 10 → ℤ := ![0,1,0,1,0,0,0,0,0,0]
def witness3 : Fin 10 → ℤ := ![0,2,0,0,0,0,1,0,0,0]
def witness5 : Fin 10 → ℤ := ![0,0,0,1,0,1,0,0,0,0]
def witness7 : Fin 10 → ℤ := ![3,0,0,0,0,0,2,0,1,0]
def witness11 : Fin 10 → ℤ := ![1,0,1,4,0,0,0,1,0,0]

theorem bad2 {K : Type*} [Field K] [CharP K 2] : ¬ Hits K := by
  apply bad_of_integer_witness 2 witness2
    (sparse_of_support witness2 4 {1,3} (by decide) (by decide +kernel)) 1 rfl
  decide +kernel

theorem bad3 {K : Type*} [Field K] [CharP K 3] : ¬ Hits K := by
  apply bad_of_integer_witness 3 witness3
    (sparse_of_support witness3 4 {1,6} (by decide) (by decide +kernel)) 6 rfl
  decide +kernel

theorem bad5 {K : Type*} [Field K] [CharP K 5] : ¬ Hits K := by
  apply bad_of_integer_witness 5 witness5
    (sparse_of_support witness5 4 {3,5} (by decide) (by decide +kernel)) 3 rfl
  decide +kernel

theorem bad7 {K : Type*} [Field K] [CharP K 7] : ¬ Hits K := by
  apply bad_of_integer_witness 7 witness7
    (sparse_of_support witness7 4 {0,6,8} (by decide) (by decide +kernel)) 8 rfl
  decide +kernel

theorem bad11 {K : Type*} [Field K] [CharP K 11] : ¬ Hits K := by
  apply bad_of_integer_witness 11 witness11
    (sparse_of_support witness11 4 {0,2,3,7} (by decide) (by decide +kernel)) 0 rfl
  decide +kernel

theorem scale_nonzero {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (h : p = 0 ∨ 13 ≤ p) : (scale : K) ≠ 0 := by
  have small : ∀ q : ℕ, 0 < q → q < 13 → (q : K) ≠ 0 := by
    intro q hq hql heq
    have hd := (CharP.cast_eq_zero_iff K p q).mp heq
    rcases h with rfl | hp
    · have hzero : q = 0 := by simpa using hd
      omega
    · have := Nat.le_of_dvd hq hd
      omega
  have h2 : (2 : K) ≠ 0 := small 2 (by decide) (by decide)
  have h3 : (3 : K) ≠ 0 := small 3 (by decide) (by decide)
  have h5 : (5 : K) ≠ 0 := small 5 (by decide) (by decide)
  have h7 : (7 : K) ≠ 0 := small 7 (by decide) (by decide)
  have h11 : (11 : K) ≠ 0 := small 11 (by decide) (by decide)
  have hf : (scale : K) = (2 : K)^5 * 3^2 * 5^6 * 7 * 11 := by norm_num [scale]
  rw [hf]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ h5)) h7) h11

theorem characteristic_classification {K : Type*} [Field K] (p : ℕ) [CharP K p] :
    Hits K ↔ p = 0 ∨ 13 ≤ p := by
  constructor
  · intro hh
    rcases CharP.char_is_prime_or_zero K p with hp | hp
    · by_contra h
      have hlt : p < 13 := by omega
      have finite_primes : ∀ n : Fin 13, Nat.Prime (n : ℕ) →
          (n : ℕ) = 2 ∨ (n : ℕ) = 3 ∨ (n : ℕ) = 5 ∨ (n : ℕ) = 7 ∨ (n : ℕ) = 11 := by
        decide +kernel
      have cases := finite_primes ⟨p, hlt⟩ hp
      rcases cases with rfl | rfl | rfl | rfl | rfl
      · exact bad2 hh
      · exact bad3 hh
      · exact bad5 hh
      · exact bad7 hh
      · exact bad11 hh
    · exact Or.inl hp
  · exact fun h => hits_of_scale_ne_zero (scale_nonzero p h)

theorem ring_characteristic_classification {K : Type*} [Field K] :
    Hits K ↔ ringChar K = 0 ∨ 13 ≤ ringChar K := characteristic_classification (ringChar K)

#print characteristic_classification
#print axioms characteristic_classification
#print axioms ring_characteristic_classification
#print axioms bad2
#print axioms bad3
#print axioms bad5
#print axioms bad7
#print axioms bad11
end P02
