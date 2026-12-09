import P03OutcomeClassification
import P03Rational
import P03Exclusion

/- Sonny. Exact minima over arbitrary fields of the three target characteristics. -/
namespace P03

def AdmissibleSize (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∃ points : Fin n → Point, InGrid points ∧ Hits points K

theorem exact_minimum_char0 {K : Type*} [Field K] [CharP K 0] :
    IsLeast {n : ℕ | AdmissibleSize K n} 5 := by
  constructor
  · exact ⟨rationalPoints, rational_in_grid, five_point_char0⟩
  · rintro n ⟨points, _, hh⟩
    exact hits_minimum_five points hh

theorem exact_minimum_modular {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 17 ∨ p = 19) : IsLeast {n : ℕ | AdmissibleSize K n} 6 := by
  constructor
  · exact ⟨extended (1,1), common_six_in_grid,
      common_six_point_construction p (Or.inr hp)⟩
  · rintro n ⟨points, hg, hh⟩
    exact Exclusion.minimum_six p hp points hg hh

theorem exact_minimum_char17 {K : Type*} [Field K] [CharP K 17] :
    IsLeast {n : ℕ | AdmissibleSize K n} 6 := exact_minimum_modular 17 (by omega)

theorem exact_minimum_char19 {K : Type*} [Field K] [CharP K 19] :
    IsLeast {n : ℕ | AdmissibleSize K n} 6 := exact_minimum_modular 19 (by omega)

theorem exact_minimum_targets {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : p = 0 ∨ p = 17 ∨ p = 19) :
    IsLeast {n : ℕ | AdmissibleSize K n} (if p = 0 then 5 else 6) := by
  rcases hp with rfl | rfl | rfl
  · simpa using (exact_minimum_char0 (K := K))
  · simpa using (exact_minimum_char17 (K := K))
  · simpa using (exact_minimum_char19 (K := K))

#print exact_minimum_targets
#print axioms exact_minimum_char0
#print axioms exact_minimum_char17
#print axioms exact_minimum_char19
#print axioms exact_minimum_targets
end P03
