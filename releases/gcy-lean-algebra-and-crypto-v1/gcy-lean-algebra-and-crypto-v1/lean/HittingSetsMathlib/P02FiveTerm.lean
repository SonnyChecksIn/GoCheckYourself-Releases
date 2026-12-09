import P02Classification

/- Sonny. The unchanged construction has an exact five-term obstruction. -/
namespace P02
open scoped BigOperators

def witnessFive : Fin 10 → ℤ := ![0,5,-10,1,-4,4,0,0,0,0]

theorem five_term_obstruction {K : Type*} [Field K] :
    ∃ a : Fin 10 → K, sparse a 5 ∧ a ≠ 0 ∧
      ∀ r : Fin 5, value a ((points r).1 : K) ((points r).2 : K) = 0 := by
  refine ⟨fun j => (witnessFive j : K),
    sparse_cast witnessFive 5 (sparse_of_support witnessFive 5 {1,2,3,4,5}
      (by decide) (by decide +kernel)), ?_, ?_⟩
  · intro h
    have h1 := congrFun h (3 : Fin 10)
    norm_num [witnessFive] at h1
  · intro r
    rw [value_cast]
    have h : ∀ r : Fin 5, (∑ j, witnessFive j * entry r j : ℤ) = 0 := by decide +kernel
    rw [h r]
    simp

theorem five_term_factorization {K : Type*} [CommRing K] (x y : K) :
    value (fun j => (witnessFive j : K)) x y = (y - 2*x)*(y - 2*x + 5) := by
  simp [value, witnessFive, monomials, Fin.sum_univ_succ]
  ring

#print axioms five_term_obstruction
#print axioms five_term_factorization
#print axioms monomials_injective
#print axioms monomial_domain
end P02
