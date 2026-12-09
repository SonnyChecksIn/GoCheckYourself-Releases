import PolynomialTransport

/- Author: Sonny. Rewriting all substituted generators requires explicit charged ideal identities. -/
set_option autoImplicit false
namespace RungFour
open MvPolynomial

variable {V K I J : Type} [CommSemiring K]

/-- Every target source-times-multiplier term is required to satisfy the degree budget. -/
theorem generator_repair_transport (s : Finset I) (t : Finset J)
    (a q : I → MvPolynomial V K) (f : J → MvPolynomial V K)
    (b : I → J → MvPolynomial V K) (D : Nat)
    (identity : ∑ i ∈ s, a i * q i = 1)
    (repair : ∀ i ∈ s, q i = ∑ j ∈ t, b i j * f j)
    (budget : ∀ i ∈ s, ∀ j ∈ t, (a i * b i j * f j).totalDegree ≤ D) :
    (∑ j ∈ t, (∑ i ∈ s, a i * b i j) * f j = 1) ∧
    (∀ j ∈ t, ((∑ i ∈ s, a i * b i j) * f j).totalDegree ≤ D) := by
  classical
  constructor
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ i ∈ s, ∑ j ∈ t, a i * b i j * f j =
          ∑ i ∈ s, a i * (∑ j ∈ t, b i j * f j) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ i ∈ s, a i * q i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← repair i hi]
      _ = 1 := identity
  · intro j hj
    rw [Finset.sum_mul]
    apply totalDegree_finsetSum_le
    intro i hi
    exact budget i hi j hj

#print axioms generator_repair_transport
end RungFour
