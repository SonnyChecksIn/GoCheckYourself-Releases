import ConversionStructure
import Mathlib.Algebra.MvPolynomial.Eval

/- Author: Sonny. Ordinary polynomial substitution and Nullstellensatz identity transport. -/
set_option autoImplicit false
namespace RungFour
open MvPolynomial

variable {V W K : Type} [CommSemiring K]

theorem polynomial_substitution_degree (σ : V → MvPolynomial W K) (δ : Nat)
    (hσ : ∀ v, (σ v).totalDegree ≤ δ) (p : MvPolynomial V K) :
    (eval₂Hom C σ p).totalDegree ≤ δ * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂Hom_monomial]
  calc
    (C (p.coeff m) * m.prod (fun v e => σ v ^ e)).totalDegree ≤
        (C (p.coeff m) : MvPolynomial W K).totalDegree +
        (m.prod (fun v e => σ v ^ e)).totalDegree := totalDegree_mul _ _
    _ = (m.prod (fun v e => σ v ^ e)).totalDegree := by simp
    _ ≤ ∑ v ∈ m.support, (σ v ^ m v).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ m.support, m v * δ := by
      apply Finset.sum_le_sum
      intro v hv
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m v) (hσ v))
    _ = δ * m.sum (fun _ e => e) := by simp [Finsupp.sum, Finset.mul_sum, mul_comm]
    _ ≤ δ * p.totalDegree := Nat.mul_le_mul_left δ (le_totalDegree hm)

/-- Degree-one restrictions/renamings do not increase actual polynomial total degree. -/
theorem polynomial_restriction_degree (σ : V → MvPolynomial W K)
    (hσ : ∀ v, (σ v).totalDegree ≤ 1) (p : MvPolynomial V K) :
    (eval₂Hom C σ p).totalDegree ≤ p.totalDegree := by
  simpa using polynomial_substitution_degree σ 1 hσ p

/-- Maps an NS identity, retaining a bound for every source-times-multiplier product. -/
theorem ns_identity_transport {I : Type} (s : Finset I)
    (a f : I → MvPolynomial V K)
    (σ : V → MvPolynomial W K) (δ D : Nat)
    (hσ : ∀ v, (σ v).totalDegree ≤ δ)
    (identity : ∑ i ∈ s, a i * f i = 1)
    (degree : ∀ i ∈ s, (a i * f i).totalDegree ≤ D) :
    (∑ i ∈ s, eval₂Hom C σ (a i) * eval₂Hom C σ (f i) = 1) ∧
    (∀ i ∈ s, (eval₂Hom C σ (a i) * eval₂Hom C σ (f i)).totalDegree ≤ δ * D) := by
  constructor
  · have h := congrArg (eval₂Hom (C : K →+* MvPolynomial W K) σ) identity
    simpa only [map_sum, map_mul, map_one] using h
  · intro i hi
    rw [← map_mul]
    exact (polynomial_substitution_degree σ δ hσ (a i * f i)).trans
      (Nat.mul_le_mul_left δ (degree i hi))

#print axioms polynomial_substitution_degree
#print axioms polynomial_restriction_degree
#print axioms ns_identity_transport
end RungFour
