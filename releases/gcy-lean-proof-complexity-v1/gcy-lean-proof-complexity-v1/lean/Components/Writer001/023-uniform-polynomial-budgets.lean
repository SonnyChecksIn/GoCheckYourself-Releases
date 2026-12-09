import Mathlib.Algebra.Polynomial.Eval.Defs
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
namespace UniformBudgets
theorem existential_polynomial_equivalence {I : Type*} (P : I → Type*)
    (size kappa : (i : I) → P i → ℕ) (N mu nu : I → ℕ)
    (hreuse : ∀ i q, nu i ≤ size i q + kappa i q)
    (hclean : ∀ i, ∃ q, size i q = nu i ∧ kappa i q = 0) :
    (∃ p0 p1 : Polynomial ℕ, ∀ i, ∃ q,
      size i q ≤ mu i + p0.eval (N i) ∧ kappa i q ≤ p1.eval (N i)) ↔
    (∃ p : Polynomial ℕ, ∀ i, nu i ≤ mu i + p.eval (N i)) := by
  constructor
  · rintro ⟨p0,p1,h⟩
    refine ⟨p0+p1,?_⟩
    intro i
    obtain ⟨q,hs,hk⟩ := h i
    have hr := hreuse i q
    simp only [Polynomial.eval_add]
    omega
  · rintro ⟨p,h⟩
    refine ⟨p,0,?_⟩
    intro i
    obtain ⟨q,hs,hk⟩ := hclean i
    refine ⟨q,?_,?_⟩
    · simpa [hs] using h i
    · simp [hk]

#print axioms UniformBudgets.existential_polynomial_equivalence
end UniformBudgets
