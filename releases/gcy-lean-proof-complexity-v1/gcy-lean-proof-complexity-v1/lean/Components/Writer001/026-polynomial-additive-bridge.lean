import Mathlib.Algebra.Polynomial.Eval.Defs
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
namespace PolynomialBridge
theorem additive_gap_equivalence {I : Type*} (N mu S eta : I → ℕ)
    (A B : Polynomial ℕ)
    (hS : ∀ i, S i ≤ eta i + A.eval (N i))
    (heta : ∀ i, eta i ≤ S i + B.eval (N i)) :
    (∃ p : Polynomial ℕ, ∀ i, S i ≤ mu i + p.eval (N i)) ↔
    (∃ q : Polynomial ℕ, ∀ i, eta i ≤ mu i + q.eval (N i)) := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p+B,?_⟩
    intro i
    have h1 := hp i
    have h2 := heta i
    simp only [Polynomial.eval_add]
    omega
  · rintro ⟨q,hq⟩
    refine ⟨q+A,?_⟩
    intro i
    have h1 := hq i
    have h2 := hS i
    simp only [Polynomial.eval_add]
    omega

#print axioms PolynomialBridge.additive_gap_equivalence
end PolynomialBridge
