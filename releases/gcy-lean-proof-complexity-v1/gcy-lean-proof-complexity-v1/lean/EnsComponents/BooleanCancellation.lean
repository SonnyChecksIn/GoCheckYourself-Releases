-- Author: Sonny.
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic

/- The Protocol. Exact Boolean-function cancellation mechanism.
   The product-membership hypotheses must come from a separate rowspace/degree audit. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace ENSBooleanCancellation

variable {I O : Type}

theorem boolean_function_square (u : O → ZMod 2) : u*u=u := by
  funext a
  change u a * u a = u a
  simpa only [pow_two] using ZMod.pow_card (u a)

theorem combination_mem_of_all_products
    (S : Submodule (ZMod 2) (O → ZMod 2)) (s : Finset I)
    (alpha : I → ZMod 2) (g : I → O → ZMod 2)
    (products : ∀ j ∈ s, g j * (∑ i ∈ s, alpha i • g i) ∈ S) :
    (∑ i ∈ s, alpha i • g i) ∈ S := by
  let u : O → ZMod 2 := ∑ i ∈ s, alpha i • g i
  have hs : (∑ j ∈ s, alpha j • (g j*u)) ∈ S := by
    apply S.sum_mem
    intro j hj
    exact S.smul_mem (alpha j) (products j hj)
  have hsum : (∑ j ∈ s, alpha j • (g j*u)) = u*u := by
    simp_rw [← smul_mul_assoc]
    rw [← Finset.sum_mul]
  rw [hsum, boolean_function_square] at hs
  exact hs

#print axioms boolean_function_square
#print axioms combination_mem_of_all_products
end ENSBooleanCancellation
