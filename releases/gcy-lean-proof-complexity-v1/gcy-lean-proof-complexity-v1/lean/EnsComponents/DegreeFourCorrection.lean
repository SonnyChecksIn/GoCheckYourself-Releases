-- Author: Sonny.
import BooleanCancellation
import Mathlib.Algebra.CharP.Two

/- The Protocol. Focused identities behind the written degree-four correction.
   Submodule multiplication premises model the external degree accounting.
   No ENS row enumeration, affine classification or block induction is assumed proved. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace ENSDegreeFourCorrection
open ENSBooleanCancellation

variable {I O : Type}

theorem complement_annihilates (g : O → ZMod 2) : (1+g)*g=0 := by
  rw [add_mul, one_mul, boolean_function_square]
  funext o
  exact CharTwo.add_self_eq_zero (g o)

theorem correction_factor_identity (g v w : O → ZMod 2) :
    (1+g)*(v*v+g*w)=(1+g)*v := by
  rw [mul_add, boolean_function_square, ← mul_assoc,
    complement_annihilates, zero_mul, add_zero]

theorem correction_sum_identity (s : Finset I) (b : I → ZMod 2)
    (g vi : I → O → ZMod 2) (gk : O → ZMod 2) :
    (1+gk)*(∑ i ∈ s, b i • (g i*(∑ j ∈ s, b j • g j)+gk*vi i)) =
      (1+gk)*(∑ j ∈ s, b j • g j) := by
  let v : O → ZMod 2 := ∑ j ∈ s, b j • g j
  let w : O → ZMod 2 := ∑ j ∈ s, b j • vi j
  have term (i : I) : b i • (g i*v+gk*vi i) =
      (b i • g i)*v+gk*(b i • vi i) := by
    simp only [smul_add, smul_mul_assoc, mul_smul_comm]
  have hs : (∑ i ∈ s, b i • (g i*v+gk*vi i)) = v*v+gk*w := by
    simp_rw [term]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  change (1+gk)*(∑ i ∈ s, b i • (g i*v+gk*vi i)) = (1+gk)*v
  rw [hs, correction_factor_identity]

theorem correction_mem (s : Finset I) (b : I → ZMod 2)
    (g vi : I → O → ZMod 2) (gk : O → ZMod 2)
    (S2 S3 : Submodule (ZMod 2) (O → ZMod 2))
    (pairs : ∀ i ∈ s, g i*(∑ j ∈ s, b j • g j)+gk*vi i ∈ S2)
    (raise : ∀ p ∈ S2, (1+gk)*p ∈ S3) :
    (1+gk)*(∑ j ∈ s, b j • g j) ∈ S3 := by
  rw [← correction_sum_identity s b g vi gk]
  apply raise
  apply S2.sum_mem
  intro i hi
  exact S2.smul_mem (b i) (pairs i hi)

theorem weighted_combination_mem (s : Finset I) (a g : I → O → ZMod 2)
    (S3 S4 : Submodule (ZMod 2) (O → ZMod 2))
    (products : ∀ j ∈ s, g j*(∑ i ∈ s, a i*g i) ∈ S3)
    (raise : ∀ j ∈ s, ∀ p ∈ S3, a j*p ∈ S4) :
    (∑ i ∈ s, a i*g i) ∈ S4 := by
  let u : O → ZMod 2 := ∑ i ∈ s, a i*g i
  have hs : (∑ j ∈ s, a j*(g j*u)) ∈ S4 := by
    apply S4.sum_mem
    intro j hj
    exact raise j hj _ (products j hj)
  have hsum : (∑ j ∈ s, a j*(g j*u)) = u*u := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
  rw [hsum, boolean_function_square] at hs
  exact hs

#print axioms complement_annihilates
#print axioms correction_factor_identity
#print axioms correction_sum_identity
#print axioms correction_mem
#print axioms weighted_combination_mem
end ENSDegreeFourCorrection
