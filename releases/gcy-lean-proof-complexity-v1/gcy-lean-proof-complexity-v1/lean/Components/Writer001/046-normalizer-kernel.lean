import Mathlib.LinearAlgebra.Dual.Lemmas
/- Author: Sonny. -/
set_option autoImplicit false
namespace NormalizedKernel
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
theorem slice_nonempty (B : V →ₗ[K] W) (rho : V →ₗ[K] K) :
    (∃ v, B v=0 ∧ rho v=1) ↔ ∃ v, B v=0 ∧ rho v≠0 := by
  constructor
  · rintro ⟨v,hv,hr⟩
    exact ⟨v,hv,by rw [hr]; exact one_ne_zero⟩
  · rintro ⟨v,hv,hr⟩
    exact ⟨(rho v)⁻¹ • v,by simp [map_smul,hv],by simp [map_smul,hr]⟩
theorem slice_empty (B : V →ₗ[K] W) (rho : V →ₗ[K] K) :
    (¬ ∃ v, B v=0 ∧ rho v=1) ↔ ∀ v, B v=0 → rho v=0 := by
  rw [slice_nonempty]
  simp only [not_exists,not_and,not_not]
#print axioms NormalizedKernel.slice_nonempty
#print axioms NormalizedKernel.slice_empty
end NormalizedKernel
