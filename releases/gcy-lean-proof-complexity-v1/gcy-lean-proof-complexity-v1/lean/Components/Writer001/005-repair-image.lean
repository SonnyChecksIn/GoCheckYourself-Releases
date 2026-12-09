import Mathlib.LinearAlgebra.Dual.Lemmas

/- Author: Sonny. -/
set_option autoImplicit false
namespace RepairImage
variable {K V W Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

theorem repair_iff (B : V →ₗ[K] W) (C : V →ₗ[K] Z)
    (ρ : V →ₗ[K] K) (w0 : V) (hB : B w0 = 0) (hρ : ρ w0 = 1) :
    (∃ w, B w = 0 ∧ ρ w = 1 ∧ C w = 0) ↔
    -(C w0) ∈ (LinearMap.ker B ⊓ LinearMap.ker ρ).map C := by
  constructor
  · rintro ⟨w, hwB, hwρ, hwC⟩
    refine ⟨w-w0, ?_, ?_⟩
    · constructor <;> change _ = 0 <;> simp [map_sub, hwB, hwρ, hB, hρ]
    · simp [map_sub, hwC]
  · rintro ⟨u, hu, hCu⟩
    have huB : B u = 0 := hu.1
    have huρ : ρ u = 0 := hu.2
    refine ⟨w0+u, ?_, ?_, ?_⟩
    · simp [map_add,hB,huB]
    · simp [map_add,hρ,huρ]
    · simp [map_add,hCu]


#print axioms RepairImage.repair_iff
end RepairImage
