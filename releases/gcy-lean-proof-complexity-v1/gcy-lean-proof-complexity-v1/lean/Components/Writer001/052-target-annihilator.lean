import Mathlib.LinearAlgebra.Dual.Lemmas
/- Author: Sonny. -/
set_option autoImplicit false
namespace TargetAlternative
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem target_outside (U : Submodule K V) (t : V) :
    t∉U ↔ ∃ f : V →ₗ[K] K, f t=1 ∧ ∀ u∈U, f u=0 := by
  constructor
  · intro ht
    obtain ⟨f,hft,hU⟩ := U.exists_dual_map_eq_bot_of_notMem ht inferInstance
    refine ⟨(f t)⁻¹ • f,?_,?_⟩
    · simp [hft]
    · intro u hu
      have hz : f u=0 := by
        have hm : f u∈U.map f := ⟨u,hu,rfl⟩
        rw [hU] at hm
        exact hm
      simp [hz]
  · rintro ⟨f,ht,hU⟩ hu
    exact zero_ne_one ((hU t hu).symm.trans ht)
theorem target_inside (U : Submodule K V) (t : V) :
    t∈U ↔ ¬ ∃ f : V →ₗ[K] K, f t=1 ∧ ∀ u∈U, f u=0 := by
  classical
  rw [← target_outside]
  exact not_not.symm
#print axioms TargetAlternative.target_outside
#print axioms TargetAlternative.target_inside
end TargetAlternative
