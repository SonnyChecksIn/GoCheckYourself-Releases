import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
/- Author: Sonny. -/
set_option autoImplicit false
noncomputable section
namespace ObserverNormalizer
variable {K E W : Type*} [RCLike K] [NormedAddCommGroup E]
  [InnerProductSpace K E] [FiniteDimensional K E]

def history (H : Module.End K E) (c : E →ₗ[K] K) (n : ℕ) :
    E →ₗ[K] (Fin n → K) := LinearMap.pi (fun k => c.comp (H^k.val))
theorem history_kernel (H : Module.End K E) (c : E →ₗ[K] K) (n : ℕ) (v : E) :
    v∈LinearMap.ker (history H c n) ↔ ∀ k:Fin n, c ((H^k.val) v)=0 := by
  change (fun k:Fin n => c ((H^k.val) v))=0 ↔ _
  exact funext_iff

theorem normalized_source_iff_projection (D : Submodule K E) (psi : E) :
    (∃ v, v∈D ∧ inner K psi v=1) ↔ D.starProjection psi≠0 := by
  classical
  rw [ne_eq,Submodule.starProjection_apply_eq_zero_iff,Submodule.mem_orthogonal']
  constructor
  · rintro ⟨v,hv,hs⟩ hz
    exact one_ne_zero (hs.symm.trans (hz v hv))
  · intro hz
    have he : ∃ v, v∈D ∧ inner K psi v≠0 := by
      simpa only [not_forall,not_imp,exists_prop] using hz
    obtain ⟨v,hv,hne⟩ := he
    refine ⟨(inner K psi v)⁻¹ • v,D.smul_mem _ hv,?_⟩
    simp [inner_smul_right,hne]

theorem kernel_source_normalizer [AddCommGroup W] [Module K W] (O : E →ₗ[K] W)
    (psi : E) :
    (∃ v, O v=0 ∧ inner K psi v=1) ↔
      (LinearMap.ker O).starProjection psi≠0 := by
  exact normalized_source_iff_projection (LinearMap.ker O) psi

theorem source_annihilates_kernel [AddCommGroup W] [Module K W] (O : E →ₗ[K] W)
    (psi : E) :
    (LinearMap.ker O).starProjection psi=0 ↔ ∀ v, O v=0 → inner K psi v=0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff,Submodule.mem_orthogonal']
  rfl

#print axioms ObserverNormalizer.history_kernel
#print axioms ObserverNormalizer.normalized_source_iff_projection
#print axioms ObserverNormalizer.kernel_source_normalizer
#print axioms ObserverNormalizer.source_annihilates_kernel
end ObserverNormalizer
