import Mathlib.LinearAlgebra.Dual.Lemmas
/- Author: Sonny. -/
set_option autoImplicit false
namespace RowDuality
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem normalized_empty_iff_span {ι : Type*} [FiniteDimensional K V]
    (rows : ι → V →ₗ[K] K) (ρ : V →ₗ[K] K) :
    (¬ ∃ v, (∀ i, rows i v = 0) ∧ ρ v = 1) ↔
    ρ ∈ Submodule.span K (Set.range rows) := by
  constructor
  · intro hn
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    change ρ v = 0
    by_contra hne
    apply hn
    refine ⟨(ρ v)⁻¹ • v, ?_, ?_⟩
    · intro i
      have hz : rows i v = 0 := (iInf_le (fun i => LinearMap.ker (rows i)) i) hv
      simp [map_smul,hz]
    · simp [map_smul,hne]
  · intro hspan
    rintro ⟨v,hv,hnorm⟩
    have hz : ρ v = 0 := by
      clear hnorm
      induction hspan using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨i,rfl⟩ := hf
        exact hv i
      | zero => simp
      | add f g hf hg ihf ihg => simp [ihf,ihg]
      | smul a f hf ih => simp [ih]
    exact zero_ne_one (hz.symm.trans hnorm)


#print axioms RowDuality.normalized_empty_iff_span
end RowDuality
