import Mathlib.LinearAlgebra.Dual.Lemmas

/- Author: Sonny. -/
set_option autoImplicit false
namespace WholeRepair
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

theorem extinction_separator {ι κ : Type*} [FiniteDimensional K V]
    (B : ι → V →ₗ[K] K) (C : κ → V →ₗ[K] K) (ρ : V →ₗ[K] K) :
    (¬ ∃ v, (∀ i, B i v = 0) ∧ (∀ j, C j v = 0) ∧ ρ v = 1) ↔
    ρ ∈ Submodule.span K (Set.range (Sum.elim B C)) := by
  have heq : (∃ v, (∀ i, B i v = 0) ∧ (∀ j, C j v = 0) ∧ ρ v = 1) ↔
      (∃ v, (∀ i, Sum.elim B C i v = 0) ∧ ρ v = 1) := by
    constructor
    · rintro ⟨v,hB,hC,hρ⟩
      refine ⟨v,?_,hρ⟩
      intro i
      cases i with
      | inl i => exact hB i
      | inr j => exact hC j
    · rintro ⟨v,h,hρ⟩
      exact ⟨v,fun i => h (.inl i),fun j => h (.inr j),hρ⟩
  rw [heq]
  exact normalized_empty_iff_span (Sum.elim B C) ρ

#print axioms WholeRepair.repair_iff
#print axioms WholeRepair.normalized_empty_iff_span
#print axioms WholeRepair.extinction_separator
end WholeRepair
