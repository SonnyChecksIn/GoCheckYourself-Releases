import BridgeProof.Bridge
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Finitely many receiver walks suffice


In dimension `d`, the walk space spanned by all powers `Aᵏ w` equals the span of the initial `d`
powers `w, A w, …, A^(d-1) w` (Cayley–Hamilton). This is the form used in the finite C2 tables
(`d = 16`).
-/

open Polynomial

namespace BridgeProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem walkSpace_eq_first_powers (A : E →L[ℂ] E) (w : E) :
    walkSpace A w =
      Submodule.span ℂ (Set.range fun k : Fin (Module.finrank ℂ E) => (A ^ (k : ℕ)) w) := by
  set d := Module.finrank ℂ E
  apply le_antisymm
  · unfold walkSpace
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    set f : E →ₗ[ℂ] E := (A : E →ₗ[ℂ] E) with hf
    have hm : f.charpoly.Monic := LinearMap.charpoly_monic f
    have hdeg : f.charpoly.natDegree = d := LinearMap.charpoly_natDegree f
    set r := (X ^ k : ℂ[X]) %ₘ f.charpoly with hr
    have hsplit := modByMonic_add_div (X ^ k : ℂ[X]) f.charpoly
    have hcoe : ∀ n : ℕ, ∀ x : E, (f ^ n) x = (A ^ n) x := by
      intro n x
      rw [hf, ← ContinuousLinearMap.toLinearMap_pow]
      rfl
    have hpow : (A ^ k) w = (aeval f r) w := by
      have h1 : aeval f (X ^ k : ℂ[X]) = aeval f r := by
        rw [← hsplit, map_add, map_mul, LinearMap.aeval_self_charpoly, zero_mul, add_zero]
      have h2 : aeval f (X ^ k : ℂ[X]) = f ^ k := by simp
      rw [← h1, h2, hcoe]
    show (A ^ k) w ∈ _
    rw [hpow]
    by_cases hr0 : r = 0
    · rw [hr0, map_zero]; exact Submodule.zero_mem _
    have hlt : r.natDegree < d := by
      rw [← hdeg]
      exact natDegree_lt_natDegree hr0 (degree_modByMonic_lt _ hm)
    rw [as_sum_range' r d hlt, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, hcoe]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨k, rfl⟩

end BridgeProof
