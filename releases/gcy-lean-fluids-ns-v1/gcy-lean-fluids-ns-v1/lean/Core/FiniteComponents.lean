import FourierProjection
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem finite_component_family_summable {G : Type*} (f : G → Fin 3 → ℝ)
    (h0 : ∀ k j, 0 ≤ f k j) (hf : Summable (fun k => ∑ j : Fin 3, f k j)) :
    Summable (fun p : G × Fin 3 => f p.1 p.2) := by
  apply (summable_prod_of_nonneg (fun p => h0 p.1 p.2)).mpr
  constructor
  · intro k; exact (hasSum_fintype (fun j => f k j)).summable
  · simpa only [tsum_fintype] using hf

theorem finite_component_family_total {G : Type*} (f : G → Fin 3 → ℝ)
    (h0 : ∀ k j, 0 ≤ f k j) (hf : Summable (fun k => ∑ j : Fin 3, f k j)) :
    (∑' p : G × Fin 3, f p.1 p.2) = ∑' k, ∑ j : Fin 3, f k j := by
  have hs := finite_component_family_summable f h0 hf
  rw [hs.tsum_prod]
  simp only [tsum_fintype]

theorem finite_component_sum_le {G : Type*} (f : G → Fin 3 → ℝ)
    (h0 : ∀ k j, 0 ≤ f k j) (hf : Summable (fun k => ∑ j : Fin 3, f k j)) (S : Finset (G × Fin 3)) :
    (∑ p ∈ S, f p.1 p.2) ≤ ∑' k, ∑ j : Fin 3, f k j := by
  rw [← finite_component_family_total f h0 hf]
  exact Summable.sum_le_tsum S (fun p _ => h0 p.1 p.2) (finite_component_family_summable f h0 hf)

theorem norm_component_family_summable {G : Type*} (c : G → Fin 3 → ℂ)
    (hc : Summable (fun k => componentNorm (c k))) :
    Summable (fun p : G × Fin 3 => ‖c p.1 p.2‖) :=
  finite_component_family_summable _ (fun k j => norm_nonneg _) hc

#print axioms finite_component_family_summable
#print axioms finite_component_family_total
#print axioms finite_component_sum_le
#print axioms norm_component_family_summable
end ForcedBreakdown
