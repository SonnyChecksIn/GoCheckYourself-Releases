import ProjectedEquation
import FiberNorm

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem component_norm_summable {G : Type*} (F : G → Fin 3 → ℂ)
    (hF : Summable (fun p => componentNorm (F p))) (j : Fin 3) :
    Summable (fun p => ‖F p j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => componentNorm_single_le (F p) j) hF

theorem componentNorm_tsum_le {G : Type*} (F : G → Fin 3 → ℂ)
    (hF : Summable (fun p => componentNorm (F p))) :
    componentNorm (fun j => ∑' p, F p j) ≤ ∑' p, componentNorm (F p) := by
  calc
    _ ≤ ∑ j : Fin 3, ∑' p, ‖F p j‖ :=
      Finset.sum_le_sum (fun j _ => norm_tsum_le_tsum_norm (component_norm_summable F hF j))
    _ = ∑' p, ∑ j : Fin 3, ‖F p j‖ := by
      rw [Summable.tsum_finsetSum (fun j _ => component_norm_summable F hF j)]
    _ = _ := rfl

theorem tensor_componentNorm_bound (k : Fin 3 → ℝ) (v w : Fin 3 → ℂ) (r : ℝ)
    (hkr : ∀ i, |k i| ≤ r) :
    componentNorm (fun j => fourierDot k v*w j) ≤ r*componentNorm v*componentNorm w := by
  have hw0 : 0 ≤ componentNorm w := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    _ = ‖fourierDot k v‖*componentNorm w := by
      simp only [componentNorm,norm_mul,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (fourierDot_norm_le k v r hkr) hw0

#print axioms component_norm_summable
#print axioms componentNorm_tsum_le
#print axioms tensor_componentNorm_bound
end ForcedBreakdown
