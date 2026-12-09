import FiberNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace ForcedBreakdown

theorem weighted_duhamel_sum {G X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (w : G → ℝ) (hw : ∀ k, 0 ≤ w k)
    (c a : G → E) (F : G → X → E) (H : X → ℝ) (A : ℝ)
    (hF : ∀ k, Integrable (F k) μ) (hH : Integrable H μ)
    (hd : ∀ k, c k = a k+∫ s, F k s ∂μ)
    (hA : Summable (fun k => w k*‖a k‖)) (hAb : (∑' k, w k*‖a k‖) ≤ A)
    (hb : ∀ S : Finset G, ∀ᵐ s ∂μ, (∑ k ∈ S, w k*‖F k s‖) ≤ H s) :
    Summable (fun k => w k*‖c k‖) ∧
      (∑' k, w k*‖c k‖) ≤ A+∫ s, H s ∂μ := by
  classical
  have hInt (k : G) : Integrable (fun s => w k*‖F k s‖) μ := (hF k).norm.const_mul (w k)
  have hp (k : G) : w k*‖c k‖ ≤ w k*‖a k‖+∫ s, w k*‖F k s‖ ∂μ := by
    rw [hd k,integral_const_mul]
    calc
      _ ≤ w k*(‖a k‖+‖∫ s, F k s ∂μ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw k)
      _ ≤ w k*(‖a k‖+∫ s, ‖F k s‖ ∂μ) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_integral_le_integral_norm _)) (hw k)
      _ = _ := by ring
  have hpartial (S : Finset G) : (∑ k ∈ S, w k*‖c k‖) ≤ A+∫ s, H s ∂μ := by
    calc
      _ ≤ ∑ k ∈ S, (w k*‖a k‖+∫ s, w k*‖F k s‖ ∂μ) := Finset.sum_le_sum (fun k _ => hp k)
      _ = (∑ k ∈ S, w k*‖a k‖)+∫ s, (∑ k ∈ S, w k*‖F k s‖) ∂μ := by
        rw [Finset.sum_add_distrib,integral_finsetSum S (fun k _ => hInt k)]
      _ ≤ A+∫ s, H s ∂μ := by
        apply add_le_add
        · exact (Summable.sum_le_tsum S (fun k _ => mul_nonneg (hw k) (norm_nonneg _)) hA).trans hAb
        · exact integral_mono_ae (integrable_finset_sum S (fun k _ => hInt k)) hH (hb S)
  have hnonneg : 0 ≤ (fun k => w k*‖c k‖) := fun k => mul_nonneg (hw k) (norm_nonneg _)
  exact ⟨summable_of_sum_le hnonneg hpartial,Real.tsum_le_of_sum_le hnonneg hpartial⟩

#print axioms weighted_duhamel_sum
end ForcedBreakdown
