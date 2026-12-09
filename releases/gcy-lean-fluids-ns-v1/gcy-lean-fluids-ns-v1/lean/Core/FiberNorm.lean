import AllFrequencyHeat
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown

theorem weighted_fiber_norm {G E : Type*} [AddCommGroup G]
    [NormedAddCommGroup E] [CompleteSpace E]
    (w : G → ℝ) (hw : ∀ k, 0 < w k) (F : G × G → E)
    (hF : Summable (fun pq => w (pq.1+pq.2)*‖F pq‖)) :
    (∀ k, Summable (fun p => ‖F (p,k-p)‖)) ∧
    Summable (fun k => w k*‖∑' p, F (p,k-p)‖) ∧
    (∑' k, w k*‖∑' p, F (p,k-p)‖) ≤ ∑' pq, w (pq.1+pq.2)*‖F pq‖ := by
  have hre := hF.comp_injective (sumReindex (G := G)).symm.injective
  have hpair : Summable (fun kp : G × G => w kp.1*‖F (kp.2,kp.1-kp.2)‖) := by
    simpa [Function.comp_def, sumReindex] using hre
  have hnorm (k : G) : Summable (fun p => ‖F (p,k-p)‖) := by
    have hs := hpair.prod_factor k
    exact (summable_mul_left_iff (ne_of_gt (hw k))).mp hs
  have hupper : Summable (fun k => ∑' p, w k*‖F (p,k-p)‖) := hpair.prod
  have hle (k : G) : w k*‖∑' p, F (p,k-p)‖ ≤ ∑' p, w k*‖F (p,k-p)‖ := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hnorm k)) (hw k).le
  have hsum : Summable (fun k => w k*‖∑' p, F (p,k-p)‖) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k).le (norm_nonneg _)) hle hupper
  refine ⟨hnorm,hsum,?_⟩
  calc
    _ ≤ ∑' k, ∑' p, w k*‖F (p,k-p)‖ := hsum.tsum_le_tsum hle hupper
    _ = ∑' pq, w (pq.1+pq.2)*‖F pq‖ := by
      have h := convolution_sum_total (fun pq => w (pq.1+pq.2)*‖F pq‖) hF
      simpa using h

#print axioms weighted_fiber_norm
end ForcedBreakdown
