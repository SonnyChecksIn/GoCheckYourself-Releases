import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic

noncomputable section
open Set Filter
open scoped Topology BigOperators NNReal ENNReal
namespace ReconstructionAttempt

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

                                                                          
                                                                         
                                                      
theorem analyticAt_tsum_of_entire_series
    (f : ι → E → F) (p : ι → FormalMultilinearSeries ℝ E F)
    (x : E) (r : ℝ≥0) (hr : 0 < r)
    (hp : ∀ i, HasFPowerSeriesOnBall (f i) (p i) x ⊤)
    (hmajor : Summable (fun z : ι × ℕ => ‖p z.1 z.2‖ * (r : ℝ)^z.2)) :
    AnalyticAt ℝ (fun y => ∑' i, f i y) x := by
  have hrR : 0 < (r : ℝ) := hr
  have hn : ∀ n, Summable (fun i => ‖p i n‖) := by
    intro n
    have h := (hmajor.prod_symm.prod_factor n).div_const ((r : ℝ)^n)
    simpa [Prod.swap,hrR.ne'] using h
  have hpn : ∀ n, Summable (fun i => p i n) := fun n => (hn n).of_norm
  let q : FormalMultilinearSeries ℝ E F := fun n => ∑' i, p i n
  have hqbound : ∀ n, ‖q n‖*(r : ℝ)^n ≤ ∑' i, ‖p i n‖*(r : ℝ)^n := by
    intro n
    calc
      ‖q n‖*(r : ℝ)^n ≤ (∑' i, ‖p i n‖)*(r : ℝ)^n :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hn n)) (by positivity)
      _ = _ := (tsum_mul_right).symm
  have hqs : Summable (fun n => ‖q n‖*(r : ℝ)^n) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hqbound hmajor.prod_symm.prod
  have hqr : (r : ℝ≥0∞) ≤ q.radius := q.le_radius_of_summable hqs
  have hq : HasFPowerSeriesOnBall (fun y => ∑' i, f i y) q x r := by
    refine ⟨hqr,by exact_mod_cast hr,?_⟩
    intro y hy
    have hyr' : ‖y‖ < (r : ℝ) := by simpa [Metric.eball_coe] using hy
    have hyr : ‖y‖ ≤ (r : ℝ) := hyr'.le
    have hvnorm : Summable (fun z : ι × ℕ => ‖p z.1 z.2 (fun _ => y)‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hmajor
      intro z
      calc
        ‖p z.1 z.2 (fun _ => y)‖ ≤ ‖p z.1 z.2‖ * ‖y‖^z.2 := by
          simpa using (p z.1 z.2).le_opNorm (fun _ => y)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hyr _) (norm_nonneg _)
    have hv : Summable (fun z : ι × ℕ => p z.1 z.2 (fun _ => y)) := hvnorm.of_norm
    have heval (n : ℕ) : q n (fun _ => y) = ∑' i, p i n (fun _ => y) := by
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F
        (fun _ => y)).map_tsum (hpn n)
    have hsum : Summable (fun n => q n (fun _ => y)) :=
      hv.prod_symm.prod.congr (fun n => (heval n).symm)
    have hvalue : (∑' n, q n (fun _ => y)) = ∑' i, f i (x+y) := by
      calc
        (∑' n, q n (fun _ => y)) = ∑' n, ∑' i, p i n (fun _ => y) := tsum_congr heval
        _ = ∑' i, ∑' n, p i n (fun _ => y) := hv.tsum_comm
        _ = ∑' i, f i (x+y) := by
          apply tsum_congr
          intro i
          exact ((hp i).hasSum (y := y) (by simp [Metric.mem_eball])).tsum_eq
    exact hvalue ▸ hsum.hasSum
  exact hq.analyticAt

#print axioms analyticAt_tsum_of_entire_series
end ReconstructionAttempt
