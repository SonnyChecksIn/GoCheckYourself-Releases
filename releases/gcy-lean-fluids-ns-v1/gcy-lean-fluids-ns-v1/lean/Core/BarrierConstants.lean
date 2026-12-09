import ScalarBarriers
import Mathlib.Analysis.Real.Pi.Bounds

                                                                                          
noncomputable section
namespace JustExploringBarriers

theorem small_start_physical_numeric {nu b eps H : ℝ} (hnu : 0 < nu)
    (hb : 0 ≤ b) (he : 0 ≤ eps) (hH : 0 ≤ H) (hsmall : eps < nu*Real.pi^2/3) :
    let gamma := (nu*Real.pi^2/3-eps)/2
    let W := smallSpeed b eps H gamma
    Real.exp (20*b/W)*(eps+H/W) < eps+gamma := by
  dsimp only
  exact small_start_numeric hb he hH (by linarith)

theorem conditional_reduction_physical_numeric {nu b I H : ℝ} (hnu : 0 < nu)
    (hb : 0 ≤ b) (hH : 0 ≤ H) :
    let W := reductionSpeed b I H (nu*Real.pi^2)
    Real.exp (20*I+20*b/W)*H/W ≤ 2*Real.exp (20*I)*H/W ∧
      2*Real.exp (20*I)*H/W < nu*Real.pi^2/12 := by
  have hc : 0 < nu*Real.pi^2 := mul_pos hnu (sq_pos_of_pos Real.pi_pos)
  exact reduction_numeric hb hH hc

theorem halved_speed_constant_fails : ¬ (2 : ℝ)/(1+12) < 1/12 := by
  norm_num

end JustExploringBarriers
#print axioms JustExploringBarriers.small_start_physical_numeric
#print axioms JustExploringBarriers.conditional_reduction_physical_numeric
#print axioms JustExploringBarriers.halved_speed_constant_fails
