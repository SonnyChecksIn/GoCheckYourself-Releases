import RepresentationFeasibility
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Sonny. Supporting Euclidean evolution theorem; concrete dissipation is a remaining obligation.
#check hasDerivAt_exp_smul_const'
set_option maxHeartbeats 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NormedSpace
namespace T2Stage1Evolution
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def evolution (B : E →L[ℝ] E) (x : E) (t : ℝ) : E := exp (t • B) x

theorem evolution_deriv (B : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (evolution B x) (B (evolution B x t)) t := by
  change HasDerivAt (fun u : ℝ => exp (u • B) x) (B (exp (t • B) x)) t
  simpa only [ContinuousLinearMap.mul_apply, map_zero, add_zero] using
    (hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t x)
#check evolution_deriv
#print axioms evolution_deriv

theorem evolution_zero (B : E →L[ℝ] E) (x : E) : evolution B x 0 = x := by
  simp only [evolution, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]
#check evolution_zero
#print axioms evolution_zero

theorem evolution_norm_sq_deriv (B : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => ‖evolution B x s‖ ^ 2)
      (2 * inner ℝ (evolution B x t) (B (evolution B x t))) t := by
  have h := (evolution_deriv B x t).inner ℝ (evolution_deriv B x t)
  have hin : inner ℝ (B (evolution B x t)) (evolution B x t) =
      inner ℝ (evolution B x t) (B (evolution B x t)) :=
    real_inner_comm _ _
  simpa only [real_inner_self_eq_norm_sq, hin, two_mul] using h
#check evolution_norm_sq_deriv
#print axioms evolution_norm_sq_deriv

theorem contractive_of_dissipative (B : E →L[ℝ] E)
    (hB : ∀ x : E, inner ℝ x (B x) ≤ 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖exp (t • B)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hanti : Antitone (fun s => ‖evolution B x s‖ ^ 2) := by
    apply antitone_of_deriv_nonpos
    · intro s
      exact (evolution_norm_sq_deriv B x s).differentiableAt
    · intro s
      rw [(evolution_norm_sq_deriv B x s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hB _)
  have hs := hanti ht
  dsimp only at hs
  rw [evolution_zero] at hs
  have hn : ‖evolution B x t‖ ≤ ‖x‖ := by
    nlinarith [norm_nonneg (evolution B x t), norm_nonneg x]
  simpa [evolution] using hn
#check contractive_of_dissipative
#print axioms contractive_of_dissipative

theorem euclidean_contractive_of_dissipative
    (B : T2Stage1Representation.E →L[ℝ] T2Stage1Representation.E)
    (hB : ∀ x, inner ℝ x (B x) ≤ 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖exp (t • B)‖ ≤ 1 := contractive_of_dissipative B hB t ht
#check euclidean_contractive_of_dissipative
#print axioms euclidean_contractive_of_dissipative
end T2Stage1Evolution
