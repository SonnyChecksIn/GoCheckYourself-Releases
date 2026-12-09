import CoefficientTransport
import CubeElliptic

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness ZeroModeAttempt SmoothingTargetsAttempt

theorem cubeTransform_bound_of_triple_bound {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriods f) (C : ℝ)
    (hC : ∀ y ∈ cube, ‖tripleElliptic f (toSpace y)‖ ≤ C) (k : Frequency) :
    ‖cubeTransform f k‖ ≤
      C*(ForcedBreakdown.integerDecay (k 0)*ForcedBreakdown.integerDecay (k 1)*ForcedBreakdown.integerDecay (k 2)) := by
  have hb := cubeTransform_norm_le C hC k
  rw [cubeTransform_tripleElliptic hf hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1+(k 0:ℝ)^2)*(1+(k 1:ℝ)^2)*(1+(k 2:ℝ)^2))] at hb
  have hd := (le_div_iff₀ (by positivity :
    0 < (1+(k 0:ℝ)^2)*(1+(k 1:ℝ)^2)*(1+(k 2:ℝ)^2))).mpr (by
      simpa only [mul_comm] using hb)
  calc
    _ ≤ C/((1+(k 0:ℝ)^2)*(1+(k 1:ℝ)^2)*(1+(k 2:ℝ)^2)) := hd
    _ = _ := by simp only [ForcedBreakdown.integerDecay,one_div,div_eq_mul_inv,mul_inv_rev]; ring

theorem cubeTransform_product_decay {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriods f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Frequency, ‖cubeTransform f k‖ ≤
      C*(ForcedBreakdown.integerDecay (k 0)*ForcedBreakdown.integerDecay (k 1)*ForcedBreakdown.integerDecay (k 2)) := by
  have hc : ContinuousOn (fun y : Coords => tripleElliptic f (toSpace y)) cube :=
    ((tripleElliptic_smooth hf).continuous.comp toSpace.continuous).continuousOn
  obtain ⟨C,hC⟩ := (show IsCompact cube from isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  exact cubeTransform_bound_of_triple_bound hf hp _ (fun y hy => (hC y hy).trans (le_max_left _ _))

theorem cubeTransform_norm_summable {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriods f) :
    Summable (fun k => ‖cubeTransform f k‖) := by
  obtain ⟨C,hC,hb⟩ := cubeTransform_product_decay hf hp
  exact ForcedBreakdown.summable_of_product_decay C (fun k => norm_nonneg _) hb

theorem actual_cubeCoeff_norm_summable {v : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v) (j : Fin 3) :
    Summable (fun k => ‖cubeCoeff v j k‖) := by
  have hc : ContDiff ℝ ∞ (fun x => (v x j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (component_contDiff hv j)
  have hpc : UnitPeriods (fun x => (v x j : ℂ)) := by
    intro x i
    exact congrArg (fun y : Space => (y j : ℂ)) (hp x i)
  have hs := cubeTransform_norm_summable hc hpc
  simpa only [cubeTransform_eq_cubeCoeff] using hs

#print axioms cubeTransform_bound_of_triple_bound
#print axioms cubeTransform_product_decay
#print axioms cubeTransform_norm_summable
#print axioms actual_cubeCoeff_norm_summable
end ForcedBreakdownCube
