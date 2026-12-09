import QuotientReconstruction
import SmoothingTargets

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ReconstructionAttempt
open ZeroModeAttempt SmoothingTargetsAttempt NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration

                                                                               
                                                                              
def CubeFourierRepresentation : Prop :=
  ∀ v : Space → Space, ContDiff ℝ ∞ v → UnitPeriods v → ∀ j : Fin 3,
    Summable (fun k => ‖cubeCoeff v j k‖) → ∀ x : Space,
      (v x j : ℂ) = ∑' k, cubeCoeff v j k*Complex.exp (characterLinear k x)

theorem cube_representation_implies_analytic_reconstruction
    (hRep : CubeFourierRepresentation) : FourierAnalyticReconstruction := by
  intro v hv hp hw
  obtain ⟨ρ,hρ,hb⟩ := hw
  intro x _
  have hj (j : Fin 3) : AnalyticAt ℝ (fun y => v y j) x := by
    have heq : (fun y => (v y j : ℂ)) =
        (fun y => ∑' k, cubeCoeff v j k*Complex.exp (characterLinear k y)) :=
      funext (hRep v hv hp j (weighted_implies_summable_norm _ hρ (hb j)))
    have ha := fourier_series_analytic _ hρ (hb j) x (mem_univ _)
    rw [← heq] at ha
    convert (Complex.reCLM.analyticAt _).comp ha using 1
    ext y
    simp
  have hpi := AnalyticAt.pi hj
  have h := (toSpace.toContinuousLinearMap.analyticAt _).comp hpi
  convert h using 1
  ext y j
  rfl

#print CubeFourierRepresentation
#print axioms cube_representation_implies_analytic_reconstruction
end ReconstructionAttempt
