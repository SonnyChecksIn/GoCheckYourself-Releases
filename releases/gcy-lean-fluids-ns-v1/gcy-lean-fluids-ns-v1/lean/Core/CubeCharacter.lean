import CoefficientTransport
import CubeTimeDerivative

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open ZeroModeAttempt SmoothingTargetsAttempt ReconstructionAttempt

theorem torus_unit_period (x : NavierStokes.ProblemStatement.Space) (i : Fin 3) :
    toTorus (x+coordinateVector i) = toTorus x := by
  funext j
  by_cases hji : j=i
  · subst j
    simp [toTorus,coordinateVector,PiLp.add_apply,UnitAddCircle]
  · simp [toTorus,coordinateVector,PiLp.add_apply,Pi.single_apply,hji]

theorem analysisCharacter_periodic (k : Frequency) : UnitPeriods (analysisCharacter k) := by
  intro x i
  change Complex.exp (characterLinear (-k) (x+coordinateVector i)) =
    Complex.exp (characterLinear (-k) x)
  rw [character_eq_mFourier,character_eq_mFourier,torus_unit_period]

theorem characterLinear_coordinate (k : Frequency) (i : Fin 3) :
    characterLinear (-k) (coordinateVector i) = ((-2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I := by
  rw [characterLinear_apply]
  have hi : ⟪wave (-k),coordinateVector i⟫_ℝ = -(k i : ℝ) := by
    change (∑ j, (coordinateVector i) j*((-k) j : ℝ)) = _
    simp [coordinateVector]
  rw [hi]
  push_cast
  ring

theorem analysisCharacter_partial (k : Frequency) (i : Fin 3)
    (x : NavierStokes.ProblemStatement.Space) :
    spatialPartial i (analysisCharacter k) x =
      analysisCharacter k x*(((-2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I) := by
  have hd := (Complex.hasStrictFDerivAt_exp_real (characterLinear (-k) x)).hasFDerivAt.comp x
    (characterLinear (-k)).hasFDerivAt
  change (fderiv ℝ (Complex.exp ∘ characterLinear (-k)) x) (coordinateVector i) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,smul_eq_mul,characterLinear_coordinate,analysisCharacter]

#print axioms torus_unit_period
#print axioms analysisCharacter_periodic
#print axioms characterLinear_coordinate
#print axioms analysisCharacter_partial
end ForcedBreakdownCube
