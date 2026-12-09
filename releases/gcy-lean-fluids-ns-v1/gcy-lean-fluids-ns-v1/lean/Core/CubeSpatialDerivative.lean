import CoefficientTransport
import CubeComplexParts
import CubeCharacter

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open ZeroModeAttempt SmoothingTargetsAttempt ReconstructionAttempt
local notation "Space" => NavierStokes.ProblemStatement.Space

theorem spatialPartial_analysisCharacter (k : Frequency) (i : Fin 3) (x : Space) :
    spatialPartial i (analysisCharacter k) x =
      (-((2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I)*analysisCharacter k x := by
  rw [analysisCharacter_partial]
  push_cast
  ring

theorem fourier_partial {f : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : UnitPeriods f) (k : Frequency) (i : Fin 3) :
    cubeIntegral (fun x => analysisCharacter k x*spatialPartial i f x) =
      (((2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I)*
        cubeIntegral (fun x => analysisCharacter k x*f x) := by
  rw [complex_cubeIntegral_mul_partial ((analysisCharacter_contDiff k).of_le (by simp))
    hf (analysisCharacter_periodic k) hp i]
  simp_rw [spatialPartial_analysisCharacter]
  have heq : (fun x => f x*((-((2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I)*analysisCharacter k x)) =
      (fun x => -((((2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I)*(analysisCharacter k x*f x))) := by
    funext x; ring
  rw [heq]
  change -(∫ y, -((((2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I)*
    (analysisCharacter k (toSpace y)*f (toSpace y))) ∂cubeMeasure) = _
  rw [integral_neg, neg_neg, integral_const_mul]
  rfl

#print axioms spatialPartial_analysisCharacter
#print axioms fourier_partial
end ForcedBreakdownCube
