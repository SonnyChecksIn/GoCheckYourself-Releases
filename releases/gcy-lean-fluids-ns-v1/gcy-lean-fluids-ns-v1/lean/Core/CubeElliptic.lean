import CoefficientTransport
import Calibration
import CubeFourierOperators
import ProductDecay

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness ZeroModeAttempt SmoothingTargetsAttempt

local instance : IsProbabilityMeasure cubeMeasure := ⟨by
  simp [cubeMeasure,ReconstructionAttempt.cube_volume_one]⟩

theorem cubeTransform_sub {f g : Space → ℂ} (hf : Continuous f) (hg : Continuous g)
    (k : Frequency) :
    cubeTransform (fun x => f x-g x) k = cubeTransform f k-cubeTransform g k := by
  unfold cubeTransform cubeIntegral
  simp_rw [mul_sub]
  exact integral_sub
    (integrable_cube ((analysisCharacter_contDiff k).continuous.mul hf))
    (integrable_cube ((analysisCharacter_contDiff k).continuous.mul hg))

theorem cubeTransform_const_mul (c : ℂ) (f : Space → ℂ) (k : Frequency) :
    cubeTransform (fun x => c*f x) k = c*cubeTransform f k := by
  unfold cubeTransform cubeIntegral
  simp_rw [mul_left_comm (analysisCharacter k _) c]
  exact integral_const_mul c _

theorem cubeTransform_norm_le {f : Space → ℂ} (C : ℝ)
    (hC : ∀ y ∈ cube, ‖f (toSpace y)‖ ≤ C) (k : Frequency) :
    ‖cubeTransform f k‖ ≤ C := by
  unfold cubeTransform cubeIntegral
  have hb : ∀ᵐ y ∂cubeMeasure, ‖analysisCharacter k (toSpace y)*f (toSpace y)‖ ≤ C := by
    filter_upwards [ae_restrict_mem (show MeasurableSet cube from measurableSet_Icc)] with y hy
    rw [norm_mul]
    have hc : ‖analysisCharacter k (toSpace y)‖ = 1 :=
      ReconstructionAttempt.character_exp_unit_norm (-k) (toSpace y)
    rw [hc,one_mul]
    exact hC y hy
  simpa [measureReal_def,cubeMeasure,ReconstructionAttempt.cube_volume_one] using norm_integral_le_of_norm_le_const hb

def ellipticStep (i : Fin 3) (f : Space → ℂ) (x : Space) : ℂ :=
  f x-((1/(4*Real.pi^2) : ℝ) : ℂ)*spatialPartial i (spatialPartial i f) x

theorem ellipticStep_smooth {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (ellipticStep i f) :=
  hf.sub (contDiff_const.mul (spatial_partial_contDiff (spatial_partial_contDiff hf i) i))

theorem ellipticStep_periodic {f : Space → ℂ} (hp : UnitPeriods f) (i : Fin 3) :
    UnitPeriods (ellipticStep i f) := by
  have hpp := spatial_partial_periodic (spatial_partial_periodic hp i) i
  intro x j
  change f (x+coordinateVector j)-_*spatialPartial i (spatialPartial i f) (x+coordinateVector j) = _
  rw [hp,hpp]
  rfl

theorem cubeTransform_ellipticStep {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriods f) (i : Fin 3) (k : Frequency) :
    cubeTransform (ellipticStep i f) k =
      ((1+(k i : ℝ)^2 : ℝ) : ℂ)*cubeTransform f k := by
  have hc : Continuous (fun x => ((1/(4*Real.pi^2) : ℝ) : ℂ)*spatialPartial i (spatialPartial i f) x) :=
    continuous_const.mul (spatial_partial_contDiff (spatial_partial_contDiff hf i) i).continuous
  change cubeTransform (fun x => f x-((1/(4*Real.pi^2) : ℝ) : ℂ)*spatialPartial i (spatialPartial i f) x) k = _
  rw [cubeTransform_sub hf.continuous hc,cubeTransform_const_mul,cubeTransform_second_partial hf hp]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  <;> ring

def tripleElliptic (f : Space → ℂ) : Space → ℂ :=
  ellipticStep 0 (ellipticStep 1 (ellipticStep 2 f))

theorem tripleElliptic_smooth {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (tripleElliptic f) :=
  ellipticStep_smooth (ellipticStep_smooth (ellipticStep_smooth hf 2) 1) 0

theorem cubeTransform_tripleElliptic {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriods f) (k : Frequency) :
    cubeTransform (tripleElliptic f) k =
      (((1+(k 0 : ℝ)^2)*(1+(k 1 : ℝ)^2)*(1+(k 2 : ℝ)^2) : ℝ) : ℂ)*
        cubeTransform f k := by
  have hf2 := ellipticStep_smooth hf 2
  have hp2 := ellipticStep_periodic hp 2
  have hf12 := ellipticStep_smooth hf2 1
  have hp12 := ellipticStep_periodic hp2 1
  rw [tripleElliptic,cubeTransform_ellipticStep hf12 hp12,
    cubeTransform_ellipticStep hf2 hp2,cubeTransform_ellipticStep hf hp]
  push_cast
  ring

#print axioms cubeTransform_sub
#print axioms cubeTransform_const_mul
#print axioms cubeTransform_norm_le
#print axioms ellipticStep_smooth
#print axioms ellipticStep_periodic
#print axioms cubeTransform_ellipticStep
#print axioms tripleElliptic_smooth
#print axioms cubeTransform_tripleElliptic
end ForcedBreakdownCube
