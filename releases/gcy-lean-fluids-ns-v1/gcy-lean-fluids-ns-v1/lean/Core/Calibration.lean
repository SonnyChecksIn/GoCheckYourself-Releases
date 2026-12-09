import CoefficientTransport
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ReconstructionAttempt
open ZeroModeAttempt SmoothingTargetsAttempt NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem cube_volume_one : (volume : Measure Coords) cube = 1 := by
  simp [cube, Real.volume_Icc_pi]

theorem cube_integral_one : cubeIntegral (fun _ : Space => (1 : ℂ)) = 1 := by
  simp [cubeIntegral, cubeMeasure, measureReal_def, cube_volume_one]

theorem quotient_mass_one : (volume : Measure Torus) univ = 1 := by simp

theorem constant_zero_coefficient :
    cubeCoeff (fun _ => coordinateVector 0) 0 0 = 1 := by
  change cubeIntegral (fun x => Complex.exp ((spatialPhase 0 x : ℂ)*Complex.I) *
    ((coordinateVector 0) 0 : ℂ)) = 1
  simpa [spatialPhase, coordinateVector] using cube_integral_one

#print axioms cube_volume_one
#print axioms cube_integral_one
#print axioms quotient_mass_one
#print axioms constant_zero_coefficient
end ReconstructionAttempt
