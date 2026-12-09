import CubeTransport

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace
namespace ReconstructionAttempt
open ZeroModeAttempt SmoothingTargetsAttempt NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration

                                                                        
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem negative_character_eq_phase (k : Frequency) (x : Space) :
    UnitAddTorus.mFourier (-k) (toTorus x) =
      Complex.exp ((spatialPhase k x : ℂ)*Complex.I) := by
  rw [← character_eq_mFourier]
  congr 1
  rw [characterLinear_apply]
  have hi : ⟪wave (-k),x⟫_ℝ = -(∑ i, (k i : ℝ)*x i) := by
    change (∑ i, x i*((-k) i : ℝ)) = _
    simp only [Pi.neg_apply, Int.cast_neg, mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    funext i
    ring
  rw [hi, spatialPhase]
  push_cast
  ring

theorem quotient_coefficient_eq_cube (v : Space → Space) (j : Fin 3)
    (w : C(Torus,ℂ))
    (hw : ∀ x : Coords, w (coordsToTorus x) = (v (toSpace x) j : ℂ))
    (k : Frequency) : UnitAddTorus.mFourierCoeff w k = cubeCoeff v j k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral w k (0 : Coords)]
  simp only [Pi.zero_apply, zero_add]
  rw [setIntegral_congr_set cube_boundary_ae]
  unfold cubeCoeff cubeIntegral cubeMeasure
  apply integral_congr_ae
  filter_upwards [] with x
  change UnitAddTorus.mFourier (-k) (toTorus (toSpace x)) *
    w (coordsToTorus x) = _
  rw [hw, negative_character_eq_phase]

theorem cube_fourier_representation : CubeFourierRepresentation := by
  intro v hv hp j hs x
  obtain ⟨w,hw⟩ := periodic_continuous_descent v hv.continuous hp j
  have hc (k : Frequency) := quotient_coefficient_eq_cube v j w hw k
  have hsum : Summable (UnitAddTorus.mFourierCoeff w) := by
    have heq : UnitAddTorus.mFourierCoeff w = cubeCoeff v j := funext hc
    rw [heq]
    exact hs.of_norm
  have hh := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := w) hsum (toTorus x)
  have hx : w (toTorus x) = (v x j : ℂ) := by
    have he : coordsToTorus (toSpace.symm x) = toTorus x := rfl
    rw [← he]
    simpa using hw (toSpace.symm x)
  simpa only [smul_eq_mul, hc, ← character_eq_mFourier, hx] using hh.tsum_eq.symm

theorem fourier_analytic_reconstruction : FourierAnalyticReconstruction :=
  cube_representation_implies_analytic_reconstruction cube_fourier_representation

theorem gevrey_input_implies_one_slice
    (hN : NonzeroGevreySlice) : OneSliceAttempt.PeriodicOneAnalyticSlice :=
  split_inputs_imply_one_slice hN fourier_analytic_reconstruction

#print axioms negative_character_eq_phase
#print axioms quotient_coefficient_eq_cube
#print axioms cube_fourier_representation
#print axioms fourier_analytic_reconstruction
#print axioms gevrey_input_implies_one_slice
end ReconstructionAttempt
