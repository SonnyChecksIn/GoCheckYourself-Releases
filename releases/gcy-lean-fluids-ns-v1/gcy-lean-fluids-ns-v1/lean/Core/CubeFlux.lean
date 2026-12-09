import CoefficientTransport
import CubePDEOperators

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness
open ZeroModeAttempt SmoothingTargetsAttempt

theorem advection_flux {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0) (x : Space) (j : Fin 3) :
    advection u t x j =
      ∑ i : Fin 3, spatialPartial i (fun y => u (t,y) i*u (t,y) j) x := by
  have hA : advection u t x j =
      ∑ i : Fin 3, u (t,x) i*spatialPartial i (fun y => u (t,y) j) x := by
    simp only [spatialPartial]
    rw [← fderiv_apply_eq_sum]
    exact (fderiv_component hu j x (u (t,x))).symm
  have hD : ∑ i : Fin 3, spatialPartial i (fun y => u (t,y) i) x = 0 := by
    have h := hdiv x
    simp only [spatialDivergence,spatialDerivative] at h
    simpa only [spatialPartial,fderiv_component hu] using h
  simp_rw [partial_mul ((component_contDiff hu _).of_le (by simp))
    ((component_contDiff hu j).of_le (by simp))]
  rw [Finset.sum_add_distrib,hA,← Finset.mul_sum,hD,mul_zero,add_zero]

theorem cubeTransform_advection {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hup : UnitPeriods (fun x => u (t,x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0) (k : Frequency) (j : Fin 3) :
    cubeTransform (fun x => (advection u t x j : ℂ)) k =
      ((2*Real.pi : ℝ) : ℂ)*Complex.I *
        (∑ i : Fin 3, (k i : ℂ)*cubeTransform (fun x => (u (t,x) i*u (t,x) j : ℝ)) k) := by
  let f (i : Fin 3) (x : Space) : ℝ := u (t,x) i*u (t,x) j
  have hf (i : Fin 3) : ContDiff ℝ ∞ (f i) := (component_contDiff hu i).mul (component_contDiff hu j)
  have hfp (i : Fin 3) : UnitPeriods (f i) := by
    intro x m
    change u (t,x+coordinateVector m) i*u (t,x+coordinateVector m) j = _
    have he : u (t,x+coordinateVector m) = u (t,x) := hup x m
    rw [he]
  let g (i : Fin 3) (x : Space) : ℂ := ((spatialPartial (E := ℝ) i (f i) x : ℝ) : ℂ)
  have hgc (i : Fin 3) : Continuous (g i) :=
    Complex.continuous_ofReal.comp (continuous_partial ((hf i).of_le (by simp)) i)
  have heq (x : Space) : (advection u t x j : ℂ) = ∑ i : Fin 3, g i x := by
    rw [advection_flux hu hdiv,Complex.ofReal_sum]
  simp_rw [heq]
  rw [cubeTransform_finsetSum Finset.univ g (fun i _ => hgc i)]
  dsimp only [g]
  simp_rw [cubeTransform_partial_real (hf _) (hfp _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  push_cast
  ring

#print axioms advection_flux
#print axioms cubeTransform_advection
end ForcedBreakdownCube
