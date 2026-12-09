import CoefficientTransport
import CubeFourierOperators

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness
open ZeroModeAttempt SmoothingTargetsAttempt

theorem cubeTransform_pressureGradient {q : PressureField} {t : ℝ}
    (hq : ContDiff ℝ ∞ (fun x => q (t,x)))
    (hqp : UnitPeriods (fun x => q (t,x))) (k : Frequency) (j : Fin 3) :
    cubeTransform (fun x => (pressureGradient q t x j : ℂ)) k =
      (((2*Real.pi*(k j : ℝ) : ℝ) : ℂ)*Complex.I)*
        cubeTransform (fun x => (q (t,x) : ℂ)) k := by
  simp_rw [MeanBalanceAttempt.gradient_component]
  exact cubeTransform_partial_real hq hqp k j

theorem cubeTransform_velocityLaplacian {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hup : UnitPeriods (fun x => u (t,x))) (k : Frequency) (j : Fin 3) :
    cubeTransform (fun x => (spatialLaplacian u t x j : ℂ)) k =
      -((4*Real.pi^2*∑ i : Fin 3, (k i : ℝ)^2 : ℝ) : ℂ)*cubeCoeff (fun x => u (t,x)) j k := by
  let f : Space → ℝ := fun x => u (t,x) j
  have hf : ContDiff ℝ ∞ f := component_contDiff hu j
  have hfp : UnitPeriods f := component_periodic hup j
  have heq (x : Space) : spatialLaplacian u t x j =
      ∑ i : Fin 3, spatialPartial i (spatialPartial i f) x := by
    rw [MeanBalanceAttempt.laplacian_component hu]
    apply Finset.sum_congr rfl
    intro i _
    have he : (fun y => spatialPartial i (fun z => u (t,z)) y j) = spatialPartial i f := by
      funext y
      exact (fderiv_component hu j y (coordinateVector i)).symm
    rw [he]
  have hcast (x : Space) :
      (spatialLaplacian u t x j : ℂ) =
      ∑ i : Fin 3, spatialPartial i (spatialPartial i (fun y => (f y : ℂ))) x := by
    rw [heq,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he : spatialPartial i (fun y => (f y : ℂ)) =
      (fun y => ((spatialPartial (E := ℝ) i f y : ℝ) : ℂ)) :=
      funext (spatialPartial_ofReal (hf.of_le (by simp)) i)
    rw [he]
    exact (spatialPartial_ofReal ((spatial_partial_contDiff hf i).of_le (by simp)) i x).symm
  simp_rw [hcast]
  have hfc : ContDiff ℝ ∞ (fun y => (f y : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfpc : UnitPeriods (fun y => (f y : ℂ)) := by
    intro x i; exact congrArg Complex.ofReal (hfp x i)
  rw [cubeTransform_laplacian hfc hfpc]
  change -((4*Real.pi^2*∑ i : Fin 3, (k i : ℝ)^2 : ℝ) : ℂ)*
    cubeTransform (fun x => (u (t,x) j : ℂ)) k = _
  rw [cubeTransform_eq_cubeCoeff]

theorem cubeTransform_divergence_zero {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hup : UnitPeriods (fun x => u (t,x)))
    (hdiv : ∀ x, spatialDivergence u t x = 0) (k : Frequency) :
    ∑ j : Fin 3, (k j : ℂ)*cubeCoeff (fun x => u (t,x)) j k = 0 := by
  have hzero : cubeTransform (fun x => (spatialDivergence u t x : ℂ)) k = 0 := by
    simp only [hdiv,Complex.ofReal_zero,cubeTransform,mul_zero,cubeIntegral,integral_zero]
  have heq (x : Space) : (spatialDivergence u t x : ℂ) =
      ∑ j : Fin 3, ((spatialPartial (E := ℝ) j (fun y => u (t,y) j) x : ℝ) : ℂ) := by
    simp only [spatialDivergence,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact (fderiv_component hu j x (coordinateVector j)).symm
  simp_rw [heq] at hzero
  let g (j : Fin 3) (x : Space) : ℂ :=
    ((spatialPartial (E := ℝ) j (fun y => u (t,y) j) x : ℝ) : ℂ)
  have hgc (j : Fin 3) : Continuous (g j) :=
    Complex.continuous_ofReal.comp (continuous_partial ((component_contDiff hu j).of_le (by simp)) j)
  change cubeTransform (fun x => ∑ j : Fin 3, g j x) k = 0 at hzero
  rw [cubeTransform_finsetSum Finset.univ g (fun j _ => hgc j)] at hzero
  dsimp only [g] at hzero
  simp_rw [cubeTransform_partial_real (component_contDiff hu _) (component_periodic hup _),
    cubeTransform_eq_cubeCoeff] at hzero
  have hfactor : (∑ j : Fin 3, (((2*Real.pi*(k j : ℝ) : ℝ) : ℂ)*Complex.I)*
      cubeCoeff (fun x => u (t,x)) j k) =
      ((2*Real.pi : ℝ) : ℂ)*Complex.I *
        (∑ j : Fin 3, (k j : ℂ)*cubeCoeff (fun x => u (t,x)) j k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast; ring
  rw [hfactor] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)

#print axioms cubeTransform_pressureGradient
#print axioms cubeTransform_velocityLaplacian
#print axioms cubeTransform_divergence_zero
end ForcedBreakdownCube
