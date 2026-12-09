import CoefficientTransport
import CubeSpatialDerivative

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness
open ZeroModeAttempt SmoothingTargetsAttempt ReconstructionAttempt
local notation "Space" => NavierStokes.ProblemStatement.Space

def cubeTransform (f : Space → ℂ) (k : Frequency) : ℂ :=
  cubeIntegral (fun x => analysisCharacter k x*f x)

theorem cubeTransform_eq_cubeCoeff (v : Space → Space) (j : Fin 3) (k : Frequency) :
    cubeTransform (fun x => (v x j : ℂ)) k = cubeCoeff v j k := by
  simp only [cubeTransform,cubeCoeff,analysisCharacter_eq_phase]

theorem spatialPartial_ofReal {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin 3) (x : Space) :
    spatialPartial i (fun y => (f y : ℂ)) x = ((spatialPartial (E := ℝ) i f x : ℝ) : ℂ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x ((hf.differentiable (by norm_num) x).hasFDerivAt)
  change (fderiv ℝ (Complex.ofRealCLM ∘ f) x) (coordinateVector i) = _
  rw [hd.fderiv]
  rfl

theorem cubeTransform_partial {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriods f) (k : Frequency) (i : Fin 3) :
    cubeTransform (spatialPartial i f) k =
      (((2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I)*cubeTransform f k :=
  fourier_partial (hf.of_le (by simp)) hp k i

theorem cubeTransform_partial_real {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriods f) (k : Frequency) (i : Fin 3) :
    cubeTransform (fun x => ((spatialPartial (E := ℝ) i f x : ℝ) : ℂ)) k =
      (((2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I)*cubeTransform (fun x => (f x : ℂ)) k := by
  have hp' : UnitPeriods (fun x => (f x : ℂ)) := by
    intro x j; exact congrArg Complex.ofReal (hp x j)
  have h := cubeTransform_partial (Complex.ofRealCLM.contDiff.comp hf) hp' k i
  change cubeTransform (spatialPartial i (fun x => (f x : ℂ))) k =
    (((2*Real.pi*(k i : ℝ) : ℝ) : ℂ)*Complex.I)*cubeTransform (fun x => (f x : ℂ)) k at h
  have heq : spatialPartial i (fun x => (f x : ℂ)) =
      (fun x => ((spatialPartial (E := ℝ) i f x : ℝ) : ℂ)) :=
    funext (spatialPartial_ofReal (hf.of_le (by simp)) i)
  rw [heq] at h
  exact h

theorem cubeTransform_second_partial {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriods f) (k : Frequency) (i : Fin 3) :
    cubeTransform (spatialPartial i (spatialPartial i f)) k =
      -((4*Real.pi^2*(k i : ℝ)^2 : ℝ) : ℂ)*cubeTransform f k := by
  have hs : ContDiff ℝ ∞ (spatialPartial i f) := spatial_partial_contDiff hf i
  have hps : UnitPeriods (spatialPartial i f) := spatial_partial_periodic hp i
  rw [cubeTransform_partial hs hps,
    cubeTransform_partial hf hp]
  push_cast
  calc
    _ = (4*(Real.pi : ℂ)^2*(k i : ℂ)^2)*(Complex.I^2)*cubeTransform f k := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem cubeTransform_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Space → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (k : Frequency) :
    cubeTransform (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, cubeTransform (f i) k := by
  simp only [cubeTransform,Finset.mul_sum]
  exact integral_finsetSum s (fun i hi =>
    integrable_cube ((analysisCharacter_contDiff k).continuous.mul (hf i hi)))

theorem cubeTransform_laplacian {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriods f) (k : Frequency) :
    cubeTransform (fun x => ∑ i : Fin 3, spatialPartial i (spatialPartial i f) x) k =
      -((4*Real.pi^2*∑ i : Fin 3, (k i : ℝ)^2 : ℝ) : ℂ)*cubeTransform f k := by
  have hc (i : Fin 3) : Continuous (spatialPartial i (spatialPartial i f)) :=
    (spatial_partial_contDiff (spatial_partial_contDiff hf i) i).continuous
  rw [cubeTransform_finsetSum Finset.univ _ (fun i _ => hc i)]
  simp_rw [cubeTransform_second_partial hf hp]
  push_cast
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]

#print axioms cubeTransform_eq_cubeCoeff
#print axioms spatialPartial_ofReal
#print axioms cubeTransform_partial
#print axioms cubeTransform_partial_real
#print axioms cubeTransform_second_partial
#print axioms cubeTransform_finsetSum
#print axioms cubeTransform_laplacian
end ForcedBreakdownCube
