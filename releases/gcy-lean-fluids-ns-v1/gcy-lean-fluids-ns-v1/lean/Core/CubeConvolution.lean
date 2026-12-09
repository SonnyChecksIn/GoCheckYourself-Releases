import CoefficientTransport
import CubeEvolution
import CubeSmoothSummability
import FourierProduct

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness ZeroModeAttempt SmoothingTargetsAttempt

theorem analysisCharacter_mul (k p : Frequency) (x : Space) :
    analysisCharacter k x*analysisCharacter p x = analysisCharacter (k+p) x := by
  simp only [analysisCharacter,ReconstructionAttempt.character_eq_mFourier]
  simpa only [neg_add] using
    (UnitAddTorus.mFourier_add (m := -k) (n := -p) (x := ReconstructionAttempt.toTorus x)).symm

theorem actual_cubeCoeff_product {v : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v) (i j : Fin 3) (k : Frequency) :
    cubeTransform (fun x => ((v x i*v x j : ℝ) : ℂ)) k =
      ∑' p, cubeCoeff v i p*cubeCoeff v j (k-p) := by
  have hs := actual_cubeCoeff_norm_summable hv hp i
  have hrep (x : Space) : (v x i : ℂ) = ∑' p, cubeCoeff v i p*analysisCharacter (-p) x := by
    simpa only [analysisCharacter,neg_neg] using
      ReconstructionAttempt.cube_fourier_representation v hv hp i hs x
  have hg : Integrable (fun y : Coords => (v (toSpace y) j : ℂ)) cubeMeasure :=
    integrable_cube (Complex.continuous_ofReal.comp (component_contDiff hv j).continuous)
  have hh := ForcedBreakdown.integral_fourier_product cubeMeasure
    (fun p y => analysisCharacter p (toSpace y))
    (fun p => ((analysisCharacter_contDiff p).continuous.comp toSpace.continuous).aestronglyMeasurable)
    (fun p y => ReconstructionAttempt.character_exp_unit_norm (-p) (toSpace y))
    (fun k p y => analysisCharacter_mul k p (toSpace y))
    (cubeCoeff v i) hs (fun y => (v (toSpace y) i : ℂ))
    (fun y => (v (toSpace y) j : ℂ)) hg (fun y => hrep (toSpace y)) k
  change cubeTransform (fun x => (v x i : ℂ)*(v x j : ℂ)) k =
    ∑' p, cubeCoeff v i p*cubeTransform (fun x => (v x j : ℂ)) (k-p) at hh
  simpa only [Complex.ofReal_mul,cubeTransform_eq_cubeCoeff] using hh

theorem actual_cubeCoeff_convolution_summable {v : Space → Space}
    (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v) (i j : Fin 3) (k : Frequency) :
    Summable (fun p => ‖cubeCoeff v i p*cubeCoeff v j (k-p)‖) := by
  have hi := actual_cubeCoeff_norm_summable hv hp i
  have hj := actual_cubeCoeff_norm_summable hv hp j
  have hpair := hi.mul_of_nonneg hj (fun p => norm_nonneg _) (fun p => norm_nonneg _)
  have hinj : Function.Injective (fun p : Frequency => (p,k-p)) := by
    intro p q h; exact congrArg Prod.fst h
  have hh := hpair.comp_injective hinj
  simpa only [Function.comp_def,norm_mul] using hh

theorem cubeFluxSource_convolution {u : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hup : UnitPeriods (fun x => u (t,x))) (k : Frequency) (j : Fin 3) :
    cubeFluxSource u t k j =
      ∑' p, (∑ i : Fin 3, (k i : ℂ)*cubeCoeff (fun x => u (t,x)) i p)*
        cubeCoeff (fun x => u (t,x)) j (k-p) := by
  simp only [cubeFluxSource,actual_cubeCoeff_product hu hup]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun i _ =>
    (actual_cubeCoeff_convolution_summable hu hup i j k).of_norm.mul_left (k i : ℂ))]
  apply tsum_congr
  intro p
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms analysisCharacter_mul
#print axioms actual_cubeCoeff_product
#print axioms actual_cubeCoeff_convolution_summable
#print axioms cubeFluxSource_convolution
end ForcedBreakdownCube
