import CoefficientTransport
import CubeTimeDerivative

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

theorem spatialPartial_re {f : Space → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin 3) (x : Space) :
    spatialPartial i (fun y => (f y).re) x = (spatialPartial i f x).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp x ((hf.differentiable (by norm_num) x).hasFDerivAt)
  change (fderiv ℝ (Complex.reCLM ∘ f) x) (coordinateVector i) = _
  rw [hd.fderiv]
  rfl

theorem spatialPartial_im {f : Space → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin 3) (x : Space) :
    spatialPartial i (fun y => (f y).im) x = (spatialPartial i f x).im := by
  have hd := Complex.imCLM.hasFDerivAt.comp x ((hf.differentiable (by norm_num) x).hasFDerivAt)
  change (fderiv ℝ (Complex.imCLM ∘ f) x) (coordinateVector i) = _
  rw [hd.fderiv]
  rfl

theorem complex_cubeIntegral_partial_zero {f : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : UnitPeriods f) (i : Fin 3) : cubeIntegral (spatialPartial i f) = 0 := by
  have hreal : UnitPeriods (fun x => (f x).re) := by
    intro x j
    exact congrArg Complex.re (hp x j)
  have himag : UnitPeriods (fun x => (f x).im) := by
    intro x j
    exact congrArg Complex.im (hp x j)
  have hr := cubeIntegral_partial_eq_zero (Complex.reCLM.contDiff.comp hf) hreal i
  have hi := cubeIntegral_partial_eq_zero (Complex.imCLM.contDiff.comp hf) himag i
  have hint := integrable_cube (continuous_partial hf i)
  have hrfun : (fun y => (spatialPartial i f (toSpace y)).re) =
      (fun y => spatialPartial i (fun x => (f x).re) (toSpace y)) := by
    funext y
    exact (spatialPartial_re hf i _).symm
  have hifun : (fun y => (spatialPartial i f (toSpace y)).im) =
      (fun y => spatialPartial i (fun x => (f x).im) (toSpace y)) := by
    funext y
    exact (spatialPartial_im hf i _).symm
  apply Complex.ext
  · change (∫ y, spatialPartial i f (toSpace y) ∂cubeMeasure).re = 0
    have hir := integral_re hint
    change (∫ y, (spatialPartial i f (toSpace y)).re ∂cubeMeasure) =
      (∫ y, spatialPartial i f (toSpace y) ∂cubeMeasure).re at hir
    rw [← hir,hrfun]
    exact hr
  · change (∫ y, spatialPartial i f (toSpace y) ∂cubeMeasure).im = 0
    have hii := integral_im hint
    change (∫ y, (spatialPartial i f (toSpace y)).im ∂cubeMeasure) =
      (∫ y, spatialPartial i f (toSpace y) ∂cubeMeasure).im at hii
    rw [← hii,hifun]
    exact hi

theorem complex_partial_mul {f g : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i : Fin 3) (x : Space) :
    spatialPartial i (fun y => f y*g y) x =
      f x*spatialPartial i g x+g x*spatialPartial i f x := by
  simp only [spatialPartial,fderiv_fun_mul (hf.differentiable (by norm_num) x)
    (hg.differentiable (by norm_num) x),_root_.add_apply,_root_.smul_apply,smul_eq_mul]

theorem complex_cubeIntegral_mul_partial {f g : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hpf : UnitPeriods f) (hpg : UnitPeriods g) (i : Fin 3) :
    cubeIntegral (fun x => f x*spatialPartial i g x) =
      -cubeIntegral (fun x => g x*spatialPartial i f x) := by
  have hp : UnitPeriods (fun x => f x*g x) := by
    intro x j
    change f (x+coordinateVector j)*g (x+coordinateVector j)=f x*g x
    rw [hpf,hpg]
  have hz := complex_cubeIntegral_partial_zero (hf.mul hg) hp i
  have hm : spatialPartial i (fun x => f x*g x) =
      fun x => f x*spatialPartial i g x+g x*spatialPartial i f x :=
    funext (complex_partial_mul hf hg i)
  rw [hm] at hz
  change (∫ y, (f (toSpace y)*spatialPartial i g (toSpace y)+
    g (toSpace y)*spatialPartial i f (toSpace y)) ∂cubeMeasure)=0 at hz
  have hF : Integrable (fun y => f (toSpace y)*spatialPartial i g (toSpace y)) cubeMeasure :=
    integrable_cube (hf.continuous.fun_mul (continuous_partial hg i))
  have hG : Integrable (fun y => g (toSpace y)*spatialPartial i f (toSpace y)) cubeMeasure :=
    integrable_cube (hg.continuous.fun_mul (continuous_partial hf i))
  rw [integral_add hF hG] at hz
  exact eq_neg_of_add_eq_zero_left hz

#print axioms spatialPartial_re
#print axioms spatialPartial_im
#print axioms complex_cubeIntegral_partial_zero
#print axioms complex_partial_mul
#print axioms complex_cubeIntegral_mul_partial
end ForcedBreakdownCube
