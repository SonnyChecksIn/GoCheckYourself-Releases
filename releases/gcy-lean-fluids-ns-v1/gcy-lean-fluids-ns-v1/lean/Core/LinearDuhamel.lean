import HeatSmoothing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set MeasureTheory
namespace ForcedBreakdown

theorem hasDerivAt_integratingFactor {c : ℝ → ℂ} {F : ℂ} {a t : ℝ}
    (hc : HasDerivAt c (-(a:ℂ)*c t+F) t) :
    HasDerivAt (fun s => (Real.exp (a*s) : ℂ)*c s)
      ((Real.exp (a*t) : ℂ)*F) t := by
  have hr := ((hasDerivAt_id t).const_mul a).exp
  have hz := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
  have hz' : HasDerivAt (fun s => (Real.exp (a*s) : ℂ))
      ((Real.exp (a*t)*a : ℝ) : ℂ) t := by
    simpa only [id_eq,mul_one,Function.comp_def,Complex.ofRealCLM_apply] using hz
  have hh := hz'.mul hc
  change HasDerivAt (fun s => (Real.exp (a*s) : ℂ)*c s)
    (((Real.exp (a*t)*a : ℝ) : ℂ)*c t+(Real.exp (a*t) : ℂ)*(-(a:ℂ)*c t+F)) t at hh
  convert hh using 1
  rw [Complex.ofReal_mul]
  ring

theorem integratingFactor_identity (c F : ℝ → ℂ) (a T : ℝ) (hT : 0 ≤ T)
    (hc : ContinuousOn c (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt c (-(a:ℂ)*c s+F s) s) :
    (Real.exp (a*T) : ℂ)*c T = c 0+∫ s in (0:ℝ)..T, (Real.exp (a*s) : ℂ)*F s := by
  have he : Continuous (fun s : ℝ => (Real.exp (a*s) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hG : ContinuousOn (fun s => (Real.exp (a*s) : ℂ)*c s) (Icc 0 T) := he.continuousOn.mul hc
  have hGF : ContinuousOn (fun s => (Real.exp (a*s) : ℂ)*F s) (Icc 0 T) := he.continuousOn.mul hF
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hG
    (fun s hs => hasDerivAt_integratingFactor (hd s hs)) (by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hT] using hGF)
  simp only [mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul] at h
  simpa only [add_comm] using eq_add_of_sub_eq h.symm

theorem linear_duhamel (c F : ℝ → ℂ) (a T : ℝ) (hT : 0 ≤ T)
    (hc : ContinuousOn c (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt c (-(a:ℂ)*c s+F s) s) :
    c T = (Real.exp (-a*T) : ℂ)*c 0+
      ∫ s in (0:ℝ)..T, (Real.exp (-a*(T-s)) : ℂ)*F s := by
  have h := integratingFactor_identity c F a T hT hc hF hd
  have hm := congrArg (fun z : ℂ => (Real.exp (-a*T) : ℂ)*z) h
  have he (s : ℝ) : (Real.exp (-a*T) : ℂ)*(Real.exp (a*s) : ℂ) =
      (Real.exp (-a*(T-s)) : ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  have hz : (Real.exp (-a*T) : ℂ)*(Real.exp (a*T) : ℂ) = 1 := by
    rw [he]
    simp
  rw [← mul_assoc,hz,one_mul,mul_add,← intervalIntegral.integral_const_mul] at hm
  simp_rw [← mul_assoc,he] at hm
  exact hm

#print axioms hasDerivAt_integratingFactor
#print axioms integratingFactor_identity
#print axioms linear_duhamel
end ForcedBreakdown
