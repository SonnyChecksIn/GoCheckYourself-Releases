                                              
                                                 
                                                          
                                                                    
                                                                            
                           
import JustCheckin.SlabDefinitions
import JustCheckin.SlabUniformCoefficients
import JustCheckin.SlabTimeIntegralSupport
import JustCheckin.SlabPressureSeries

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace JustCheckin.A3.TimeCoefficientSupport
open JustCheckin Statement

theorem fourier_time_derivative (T : ℝ) (hT : 0 < T) (F : Velocity)
    (hF : ContDiffOn ℝ ∞ F (slab T)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (k : Frequency) :
    HasDerivWithinAt (fun s => Statement.fourierCoefficient (fun x => F (x,s)) k)
      (Statement.fourierCoefficient (fun x => slabTimePartial T F (x,t)) k)
      (Icc (0 : ℝ) T) t := by
  let G : SpaceTime → CSpace := fun z =>
    A2.character (-k) (coordinates z.1) • UniformCoefficientsSupport.complexifyCLM (F z)
  have hchar : ContDiff ℝ ∞ (fun z : SpaceTime => A2.character (-k) (coordinates z.1)) :=
    PressureSeriesSupport.character_smooth (-k)
  have hG : ContDiffOn ℝ ∞ G (slab T) :=
    hchar.contDiffOn.smul (UniformCoefficientsSupport.complexifyCLM.contDiff.comp_contDiffOn hF)
  have hdG (z : SpaceTime) (hz : z ∈ slab T) :
      slabTimePartial T G z = A2.character (-k) (coordinates z.1) •
        UniformCoefficientsSupport.complexifyCLM (slabTimePartial T F z) := by
    have hc : HasFDerivWithinAt (fun q : SpaceTime => A2.character (-k) (coordinates q.1))
        (A2.character (-k) (coordinates z.1) • PressureSeriesSupport.exponentMap (-k)) (slab T) z :=
      (PressureSeriesSupport.character_derivative (-k) z).hasFDerivWithinAt
    have hf := UniformCoefficientsSupport.complexifyCLM.hasFDerivAt.comp_hasFDerivWithinAt z
      ((hF z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have hd := hc.smul hf
    have he := hd.fderivWithin (UniformCoefficientsSupport.slab_unique T hT z hz)
    change fderivWithin ℝ G (slab T) z = _ at he
    unfold slabTimePartial slabDerivative
    rw [he]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      PressureSeriesSupport.exponent_time_zero,smul_zero,zero_smul,zero_add,add_zero]
  have hd := TimeIntegralSupport.integral_derivative T hT G hG t ht
  have hfunc : (fun s => Statement.cubeIntegral (fun x => G (x,s))) =
      (fun s => Statement.fourierCoefficient (fun x => F (x,s)) k) := by
    funext s
    rw [UniformCoefficientsSupport.fourier_bridge]
    rfl
  rw [hfunc] at hd
  have hvalue : Statement.cubeIntegral (fun x => slabTimePartial T G (x,t)) =
      Statement.fourierCoefficient (fun x => slabTimePartial T F (x,t)) k := by
    rw [UniformCoefficientsSupport.fourier_bridge]
    unfold Statement.cubeIntegral A2.coefficient
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact hdG (coordinates.symm x,t) ⟨Set.mem_univ _,ht⟩
  rw [hvalue] at hd
  exact hd

end JustCheckin.A3.TimeCoefficientSupport
