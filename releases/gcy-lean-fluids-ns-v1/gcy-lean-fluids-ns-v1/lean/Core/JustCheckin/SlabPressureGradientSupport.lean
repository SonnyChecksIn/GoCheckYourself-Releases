                                              
                                                                  
                                                                 
                                                           
                                                         
import JustCheckin.SlabDefinitions
import JustCheckin.SlabUniformCoefficients
import JustCheckin.SlabSliceSupport

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace JustCheckin.A3.PressureGradientSupport
open JustCheckin Statement

theorem gradient_smooth (T : ℝ) (hT : 0 < T) (π : Pressure)
    (hπ : ContDiffOn ℝ ∞ π (slab T)) : ContDiffOn ℝ ∞ (slabGradient T π) (slab T) := by
  have hd := hπ.fderivWithin (UniformCoefficientsSupport.slab_unique T hT) (m := ∞) (by simp)
  have hp (j : Fin 3) : ContDiffOn ℝ ∞ (slabPartial T j π) (slab T) :=
    hd.clm_apply contDiffOn_const
  exact coordinates.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hp)

theorem gradient_coefficients (T : ℝ) (hT : 0 < T) (π : Pressure)
    (hπ : ContDiffOn ℝ ∞ π (slab T)) (hp : PeriodicOn T π)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (k : Frequency) :
    Statement.fourierCoefficient (fun x => slabGradient T π (x,t)) k =
      ((2 * (Real.pi : ℂ) * Complex.I) *
        A2.scalarCoefficient (fun x => (π (coordinates.symm x,t) : ℂ)) k) • frequencyComplex k := by
  let ψ : Coords → ℂ := fun x => (π (coordinates.symm x,t) : ℂ)
  have hslice := SliceSupport.smooth_slice T π hπ t ht
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp (hslice.comp coordinates.symm.contDiff)
  have hpψ : A2.periodicScalar ψ := by
    intro x j
    have he : coordinates.symm (x + Pi.single j 1) =
        coordinates.symm x + EuclideanSpace.single j 1 := by ext r;simp [coordinates]
    dsimp [ψ]
    rw [he,hp (coordinates.symm x,t) ⟨Set.mem_univ _,ht⟩ j]
  have hder (x : Coords) (j : Fin 3) :
      fderiv ℝ ψ x (Pi.single j 1) = ((slabPartial T j π (coordinates.symm x,t) : ℝ) : ℂ) := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hslice.differentiable (by norm_num) (coordinates.symm x)).hasFDerivAt.comp x
        coordinates.symm.hasFDerivAt)
    have hd' : HasFDerivAt ψ (Complex.ofRealCLM.comp
        ((fderiv ℝ (fun y : Space => π (y,t)) (coordinates.symm x)).comp
          coordinates.symm.toContinuousLinearMap)) x := hd
    rw [hd'.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      Complex.ofRealCLM_apply]
    have he : coordinates.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by
      ext r;simp [coordinates]
    rw [he,SliceSupport.slice_fderiv T π hπ (coordinates.symm x,t) ⟨Set.mem_univ _,ht⟩]
    rfl
  let F : Coords → CSpace := fun x =>
    UniformCoefficientsSupport.complexifyCLM (slabGradient T π (coordinates.symm x,t))
  have hF : Continuous F := UniformCoefficientsSupport.complexifyCLM.continuous.comp
    ((SliceSupport.smooth_slice T _ (gradient_smooth T hT π hπ) t ht).continuous.comp
      coordinates.symm.continuous)
  ext j
  rw [UniformCoefficientsSupport.fourier_bridge]
  change A2.coefficient F k j = _
  rw [UniformCoefficientsSupport.coefficient_component F hF k j]
  have he : (fun x => A2.character (-k) x * F x j) =
      fun x => A2.character (-k) x * fderiv ℝ ψ x (Pi.single j 1) := by
    funext x
    rw [hder]
    rfl
  rw [he]
  change A2.scalarCoefficient (fun x => fderiv ℝ ψ x (Pi.single j 1)) k = _
  rw [A2.scalarCoefficient_derivative ψ hψ hpψ j k]
  simp [A2.frequencyFactor,PiLp.smul_apply,smul_eq_mul,frequencyComplex,ψ]
  ring

end JustCheckin.A3.PressureGradientSupport
