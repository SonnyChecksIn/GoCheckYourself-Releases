                                              
                                                                  
                                                                 
                                                                   
                                                             
                           
import JustCheckin.SlabDefinitions
import JustCheckin.SlabFourierLinearSupport
import JustCheckin.SlabUniformCoefficients
import JustCheckin.SlabSliceSupport
import JustCheckin.SlabTimeCoefficientSupport

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace JustCheckin.A3.ReconstructedSupport
open JustCheckin Statement

theorem zero_good : GoodCoefficients (0 : H3Vec) := by
  refine ⟨?_,?_,?_⟩
  · rfl
  · intro k j;simp
  · intro k;simp [frequencyDot]

theorem eval_good {T : ℝ} (w : A1.Path T) (hw : A1.GoodPath w) (t : ℝ) :
    GoodCoefficients (A1.evalPath w t) := by
  unfold A1.evalPath
  split_ifs with ht
  · exact hw ⟨t,ht⟩
  · exact zero_good

theorem realField_coeff (u : H3Vec) (hu : GoodCoefficients u) (k : Frequency) :
    Statement.fourierCoefficient (fun x => A2.realField u (coordinates x)) k = physicalCoefficient u k := by
  rw [UniformCoefficientsSupport.fourier_bridge,← A2.coefficient_recovery u k]
  congr 1
  funext x
  rw [coordinates.apply_symm_apply]
  exact SliceSupport.reconstructed_complex u hu x

theorem path_coeff {T : ℝ} (w : A1.Path T) (hw : A1.GoodPath w) (t : ℝ) (k : Frequency) :
    Statement.fourierCoefficient (fun x => physicalPath w (x,t)) k =
      physicalCoefficient (A1.evalPath w t) k :=
  realField_coeff _ (eval_good w hw t) k

theorem path_periodic {T : ℝ} (w : A1.Path T) : PeriodicOn T (physicalPath w) := by
  intro z hz j
  unfold physicalPath A2.realField
  congr 1
  funext r
  have he : coordinates (z.1 + EuclideanSpace.single j 1) = coordinates z.1 + Pi.single j 1 := by
    ext i;simp [coordinates,Pi.single_apply,eq_comm]
  rw [he,A2.reconstruction_periodic]

theorem mean_zero_from_coefficient (v : Space → Space) (hv : Continuous v)
    (hc : Statement.fourierCoefficient v 0 = 0) : Statement.cubeIntegral v = 0 := by
  let C := UniformCoefficientsSupport.complexifyCLM
  have hi : IntegrableOn (fun x : Coords => v (coordinates.symm x)) A2.cube :=
    (hv.comp coordinates.symm.continuous).integrableOn_Icc
  have he : C (Statement.cubeIntegral v) = Statement.fourierCoefficient v 0 := by
    rw [UniformCoefficientsSupport.fourier_bridge]
    unfold Statement.cubeIntegral A2.coefficient
    have hchar : ∀ x : Coords, A2.character (-0) x = 1 := by intro x;simp [A2.character,A2.phase]
    simp_rw [hchar,one_smul,← FourierLinearSupport.complexify_eq]
    simpa only [Statement.cube,A2.cube,C] using (C.integral_comp_comm hi).symm
  rw [hc] at he
  ext j
  have hj := congrArg (fun q : CSpace => (q j).re) he
  simpa [C,UniformCoefficientsSupport.complexifyCLM,coordinates] using hj

theorem path_mean {T : ℝ} (w : A1.Path T) (hw : A1.GoodPath w)
    (hs : ContDiffOn ℝ ∞ (physicalPath w) (slab T)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    spatialMean (physicalPath w) t = 0 := by
  apply mean_zero_from_coefficient _ (SliceSupport.smooth_slice T _ hs t ht).continuous
  rw [path_coeff w hw]
  unfold physicalCoefficient
  rw [(eval_good w hw t).1,smul_zero]

theorem time_coefficient (T : ℝ) (hT : 0 < T) (w : A1.Path T)
    (hw : A1.GoodPath w) (hs : ContDiffOn ℝ ∞ (physicalPath w) (slab T))
    (R : Icc (0 : ℝ) T → Frequency → CSpace)
    (hode : ∀ t : Icc (0 : ℝ) T, ∀ k,
      HasDerivWithinAt (fun s => physicalCoefficient (A1.evalPath w s) k)
        (R t k) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) (k : Frequency) :
    Statement.fourierCoefficient (fun x => slabTimePartial T (physicalPath w) (x,t)) k = R t k := by
  have hd := TimeCoefficientSupport.fourier_time_derivative T hT _ hs t t.property k
  have he : (fun s => Statement.fourierCoefficient (fun x => physicalPath w (x,s)) k) =
      fun s => physicalCoefficient (A1.evalPath w s) k := by funext s;exact path_coeff w hw s k
  rw [he] at hd
  have hu := uniqueDiffOn_Icc hT t t.property
  exact (hd.derivWithin hu).symm.trans ((hode t k).derivWithin hu)


theorem reconstruct_from_data (v : Space → Space) (hv : Continuous v)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x)
    (u : H3Vec) (hc : dataMatch v u) (x : Space) :
    A2.realField u (coordinates x) = v x := by
  let F : Coords → CSpace := fun y => UniformCoefficientsSupport.complexifyCLM (v (coordinates.symm y))
  have hF : Continuous F := UniformCoefficientsSupport.complexifyCLM.continuous.comp
    (hv.comp coordinates.symm.continuous)
  have hpF : A2.periodicVector F := by
    intro y j
    have he : coordinates.symm (y + Pi.single j 1) = coordinates.symm y + EuclideanSpace.single j 1 := by
      ext r;simp [coordinates,Pi.single_apply,eq_comm]
    dsimp [F]
    rw [he,hp]
  have hcoeff (k : Frequency) : A2.coefficient F k = physicalCoefficient u k := by
    rw [hc k,UniformCoefficientsSupport.fourier_bridge]
    rfl
  have he : F = A2.reconstruct u := A2.physical_coefficients_unique F (A2.reconstruct u)
    hF (A2.reconstruction_continuous u) hpF (A2.reconstruction_periodic u)
    (fun k => (hcoeff k).trans (A2.coefficient_recovery u k).symm)
  have hx := congrArg (fun q : Coords → CSpace => q (coordinates x)) he
  change UniformCoefficientsSupport.complexifyCLM (v (coordinates.symm (coordinates x))) = _ at hx
  rw [coordinates.symm_apply_apply] at hx
  ext j
  have hj := congrArg (fun q : CSpace => (q j).re) hx
  simpa [UniformCoefficientsSupport.complexifyCLM,A2.realField] using hj.symm

theorem mild_initial (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (u0 : H3Vec) (H w : A1.Path T) (hm : Mild ν u0 H w) :
    w ⟨0,⟨le_rfl,hT.le⟩⟩ = u0 := by
  have he := hm ⟨0,⟨le_rfl,hT.le⟩⟩
  have hheat := (A1.heat_properties ν hν).2.2.2 u0
  simpa [A1.linear,A1.nonlinear,hheat] using he

theorem path_initial (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (v0 : Space → Space) (hv0 : SmoothDatum v0) (u0 : H3Vec) (hc : dataMatch v0 u0)
    (H w : A1.Path T) (hm : Mild ν u0 H w) (x : Space) : physicalPath w (x,0) = v0 x := by
  have he : A1.evalPath w 0 = u0 := by
    rw [A1.evalPath,dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) T from ⟨le_rfl,hT.le⟩)]
    exact mild_initial ν T hν hT u0 H w hm
  change A2.realField (A1.evalPath w 0) (coordinates x) = _
  rw [he]
  exact reconstruct_from_data v0 hv0.smooth.continuous hv0.periodic u0 hc x



theorem zero_from_coefficients (v : Space → Space) (hv : Continuous v)
    (hp : ∀ x j, v (x+EuclideanSpace.single j 1)=v x)
    (hc : ∀ k, Statement.fourierCoefficient v k = 0) (x : Space) : v x = 0 := by
  let C := UniformCoefficientsSupport.complexifyCLM
  let F : Coords → CSpace := fun y => C (v (coordinates.symm y))
  have hF : Continuous F := C.continuous.comp (hv.comp coordinates.symm.continuous)
  have hpF : A2.periodicVector F := by
    intro y j
    have he : coordinates.symm (y+Pi.single j 1) = coordinates.symm y+EuclideanSpace.single j 1 := by
      ext r;simp [coordinates,Pi.single_apply,eq_comm]
    dsimp [F]
    rw [he,hp]
  have he : F = (fun _ : Coords => (0 : CSpace)) := by
    apply A2.physical_coefficients_unique F (fun _ => 0) hF continuous_const hpF (fun _ _ => rfl)
    intro k
    have hk := hc k
    rw [UniformCoefficientsSupport.fourier_bridge] at hk
    simpa only [F,C,FourierLinearSupport.complexify_eq,A2.coefficient,smul_zero,integral_zero] using hk
  have hx := congrArg (fun q : Coords → CSpace => q (coordinates x)) he
  change UniformCoefficientsSupport.complexifyCLM (v (coordinates.symm (coordinates x))) = _ at hx
  rw [coordinates.symm_apply_apply] at hx
  ext j
  have hj := congrArg (fun q : CSpace => (q j).re) hx
  simpa [C,UniformCoefficientsSupport.complexifyCLM] using hj


end JustCheckin.A3.ReconstructedSupport
