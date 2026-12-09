                                              
                                                                  
                                                                 
                                                                   
                                                                           
                           
import JustCheckin.SlabDefinitions
import JustCheckin.SlabFourierLinearSupport
import JustCheckin.SlabUniformCoefficients
import JustCheckin.SlabSliceSupport

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace JustCheckin.A3.SpatialSupport
open JustCheckin Statement
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivative_smooth (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) : ContDiffOn ℝ ∞ (slabDerivative T F) (slab T) :=
  hF.fderivWithin (UniformCoefficientsSupport.slab_unique T hT) (m := ∞) (by simp)

theorem derivative_periodic (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) (hp : PeriodicOn T F) : PeriodicOn T (slabDerivative T F) := by
  intro z hz j
  have hSa : ∀ w ∈ slab T, w + (EuclideanSpace.single j 1,(0 : ℝ)) ∈ slab T := by
    intro w hw;exact ⟨Set.mem_univ _,by simpa using hw.2⟩
  have hpp : ∀ w ∈ slab T, F (w + (EuclideanSpace.single j 1,(0 : ℝ))) = F w := by
    intro w hw
    have he : w + (EuclideanSpace.single j 1,(0 : ℝ)) = (w.1+EuclideanSpace.single j 1,w.2) := by
      ext <;> simp
    rw [he];exact hp w hw j
  have hd := UniformCoefficientsSupport.fderivWithin_periodic (slab T)
    (UniformCoefficientsSupport.slab_unique T hT) _ hSa F
    (hF.differentiableOn (by simp)) hpp z hz
  have he : z + (EuclideanSpace.single j 1,(0 : ℝ)) = (z.1+EuclideanSpace.single j 1,z.2) := by
    ext <;> simp
  rw [he] at hd
  exact hd

theorem partial_smooth (T : ℝ) (hT : 0 < T) (j : Fin 3) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) : ContDiffOn ℝ ∞ (slabPartial T j F) (slab T) :=
  (derivative_smooth T hT F hF).clm_apply contDiffOn_const

theorem partial_periodic (T : ℝ) (hT : 0 < T) (j : Fin 3) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) (hp : PeriodicOn T F) : PeriodicOn T (slabPartial T j F) := by
  intro z hz i
  unfold slabPartial
  rw [derivative_periodic T hT F hF hp z hz i]

theorem partial_coefficient (T : ℝ) (hT : 0 < T) (v : Velocity)
    (hv : ContDiffOn ℝ ∞ v (slab T)) (hp : PeriodicOn T v)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 3) (k : Frequency) :
    Statement.fourierCoefficient (fun x => slabPartial T j v (x,t)) k =
      A2.frequencyFactor k j • Statement.fourierCoefficient (fun x => v (x,t)) k := by
  let C := UniformCoefficientsSupport.complexifyCLM
  let F : Coords → CSpace := fun x => C (v (coordinates.symm x,t))
  have hs := SliceSupport.smooth_slice T v hv t ht
  have hF : ContDiff ℝ ∞ F := C.contDiff.comp (hs.comp coordinates.symm.contDiff)
  have hpF : A2.periodicVector F := by
    intro x i
    have he : coordinates.symm (x+Pi.single i 1) = coordinates.symm x+EuclideanSpace.single i 1 := by
      ext r;simp [coordinates]
    dsimp [F]
    rw [he,hp (coordinates.symm x,t) ⟨Set.mem_univ _,ht⟩ i]
  have hd (x : Coords) : fderiv ℝ F x (Pi.single j 1) = C (slabPartial T j v (coordinates.symm x,t)) := by
    have he := C.hasFDerivAt.comp x
      ((hs.differentiable (by norm_num) (coordinates.symm x)).hasFDerivAt.comp x
        coordinates.symm.hasFDerivAt)
    have he' : HasFDerivAt F (C.comp
        ((fderiv ℝ (fun y : Space => v (y,t)) (coordinates.symm x)).comp
          coordinates.symm.toContinuousLinearMap)) x := he
    rw [he'.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
    have hdir : coordinates.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by
      ext r;simp [coordinates]
    rw [hdir,SliceSupport.slice_fderiv T v hv (coordinates.symm x,t) ⟨Set.mem_univ _,ht⟩]
    rfl
  have he := A2.physical_coefficient_derivative F hF hpF j k
  simp_rw [hd] at he
  simpa only [UniformCoefficientsSupport.fourier_bridge,A2.frequencyFactor,F,C,FourierLinearSupport.complexify_eq] using he

theorem advection_smooth (T : ℝ) (hT : 0 < T) (u v : Velocity)
    (hu : ContDiffOn ℝ ∞ u (slab T)) (hv : ContDiffOn ℝ ∞ v (slab T)) :
    ContDiffOn ℝ ∞ (slabAdvection T u v) (slab T) :=
  (derivative_smooth T hT v hv).clm_apply (hu.prodMk contDiffOn_const)

theorem advection_periodic (T : ℝ) (hT : 0 < T) (u v : Velocity)
    (hv : ContDiffOn ℝ ∞ v (slab T)) (hpu : PeriodicOn T u) (hpv : PeriodicOn T v) :
    PeriodicOn T (slabAdvection T u v) := by
  intro z hz j
  unfold slabAdvection
  rw [derivative_periodic T hT v hv hpv z hz j,hpu z hz j]


theorem coefficient_sum (v : Fin 3 → Space → Space) (hv : ∀ j, Continuous (v j)) (k : Frequency) :
    Statement.fourierCoefficient (fun x => ∑ j : Fin 3, v j x) k =
      ∑ j : Fin 3, Statement.fourierCoefficient (v j) k := by
  simp_rw [UniformCoefficientsSupport.fourier_bridge]
  unfold A2.coefficient
  simp_rw [← FourierLinearSupport.complexify_eq,map_sum,Finset.smul_sum]
  apply integral_finset_sum
  intro j _
  exact ((A2.character_properties (-k)).2.smul
    (UniformCoefficientsSupport.complexifyCLM.continuous.comp
      ((hv j).comp coordinates.symm.continuous))).integrableOn_Icc

theorem laplacian_smooth (T : ℝ) (hT : 0 < T) (v : Velocity)
    (hv : ContDiffOn ℝ ∞ v (slab T)) : ContDiffOn ℝ ∞ (slabLaplacian T v) (slab T) :=
  ContDiffOn.sum (fun j _ => partial_smooth T hT j _ (partial_smooth T hT j v hv))

theorem laplacian_periodic (T : ℝ) (hT : 0 < T) (v : Velocity)
    (hv : ContDiffOn ℝ ∞ v (slab T)) (hp : PeriodicOn T v) : PeriodicOn T (slabLaplacian T v) := by
  intro z hz l
  unfold slabLaplacian
  apply Finset.sum_congr rfl
  intro j _
  exact partial_periodic T hT j _ (partial_smooth T hT j v hv)
    (partial_periodic T hT j v hv hp) z hz l

theorem frequency_square_sum (k : Frequency) :
    (∑ j : Fin 3, A2.frequencyFactor k j * A2.frequencyFactor k j) =
      (-(4 * Real.pi^2 * kSq k : ℝ) : ℂ) := by
  have hterm (j : Fin 3) : A2.frequencyFactor k j * A2.frequencyFactor k j =
      ((-4 : ℂ) * (Real.pi : ℂ)^2) * (k j : ℂ)^2 := by
    unfold A2.frequencyFactor
    calc
      _ = 4 * (Real.pi : ℂ)^2 * Complex.I^2 * (k j : ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq];ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  unfold kSq
  push_cast
  ring

theorem laplacian_coefficient (T : ℝ) (hT : 0 < T) (v : Velocity)
    (hv : ContDiffOn ℝ ∞ v (slab T)) (hp : PeriodicOn T v)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (k : Frequency) :
    Statement.fourierCoefficient (fun x => slabLaplacian T v (x,t)) k =
      (-(4 * Real.pi^2 * kSq k : ℝ) : ℂ) • Statement.fourierCoefficient (fun x => v (x,t)) k := by
  unfold slabLaplacian
  rw [coefficient_sum (fun j x => slabPartial T j (slabPartial T j v) (x,t))
    (fun j => (SliceSupport.smooth_slice T _
      (partial_smooth T hT j _ (partial_smooth T hT j v hv)) t ht).continuous)]
  have he (j : Fin 3) := partial_coefficient T hT (slabPartial T j v)
    (partial_smooth T hT j v hv) (partial_periodic T hT j v hv hp) t ht j k
  simp_rw [he,partial_coefficient T hT v hv hp t ht,smul_smul]
  rw [← Finset.sum_smul,frequency_square_sum]

theorem time_smooth (T : ℝ) (hT : 0 < T) (v : Velocity)
    (hv : ContDiffOn ℝ ∞ v (slab T)) : ContDiffOn ℝ ∞ (slabTimePartial T v) (slab T) :=
  (derivative_smooth T hT v hv).clm_apply contDiffOn_const

theorem time_periodic (T : ℝ) (hT : 0 < T) (v : Velocity)
    (hv : ContDiffOn ℝ ∞ v (slab T)) (hp : PeriodicOn T v) : PeriodicOn T (slabTimePartial T v) := by
  intro z hz j
  unfold slabTimePartial
  rw [derivative_periodic T hT v hv hp z hz j]


end JustCheckin.A3.SpatialSupport
