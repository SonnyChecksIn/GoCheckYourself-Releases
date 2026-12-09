                                              
                                                     
                                                          
                                                                    
                                     
                                                                              
                                                                               
                           
import JustCheckin.SlabDefinitions
import JustCheckin.SlabModeSupport
import JustCheckin.SlabUniformCoefficients

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff BigOperators Topology
namespace JustCheckin.A3.TimeIntegralSupport
open JustCheckin Statement
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem time_partial_smooth (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) : ContDiffOn ℝ ∞ (slabTimePartial T F) (slab T) :=
  (hF.fderivWithin (UniformCoefficientsSupport.slab_unique T hT) (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem slice_derivative (T : ℝ) (F : SpaceTime → E) (hF : DifferentiableOn ℝ F (slab T))
    (x : Space) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => F (x,s)) (slabTimePartial T F (x,t)) (Icc (0 : ℝ) T) t := by
  have h1 := (hF (x,t) ⟨Set.mem_univ _,ht⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => ((x,s) : SpaceTime)) ((0 : Space),(1 : ℝ)) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_const t (Icc (0 : ℝ) T) x).prodMk (hasDerivWithinAt_id t (Icc (0 : ℝ) T))
  exact h1.comp_hasDerivWithinAt t h2 (fun s hs => ⟨Set.mem_univ _,hs⟩)

theorem clamped_continuous (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContinuousOn F (slab T)) :
    Continuous (fun p : Coords × ℝ => F (coordinates.symm p.1,(ModeSupport.clamp T hT.le p.2 : ℝ))) := by
  apply hF.comp_continuous
  · exact (coordinates.symm.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp ((ModeSupport.clamp_continuous T hT.le).comp continuous_snd))
  · intro p
    exact ⟨Set.mem_univ _,(ModeSupport.clamp T hT.le p.2).property⟩

theorem parameter_integral_continuous (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContinuousOn F (slab T)) : Continuous (fun t : ℝ =>
      ∫ x in Statement.cube, F (coordinates.symm x,(ModeSupport.clamp T hT.le t : ℝ))) := by
  let Φ : ℝ → Coords → E := fun t x =>
    F (coordinates.symm x,(ModeSupport.clamp T hT.le t : ℝ))
  have hc : Continuous (Function.uncurry Φ) :=
    (clamped_continuous T hT F hF).comp (continuous_snd.prodMk continuous_fst)
  exact continuous_parametric_integral_of_continuous hc isCompact_Icc

theorem integral_swap (K : Coords × ℝ → E) (hK : Continuous K) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x in Statement.cube, ∫ r in (0 : ℝ)..s, K (x,r)) =
      ∫ r in (0 : ℝ)..s, ∫ x in Statement.cube, K (x,r) := by
  simp_rw [intervalIntegral.integral_of_le hs]
  apply integral_integral_swap
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hcomp : IsCompact (Statement.cube ×ˢ Icc (0 : ℝ) s) := isCompact_Icc.prod isCompact_Icc
  exact (hK.continuousOn.integrableOn_compact hcomp).mono_set
    (prod_mono subset_rfl Ioc_subset_Icc_self)

theorem integral_ftc (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    (∫ x in Statement.cube, F (coordinates.symm x,s)) =
      (∫ x in Statement.cube, F (coordinates.symm x,0)) +
        ∫ r in (0 : ℝ)..s, ∫ x in Statement.cube,
          slabTimePartial T F (coordinates.symm x,(ModeSupport.clamp T hT.le r : ℝ)) := by
  have hd : DifferentiableOn ℝ F (slab T) := hF.differentiableOn (by simp)
  have hGc : ContinuousOn (slabTimePartial T F) (slab T) := (time_partial_smooth T hT F hF).continuousOn
  have hK := clamped_continuous T hT _ hGc
  have hclamp (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : (ModeSupport.clamp T hT.le r : ℝ) = r := by
    simp only [ModeSupport.clamp,min_eq_right hr.2,max_eq_right hr.1]
  have hpt (x : Coords) : F (coordinates.symm x,s) - F (coordinates.symm x,0) =
      ∫ r in (0 : ℝ)..s, slabTimePartial T F (coordinates.symm x,(ModeSupport.clamp T hT.le r : ℝ)) := by
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
    · intro r hr
      exact (slice_derivative T F hd _ r ⟨hr.1,hr.2.trans hs.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc le_rfl hs.2)
    · intro r hr
      have hrT : r ∈ Ioo (0 : ℝ) T := ⟨hr.1,hr.2.trans_le hs.2⟩
      have hh := (slice_derivative T F hd (coordinates.symm x) r ⟨hrT.1.le,hrT.2.le⟩).hasDerivAt
        (Icc_mem_nhds hrT.1 hrT.2)
      rw [hclamp r ⟨hrT.1.le,hrT.2.le⟩]
      exact hh.hasDerivWithinAt
    · exact (hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      IntegrableOn (fun x : Coords => F (coordinates.symm x,t)) Statement.cube := by
    have hc : Continuous (fun x : Coords => F (coordinates.symm x,t)) :=
      hF.continuousOn.comp_continuous (by fun_prop) (fun _ => ⟨Set.mem_univ _,ht⟩)
    exact hc.integrableOn_Icc
  have hswap := integral_swap _ hK s hs.1
  have he : (∫ x in Statement.cube, F (coordinates.symm x,s)) -
      (∫ x in Statement.cube, F (coordinates.symm x,0)) =
        ∫ r in (0 : ℝ)..s, ∫ x in Statement.cube,
          slabTimePartial T F (coordinates.symm x,(ModeSupport.clamp T hT.le r : ℝ)) := by
    rw [← integral_sub (hint s hs) (hint 0 ⟨le_rfl,hT.le⟩)]
    simp_rw [hpt]
    exact hswap
  rw [← he,add_sub_cancel]

theorem integral_derivative (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => Statement.cubeIntegral (fun x => F (x,s)))
      (Statement.cubeIntegral (fun x => slabTimePartial T F (x,t))) (Icc (0 : ℝ) T) t := by
  have hGc := (time_partial_smooth T hT F hF).continuousOn
  let H : ℝ → E := fun r => ∫ x in Statement.cube,
    slabTimePartial T F (coordinates.symm x,(ModeSupport.clamp T hT.le r : ℝ))
  have hH : Continuous H := parameter_integral_continuous T hT _ hGc
  have hD : HasDerivAt (fun s => (∫ x in Statement.cube, F (coordinates.symm x,0)) +
      ∫ r in (0 : ℝ)..s, H r) (H t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable _ _)
      (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt).const_add _
  have hHt : H t = Statement.cubeIntegral (fun x => slabTimePartial T F (x,t)) := by
    have hc : (ModeSupport.clamp T hT.le t : ℝ) = t := by
      simp only [ModeSupport.clamp,min_eq_right ht.2,max_eq_right ht.1]
    simp only [H,hc]
    rfl
  rw [← hHt]
  exact hD.hasDerivWithinAt.congr (fun s hs => integral_ftc T hT F hF s hs)
    (integral_ftc T hT F hF t ht)

end JustCheckin.A3.TimeIntegralSupport
