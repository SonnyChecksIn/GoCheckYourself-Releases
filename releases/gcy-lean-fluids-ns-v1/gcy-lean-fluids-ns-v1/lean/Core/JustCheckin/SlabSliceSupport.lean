                                              
                                                              
                                                          
                                                                    
                                                                  
                                        
import JustCheckin.SlabDefinitions

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace JustCheckin.A3.SliceSupport
open JustCheckin

theorem slab_unique (T : ℝ) (hT : 0 < T) : UniqueDiffOn ℝ (slab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

theorem smooth_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F (slab T))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ContDiff ℝ ∞ (fun x : Space => F (x,t)) := by
  have hm : MapsTo (fun x : Space => (x,t)) univ (slab T) :=
    fun _ _ => ⟨Set.mem_univ _,ht⟩
  exact contDiffOn_univ.mp (hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn hm)

theorem slice_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F (slab T))
    (z : SpaceTime) (hz : z ∈ slab T) (v : Space) :
    fderiv ℝ (fun x : Space => F (x,z.2)) z.1 v = slabDerivative T F z (v,0) := by
  have hFz := ((hF z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hmap : ∀ᶠ x : Space in 𝓝 z.1, (x,z.2) ∈ slab T :=
    Eventually.of_forall (fun _ => ⟨Set.mem_univ _,hz.2⟩)
  have hd := hFz.comp_hasFDerivAt z.1
    ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)) hmap
  have he := hd.fderiv
  simp only [Function.comp_def] at he
  rw [he]
  rfl

theorem slice_periodic {E : Type*}
    (T : ℝ) (F : SpaceTime → E) (hF : PeriodicOn T F)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ x j, F (x + EuclideanSpace.single j 1,t) = F (x,t) :=
  fun x j => hF (x,t) ⟨Set.mem_univ _,ht⟩ j

theorem reconstructed_complex (u : H3Vec) (hu : GoodCoefficients u) (x : Coords) :
    Statement.complexify (A2.realField u x) = A2.reconstruct u x := by
  ext j
  change (((A2.reconstruct u x j).re : ℝ) : ℂ) = A2.reconstruct u x j
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    have he := congrArg Complex.im (A2.reconstruction_real u hu x j)
    change -(A2.reconstruct u x j).im = (A2.reconstruct u x j).im at he
    linarith

end JustCheckin.A3.SliceSupport
