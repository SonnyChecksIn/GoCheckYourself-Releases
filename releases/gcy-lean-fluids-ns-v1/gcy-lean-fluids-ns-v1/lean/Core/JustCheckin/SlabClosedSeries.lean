                                              
                                                              
                                                          
                                                                    
                                                           
                                                 
import JustCheckin.SlabDefinitions
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace JustCheckin.A3.ClosedSeriesSupport
open JustCheckin

theorem derivative_on_closed_slab
    (T : ℝ) (hT : 0 < T)
    (f : Frequency → SpaceTime → ℂ)
    (f' : Frequency → SpaceTime → SpaceTime →L[ℝ] ℂ)
    (u v : Frequency → ℝ) (hu : Summable u) (hv : Summable v)
    (hf : ∀ k, ContinuousOn (f k) (slab T))
    (hf' : ∀ k, ContinuousOn (f' k) (slab T))
    (hdf : ∀ k z, z ∈ univ ×ˢ Ioo (0 : ℝ) T → HasFDerivAt (f k) (f' k z) z)
    (hb : ∀ k z, z ∈ slab T → ‖f k z‖ ≤ u k)
    (hb' : ∀ k z, z ∈ slab T → ‖f' k z‖ ≤ v k)
    (z : SpaceTime) (hz : z ∈ slab T) :
    HasFDerivWithinAt (fun q => ∑' k, f k q) (∑' k, f' k z) (slab T) z := by
  let S : Set SpaceTime := univ ×ˢ Ioo (0 : ℝ) T
  let F (q : SpaceTime) : ℂ := ∑' k, f k q
  let G (q : SpaceTime) : SpaceTime →L[ℝ] ℂ := ∑' k, f' k q
  have hsub : S ⊆ slab T := fun _ hq => ⟨Set.mem_univ _, hq.2.1.le, hq.2.2.le⟩
  have hopen : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hconv : Convex ℝ S := convex_univ.prod (convex_Ioo 0 T)
  have hclosure : closure S = slab T := by
    dsimp only [S, slab]
    rw [closure_prod_eq, closure_univ, closure_Ioo hT.ne]
  have hFc : ContinuousOn F (slab T) := continuousOn_tsum hf hu hb
  have hGc : ContinuousOn G (slab T) := continuousOn_tsum hf' hv hb'
  have hsum (q : SpaceTime) (hq : q ∈ slab T) : Summable (fun k => f k q) :=
    Summable.of_norm_bounded hu (fun k => hb k q hq)
  have hder (q : SpaceTime) (hq : q ∈ S) : HasFDerivAt F (G q) q := by
    exact hasFDerivAt_tsum_of_isPreconnected hv hopen hconv.isPreconnected
      hdf (fun k r hr => hb' k r (hsub hr)) hq (hsum q (hsub hq)) hq
  have hcont : ∀ q ∈ closure S, ContinuousWithinAt F S q := by
    intro q hq
    exact (hFc q (hclosure ▸ hq)).mono hsub
  have hlim : Tendsto (fun q => fderiv ℝ F q) (𝓝[S] z) (𝓝 (G z)) := by
    have he : (fun q => fderiv ℝ F q) =ᶠ[𝓝[S] z] G := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hder q hq).fderiv
    exact ((hGc z hz).mono hsub).congr' he.symm
  have hd := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun q hq => (hder q hq).differentiableAt.differentiableWithinAt)
    hconv hopen hcont hlim
  rw [hclosure] at hd
  exact hd

end JustCheckin.A3.ClosedSeriesSupport
