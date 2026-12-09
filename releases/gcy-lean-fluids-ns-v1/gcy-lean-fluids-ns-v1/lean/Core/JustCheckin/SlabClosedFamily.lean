                                              
                                                                  
                                                                       
                                                            
                                                                    
                                                                    
import JustCheckin.SlabDefinitions
import JustCheckin.SlabUniformCoefficients

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace JustCheckin.A3.ClosedFamilySupport
open JustCheckin
variable {ι β E : Type*} [Fintype β] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_of_closed_derivative_family (T : ℝ) (hT : 0 < T)
    (F : ι → SpaceTime → E) (next : ι → β → ι)
    (L : β → E →L[ℝ] (SpaceTime →L[ℝ] E))
    (hderiv : ∀ i z, z ∈ slab T → HasFDerivWithinAt (F i)
      (∑ j : β, L j (F (next i j) z)) (slab T) z) :
    ∀ i, ContDiffOn ℝ ∞ (F i) (slab T) := by
  have hu := UniformCoefficientsSupport.slab_unique T hT
  have hnat : ∀ n : ℕ, ∀ i, ContDiffOn ℝ n (F i) (slab T) := by
    intro n
    induction n with
    | zero =>
        intro i
        rw [Nat.cast_zero,contDiffOn_zero]
        exact fun z hz => (hderiv i z hz).continuousWithinAt
    | succ n ih =>
        intro i
        rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hu]
        refine ⟨fun z hz => (hderiv i z hz).differentiableWithinAt,
          fun h => by simp at h, ?_⟩
        have hs : ContDiffOn ℝ n (fun z => ∑ j : β, L j (F (next i j) z)) (slab T) :=
          ContDiffOn.sum (fun j _ => (L j).contDiff.comp_contDiffOn (ih (next i j)))
        exact hs.congr (fun z hz => (hderiv i z hz).fderivWithin (hu z hz))
  intro i
  exact contDiffOn_infty.mpr (fun n => hnat n i)

end JustCheckin.A3.ClosedFamilySupport
