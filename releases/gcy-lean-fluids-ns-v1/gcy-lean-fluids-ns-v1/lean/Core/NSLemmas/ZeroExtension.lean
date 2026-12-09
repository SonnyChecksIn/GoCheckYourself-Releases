import NSLemmas.InitialObstructions
import Mathlib.Analysis.Calculus.FDeriv.Congr

/- GCY. Smooth zero extension of BOTH u and p.
This proves the initial force obstruction, not admissibility of every printed witness. -/
noncomputable section
open Set
open scoped ContDiff
namespace NSLemmas
open JustCheckin JustCheckin.Statement

section Flat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zero_on_past_boundary (F : SpaceTime → E) (hF : Continuous F)
    (hz : ∀ z : SpaceTime, z.2 < 0 → F z = 0) (x : Space) : F (x,0) = 0 := by
  have he : EqOn F (fun _ => 0) ((univ : Set Space) ×ˢ Iio (0 : ℝ)) := by
    intro z h
    exact hz z h.2
  apply he.closure hF continuous_const
  simp [closure_prod_eq]

theorem fderiv_zero_on_past (F : SpaceTime → E)
    (hz : ∀ z : SpaceTime, z.2 < 0 → F z = 0) (z : SpaceTime) (ht : z.2 < 0) :
    fderiv ℝ F z = 0 := by
  have he : F =ᶠ[nhds z] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds ht] with w hw
    exact hz w hw
  rw [he.fderiv_eq]
  simp

theorem flat_fderiv_boundary (F : SpaceTime → E) (hF : ContDiff ℝ ∞ F)
    (hz : ∀ z : SpaceTime, z.2 < 0 → F z = 0) (x : Space) :
    fderiv ℝ F (x,0) = 0 := by
  exact zero_on_past_boundary (fderiv ℝ F) (hF.continuous_fderiv (by simp))
    (fderiv_zero_on_past F hz) x

theorem flat_within_derivative_boundary (F : SpaceTime → E) (hF : ContDiff ℝ ∞ F)
    (hz : ∀ z : SpaceTime, z.2 < 0 → F z = 0) (x : Space) : derivative F (x,0) = 0 := by
  have hu : UniqueDiffOn ℝ domain := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  change fderivWithin ℝ F domain (x,0) = 0
  rw [(hF.differentiable (by simp) (x,0)).fderivWithin (hu _ (by simp [domain]))]
  exact flat_fderiv_boundary F hF hz x

theorem flat_second_partial_boundary (F : SpaceTime → E) (hF : ContDiff ℝ ∞ F)
    (hz : ∀ z : SpaceTime, z.2 < 0 → F z = 0) (x : Space) (i : Fin 3) :
    «partial» i («partial» i F) (x,0) = 0 := by
  let G : SpaceTime → E := fun z => fderiv ℝ F z (spatialDirection i)
  have hG : ContDiff ℝ ∞ G := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hGzero : ∀ z : SpaceTime, z.2 < 0 → G z = 0 := by
    intro z ht
    simp [G, fderiv_zero_on_past F hz z ht]
  have hu : UniqueDiffOn ℝ domain := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have he : EqOn («partial» i F) G domain := by
    intro z hzd
    unfold «partial» derivative
    rw [(hF.differentiable (by simp) z).fderivWithin (hu z hzd)]
  have hc : fderivWithin ℝ («partial» i F) domain (x,0) =
      fderivWithin ℝ G domain (x,0) :=
    fderivWithin_congr' he (show (x,0) ∈ domain from by simp [domain])
  change (fderivWithin ℝ («partial» i F) domain (x,0)) (spatialDirection i) = 0
  rw [hc]
  change derivative G (x,0) (spatialDirection i) = 0
  rw [flat_within_derivative_boundary G hG hGzero x]
  rfl

end Flat

/-- D3(b), the full obstruction from smooth zero extensions and the book residual. -/
theorem D3b_zero_extension_force_zero (ν : ℝ) (f u : Velocity) (p : Pressure)
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p)
    (huzero : ∀ z : SpaceTime, z.2 < 0 → u z = 0)
    (hpzero : ∀ z : SpaceTime, z.2 < 0 → p z = 0)
    (hmom : ∀ z ∈ domain, JustCheckin.Statement.residual ν f u p z = 0) :
    ∀ x : Space, f (x,0) = 0 := by
  intro x
  have hd := flat_within_derivative_boundary u hu huzero x
  have hpd := flat_within_derivative_boundary p hp hpzero x
  apply D3b_flat_jets_force_zero ν f u p x (hmom _ (by simp [domain]))
  · simp [timePartial, hd]
  · exact hd
  · exact Finset.sum_eq_zero (fun i _ => flat_second_partial_boundary u hu huzero x i)
  · ext i
    simp [gradient, «partial», hpd, coordinates]

end NSLemmas
