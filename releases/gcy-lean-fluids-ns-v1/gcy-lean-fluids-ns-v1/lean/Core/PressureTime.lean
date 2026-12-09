import PressureBasis
import HalfLinePrimitive

                                                                                
noncomputable section
open Set
open scoped ContDiff
namespace JustExploringTime
open JustExploringPressure JustExploringPath

abbrev SpaceTime := Space × ℝ
def times : Set ℝ := Ici 0
def domain : Set SpaceTime := univ ×ˢ times

def slope (p : SpaceTime → ℝ) (t : ℝ) : Space :=
  pressureSlope (fun x => p (x, t))

theorem smooth_slope {p : SpaceTime → ℝ} (hp : ContDiffOn ℝ ∞ p domain) :
    ContDiffOn ℝ ∞ (slope p) times := by
  apply contDiffOn_pi.mpr
  intro j
  have he : ContDiffOn ℝ ∞ (fun t => p (basis j, t)) times :=
    hp.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht => ⟨mem_univ _, ht⟩)
  have hz : ContDiffOn ℝ ∞ (fun t => p (0, t)) times :=
    hp.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht => ⟨mem_univ _, ht⟩)
  exact he.sub hz

theorem smooth_slice {p : SpaceTime → ℝ} (hp : ContDiffOn ℝ ∞ p domain)
    {t : ℝ} (ht : t ∈ times) : ContDiff ℝ ∞ (fun x => p (x, t)) := by
  apply contDiffOn_univ.mp
  exact hp.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x _ => ⟨mem_univ _, ht⟩)

theorem canonical_spacetime_decomposition {p : SpaceTime → ℝ}
    (hp : ContDiffOn ℝ ∞ p domain)
    (hperiod : ∀ t ∈ times, ∀ j x,
      fderiv ℝ (fun y => p (y,t)) (x + basis j) = fderiv ℝ (fun y => p (y,t)) x) :
    ∀ t ∈ times,
      (∀ x, p (x,t) = periodicPart (fun y => p (y,t)) x + affinePart (fun y => p (y,t)) x) ∧
      (∀ j, Function.Periodic (periodicPart (fun y => p (y,t))) (basis j)) := by
  intro t ht
  have hs := (smooth_slice hp ht).differentiable (by simp)
  exact (canonical_decomposition (fun y => p (y,t)) hs (hperiod t ht)).2

theorem path_for_pressure {p : SpaceTime → ℝ} (hp : ContDiffOn ℝ ∞ p domain) :
    ∃ Y : ℝ → Space,
      ContDiffOn ℝ ∞ Y times ∧ Y 0 = 0 ∧ derivWithin Y times 0 = 0 ∧
      ∀ t ∈ times, derivWithin (derivWithin Y times) times t = -slope p t := by
  let Y := normalizationPath (slope p)
  have hs := smooth_slope hp
  exact ⟨Y, normalizationPath_smooth hs, normalizationPath_initial _,
    normalizationPath_initial_speed hs, fun t ht => normalizationPath_acceleration hs ht⟩

end JustExploringTime

#print axioms JustExploringTime.smooth_slope
#print axioms JustExploringTime.smooth_slice
#print axioms JustExploringTime.canonical_spacetime_decomposition
#print axioms JustExploringTime.path_for_pressure
