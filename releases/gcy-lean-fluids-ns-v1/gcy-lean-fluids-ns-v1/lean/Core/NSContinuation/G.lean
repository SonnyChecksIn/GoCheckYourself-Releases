import NSContinuation.H
import NSLemmas.Helmholtz

/- GCY. Gauge removal and the zero-extension bridge.
The accelerated translation and zero-energy window remain an explicit premise.
-/
noncomputable section
open Set Filter
open scoped BigOperators ContDiff Topology
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

def timeGauge (p : Pressure) : Pressure := fun z => p (0,z.2)
def normalizedPressure (p : Pressure) : Pressure := fun z => p z - timeGauge p z

theorem smooth_timeGauge {p : Pressure} (hp : Smooth p) : Smooth (timeGauge p) :=
  hp.comp (contDiffOn_const.prodMk contDiffOn_snd) (fun z hz => ⟨mem_univ _,hz.2⟩)

theorem gradient_timeGauge {p : Pressure} (hp : Smooth p) {z : SpaceTime} (hz : z ∈ domain) :
    gradient (timeGauge p) z = 0 := by
  have hd := (hp.differentiableOn (by simp) (0,z.2) ⟨mem_univ _,hz.2⟩).hasFDerivWithinAt
  have hc := hd.comp z ((hasFDerivWithinAt_const (0 : Space) z domain).prodMk
    (hasFDerivWithinAt_snd : HasFDerivWithinAt (fun q : SpaceTime => q.2)
      (ContinuousLinearMap.snd ℝ Space ℝ) domain z))
    (fun q hq => (show ((0 : Space),q.2) ∈ domain from ⟨mem_univ _,hq.2⟩))
  have he : derivative (timeGauge p) z =
    (derivative p (0,z.2)).comp ((0 : SpaceTime →L[ℝ] Space).prod (ContinuousLinearMap.snd ℝ Space ℝ)) :=
    hc.fderivWithin (unique_domain z hz)
  ext i
  simp [gradient,coordinates,«partial»,he,spatialDirection]
  change derivative p (0,z.2) 0 = 0
  exact map_zero _

theorem gauge_preserves_printed {ν : ℝ} {f u : Velocity} {p : Pressure}
    (hsol : PrintedSolution ν f u p) : PrintedSolution ν f u (normalizedPressure p) := by
  refine ⟨hsol.velocity_smooth,hsol.pressure_smooth.sub (smooth_timeGauge hsol.pressure_smooth),
    ?_,hsol.incompressible,hsol.initial_rest,hsol.velocity_periodic⟩
  intro z hz
  have hg := NSLemmas.gradient_sub p (timeGauge p) hsol.pressure_smooth
    (smooth_timeGauge hsol.pressure_smooth) z hz
  change gradient (normalizedPressure p) z = gradient p z - gradient (timeGauge p) z at hg
  unfold JustCheckin.Statement.residual
  rw [hg,gradient_timeGauge hsol.pressure_smooth hz,sub_zero]
  exact hsol.momentum z hz

theorem pressure_constant_slice {p : Pressure} (hp : Smooth p) {t : ℝ} (ht : 0 ≤ t)
    (hgrad : ∀ x, gradient p (x,t) = 0) (x : Space) : p (x,t) = p (0,t) := by
  have hs : Differentiable ℝ (fun y => p (y,t)) :=
    fun y => (NSLemmas.pressure_slice_derivative p hp ht y).differentiableAt
  apply is_const_of_fderiv_eq_zero hs ?_ x 0
  intro y
  apply ContinuousLinearMap.ext
  intro a
  have ha : a = ∑ i : Fin 3, a i • EuclideanSpace.single i 1 := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [ha,map_sum]
  simp only [map_smul]
  have hz (i : Fin 3) : fderiv ℝ (fun y => p (y,t)) y (EuclideanSpace.single i 1) = 0 := by
    rw [NSLemmas.pressure_slice_gradient p hp ht y i,hgrad y]
    rfl
  simp [hz]

def G_translated_zero_window : Prop :=
  ∀ (ν : ℝ) (f : Velocity), 0 < ν → ForceAdmissible f →
    (∃ t0 : ℝ, 0 < t0 ∧ ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ t0 → f z = 0) →
    ∃ (u : Velocity) (p : Pressure) (ε : ℝ), 0 < ε ∧ PrintedSolution ν f u p ∧
      ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ ε → u z = 0 ∧ gradient p z = 0

theorem G_conditional_on_translated_zero_window (hwindow : G_translated_zero_window) : NSLemmas.Targets.G := by
  intro ν f hν hf hzero
  obtain ⟨u,p,ε,hε,hsol,hw⟩ := hwindow ν f hν hf hzero
  refine ⟨u,normalizedPressure p,gauge_preserves_printed hsol,ε,hε,?_⟩
  intro z ht hte
  refine ⟨(hw z ht hte).1,?_⟩
  change p z - p (0,z.2) = 0
  exact sub_eq_zero.mpr (pressure_constant_slice hsol.pressure_smooth ht
    (fun x => (hw (x,z.2) ht hte).2) z.1)

def zeroPast {E : Type*} [Zero E] (F : SpaceTime → E) : SpaceTime → E :=
  fun z => if z.2 < 0 then 0 else F z

theorem zeroPast_smooth_of_zero_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : Smooth F) {ε : ℝ} (hε : 0 < ε)
    (hzero : ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ ε → F z = 0) :
    ContDiff ℝ ∞ (zeroPast F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 < ε
  · have he : zeroPast F =ᶠ[𝓝 z] (fun _ => (0 : E)) := by
      have hn : {q : SpaceTime | q.2 < ε} ∈ 𝓝 z :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds hz
      filter_upwards [hn] with q hq
      unfold zeroPast
      split_ifs with hneg
      · rfl
      · exact hzero q (le_of_not_gt hneg) hq.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have ht : 0 < z.2 := hε.trans_le (le_of_not_gt hz)
    have hn : positiveDomain ∈ 𝓝 z :=
      (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _,ht⟩
    have hd : domain ∈ 𝓝 z := mem_of_superset hn (fun (q : SpaceTime) hq =>
      (show q ∈ domain from ⟨mem_univ _,(show 0 < q.2 from hq.2).le⟩))
    have he : zeroPast F =ᶠ[𝓝 z] F := by
      filter_upwards [hn] with q hq
      simp only [zeroPast,if_neg (not_lt.mpr (show 0 < q.2 from hq.2).le)]
    exact (hF.contDiffAt hd).congr_of_eventuallyEq he

end NSContinuation
