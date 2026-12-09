import WRCurl
import NSContinuation.H
import NavierStokes.GenericEndpointExtension

/- GCY. Result 32: the periodic potential for forces smooth only on t ≥ 0. A field
smooth on t ≥ 0 has a smooth extension to all times (the strip extension of the
copied tree near t = 0, the field itself for t > 0). The existing potential theorem
needs global smoothness, but the curl condition, periodicity and the mean only on
t ≥ 0, where the extension is the field. This discharges `H_periodic_potential`,
and with it the record's statement H. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace NSLemmas.PotentialExtension
open JustCheckin JustCheckin.Statement NSLemmas.Targets NSContinuation

/-- The field moved to the time-leading strip [-1, 1], centred at t = 1. -/
def stripField (f : Velocity) : ℝ × Space → Space := fun z => f (z.2, z.1 + 1)

theorem stripField_contDiffOn {f : Velocity} (hf : Smooth f) :
    ContDiffOn ℝ ∞ (stripField f) NavierStokes.GenericEndpointExtension.closedStrip :=
  hf.comp (contDiff_snd.prodMk (contDiff_fst.add contDiff_const)).contDiffOn
    (fun z hz => (⟨mem_univ _, by
      show (0 : ℝ) ≤ z.1 + 1
      linarith [hz.1.1]⟩ : (z.2, z.1 + 1) ∈ domain))

/-- The extension: the strip extension for t ≤ 1, the field after. -/
def extend (f : Velocity) (hf : Smooth f) : Velocity := fun z =>
  if z.2 ≤ 1 then
    NavierStokes.GenericEndpointExtension.closedStripExtension (stripField f)
      (stripField_contDiffOn hf) (z.2 - 1, z.1)
  else f z

theorem strip_eq {f : Velocity} (hf : Smooth f) {x : Space} {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    NavierStokes.GenericEndpointExtension.closedStripExtension (stripField f)
      (stripField_contDiffOn hf) (t - 1, x) = f (x, t) := by
  rw [NavierStokes.GenericEndpointExtension.closedStripExtension_eq _
    ⟨⟨by linarith, by linarith⟩, mem_univ _⟩]
  simp [stripField]

theorem extend_eq {f : Velocity} (hf : Smooth f) {z : SpaceTime} (hz : 0 ≤ z.2) :
    extend f hf z = f z := by
  unfold extend
  split_ifs with h
  · exact strip_eq hf hz (by linarith)
  · rfl

theorem extend_contDiff {f : Velocity} (hf : Smooth f) : ContDiff ℝ ∞ (extend f hf) := by
  have hE : ContDiff ℝ ∞ (fun z : SpaceTime =>
      NavierStokes.GenericEndpointExtension.closedStripExtension (stripField f)
        (stripField_contDiffOn hf) (z.2 - 1, z.1)) :=
    (NavierStokes.GenericEndpointExtension.closedStripExtension_contDiff _).comp
      ((contDiff_snd.sub contDiff_const).prodMk contDiff_fst)
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases lt_or_ge z.2 1 with hlt | hge
  · apply hE.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto z).eventually (Iio_mem_nhds hlt)] with y hy
    exact if_pos (le_of_lt hy)
  · have hpos : (0 : ℝ) < z.2 := by linarith
    have hdom : domain ∈ 𝓝 z := by
      filter_upwards [(continuous_snd.tendsto z).eventually (Ioi_mem_nhds hpos)] with y hy
      exact ⟨mem_univ _, le_of_lt hy⟩
    apply (hf.contDiffAt hdom).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto z).eventually (Ioi_mem_nhds hpos)] with y hy
    exact extend_eq hf (le_of_lt hy)

/-- Result 32: the periodic potential for forces smooth on t ≥ 0. -/
theorem periodic_potential : H_periodic_potential := by
  intro f hf hper hc
  have hslice : ∀ t : ℝ, 0 ≤ t → (fun x => extend f hf (x, t)) = fun x => f (x, t) :=
    fun t ht => funext fun x => extend_eq hf (z := (x, t)) ht
  have hper' : Periodic (extend f hf) := by
    intro z hz j
    rw [extend_eq hf (z := (z.1 + EuclideanSpace.single j 1, z.2)) hz.2, extend_eq hf hz.2]
    exact hper z hz j
  have hc' : ∀ z ∈ domain, curlField (extend f hf) z = 0 := by
    intro z hz
    unfold curlField
    rw [hslice z.2 hz.2]
    exact hc z hz
  obtain ⟨φ, hφs, hφp, hφg⟩ :=
    WrittenRows.potential_of_curl_free (extend f hf) (extend_contDiff hf) hper' hc'
  refine ⟨φ, hφs, hφp, fun z hz => ?_⟩
  rw [hφg z hz, extend_eq hf hz.2]
  unfold meanForce
  rw [hslice z.2 hz.2]

/-- The record's statement H, with no premise left. -/
theorem H_holds : NSLemmas.Targets.H := H_conditional_on_periodic_potential periodic_potential

end NSLemmas.PotentialExtension

#print axioms NSLemmas.PotentialExtension.periodic_potential
#print axioms NSLemmas.PotentialExtension.H_holds
