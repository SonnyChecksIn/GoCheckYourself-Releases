import NSContinuation.E
import HalfLinePrimitive
import JustCheckin.EscapeReplayQuant

/- GCY. H's missing potential is explicit. -/
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets

def H_periodic_potential : Prop :=
  ∀ f : Velocity, Smooth f → Periodic f → (∀ z ∈ domain, curlField f z = 0) →
    ∃ φ : Pressure, Smooth φ ∧ Periodic φ ∧
      ∀ z ∈ domain, gradient φ z = f z - meanForce f z.2

def uniformPrimitive (m : ℝ → Space) : Velocity := fun z => JustExploringPath.primitive m z.2

theorem uniformPrimitive_smooth {m : ℝ → Space} (hm : ContDiffOn ℝ ∞ m (Ici 0)) :
    Smooth (uniformPrimitive m) :=
  (JustExploringPath.smooth_primitive hm).comp contDiffOn_snd (fun z hz => hz.2)

theorem uniformPrimitive_derivative {m : ℝ → Space} (hm : ContDiffOn ℝ ∞ m (Ici 0))
    {z : SpaceTime} (hz : z ∈ domain) :
    derivative (uniformPrimitive m) z =
      (ContinuousLinearMap.snd ℝ Space ℝ).smulRight (m z.2) := by
  have hd := (JustExploringPath.primitive_hasDerivAt hm.continuousOn z.2).hasFDerivAt.comp z
    hasFDerivAt_snd
  have he := hd.hasFDerivWithinAt.fderivWithin (unique_domain z hz)
  change fderivWithin ℝ (JustExploringPath.primitive m ∘ Prod.snd) domain z = _
  rw [he]
  apply ContinuousLinearMap.ext
  intro v
  simp [JustExploringPath.extension,max_eq_left (show 0 ≤ z.2 from hz.2)]

theorem uniformPrimitive_laplacian {m : ℝ → Space} (hm : ContDiffOn ℝ ∞ m (Ici 0))
    {z : SpaceTime} (hz : z ∈ domain) : laplacian (uniformPrimitive m) z = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he : EqOn («partial» i (uniformPrimitive m)) (fun _ => (0 : Space)) domain := by
    intro q hq
    simp [«partial»,uniformPrimitive_derivative hm hq,spatialDirection]
  exact (D_congr he hz (spatialDirection i)).trans (D_const 0 _ _)

theorem uniformPrimitive_solution (ν : ℝ) (f : Velocity) (φ : Pressure)
    (hm : ContDiffOn ℝ ∞ (meanForce f) (Ici 0)) (hφ : Smooth φ)
    (hgrad : ∀ z ∈ domain, gradient φ z = f z - meanForce f z.2) :
    PrintedSolution ν f (uniformPrimitive (meanForce f)) φ := by
  refine ⟨uniformPrimitive_smooth hm,hφ,?_,?_,?_,?_⟩
  · intro z hz
    unfold JustCheckin.Statement.residual timePartial
    rw [uniformPrimitive_derivative hm hz,uniformPrimitive_laplacian hm hz,hgrad z hz]
    simp [timeDirection] <;> abel
  · intro z hz
    unfold divergence
    apply Finset.sum_eq_zero
    intro i _
    simp [«partial»,uniformPrimitive_derivative hm hz,spatialDirection]
  · intro x
    exact JustExploringPath.primitive_zero (meanForce f)
  · intro z hz j
    rfl

theorem H_conditional_on_periodic_potential (hpot : H_periodic_potential) : NSLemmas.Targets.H := by
  intro ν f hν hf hno
  by_contra hn
  push_neg at hn
  obtain ⟨φ,hφ,hper,hgrad⟩ := hpot f hf.force_smooth hf.force_periodic hn
  have hm : ContDiffOn ℝ ∞ (meanForce f) (Ici 0) :=
    JustCheckin.A3.cubeIntegral_time_contDiffOn f hf.force_smooth
  exact hno ⟨uniformPrimitive (meanForce f),φ,uniformPrimitive_solution ν f φ hm hφ hgrad,hper⟩

end NSContinuation
