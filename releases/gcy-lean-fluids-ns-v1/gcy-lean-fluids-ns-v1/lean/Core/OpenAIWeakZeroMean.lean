/-
c-closures, 27 Oct 2026. GCY.
OPENAI-WEAK-ZERO-MEAN: the combining step, with the zero-mean-force hypothesis DISCHARGED against the
book's Lean construction theorem (`FullMean.periodic_zero_mean_force`).

What this file proves: for every viscosity there is a force of the construction (the witness of the
forced breakdown with repeating pressure, with zero centred unit-cell integral at every time) for which a
weak periodic competitor with zero mean velocity exists, PROVIDED the used direction of the closing
criterion holds: "a smooth periodic force with zero cell mean has a periodic Leray-Hopf solution from rest
with zero cell mean velocity, finite cell energy and periodic pressure". That hypothesis is the cited
Leray-Hopf existence theorem (periodic data) together with the mean-balance computation. It is NOT proved
here: Mathlib has no Leray-Hopf theory, and the mean balance needs the du Bois-Reymond lemma for weak
time derivatives. It is an explicit hypothesis `LH`, not an axiom.
-/
import FullMean

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace CClosures
open NavierStokes NavierStokes.ProblemStatement

/-- `f` is the construction's witness force at viscosity `ν`: it has the forced-breakdown properties
(no smooth competitor with periodic velocity and periodic pressure), and zero centred unit-cell integral
at every time. -/
def ConstructionWitness (ν : ℝ) (f : VelocityField) : Prop :=
  (∃ (u : VelocityField) (p : PressureField) (K : Set Space),
      PeriodicPaper.CandidateProperties ν u p f K) ∧
  ¬ Nonempty (PeriodicPaper.GlobalSmoothSolution ν f) ∧
  ∀ t : ℝ, (∫ x in PeriodicPaper.fundamentalCube, f (t, x)) = 0

/-- The class of forces to which the cited periodic Leray-Hopf existence theorem applies: smooth, unit
spatial periods, vanishing after a finite time. -/
def SmoothPeriodicForce (f : VelocityField) : Prop :=
  ContDiff ℝ ∞ f ∧ UnitSpatialPeriodsOn (Ici 0) f ∧ CompactFutureTimeSupport f

theorem ConstructionWitness.smoothPeriodic {ν : ℝ} {f : VelocityField}
    (h : ConstructionWitness ν f) : SmoothPeriodicForce f := by
  obtain ⟨⟨u, p, K, hc⟩, -, -⟩ := h
  exact ⟨hc.force_smooth, hc.force_periodic, hc.force_time_support⟩

/-- The zero-mean-force result, in the form the combining step needs (Lean, from the book's theorem). -/
theorem construction_witness_exists (ν : ℝ) (hν : 0 < ν) : ∃ f : VelocityField, ConstructionWitness ν f := by
  obtain ⟨u, p, f, K, hc, hno, hm⟩ := FullMean.periodic_zero_mean_force ν hν
  exact ⟨f, ⟨u, p, K, hc⟩, hno, hm⟩

/-- OPENAI-WEAK-ZERO-MEAN, combining step. `Competitor ν f` stands for: the weak reading (periodic
velocity, strong periodic pressure, zero mean velocity at every time, finite cell energy, zero start) has
a competitor for the force `f` at viscosity `ν`. `LH` is the used direction of the closing criterion
(cited Leray-Hopf existence plus mean balance), stated for the class of smooth unit-periodic forces that vanish after a finite time, at every positive viscosity. Conclusion: the construction's force has a competitor at
its own viscosity, and at every other viscosity (so no member of the construction is one force for all
viscosities). -/
theorem openai_weak_zero_mean_of_LH
    (Competitor : ℝ → VelocityField → Prop)
    (LH : ∀ (ν : ℝ) (f : VelocityField), 0 < ν → SmoothPeriodicForce f →
        (∀ t : ℝ, (∫ x in PeriodicPaper.fundamentalCube, f (t, x)) = 0) → Competitor ν f) :
    ∀ ν : ℝ, 0 < ν → ∃ f : VelocityField, ConstructionWitness ν f ∧ Competitor ν f ∧
      ∀ ν' : ℝ, 0 < ν' → Competitor ν' f := by
  intro ν hν
  obtain ⟨f, hw⟩ := construction_witness_exists ν hν
  exact ⟨f, hw, LH ν f hν hw.smoothPeriodic hw.2.2, fun ν' hν' => LH ν' f hν' hw.smoothPeriodic hw.2.2⟩

end CClosures
