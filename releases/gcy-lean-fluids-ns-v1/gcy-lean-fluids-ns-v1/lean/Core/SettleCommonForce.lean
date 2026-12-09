/-
c-closures, 27 Oct 2026. GCY.
The group "one force for every viscosity" of alternative (C), stated against the book's Lean
definitions of Clay's whole-space clauses (NavierStokes.Comparator: conditions (4), (5), (1)-(3), (6), (7)).

Two readings of "one force for every viscosity":
  CommonPair                 : one start AND one force serve every viscosity;
  CommonForceDependentStart  : one force, the start may depend on the viscosity.

What is proved here (core logic + the book's definitions, no new axioms):
  * CommonPair holds exactly when large-viscosity existence (LVE) fails.  LVE itself is NOT proved
    here: it is a classical small-data theorem (cited), whose proof needs Sobolev theory that Mathlib lacks.
  * If CommonForceDependentStart FAILS, then the unforced problem is regular at some viscosity for every
    decaying start (alternative (A) answered "yes").  So that reading cannot be NOT MET without
    solving the classical (A) question.
  * The cited proof in the old row (the displayed viscosity-scaled family is not a common force).
-/
import NavierStokes.ComparatorDefinitions
import EnergyAE

noncomputable section
open NavierStokes.Comparator Set
open scoped ContDiff

namespace CClosures

/-- Clay's solution class on all of space (conditions (1)-(3), (6), (7)), at viscosity `ν`. -/
abbrev Sol (ν : ℝ) (u₀ : R3 → R3) (f : R3 → ℝ → R3) : Prop :=
  ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ), NavierStokesExistenceAndSmoothnessRn ν u₀ f v p

/-- Reading 1: ONE start and ONE force for every viscosity, with no solution at any viscosity. -/
def CommonPair : Prop :=
  ∃ (u₀ : R3 → R3) (f : R3 → ℝ → R3),
    InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧ ∀ ν : ℝ, 0 < ν → ¬ Sol ν u₀ f

/-- Reading 2: ONE force for every viscosity; the start may be chosen for each viscosity. -/
def CommonForceDependentStart : Prop :=
  ∃ f : R3 → ℝ → R3, ForceConditionDecay f ∧
    ∀ ν : ℝ, 0 < ν → ∃ u₀ : R3 → R3, InitialVelocityConditionDecay u₀ ∧ ¬ Sol ν u₀ f

/-- Large-viscosity existence on all of space: every start and force of the printed classes has a
global smooth bounded-energy solution at SOME viscosity. (Classical small-data theory; not proved here.) -/
def LargeViscosityExistence : Prop :=
  ∀ (u₀ : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionDecay u₀ → ForceConditionDecay f →
    ∃ ν : ℝ, 0 < ν ∧ Sol ν u₀ f

/-- Reading 1 is exactly the failure of large-viscosity existence. -/
theorem commonPair_iff_not_LVE : CommonPair ↔ ¬ LargeViscosityExistence := by
  unfold CommonPair LargeViscosityExistence
  constructor
  · rintro ⟨u₀, f, h0, hf, hno⟩ hall
    obtain ⟨ν, hν, hs⟩ := hall u₀ f h0 hf
    exact hno ν hν hs
  · intro h
    by_contra hc
    apply h
    intro u₀ f h0 hf
    by_contra hn
    apply hc
    refine ⟨u₀, f, h0, hf, ?_⟩
    intro ν hν hs
    exact hn ⟨ν, hν, hs⟩

/-- So, if large-viscosity existence holds, reading 1 is NOT MET. -/
theorem commonPair_false_of_LVE (h : LargeViscosityExistence) : ¬ CommonPair :=
  fun hc => (commonPair_iff_not_LVE.1 hc) h

/-- The zero force satisfies the printed force class (5). -/
theorem zero_force_decay : ForceConditionDecay (fun (_ : R3) (_ : ℝ) => (0 : R3)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · show ContDiffOn ℝ ∞ (fun _ : R3 × ℝ => (0 : R3)) _
    exact contDiffOn_const
  · intro m K
    refine ⟨0, fun x t ht => ?_⟩
    have : iteratedFDerivWithin ℝ m (↿(fun (_ : R3) (_ : ℝ) => (0 : R3)))
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (x, t) = 0 := by
      have h0 : (↿(fun (_ : R3) (_ : ℝ) => (0 : R3))) = fun _ => (0 : R3) := rfl
      rw [h0]
      simp
    simp [this]

/-- Regularity of the unforced problem at one viscosity, for every decaying start (alternative (A)). -/
def UnforcedRegularityAt (ν : ℝ) : Prop :=
  ∀ u₀ : R3 → R3, InitialVelocityConditionDecay u₀ →
    Sol ν u₀ (fun (_ : R3) (_ : ℝ) => (0 : R3))

/-- If reading 2 fails, the classical question (A) holds at SOME viscosity (every decaying start has a global
solution there). That this gives every viscosity is by scaling and is written, not Lean. So reading 2 cannot be
NOT MET without solving (A). -/
theorem not_commonForceDependentStart_gives_regularity
    (h : ¬ CommonForceDependentStart) : ∃ ν : ℝ, 0 < ν ∧ UnforcedRegularityAt ν := by
  by_contra hne
  apply h
  refine ⟨fun _ _ => 0, zero_force_decay, ?_⟩
  intro ν hν
  by_contra hno
  apply hne
  refine ⟨ν, hν, ?_⟩
  intro u₀ h0
  by_contra hs
  exact hno ⟨u₀, h0, hs⟩

/-- The displayed viscosity-scaled family `f_ν(t,x) = √ν · g(t, x/√ν)` cannot be one common force
unless `g = 0`: if `g(t,x) = c · g(t, x/c)` for all `c > 0` (comparison of `f_{c²}` with `f_1`) and
each slice `g(t,·)` has compact support, then `g = 0`. -/
theorem displayed_family_common_force_is_zero (g : ℝ → R3 → R3)
    (hcomp : ∀ t, HasCompactSupport (g t))
    (h : ∀ c : ℝ, 0 < c → ∀ t x, g t x = c • g t (c⁻¹ • x)) :
    ∀ t x, g t x = 0 := by
  intro t x
  by_cases hx : x = 0
  · subst hx
    have h2 := h 2 (by norm_num) t 0
    simp only [smul_zero] at h2
    simpa [two_smul] using h2
  · obtain ⟨R, hR⟩ := (hcomp t).isCompact.isBounded.subset_closedBall (0 : R3) |> fun h => h
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    set c : ℝ := ‖x‖ / (|R| + 1) / 2 with hc
    have hcpos : 0 < c := by positivity
    have hbig : |R| + 1 < ‖c⁻¹ • x‖ := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hcpos, hc]
      have hp : 0 < |R| + 1 := by positivity
      field_simp
      nlinarith [abs_nonneg R]
    have hz : g t (c⁻¹ • x) = 0 := by
      by_contra hne
      have hmem : c⁻¹ • x ∈ Function.support (g t) := hne
      have := hR (subset_tsupport _ hmem)
      rw [mem_closedBall_zero_iff] at this
      linarith [le_abs_self R]
    rw [h c hcpos t x, hz, smul_zero]

end CClosures

#print axioms CClosures.commonPair_iff_not_LVE
#print axioms CClosures.commonPair_false_of_LVE
#print axioms CClosures.zero_force_decay
#print axioms CClosures.not_commonForceDependentStart_gives_regularity
#print axioms CClosures.displayed_family_common_force_is_zero
