import NavierStokes.ComparatorDefinitions
import JustCheckin.Statement
import NSLemmas.ZeroExtension

/- Original-wording part (27-28 Oct 2026). GCY.
   Clay's clauses (1)-(11) are the book's Comparator structures
   (NavierStokes.Comparator, a copy of the Formal Conjectures definitions).
   The ORIGINAL wording of (B) and (D) keeps (10) and does NOT make the pressure repeat,
   so the solution class below is `NavierStokesExistenceAndSmoothness` plus velocity
   periodicity only. Its tie to the book's classes is `claySolution_and_pressure_iff`
   (here) and `clayB_rest_iff` (OWShear.lean). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace OriginalWording
open NavierStokes.Comparator

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Clay's (B)/(D) solution conditions (1), (2), (3), (10), (11), original wording:
smooth, Navier-Stokes with force `f`, divergence free, initial value `u0`, velocity repeats.
The pressure is NOT required to repeat. -/
structure ClaySolution (ν : ℝ) (u0 : R3 → R3) (f : R3 → ℝ → R3)
    (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ) : Prop
    extends NavierStokesExistenceAndSmoothness ν u0 f v p where
  velocity_periodic : ∀ t ≥ 0, IsOnePeriodic (v · t)

/-- The class above is the book's comparator class for the erratum, with the erratum's
pressure-periodicity field taken out: adding repeating pressure gives exactly
`NavierStokesExistenceAndSmoothnessPeriodic`. -/
theorem claySolution_and_pressure_iff (ν : ℝ) (u0 : R3 → R3) (f : R3 → ℝ → R3)
    (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ) :
    (ClaySolution ν u0 f v p ∧ ∀ t ≥ 0, IsOnePeriodic (p · t)) ↔
      NavierStokesExistenceAndSmoothnessPeriodic ν u0 f v p :=
  ⟨fun ⟨h, hp⟩ => { toNavierStokesExistenceAndSmoothness := h.toNavierStokesExistenceAndSmoothness,
                    isOnePeriodic_velocity := h.velocity_periodic,
                    isOnePeriodic_pressure := hp },
   fun h => ⟨{ toNavierStokesExistenceAndSmoothness := h.toNavierStokesExistenceAndSmoothness,
               velocity_periodic := h.isOnePeriodic_velocity }, h.isOnePeriodic_pressure⟩⟩

/-- Clay's statement (B), original wording, with the zero force of the problem text. -/
def ClayB (ν : ℝ) : Prop :=
  ∀ u0 : R3 → R3, InitialVelocityConditionPeriodic u0 →
    ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ), ClaySolution ν u0 (fun _ _ => 0) v p

/-- (B) with one extra condition `X` on the solution (a "reading" of the printed text). -/
def ClayBWith (ν : ℝ) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∀ u0 : R3 → R3, InitialVelocityConditionPeriodic u0 →
    ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ), ClaySolution ν u0 (fun _ _ => 0) v p ∧ X v p

/-- Clay's statement (D), original wording, with one extra condition `X`: some smooth
start and force (8), (9) for which no solution of (1), (2), (3), (10), (11) satisfies `X`.
`ClayDWith ν X` says "(D) is MET under the reading X". -/
def ClayDWith (ν : ℝ) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionPeriodic u0 ∧
    ForceConditionPeriodic f ∧
    ¬ ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ), ClaySolution ν u0 f v p ∧ X v p

/-- Clay's statement (A): all of space, no force, decaying start, conditions (1)-(3), (6), (7). -/
def ClayA (ν : ℝ) : Prop :=
  ∀ u0 : R3 → R3, InitialVelocityConditionDecay u0 →
    ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ),
      NavierStokesExistenceAndSmoothnessRn ν u0 (fun _ _ => 0) v p

/-- (A) with one extra condition `X`. -/
def ClayAWith (ν : ℝ) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∀ u0 : R3 → R3, InitialVelocityConditionDecay u0 →
    ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ),
      NavierStokesExistenceAndSmoothnessRn ν u0 (fun _ _ => 0) v p ∧ X v p

/-! ## Extra conditions ("readings") -/

/-- Condition (7) imported into the box: finite energy over all of space, bounded in time. -/
structure WholeSpaceEnergy (v : R3 → ℝ → R3) : Prop where
  integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded : ∃ E, ∀ t ≥ 0, (∫ x : R3, ‖v x t‖ ^ 2) < E

/-- Zero average velocity over the unit cell, for every time. -/
def ZeroMeanVelocity (v : R3 → ℝ → R3) : Prop :=
  ∀ t ≥ 0, JustCheckin.Statement.cubeIntegral (fun x => v x t) = 0

/-- A smooth zero extension to negative times of velocity and pressure
(the flow is C^infinity across t = 0 and still before t = 0). -/
def SmoothZeroExtension (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ) : Prop :=
  ∃ (V : R3 → ℝ → R3) (P : R3 → ℝ → ℝ),
    ContDiff ℝ ∞ (Function.uncurry V) ∧ ContDiff ℝ ∞ (Function.uncurry P) ∧
    (∀ x, ∀ t ≥ 0, V x t = v x t) ∧ (∀ x, ∀ t ≥ 0, P x t = p x t) ∧
    (∀ x, ∀ t < 0, V x t = 0) ∧ (∀ x, ∀ t < 0, P x t = 0)

/-! ## The constant start e1 (smooth, divergence free, repeating) -/

def e1 : R3 := EuclideanSpace.single 0 1

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg (fun w : R3 => w 0) h
  simp [e1] at this

theorem const_start_periodic (c : R3) :
    InitialVelocityConditionPeriodic (fun _ : R3 => c) :=
  { div_free := fun x => divergence_const c x
    smooth := contDiff_const
    isOnePeriodic := fun _ _ => rfl }

/-- The zero force meets (8), (9). -/
theorem zero_force_periodic : ForceConditionPeriodic (fun (_ : R3) (_ : ℝ) => (0 : R3)) where
  smooth := contDiffOn_const
  isOnePeriodic := fun _ _ _ _ => rfl
  decay := by
    intro m K
    refine ⟨0, fun x t ht => ?_⟩
    change ‖iteratedFDerivWithin ℝ m (fun _ : R3 × ℝ => (0 : R3))
      ((Set.univ : Set R3) ×ˢ Set.Ici (0 : ℝ)) (x, t)‖ ≤ 0 / (1 + t) ^ K
    rw [iteratedFDerivWithin_fun_zero]
    simp

/-! ## Start-level lemmas, for ANY force: the start e1 has no solution with the extra condition -/

theorem e1_no_whole_space_energy (ν : ℝ) (f : R3 → ℝ → R3) :
    ¬ ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ),
        ClaySolution ν (fun _ => e1) f v p ∧ WholeSpaceEnergy v := by
  rintro ⟨v, p, hs, hE⟩
  have h0 : MemLp (‖v · 0‖) 2 := hE.integrable 0 le_rfl
  have hc : (fun x : R3 => ‖v x 0‖) = fun _ => ‖e1‖ := by
    funext x; rw [hs.initial_condition x]
  rw [hc] at h0
  have := (memLp_const_iff (μ := (volume : Measure R3)) (p := 2) (by norm_num) (by norm_num)).1 h0
  rcases this with h1 | h1
  · exact e1_ne_zero (norm_eq_zero.mp h1)
  · rw [measure_univ_of_isAddLeftInvariant (volume : Measure R3)] at h1
    exact lt_irrefl _ h1

theorem e1_no_zero_mean (ν : ℝ) (f : R3 → ℝ → R3) :
    ¬ ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ),
        ClaySolution ν (fun _ => e1) f v p ∧ ZeroMeanVelocity v := by
  rintro ⟨v, p, hs, hm⟩
  have h0 := hm 0 le_rfl
  have he : (fun x : R3 => v x 0) = fun _ => e1 := funext hs.initial_condition
  rw [he, NSLemmas.cubeIntegral_const] at h0
  exact e1_ne_zero h0

/-- Any start other than zero is incompatible with a smooth zero extension. -/
theorem nonzero_start_no_zero_extension (ν : ℝ) (u0 : R3 → R3) (f : R3 → ℝ → R3) (x0 : R3)
    (hx0 : u0 x0 ≠ 0) :
    ¬ ∃ (v : R3 → ℝ → R3) (p : R3 → ℝ → ℝ),
        NavierStokesExistenceAndSmoothness ν u0 f v p ∧ SmoothZeroExtension v p := by
  rintro ⟨v, p, hs, V, P, hV, hP, hVv, hPp, hV0, hP0⟩
  have h0 : Function.uncurry V (x0, (0 : ℝ)) = 0 :=
    NSLemmas.zero_on_past_boundary (Function.uncurry V) hV.continuous
      (fun z hz => hV0 z.1 z.2 hz) x0
  have h1 : V x0 0 = u0 x0 := by rw [hVv x0 0 le_rfl, hs.initial_condition]
  exact hx0 (h1.symm.trans h0)

/-! ## (B), original wording: three added conditions make it NOT MET -/

/-- (B) with finite energy over all of space (condition (7) imported): NOT MET. -/
theorem B_whole_space_energy_not_met (ν : ℝ) (_hν : 0 < ν) :
    ¬ ClayBWith ν (fun v _ => WholeSpaceEnergy v) := by
  intro h
  obtain ⟨v, p, hs, hE⟩ := h (fun _ => e1) (const_start_periodic e1)
  exact e1_no_whole_space_energy ν (fun _ _ => 0) ⟨v, p, hs, hE⟩

/-- (B) with zero average velocity over the cell for every time: NOT MET. -/
theorem B_zero_mean_velocity_not_met (ν : ℝ) (_hν : 0 < ν) :
    ¬ ClayBWith ν (fun v _ => ZeroMeanVelocity v) := by
  intro h
  obtain ⟨v, p, hs, hm⟩ := h (fun _ => e1) (const_start_periodic e1)
  exact e1_no_zero_mean ν (fun _ _ => 0) ⟨v, p, hs, hm⟩

/-- (B) with a smooth zero extension to negative times: NOT MET. -/
theorem B_smooth_zero_extension_not_met (ν : ℝ) (_hν : 0 < ν) :
    ¬ ClayBWith ν SmoothZeroExtension := by
  intro h
  obtain ⟨v, p, hs, hx⟩ := h (fun _ => e1) (const_start_periodic e1)
  exact nonzero_start_no_zero_extension ν (fun _ => e1) (fun _ _ => 0) 0 e1_ne_zero
    ⟨v, p, hs.toNavierStokesExistenceAndSmoothness, hx⟩

/-! ## (D), original wording: the same two start-level lemmas give MET -/

theorem D_whole_space_energy_met (ν : ℝ) (_hν : 0 < ν) :
    ClayDWith ν (fun v _ => WholeSpaceEnergy v) :=
  ⟨fun _ => e1, fun _ _ => 0, const_start_periodic e1, zero_force_periodic,
    e1_no_whole_space_energy ν _⟩

theorem D_zero_mean_velocity_met (ν : ℝ) (_hν : 0 < ν) :
    ClayDWith ν (fun v _ => ZeroMeanVelocity v) :=
  ⟨fun _ => e1, fun _ _ => 0, const_start_periodic e1, zero_force_periodic,
    e1_no_zero_mean ν _⟩

end OriginalWording

#print axioms OriginalWording.claySolution_and_pressure_iff
#print axioms OriginalWording.B_whole_space_energy_not_met
#print axioms OriginalWording.B_zero_mean_velocity_not_met
#print axioms OriginalWording.B_smooth_zero_extension_not_met
#print axioms OriginalWording.D_whole_space_energy_met
#print axioms OriginalWording.D_zero_mean_velocity_met
