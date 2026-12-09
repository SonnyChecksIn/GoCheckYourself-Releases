/-
weak-class part, 28 Oct 2026. GCY.
(B) and (D), weak solutions, with the velocity NOT required to repeat (flow-free readings). Dropping (10)
enlarges the class of competitors, so these are the stronger statements in both directions: (B) is NOT MET
and (D) is MET even then. Also: any further condition added to a degenerate reading keeps it degenerate.
-/
import WCPressure

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakClass
open CClosures JustCheckin JustCheckin.Statement NSLemmas.Targets NavierStokes.Comparator

/-- (B), weak solutions, velocity free (no periodicity required of the solution). -/
def ClayBWeakFreeWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionPeriodic u0 →
    ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun _ => 0) u0 u p ∧ X u p

def ClayBWeakFreeMinWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionPeriodic u0 → MinimalPeriodOne u0 →
    ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun _ => 0) u0 u p ∧ X u p

/-- (D), weak solutions, velocity free. -/
def ClayDWeakFreeWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∃ (u0 : Space → Space) (f : Space → ℝ → Space), InitialVelocityConditionPeriodic u0 ∧
    ForceConditionPeriodic f ∧
    ¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧ X u p

def ClayDWeakFreeMinWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∃ (u0 : Space → Space) (f : Space → ℝ → Space), InitialVelocityConditionPeriodic u0 ∧
    MinimalPeriodOne u0 ∧ ForceConditionPeriodic f ∧
    ¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧ X u p

/-- Adding any further condition (pressure, energy, period, ...) to a degenerate reading keeps it
degenerate. -/
theorem DegenerateReading.and {ν : ℝ} {X : Velocity → Pressure → Prop} (h : DegenerateReading ν X)
    (Y : Velocity → Pressure → Prop) : DegenerateReading ν (fun u p => X u p ∧ Y u p) :=
  fun u0 u p hs hxy => h u0 u p hs hxy.1

theorem B_weak_free_degenerate_not_met_min (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayBWeakFreeMinWith ν X := by
  intro h
  obtain ⟨u, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal
  exact exclude ν hν X hX (fun _ => True) prim prim_continuous (fun _ _ => rfl)
    ⟨u, p, hs, trivial, hx⟩

theorem B_weak_free_degenerate_not_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayBWeakFreeWith ν X :=
  fun h => B_weak_free_degenerate_not_met_min ν hν X hX (fun u0 h0 _ => h u0 h0)

theorem D_weak_free_degenerate_met_min (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ClayDWeakFreeMinWith ν X :=
  ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, OriginalWording.zero_force_periodic,
    fun ⟨u, p, hs, hx⟩ => exclude ν hν X hX (fun _ => True) prim prim_continuous (fun _ _ => rfl)
      ⟨u, p, hs, trivial, hx⟩⟩

theorem D_weak_free_degenerate_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ClayDWeakFreeWith ν X := by
  obtain ⟨u0, f, h0, -, hf, hno⟩ := D_weak_free_degenerate_met_min ν hν X hX
  exact ⟨u0, f, h0, hf, hno⟩

/-- The flow-free statements imply the periodic-flow ones. -/
theorem B_weak_of_free {ν : ℝ} {X : Velocity → Pressure → Prop} (h : ¬ ClayBWeakFreeMinWith ν X) :
    ¬ ClayBWeakMinWith ν X :=
  fun hB => h fun u0 h0 hm => by
    obtain ⟨u, p, hs, -, hx⟩ := hB u0 h0 hm
    exact ⟨u, p, hs, hx⟩

/-- Zero-extended identity, velocity free: (B) NOT MET and (D) MET, minimal period one included. -/
theorem B_weak_free_zero_extended_not_met_min (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayBWeakFreeMinWith ν (fun u p => ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) := by
  intro h
  obtain ⟨u, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal
  exact prim_pairing_ne (zero_extended_pairing_zero prim φfc φfc_smooth φfc_compact φfc_div σ τ ν hσ
    u p hs.locally_square_integrable (hs.hasInitialTrace prim_continuous) hx)

theorem D_weak_free_zero_extended_met_min (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ClayDWeakFreeMinWith ν (fun u p => ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) :=
  ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, OriginalWording.zero_force_periodic,
    fun ⟨u, p, hs, hx⟩ => prim_pairing_ne (zero_extended_pairing_zero prim φfc φfc_smooth
      φfc_compact φfc_div σ τ ν hσ u p hs.locally_square_integrable
      (hs.hasInitialTrace prim_continuous) hx)⟩

end WeakClass

#print axioms WeakClass.DegenerateReading.and
#print axioms WeakClass.B_weak_free_degenerate_not_met_min
#print axioms WeakClass.B_weak_free_degenerate_not_met
#print axioms WeakClass.D_weak_free_degenerate_met_min
#print axioms WeakClass.D_weak_free_degenerate_met
#print axioms WeakClass.B_weak_of_free
#print axioms WeakClass.B_weak_free_zero_extended_not_met_min
#print axioms WeakClass.D_weak_free_zero_extended_met_min
