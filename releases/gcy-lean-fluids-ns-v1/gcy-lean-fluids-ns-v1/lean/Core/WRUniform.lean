import WRCurl
import FullMean

/- Written-rows part (28 Oct 2026). GCY.
   The viscosity reading "one force for all ν": the MET statements with the data chosen once for every
   viscosity (∃ data, ∀ ν, no solution). Every witness of this part is independent of the viscosity, so the
   uniform statements hold with the same starts and forces. Also: OpenAI's force with its compact support in
   time and its zero cell mean kept inside the same existential (the force conventions "compact support in
   time" and "zero mean"). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace WrittenRows
open NavierStokes.Comparator
open JustCheckin JustCheckin.Statement NSLemmas.Targets NSContinuation OriginalWording WeakClass
open CClosures (LocallySquareIntegrable HasInitialTrace ZeroExtendedIdentitySol)

/-! ### 1. (D) statement, start-level readings, one start and one force for every viscosity -/

theorem D_start_uniform :
    ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionPeriodic u0 ∧ MinimalPeriodOne u0 ∧
      ForceConditionPeriodic f ∧ ∀ ν : ℝ,
        (∀ Sol : SolNotion, PointwiseStart Sol →
          (¬ ∃ v p, Sol u0 f v p ∧ WholeSpaceEnergy v) ∧
          (¬ ∃ v p, Sol u0 f v p ∧ ZeroMeanVelocity v) ∧
          (¬ ∃ v p, Sol u0 f v p ∧ SmoothZeroExtension v p)) ∧
        (¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧
          WeakEnergyAE u) ∧
        (¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧
          WeakZeroMeanAE u) := by
  obtain ⟨c, hc, hM⟩ := exists_mean_ne
  refine ⟨startC c, fun _ _ => 0, startC_periodic c, startC_minimal c, zero_force_periodic,
    fun ν => ⟨fun Sol hS => ⟨no_energy Sol hS hc _, no_zero_mean Sol hS hM _,
      no_zero_extension Sol hS hc _⟩, ?_, ?_⟩⟩
  · rintro ⟨u, p, hs, hE⟩
    exact trace_no_energy (startC_continuous c) (startC_periodic c).isOnePeriodic
      (startC_ne_zero hc) hs.initial_trace hE
  · rintro ⟨u, p, hs, hz⟩
    exact trace_no_zero_mean (startC_continuous c) hM hs.initial_trace hz

/-! ### 2. (D) statement, degenerate readings and the zero-extended identity, every viscosity -/

theorem D_degenerate_uniform :
    ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionPeriodic u0 ∧ MinimalPeriodOne u0 ∧
      ForceConditionPeriodic f ∧ ∀ ν : ℝ, 0 < ν →
        (∀ (X : Velocity → Pressure → Prop), DegenerateReading ν X →
          ∀ (Y : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop),
            (∀ v p, freeSol ν u0 f v p → Y v p → X (Function.uncurry v) (Function.uncurry p)) →
              ¬ ∃ v p, freeSol ν u0 f v p ∧ Y v p) ∧
        (∀ (X : Velocity → Pressure → Prop), DegenerateReading ν X →
          ¬ ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun z => f z.1 z.2) u0 u p ∧ X u p) ∧
        (∀ (X : Velocity → Pressure → Prop), DegenerateReading ν X →
          ¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧ X u p) := by
  refine ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, zero_force_periodic,
    fun ν hν => ⟨fun X hX Y hY => ?_, fun X hX => ?_, fun X hX => ?_⟩⟩
  · rintro ⟨v, p, hs, hy⟩
    exact exclude ν hν X hX (fun _ => True) prim prim_continuous (fun _ _ => rfl)
      ⟨_, _, traceWeak_of_smooth smooth_zero_force (smoothSolution_of_ns hs), trivial, hY v p hs hy⟩
  · rintro ⟨u, p, hs, hx⟩
    exact exclude ν hν X hX (fun _ => True) prim prim_continuous (fun _ _ => rfl)
      ⟨u, p, traceWeak_of_positive zero_cont hs, trivial, hx⟩
  · rintro ⟨u, p, hs, hx⟩
    exact exclude ν hν X hX (fun _ => True) prim prim_continuous (fun _ _ => rfl) ⟨u, p, hs, trivial, hx⟩

theorem D_zero_extended_uniform :
    ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionPeriodic u0 ∧ MinimalPeriodOne u0 ∧
      ForceConditionPeriodic f ∧ ∀ σ τ ν : ℝ, σ ^ 2 = 1 →
        (¬ ∃ v p, freeSol ν u0 f v p ∧
          ZeroExtendedIdentitySol σ τ ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) ∧
        (¬ ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun z => f z.1 z.2) u0 u p ∧
          ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) ∧
        (¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun z => f z.1 z.2) u0 u p ∧
          ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) :=
  ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, zero_force_periodic, fun σ τ ν hσ =>
    ⟨fun ⟨v, p, hs, hx⟩ => zeroext_core hσ (traceWeak_of_smooth smooth_zero_force (smoothSolution_of_ns hs)) hx,
     fun ⟨u, p, hs, hx⟩ => zeroext_core hσ (traceWeak_of_positive zero_cont hs) hx,
     fun ⟨u, p, hs, hx⟩ => zeroext_core hσ hs hx⟩⟩

/-! ### 3. (C), every viscosity -/

theorem C_pressure_uniform :
    ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionDecay u0 ∧ ForceConditionDecay f ∧
      ∀ ν : ℝ, ∀ Q : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop,
        ¬ ∃ v p, NavierStokesExistenceAndSmoothnessRn ν u0 f v p ∧ GradPeriodicAtZero p ∧ Q v p :=
  ⟨startCross, fun _ _ => 0, startCross_condition, WrittenRows.zero_force_decay,
    fun ν Q => cross_no_solution ν Q⟩

theorem C_degenerate_uniform :
    ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionDecay u0 ∧ ForceConditionDecay f ∧
      ∀ ν : ℝ, 0 < ν →
        (∀ (X : Velocity → Pressure → Prop), DegenerateReading ν X →
          ∀ (Y : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop),
            (∀ v p, NavierStokesExistenceAndSmoothnessRn ν u0 f v p → Y v p →
              X (Function.uncurry v) (Function.uncurry p)) →
              ¬ ∃ v p, NavierStokesExistenceAndSmoothnessRn ν u0 f v p ∧ Y v p) ∧
        (∀ (X : Velocity → Pressure → Prop), DegenerateReading ν X →
          ¬ ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun z => f z.1 z.2) u0 u p ∧
            WeakEnergy u ∧ X u p) ∧
        (¬ ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun z => f z.1 z.2) u0 u p ∧
            WeakEnergy u ∧ WeakPressurePeriodic p) := by
  refine ⟨primDecay, fun _ _ => 0, primDecay_condition, WrittenRows.zero_force_decay,
    fun ν hν => ⟨fun X hX Y hY => ?_, fun X hX => ?_, ?_⟩⟩
  · rintro ⟨v, p, hs, hy⟩
    exact exclude ν hν X hX WeakEnergy primDecay primDecay_continuous primDecay_local
      ⟨_, _, traceWeak_of_smooth smooth_zero_force
        (smoothSolution_of_ns hs.toNavierStokesExistenceAndSmoothness), weakEnergy_of_rn hs,
        hY v p hs hy⟩
  · rintro ⟨u, p, hs, hE, hx⟩
    exact exclude ν hν X hX WeakEnergy primDecay primDecay_continuous primDecay_local
      ⟨u, p, traceWeak_of_positive zero_cont hs, hE, hx⟩
  · rintro ⟨u, p, hs, hE, hx⟩
    have h1 := periodic_pressure_obstruction ν primDecay primDecay_continuous u p
      (traceWeak_of_positive zero_cont hs) hE hx gpf gpf_smooth (1 / 2) gpf_zero
    rw [pairing_local (gradField gpf) (gradField_zero gpf (1 / 2) gpf_zero) ν primDecay
      primDecay_local] at h1
    exact integral_pf_ne ν h1

theorem C_zero_extended_uniform :
    ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionDecay u0 ∧ ForceConditionDecay f ∧
      ∀ σ τ ν : ℝ, σ ^ 2 = 1 →
        (¬ ∃ v p, NavierStokesExistenceAndSmoothnessRn ν u0 f v p ∧
          ZeroExtendedIdentitySol σ τ ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) ∧
        (¬ ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun z => f z.1 z.2) u0 u p ∧
          ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) :=
  ⟨CClosures.startField, fun _ _ => 0, CClosures.startField_clay, WrittenRows.zero_force_decay,
    fun σ τ ν hσ =>
    ⟨fun ⟨v, p, hs, hx⟩ => by
      have hw := traceWeak_of_smooth smooth_zero_force
        (smoothSolution_of_ns hs.toNavierStokesExistenceAndSmoothness)
      exact CClosures.no_weak_solution_zero_extended_sol CClosures.startField CClosures.startField_smooth
        CClosures.startField_compact CClosures.startField_div CClosures.startField_ne_zero σ τ ν hσ
        ⟨_, _, hw.locally_square_integrable,
          hw.hasInitialTrace CClosures.startField_smooth.continuous, hx⟩,
     fun ⟨u, p, hs, hx⟩ => by
      have hw := traceWeak_of_positive zero_cont hs
      exact CClosures.no_weak_solution_zero_extended_sol CClosures.startField CClosures.startField_smooth
        CClosures.startField_compact CClosures.startField_div CClosures.startField_ne_zero σ τ ν hσ
        ⟨u, p, hw.locally_square_integrable,
          hw.hasInitialTrace CClosures.startField_smooth.continuous, hx⟩⟩⟩

/-! ### 4. OpenAI's force: compact support in time and zero cell mean kept with the curl -/

/-- For every viscosity: OpenAI's force (the zero-mean form of the construction) meets (8), (9), has no
periodic-pressure competitor from rest, vanishes after a finite time, has zero cell integral at every time,
and its curl is not identically zero. -/
theorem openai_force_props : ∀ ν : ℝ, 0 < ν → ∃ f : Velocity, ForcedBreakdown.PrintedForce f ∧
    (¬ ∃ u p, PrintedSolution ν f u p ∧ Periodic p) ∧
    (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x : Space, f (x, t) = 0) ∧
    (∀ t : ℝ, (∫ x in NavierStokes.PeriodicPaper.fundamentalCube, f (x, t)) = 0) ∧
    ∃ z ∈ domain, curlField f z ≠ 0 := by
  intro ν hν
  obtain ⟨u, p, f, K, h, hno, hmean⟩ := FullMean.periodic_zero_mean_force ν hν
  have he := NavierStokes.ComparatorBridge.option_D_same_force_of_paper_candidate h hno
  set fb : Velocity := Function.uncurry (NavierStokes.ComparatorBridge.toComparator f) with hfb
  have hpf : ForcedBreakdown.PrintedForce fb := (ForcedBreakdown.printed_force_iff_comparator _).mpr he.2.1
  have hex : ¬ ∃ u p, PrintedSolution ν fb u p ∧ Periodic p := by
    rintro ⟨v, q, hsol⟩
    exact he.2.2 ⟨JustCheckin.StatementBridge.curryField v, JustCheckin.StatementBridge.curryField q,
      (JustCheckin.StatementBridge.periodic_solution_iff ν _ v q).mp hsol⟩
  have hglob : ContDiff ℝ ∞ fb := h.force_smooth.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨T, hT, hTz⟩ := h.force_time_support
  refine ⟨fb, hpf, hex, ⟨T, hT, fun t ht x => hTz t ht x⟩, fun t => hmean t, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨φ, hφ, hper, hgrad⟩ := potential_of_curl_free fb hglob hpf.periodic hc
  have hm : ContDiffOn ℝ ∞ (meanForce fb) (Ici 0) :=
    JustCheckin.A3.cubeIntegral_time_contDiffOn fb hpf.smooth
  exact hex ⟨uniformPrimitive (meanForce fb), φ, uniformPrimitive_solution ν fb φ hm hφ hgrad, hper⟩

/-- The degenerate readings of the construction column, with the force conventions "none", "compact
support in time" and "zero mean" (all three met by the same force), at the force's own viscosity. -/
theorem openai_degenerate_with_conventions : ∀ ν : ℝ, 0 < ν → ∃ f : Velocity, ForcedBreakdown.PrintedForce f ∧
    (¬ ∃ u p, PrintedSolution ν f u p ∧ Periodic p) ∧
    (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x : Space, f (x, t) = 0) ∧
    (∀ t : ℝ, (∫ x in NavierStokes.PeriodicPaper.fundamentalCube, f (x, t)) = 0) ∧
    ∀ (u : Velocity) (p : Pressure), SmoothSolution ν f (fun _ => 0) u p →
      ¬ ((∀ z ∈ domain, timePartial u z = 0) ∨
         (∀ z ∈ domain, timePartial u z + gradient p z = 0) ∨
         (∀ z ∈ domain, curlField (timePartial u) z = 0) ∨
         PrintedIdentity ν f u p ∨ NSContinuation.PressureCorrectedIdentity ν f u p ∨
         CClosures.ZeroExtendedIdentity 1 (-1) ν f u p ∨ CClosures.ZeroExtendedIdentity 1 1 ν f u p) := by
  intro ν hν
  obtain ⟨f, hpf, hex, hT, hmean, hcurl⟩ := openai_force_props ν hν
  refine ⟨f, hpf, hex, hT, hmean, fun u p hsol hdeg => ?_⟩
  apply D1_smooth ν f u p hν hpf.smooth hcurl hsol
  rcases hdeg with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (OriginalWording.reduction_printed_force hpf.smooth hsol h))
  · exact Or.inl (OriginalWording.reduction_pressure_corrected_force hpf.smooth hsol h)
  · exact Or.inr (Or.inl (OriginalWording.reduction_printed_force hpf.smooth hsol (printed_of_zeroext h)))
  · exact Or.inl (OriginalWording.reduction_pressure_corrected_force hpf.smooth hsol
      (pressureCorrected_of_zeroext h))

/-- One force for every viscosity: the force of the construction at viscosity one has no smooth competitor
from rest under these degenerate readings at ANY viscosity. -/
theorem openai_degenerate_uniform : ∃ f : Velocity, ForcedBreakdown.PrintedForce f ∧
    (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x : Space, f (x, t) = 0) ∧
    (∀ t : ℝ, (∫ x in NavierStokes.PeriodicPaper.fundamentalCube, f (x, t)) = 0) ∧
    ∀ ν : ℝ, 0 < ν → ∀ (u : Velocity) (p : Pressure), SmoothSolution ν f (fun _ => 0) u p →
      ¬ ((∀ z ∈ domain, timePartial u z = 0) ∨
         (∀ z ∈ domain, timePartial u z + gradient p z = 0) ∨
         (∀ z ∈ domain, curlField (timePartial u) z = 0) ∨
         PrintedIdentity ν f u p ∨ NSContinuation.PressureCorrectedIdentity ν f u p ∨
         CClosures.ZeroExtendedIdentity 1 (-1) ν f u p ∨ CClosures.ZeroExtendedIdentity 1 1 ν f u p) := by
  obtain ⟨f, hpf, -, hT, hmean, hcurl⟩ := openai_force_props 1 one_pos
  refine ⟨f, hpf, hT, hmean, fun ν hν u p hsol hdeg => ?_⟩
  apply D1_smooth ν f u p hν hpf.smooth hcurl hsol
  rcases hdeg with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (OriginalWording.reduction_printed_force hpf.smooth hsol h))
  · exact Or.inl (OriginalWording.reduction_pressure_corrected_force hpf.smooth hsol h)
  · exact Or.inr (Or.inl (OriginalWording.reduction_printed_force hpf.smooth hsol (printed_of_zeroext h)))
  · exact Or.inl (OriginalWording.reduction_pressure_corrected_force hpf.smooth hsol
      (pressureCorrected_of_zeroext h))

/-- A comparator-class competitor for the book's force is a book `SmoothSolution` for the same force
(the uncurried comparator force is the book's force by definition). -/
theorem comparator_to_book {ν : ℝ} {f : Velocity} {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothness ν (fun _ => 0) (fun x t => f (x, t)) v p) :
    SmoothSolution ν f (fun _ => 0) (Function.uncurry v) (Function.uncurry p) :=
  smoothSolution_of_ns_force h

end WrittenRows

#print axioms WrittenRows.D_start_uniform
#print axioms WrittenRows.D_degenerate_uniform
#print axioms WrittenRows.D_zero_extended_uniform
#print axioms WrittenRows.C_pressure_uniform
#print axioms WrittenRows.C_degenerate_uniform
#print axioms WrittenRows.C_zero_extended_uniform
#print axioms WrittenRows.openai_force_props
#print axioms WrittenRows.openai_degenerate_with_conventions
#print axioms WrittenRows.openai_degenerate_uniform
#print axioms WrittenRows.comparator_to_book
