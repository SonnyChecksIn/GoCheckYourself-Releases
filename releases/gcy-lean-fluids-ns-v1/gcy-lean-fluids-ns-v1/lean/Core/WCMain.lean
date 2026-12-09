/-
weak-class part, 28 Oct 2026. GCY.
The statement-level results, against the book's comparator definitions of Clay's data clauses, in the trace
weak class (closure proofs, sections 1 to 4):
  * (B), weak solutions, a remaining degenerate identity: NOT MET; (D): MET. The start is the book's primitive
    start (least periods one), the force is zero; the minimal-period reading is covered.
  * (A), weak solutions, the erratum applied to all of space, a degenerate identity: NOT MET; (C): MET. The start
    is the cut-off copy of the primitive start, the force is zero.
  * The zero-extended identity (tests through time zero, no initial term, any of the four sign choices):
    (B) NOT MET and (D) MET with the primitive start; (A) NOT MET and (C) MET with the bundle's compactly
    supported start.
The readings: `∂ₜu = 0`, `∂ₜu + ∇p = 0`, `curl ∂ₜu = 0`, `∇p = 0` in distributions, and printed (12), the
time-sign-corrected identity and the pressure-sign-corrected identity binding on the text's test fields.
Velocity periodicity (10) and the energy clause (7) are part of the classes but are never used, so the
results hold with or without them.
-/
import WCWitness
import WCZeroExt
import ZeroExtendedC

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakClass
open CClosures JustCheckin JustCheckin.Statement NSLemmas.Targets NavierStokes.Comparator

/-! ## 1. Reductions of the readings -/

theorem P_zero_of_div (p : Pressure) (θ : Velocity)
    (h : ∀ z ∈ positiveDomain, divergence θ z = 0) : P p θ = 0 := by
  unfold P
  rw [setIntegral_congr_fun measurableSet_positiveDomain (g := fun _ => (0 : ℝ))
    (fun z hz => by simp only; rw [h z hz, mul_zero])]
  simp

theorem WeakPressureCancels.curl {u : Velocity} {p : Pressure} (h : WeakPressureCancels u p) :
    WeakCurlTimeZero u := fun θ hθ hdiv => by
  have := h θ hθ
  rw [P_zero_of_div p θ hdiv] at this
  linarith

/-- A reading is degenerate (zero force) when, for a trace weak solution, it forces `curl ∂ₜu = 0` or
`∇p = 0` in distributions. -/
def DegenerateReading (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ (u0 : Space → Space) (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun _ => 0) u0 u p →
    X u p → WeakCurlTimeZero u ∨ WeakPressureFree p

theorem deg_stationary (ν : ℝ) : DegenerateReading ν (fun u _ => WeakStationary u) :=
  fun _ _ _ _ h => Or.inl h.curl

theorem deg_pressure_cancels (ν : ℝ) : DegenerateReading ν WeakPressureCancels :=
  fun _ _ _ _ h => Or.inl h.curl

theorem deg_curl_time (ν : ℝ) : DegenerateReading ν (fun u _ => WeakCurlTimeZero u) :=
  fun _ _ _ _ h => Or.inl h

theorem deg_pressure_free (ν : ℝ) : DegenerateReading ν (fun _ p => WeakPressureFree p) :=
  fun _ _ _ _ h => Or.inr h

/-- Printed (12) binding (with the corrected identity as the equation) gives `∂ₜu + ∇p = 0`. -/
theorem deg_printed (ν : ℝ) :
    DegenerateReading ν (fun u p => PrintedIdentity ν (fun _ => 0) u p) :=
  fun _ _ _ hs h => Or.inl
    (WeakPressureCancels.curl ((NSContinuation.Wprime_printed_test_iff hs.momentum).1 h))

/-- Only the time sign corrected, binding, gives `∇p = 0`. -/
theorem deg_time_corrected (ν : ℝ) :
    DegenerateReading ν (fun u p => NSContinuation.TimeCorrectedIdentity ν (fun _ => 0) u p) :=
  fun _ _ _ hs h => Or.inr ((NSContinuation.Wprime_time_corrected_test_iff hs.momentum).1 h)

/-- Only the pressure sign corrected, binding, gives `∂ₜu = 0`. -/
theorem deg_pressure_corrected (ν : ℝ) :
    DegenerateReading ν (fun u p => NSContinuation.PressureCorrectedIdentity ν (fun _ => 0) u p) :=
  fun _ _ _ hs h => Or.inl
    (WeakStationary.curl ((NSContinuation.Wprime_pressure_corrected_test_iff hs.momentum).1 h))

/-! ## 2. The exclusion: a start equal to the primitive start on the unit ball has no competitor -/

theorem exclude (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop) (hX : DegenerateReading ν X)
    (Q : Velocity → Prop) (u0 : Space → Space) (hu0 : Continuous u0)
    (hloc : ∀ x, ‖x‖ < 1 → u0 x = prim x) :
    ¬ ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun _ => 0) u0 u p ∧ Q u ∧ X u p := by
  rintro ⟨u, p, hs, -, hx⟩
  rcases hX u0 u p hs hx with hc | hpf
  · have h := frozen_curl_obstruction ν u0 hu0 u p hs.momentum hs.initial_trace hc φfc φfc_smooth
      (1 / 2) φfc_zero φfc_div
    rw [pairing_local φfc φfc_zero ν u0 hloc] at h
    exact integral_fc_ne ν hν h
  · have h := pressure_free_obstruction ν u0 hu0 u p hs.momentum hs.initial_trace
      hs.divergence_free hpf gpf gpf_smooth (1 / 2) gpf_zero
    rw [pairing_local (gradField gpf) (gradField_zero gpf (1 / 2) gpf_zero) ν u0 hloc] at h
    exact integral_pf_ne ν h

/-! ## 3. (B) and (D): weak solutions with a remaining degenerate identity -/

/-- (B), weak solutions, minimal period one, any degenerate reading: NOT MET. -/
theorem B_weak_degenerate_not_met_min (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayBWeakMinWith ν X := by
  intro h
  obtain ⟨u, p, hs, hper, hx⟩ := h prim prim_periodic_start prim_minimal
  exact exclude ν hν X hX WeakVelocityPeriodic prim prim_continuous (fun _ _ => rfl)
    ⟨u, p, hs, hper, hx⟩

theorem B_weak_degenerate_not_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayBWeakWith ν X :=
  not_clayBWeak_of_min (B_weak_degenerate_not_met_min ν hν X hX)

/-- (D), weak solutions, minimal period one, any degenerate reading: MET (zero force). -/
theorem D_weak_degenerate_met_min (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ClayDWeakMinWith ν X :=
  ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, OriginalWording.zero_force_periodic,
    exclude ν hν X hX WeakVelocityPeriodic prim prim_continuous (fun _ _ => rfl)⟩

theorem D_weak_degenerate_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ClayDWeakWith ν X :=
  clayDWeak_of_min (D_weak_degenerate_met_min ν hν X hX)

/-! ## 4. (A) and (C): weak solutions, erratum applied to all of space, a degenerate identity -/

theorem A_weak_degenerate_not_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayAWeakWith ν X := by
  intro h
  obtain ⟨u, p, hs, hE, hx⟩ := h primDecay primDecay_condition
  exact exclude ν hν X hX WeakEnergy primDecay primDecay_continuous primDecay_local
    ⟨u, p, hs, hE, hx⟩

theorem C_weak_degenerate_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ClayCWeakWith ν X :=
  ⟨primDecay, fun _ _ => 0, primDecay_condition, zero_force_decay,
    exclude ν hν X hX WeakEnergy primDecay primDecay_continuous primDecay_local⟩

/-! ## 5. The seven named readings -/

theorem B_weak_stationary_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWeakMinWith ν (fun u _ => WeakStationary u) ∧ ¬ ClayBWeakWith ν (fun u _ => WeakStationary u) :=
  ⟨B_weak_degenerate_not_met_min ν hν _ (deg_stationary ν), B_weak_degenerate_not_met ν hν _ (deg_stationary ν)⟩
theorem B_weak_pressure_cancels_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWeakMinWith ν WeakPressureCancels ∧ ¬ ClayBWeakWith ν WeakPressureCancels :=
  ⟨B_weak_degenerate_not_met_min ν hν _ (deg_pressure_cancels ν),
    B_weak_degenerate_not_met ν hν _ (deg_pressure_cancels ν)⟩
theorem B_weak_curl_time_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWeakMinWith ν (fun u _ => WeakCurlTimeZero u) ∧ ¬ ClayBWeakWith ν (fun u _ => WeakCurlTimeZero u) :=
  ⟨B_weak_degenerate_not_met_min ν hν _ (deg_curl_time ν), B_weak_degenerate_not_met ν hν _ (deg_curl_time ν)⟩
theorem B_weak_pressure_free_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWeakMinWith ν (fun _ p => WeakPressureFree p) ∧ ¬ ClayBWeakWith ν (fun _ p => WeakPressureFree p) :=
  ⟨B_weak_degenerate_not_met_min ν hν _ (deg_pressure_free ν),
    B_weak_degenerate_not_met ν hν _ (deg_pressure_free ν)⟩
theorem B_weak_printed_identity_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWeakMinWith ν (fun u p => PrintedIdentity ν (fun _ => 0) u p) ∧
      ¬ ClayBWeakWith ν (fun u p => PrintedIdentity ν (fun _ => 0) u p) :=
  ⟨B_weak_degenerate_not_met_min ν hν _ (deg_printed ν), B_weak_degenerate_not_met ν hν _ (deg_printed ν)⟩
theorem B_weak_time_corrected_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWeakMinWith ν (fun u p => NSContinuation.TimeCorrectedIdentity ν (fun _ => 0) u p) ∧
      ¬ ClayBWeakWith ν (fun u p => NSContinuation.TimeCorrectedIdentity ν (fun _ => 0) u p) :=
  ⟨B_weak_degenerate_not_met_min ν hν _ (deg_time_corrected ν),
    B_weak_degenerate_not_met ν hν _ (deg_time_corrected ν)⟩
theorem B_weak_pressure_corrected_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayBWeakMinWith ν (fun u p => NSContinuation.PressureCorrectedIdentity ν (fun _ => 0) u p) ∧
      ¬ ClayBWeakWith ν (fun u p => NSContinuation.PressureCorrectedIdentity ν (fun _ => 0) u p) :=
  ⟨B_weak_degenerate_not_met_min ν hν _ (deg_pressure_corrected ν),
    B_weak_degenerate_not_met ν hν _ (deg_pressure_corrected ν)⟩

theorem D_weak_stationary_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWeakMinWith ν (fun u _ => WeakStationary u) :=
  D_weak_degenerate_met_min ν hν _ (deg_stationary ν)
theorem D_weak_pressure_cancels_met (ν : ℝ) (hν : 0 < ν) : ClayDWeakMinWith ν WeakPressureCancels :=
  D_weak_degenerate_met_min ν hν _ (deg_pressure_cancels ν)
theorem D_weak_curl_time_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWeakMinWith ν (fun u _ => WeakCurlTimeZero u) :=
  D_weak_degenerate_met_min ν hν _ (deg_curl_time ν)
theorem D_weak_pressure_free_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWeakMinWith ν (fun _ p => WeakPressureFree p) :=
  D_weak_degenerate_met_min ν hν _ (deg_pressure_free ν)
theorem D_weak_printed_identity_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWeakMinWith ν (fun u p => PrintedIdentity ν (fun _ => 0) u p) :=
  D_weak_degenerate_met_min ν hν _ (deg_printed ν)
theorem D_weak_time_corrected_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWeakMinWith ν (fun u p => NSContinuation.TimeCorrectedIdentity ν (fun _ => 0) u p) :=
  D_weak_degenerate_met_min ν hν _ (deg_time_corrected ν)
theorem D_weak_pressure_corrected_met (ν : ℝ) (hν : 0 < ν) :
    ClayDWeakMinWith ν (fun u p => NSContinuation.PressureCorrectedIdentity ν (fun _ => 0) u p) :=
  D_weak_degenerate_met_min ν hν _ (deg_pressure_corrected ν)

theorem A_weak_stationary_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWeakWith ν (fun u _ => WeakStationary u) :=
  A_weak_degenerate_not_met ν hν _ (deg_stationary ν)
theorem A_weak_pressure_cancels_not_met (ν : ℝ) (hν : 0 < ν) : ¬ ClayAWeakWith ν WeakPressureCancels :=
  A_weak_degenerate_not_met ν hν _ (deg_pressure_cancels ν)
theorem A_weak_curl_time_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWeakWith ν (fun u _ => WeakCurlTimeZero u) :=
  A_weak_degenerate_not_met ν hν _ (deg_curl_time ν)
theorem A_weak_pressure_free_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWeakWith ν (fun _ p => WeakPressureFree p) :=
  A_weak_degenerate_not_met ν hν _ (deg_pressure_free ν)
theorem A_weak_printed_identity_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWeakWith ν (fun u p => PrintedIdentity ν (fun _ => 0) u p) :=
  A_weak_degenerate_not_met ν hν _ (deg_printed ν)
theorem A_weak_time_corrected_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWeakWith ν (fun u p => NSContinuation.TimeCorrectedIdentity ν (fun _ => 0) u p) :=
  A_weak_degenerate_not_met ν hν _ (deg_time_corrected ν)
theorem A_weak_pressure_corrected_not_met (ν : ℝ) (hν : 0 < ν) :
    ¬ ClayAWeakWith ν (fun u p => NSContinuation.PressureCorrectedIdentity ν (fun _ => 0) u p) :=
  A_weak_degenerate_not_met ν hν _ (deg_pressure_corrected ν)

theorem C_weak_stationary_met (ν : ℝ) (hν : 0 < ν) : ClayCWeakWith ν (fun u _ => WeakStationary u) :=
  C_weak_degenerate_met ν hν _ (deg_stationary ν)
theorem C_weak_pressure_cancels_met (ν : ℝ) (hν : 0 < ν) : ClayCWeakWith ν WeakPressureCancels :=
  C_weak_degenerate_met ν hν _ (deg_pressure_cancels ν)
theorem C_weak_curl_time_met (ν : ℝ) (hν : 0 < ν) : ClayCWeakWith ν (fun u _ => WeakCurlTimeZero u) :=
  C_weak_degenerate_met ν hν _ (deg_curl_time ν)
theorem C_weak_pressure_free_met (ν : ℝ) (hν : 0 < ν) : ClayCWeakWith ν (fun _ p => WeakPressureFree p) :=
  C_weak_degenerate_met ν hν _ (deg_pressure_free ν)
theorem C_weak_printed_identity_met (ν : ℝ) (hν : 0 < ν) :
    ClayCWeakWith ν (fun u p => PrintedIdentity ν (fun _ => 0) u p) :=
  C_weak_degenerate_met ν hν _ (deg_printed ν)
theorem C_weak_time_corrected_met (ν : ℝ) (hν : 0 < ν) :
    ClayCWeakWith ν (fun u p => NSContinuation.TimeCorrectedIdentity ν (fun _ => 0) u p) :=
  C_weak_degenerate_met ν hν _ (deg_time_corrected ν)
theorem C_weak_pressure_corrected_met (ν : ℝ) (hν : 0 < ν) :
    ClayCWeakWith ν (fun u p => NSContinuation.PressureCorrectedIdentity ν (fun _ => 0) u p) :=
  C_weak_degenerate_met ν hν _ (deg_pressure_corrected ν)

/-! ## 6. The zero-extended identity (tests through time zero, no initial term, any signs) -/

theorem φfc_compact : HasCompactSupport φfc :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) (1 / 2)) φfc_zero

/-- The pairing of the primitive start with the frozen-curl test field is `k (∫β)² ∫cos(kt)β(t) ≠ 0`. -/
theorem prim_pairing_ne : ∫ x, inner ℝ (prim x) (φfc x) ≠ 0 := by
  have e : ∀ x, inner ℝ (prim x) (φfc x)
      = termSum 2 ![-1, -1] ![![0, 1, 0], ![0, 0, 1]] ![![0, 0, 1], ![0, 0, 1]] x := by
    intro x
    simp only [inner_R3, prim_apply0, prim_apply1, prim_apply2, φfc, vf_apply, termSum,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [σfc, Gfc, tw, bk, pf]
    ring
  have hv : ∫ x, inner ℝ (prim x) (φfc x)
      = kk * ((∫ t, β0 t) * (∫ t, β0 t) * ∫ t, cs t * β0 t) := by
    simp_rw [e]
    rw [integral_termSum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [tw_int01, tw_int11, tw_int00]
    ring
  have h1 := β0_int_pos
  have h2 := int_cs_β0_pos
  have h3 := kk_pos
  rw [hv]
  positivity

/-- (B), weak solutions, the zero-extended identity binding through time zero (any signs): NOT MET,
minimal period one included. -/
theorem B_weak_zero_extended_not_met_min (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayBWeakMinWith ν (fun u p => ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) := by
  intro h
  obtain ⟨u, p, hs, -, hx⟩ := h prim prim_periodic_start prim_minimal
  exact prim_pairing_ne (zero_extended_pairing_zero prim φfc φfc_smooth φfc_compact φfc_div σ τ ν hσ
    u p hs.locally_square_integrable (hs.hasInitialTrace prim_continuous) hx)

theorem B_weak_zero_extended_not_met (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayBWeakWith ν (fun u p => ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) :=
  not_clayBWeak_of_min (B_weak_zero_extended_not_met_min σ τ ν hσ)

theorem D_weak_zero_extended_met (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ClayDWeakMinWith ν (fun u p => ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) :=
  ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, OriginalWording.zero_force_periodic,
    fun ⟨u, p, hs, _, hx⟩ => prim_pairing_ne (zero_extended_pairing_zero prim φfc φfc_smooth
      φfc_compact φfc_div σ τ ν hσ u p hs.locally_square_integrable
      (hs.hasInitialTrace prim_continuous) hx)⟩

/-- (A), weak solutions, the zero-extended identity: NOT MET (the bundle's compactly supported start). -/
theorem A_weak_zero_extended_not_met (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayAWeakWith ν (fun u p => ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) := by
  intro h
  obtain ⟨u, p, hs, -, hx⟩ := h startField startField_clay
  exact no_weak_solution_zero_extended_sol startField startField_smooth startField_compact
    startField_div startField_ne_zero σ τ ν hσ
    ⟨u, p, hs.locally_square_integrable, hs.hasInitialTrace startField_smooth.continuous, hx⟩

theorem C_weak_zero_extended_met (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ClayCWeakWith ν (fun u p => ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) :=
  ⟨startField, fun _ _ => 0, startField_clay, zero_force_decay,
    fun ⟨u, p, hs, _, hx⟩ => no_weak_solution_zero_extended_sol startField startField_smooth
      startField_compact startField_div startField_ne_zero σ τ ν hσ
      ⟨u, p, hs.locally_square_integrable, hs.hasInitialTrace startField_smooth.continuous, hx⟩⟩

end WeakClass

#print axioms WeakClass.B_weak_degenerate_not_met_min
#print axioms WeakClass.B_weak_degenerate_not_met
#print axioms WeakClass.D_weak_degenerate_met_min
#print axioms WeakClass.D_weak_degenerate_met
#print axioms WeakClass.A_weak_degenerate_not_met
#print axioms WeakClass.C_weak_degenerate_met
#print axioms WeakClass.B_weak_printed_identity_not_met
#print axioms WeakClass.B_weak_time_corrected_not_met
#print axioms WeakClass.B_weak_pressure_corrected_not_met
#print axioms WeakClass.D_weak_printed_identity_met
#print axioms WeakClass.D_weak_time_corrected_met
#print axioms WeakClass.D_weak_pressure_corrected_met
#print axioms WeakClass.A_weak_printed_identity_not_met
#print axioms WeakClass.C_weak_pressure_free_met
#print axioms WeakClass.B_weak_zero_extended_not_met_min
#print axioms WeakClass.D_weak_zero_extended_met
#print axioms WeakClass.A_weak_zero_extended_not_met
#print axioms WeakClass.C_weak_zero_extended_met
