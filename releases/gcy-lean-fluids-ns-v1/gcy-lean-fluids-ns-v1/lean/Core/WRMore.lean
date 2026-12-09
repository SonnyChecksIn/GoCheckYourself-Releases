import WRPositive

/- Written-rows part (28 Oct 2026). GCY.
   1. The primitive start has zero cell average (each sine integrates to zero over the cell). So it is an
      admissible start under the reading "the (B) start has zero mean", and every degenerate (B) verdict
      with this start holds under that reading too. The earlier Lean (B) theorems do not restrict to
      zero-mean starts; with this lemma the zero-mean-start readings are reached as well.
   2. The binding identity tested through time zero with zero extension (the zero-extended identity), for
      smooth solutions and for solutions smooth only for t > 0, through the trace weak class. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace
namespace WrittenRows
open NavierStokes.Comparator
open JustCheckin NSLemmas.Targets NSContinuation OriginalWording WeakClass
open CClosures (LocallySquareIntegrable HasInitialTrace ZeroExtendedIdentitySol)
open JustCheckin.Statement (cubeIntegral cube)

/-! ### 1. The cell average of the primitive start is zero -/

theorem sin_mean (i : Fin 3) :
    NavierStokes.PeriodicIntegration.cubeIntegral (fun x : Space => Real.sin (2 * Real.pi * x i)) = 0 := by
  set c : R3 → ℝ := fun y => Real.cos (2 * Real.pi * y i) / (2 * Real.pi) with hc
  have hf0 : ContDiff ℝ ∞ c := (Real.contDiff_cos.comp (contDiff_const.mul (proj_smooth i))).div_const _
  have hf : ContDiff ℝ 1 c := hf0.of_le (by exact_mod_cast le_top)
  have hp : NavierStokes.PeriodicIntegration.UnitPeriods c := by
    intro x j
    simp only [hc, NavierStokes.ProblemStatement.coordinateVector, PiLp.add_apply]
    by_cases h : j = i
    · subst h
      simp only [EuclideanSpace.single_apply, if_true]
      rw [show 2 * Real.pi * (x j + 1) = 2 * Real.pi * x j + 2 * Real.pi by ring, Real.cos_add_two_pi]
    · have : (EuclideanSpace.single j (1 : ℝ) : R3) i = 0 := by
        simp [EuclideanSpace.single_apply, Ne.symm h]
      rw [this, add_zero]
  have h0 := NavierStokes.PeriodicIntegration.cubeIntegral_partial_eq_zero hf hp i
  have e : NavierStokes.PeriodicIntegration.spatialPartial i c =
      fun x => -Real.sin (2 * Real.pi * x i) := by
    funext x
    show fderiv ℝ (fun y : R3 => Real.cos (2 * Real.pi * y i) / (2 * Real.pi)) x
      (NavierStokes.ProblemStatement.coordinateVector i) = _
    rw [(hasFDerivAt_cosCoord i x).fderiv]
    simp [NavierStokes.ProblemStatement.coordinateVector]
  rw [e, NavierStokes.PeriodicIntegration.cubeIntegral_neg, neg_eq_zero] at h0
  exact h0

theorem cube_component (G : Space → Space) (hG : Continuous G) (i : Fin 3) :
    (cubeIntegral G) i = NavierStokes.PeriodicIntegration.cubeIntegral (fun x => G x i) := by
  have hint : Integrable (fun y : Coords => G (coordinates.symm y)) (volume.restrict cube) :=
    (hG.comp coordinates.symm.continuous).integrableOn_Icc
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  exact h.symm

theorem prim_mean : cubeIntegral prim = 0 := by
  have hs : ∀ j : Fin 3, Continuous (fun x : Space => Real.sin (2 * Real.pi * x j)) := fun j =>
    Real.continuous_sin.comp (continuous_const.mul (proj_smooth j).continuous)
  have e0 : (cubeIntegral prim) 0 = 0 := by
    rw [cube_component prim prim_continuous 0]
    have : (fun x => prim x 0) = fun x : Space => Real.sin (2 * Real.pi * x 1) +
        Real.sin (2 * Real.pi * x 2) := by
      funext x; rw [prim_apply0]; simp [sn, CloseReadings.Witness.s, CloseReadings.Witness.k]
    rw [this, NavierStokes.PeriodicIntegration.cubeIntegral_add (hs 1) (hs 2), sin_mean, sin_mean,
      add_zero]
  have e1 : (cubeIntegral prim) 1 = 0 := by
    rw [cube_component prim prim_continuous 1]
    have : (fun x => prim x 1) = fun x : Space => Real.sin (2 * Real.pi * x 0) := by
      funext x; rw [prim_apply1]; simp [sn, CloseReadings.Witness.s, CloseReadings.Witness.k]
    rw [this, sin_mean]
  have e2 : (cubeIntegral prim) 2 = 0 := by
    rw [cube_component prim prim_continuous 2]
    have : (fun x => prim x 2) = fun _ : Space => (0 : ℝ) := by
      funext x; rw [prim_apply2]
    rw [this, NavierStokes.PeriodicIntegration.cubeIntegral_zero]
  ext i
  fin_cases i
  · simpa using e0
  · simpa using e1
  · simpa using e2

/-! ### 2. (B) with a zero-mean start of least period one: degenerate readings -/

theorem B_smooth_degenerate_not_met_minzero (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) (Y : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop)
    (hY : ∀ u0 v p, freeSol ν u0 (fun _ _ => 0) v p → Y v p →
      X (Function.uncurry v) (Function.uncurry p)) :
    ¬ ClayBMinZeroSol (freeSol ν) Y := by
  intro h
  obtain ⟨v, p, hs, hy⟩ := h prim prim_periodic_start prim_minimal prim_mean
  exact exclude ν hν X hX (fun _ => True) prim prim_continuous (fun _ _ => rfl)
    ⟨_, _, traceWeak_of_smooth smooth_zero_force (smoothSolution_of_ns hs), trivial, hY _ v p hs hy⟩

/-- (B), positive-time class, zero-mean start of least period one. -/
def ClayBPosMinZeroWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionPeriodic u0 → MinimalPeriodOne u0 →
    cubeIntegral u0 = 0 → ∃ (u : Velocity) (p : Pressure), PositiveSolution ν (fun _ => 0) u0 u p ∧ X u p

theorem B_pos_degenerate_not_met_minzero (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayBPosMinZeroWith ν X := by
  intro h
  obtain ⟨u, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal prim_mean
  exact exclude ν hν X hX (fun _ => True) prim prim_continuous (fun _ _ => rfl)
    ⟨u, p, traceWeak_of_positive zero_cont hs, trivial, hx⟩

theorem B_weak_degenerate_not_met_minzero (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) : ¬ ClayBWeakFreeMinZeroWith ν X := by
  intro h
  obtain ⟨u, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal prim_mean
  exact exclude ν hν X hX (fun _ => True) prim prim_continuous (fun _ _ => rfl) ⟨u, p, hs, trivial, hx⟩

/-! ### 3. The zero-extended identity: (B), (D), (A), (C) for smooth and positive-time solutions -/

theorem zeroext_core {σ τ ν : ℝ} (hσ : σ ^ 2 = 1) {u : Velocity} {p : Pressure}
    (hs : TraceWeakSolution ν (fun _ => 0) prim u p)
    (hx : ZeroExtendedIdentitySol σ τ ν (fun _ => 0) u p) : False :=
  prim_pairing_ne (zero_extended_pairing_zero prim φfc φfc_smooth φfc_compact φfc_div σ τ ν hσ
    u p hs.locally_square_integrable (hs.hasInitialTrace prim_continuous) hx)

theorem B_smooth_zero_extended_not_met_minzero (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayBMinZeroSol (freeSol ν) (fun v p =>
      ZeroExtendedIdentitySol σ τ ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  obtain ⟨v, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal prim_mean
  exact zeroext_core hσ (traceWeak_of_smooth smooth_zero_force (smoothSolution_of_ns hs)) hx

theorem B_smooth_zero_extended_not_met_min (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayBMinSol (freeSol ν) (fun v p =>
      ZeroExtendedIdentitySol σ τ ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  obtain ⟨v, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal
  exact zeroext_core hσ (traceWeak_of_smooth smooth_zero_force (smoothSolution_of_ns hs)) hx

theorem B_pos_zero_extended_not_met_minzero (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayBPosMinZeroWith ν (ZeroExtendedIdentitySol σ τ ν (fun _ => 0)) := by
  intro h
  obtain ⟨u, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal prim_mean
  exact zeroext_core hσ (traceWeak_of_positive zero_cont hs) hx

theorem B_pos_zero_extended_not_met_min (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayBPosMinWith ν (ZeroExtendedIdentitySol σ τ ν (fun _ => 0)) := by
  intro h
  obtain ⟨u, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal
  exact zeroext_core hσ (traceWeak_of_positive zero_cont hs) hx

theorem B_weak_zero_extended_not_met_minzero (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayBWeakFreeMinZeroWith ν (ZeroExtendedIdentitySol σ τ ν (fun _ => 0)) := by
  intro h
  obtain ⟨u, p, hs, hx⟩ := h prim prim_periodic_start prim_minimal prim_mean
  exact zeroext_core hσ hs hx

/-- (D) MET, smooth and positive-time classes, zero-extended identity, start of least period one. -/
theorem D_smooth_zero_extended_met_min (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ClayDMinSol (freeSol ν) (fun v p =>
      ZeroExtendedIdentitySol σ τ ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) :=
  ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, zero_force_periodic, fun ⟨v, p, hs, hx⟩ =>
    zeroext_core hσ (traceWeak_of_smooth smooth_zero_force (smoothSolution_of_ns hs)) hx⟩

theorem D_pos_zero_extended_met_min (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ClayDPosMinWith ν (ZeroExtendedIdentitySol σ τ ν (fun _ => 0)) :=
  ⟨prim, fun _ _ => 0, prim_periodic_start, prim_minimal, zero_force_periodic, fun ⟨u, p, hs, hx⟩ =>
    zeroext_core hσ (traceWeak_of_positive zero_cont hs) hx⟩

/-- (A) NOT MET and (C) MET, smooth and positive-time classes on R^3, zero-extended identity. -/
theorem A_smooth_zero_extended_not_met (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayAWith ν (fun v p =>
      ZeroExtendedIdentitySol σ τ ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  intro h
  apply A_weak_zero_extended_not_met σ τ ν hσ
  intro u0 h0
  obtain ⟨v, p, hs, hx⟩ := h u0 h0
  exact ⟨_, _, traceWeak_of_smooth smooth_zero_force
    (smoothSolution_of_ns hs.toNavierStokesExistenceAndSmoothness), weakEnergy_of_rn hs, hx⟩

theorem C_smooth_zero_extended_met (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ClayCWith ν (fun v p =>
      ZeroExtendedIdentitySol σ τ ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) := by
  obtain ⟨u0, f, h0, hf, hno⟩ := C_weak_zero_extended_met σ τ ν hσ
  exact ⟨u0, f, h0, hf, fun ⟨v, p, hs, hx⟩ => hno ⟨_, _, traceWeak_of_smooth hf.smooth
    (smoothSolution_of_ns_force hs.toNavierStokesExistenceAndSmoothness), weakEnergy_of_rn hs, hx⟩⟩

theorem A_pos_zero_extended_not_met (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ¬ ClayAPosWith ν (ZeroExtendedIdentitySol σ τ ν (fun _ => 0)) := by
  intro h
  apply A_weak_zero_extended_not_met σ τ ν hσ
  intro u0 h0
  obtain ⟨u, p, hs, hE, hx⟩ := h u0 h0
  exact ⟨u, p, traceWeak_of_positive zero_cont hs, hE, hx⟩

theorem C_pos_zero_extended_met (σ τ ν : ℝ) (hσ : σ ^ 2 = 1) :
    ClayCPosWith ν (ZeroExtendedIdentitySol σ τ ν (fun _ => 0)) := by
  obtain ⟨u0, f, h0, hf, hno⟩ := C_weak_zero_extended_met σ τ ν hσ
  exact ⟨u0, f, h0, hf, fun ⟨u, p, hs, hE, hx⟩ =>
    hno ⟨u, p, traceWeak_of_positive (hf.smooth.continuousOn.mono positiveDomain_subset) hs, hE, hx⟩⟩

end WrittenRows

#print axioms WrittenRows.prim_mean
#print axioms WrittenRows.B_smooth_degenerate_not_met_minzero
#print axioms WrittenRows.B_pos_degenerate_not_met_minzero
#print axioms WrittenRows.B_weak_degenerate_not_met_minzero
#print axioms WrittenRows.B_smooth_zero_extended_not_met_minzero
#print axioms WrittenRows.B_smooth_zero_extended_not_met_min
#print axioms WrittenRows.B_pos_zero_extended_not_met_minzero
#print axioms WrittenRows.B_pos_zero_extended_not_met_min
#print axioms WrittenRows.B_weak_zero_extended_not_met_minzero
#print axioms WrittenRows.D_smooth_zero_extended_met_min
#print axioms WrittenRows.D_pos_zero_extended_met_min
#print axioms WrittenRows.A_smooth_zero_extended_not_met
#print axioms WrittenRows.C_smooth_zero_extended_met
#print axioms WrittenRows.A_pos_zero_extended_not_met
#print axioms WrittenRows.C_pos_zero_extended_met
