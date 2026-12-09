import OWSuper
import NSContinuation.G
import NavierStokes.PeriodicViscosityUniqueness
import InitialGap

/- GCY. Result 37: the translated zero window, unconditionally.
The drift of the escape construction is cut off so that it vanishes near time
zero. While the force is zero the moved force does not depend on the drift, so the
base solution is unchanged, and it is zero on the zero window by uniqueness. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace NSContinuation
open JustCheckin JustCheckin.Statement NSLemmas.Targets
open JustCheckin.A3 (global_drift_base escapeSpeed_ge_one smooth_drift_cutoff
  clay_force_budget pullback_printed_solution chosenDrift movedForce pullVelocity
  pullPressure pressureSlope GlobalClassical)

theorem derivative_zero_of_zero_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) {c : ℝ} (h : ∀ y ∈ domain, y.2 < c → F y = 0)
    {z : SpaceTime} (hz : z ∈ domain) (hzc : z.2 < c) : derivative F z = 0 := by
  unfold derivative
  have hne : F =ᶠ[𝓝[domain] z] (fun _ => (0 : E)) := by
    have hopen : {y : SpaceTime | y.2 < c} ∈ 𝓝 z :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds hzc
    filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with y hy hyd
    exact h y hyd hy
  rw [hne.fderivWithin_eq (h z hz hzc)]
  simp

theorem partial_zero_of_zero_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) {c : ℝ} (h : ∀ y ∈ domain, y.2 < c → F y = 0) (j : Fin 3) :
    ∀ y ∈ domain, y.2 < c → «partial» j F y = 0 := by
  intro y hy hyc
  simp only [«partial», derivative_zero_of_zero_window F h hy hyc, zero_apply]

theorem translated_zero_window : G_translated_zero_window := by
  rintro ν f hν hf ⟨t0, ht0, hzero⟩
  obtain ⟨_, hF0, hmean, _, _⟩ := clay_force_budget f hf
  have hW1 := escapeSpeed_ge_one ν hν f hF0
  obtain ⟨_, _, _, _, _, _, hYs, _, _, _, _⟩ := smooth_drift_cutoff (escapeSpeed ν f) hW1
  obtain ⟨w, π, hG, _⟩ := global_drift_base ν hν f hf
  let Y : ℝ → Space := chosenDrift ν f
  have hYs' : ContDiffOn ℝ ∞ Y times := hYs
  let β : ℝ → ℝ := fun t => Real.smoothTransition ((4 / t0) * t - 1)
  have hβs : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h4 : 0 < 4 / t0 := by positivity
  have hβ0 : ∀ t : ℝ, t ≤ t0 / 4 → β t = 0 := by
    intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    have : (4 / t0) * t ≤ (4 / t0) * (t0 / 4) := mul_le_mul_of_nonneg_left ht h4.le
    have e : (4 / t0) * (t0 / 4) = 1 := by field_simp
    linarith
  have hβ1 : ∀ t : ℝ, t0 ≤ t → β t = 1 := by
    intro t ht
    apply Real.smoothTransition.one_of_one_le
    have : (4 / t0) * t0 ≤ (4 / t0) * t := mul_le_mul_of_nonneg_left ht h4.le
    have e : (4 / t0) * t0 = 4 := by field_simp
    linarith
  let Z : ℝ → Space := fun t => β t • Y t
  have hZs : ContDiffOn ℝ ∞ Z times := hβs.contDiffOn.smul hYs'
  have hZ0 : ∀ t : ℝ, t ≤ t0 / 4 → Z t = 0 := by
    intro t ht
    simp only [Z, hβ0 t ht, zero_smul]
  have hspeed : ∀ t : ℝ, t < t0 / 4 → speed Z t = 0 := by
    intro t ht
    unfold speed
    have hne : Z =ᶠ[𝓝[times] t] (fun _ => (0 : Space)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
      exact hZ0 s (le_of_lt hs)
    rw [hne.derivWithin_eq (hZ0 t ht.le)]
    simp
  have hmeanz : ∀ t : ℝ, 0 ≤ t → t ≤ t0 → meanForce f t = 0 := by
    intro t h1 h2
    have h0 : ∀ x : Coords, f (coordinates.symm x, t) = 0 :=
      fun x => hzero (coordinates.symm x, t) h1 h2
    simp [meanForce, cubeIntegral, h0]
  have hcent : ∀ (y : Space) (t : ℝ), 0 ≤ t → t ≤ t0 → centeredForce f (y, t) = 0 := by
    intro y t h1 h2
    simp [centeredForce, hzero (y, t) h1 h2, hmeanz t h1 h2]
  have hmove : ∀ z ∈ domain, movedForce f Z z = movedForce f Y z := by
    intro z hz
    unfold movedForce
    by_cases h : z.2 ≤ t0
    · rw [hcent _ z.2 hz.2 h, hcent _ z.2 hz.2 h]
    · simp only [Z, hβ1 z.2 (le_of_lt (not_le.mp h)), one_smul]
  have hG' : GlobalClassical ν (movedForce f Z) (fun _ => 0) w π :=
    { hG with
      momentum := by
        intro z hz
        have h := hG.momentum z hz
        simp only [Statement.residual] at h ⊢
        rw [hmove z hz]
        exact h }
  have hsol := pullback_printed_solution ν f w π Z hf.force_smooth hmean hZs (hZ0 0 (by positivity))
    (hspeed 0 (by positivity)) hG'
  -- the base flow is zero on the zero window
  have hC : NavierStokes.Comparator.NavierStokesExistenceAndSmoothness ν (fun _ => 0)
      (StatementBridge.curryField (movedForce f Y)) (StatementBridge.curryField w)
      (StatementBridge.curryField π) := by
    refine ⟨?_, ?_, hG.initial_trace, hG.velocity_smooth, hG.pressure_smooth⟩
    · intro x t ht
      exact (StatementBridge.momentum_iff ν _ w π hG.velocity_smooth hG.pressure_smooth x t ht).mp
        (hG.momentum (x, t) ⟨mem_univ _, ht⟩)
    · intro x t ht
      rw [← StatementBridge.divergence_eq w hG.velocity_smooth x t ht]
      exact hG.incompressible (x, t) ⟨mem_univ _, ht⟩
  let V := NavierStokes.ComparatorBridge.fromComparator (StatementBridge.curryField w)
  let Q := NavierStokes.ComparatorBridge.fromComparator (StatementBridge.curryField π)
  have hVs := NavierStokes.ComparatorBridge.fromComparator_smooth hC.velocity_smooth
  have hQs := NavierStokes.ComparatorBridge.fromComparator_smooth hC.pressure_smooth
  have hsub : Icc 0 (t0 / 4) ×ˢ (univ : Set Space) ⊆ NavierStokes.ProblemStatement.futureDomain :=
    fun z hz => ⟨hz.1.1, mem_univ _⟩
  have hzw := NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc
    (ν := ν) (a := 0) (b := t0 / 4) hν (u := V) (v := fun _ => 0) (p := Q) (q := fun _ => 0)
    (f := NavierStokes.ComparatorBridge.fromComparator
      (StatementBridge.curryField (movedForce f Y)))
    (hVs.mono hsub) contDiffOn_const (hQs.mono hsub) contDiffOn_const
    (fun t ht x i => hG.velocity_periodic (x, t) ⟨mem_univ _, ht.1⟩ i)
    (fun _ _ _ _ => rfl)
    (fun t ht x i => hG.pressure_periodic (x, t) ⟨mem_univ _, ht.1⟩ i)
    (fun _ _ _ _ => rfl)
    (fun t ht x => by
      have hd := hG.incompressible (x, t) ⟨mem_univ _, ht.1.le⟩
      rw [StatementBridge.divergence_eq w hG.velocity_smooth x t ht.1.le] at hd
      rw [NavierStokes.ComparatorBridge.divergence_eq]
      exact hd)
    (fun t _ x => by
      simp [NavierStokes.ProblemStatement.spatialDivergence,
        NavierStokes.ProblemStatement.spatialDerivative])
    (fun t ht x => OriginalWording.comparator_equation_weak hC ht.1 x)
    (fun t ht x => by
      have hF : movedForce f Y (x, t) = 0 := hcent _ t ht.1.le (by linarith [ht.2])
      change _ = movedForce f Y (x, t)
      rw [hF]
      simp [NavierStokesR3.ProblemStatement.navierStokesResidual,
        NavierStokes.ProblemStatement.temporalDerivative,
        NavierStokes.ProblemStatement.advection, NavierStokes.ProblemStatement.spatialLaplacian,
        NavierStokes.ProblemStatement.pressureGradient,
        NavierStokes.ProblemStatement.spatialDerivative])
    (fun x => hG.initial_trace x)
  have hw0 : ∀ (y : Space) (t : ℝ), 0 ≤ t → t ≤ t0 / 4 → w (y, t) = 0 :=
    fun y t h1 h2 => hzw t ⟨h1, h2⟩ y
  refine ⟨pullVelocity w Z, pullPressure π Z (pressureSlope f Z), t0 / 8, by positivity, hsol, ?_⟩
  intro z h0 h1
  have hU0 : ∀ y ∈ domain, y.2 < t0 / 4 → pullVelocity w Z y = 0 := by
    intro y hy hyc
    simp only [pullVelocity, hspeed y.2 hyc, add_zero]
    exact hw0 _ y.2 hy.2 hyc.le
  have hzd : z ∈ domain := ⟨mem_univ _, h0⟩
  have hzc : z.2 < t0 / 4 := by linarith
  refine ⟨hU0 z hzd hzc, ?_⟩
  have hmom := hsol.momentum z hzd
  have hlap : laplacian (pullVelocity w Z) z = 0 := by
    unfold laplacian
    apply Finset.sum_eq_zero
    intro j _
    exact partial_zero_of_zero_window («partial» j (pullVelocity w Z))
      (partial_zero_of_zero_window _ hU0 j) j z hzd hzc
  have hd := derivative_zero_of_zero_window _ hU0 hzd hzc
  simp only [Statement.residual, timePartial, hd, zero_apply, hlap, smul_zero,
    add_zero, zero_add, sub_zero, hzero z h0 (by linarith)] at hmom
  exact hmom

/-- Result 37 at its full strength: the conditional target `G` holds. -/
theorem G_holds : NSLemmas.Targets.G :=
  G_conditional_on_translated_zero_window translated_zero_window

/-- Result 37 for OpenAI's force: for every viscosity, the construction with its positive
force-free interval has a printed competitor that is zero, with zero pressure, near `t = 0`. -/
theorem openai_force_zero_window_competitor (ν : ℝ) (hν : 0 < ν) :
    ∃ (v : NavierStokes.ProblemStatement.VelocityField)
      (q : NavierStokes.ProblemStatement.PressureField)
      (F : NavierStokes.ProblemStatement.VelocityField)
      (K : Set NavierStokes.ProblemStatement.Space),
      NavierStokes.PeriodicPaper.CandidateProperties ν v q F K ∧
      ∃ (u : Velocity) (p : Pressure) (ε : ℝ), 0 < ε ∧
        PrintedSolution ν (Function.uncurry (NavierStokes.ComparatorBridge.toComparator F)) u p ∧
        ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ ε → u z = 0 ∧ p z = 0 := by
  obtain ⟨v, q, F, K, hc, _, τ, hτ, hgap⟩ := InitialGap.periodic_zero_mean_force_with_gap ν hν
  have hP : ForcedBreakdown.PrintedForce
      (Function.uncurry (NavierStokes.ComparatorBridge.toComparator F)) :=
    (ForcedBreakdown.printed_force_iff_comparator _).mpr
      (NavierStokes.ComparatorBridge.forceConditionPeriodic_of_paper_candidate hc)
  have hA := (ForcedBreakdown.printed_force_iff_admissible _).mp hP
  obtain ⟨u, p, hsol, ε, hε, hw⟩ := G_holds ν _ hν hA
    ⟨τ, hτ, fun z _ h2 => hgap z.2 h2 z.1⟩
  exact ⟨v, q, F, K, hc, u, p, ε, hε, hsol, hw⟩

end NSContinuation

#print axioms NSContinuation.translated_zero_window
#print axioms NSContinuation.G_holds
#print axioms NSContinuation.openai_force_zero_window_competitor
