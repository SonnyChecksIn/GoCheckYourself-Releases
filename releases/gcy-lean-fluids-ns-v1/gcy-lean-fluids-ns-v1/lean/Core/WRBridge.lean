import WRWeak
import WRPressure
import OWIdent
import WCMain

/- Written-rows part (28 Oct 2026). GCY.
   1. The smooth-solutions identity (chapter 8, section 5, written): a solution smooth up to t = 0 satisfies
      the erratum's identity against every test field of the text (with the five integrability conditions of
      the book's definition), for any smooth force.
   2. A solution smooth up to t = 0 is a solution of the trace weak class (local square integrability, the
      identity, div u = 0 in distributions, a strong local L^2 initial trace).
   3. With 2, the weak-class theorems (primitive start of least period one, zero force) give the same
      verdicts for smooth solutions, including two readings with divergence-free tests only (the
      extra-identity reduction, divergence-free-test form, written in the book). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace
namespace WrittenRows
open NavierStokes.Comparator
open JustCheckin NSLemmas.Targets NSContinuation OriginalWording WeakClass
open CClosures (LocallySquareIntegrable HasInitialTrace)

/-! ### 1. A comparator solution is a book `SmoothSolution`, for any force -/

theorem smoothSolution_of_ns_force {ν : ℝ} {u0 : R3 → R3} {f : R3 → ℝ → R3} {v : R3 → ℝ → R3}
    {p : R3 → ℝ → ℝ} (h : NavierStokesExistenceAndSmoothness ν u0 f v p) :
    SmoothSolution ν (Function.uncurry f) u0 (Function.uncurry v) (Function.uncurry p) := by
  have hu : Smooth (Function.uncurry v) := h.velocity_smooth
  have hp : Smooth (Function.uncurry p) := h.pressure_smooth
  refine ⟨hu, hp, ?_, ?_, h.initial_condition⟩
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    exact (JustCheckin.StatementBridge.momentum_iff ν (Function.uncurry f) (Function.uncurry v)
      (Function.uncurry p) hu hp x t ht).mpr (h.navier_stokes x t ht)
  · rintro ⟨x, t⟩ ⟨_, ht⟩
    rw [JustCheckin.StatementBridge.divergence_eq (Function.uncurry v) hu x t ht]
    exact h.div_free x t ht

/-! ### 2. The smooth-solutions identity -/

theorem smooth_solutions_identity {ν : ℝ} {f : Velocity} (hf : Smooth f) {u0 : Space → Space}
    {u : Velocity} {p : Pressure} (hsol : SmoothSolution ν f u0 u p) : CorrectedIdentity ν f u p := by
  intro θ hθ
  have hu : Smooth u := hsol.1
  have hp : Smooth p := hsol.2.1
  have hu' : ContDiffOn ℝ ∞ u positiveDomain := hu.mono positiveDomain_subset
  have hp' : ContDiffOn ℝ ∞ p positiveDomain := hp.mono positiveDomain_subset
  have hm := isOpen_positiveDomain.measurableSet
  have h4 := fourIntegrals hf hsol hθ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine (integrable_inner_test hu'.continuousOn (textTest_deriv hθ timeDirection)).integrableOn.congr_fun
      (fun z hz => ?_) hm
    simp only [Statement.timePartial, derivative_eq_fderiv θ hz]
  · intro i j
    have hci : ∀ k : Fin 3, ContinuousOn (fun z => u z k) positiveDomain := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hu'.continuousOn
    have hc : ContinuousOn (fun z => (u z i * u z j) • (EuclideanSpace.single i (1 : ℝ) : Space))
        positiveDomain := ((hci i).mul (hci j)).smul continuousOn_const
    refine (integrable_inner_test hc (textTest_deriv hθ (spatialDirection j))).integrableOn.congr_fun
      (fun z hz => ?_) hm
    simp only [inner_smul_single, Statement.«partial», derivative_eq_fderiv θ hz]
  · have hint : ∀ j : Fin 3, Integrable (fun z => ⟪u z, fderiv ℝ
        (fun w => fderiv ℝ θ w (spatialDirection j)) z (spatialDirection j)⟫_ℝ) :=
      fun j => integrable_inner_test hu'.continuousOn (textTest_deriv (textTest_deriv hθ _) _)
    refine (integrable_finsetSum Finset.univ (fun j _ => hint j)).integrableOn.congr_fun
      (fun z hz => ?_) hm
    dsimp only
    rw [laplacian_eq_fderiv θ hz, inner_sum]
  · exact (integrable_inner_test (hf.continuousOn.mono positiveDomain_subset) hθ).integrableOn
  · have hint : ∀ j : Fin 3, Integrable (fun z => ⟪p z • (EuclideanSpace.single j (1 : ℝ) : Space),
        fderiv ℝ θ z (spatialDirection j)⟫_ℝ) :=
      fun j => integrable_inner_test (hp'.continuousOn.smul continuousOn_const) (textTest_deriv hθ _)
    refine (integrable_finsetSum Finset.univ (fun j _ => hint j)).integrableOn.congr_fun
      (fun z hz => ?_) hm
    dsimp only
    simp only [inner_smul_single, Statement.divergence, Statement.«partial»,
      derivative_eq_fderiv θ hz, Finset.mul_sum]
  · obtain ⟨ha, hb, hl, hpp, hns⟩ := h4
    rw [ha, hb, hl, hpp]
    linarith

/-! ### 3. The other three fields of the trace weak class -/

theorem lsi_of_continuous {u : Velocity} (hc : ContinuousOn u domain) : LocallySquareIntegrable u := by
  intro R
  have hK : IsCompact (Metric.closedBall (0 : R3) R ×ˢ Icc (0 : ℝ) R) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : Metric.closedBall (0 : R3) R ×ˢ Icc (0 : ℝ) R ⊆ domain :=
    fun z hz => ⟨mem_univ _, hz.2.1⟩
  exact ((hc.mono hsub).norm.pow 2).integrableOn_compact hK

theorem weakDivFree_of_smooth {u : Velocity} (hu : Smooth u)
    (hdiv : ∀ z ∈ domain, Statement.divergence u z = 0) : WeakDivFree u := by
  intro Θ hΘ
  obtain ⟨hs, hc, hsupp⟩ := hΘ
  have hu' : ContDiffOn ℝ ∞ u positiveDomain := hu.mono positiveDomain_subset
  have hm := isOpen_positiveDomain.measurableSet
  set g : Fin 3 → Velocity := fun j z => Θ z • (EuclideanSpace.single j (1 : ℝ) : Space) with hgdef
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := fun j => hs.smul contDiff_const
  have hgc : ∀ j, HasCompactSupport (g j) := fun j => hc.smul_right
  have hgs : ∀ j, tsupport (g j) ⊆ positiveDomain := fun j =>
    (tsupport_smul_subset_left _ _).trans hsupp
  have hgt : ∀ j, TextTest (g j) := fun j => ⟨hg j, hgc j, hgs j⟩
  have hpt : ∀ z ∈ positiveDomain, ⟪u z, Statement.gradient Θ z⟫_ℝ =
      ∑ j : Fin 3, ⟪u z, fderiv ℝ (g j) z (spatialDirection j)⟫_ℝ := by
    intro z hz
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hd : fderiv ℝ (g j) z = (fderiv ℝ Θ z).smulRight (EuclideanSpace.single j (1 : ℝ) : Space) :=
      fderiv_smul_const (hs.differentiable (by simp) z) _
    rw [hd, ContinuousLinearMap.smulRight_apply, inner_smul_right, EuclideanSpace.inner_single_right]
    have hgr : (Statement.gradient Θ z) j = fderiv ℝ Θ z (spatialDirection j) := by
      simp [Statement.gradient, Statement.«partial», derivative_eq_fderiv Θ hz, coordinates]
    rw [hgr]
    simp
    ring
  have hint : ∀ j, Integrable (fun z => ⟪u z, fderiv ℝ (g j) z (spatialDirection j)⟫_ℝ) :=
    fun j => integrable_inner_test hu'.continuousOn (textTest_deriv (hgt j) _)
  have hint2 : ∀ j, Integrable (fun z => ⟪fderiv ℝ u z (spatialDirection j), g j z⟫_ℝ) :=
    fun j => integrable_inner_test (contDiffOn_dir hu' _).continuousOn (hgt j)
  refine ⟨(integrable_finsetSum Finset.univ (fun j _ => hint j)).integrableOn.congr_fun
    (fun z hz => (hpt z hz).symm) hm, ?_⟩
  rw [setIntegral_congr_fun hm hpt, integral_finsetSum _ (fun j _ => (hint j).integrableOn)]
  have hJ : ∀ j : Fin 3, ∫ z in positiveDomain, ⟪u z, fderiv ℝ (g j) z (spatialDirection j)⟫_ℝ =
      -∫ z in positiveDomain, ⟪fderiv ℝ u z (spatialDirection j), g j z⟫_ℝ :=
    fun j => ibp_inner (spatialDirection j) hu' (hg j) (hgc j) (hgs j)
  rw [Finset.sum_congr rfl (fun j _ => hJ j), Finset.sum_neg_distrib,
    ← integral_finsetSum _ (fun j _ => (hint2 j).integrableOn), neg_eq_zero]
  have hz0 : ∀ z ∈ positiveDomain,
      ∑ j : Fin 3, ⟪fderiv ℝ u z (spatialDirection j), g j z⟫_ℝ = 0 := by
    intro z hz
    have hdz := hdiv z (positiveDomain_subset hz)
    simp only [Statement.divergence, Statement.«partial», derivative_eq_fderiv u hz] at hdz
    simp only [hgdef, inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [← Finset.mul_sum, hdz, mul_zero]
  rw [setIntegral_congr_fun hm hz0]
  simp

theorem strongTrace_of_continuous {u : Velocity} {u0 : Space → Space} (hc : ContinuousOn u domain)
    (h0 : ∀ x, u (x, 0) = u0 x) : StrongInitialTrace u u0 := by
  obtain rfl : u0 = fun x => u (x, 0) := funext fun x => (h0 x).symm
  intro R η hη
  set K := Metric.closedBall (0 : R3) R ×ˢ Icc (0 : ℝ) 1 with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : K ⊆ domain := fun z hz => ⟨mem_univ _, hz.2.1⟩
  have huc := hK.uniformContinuousOn_of_continuous (hc.mono hsub)
  set V := (volume (Metric.closedBall (0 : R3) R)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set ε := Real.sqrt (η / (2 * (V + 1))) with hεdef
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε2 : ε ^ 2 = η / (2 * (V + 1)) := Real.sq_sqrt (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall (fun t ht => ?_)
  have hbound : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖u (x, t) - u (x, 0)‖ ≤ ε := by
    intro x hx
    have hxt : (x, t) ∈ K := ⟨hx, ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩
    have hx0 : (x, (0 : ℝ)) ∈ K := ⟨hx, le_refl _, zero_le_one⟩
    have hd : dist (x, t) (x, (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht.1, max_eq_right ht.1.le]
      exact ht.2.trans_le (min_le_left _ _)
    have := hδ' (x, t) hxt (x, 0) hx0 hd
    rw [dist_eq_norm] at this
    exact this.le
  have hmt : MapsTo (fun x : R3 => (x, t)) univ domain := fun x _ => ⟨mem_univ _, ht.1.le⟩
  have hm0 : MapsTo (fun x : R3 => (x, (0 : ℝ))) univ domain := fun x _ => ⟨mem_univ _, Set.mem_Ici.mpr (le_refl _)⟩
  have hct : ContinuousOn (fun x : R3 => u (x, t) - u (x, 0)) (Metric.closedBall (0 : R3) R) :=
    ((hc.comp (continuous_id.prodMk continuous_const).continuousOn hmt).sub
      (hc.comp (continuous_id.prodMk continuous_const).continuousOn hm0)).mono (subset_univ _)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : R3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  refine ⟨MemLp.of_bound (hct.aestronglyMeasurable measurableSet_closedBall) ε
    ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall hbound)), ?_⟩
  have hle : ∫ x in Metric.closedBall (0 : R3) R, ‖u (x, t) - u (x, 0)‖ ^ 2 ≤
      ∫ x in Metric.closedBall (0 : R3) R, ε ^ 2 :=
    setIntegral_mono_on ((hct.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _))
      (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
      (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) 2)
  rw [setIntegral_const, smul_eq_mul] at hle
  simp only [Measure.real] at hle
  rw [← hV, hε2] at hle
  have : V * (η / (2 * (V + 1))) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- A solution smooth up to t = 0 is a solution of the trace weak class. -/
theorem traceWeak_of_smooth {ν : ℝ} {f : Velocity} (hf : Smooth f) {u0 : Space → Space} {u : Velocity}
    {p : Pressure} (hsol : SmoothSolution ν f u0 u p) : TraceWeakSolution ν f u0 u p :=
  ⟨lsi_of_continuous hsol.1.continuousOn, smooth_solutions_identity hf hsol,
    weakDivFree_of_smooth hsol.1 hsol.2.2.2.1, strongTrace_of_continuous hsol.1.continuousOn hsol.2.2.2.2⟩

/-- The comparator's whole-space class (with (7)) gives the weak class's energy condition. -/
theorem weakEnergy_of_rn {ν : ℝ} {u0 : R3 → R3} {f : R3 → ℝ → R3} {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessRn ν u0 f v p) : WeakEnergy (Function.uncurry v) := by
  obtain ⟨E, hE⟩ := h.globally_bounded_energy
  refine ⟨E, fun t ht => ⟨?_, hE t ht.le⟩⟩
  have := (h.integrable t ht.le).integrable_sq
  simpa using this

/-! ### 4. Two readings with divergence-free tests only -/

def DivTest (θ : Velocity) : Prop := TextTest θ ∧ ∀ z ∈ positiveDomain, Statement.divergence θ z = 0

/-- Printed (12) required only on divergence-free test fields. -/
def PrintedIdentityDiv (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, DivTest θ → TestTermsIntegrable f u p θ ∧ A u θ - B u θ = L ν u θ + F f θ - P p θ

/-- The identity with only the pressure sign corrected, on divergence-free test fields. -/
def PressureCorrectedIdentityDiv (ν : ℝ) (f u : Velocity) (p : Pressure) : Prop :=
  ∀ θ : Velocity, DivTest θ → TestTermsIntegrable f u p θ ∧ A u θ - B u θ = L ν u θ + F f θ + P p θ

theorem P_zero_of_div {p : Pressure} {θ : Velocity}
    (hθ : ∀ z ∈ positiveDomain, Statement.divergence θ z = 0) : P p θ = 0 := by
  unfold P
  rw [setIntegral_congr_fun isOpen_positiveDomain.measurableSet (g := fun _ => (0 : ℝ))
    (fun z hz => by simp [hθ z hz])]
  simp

theorem deg_printed_div (ν : ℝ) :
    DegenerateReading ν (PrintedIdentityDiv ν (fun _ => 0)) := fun _ _ _ hs hx =>
  Or.inl fun θ hθ hdiv => by
    have h1 := (hx θ ⟨hθ, hdiv⟩).2
    have h2 := (hs.momentum θ hθ).2
    rw [P_zero_of_div hdiv] at h1 h2
    linarith

theorem deg_pressure_corrected_div (ν : ℝ) :
    DegenerateReading ν (PressureCorrectedIdentityDiv ν (fun _ => 0)) := fun _ _ _ hs hx =>
  Or.inl fun θ hθ hdiv => by
    have h1 := (hx θ ⟨hθ, hdiv⟩).2
    have h2 := (hs.momentum θ hθ).2
    linarith

/-! ### 5. The pointwise degenerate identities give their weak forms (smooth solutions) -/

theorem integral_zero_of_eqOn {w : SpaceTime → Space} {θ : Velocity}
    (h : ∀ z ∈ domain, w z = 0) : ∫ z in positiveDomain, ⟪w z, θ z⟫_ℝ = 0 := by
  rw [setIntegral_congr_fun isOpen_positiveDomain.measurableSet (g := fun _ => (0 : ℝ))
    (fun z hz => by simp [h z (positiveDomain_subset hz)])]
  simp

theorem stationary_weak {v : R3 → ℝ → R3} (hu : Smooth (Function.uncurry v)) (h : Stationary v) :
    WeakStationary (Function.uncurry v) := fun θ hθ => by
  rw [A_eq hu hθ, integral_zero_of_eqOn (h.toUltra hu), neg_zero]

theorem pressureFree_weak {p : R3 → ℝ → ℝ} (hp : Smooth (Function.uncurry p)) (h : PressureFree p) :
    WeakPressureFree (Function.uncurry p) := fun θ hθ => by
  rw [P_eq hp hθ, integral_zero_of_eqOn (h.toUltra hp), neg_zero]

theorem pressureCancels_weak {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ} (hu : Smooth (Function.uncurry v))
    (hp : Smooth (Function.uncurry p)) (h : PressureCancels v p) :
    WeakPressureCancels (Function.uncurry v) (Function.uncurry p) := fun θ hθ => by
  have hc := h.toUltra hu hp
  have i1 : Integrable (fun z => ⟪Statement.timePartial (Function.uncurry v) z, θ z⟫_ℝ) :=
    integrable_inner_test (((smooth_D hu timeDirection).continuousOn).mono positiveDomain_subset) hθ
  have i2 : Integrable (fun z => ⟪Statement.gradient (Function.uncurry p) z, θ z⟫_ℝ) :=
    integrable_inner_test (((smooth_gradient hp).continuousOn).mono positiveDomain_subset) hθ
  rw [A_eq hu hθ, P_eq hp hθ, ← neg_add, ← integral_add i1.integrableOn i2.integrableOn, neg_eq_zero]
  rw [setIntegral_congr_fun isOpen_positiveDomain.measurableSet (g := fun _ => (0 : ℝ))
    (fun z hz => by
      have := hc z (positiveDomain_subset hz)
      simp only
      rw [← inner_add_left, this, inner_zero_left])]
  simp

/-! ### 6. Clay's (B), (D), (A), (C), smooth solutions, through the weak class -/

/-- (B), smooth solutions with the flow free (so also with velocity repeating, or with the erratum's
pressure), start of least period one, zero force: NOT MET under any degenerate weak reading `X`. -/
theorem B_smooth_degenerate_not_met_min (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) (Y : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop)
    (hY : ∀ u0 v p, freeSol ν u0 (fun _ _ => 0) v p → Y v p →
      X (Function.uncurry v) (Function.uncurry p)) :
    ¬ ClayBMinSol (freeSol ν) Y := by
  intro h
  apply B_weak_free_degenerate_not_met_min ν hν X hX
  intro u0 h0 hmin
  obtain ⟨v, p, hs, hy⟩ := h u0 h0 hmin
  exact ⟨_, _, traceWeak_of_smooth smooth_zero_force (smoothSolution_of_ns hs), hY u0 v p hs hy⟩

/-- (D), the same: MET (the primitive start, zero force). -/
theorem D_smooth_degenerate_met_min (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) (Y : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop)
    (hY : ∀ u0 f v p, freeSol ν u0 f v p → Y v p → X (Function.uncurry v) (Function.uncurry p)) :
    ClayDMinSol (freeSol ν) Y := by
  obtain ⟨u0, f, h0, hmin, hf, hno⟩ := D_weak_free_degenerate_met_min ν hν X hX
  exact ⟨u0, f, h0, hmin, hf, fun ⟨v, p, hs, hy⟩ =>
    hno ⟨_, _, traceWeak_of_smooth hf.smooth (smoothSolution_of_ns_force hs), hY u0 f v p hs hy⟩⟩

/-- (A), smooth solutions on all of space: NOT MET under any degenerate weak reading. -/
theorem A_smooth_degenerate_not_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) (Y : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop)
    (hY : ∀ u0 v p, NavierStokesExistenceAndSmoothnessRn ν u0 (fun _ _ => 0) v p → Y v p →
      X (Function.uncurry v) (Function.uncurry p)) :
    ¬ ClayAWith ν Y := by
  intro h
  apply A_weak_degenerate_not_met ν hν X hX
  intro u0 h0
  obtain ⟨v, p, hs, hy⟩ := h u0 h0
  exact ⟨_, _, traceWeak_of_smooth smooth_zero_force
    (smoothSolution_of_ns hs.toNavierStokesExistenceAndSmoothness), weakEnergy_of_rn hs, hY u0 v p hs hy⟩

/-- (C), the same: MET. -/
theorem C_smooth_degenerate_met (ν : ℝ) (hν : 0 < ν) (X : Velocity → Pressure → Prop)
    (hX : DegenerateReading ν X) (Y : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop)
    (hY : ∀ u0 f v p, NavierStokesExistenceAndSmoothnessRn ν u0 f v p → Y v p →
      X (Function.uncurry v) (Function.uncurry p)) :
    ClayCWith ν Y := by
  obtain ⟨u0, f, h0, hf, hno⟩ := C_weak_degenerate_met ν hν X hX
  exact ⟨u0, f, h0, hf, fun ⟨v, p, hs, hy⟩ => hno ⟨_, _, traceWeak_of_smooth hf.smooth
    (smoothSolution_of_ns_force hs.toNavierStokesExistenceAndSmoothness), weakEnergy_of_rn hs,
    hY u0 f v p hs hy⟩⟩

/-! ### 7. Named instances -/

/-- (B), smooth, flow free, least period one: the pointwise forms and the integral forms (text tests and
divergence-free tests). -/
theorem B_smooth_named_not_met_min (ν : ℝ) (hν : 0 < ν) :
    (¬ ClayBMinSol (freeSol ν) (fun v _ => Stationary v)) ∧
    (¬ ClayBMinSol (freeSol ν) PressureCancels) ∧
    (¬ ClayBMinSol (freeSol ν) (fun _ p => PressureFree p)) ∧
    (¬ ClayBMinSol (freeSol ν) (fun v p =>
      PrintedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p))) ∧
    (¬ ClayBMinSol (freeSol ν) (fun v p =>
      NSContinuation.TimeCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p))) ∧
    (¬ ClayBMinSol (freeSol ν) (fun v p =>
      NSContinuation.PressureCorrectedIdentity ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p))) ∧
    (¬ ClayBMinSol (freeSol ν) (fun v p =>
      PrintedIdentityDiv ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p))) ∧
    (¬ ClayBMinSol (freeSol ν) (fun v p =>
      PressureCorrectedIdentityDiv ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p))) :=
  ⟨B_smooth_degenerate_not_met_min ν hν _ (deg_stationary ν) _
      (fun _ _ _ hs hy => stationary_weak hs.velocity_smooth hy),
   B_smooth_degenerate_not_met_min ν hν _ (deg_pressure_cancels ν) _
      (fun _ _ _ hs hy => pressureCancels_weak hs.velocity_smooth hs.pressure_smooth hy),
   B_smooth_degenerate_not_met_min ν hν _ (deg_pressure_free ν) _
      (fun _ _ _ hs hy => pressureFree_weak hs.pressure_smooth hy),
   B_smooth_degenerate_not_met_min ν hν _ (deg_printed ν) _ (fun _ _ _ _ hy => hy),
   B_smooth_degenerate_not_met_min ν hν _ (deg_time_corrected ν) _ (fun _ _ _ _ hy => hy),
   B_smooth_degenerate_not_met_min ν hν _ (deg_pressure_corrected ν) _ (fun _ _ _ _ hy => hy),
   B_smooth_degenerate_not_met_min ν hν _ (deg_printed_div ν) _ (fun _ _ _ _ hy => hy),
   B_smooth_degenerate_not_met_min ν hν _ (deg_pressure_corrected_div ν) _ (fun _ _ _ _ hy => hy)⟩

/-- (D), smooth, flow free, least period one: MET under the pointwise forms (any force). -/
theorem D_smooth_named_met_min (ν : ℝ) (hν : 0 < ν) :
    ClayDMinSol (freeSol ν) (fun v _ => Stationary v) ∧
    ClayDMinSol (freeSol ν) PressureCancels ∧
    ClayDMinSol (freeSol ν) (fun _ p => PressureFree p) :=
  ⟨D_smooth_degenerate_met_min ν hν _ (deg_stationary ν) _
      (fun _ _ _ _ hs hy => stationary_weak hs.velocity_smooth hy),
   D_smooth_degenerate_met_min ν hν _ (deg_pressure_cancels ν) _
      (fun _ _ _ _ hs hy => pressureCancels_weak hs.velocity_smooth hs.pressure_smooth hy),
   D_smooth_degenerate_met_min ν hν _ (deg_pressure_free ν) _
      (fun _ _ _ _ hs hy => pressureFree_weak hs.pressure_smooth hy)⟩

/-- (A) NOT MET and (C) MET, smooth solutions on R^3, the two divergence-free-test readings. -/
theorem AC_smooth_div_tests (ν : ℝ) (hν : 0 < ν) :
    (¬ ClayAWith ν (fun v p =>
      PrintedIdentityDiv ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p))) ∧
    (¬ ClayAWith ν (fun v p =>
      PressureCorrectedIdentityDiv ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p))) :=
  ⟨A_smooth_degenerate_not_met ν hν _ (deg_printed_div ν) _ (fun _ _ _ _ hy => hy),
   A_smooth_degenerate_not_met ν hν _ (deg_pressure_corrected_div ν) _ (fun _ _ _ _ hy => hy)⟩

/-- (C), the two divergence-free-test readings: MET. The witness has zero force, so the identities below,
written with the zero force, are the identities for the actual data. -/
theorem C_smooth_div_tests (ν : ℝ) (hν : 0 < ν) :
    ClayCWith ν (fun v p =>
      PrintedIdentityDiv ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) ∧
    ClayCWith ν (fun v p =>
      PressureCorrectedIdentityDiv ν (fun _ => 0) (Function.uncurry v) (Function.uncurry p)) :=
  ⟨C_smooth_degenerate_met ν hν _ (deg_printed_div ν) _ (fun _ _ _ _ _ hy => hy),
   C_smooth_degenerate_met ν hν _ (deg_pressure_corrected_div ν) _ (fun _ _ _ _ _ hy => hy)⟩

/-! ### 8. Monotonicity: a smaller solution class or a further condition keeps the verdicts -/

theorem B_min_mono {S S' : SolNotion} {Y Y' : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop}
    (hS : ∀ u0 f v p, S' u0 f v p → S u0 f v p) (hY : ∀ v p, Y' v p → Y v p)
    (h : ¬ ClayBMinSol S Y) : ¬ ClayBMinSol S' Y' := fun hB => h fun u0 h0 hm => by
  obtain ⟨v, p, hs, hy⟩ := hB u0 h0 hm
  exact ⟨v, p, hS _ _ _ _ hs, hY v p hy⟩

theorem D_min_mono {S S' : SolNotion} {Y Y' : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop}
    (hS : ∀ u0 f v p, S' u0 f v p → S u0 f v p) (hY : ∀ v p, Y' v p → Y v p)
    (h : ClayDMinSol S Y) : ClayDMinSol S' Y' := by
  obtain ⟨u0, f, h0, hm, hf, hno⟩ := h
  exact ⟨u0, f, h0, hm, hf, fun ⟨v, p, hs, hy⟩ => hno ⟨v, p, hS _ _ _ _ hs, hY v p hy⟩⟩

end WrittenRows

#print axioms WrittenRows.smooth_solutions_identity
#print axioms WrittenRows.traceWeak_of_smooth
#print axioms WrittenRows.B_smooth_degenerate_not_met_min
#print axioms WrittenRows.D_smooth_degenerate_met_min
#print axioms WrittenRows.A_smooth_degenerate_not_met
#print axioms WrittenRows.C_smooth_degenerate_met
#print axioms WrittenRows.B_smooth_named_not_met_min
#print axioms WrittenRows.D_smooth_named_met_min
#print axioms WrittenRows.AC_smooth_div_tests
#print axioms WrittenRows.C_smooth_div_tests
#print axioms WrittenRows.B_min_mono
#print axioms WrittenRows.D_min_mono
