import WRStart
import WCFree

/- Written-rows part (28 Oct 2026). GCY.
   Weak form of the energy obstruction: a trace weak solution (the book's weak class with a strong local
   L^2 initial trace) whose energy over all of R^3 is bounded for almost every positive time cannot start
   from a repeating start other than zero. The strong trace carries the ball integrals of the start into the
   energy bound; a repeating start other than zero has unbounded ball integrals. Stated for the flow-free
   weak class (no periodicity asked of the solution), which gives the classes with periodic velocity too. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace WrittenRows
open NavierStokes.Comparator
open JustCheckin JustCheckin.Statement WeakClass OriginalWording
open CClosures (LocallySquareIntegrable HasInitialTrace)

/-! ### 1. Ball integrals of a repeating start other than zero are unbounded -/

theorem ball_integral_unbounded {g : R3 → R3} (hc : Continuous g) (hper : IsOnePeriodic g) {x0 : R3}
    (h0 : g x0 ≠ 0) (C : ℝ) : ∃ R : ℝ, C < ∫ x in Metric.closedBall (0 : R3) R, ‖g x‖ ^ 2 := by
  set F : R3 → ℝ := fun x => ‖g x‖ ^ 2 with hFdef
  have hFc : Continuous F := hc.norm.pow 2
  have hFnn : ∀ x, 0 ≤ F x := fun x => by positivity
  have hF0 : 0 < F x0 := by
    have := norm_pos_iff.mpr h0
    simp only [hFdef]; positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hFc x0 (F x0 / 2) (by linarith)
  set r : ℝ := min δ (1 / 4) with hrdef
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hrδ : r ≤ δ := min_le_left _ _
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  have hint : ∀ (y : R3) (ρ : ℝ), IntegrableOn F (Metric.closedBall y ρ) :=
    fun y ρ => hFc.continuousOn.integrableOn_compact (isCompact_closedBall y ρ)
  set c : ℝ := ∫ x in Metric.ball x0 r, F x with hcdef
  have hcpos : 0 < c := by
    have hlow : ∫ x in Metric.ball x0 r, (F x0 / 2) ≤ c := by
      apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        ((hint x0 r).mono_set Metric.ball_subset_closedBall) measurableSet_ball
      intro x hx
      have hx' : dist x x0 < δ := lt_of_lt_of_le (Metric.mem_ball.mp hx) hrδ
      have := hball x hx'
      rw [Real.dist_eq] at this
      have := (abs_lt.mp this).1
      linarith
    rw [setIntegral_const, smul_eq_mul] at hlow
    have hvol : 0 < (volume (Metric.ball x0 r)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x0 hr).ne' measure_ball_lt_top.ne
    have : 0 < (volume (Metric.ball x0 r)).toReal * (F x0 / 2) := by positivity
    simpa [Measure.real] using lt_of_lt_of_le this hlow
  have htr : ∀ n : ℕ,
      ∫ x in Metric.ball (x0 + (n : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) r, F x = c := by
    intro n
    set a : R3 := (n : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    rw [← integral_indicator measurableSet_ball, hcdef, ← integral_indicator measurableSet_ball,
      ← integral_add_right_eq_self _ a]
    congr 1
    funext x
    have hmem : x + a ∈ Metric.ball (x0 + a) r ↔ x ∈ Metric.ball x0 r := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hx : x ∈ Metric.ball x0 r
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
      simp only [hFdef]
      rw [shift_iter hper n x]
    · rw [indicator_of_notMem (fun h => hx (hmem.mp h)), indicator_of_notMem hx]
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
  refine ⟨‖x0‖ + N + 1, ?_⟩
  set S : ℕ → Set R3 := fun k => Metric.ball (x0 + (k : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) r
  have hdisj : Set.Pairwise (↑(Finset.range N) : Set ℕ) (Function.onFun Disjoint S) := by
    intro k _ l _ hkl
    apply Metric.ball_disjoint_ball
    rw [dist_add_left, dist_shift]
    have : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      rcases lt_or_gt_of_ne hkl with h | h
      · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  have hsub : (⋃ k ∈ Finset.range N, S k) ⊆ Metric.closedBall (0 : R3) (‖x0‖ + N + 1) := by
    intro x hx
    simp only [mem_iUnion, Finset.mem_range] at hx
    obtain ⟨k, hk, hx⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at h1
    have h2 : ‖x0 + (k : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ ‖x0‖ + k := by
      calc _ ≤ ‖x0‖ + ‖(k : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ := norm_add_le _ _
        _ = ‖x0‖ + k := by rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_natCast]
    have h3 : (k : ℝ) ≤ N := by exact_mod_cast hk.le
    have h4 := norm_le_norm_add_norm_sub' x (x0 + (k : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    linarith
  have hU := integral_biUnion_finset (μ := volume) (f := F) (Finset.range N)
    (fun k _ => measurableSet_ball)
    hdisj (fun k _ => (hint _ r).mono_set Metric.ball_subset_closedBall)
  have hle : ∫ x in ⋃ k ∈ Finset.range N, S k, F x ≤
      ∫ x in Metric.closedBall (0 : R3) (‖x0‖ + N + 1), F x :=
    setIntegral_mono_set (hint 0 _) (Eventually.of_forall hFnn) (Eventually.of_forall hsub)
  rw [hU] at hle
  simp only [htr, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  rw [div_lt_iff₀ hcpos] at hN
  linarith

/-! ### 2. The weak readings -/

/-- Energy over all of R^3 bounded for almost every positive time (the weakest form of the reading). -/
def WeakEnergyAE (u : Velocity) : Prop :=
  ∃ E : ℝ, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    Integrable (fun x => ‖u (x, t)‖ ^ 2) ∧ ∫ x, ‖u (x, t)‖ ^ 2 < E

theorem weakEnergyAE_of_weakEnergy {u : Velocity} (h : WeakEnergy u) : WeakEnergyAE u := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => hE t ht)⟩

theorem norm_sq_le_two (a b : R3) : ‖b‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
  have h := norm_sub_le a (a - b)
  rw [sub_sub_cancel] at h
  nlinarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a - b‖ - ‖a‖)]

/-- The core: a strong local L^2 trace equal to a repeating start other than zero is incompatible with
energy on R^3 bounded for almost every positive time. -/
theorem trace_no_energy {u0 : R3 → R3} (hc : Continuous u0) (hper : IsOnePeriodic u0) {x0 : R3}
    (h0 : u0 x0 ≠ 0) {u : Velocity} (htr : StrongInitialTrace u u0) (hE : WeakEnergyAE u) : False := by
  obtain ⟨E, hE⟩ := hE
  obtain ⟨R, hR⟩ := ball_integral_unbounded hc hper h0 (2 * 1 + 2 * |E|)
  obtain ⟨δ, hδ, hev⟩ := htr R 1 one_pos
  have hE' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) δ)),
      Integrable (fun x => ‖u (x, t)‖ ^ 2) ∧ ∫ x, ‖u (x, t)‖ ^ 2 < E :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hE
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) δ))).NeBot := by
    rw [ae_restrict_neBot, Real.volume_Ioo]
    simp [hδ]
  obtain ⟨t, ⟨hm, hlt⟩, hi, hEt⟩ := (hev.and hE').exists
  set B := Metric.closedBall (0 : R3) R
  have hi1 : IntegrableOn (fun x => ‖u (x, t) - u0 x‖ ^ 2) B := by
    have := hm.integrable_norm_pow (p := 2) (by norm_num)
    exact (by simpa using this : Integrable (fun x => ‖u (x, t) - u0 x‖ ^ 2) (volume.restrict B))
  have hi2 : IntegrableOn (fun x => ‖u (x, t)‖ ^ 2) B := hi.integrableOn
  have hi0 : IntegrableOn (fun x => ‖u0 x‖ ^ 2) B :=
    (hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hpt : ∫ x in B, ‖u0 x‖ ^ 2 ≤ ∫ x in B, (2 * ‖u (x, t) - u0 x‖ ^ 2 + 2 * ‖u (x, t)‖ ^ 2) :=
    setIntegral_mono_on hi0 ((hi1.const_mul 2).add (hi2.const_mul 2)) measurableSet_closedBall
      (fun x _ => by
        have := norm_sq_le_two (u (x, t)) (u0 x)
        linarith)
  rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul] at hpt
  have hball_le : ∫ x in B, ‖u (x, t)‖ ^ 2 ≤ ∫ x, ‖u (x, t)‖ ^ 2 :=
    setIntegral_le_integral hi (Eventually.of_forall fun x => by positivity)
  have : E ≤ |E| := le_abs_self E
  linarith

/-! ### 3. Clay's (B) and (D), weak solutions, with energy on R^3 -/

/-- (B), weak, velocity free, start of least period one and zero mean: the strongest (B) form. -/
def ClayBWeakFreeMinZeroWith (ν : ℝ) (X : Velocity → Pressure → Prop) : Prop :=
  ∀ u0 : Space → Space, InitialVelocityConditionPeriodic u0 → MinimalPeriodOne u0 →
    cubeIntegral u0 = 0 → ∃ (u : Velocity) (p : Pressure), TraceWeakSolution ν (fun _ => 0) u0 u p ∧ X u p

theorem B_weak_energy_not_met_minzero (ν : ℝ) :
    ¬ ClayBWeakFreeMinZeroWith ν (fun u _ => WeakEnergyAE u) := by
  intro h
  obtain ⟨u, p, hs, hE⟩ := h startZ startZ_periodic startZ_minimal startZ_mean
  obtain ⟨x0, hx0⟩ := startZ_somewhere
  exact trace_no_energy startZ_periodic.smooth.continuous startZ_periodic.isOnePeriodic hx0
    hs.initial_trace hE

theorem B_weak_energy_not_met_min (ν : ℝ) :
    ¬ ClayBWeakFreeMinWith ν (fun u _ => WeakEnergyAE u) := fun h =>
  B_weak_energy_not_met_minzero ν fun u0 h0 hm _ => h u0 h0 hm

theorem B_weak_energy_not_met (ν : ℝ) : ¬ ClayBWeakFreeWith ν (fun u _ => WeakEnergyAE u) :=
  fun h => B_weak_energy_not_met_min ν fun u0 h0 _ => h u0 h0

/-- With periodic velocity (10) asked as well, and the uniform energy form of the weak class. -/
theorem B_weak_energy_periodic_not_met_min (ν : ℝ) : ¬ ClayBWeakMinWith ν (fun u _ => WeakEnergy u) :=
  fun h => B_weak_energy_not_met_min ν fun u0 h0 hm => by
    obtain ⟨u, p, hs, -, hE⟩ := h u0 h0 hm
    exact ⟨u, p, hs, weakEnergyAE_of_weakEnergy hE⟩

theorem D_weak_energy_met_min (ν : ℝ) : ClayDWeakFreeMinWith ν (fun u _ => WeakEnergyAE u) :=
  ⟨startC 1, fun _ _ => 0, startC_periodic 1, startC_minimal 1, zero_force_periodic,
    fun ⟨u, p, hs, hE⟩ => trace_no_energy (startC_continuous 1) (startC_periodic 1).isOnePeriodic
      (startC_ne_zero one_ne_zero) hs.initial_trace hE⟩

theorem D_weak_energy_met (ν : ℝ) : ClayDWeakFreeWith ν (fun u _ => WeakEnergyAE u) := by
  obtain ⟨u0, f, h0, -, hf, hno⟩ := D_weak_energy_met_min ν
  exact ⟨u0, f, h0, hf, hno⟩

theorem D_weak_energy_periodic_met_min (ν : ℝ) : ClayDWeakMinWith ν (fun u _ => WeakEnergy u) := by
  obtain ⟨u0, f, h0, hmin, hf, hno⟩ := D_weak_energy_met_min ν
  exact ⟨u0, f, h0, hmin, hf, fun ⟨u, p, hs, _, hE⟩ => hno ⟨u, p, hs, weakEnergyAE_of_weakEnergy hE⟩⟩

/-! ### 4. Zero average velocity, weak form -/

/-- Zero cell average at almost every positive time (the weakest form of the reading). -/
def WeakZeroMeanAE (u : Velocity) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), cubeIntegral (fun x => u (x, t)) = 0

theorem cubeIntegral_eq_set (G : Space → Space) :
    cubeIntegral G = ∫ x in (coordinates : Space → Coords) ⁻¹' cube, G x := by
  have hmp : MeasurePreserving (coordinates : Space → Coords) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hemb : MeasurableEmbedding (coordinates : Space → Coords) :=
    coordinates.toHomeomorph.measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb (fun y => G (coordinates.symm y)) cube
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

theorem cube_subset_ball : (coordinates : Space → Coords) ⁻¹' cube ⊆ Metric.closedBall (0 : Space) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hb : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ 1 := by
    intro i
    have h1 : 0 ≤ coordinates x i := hx.1 i
    have h2 : coordinates x i ≤ 1 := hx.2 i
    have e : coordinates x i = x i := rfl
    rw [e] at h1 h2
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  have hs : ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ 4 := by
    rw [Fin.sum_univ_three]; linarith [hb 0, hb 1, hb 2]
  calc Real.sqrt (∑ i : Fin 3, ‖x i‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hs
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem le_amgm (s a : ℝ) (ha : 0 < a) : s ≤ a / 2 + s ^ 2 / (2 * a) := by
  have h : 0 ≤ (s - a) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
  have e : (s - a) ^ 2 / (2 * a) = s ^ 2 / (2 * a) - s + a / 2 := by field_simp; ring
  linarith

/-- The core: a strong local L^2 trace equal to a start with nonzero cell average is incompatible with
zero cell average at almost every positive time. -/
theorem trace_no_zero_mean {u0 : R3 → R3} (hc : Continuous u0) (hM : cubeIntegral u0 ≠ 0)
    {u : Velocity} (htr : StrongInitialTrace u u0) (hz : WeakZeroMeanAE u) : False := by
  set B := Metric.closedBall (0 : Space) 2 with hB
  set K := (coordinates : Space → Coords) ⁻¹' cube with hK
  have hKm : MeasurableSet K := measurableSet_Icc.preimage coordinates.continuous.measurable
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  set m := ‖cubeIntegral u0‖ with hm
  have hmpos : 0 < m := norm_pos_iff.mpr hM
  set V := (volume B).toReal with hV
  have hVpos : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 (by norm_num)).ne'
      measure_closedBall_lt_top.ne
  set a := m / (2 * V) with ha
  have hapos : 0 < a := by positivity
  obtain ⟨δ, hδ, hev⟩ := htr 2 (a * m / 2) (by positivity)
  have hz' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) δ)), cubeIntegral (fun x => u (x, t)) = 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hz
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) δ))).NeBot := by
    rw [ae_restrict_neBot, Real.volume_Ioo]
    simp [hδ]
  obtain ⟨t, ⟨hmem, hlt⟩, h0⟩ := (hev.and hz').exists
  set w : Space → Space := fun x => u (x, t) - u0 x with hw
  have hwB : IntegrableOn w B := hmem.integrable (by norm_num)
  have hw2B : IntegrableOn (fun x => ‖w x‖ ^ 2) B := by
    have := hmem.integrable_norm_pow (p := 2) (by norm_num)
    exact (by simpa using this : Integrable (fun x => ‖w x‖ ^ 2) (volume.restrict B))
  have hu0B : IntegrableOn u0 B := hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have huK : IntegrableOn (fun x => u (x, t)) K :=
    ((hwB.add hu0B).mono_set cube_subset_ball).congr_fun (fun x _ => by simp [hw]) hKm
  have hdiff : cubeIntegral (fun x => u (x, t)) - cubeIntegral u0 = ∫ x in K, w x := by
    rw [cubeIntegral_eq_set, cubeIntegral_eq_set, ← integral_sub huK
      (hu0B.mono_set cube_subset_ball)]
  rw [h0, zero_sub] at hdiff
  have h1 : m ≤ ∫ x in K, ‖w x‖ := by
    have := congrArg norm hdiff
    rw [norm_neg] at this
    rw [hm, this]
    exact norm_integral_le_integral_norm _
  have h2 : ∫ x in K, ‖w x‖ ≤ ∫ x in B, ‖w x‖ :=
    setIntegral_mono_set hwB.norm (Eventually.of_forall fun x => norm_nonneg _)
      (Eventually.of_forall cube_subset_ball)
  have h3 : ∫ x in B, ‖w x‖ ≤ ∫ x in B, (a / 2 + ‖w x‖ ^ 2 / (2 * a)) :=
    setIntegral_mono_on hwB.norm ((integrableOn_const measure_closedBall_lt_top.ne).add
      (hw2B.div_const _)) measurableSet_closedBall (fun x _ => le_amgm _ a hapos)
  have hc1 : Integrable (fun _ : Space => a / 2) (volume.restrict B) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hc2 : Integrable (fun x => ‖w x‖ ^ 2 / (2 * a)) (volume.restrict B) := hw2B.div_const _
  rw [integral_add hc1 hc2, setIntegral_const, integral_div, smul_eq_mul] at h3
  have hVe : (volume.restrict B univ).toReal = V := by rw [Measure.restrict_apply_univ]
  have hlt' : (∫ x in B, ‖w x‖ ^ 2) / (2 * a) < m / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (∫ x in B, ‖w x‖ ^ 2) < a * m / 2 := hlt
    nlinarith
  have hfirst : V * (a / 2) = m / 4 := by rw [ha]; field_simp; ring
  simp only [Measure.real] at h3
  rw [← hV] at h3
  linarith

/-- (B), weak, velocity free, start of least period one: zero average velocity makes it NOT MET. -/
theorem B_weak_zero_mean_not_met_min (ν : ℝ) :
    ¬ ClayBWeakFreeMinWith ν (fun u _ => WeakZeroMeanAE u) := by
  intro h
  obtain ⟨c, -, hM⟩ := exists_mean_ne
  obtain ⟨u, p, hs, hz⟩ := h (startC c) (startC_periodic c) (startC_minimal c)
  exact trace_no_zero_mean (startC_continuous c) hM hs.initial_trace hz

theorem B_weak_zero_mean_not_met (ν : ℝ) : ¬ ClayBWeakFreeWith ν (fun u _ => WeakZeroMeanAE u) :=
  fun h => B_weak_zero_mean_not_met_min ν fun u0 h0 _ => h u0 h0

theorem D_weak_zero_mean_met_min (ν : ℝ) : ClayDWeakFreeMinWith ν (fun u _ => WeakZeroMeanAE u) := by
  obtain ⟨c, -, hM⟩ := exists_mean_ne
  exact ⟨startC c, fun _ _ => 0, startC_periodic c, startC_minimal c, zero_force_periodic,
    fun ⟨u, p, hs, hz⟩ => trace_no_zero_mean (startC_continuous c) hM hs.initial_trace hz⟩

theorem D_weak_zero_mean_met (ν : ℝ) : ClayDWeakFreeWith ν (fun u _ => WeakZeroMeanAE u) := by
  obtain ⟨u0, f, h0, -, hf, hno⟩ := D_weak_zero_mean_met_min ν
  exact ⟨u0, f, h0, hf, hno⟩

end WrittenRows

#print axioms WrittenRows.ball_integral_unbounded
#print axioms WrittenRows.trace_no_energy
#print axioms WrittenRows.B_weak_energy_not_met_minzero
#print axioms WrittenRows.B_weak_energy_not_met
#print axioms WrittenRows.B_weak_energy_periodic_not_met_min
#print axioms WrittenRows.D_weak_energy_met_min
#print axioms WrittenRows.D_weak_energy_met
#print axioms WrittenRows.D_weak_energy_periodic_met_min
#print axioms WrittenRows.trace_no_zero_mean
#print axioms WrittenRows.B_weak_zero_mean_not_met_min
#print axioms WrittenRows.B_weak_zero_mean_not_met
#print axioms WrittenRows.D_weak_zero_mean_met_min
#print axioms WrittenRows.D_weak_zero_mean_met
