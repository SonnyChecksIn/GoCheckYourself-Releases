import WCWitness

/- Written-rows part (28 Oct 2026). GCY.
   Start-level readings of (B) and (D) (finite energy over all of space, zero average velocity, a smooth
   zero extension) with a start of least period one along each coordinate, for EVERY solution notion that
   takes the start pointwise at t = 0: Clay's 2000 class (velocity repeats), the erratum's class (velocity
   and pressure repeat), the class with the flow free (the erratum's label read word for word), and the
   class smooth only for t > 0 and continuous up to t = 0.

   The starts are `startC c = prim + c e1`, where `prim` is the book's primitive start
   (sin 2πy + sin 2πz, sin 2πx, 0), whose least periods are one (existing Lean). The constant part makes
   the start nonzero at the origin and gives it a nonzero cell average for c = 1 or c = 2 (no integral
   of a sine is computed: the two averages differ by e1). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
open InnerProductSpace
open scoped Laplacian
namespace WrittenRows
open NavierStokes.Comparator
open JustCheckin JustCheckin.Statement WeakClass OriginalWording

/-! ### 1. The starts -/

def startC (c : ℝ) : R3 → R3 := fun x => prim x + c • e1

theorem startC_periodic (c : ℝ) : InitialVelocityConditionPeriodic (startC c) := by
  have hp := prim_periodic_start
  refine { div_free := ?_, smooth := ?_, isOnePeriodic := ?_ }
  · intro x
    have h := hp.div_free x
    have hd : fderiv ℝ (startC c) x = fderiv ℝ prim x := fderiv_add_const (c • e1)
    unfold NavierStokes.Comparator.divergence at h ⊢
    rw [hd]
    exact h
  · exact hp.smooth.add contDiff_const
  · intro x i
    show prim (x + EuclideanSpace.single i 1) + c • e1 = prim x + c • e1
    rw [hp.isOnePeriodic x i]

theorem startC_minimal (c : ℝ) : MinimalPeriodOne (startC c) := by
  intro j a ha hper
  refine prim_minimal j a ha (fun x => ?_)
  have h := hper x
  simp only [startC] at h
  exact add_right_cancel h

theorem startC_continuous (c : ℝ) : Continuous (startC c) :=
  (startC_periodic c).smooth.continuous

theorem startC_origin (c : ℝ) : startC c 0 0 = c := by
  simp only [startC, PiLp.add_apply, PiLp.smul_apply, prim_apply0]
  simp [sn, CloseReadings.Witness.s, e1]

theorem startC_ne_zero {c : ℝ} (hc : c ≠ 0) : startC c 0 ≠ 0 := by
  intro h
  have h0 := startC_origin c
  rw [h] at h0
  exact hc (by simpa using h0.symm)

theorem cube_startC (c : ℝ) : cubeIntegral (startC c) = cubeIntegral prim + c • e1 := by
  have h1 : IntegrableOn (fun x : Coords => prim (coordinates.symm x)) cube :=
    (prim_continuous.comp coordinates.symm.continuous).integrableOn_Icc
  have h2 : IntegrableOn (fun _ : Coords => c • e1) cube := continuous_const.integrableOn_Icc
  have h := integral_add h1 h2
  rw [← NSLemmas.cubeIntegral_const (c • e1)]
  exact h

/-- One of the two starts `startC 1`, `startC 2` has a nonzero cell average. -/
theorem exists_mean_ne : ∃ c : ℝ, c ≠ 0 ∧ cubeIntegral (startC c) ≠ 0 := by
  by_cases h : cubeIntegral (startC 1) = 0
  · refine ⟨2, two_ne_zero, fun h2 => ?_⟩
    rw [cube_startC] at h h2
    have k1 : (1 : ℝ) • e1 = -cubeIntegral prim := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    have k2 : (2 : ℝ) • e1 = -cubeIntegral prim := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
    have k3 : ((2 : ℝ) - 1) • e1 = 0 := by rw [sub_smul, k1, k2, sub_self]
    norm_num at k3
    exact e1_ne_zero k3
  · exact ⟨1, one_ne_zero, h⟩

/-! ### 2. A repeating, continuous start other than zero has infinite energy on R^3 -/

theorem shift_iter {g : R3 → R3} (hper : IsOnePeriodic g) (n : ℕ) (x : R3) :
    g (x + (n : ℝ) • EuclideanSpace.single (0 : Fin 3) 1) = g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have h := hper (x + (n : ℝ) • EuclideanSpace.single (0 : Fin 3) 1) 0
    rw [← h]
    congr 1
    push_cast
    rw [add_smul, one_smul, add_assoc]

theorem dist_shift (k l : ℕ) :
    dist ((k : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ((l : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = |(k : ℝ) - l| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

theorem periodic_not_memLp {g : R3 → R3} (hc : Continuous g) (hper : IsOnePeriodic g)
    (h0 : g 0 ≠ 0) : ¬ MemLp (fun x => ‖g x‖) 2 := by
  intro hm
  set F : R3 → ℝ := fun x => ‖g x‖ ^ 2 with hFdef
  have hint : Integrable F := by
    have := hm.integrable_sq
    simpa [hFdef] using this
  have hFc : Continuous F := hc.norm.pow 2
  have hFnn : ∀ x, 0 ≤ F x := fun x => by positivity
  have hF0 : 0 < F 0 := by
    have := norm_pos_iff.mpr h0
    simp only [hFdef]; positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hFc 0 (F 0 / 2) (by linarith)
  set r : ℝ := min δ (1 / 4) with hrdef
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hrδ : r ≤ δ := min_le_left _ _
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  set c : ℝ := ∫ x in Metric.ball (0 : R3) r, F x with hcdef
  have hvol : 0 < (volume (Metric.ball (0 : R3) r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hcpos : 0 < c := by
    have hlow : ∫ x in Metric.ball (0 : R3) r, (F 0 / 2) ≤ c := by
      apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
        measurableSet_ball
      intro x hx
      have hx' : dist x 0 < δ := lt_of_lt_of_le (Metric.mem_ball.mp hx) hrδ
      have := hball x hx'
      rw [Real.dist_eq] at this
      have := (abs_lt.mp this).1
      linarith
    rw [setIntegral_const, smul_eq_mul] at hlow
    have : 0 < (volume (Metric.ball (0 : R3) r)).toReal * (F 0 / 2) := by positivity
    simpa [Measure.real] using lt_of_lt_of_le this hlow
  -- translation invariance on the shifted balls
  have htr : ∀ n : ℕ, ∫ x in Metric.ball ((n : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) r, F x
      = c := by
    intro n
    set a : R3 := (n : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    rw [← integral_indicator measurableSet_ball, hcdef, ← integral_indicator measurableSet_ball,
      ← integral_add_right_eq_self _ a]
    congr 1
    funext x
    have hmem : x + a ∈ Metric.ball a r ↔ x ∈ Metric.ball (0 : R3) r := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hx : x ∈ Metric.ball (0 : R3) r
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
      simp only [hFdef]
      rw [shift_iter hper n x]
    · rw [indicator_of_notMem (fun h => hx (hmem.mp h)), indicator_of_notMem hx]
  have hsum : ∀ N : ℕ, (N : ℝ) * c ≤ ∫ x, F x := by
    intro N
    set S : ℕ → Set R3 := fun k => Metric.ball ((k : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) r
    have hdisj : Set.Pairwise (↑(Finset.range N) : Set ℕ) (Function.onFun Disjoint S) := by
      intro k _ l _ hkl
      apply Metric.ball_disjoint_ball
      rw [dist_shift]
      have : (1 : ℝ) ≤ |(k : ℝ) - l| := by
        rcases lt_or_gt_of_ne hkl with h | h
        · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    have hU := integral_biUnion_finset (μ := volume) (f := F) (Finset.range N)
      (fun k _ => measurableSet_ball) hdisj (fun k _ => hint.integrableOn)
    have hle : ∫ x in ⋃ k ∈ Finset.range N, S k, F x ≤ ∫ x, F x :=
      setIntegral_le_integral hint (Eventually.of_forall hFnn)
    rw [hU] at hle
    simp only [htr, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    exact hle
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, F x) / c)
  have h1 := hsum N
  rw [div_lt_iff₀ hcpos] at hN
  linarith

/-! ### 3. Solution notions with the start taken pointwise, and the three start-level obstructions -/

abbrev SolNotion := (R3 → R3) → (R3 → ℝ → R3) → (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop

def PointwiseStart (Sol : SolNotion) : Prop :=
  ∀ u0 f v p, Sol u0 f v p → ∀ x, v x 0 = u0 x

theorem no_energy (Sol : SolNotion) (hS : PointwiseStart Sol) {c : ℝ} (hc : c ≠ 0)
    (f : R3 → ℝ → R3) :
    ¬ ∃ v p, Sol (startC c) f v p ∧ WholeSpaceEnergy v := by
  rintro ⟨v, p, hs, hE⟩
  have h0 := hE.integrable 0 le_rfl
  have he : (fun x => ‖v x 0‖) = fun x => ‖startC c x‖ := funext fun x => by rw [hS _ _ _ _ hs x]
  rw [he] at h0
  exact periodic_not_memLp (startC_continuous c) (startC_periodic c).isOnePeriodic
    (startC_ne_zero hc) h0

theorem no_zero_mean (Sol : SolNotion) (hS : PointwiseStart Sol) {c : ℝ}
    (hM : cubeIntegral (startC c) ≠ 0) (f : R3 → ℝ → R3) :
    ¬ ∃ v p, Sol (startC c) f v p ∧ ZeroMeanVelocity v := by
  rintro ⟨v, p, hs, hm⟩
  have h0 := hm 0 le_rfl
  have he : (fun x : R3 => v x 0) = startC c := funext (hS _ _ _ _ hs)
  rw [he] at h0
  exact hM h0

theorem no_zero_extension (Sol : SolNotion) (hS : PointwiseStart Sol) {c : ℝ} (hc : c ≠ 0)
    (f : R3 → ℝ → R3) :
    ¬ ∃ v p, Sol (startC c) f v p ∧ SmoothZeroExtension v p := by
  rintro ⟨v, p, hs, V, P, hV, -, hVv, -, hV0, -⟩
  have h0 : Function.uncurry V ((0 : R3), (0 : ℝ)) = 0 :=
    NSLemmas.zero_on_past_boundary (Function.uncurry V) hV.continuous
      (fun z hz => hV0 z.1 z.2 hz) 0
  have h1 : V 0 0 = startC c 0 := by rw [hVv 0 0 le_rfl, hS _ _ _ _ hs]
  exact startC_ne_zero hc (h1.symm.trans h0)

/-! ### 4. Clay's (B) and (D) with the minimal-period reading, for any such notion -/

/-- (B) under the minimal-period reading for the solution notion `Sol` with extra condition `X`. -/
def ClayBMinSol (Sol : SolNotion) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∀ u0 : R3 → R3, InitialVelocityConditionPeriodic u0 → MinimalPeriodOne u0 →
    ∃ v p, Sol u0 (fun _ _ => 0) v p ∧ X v p

/-- (D) under the minimal-period reading: some repeating start of least period one and some force (8),
(9) have no `Sol`-solution with the extra condition `X`. -/
def ClayDMinSol (Sol : SolNotion) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionPeriodic u0 ∧ MinimalPeriodOne u0 ∧
    ForceConditionPeriodic f ∧ ¬ ∃ v p, Sol u0 f v p ∧ X v p

theorem B_min_energy_not_met (Sol : SolNotion) (hS : PointwiseStart Sol) :
    ¬ ClayBMinSol Sol (fun v _ => WholeSpaceEnergy v) := fun h =>
  no_energy Sol hS one_ne_zero _ (h (startC 1) (startC_periodic 1) (startC_minimal 1))

theorem D_min_energy_met (Sol : SolNotion) (hS : PointwiseStart Sol) :
    ClayDMinSol Sol (fun v _ => WholeSpaceEnergy v) :=
  ⟨startC 1, fun _ _ => 0, startC_periodic 1, startC_minimal 1, zero_force_periodic,
    no_energy Sol hS one_ne_zero _⟩

theorem B_min_zero_mean_not_met (Sol : SolNotion) (hS : PointwiseStart Sol) :
    ¬ ClayBMinSol Sol (fun v _ => ZeroMeanVelocity v) := fun h => by
  obtain ⟨c, -, hM⟩ := exists_mean_ne
  exact no_zero_mean Sol hS hM _ (h (startC c) (startC_periodic c) (startC_minimal c))

theorem D_min_zero_mean_met (Sol : SolNotion) (hS : PointwiseStart Sol) :
    ClayDMinSol Sol (fun v _ => ZeroMeanVelocity v) := by
  obtain ⟨c, -, hM⟩ := exists_mean_ne
  exact ⟨startC c, fun _ _ => 0, startC_periodic c, startC_minimal c, zero_force_periodic,
    no_zero_mean Sol hS hM _⟩

theorem B_min_zero_extension_not_met (Sol : SolNotion) (hS : PointwiseStart Sol) :
    ¬ ClayBMinSol Sol SmoothZeroExtension := fun h =>
  no_zero_extension Sol hS one_ne_zero _ (h (startC 1) (startC_periodic 1) (startC_minimal 1))

theorem D_min_zero_extension_met (Sol : SolNotion) (hS : PointwiseStart Sol) :
    ClayDMinSol Sol SmoothZeroExtension :=
  ⟨startC 1, fun _ _ => 0, startC_periodic 1, startC_minimal 1, zero_force_periodic,
    no_zero_extension Sol hS one_ne_zero _⟩

/-- Without the minimal-period reading the same starts work (they are admissible starts of (8)). -/
def ClayBSol (Sol : SolNotion) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∀ u0 : R3 → R3, InitialVelocityConditionPeriodic u0 → ∃ v p, Sol u0 (fun _ _ => 0) v p ∧ X v p

def ClayDSol (Sol : SolNotion) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∃ (u0 : R3 → R3) (f : R3 → ℝ → R3), InitialVelocityConditionPeriodic u0 ∧
    ForceConditionPeriodic f ∧ ¬ ∃ v p, Sol u0 f v p ∧ X v p

theorem not_B_of_min {Sol : SolNotion} {X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop}
    (h : ¬ ClayBMinSol Sol X) : ¬ ClayBSol Sol X := fun hB => h fun u0 h0 _ => hB u0 h0

theorem D_of_min {Sol : SolNotion} {X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop}
    (h : ClayDMinSol Sol X) : ClayDSol Sol X := by
  obtain ⟨u0, f, h0, -, hf, hno⟩ := h
  exact ⟨u0, f, h0, hf, hno⟩

/-! ### 5. The four solution notions -/

/-- Clay's 2000 class for (B), (D): (1), (2), (3), (10), (11), the velocity repeats. -/
def origSol (ν : ℝ) : SolNotion := fun u0 f v p => ClaySolution ν u0 f v p

/-- The erratum as intended: velocity and pressure repeat (the comparator's periodic class). -/
def erratumSol (ν : ℝ) : SolNotion := fun u0 f v p => NavierStokesExistenceAndSmoothnessPeriodic ν u0 f v p

/-- The flow free: (1), (2), (3), (11) with no periodicity asked of the solution (the erratum's label
read word for word, with or without repeating pressure added as an extra condition). -/
def freeSol (ν : ℝ) : SolNotion := fun u0 f v p => NavierStokesExistenceAndSmoothness ν u0 f v p

/-- The smoothness reading "C^∞ for t > 0, continuous at t = 0": the equations hold for t > 0. -/
structure PositiveTimeSolution (ν : ℝ) (u0 : R3 → R3) (f : R3 → ℝ → R3) (v : R3 → ℝ → R3)
    (p : R3 → ℝ → ℝ) : Prop where
  velocity_continuous : ContinuousOn (Function.uncurry v) (univ ×ˢ Ici 0)
  velocity_smooth : ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ioi 0)
  pressure_smooth : ContDiffOn ℝ ∞ (Function.uncurry p) (univ ×ˢ Ioi 0)
  navier_stokes : ∀ x, ∀ t > 0,
    deriv (v x ·) t + fderiv ℝ (v · t) x (v x t) = ν • Δ (v · t) x - gradient (p · t) x + f x t
  div_free : ∀ x, ∀ t > 0, NavierStokes.Comparator.divergence (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u0 x

def positiveSol (ν : ℝ) : SolNotion := fun u0 f v p => PositiveTimeSolution ν u0 f v p

theorem origSol_pointwise (ν : ℝ) : PointwiseStart (origSol ν) :=
  fun _ _ _ _ h => h.initial_condition
theorem erratumSol_pointwise (ν : ℝ) : PointwiseStart (erratumSol ν) :=
  fun _ _ _ _ h => h.initial_condition
theorem freeSol_pointwise (ν : ℝ) : PointwiseStart (freeSol ν) :=
  fun _ _ _ _ h => h.initial_condition
theorem positiveSol_pointwise (ν : ℝ) : PointwiseStart (positiveSol ν) :=
  fun _ _ _ _ h => h.initial_condition

/-- The named instances: (B) NOT MET and (D) MET, minimal-period reading, for the 2000 class, the
erratum's class, the flow-free class and the positive-time class, at every viscosity. -/
theorem B_min_readings_not_met (ν : ℝ) :
    (¬ ClayBMinSol (origSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBMinSol (origSol ν) (fun v _ => ZeroMeanVelocity v)) ∧
    (¬ ClayBMinSol (origSol ν) SmoothZeroExtension) ∧
    (¬ ClayBMinSol (erratumSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBMinSol (erratumSol ν) (fun v _ => ZeroMeanVelocity v)) ∧
    (¬ ClayBMinSol (erratumSol ν) SmoothZeroExtension) ∧
    (¬ ClayBMinSol (freeSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBMinSol (freeSol ν) (fun v _ => ZeroMeanVelocity v)) ∧
    (¬ ClayBMinSol (freeSol ν) SmoothZeroExtension) ∧
    (¬ ClayBMinSol (positiveSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBMinSol (positiveSol ν) (fun v _ => ZeroMeanVelocity v)) :=
  ⟨B_min_energy_not_met _ (origSol_pointwise ν), B_min_zero_mean_not_met _ (origSol_pointwise ν),
   B_min_zero_extension_not_met _ (origSol_pointwise ν),
   B_min_energy_not_met _ (erratumSol_pointwise ν), B_min_zero_mean_not_met _ (erratumSol_pointwise ν),
   B_min_zero_extension_not_met _ (erratumSol_pointwise ν),
   B_min_energy_not_met _ (freeSol_pointwise ν), B_min_zero_mean_not_met _ (freeSol_pointwise ν),
   B_min_zero_extension_not_met _ (freeSol_pointwise ν),
   B_min_energy_not_met _ (positiveSol_pointwise ν), B_min_zero_mean_not_met _ (positiveSol_pointwise ν)⟩

theorem D_min_readings_met (ν : ℝ) :
    ClayDMinSol (origSol ν) (fun v _ => WholeSpaceEnergy v) ∧
    ClayDMinSol (origSol ν) (fun v _ => ZeroMeanVelocity v) ∧
    ClayDMinSol (origSol ν) SmoothZeroExtension ∧
    ClayDMinSol (erratumSol ν) (fun v _ => WholeSpaceEnergy v) ∧
    ClayDMinSol (erratumSol ν) (fun v _ => ZeroMeanVelocity v) ∧
    ClayDMinSol (erratumSol ν) SmoothZeroExtension ∧
    ClayDMinSol (freeSol ν) (fun v _ => WholeSpaceEnergy v) ∧
    ClayDMinSol (freeSol ν) (fun v _ => ZeroMeanVelocity v) ∧
    ClayDMinSol (freeSol ν) SmoothZeroExtension ∧
    ClayDMinSol (positiveSol ν) (fun v _ => WholeSpaceEnergy v) ∧
    ClayDMinSol (positiveSol ν) (fun v _ => ZeroMeanVelocity v) :=
  ⟨D_min_energy_met _ (origSol_pointwise ν), D_min_zero_mean_met _ (origSol_pointwise ν),
   D_min_zero_extension_met _ (origSol_pointwise ν),
   D_min_energy_met _ (erratumSol_pointwise ν), D_min_zero_mean_met _ (erratumSol_pointwise ν),
   D_min_zero_extension_met _ (erratumSol_pointwise ν),
   D_min_energy_met _ (freeSol_pointwise ν), D_min_zero_mean_met _ (freeSol_pointwise ν),
   D_min_zero_extension_met _ (freeSol_pointwise ν),
   D_min_energy_met _ (positiveSol_pointwise ν), D_min_zero_mean_met _ (positiveSol_pointwise ν)⟩

/-! ### 6. The reading "the (B) start has zero mean": a start of least period one and zero mean -/

theorem periodic_not_memLp' {g : R3 → R3} (hc : Continuous g) (hper : IsOnePeriodic g) {x0 : R3}
    (h0 : g x0 ≠ 0) : ¬ MemLp (fun x => ‖g x‖) 2 := by
  intro hm
  apply periodic_not_memLp (g := fun x => g (x + x0)) (hc.comp (continuous_id.add continuous_const))
    (fun x i => by
      show g (x + EuclideanSpace.single i 1 + x0) = g (x + x0)
      rw [add_right_comm, hper])
    (by simpa using h0)
  exact hm.comp_measurePreserving (measurePreserving_add_right volume x0)

def startZ : R3 → R3 := fun x => prim x - cubeIntegral prim

theorem startZ_periodic : InitialVelocityConditionPeriodic startZ := by
  have hp := prim_periodic_start
  refine { div_free := ?_, smooth := ?_, isOnePeriodic := ?_ }
  · intro x
    have h := hp.div_free x
    have hd : fderiv ℝ startZ x = fderiv ℝ prim x := fderiv_sub_const (cubeIntegral prim)
    unfold NavierStokes.Comparator.divergence at h ⊢
    rw [hd]
    exact h
  · exact hp.smooth.sub contDiff_const
  · intro x i
    show prim (x + EuclideanSpace.single i 1) - cubeIntegral prim = prim x - cubeIntegral prim
    rw [hp.isOnePeriodic x i]

theorem startZ_minimal : MinimalPeriodOne startZ := by
  intro j a ha hper
  refine prim_minimal j a ha (fun x => ?_)
  have h := hper x
  simp only [startZ] at h
  exact sub_left_inj.mp h

theorem startZ_mean : cubeIntegral startZ = 0 := by
  have h1 : IntegrableOn (fun x : Coords => prim (coordinates.symm x)) cube :=
    (prim_continuous.comp coordinates.symm.continuous).integrableOn_Icc
  have h2 : IntegrableOn (fun _ : Coords => cubeIntegral prim) cube := continuous_const.integrableOn_Icc
  have h := integral_sub h1 h2
  have e : cubeIntegral startZ = cubeIntegral prim - cubeIntegral (fun _ : Space => cubeIntegral prim) := h
  rw [e, NSLemmas.cubeIntegral_const, sub_self]

theorem startZ_somewhere : ∃ x0 : R3, startZ x0 ≠ 0 := by
  by_contra hall
  push Not at hall
  have hc : ∀ x, prim x = cubeIntegral prim := fun x => sub_eq_zero.mp (hall x)
  have := prim_minimal 0 (1 / 2) (by norm_num) (fun x => by rw [hc, hc])
  norm_num at this

/-- (B) under the minimal-period reading and the reading "the start has zero mean". -/
def ClayBMinZeroSol (Sol : SolNotion) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∀ u0 : R3 → R3, InitialVelocityConditionPeriodic u0 → MinimalPeriodOne u0 → cubeIntegral u0 = 0 →
    ∃ v p, Sol u0 (fun _ _ => 0) v p ∧ X v p

/-- (B) under the reading "the start has zero mean" only. -/
def ClayBZeroSol (Sol : SolNotion) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) : Prop :=
  ∀ u0 : R3 → R3, InitialVelocityConditionPeriodic u0 → cubeIntegral u0 = 0 →
    ∃ v p, Sol u0 (fun _ _ => 0) v p ∧ X v p

theorem not_BZero_of_min {Sol : SolNotion} {X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop}
    (h : ¬ ClayBMinZeroSol Sol X) : ¬ ClayBZeroSol Sol X := fun hB => h fun u0 h0 _ hm => hB u0 h0 hm

theorem B_minzero_energy_not_met (Sol : SolNotion) (hS : PointwiseStart Sol) :
    ¬ ClayBMinZeroSol Sol (fun v _ => WholeSpaceEnergy v) := by
  intro h
  obtain ⟨v, p, hs, hE⟩ := h startZ startZ_periodic startZ_minimal startZ_mean
  obtain ⟨x0, hx0⟩ := startZ_somewhere
  have h0 := hE.integrable 0 le_rfl
  have he : (fun x => ‖v x 0‖) = fun x => ‖startZ x‖ := funext fun x => by rw [hS _ _ _ _ hs x]
  rw [he] at h0
  exact periodic_not_memLp' startZ_periodic.smooth.continuous startZ_periodic.isOnePeriodic hx0 h0

theorem B_minzero_zero_extension_not_met (Sol : SolNotion) (hS : PointwiseStart Sol) :
    ¬ ClayBMinZeroSol Sol SmoothZeroExtension := by
  intro h
  obtain ⟨v, p, hs, V, P, hV, -, hVv, -, hV0, -⟩ := h startZ startZ_periodic startZ_minimal startZ_mean
  obtain ⟨x0, hx0⟩ := startZ_somewhere
  have h0 : Function.uncurry V (x0, (0 : ℝ)) = 0 :=
    NSLemmas.zero_on_past_boundary (Function.uncurry V) hV.continuous
      (fun z hz => hV0 z.1 z.2 hz) x0
  have h1 : V x0 0 = startZ x0 := by rw [hVv x0 0 le_rfl, hS _ _ _ _ hs]
  exact hx0 (h1.symm.trans h0)

theorem B_zero_start_readings_not_met (ν : ℝ) :
    (¬ ClayBMinZeroSol (freeSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBMinZeroSol (freeSol ν) SmoothZeroExtension) ∧
    (¬ ClayBMinZeroSol (positiveSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBZeroSol (freeSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBZeroSol (freeSol ν) SmoothZeroExtension) ∧
    (¬ ClayBZeroSol (positiveSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBMinZeroSol (origSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBMinZeroSol (origSol ν) SmoothZeroExtension) ∧
    (¬ ClayBZeroSol (origSol ν) (fun v _ => WholeSpaceEnergy v)) ∧
    (¬ ClayBZeroSol (origSol ν) SmoothZeroExtension) :=
  ⟨B_minzero_energy_not_met _ (freeSol_pointwise ν),
   B_minzero_zero_extension_not_met _ (freeSol_pointwise ν),
   B_minzero_energy_not_met _ (positiveSol_pointwise ν),
   not_BZero_of_min (B_minzero_energy_not_met _ (freeSol_pointwise ν)),
   not_BZero_of_min (B_minzero_zero_extension_not_met _ (freeSol_pointwise ν)),
   not_BZero_of_min (B_minzero_energy_not_met _ (positiveSol_pointwise ν)),
   B_minzero_energy_not_met _ (origSol_pointwise ν),
   B_minzero_zero_extension_not_met _ (origSol_pointwise ν),
   not_BZero_of_min (B_minzero_energy_not_met _ (origSol_pointwise ν)),
   not_BZero_of_min (B_minzero_zero_extension_not_met _ (origSol_pointwise ν))⟩

/-- Every solution of the 2000 class or of the erratum's class is a flow-free solution, so a
flow-free NOT MET is the stronger statement. -/
theorem freeSol_of_orig {ν : ℝ} {u0 : R3 → R3} {f : R3 → ℝ → R3} {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : origSol ν u0 f v p) : freeSol ν u0 f v p := h.toNavierStokesExistenceAndSmoothness

theorem freeSol_of_erratum {ν : ℝ} {u0 : R3 → R3} {f : R3 → ℝ → R3} {v : R3 → ℝ → R3} {p : R3 → ℝ → ℝ}
    (h : erratumSol ν u0 f v p) : freeSol ν u0 f v p := h.toNavierStokesExistenceAndSmoothness

/-- The tie to the original-wording part: `origSol` is the class of `ClayBWith`/`ClayDWith`. -/
theorem clayB_iff (ν : ℝ) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ClayBSol (origSol ν) X ↔ ClayBWith ν X := Iff.rfl

theorem clayD_iff (ν : ℝ) (X : (R3 → ℝ → R3) → (R3 → ℝ → ℝ) → Prop) :
    ClayDSol (origSol ν) X ↔ ClayDWith ν X := Iff.rfl

end WrittenRows

#print axioms WrittenRows.periodic_not_memLp
#print axioms WrittenRows.exists_mean_ne
#print axioms WrittenRows.B_min_readings_not_met
#print axioms WrittenRows.D_min_readings_met
#print axioms WrittenRows.clayB_iff
#print axioms WrittenRows.clayD_iff
#print axioms WrittenRows.B_zero_start_readings_not_met
#print axioms WrittenRows.periodic_not_memLp'
