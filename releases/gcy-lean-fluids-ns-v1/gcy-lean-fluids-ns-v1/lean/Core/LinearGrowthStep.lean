import LinearGrowthEnergy

/- Linear-growth part (28 Oct 2026). GCY.
   The energy step itself: on a step [t0, t0 + 1/K] inside the growth slab, a defect that is
   zero at t0 stays zero. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff InnerProductSpace

namespace OriginalWording.LinearGrowth
open JustCheckin

theorem flux_far {ν R K t0 : ℝ} (hR : 0 < R) {δ a b : SpaceTime → Space} (k : Fin 3)
    (z : SpaceTime) (hz : 2 * R < ‖z.1‖) : flux ν (weight R K t0) δ a b k z = 0 := by
  unfold flux; rw [weight_far hR z hz, zero_mul]

theorem density_far {R K t0 : ℝ} (hR : 0 < R) {δ : SpaceTime → Space}
    (z : SpaceTime) (hz : 2 * R < ‖z.1‖) : density (weight R K t0) δ z = 0 := by
  unfold density; rw [weight_far hR z hz, zero_mul]

/-- At each time of the step, the derivative of the energy is at most the zone error's integral. -/
theorem integral_dirT_le {ν M T C R t0 : ℝ} {δ a b : SpaceTime → Space} (hν : 0 < ν)
    (hM : 0 ≤ M) (h : DefectData ν δ a b) (hg : Growth M T δ a b) (hC0 : 0 ≤ C)
    (hC : ∀ y : Space, ‖fderiv ℝ chi1 y‖ ≤ C) (hR : 1 ≤ R) {t : ℝ} (ht : 0 < t)
    (ht0 : t0 ≤ t) (htK : t ≤ t0 + 1 / Kc M ν) (htT : t ≤ T) (h0 : 0 ≤ t0) :
    ∫ x : Space, dir timeDirection (density (weight R (Kc M ν) t0) δ) (x, t) ≤
      Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) * volume.real (closedBall (0 : Space) (2 * R)) := by
  set K := Kc M ν
  have hR0 : 0 < R := by linarith
  set ψ := weight R K t0
  have hψ : ContDiff ℝ ∞ ψ := weight_contDiff R K t0
  have hz : ∀ x : Space, ((x, t) : SpaceTime) ∈ P := fun x => mem_P.2 ht
  have hfluxc : ∀ k, ContDiffOn ℝ ∞ (flux ν ψ δ a b k) P := fun k => flux_contDiffOn hψ h k
  have hfint : ∀ k, Integrable (fun x : Space => dir (e k) (flux ν ψ δ a b k) (x, t)) := fun k =>
    integrable_of_far (continuous_slice_P (contDiffOn_dir (hfluxc k) _).continuousOn ht)
      (fun x hx => dir_eq_zero_of_far (flux_far hR0 k) _ (z := (x, t)) hx)
  have hfzero : ∀ k, ∫ x : Space, dir (e k) (flux ν ψ δ a b k) (x, t) = 0 := fun k =>
    integral_dir_eq_zero (hfluxc k) (flux_far hR0 k) ht k
  have hdc : ContDiffOn ℝ ∞ (density ψ δ) P := density_contDiffOn hψ h.δ_smooth
  have hTint : Integrable (fun x : Space => dir timeDirection (density ψ δ) (x, t)) :=
    integrable_of_far (continuous_slice_P (contDiffOn_dir hdc _).continuousOn ht)
      (fun x hx => dir_eq_zero_of_far (density_far hR0) _ (z := (x, t)) hx)
  have hid : ∀ x : Space, dir timeDirection (density ψ δ) (x, t) =
      ∑ k : Fin 3, dir (e k) (flux ν ψ δ a b k) (x, t) + source ν ψ δ a b (x, t) :=
    fun x => energy_identity h hψ (hz x)
  have hsum_int : Integrable (fun x : Space => ∑ k : Fin 3, dir (e k) (flux ν ψ δ a b k) (x, t)) :=
    integrable_finset_sum _ (fun k _ => hfint k)
  have hsint : Integrable (fun x : Space => source ν ψ δ a b (x, t)) := by
    refine (hTint.sub hsum_int).congr (ae_of_all _ (fun x => ?_))
    simp only [Pi.sub_apply, hid x]
    ring
  have hzint : Integrable (zoneErr M ν C R) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have e1 : ∫ x : Space, dir timeDirection (density ψ δ) (x, t) =
      ∫ x : Space, source ν ψ δ a b (x, t) := by
    rw [integral_congr_ae (ae_of_all _ hid), integral_add hsum_int hsint,
      integral_finset_sum _ (fun k _ => hfint k)]
    simp [hfzero]
  rw [e1]
  have e2 : ∫ x : Space, zoneErr M ν C R x =
      Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) * volume.real (closedBall (0 : Space) (2 * R)) := by
    unfold zoneErr
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
  rw [← e2]
  exact integral_mono hsint hzint (fun x => source_le_zoneErr hν hM hg hC0 hC hR ht0 htK htT h0)

/-- THE STEP: a defect that is zero at `t0` stays zero on `[t0, t0 + 1/K]` inside the slab. -/
theorem defect_step {ν M T : ℝ} {δ a b : SpaceTime → Space} (hν : 0 < ν) (hM : 0 ≤ M)
    (h : DefectData ν δ a b) (hδc : ContinuousOn δ domain) (hg : Growth M T δ a b)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (hzero : ∀ x : Space, δ (x, t0) = 0)
    {t1 : ℝ} (h01 : t0 ≤ t1) (h1K : t1 ≤ t0 + 1 / Kc M ν) (h1T : t1 ≤ T) (x0 : Space) :
    δ (x0, t1) = 0 := by
  by_contra hne
  rcases h01.eq_or_lt with heq | hlt
  · exact hne (heq ▸ hzero x0)
  obtain ⟨C, hC0, hC⟩ := chi1_grad_bound
  set K := Kc M ν
  have hK : 0 < K := Kc_pos hM hν
  -- continuity of the density on the closed half space
  have hΦc : ∀ R, ContinuousOn (density (weight R K t0) δ) domain := fun R =>
    (weight_contDiff R K t0).continuous.continuousOn.mul (hδc.inner hδc)
  -- the upper bound
  have upper : ∀ R : ℝ, 1 ≤ R →
      ∫ x : Space, density (weight R K t0) δ (x, t1) ≤
        (Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) * volume.real (closedBall (0 : Space) (2 * R))) *
          (t1 - t0) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    set Φ := density (weight R K t0) δ
    set E : ℝ → ℝ := fun s => ∫ x : Space, Φ (x, s)
    have hE0 : E t0 = 0 := by
      simp only [E, Φ, density, hzero, inner_zero_left, mul_zero, integral_zero]
    have hEc : ContinuousOn E (Icc t0 t1) := by
      apply continuousOn_integral_of_compact_support (k := closedBall (0 : Space) (2 * R))
        (isCompact_closedBall _ _)
      · have hmap : MapsTo (fun p : ℝ × Space => ((p.2, p.1) : SpaceTime)) (Icc t0 t1 ×ˢ univ)
            domain := fun p hp => ⟨mem_univ _, le_trans ht0 hp.1.1⟩
        exact (hΦc R).comp (continuous_snd.prodMk continuous_fst).continuousOn hmap
      · intro p x _ hx
        have : 2 * R < ‖x‖ := by simpa using hx
        exact density_far hR0 (x, p) this
    have hderiv : ∀ s ∈ Ioo t0 t1, HasDerivAt E
        (∫ x : Space, dir timeDirection Φ (x, s)) s := fun s hs =>
      hasDerivAt_energy (density_contDiffOn (weight_contDiff R K t0) h.δ_smooth)
        (density_far hR0) (by linarith [hs.1])
    have hmvt := (convex_Icc t0 t1).image_sub_le_mul_sub_of_deriv_le hEc
      (by
        rw [interior_Icc]
        exact fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
      (C := Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) * volume.real (closedBall (0 : Space) (2 * R)))
      (by
        rw [interior_Icc]
        intro s hs
        rw [(hderiv s hs).deriv]
        exact integral_dirT_le hν hM h hg hC0 hC hR (by linarith [hs.1]) hs.1.le
          (by linarith [hs.2]) (by linarith [hs.2]) ht0)
      t0 (left_mem_Icc.2 hlt.le) t1 (right_mem_Icc.2 hlt.le) hlt.le
    rw [hE0, sub_zero] at hmvt
    exact hmvt
  -- the lower bound
  set f0 : Space → ℝ := fun x => gauss K t0 (x, t1) * ⟪δ (x, t1), δ (x, t1)⟫_ℝ
  have ht1 : 0 ≤ t1 := le_trans ht0 h01
  have hδs : Continuous (fun y : Space => δ (y, t1)) := continuous_slice hδc ht1
  have hf0c : Continuous f0 :=
    ((gauss_contDiff K t0).continuous.comp (continuous_id.prodMk continuous_const)).mul
      (hδs.inner hδs)
  have hf0n : ∀ x, 0 ≤ f0 x := fun x =>
    mul_nonneg (gauss_pos K t0 _).le real_inner_self_nonneg
  set η := ∫ x in ball x0 1, f0 x
  have hη : 0 < η := by
    have hint : IntegrableOn f0 (ball x0 1) :=
      (hf0c.continuousOn.integrableOn_compact (isCompact_closedBall x0 1)).mono_set
        ball_subset_closedBall
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hf0n) hint]
    have hopen : IsOpen (Function.support f0 ∩ ball x0 1) := by
      refine IsOpen.inter ?_ isOpen_ball
      rw [Function.support_eq_preimage]
      exact isOpen_compl_singleton.preimage hf0c
    refine hopen.measure_pos volume ⟨x0, ?_, mem_ball_self one_pos⟩
    have h1 : 0 < ⟪δ (x0, t1), δ (x0, t1)⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hne) 2
    exact (mul_pos (gauss_pos K t0 _) h1).ne'
  have lower : ∀ R : ℝ, ‖x0‖ + 1 ≤ R → η ≤ ∫ x : Space, density (weight R K t0) δ (x, t1) := by
    intro R hR
    have hR0 : 0 < R := by linarith [norm_nonneg x0]
    have hint : Integrable (fun x : Space => density (weight R K t0) δ (x, t1)) :=
      integrable_of_far (continuous_slice (hΦc R) ht1) (fun x hx => density_far hR0 (x, t1) hx)
    have hnn : 0 ≤ᵐ[volume] (fun x : Space => density (weight R K t0) δ (x, t1)) :=
      ae_of_all _ (fun x => mul_nonneg (weight_nonneg R K t0 _) real_inner_self_nonneg)
    refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := ball x0 1) hint hnn)
    refine setIntegral_congr_fun measurableSet_ball (fun x hx => ?_)
    have hx' : ‖x‖ ≤ R := by
      have h1 : dist x x0 < 1 := hx
      have h2 : ‖x‖ ≤ ‖x - x0‖ + ‖x0‖ := by
        calc ‖x‖ = ‖(x - x0) + x0‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [dist_eq_norm] at h1
      linarith
    simp only [f0, density, weight_near hR0 (x, t1) hx']
  -- the limit
  set V1 := volume.real (ball (0 : Space) 1)
  have hvol : ∀ R : ℝ, 0 ≤ R →
      volume.real (closedBall (0 : Space) (2 * R)) = (2 * R) ^ 3 * V1 := by
    intro R hR
    rw [Measure.addHaar_real_closedBall volume (0 : Space) (by positivity), finrank_euclideanSpace_fin]
  have htend : Tendsto (fun R : ℝ => (8 * Ac M ν C * V1 * (t1 - t0)) * ((R ^ 2) ^ 3 * Real.exp (-(R ^ 2))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => (R ^ 2) ^ 3 * Real.exp (-(R ^ 2))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (tendsto_pow_atTop two_ne_zero)
    simpa using h1.const_mul (8 * Ac M ν C * V1 * (t1 - t0))
  obtain ⟨R, hRsmall, hR1, hR2⟩ := ((htend.eventually (gt_mem_nhds hη)).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (‖x0‖ + 1)))).exists
  have hup := upper R hR1
  have hlo := lower R hR2
  rw [hvol R (by linarith)] at hup
  have : (Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) * ((2 * R) ^ 3 * V1)) * (t1 - t0) =
      (8 * Ac M ν C * V1 * (t1 - t0)) * ((R ^ 2) ^ 3 * Real.exp (-(R ^ 2))) := by ring
  rw [this] at hup
  linarith

end OriginalWording.LinearGrowth
