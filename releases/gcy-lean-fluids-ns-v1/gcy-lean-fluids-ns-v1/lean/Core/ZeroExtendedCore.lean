/-
c-closures, 27 Oct 2026. GCY.
The analytic core of ZERO-EXTENDED-IDENTITY (Mathlib only).

A weak solution `u` of the written class (assumptions 1 and 2 of the proof) cannot satisfy the
zero-extended identity for the test fields `θ_ε(x,t) = ρ(t/ε) b(x)` against a nonzero start `b`:
the time term tends to minus the L² norm of `b` squared (initial trace), while the convection and viscous
terms tend to zero (local square integrability up to t = 0).
-/
import EnergyAE

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CClosures

/-- Weak-class assumption 1: `u` is square integrable on every set `closedBall × [0, R]`, including
sets that touch `t = 0`. A point of spacetime is `(x, t)`. -/
def LocallySquareIntegrable (u : R3 × ℝ → R3) : Prop :=
  ∀ R : ℝ, IntegrableOn (fun z => ‖u z‖ ^ 2) (Metric.closedBall (0 : R3) R ×ˢ Icc (0 : ℝ) R)

/-- Weak-class assumption 2: the initial value `b` is taken in the distributional sense: for every
smooth compactly supported `φ`, the pairing of `u(t)` with `φ` is within `η` of the pairing of `b` with
`φ` for almost every small `t > 0`. -/
def HasInitialTrace (u : R3 × ℝ → R3) (b : R3 → R3) : Prop :=
  ∀ φ : R3 → R3, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) δ)),
      |(∫ x, inner ℝ (u (x, t)) (φ x)) - ∫ x, inner ℝ (b x) (φ x)| < η

/-- A set integral over `P` of a function vanishing on `P \ S` is bounded by the integral over `S`
of any majorant. -/
theorem abs_setIntegral_le_of_support (f h : R3 × ℝ → ℝ) (P S : Set (R3 × ℝ))
    (hP : MeasurableSet P) (hS : MeasurableSet S) (hSP : S ⊆ P)
    (hz : ∀ z ∈ P, z ∉ S → f z = 0) (hh : IntegrableOn h S) (hle : ∀ z ∈ S, |f z| ≤ h z) :
    |∫ z in P, f z| ≤ ∫ z in S, h z := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hP hSP (fun z hz' => hz z hz'.1 hz'.2)]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hh
  exact (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun z hzS => by
    simpa [Real.norm_eq_abs] using hle z hzS)

/-- The time-test coefficient `ρ'(t/ε)/ε`. -/
def rr (ρ : ℝ → ℝ) (ε t : ℝ) : ℝ := deriv ρ (t / ε) / ε

theorem core_zero_extended
    (u : R3 × ℝ → R3) (b : R3 → R3) (ρ : ℝ → ℝ) (ν σ : ℝ)
    (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (K : Set R3) (hK : IsCompact K)
    (hσ : σ ^ 2 = 1)
    (hbs : ContDiff ℝ ∞ b) (hbK : ∀ x, x ∉ K → b x = 0)
    (CD CL : ℝ) (hD : ∀ x i j, |D x i j| ≤ CD) (hDK : ∀ x, x ∉ K → ∀ i j, D x i j = 0)
    (hL : ∀ x, ‖Lb x‖ ≤ CL) (hLK : ∀ x, x ∉ K → Lb x = 0)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ρ 0 = 1) (hρs : ∀ s, 2 ≤ |s| → ρ s = 0)
    (hρb : ∀ s, |ρ s| ≤ 1)
    (hu2 : LocallySquareIntegrable u) (htr : HasInitialTrace u b)
    (hid : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      IntegrableOn (fun z : R3 × ℝ => inner ℝ (u z) (rr ρ ε z.2 • b z.1)) (univ ×ˢ Ioi (0 : ℝ)) ∧
      (∀ i j, IntegrableOn (fun z : R3 × ℝ => u z i * u z j * (ρ (z.2 / ε) * D z.1 i j))
        (univ ×ˢ Ioi (0 : ℝ))) ∧
      IntegrableOn (fun z : R3 × ℝ => inner ℝ (u z) (ρ (z.2 / ε) • Lb z.1)) (univ ×ˢ Ioi (0 : ℝ)) ∧
      σ * (∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (rr ρ ε z.2 • b z.1))
        - ∑ i, ∑ j, ∫ z in univ ×ˢ Ioi (0 : ℝ), u z i * u z j * (ρ (z.2 / ε) * D z.1 i j)
        = ν * ∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (ρ (z.2 / ε) • Lb z.1)) :
    ∫ x, inner ℝ (b x) (b x) = 0 := by
  have hbc : HasCompactSupport b := HasCompactSupport.intro hK hbK
  set c : ℝ := ∫ x, inner ℝ (b x) (b x) with hc
  -- facts about ρ'
  have hρ'0 : ∀ s : ℝ, 2 < |s| → deriv ρ s = 0 := by
    intro s hs
    have hev : ρ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with s' hs'
      exact hρs s' hs'.le
    rw [hev.deriv_eq]; simp
  have hρ'cont : Continuous (deriv ρ) := hρ.continuous_deriv (by simp)
  have hrr_zero : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 2 * ε < |t| → rr ρ ε t = 0 := by
    intro ε hε t ht
    have : 2 < |t / ε| := by
      rw [abs_div, abs_of_pos hε, lt_div_iff₀ hε]; linarith
    simp [rr, hρ'0 _ this]
  have hrr_cont : ∀ ε : ℝ, Continuous (rr ρ ε) := fun ε =>
    (hρ'cont.comp (continuous_id.div_const ε)).div_const ε
  have hrr_int : ∀ ε : ℝ, 0 < ε → Integrable (rr ρ ε) := by
    intro ε hε
    apply (hrr_cont ε).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-(2 * ε)) (2 * ε)))
    intro t ht
    apply hrr_zero ε hε
    by_contra hle
    exact ht (abs_le.1 (not_lt.1 hle) |> fun h => ⟨h.1, h.2⟩)
  have hrr_integral : ∀ ε : ℝ, 0 < ε → ∫ t in Ioi (0 : ℝ), rr ρ ε t = -1 := by
    intro ε hε
    have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => ρ (t / ε)) (rr ρ ε t) t := by
      intro t _
      have h1 : HasDerivAt ρ (deriv ρ (t / ε)) (t / ε) :=
        (hρ.differentiable (by simp) _).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
      have h3 := h1.comp t h2
      have h4 : rr ρ ε t = deriv ρ (t / ε) * (1 / ε) := by
        show deriv ρ (t / ε) / ε = deriv ρ (t / ε) * (1 / ε)
        rw [mul_one_div]
      rw [h4]
      exact h3
    have htend : Tendsto (fun t : ℝ => ρ (t / ε)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (2 * ε)] with t ht
      symm
      apply hρs
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
      have : 0 ≤ t := by linarith
      rw [abs_of_nonneg this]; linarith
    have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := fun t : ℝ => ρ (t / ε))
      (f' := rr ρ ε) (m := 0)
      (hρ.continuous.comp (continuous_id.div_const ε)).continuousWithinAt hd
      (hrr_int ε hε).integrableOn htend
    simpa [hρ0] using this
  set m1 : ℝ := ∫ s in Ioi (0 : ℝ), |deriv ρ s| with hm1
  have hrr_abs : ∀ ε : ℝ, 0 < ε → ∫ t in Ioi (0 : ℝ), |rr ρ ε t| = m1 := by
    intro ε hε
    have h1 := integral_comp_mul_left_Ioi (fun s => |deriv ρ s|) (0 : ℝ) (inv_pos.2 hε)
    have h2 : ∀ t : ℝ, |rr ρ ε t| = ε⁻¹ * |deriv ρ (ε⁻¹ * t)| := by
      intro t
      show |deriv ρ (t / ε) / ε| = ε⁻¹ * |deriv ρ (ε⁻¹ * t)|
      rw [abs_div, abs_of_pos hε, div_eq_inv_mul t ε, div_eq_inv_mul]
    simp_rw [h2]
    rw [integral_const_mul, h1]
    simp only [mul_zero, inv_inv, smul_eq_mul]
    rw [← hm1]
    field_simp
  -- Step A: the time term tends to minus c
  have hA : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → 2 * ε < δ → ε ≤ 1 →
      |(∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (rr ρ ε z.2 • b z.1)) + c| ≤ η * m1 := by
    intro η hη
    obtain ⟨δ, hδ, hae⟩ := htr b hbs hbc η hη
    refine ⟨δ, hδ, fun ε hε hεδ hε1 => ?_⟩
    obtain ⟨hAint, -, -, -⟩ := hid ε hε hε1
    set g : ℝ → ℝ := fun t => ∫ x, inner ℝ (u (x, t)) (b x) with hg
    have hmeas : (volume : Measure (R3 × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ))
        = (volume.restrict (univ : Set R3)).prod (volume.restrict (Ioi (0 : ℝ))) := by
      rw [Measure.prod_restrict]; rfl
    have hint' : Integrable (fun z : R3 × ℝ => inner ℝ (u z) (rr ρ ε z.2 • b z.1))
        ((volume.restrict (univ : Set R3)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [← hmeas]; exact hAint
    have hinner : ∀ t : ℝ,
        (∫ x, inner ℝ (u (x, t)) (rr ρ ε t • b x) ∂(volume.restrict (univ : Set R3)))
          = rr ρ ε t * g t := by
      intro t
      rw [Measure.restrict_univ]
      simp only [inner_smul_right, hg]
      rw [integral_const_mul]
    have hfub : ∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (rr ρ ε z.2 • b z.1)
        = ∫ t in Ioi (0 : ℝ), rr ρ ε t * g t := by
      show ∫ z, _ ∂((volume : Measure (R3 × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ))) = _
      rw [hmeas, integral_prod_symm _ hint']
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      exact hinner t
    have hgint : Integrable (fun t => rr ρ ε t * g t) (volume.restrict (Ioi (0 : ℝ))) := by
      have h1 := hint'.integral_prod_right
      exact h1.congr (Filter.Eventually.of_forall fun t => hinner t)
    have hc_int : ∫ t in Ioi (0 : ℝ), rr ρ ε t * c = -c := by
      rw [integral_mul_const, hrr_integral ε hε]; ring
    have hdiff : (∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (rr ρ ε z.2 • b z.1)) + c
        = ∫ t in Ioi (0 : ℝ), rr ρ ε t * (g t - c) := by
      rw [hfub]
      simp only [mul_sub]
      rw [integral_sub hgint ((hrr_int ε hε).integrableOn.mul_const c), hc_int]
      ring
    rw [hdiff]
    have hbd : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ‖rr ρ ε t * (g t - c)‖ ≤ η * |rr ρ ε t| := by
      have hae' := (ae_restrict_iff' measurableSet_Ioo).1 hae
      refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
      filter_upwards [hae'] with t ht h0
      by_cases htδ : t < δ
      · have h1 : |g t - c| < η := ht ⟨h0, htδ⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc |rr ρ ε t| * |g t - c| ≤ |rr ρ ε t| * η :=
              mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
          _ = η * |rr ρ ε t| := mul_comm _ _
      · have h2 : 2 * ε < |t| := by
          rw [abs_of_pos h0]; linarith [not_lt.1 htδ]
        rw [hrr_zero ε hε t h2]; simp
    calc |∫ t in Ioi (0 : ℝ), rr ρ ε t * (g t - c)|
        = ‖∫ t in Ioi (0 : ℝ), rr ρ ε t * (g t - c)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioi (0 : ℝ), η * |rr ρ ε t| :=
          norm_integral_le_of_norm_le (((hrr_int ε hε).abs.const_mul η).integrableOn) hbd
      _ = η * m1 := by rw [integral_const_mul, hrr_abs ε hε]
  -- Step B: the convection and viscous terms tend to zero
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : R3)
  set R : ℝ := max R0 2 with hR
  set CD' : ℝ := max CD 0 with hCD'
  set CL' : ℝ := max CL 0 with hCL'
  have hCD'0 : 0 ≤ CD' := le_max_right _ _
  have hCL'0 : 0 ≤ CL' := le_max_right _ _
  have hsub : K ×ˢ Icc (0 : ℝ) 2 ⊆ Metric.closedBall (0 : R3) R ×ˢ Icc (0 : ℝ) R :=
    prod_mono (hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
      (Icc_subset_Icc_right (le_max_right _ _))
  have hint1 : IntegrableOn (fun z : R3 × ℝ => ‖u z‖ ^ 2) (K ×ˢ Icc (0 : ℝ) 2) :=
    (hu2 R).mono_set hsub
  have hfin1 : volume (K ×ˢ Icc (0 : ℝ) 2) < ⊤ := (hK.prod isCompact_Icc).measure_lt_top
  have hint2 : IntegrableOn (fun z : R3 × ℝ => 1 + ‖u z‖ ^ 2) (K ×ˢ Icc (0 : ℝ) 2) :=
    (integrableOn_const hfin1.ne).add hint1
  have hSsub : ∀ ε : ℝ, ε ≤ 1 → K ×ˢ Ioc (0 : ℝ) (2 * ε) ⊆ K ×ˢ Icc (0 : ℝ) 2 := fun ε hε =>
    prod_mono subset_rfl (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith)))
  have hSmeas : ∀ ε : ℝ, MeasurableSet (K ×ˢ Ioc (0 : ℝ) (2 * ε)) := fun ε =>
    hK.isClosed.measurableSet.prod measurableSet_Ioc
  have hJ : Tendsto (fun ε : ℝ => ∫ z in K ×ˢ Ioc (0 : ℝ) (2 * ε), (1 + ‖u z‖ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hvol : Tendsto (fun ε : ℝ => volume (K ×ˢ Ioc (0 : ℝ) (2 * ε))) (𝓝[>] 0) (𝓝 0) := by
      have hv : ∀ ε : ℝ, volume (K ×ˢ Ioc (0 : ℝ) (2 * ε)) = volume K * ENNReal.ofReal (2 * ε) := by
        intro ε
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; simp
      simp_rw [hv]
      have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
        have h00 : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * ε)) (𝓝 0)
            (𝓝 (ENNReal.ofReal (2 * 0))) :=
          (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
        simpa using h00.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hK.measure_lt_top.ne)
    have hμ : Tendsto ((volume.restrict (K ×ˢ Icc (0 : ℝ) 2)) ∘
        (fun ε : ℝ => K ×ˢ Ioc (0 : ℝ) (2 * ε))) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol
        (fun ε => bot_le) (fun ε => ?_)
      simp only [Function.comp]
      rw [Measure.restrict_apply' (hK.isClosed.measurableSet.prod measurableSet_Icc)]
      exact measure_mono inter_subset_left
    have h1 := hint2.tendsto_setIntegral_nhds_zero hμ
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    rw [Measure.restrict_restrict (hSmeas ε)]
    congr 2
    exact inter_eq_left.2 (hSsub ε hε.2.le)
  -- bounds for the two integrals
  have hBL : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ i j, |∫ z in univ ×ˢ Ioi (0 : ℝ), u z i * u z j * (ρ (z.2 / ε) * D z.1 i j)|
        ≤ CD' * ∫ z in K ×ˢ Ioc (0 : ℝ) (2 * ε), (1 + ‖u z‖ ^ 2)) ∧
      |∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (ρ (z.2 / ε) • Lb z.1)|
        ≤ CL' * ∫ z in K ×ˢ Ioc (0 : ℝ) (2 * ε), (1 + ‖u z‖ ^ 2) := by
    intro ε hε hε1
    have hPm : MeasurableSet ((univ : Set R3) ×ˢ Ioi (0 : ℝ)) :=
      MeasurableSet.univ.prod measurableSet_Ioi
    have hSP : K ×ˢ Ioc (0 : ℝ) (2 * ε) ⊆ (univ : Set R3) ×ˢ Ioi (0 : ℝ) :=
      fun z hz => ⟨mem_univ _, hz.2.1⟩
    have hintS : IntegrableOn (fun z : R3 × ℝ => 1 + ‖u z‖ ^ 2) (K ×ˢ Ioc (0 : ℝ) (2 * ε)) :=
      hint2.mono_set (hSsub ε hε1)
    have hout : ∀ z ∈ (univ : Set R3) ×ˢ Ioi (0 : ℝ), z ∉ K ×ˢ Ioc (0 : ℝ) (2 * ε) →
        (z.1 ∉ K ∨ ρ (z.2 / ε) = 0) := by
      intro z hz hzS
      by_cases hK1 : z.1 ∈ K
      · right
        have h2 : 2 * ε < z.2 := by
          by_contra hle
          exact hzS ⟨hK1, hz.2, not_lt.1 hle⟩
        apply hρs
        rw [abs_of_pos (div_pos hz.2 hε), le_div_iff₀ hε]; linarith
      · left; exact hK1
    refine ⟨fun i j => ?_, ?_⟩
    · have := abs_setIntegral_le_of_support
        (fun z => u z i * u z j * (ρ (z.2 / ε) * D z.1 i j))
        (fun z => CD' * (1 + ‖u z‖ ^ 2)) _ _ hPm (hSmeas ε) hSP
        (fun z hz hzS => by
          rcases hout z hz hzS with h | h
          · simp [hDK z.1 h]
          · simp [h])
        (hintS.const_mul CD')
        (fun z hz => by
          have h1 : |(u z).ofLp i| ≤ ‖u z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) i
          have h2 : |(u z).ofLp j| ≤ ‖u z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) j
          have h3 : |D z.1 i j| ≤ CD' := (hD _ i j).trans (le_max_left _ _)
          have h4 := hρb (z.2 / ε)
          have hn := norm_nonneg (u z)
          calc |(u z).ofLp i * (u z).ofLp j * (ρ (z.2 / ε) * D z.1 i j)|
              = |(u z).ofLp i| * |(u z).ofLp j| * (|ρ (z.2 / ε)| * |D z.1 i j|) := by
                simp [abs_mul]
            _ ≤ ‖u z‖ * ‖u z‖ * (1 * CD') := by gcongr
            _ = CD' * ‖u z‖ ^ 2 := by ring
            _ ≤ CD' * (1 + ‖u z‖ ^ 2) := by nlinarith [sq_nonneg ‖u z‖])
      simpa [integral_const_mul] using this
    · have := abs_setIntegral_le_of_support
        (fun z => inner ℝ (u z) (ρ (z.2 / ε) • Lb z.1))
        (fun z => CL' * (1 + ‖u z‖ ^ 2)) _ _ hPm (hSmeas ε) hSP
        (fun z hz hzS => by
          rcases hout z hz hzS with h | h
          · simp [hLK z.1 h]
          · simp [h])
        (hintS.const_mul CL')
        (fun z hz => by
          have hn := norm_nonneg (u z)
          have h5 : ‖Lb z.1‖ ≤ CL' := (hL _).trans (le_max_left _ _)
          have h4 := hρb (z.2 / ε)
          calc |inner ℝ (u z) (ρ (z.2 / ε) • Lb z.1)|
              ≤ ‖u z‖ * ‖ρ (z.2 / ε) • Lb z.1‖ := abs_real_inner_le_norm _ _
            _ = ‖u z‖ * (|ρ (z.2 / ε)| * ‖Lb z.1‖) := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖u z‖ * (1 * CL') := by gcongr
            _ = CL' * ‖u z‖ := by ring
            _ ≤ CL' * (1 + ‖u z‖ ^ 2) := by nlinarith [sq_nonneg (‖u z‖ - 1)])
      simpa [integral_const_mul] using this
  -- Step C: conclusion
  have hσabs : |σ| = 1 := by
    have h1 : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
    have h0 : 0 ≤ |σ| := abs_nonneg σ
    nlinarith
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg c))
  have hm10 : 0 ≤ m1 := integral_nonneg fun s => abs_nonneg _
  obtain ⟨δ, hδ, hAδ⟩ := hA (η / 2 / (m1 + 1)) (by positivity)
  set Cmix : ℝ := 9 * CD' + |ν| * CL' with hCmix
  have hCmix0 : 0 ≤ Cmix := by positivity
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (min 1 (δ / 3)) :=
    Ioo_mem_nhdsGT (lt_min one_pos (by positivity))
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ z in K ×ˢ Ioc (0 : ℝ) (2 * ε), (1 + ‖u z‖ ^ 2))
      < η / 2 / (Cmix + 1) :=
    hJ.eventually (gt_mem_nhds (by positivity))
  obtain ⟨ε, hε1, hε2⟩ := (hev1.and hev2).exists
  have hεpos : 0 < ε := hε1.1
  have hε1' : ε ≤ 1 := (hε1.2.trans_le (min_le_left _ _)).le
  have hεδ : 2 * ε < δ := by
    have := hε1.2.trans_le (min_le_right _ _)
    linarith
  obtain ⟨hAi, hBi, hLi, hide⟩ := hid ε hεpos hε1'
  obtain ⟨hB, hLb⟩ := hBL ε hεpos hε1'
  set Jε := ∫ z in K ×ˢ Ioc (0 : ℝ) (2 * ε), (1 + ‖u z‖ ^ 2) with hJε
  have hJ0 : 0 ≤ Jε := by
    apply setIntegral_nonneg (hSmeas ε)
    intro z _; positivity
  have hA' := hAδ ε hεpos hεδ hε1'
  set Aε := ∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (rr ρ ε z.2 • b z.1) with hAε
  set Bε := ∑ i, ∑ j, ∫ z in univ ×ˢ Ioi (0 : ℝ), u z i * u z j * (ρ (z.2 / ε) * D z.1 i j)
    with hBε
  set Lε := ∫ z in univ ×ˢ Ioi (0 : ℝ), inner ℝ (u z) (ρ (z.2 / ε) • Lb z.1) with hLε
  have hBle : |Bε| ≤ 9 * (CD' * Jε) := by
    calc |Bε| ≤ ∑ i, |∑ j, ∫ z in univ ×ˢ Ioi (0 : ℝ),
            u z i * u z j * (ρ (z.2 / ε) * D z.1 i j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            |∫ z in univ ×ˢ Ioi (0 : ℝ), u z i * u z j * (ρ (z.2 / ε) * D z.1 i j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, CD' * Jε :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hB i j
      _ = 9 * (CD' * Jε) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hLle : |ν * Lε| ≤ |ν| * (CL' * Jε) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hLb (abs_nonneg ν)
  have hsmall : Cmix * Jε ≤ η / 2 := by
    have h1 : Jε * (Cmix + 1) < η / 2 := by
      have := mul_lt_mul_of_pos_right hε2 (show 0 < Cmix + 1 by positivity)
      rwa [div_mul_cancel₀ _ (show (Cmix + 1) ≠ 0 by positivity)] at this
    nlinarith
  have hcσ : σ * c = σ * (Aε + c) - (Bε + ν * Lε) := by
    have h1 : σ * Aε - Bε = ν * Lε := hide
    linarith
  have habs : |c| ≤ |Aε + c| + (|Bε| + |ν * Lε|) := by
    have h1 : |σ * c| = |c| := by rw [abs_mul, hσabs, one_mul]
    rw [← h1, hcσ]
    calc |σ * (Aε + c) - (Bε + ν * Lε)| ≤ |σ * (Aε + c)| + |Bε + ν * Lε| := abs_sub _ _
      _ ≤ |Aε + c| + (|Bε| + |ν * Lε|) := by
          rw [abs_mul, hσabs, one_mul]
          linarith [abs_add_le Bε (ν * Lε)]
  have hfrac : η / 2 / (m1 + 1) * m1 ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hmix : 9 * (CD' * Jε) + |ν| * (CL' * Jε) = Cmix * Jε := by rw [hCmix]; ring
  linarith

end CClosures
