                                             
                                                   
                                                                                          
                                                   
import JustCheckin.EscapeReplayEnergy
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace JustCheckin.A3
open JustCheckin


def stepF_coefCLM (k : Frequency) : H3Vec →L[ℂ] CSpace :=
  ((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • lp.evalCLM ℂ (fun _ : Frequency => CSpace) 2 k

theorem stepF_coefCLM_apply (k : Frequency) (u : H3Vec) :
    stepF_coefCLM k u = physicalCoefficient u k := rfl

theorem stepF_coef_integral (k : Frequency) (F : ℝ → H3Vec) (S : Set ℝ)
    (hF : IntegrableOn F S) :
    physicalCoefficient (∫ s in S, F s) k = ∫ s in S, physicalCoefficient (F s) k := by
  rw [← stepF_coefCLM_apply]
  exact ((stepF_coefCLM k).integral_comp_comm hF).symm

theorem stepF_coef_sub (u v : H3Vec) (k : Frequency) :
    physicalCoefficient (u - v) k = physicalCoefficient u k - physicalCoefficient v k := by
  change ((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • (u k - v k) = _
  exact smul_sub _ _ _

theorem stepF_coef_add (u v : H3Vec) (k : Frequency) :
    physicalCoefficient (u + v) k = physicalCoefficient u k + physicalCoefficient v k :=
  ShiftedProduct.physical_add u v k

theorem stepF_evalPath_norm {T : ℝ} (w : A1.Path T) (s : ℝ) : ‖A1.evalPath w s‖ ≤ ‖w‖ := by
  unfold A1.evalPath
  split_ifs with hs
  · exact ContinuousMap.norm_coe_le_norm w ⟨s, hs⟩
  · simp

theorem stepF_evalPath_zero {T : ℝ} (w : A1.Path T) (hw : A1.GoodPath w) (s : ℝ) :
    (A1.evalPath w s) 0 = 0 := by
  unfold A1.evalPath
  split_ifs with hs
  · exact (hw ⟨s, hs⟩).1
  · rfl

theorem stepF_coef_le (u : H3Vec) (k : Frequency) : ‖physicalCoefficient u k‖ ≤ ‖u‖ :=
  ShiftedProduct.phys_norm_le u k

theorem stepF_pow_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have h2 : (a + b) ^ m ≤ (2 * max a b) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  have h3 : max a b ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; have := pow_nonneg ha m; linarith
    · rw [max_eq_left h]; have := pow_nonneg hb m; linarith
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := h2
    _ = 2 ^ m * max a b ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem stepF_lambda_pow_split (k p : Frequency) (m : ℕ) :
    lambda k ^ m ≤ 2 ^ m * (lambda p ^ m + lambda (k - p) ^ m) := by
  have h := A1Symbol.lambda_add_le p (k - p)
  rw [show p + (k - p) = k by abel] at h
  exact (pow_le_pow_left₀ (lambda_pos k).le h m).trans
    (stepF_pow_add_le _ _ (lambda_pos p).le (lambda_pos _).le m)

theorem stepF_tensor_coef (u v : H3Vec) (k : Frequency) :
    physicalTensorCoefficient (A1.tensorProduct u v) k =
      ∑' p, A1.outer (physicalCoefficient u p) (physicalCoefficient v (k - p)) := by
  have hl : ((lambda k ^ 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (lambda_pos k) 3).ne'
  unfold physicalTensorCoefficient A1.tensorProduct
  simp only [A1.tensorSeries_mem u v, dite_true]
  change ((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • (((lambda k ^ 3 : ℝ) : ℂ) • _) = _
  rw [smul_smul, inv_mul_cancel₀ hl, one_smul]

theorem stepF_flip_summable (v : H3Vec) (k : Frequency) :
    Summable (fun p => ‖physicalCoefficient v (k - p)‖) ∧
    ∑' p, ‖physicalCoefficient v (k - p)‖ = ∑' q, ‖physicalCoefficient v q‖ := by
  have hs := ShiftedProduct.all_coefficients_summable v
  refine ⟨?_, ?_⟩
  · have := (ShiftedProduct.flipEquiv k).summable_iff.mpr hs
    simpa only [Function.comp_def, ShiftedProduct.flipEquiv, Equiv.coe_fn_mk] using this
  · have := (ShiftedProduct.flipEquiv k).tsum_eq (fun q => ‖physicalCoefficient v q‖)
    simpa only [ShiftedProduct.flipEquiv, Equiv.coe_fn_mk] using this

theorem stepF_conv_bound (u v : H3Vec) (hu0 : u 0 = 0) (hv0 : v 0 = 0) (m : ℕ) (A : ℝ)
    (hu : ∀ p, lambda p ^ m * ‖physicalCoefficient u p‖ ≤ A)
    (hv : ∀ p, lambda p ^ m * ‖physicalCoefficient v p‖ ≤ A) (k : Frequency) :
    lambda k ^ m * ‖physicalTensorCoefficient (A1.tensorProduct u v) k‖ ≤
      2 ^ m * (A * ‖v‖ + A * ‖u‖) := by
  have hA : 0 ≤ A := le_trans (by have := pow_pos (lambda_pos 0) m; positivity) (hu 0)
  set f : Frequency → CTensor :=
    fun p => A1.outer (physicalCoefficient u p) (physicalCoefficient v (k - p)) with hf
  have hfn (p : Frequency) : ‖f p‖ =
      ‖physicalCoefficient u p‖ * ‖physicalCoefficient v (k - p)‖ := A1.outer_norm _ _
  have hU := A1.coefficient_l1 u hu0
  have hV := A1.coefficient_l1 v hv0
  have hsum : Summable (fun p => ‖f p‖) := by
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _ (hU.1.mul_right ‖v‖)
    intro p
    rw [hfn]
    exact mul_le_mul_of_nonneg_left (stepF_coef_le v _) (norm_nonneg _)
  have hflip := stepF_flip_summable v k
  set g : Frequency → ℝ := fun p =>
    2 ^ m * (A * ‖physicalCoefficient v (k - p)‖ + A * ‖physicalCoefficient u p‖) with hg
  have hgs : Summable g :=
    ((hflip.1.mul_left A).add (hU.1.mul_left A)).mul_left _
  have hpt (p : Frequency) : lambda k ^ m * ‖f p‖ ≤ g p := by
    rw [hfn]
    have hs := stepF_lambda_pow_split k p m
    have h1 := hu p
    have h2 := hv (k - p)
    have n1 := norm_nonneg (physicalCoefficient u p)
    have n2 := norm_nonneg (physicalCoefficient v (k - p))
    have l1 := pow_nonneg (lambda_pos p).le m
    have l2 := pow_nonneg (lambda_pos (k - p)).le m
    have e1 : lambda p ^ m * ‖physicalCoefficient u p‖ * ‖physicalCoefficient v (k - p)‖ ≤
        A * ‖physicalCoefficient v (k - p)‖ := mul_le_mul_of_nonneg_right h1 n2
    have e2 : lambda (k - p) ^ m * ‖physicalCoefficient v (k - p)‖ * ‖physicalCoefficient u p‖ ≤
        A * ‖physicalCoefficient u p‖ := mul_le_mul_of_nonneg_right h2 n1
    calc lambda k ^ m * (‖physicalCoefficient u p‖ * ‖physicalCoefficient v (k - p)‖)
        ≤ (2 ^ m * (lambda p ^ m + lambda (k - p) ^ m)) *
            (‖physicalCoefficient u p‖ * ‖physicalCoefficient v (k - p)‖) :=
          mul_le_mul_of_nonneg_right hs (mul_nonneg n1 n2)
      _ = 2 ^ m * (lambda p ^ m * ‖physicalCoefficient u p‖ * ‖physicalCoefficient v (k - p)‖ +
            lambda (k - p) ^ m * ‖physicalCoefficient v (k - p)‖ * ‖physicalCoefficient u p‖) := by
          ring
      _ ≤ g p := by
          simp only [hg]
          exact mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
  rw [stepF_tensor_coef]
  calc lambda k ^ m * ‖∑' p, f p‖ ≤ lambda k ^ m * ∑' p, ‖f p‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum)
          (pow_nonneg (lambda_pos k).le m)
    _ = ∑' p, lambda k ^ m * ‖f p‖ := (hsum.tsum_mul_left _).symm
    _ ≤ ∑' p, g p := (hsum.mul_left _).tsum_le_tsum hpt hgs
    _ = 2 ^ m * (A * ∑' p, ‖physicalCoefficient v (k - p)‖ +
          A * ∑' p, ‖physicalCoefficient u p‖) := by
        simp only [hg]
        rw [tsum_mul_left, (hflip.1.mul_left A).tsum_add (hU.1.mul_left A),
          tsum_mul_left, tsum_mul_left]
    _ ≤ 2 ^ m * (A * ‖v‖ + A * ‖u‖) := by
        rw [hflip.2]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hV.2 hA) (mul_le_mul_of_nonneg_left hU.2 hA))
          (by positivity)

theorem stepF_heat_apply (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (u : H3Vec) (k : Frequency) :
    A1.heat ν t u k = (heatFactor ν t k : ℂ) • u k := by
  simp [A1.heat, hν, ht, A1.heatH3, mapL2CLM, mapL2Linear, mapL2, A1.heatMode]

theorem stepF_heat_coef (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (u : H3Vec) (k : Frequency) :
    physicalCoefficient (A1.heat ν t u) k = (heatFactor ν t k : ℂ) • physicalCoefficient u k := by
  change ((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • A1.heat ν t u k = _
  rw [stepF_heat_apply ν t hν ht]
  exact smul_comm _ _ _

theorem stepF_leray_coef (u : H3Vec) (k : Frequency) :
    physicalCoefficient (lerayH3 u) k = lerayMode k (physicalCoefficient u k) := by
  change ((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • lerayMode k (u k) = lerayMode k (((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • u k)
  exact ((lerayMode k).map_smul _ _).symm

theorem stepF_linear_mode (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (u0 : H3Vec) (hu0 : GoodCoefficients u0) (H : A1.Path T) (hH : A1.GoodPath H)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (k : Frequency) :
    physicalCoefficient (A1.linear ν u0 H t) k =
      (heatFactor ν t k : ℂ) • physicalCoefficient u0 k +
        ∫ s in Icc 0 t, (heatFactor ν (t - s) k : ℂ) •
          lerayMode k (physicalCoefficient (A1.evalPath H s) k) := by
  have hint := (A1.linear_properties ν T ‖u0‖ ‖H‖ hν hT (norm_nonneg _) (norm_nonneg _)
    u0 hu0 le_rfl H hH le_rfl).1 t ht
  unfold A1.linear
  rw [stepF_coef_add, stepF_coef_integral k _ _ hint, stepF_heat_coef ν t hν ht.1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  simp only
  rw [stepF_heat_coef ν (t - s) hν (sub_nonneg.mpr hs.2), stepF_leray_coef]

theorem stepF_nonlinear_mode (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (w : A1.Path T) (hw : A1.GoodPath w)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (k : Frequency) :
    physicalCoefficient (A1.nonlinear ν w w t) k =
      ∫ s in Icc 0 t, heatDivLinear ν (t - s) k
        (physicalTensorCoefficient (A1.tensorProduct (A1.evalPath w s) (A1.evalPath w s)) k) := by
  have hint := (A1.nonlinear_properties ν T hν hT w w hw hw).1 t ht
  unfold A1.nonlinear
  rw [stepF_coef_integral k _ _ hint, integral_Icc_eq_integral_Ico,
    integral_Icc_eq_integral_Ico]
  apply setIntegral_congr_fun measurableSet_Ico
  intro s hs
  have hσ : 0 < t - s := sub_pos.mpr hs.2
  simp only [A1.heatDiv, hν, hσ, dite_true]
  exact heatDivH3_physical_coefficient ν (t - s) hν hσ _ k

theorem stepF_heatDivLinear_le (ν σ : ℝ) (k : Frequency) (X : CTensor) :
    ‖heatDivLinear ν σ k X‖ ≤ heatFactor ν σ k * (2 * Real.pi * Real.sqrt (kSq k)) * ‖X‖ := by
  have hh : 0 ≤ heatFactor ν σ k := (Real.exp_pos _).le
  change ‖(heatFactor ν σ k : ℂ) • lerayLinear k (divergenceLinear k X)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((lerayLinear_norm_le k _).trans (divergenceLinear_norm_le k X)) hh

theorem stepF_nonlinear_le (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (w : A1.Path T) (hw : A1.GoodPath w)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (k : Frequency) (Q : ℝ)
    (hQ : ∀ s ∈ Icc (0:ℝ) t,
      ‖physicalTensorCoefficient (A1.tensorProduct (A1.evalPath w s) (A1.evalPath w s)) k‖ ≤ Q) :
    ‖physicalCoefficient (A1.nonlinear ν w w t) k‖ ≤
      (∫ s in Icc 0 t, heatFactor ν (t - s) k) * (2 * Real.pi * Real.sqrt (kSq k) * Q) := by
  rw [stepF_nonlinear_mode ν T hν hT w hw t ht k, ← integral_mul_const]
  apply norm_integral_le_of_norm_le
  · apply Continuous.integrableOn_Icc
    unfold heatFactor
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hh : 0 ≤ heatFactor ν (t - s) k := (Real.exp_pos _).le
    calc _ ≤ heatFactor ν (t - s) k * (2 * Real.pi * Real.sqrt (kSq k)) * _ :=
          stepF_heatDivLinear_le _ _ _ _
      _ ≤ heatFactor ν (t - s) k * (2 * Real.pi * Real.sqrt (kSq k)) * Q :=
          mul_le_mul_of_nonneg_left (hQ s hs) (by positivity)
      _ = _ := by ring

theorem stepF_kernel_integral (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (k : Frequency)
    (hk : k ≠ 0) :
    ∫ s in Icc 0 t, heatFactor ν (t - s) k ≤ 1 / (ν * (4 * Real.pi ^ 2 * kSq k)) := by
  set a := 4 * Real.pi ^ 2 * kSq k with ha
  have hk1 := one_le_kSq k hk
  have hapos : 0 < a := by rw [ha]; positivity
  have hb : 0 < ν * a := mul_pos hν hapos
  let F : ℝ → ℝ := fun s => Real.exp (-ν * (t - s) * a) / (ν * a)
  have hderiv (s : ℝ) : HasDerivAt F (heatFactor ν (t - s) k) s := by
    have h := ((((hasDerivAt_id' s).const_sub t).const_mul (-ν)).mul_const a).exp.div_const (ν * a)
    convert h using 1
    unfold heatFactor
    rw [← ha]
    field_simp
  have hcont : Continuous (fun s => heatFactor ν (t - s) k) := by
    unfold heatFactor; fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable _ _)]
  simp only [F, sub_self, mul_zero, zero_mul, Real.exp_zero]
  have he : 0 < Real.exp (-ν * (t - 0) * a) / (ν * a) := by positivity
  linarith

theorem stepF_kernel_gain (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (k : Frequency) :
    lambda k * (2 * Real.pi * Real.sqrt (kSq k)) * (∫ s in Icc 0 t, heatFactor ν (t - s) k)
      ≤ 2 / ν := by
  by_cases hk : k = 0
  · subst hk
    have : kSq (0 : Frequency) = 0 := by simp [kSq]
    rw [this]; simp; positivity
  set a := 4 * Real.pi ^ 2 * kSq k with ha
  have hk1 := one_le_kSq k hk
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith
  have hapos : 0 < a := by linarith
  have hI := stepF_kernel_integral ν t hν ht k hk
  rw [← ha] at hI
  have hI0 : 0 ≤ ∫ s in Icc 0 t, heatFactor ν (t - s) k :=
    setIntegral_nonneg measurableSet_Icc (fun s _ => (Real.exp_pos _).le)
  have hl2 : lambda k ^ 2 = 1 + a := stepD_lambda_sq k
  have hg0 : 0 ≤ 2 * Real.pi * Real.sqrt (kSq k) := by positivity
  have hgsq : (2 * Real.pi * Real.sqrt (kSq k)) ^ 2 = a := by
    rw [mul_pow, Real.sq_sqrt (kSq_nonneg k), ha]; ring
  have hgl : 2 * Real.pi * Real.sqrt (kSq k) ≤ lambda k :=
    (sq_le_sq₀ hg0 (lambda_pos k).le).mp (by rw [hgsq, hl2]; linarith)
  have hl := (lambda_pos k).le
  calc lambda k * (2 * Real.pi * Real.sqrt (kSq k)) * (∫ s in Icc 0 t, heatFactor ν (t - s) k)
      ≤ lambda k * lambda k * (1 / (ν * a)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgl hl) hI hI0 (by positivity)
    _ = (1 + a) / (ν * a) := by rw [← hl2]; ring
    _ ≤ 2 / ν := by
        rw [div_le_div_iff₀ (by positivity) hν]
        nlinarith

theorem stepF_linear_le (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (u0 : H3Vec) (hu0 : GoodCoefficients u0) (H : A1.Path T) (hH : A1.GoodPath H)
    (m : ℕ) (C0 CH : ℝ) (k : Frequency)
    (h0 : lambda k ^ m * ‖physicalCoefficient u0 k‖ ≤ C0)
    (hHb : ∀ s ∈ Icc (0:ℝ) T, lambda k ^ m * ‖physicalCoefficient (A1.evalPath H s) k‖ ≤ CH)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    lambda k ^ m * ‖physicalCoefficient (A1.linear ν u0 H t) k‖ ≤ C0 + T * CH := by
  have hl : 0 < lambda k ^ m := pow_pos (lambda_pos k) m
  have hCH : 0 ≤ CH := le_trans (by positivity) (hHb 0 ⟨le_rfl, hT.le⟩)
  rw [stepF_linear_mode ν T hν hT u0 hu0 H hH t ht k]
  have hheat (σ : ℝ) (hσ : 0 ≤ σ) (x : CSpace) : ‖(heatFactor ν σ k : ℂ) • x‖ ≤ ‖x‖ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (A1.heatFactor_le_one ν σ hν hσ k) (norm_nonneg _)).trans
      (by rw [one_mul])
  have hint : ‖∫ s in Icc 0 t, (heatFactor ν (t - s) k : ℂ) •
      lerayMode k (physicalCoefficient (A1.evalPath H s) k)‖ ≤ CH / lambda k ^ m * t := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc 0 t)
      (f := fun s => (heatFactor ν (t - s) k : ℂ) •
        lerayMode k (physicalCoefficient (A1.evalPath H s) k))
      (C := CH / lambda k ^ m) measure_Icc_lt_top (by
        intro s hs
        refine (hheat _ (sub_nonneg.mpr hs.2) _).trans ?_
        refine (lerayLinear_norm_le k _).trans ?_
        rw [le_div_iff₀ hl, mul_comm]
        exact hHb s ⟨hs.1, hs.2.trans ht.2⟩)
    simpa [Real.volume_real_Icc, ht.1] using this
  calc lambda k ^ m * ‖(heatFactor ν t k : ℂ) • physicalCoefficient u0 k + _‖
      ≤ lambda k ^ m * (‖physicalCoefficient u0 k‖ + CH / lambda k ^ m * t) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (hheat t ht.1 _) hint)) hl.le
    _ = lambda k ^ m * ‖physicalCoefficient u0 k‖ + CH * t := by
        field_simp
    _ ≤ C0 + T * CH := by nlinarith [ht.2]

theorem stepF_rapid_term (u : H3Vec) (hr : A2.rapid u) (m : ℕ) (k : Frequency) :
    lambda k ^ m * ‖physicalCoefficient u k‖ ≤
      ∑' j, lambda j ^ m * ‖physicalCoefficient u j‖ :=
  (hr m).le_tsum k (fun j _ => mul_nonneg (pow_nonneg (lambda_pos j).le m) (norm_nonneg _))

theorem stepF_mild_rapid (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (u0 : H3Vec) (hu0 : GoodCoefficients u0) (hr0 : A2.rapid u0)
    (H w : A1.Path T) (hH : A1.GoodPath H) (hw : A1.GoodPath w)
    (hHr : ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) T, ∀ k,
      lambda k ^ m * ‖physicalCoefficient (A1.evalPath H t) k‖ ≤ C)
    (hm : Mild ν u0 H w) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) T, ∀ k,
      lambda k ^ m * ‖physicalCoefficient (A1.evalPath w t) k‖ ≤ C := by
  have hT0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  set R := ‖w‖ with hR
  intro m
  induction m with
  | zero =>
    refine ⟨R, fun t _ k => ?_⟩
    rw [pow_zero, one_mul]
    exact (stepF_coef_le _ k).trans (stepF_evalPath_norm w t)
  | succ m ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨CH, hCH⟩ := hHr (m + 1)
    have hA0 : 0 ≤ A := le_trans (mul_nonneg (pow_nonneg (lambda_pos 0).le m) (norm_nonneg _)) (hA 0 hT0 0)
    set C0 := ∑' j, lambda j ^ (m + 1) * ‖physicalCoefficient u0 j‖
    set B := 2 ^ m * (A * R + A * R) with hB
    refine ⟨C0 + T * CH + 2 / ν * B, fun t ht k => ?_⟩
    have hl : 0 < lambda k ^ m := pow_pos (lambda_pos k) m
    have hlk := lambda_pos k
    have hev : A1.evalPath w t = w ⟨t, ht⟩ := by simp [A1.evalPath, ht]
    have hsplit : physicalCoefficient (A1.evalPath w t) k =
        physicalCoefficient (A1.linear ν u0 H t) k -
          physicalCoefficient (A1.nonlinear ν w w t) k := by
      rw [hev, hm ⟨t, ht⟩, stepF_coef_sub]
    have hL := stepF_linear_le ν T hν hT u0 hu0 H hH (m + 1) C0 CH k
      (stepF_rapid_term u0 hr0 (m + 1) k) (fun s hs => hCH s hs k) t ht
    have hconv : ∀ s ∈ Icc (0:ℝ) t, ‖physicalTensorCoefficient
        (A1.tensorProduct (A1.evalPath w s) (A1.evalPath w s)) k‖ ≤ B / lambda k ^ m := by
      intro s hs
      have hsT : s ∈ Icc (0:ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have hc := stepF_conv_bound (A1.evalPath w s) (A1.evalPath w s)
        (stepF_evalPath_zero w hw s) (stepF_evalPath_zero w hw s) m A
        (hA s hsT) (hA s hsT) k
      have hn := stepF_evalPath_norm w s
      rw [le_div_iff₀ hl, mul_comm]
      refine hc.trans ?_
      rw [hB]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left hn hA0) (mul_le_mul_of_nonneg_left hn hA0)
    have hN := stepF_nonlinear_le ν T hν hT w hw t ht k _ hconv
    have hG := stepF_kernel_gain ν t hν ht.1 k
    have hI0 : 0 ≤ ∫ s in Icc 0 t, heatFactor ν (t - s) k :=
      setIntegral_nonneg measurableSet_Icc (fun s _ => (Real.exp_pos _).le)
    have hR0 : 0 ≤ R := norm_nonneg _
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hNb : lambda k ^ (m + 1) * ‖physicalCoefficient (A1.nonlinear ν w w t) k‖ ≤
        2 / ν * B := by
      calc lambda k ^ (m + 1) * ‖physicalCoefficient (A1.nonlinear ν w w t) k‖
          ≤ lambda k ^ (m + 1) * ((∫ s in Icc 0 t, heatFactor ν (t - s) k) *
              (2 * Real.pi * Real.sqrt (kSq k) * (B / lambda k ^ m))) :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ = (lambda k * (2 * Real.pi * Real.sqrt (kSq k)) *
              (∫ s in Icc 0 t, heatFactor ν (t - s) k)) * B := by
            field_simp
            ring
        _ ≤ 2 / ν * B := mul_le_mul_of_nonneg_right hG hB0
    rw [hsplit]
    calc lambda k ^ (m + 1) * ‖physicalCoefficient (A1.linear ν u0 H t) k -
          physicalCoefficient (A1.nonlinear ν w w t) k‖
        ≤ lambda k ^ (m + 1) * ‖physicalCoefficient (A1.linear ν u0 H t) k‖ +
          lambda k ^ (m + 1) * ‖physicalCoefficient (A1.nonlinear ν w w t) k‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ C0 + T * CH + 2 / ν * B := add_le_add hL hNb



section SlabSeries
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

                                                                        
structure STower (T : ℝ) (D : ℕ → Frequency → ℝ → G) : Prop where
  deriv : ∀ j k, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (D j k) (D (j+1) k t) (Icc 0 T) t
  bound : ∀ j p : ℕ, ∃ C, ∀ k, ∀ t ∈ Icc (0:ℝ) T, lambda k ^ p * ‖D j k t‖ ≤ C

theorem STower.bB {T : ℝ} {D : ℕ → Frequency → ℝ → G} (hD : STower T D) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ k, ∀ t ∈ Icc (0:ℝ) T, ‖D j k t‖ ≤ C * WeightKernel.B k := by
  obtain ⟨C, hC⟩ := hD.bound j 6
  refine ⟨max C 0, le_max_right _ _, fun k t ht => ?_⟩
  have h6 : 0 < lambda k ^ 6 := pow_pos (lambda_pos k) 6
  have h1 : ‖D j k t‖ ≤ max C 0 * (1 / lambda k ^ 6) := by
    rw [mul_one_div, le_div_iff₀ h6]
    have := hC k t ht
    nlinarith [le_max_left C 0]
  exact h1.trans (mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) (le_max_right _ _))

theorem STower.contOn {T : ℝ} {D : ℕ → Frequency → ℝ → G} (hD : STower T D) (j : ℕ)
    (k : Frequency) : ContinuousOn (D j k) (Icc 0 T) :=
  fun t ht => (hD.deriv j k t ht).continuousWithinAt

theorem dTower_stower {T : ℝ} {D : ℕ → Frequency → ℝ → G} (hD : STower T D) :
    STower T (dTower D) := by
  constructor
  · intro j k t ht
    have h1 := ((ContinuousLinearMap.smulRightL ℝ SpaceTime G
        ((thetaL k).comp (ContinuousLinearMap.fst ℝ Space ℝ))).hasFDerivAt).comp_hasDerivWithinAt t
        ((hD.deriv j k t ht).const_smul Complex.I)
    have h2 := ((ContinuousLinearMap.smulRightL ℝ SpaceTime G
        (ContinuousLinearMap.snd ℝ Space ℝ)).hasFDerivAt).comp_hasDerivWithinAt t
        (hD.deriv (j+1) k t ht)
    exact h1.add h2
  · intro j p
    obtain ⟨C1, hC1⟩ := hD.bound j (p+1)
    obtain ⟨C2, hC2⟩ := hD.bound (j+1) p
    refine ⟨6 * Real.pi * C1 + C2, fun k t ht => ?_⟩
    have hl := (lambda_pos k).le
    have hθ : ‖(thetaL k).comp (ContinuousLinearMap.fst ℝ Space ℝ)‖ ≤ 6 * Real.pi * lambda k :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Space ℝ)).trans
          (norm_thetaL_le k))
    have hs : ‖(ContinuousLinearMap.snd ℝ Space ℝ)‖ ≤ 1 := (ContinuousLinearMap.norm_snd_le ℝ Space ℝ)
    have hn : ‖dTower D j k t‖ ≤ 6 * Real.pi * lambda k * ‖D j k t‖ + ‖D (j+1) k t‖ := by
      unfold dTower
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Complex.norm_I, one_mul]
        exact mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs)
    have h1 := hC1 k t ht
    have h2 := hC2 k t ht
    have hp : 0 ≤ lambda k ^ p := pow_nonneg hl p
    calc lambda k ^ p * ‖dTower D j k t‖
        ≤ lambda k ^ p * (6 * Real.pi * lambda k * ‖D j k t‖ + ‖D (j+1) k t‖) :=
          mul_le_mul_of_nonneg_left hn hp
      _ = 6 * Real.pi * (lambda k ^ (p+1) * ‖D j k t‖) + lambda k ^ p * ‖D (j+1) k t‖ := by ring
      _ ≤ 6 * Real.pi * C1 + C2 := by
          have := Real.pi_pos
          nlinarith

theorem sfseries_continuousOn {T : ℝ} {D : ℕ → Frequency → ℝ → G} (hD : STower T D) :
    ContinuousOn (fseries D) (slab T) := by
  obtain ⟨C, hC0, hC⟩ := hD.bB 0
  unfold fseries
  apply continuousOn_tsum (u := fun k => C * WeightKernel.B k)
  · intro k
    have h1 : Continuous fun z : SpaceTime => A2.character k (coordinates z.1) :=
      (A2.character_properties k).2.comp (coordinates.continuous.comp continuous_fst)
    exact h1.continuousOn.smul ((hD.contOn 0 k).comp continuous_snd.continuousOn (fun w hw => hw.2))
  · exact WeightKernel.B_hasSum.summable.mul_left C
  · intro k w hw
    rw [norm_smul, norm_character, one_mul]
    exact hC k w.2 hw.2

theorem sterm_hasFDerivAt {T : ℝ} {D : ℕ → Frequency → ℝ → G} (hD : STower T D) (k : Frequency)
    (z : SpaceTime) (hz : z.2 ∈ Ioo (0:ℝ) T) :
    HasFDerivAt (fun w : SpaceTime => A2.character k (coordinates w.1) • D 0 k w.2)
      (A2.character k (coordinates z.1) • dTower D 0 k z.2) z := by
  have hDt : HasDerivAt (D 0 k) (D 1 k z.2) z.2 :=
    (hD.deriv 0 k z.2 (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
  have hc : HasFDerivAt (fun w : SpaceTime => A2.character k (coordinates w.1))
      ((A2.character k (coordinates z.1) • (Complex.I • (Complex.ofRealCLM.comp (thetaL k)))).comp
        (ContinuousLinearMap.fst ℝ Space ℝ)) z :=
    (character_hasFDerivAt' k z.1).comp z hasFDerivAt_fst
  have hm : HasFDerivAt (fun w : SpaceTime => D 0 k w.2)
      ((ContinuousLinearMap.snd ℝ Space ℝ).smulRight (D 1 k z.2)) z := by
    have := hDt.hasFDerivAt.comp z hasFDerivAt_snd
    convert this using 1
    · ext v; simp
    · ext v <;> simp
  have h := hc.smul hm
  convert h using 1
  ext v
  · simp only [dTower, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply]
    simp only [smul_zero, add_zero, zero_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    rw [← Complex.coe_smul, smul_smul, smul_smul, zero_add]
    congr 1; ring
  · simp [dTower]

theorem sfseries_hasFDerivAt {T : ℝ} {D : ℕ → Frequency → ℝ → G} (hD : STower T D)
    (z : SpaceTime) (hz : z.2 ∈ Ioo (0:ℝ) T) : HasFDerivAt (fseries D) (fseries (dTower D) z) z := by
  obtain ⟨C, hC0, hC⟩ := (dTower_stower hD).bB 0
  obtain ⟨C', hC0', hC'⟩ := hD.bB 0
  set U : Set SpaceTime := univ ×ˢ Ioo (0:ℝ) T
  have hUo : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hUc : Convex ℝ U := convex_univ.prod (convex_Ioo 0 T)
  have hzU : z ∈ U := ⟨mem_univ _, hz⟩
  have h := hasFDerivAt_tsum_of_isPreconnected (u := fun k => C * WeightKernel.B k)
    (f := fun k (w : SpaceTime) => A2.character k (coordinates w.1) • D 0 k w.2)
    (f' := fun k (w : SpaceTime) => A2.character k (coordinates w.1) • dTower D 0 k w.2)
    (WeightKernel.B_hasSum.summable.mul_left C) hUo hUc.isPreconnected
    (fun k w hw => sterm_hasFDerivAt hD k w hw.2)
    (fun k w hw => by
      rw [norm_smul, norm_character, one_mul]
      exact hC k w.2 (Ioo_subset_Icc_self hw.2))
    hzU ?_ hzU
  · exact h
  · refine (WeightKernel.B_hasSum.summable.mul_left C').of_norm_bounded ?_
    intro k
    rw [norm_smul, norm_character, one_mul]
    exact hC' k z.2 (Ioo_subset_Icc_self hz)

theorem sfseries_hasFDerivWithinAt {T : ℝ} (hT : 0 < T) {D : ℕ → Frequency → ℝ → G}
    (hD : STower T D) (z : SpaceTime) (hz : z ∈ slab T) :
    HasFDerivWithinAt (fseries D) (fseries (dTower D) z) (slab T) z := by
  set U : Set SpaceTime := univ ×ˢ Ioo (0:ℝ) T
  have hUo : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hUc : Convex ℝ U := convex_univ.prod (convex_Ioo 0 T)
  have hUd : U ⊆ slab T := fun w hw => ⟨mem_univ _, Ioo_subset_Icc_self hw.2⟩
  have hcl : closure U = slab T := by
    simp only [U, slab]; rw [closure_prod_eq, closure_univ, closure_Ioo (ne_of_lt hT)]
  have hdiff : DifferentiableOn ℝ (fseries D) U :=
    fun w hw => (sfseries_hasFDerivAt hD w hw.2).differentiableAt.differentiableWithinAt
  have hcont : ∀ y ∈ closure U, ContinuousWithinAt (fseries D) U y := by
    intro y hy
    rw [hcl] at hy
    exact ((sfseries_continuousOn hD) y hy).mono hUd
  have hzc : z ∈ closure U := by rw [hcl]; exact hz
  have h1 : ContinuousWithinAt (fseries (dTower D)) U z :=
    ((sfseries_continuousOn (dTower_stower hD)) z hz).mono hUd
  have htend : Tendsto (fun y => fderiv ℝ (fseries D) y) (𝓝[U] z) (𝓝 (fseries (dTower D) z)) := by
    refine h1.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (sfseries_hasFDerivAt hD w hw.2).fderiv.symm
  have h2 := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hUc hUo hcont htend
  rw [hcl] at h2
  exact h2

theorem sfseries_contDiffOn_nat (T : ℝ) (hT : 0 < T) (n : ℕ) : ∀ (G : Type) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] (D : ℕ → Frequency → ℝ → G), STower T D →
    ContDiffOn ℝ n (fseries D) (slab T) := by
  induction n with
  | zero =>
    intro G _ _ _ D hD
    exact contDiffOn_zero.2 (sfseries_continuousOn hD)
  | succ n ih =>
    intro G _ _ _ D hD
    rw [show ((n+1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderivWithin (slab_unique T hT)]
    refine ⟨fun z hz => (sfseries_hasFDerivWithinAt hT hD z hz).differentiableWithinAt,
      by simp, ?_⟩
    have := ih (SpaceTime →L[ℝ] G) (dTower D) (dTower_stower hD)
    refine this.congr (fun z hz => ?_)
    exact (sfseries_hasFDerivWithinAt hT hD z hz).fderivWithin (slab_unique T hT z hz)

theorem sfseries_contDiffOn (T : ℝ) (hT : 0 < T) {D : ℕ → Frequency → ℝ → G} (hD : STower T D) :
    ContDiffOn ℝ ∞ (fseries D) (slab T) :=
  contDiffOn_infty.2 fun n => sfseries_contDiffOn_nat T hT n G D hD

end SlabSeries


                                                         
section TsumV
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem tsumV_hasDerivWithinAt {ι : Type*} [Countable ι] (T : ℝ) (hT : 0 < T)
    (φ ψ : ι → ℝ → E) (u v : ι → ℝ) (hu : Summable u) (hv : Summable v)
    (hφ : ∀ i, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (φ i) (ψ i t) (Icc 0 T) t)
    (hψc : ∀ i, ContinuousOn (ψ i) (Icc 0 T))
    (hbφ : ∀ i, ∀ t ∈ Icc (0:ℝ) T, ‖φ i t‖ ≤ u i) (hbψ : ∀ i, ∀ t ∈ Icc (0:ℝ) T, ‖ψ i t‖ ≤ v i)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => ∑' i, φ i s) (∑' i, ψ i t) (Icc 0 T) t := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  set g : ι → ℝ → E := fun i s => φ i 0 + ∫ r in (0:ℝ)..s, ψ i (stepA3_clamp T r) with hg
  have hgd : ∀ i y, HasDerivAt (g i) (ψ i (stepA3_clamp T y)) y := by
    intro i y
    have hc := stepA3_comp_clamp_continuous T hT.le (ψ i) (hψc i)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have hgb : ∀ i y, ‖ψ i (stepA3_clamp T y)‖ ≤ v i := fun i y =>
    hbψ i _ (stepA3_clamp_mem T hT.le y)
  have hg0 : Summable fun i => g i 0 := by
    have : (fun i => g i 0) = fun i => φ i 0 := by
      funext i; simp [hg]
    rw [this]
    exact Summable.of_norm_bounded hu (fun i => hbφ i 0 h0)
  have hD := hasDerivAt_tsum hv hgd hgb hg0 t
  have hval : (∑' i, ψ i (stepA3_clamp T t)) = ∑' i, ψ i t := by
    rw [stepA3_clamp_eq T t ht]
  rw [hval] at hD
  have heq : ∀ s ∈ Icc (0:ℝ) T, (∑' i, φ i s) = ∑' i, g i s := by
    intro s hs
    apply tsum_congr
    intro i
    exact stepA3_ftc1 T hT (φ i) (ψ i) (hφ i) (hψc i) s hs
  exact hD.hasDerivWithinAt.congr heq (heq t ht)

end TsumV

                                  

                                                        
def outerB : CSpace →L[ℝ] CSpace →L[ℝ] CTensor :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ A1.outer (fun u u' v => ShiftedProduct.outer_add_left u u' v)
      (fun c u v => by
        rw [show (c • u : CSpace) = (c : ℂ) • u from rfl, ShiftedProduct.outer_smul_left]; rfl)
      (fun u v v' => ShiftedProduct.outer_add_right u v v')
      (fun c u v => by
        rw [show (c • v : CSpace) = (c : ℂ) • v from rfl, ShiftedProduct.outer_smul_right]; rfl))
    1 (fun u v => by simp [A1.outer_norm])

theorem outerB_apply (u v : CSpace) : outerB u v = A1.outer u v := rfl

attribute [irreducible] outerB

def conv (a b : Frequency → CSpace) (k : Frequency) : CTensor :=
  ∑' p, A1.outer (a p) (b (k - p))

theorem lambda_pow_split (k p : Frequency) (m : ℕ) :
    lambda k ^ m ≤ 2^m * (lambda p ^ m + lambda (k - p) ^ m) := by
  have h1 : lambda k ≤ lambda p + lambda (k - p) := by
    have := A1Symbol.lambda_add_le p (k - p)
    simpa using this
  have hp := (lambda_pos p).le
  have hq := (lambda_pos (k-p)).le
  have h2 : lambda k ≤ 2 * max (lambda p) (lambda (k-p)) := by
    have := le_max_left (lambda p) (lambda (k-p)); have := le_max_right (lambda p) (lambda (k-p))
    linarith
  calc lambda k ^ m ≤ (2 * max (lambda p) (lambda (k-p)))^m :=
        pow_le_pow_left₀ (lambda_pos k).le h2 m
    _ = 2^m * (max (lambda p) (lambda (k-p)))^m := by ring
    _ ≤ 2^m * (lambda p ^ m + lambda (k - p) ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total (lambda p) (lambda (k-p)) with h | h
        · rw [max_eq_right h]; have := pow_nonneg hp m; linarith
        · rw [max_eq_left h]; have := pow_nonneg hq m; linarith

theorem inv_lambda6_le (p : Frequency) (n : ℕ) (A : ℝ) (a : CSpace)
    (h : lambda p ^ (n+6) * ‖a‖ ≤ A) : lambda p ^ n * ‖a‖ ≤ A * WeightKernel.B p := by
  have h6 : 0 < lambda p ^ 6 := pow_pos (lambda_pos p) 6
  have hA : 0 ≤ A := le_trans (mul_nonneg (pow_nonneg (lambda_pos p).le _) (norm_nonneg _)) h
  have e : lambda p ^ n * ‖a‖ = (lambda p ^ (n+6) * ‖a‖) * (1 / lambda p ^ 6) := by
    have hl : lambda p ≠ 0 := (lambda_pos p).ne'
    rw [pow_add]; field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
    (mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant p) hA)

                                                          
def RapidSeq (a : Frequency → CSpace) (A : ℕ → ℝ) : Prop := ∀ n p, lambda p ^ n * ‖a p‖ ≤ A n

theorem RapidSeq.nonneg {a : Frequency → CSpace} {A : ℕ → ℝ} (ha : RapidSeq a A) (n : ℕ) : 0 ≤ A n :=
  le_trans (mul_nonneg (pow_nonneg (lambda_pos 0).le _) (norm_nonneg _)) (ha n 0)

theorem conv_term_le (a b : Frequency → CSpace) (A B : ℕ → ℝ) (ha : RapidSeq a A) (hb : RapidSeq b B)
    (m : ℕ) (k p : Frequency) :
    lambda k ^ m * ‖A1.outer (a p) (b (k - p))‖ ≤
      2^m * (A (m+6) * B 0 + A 6 * B m) * WeightKernel.B p := by
  rw [A1.outer_norm]
  have hB0 : 0 ≤ B 0 := hb.nonneg 0
  have hBm : 0 ≤ B m := hb.nonneg m
  have hA6 : 0 ≤ A 6 := ha.nonneg 6
  have hAm : 0 ≤ A (m+6) := ha.nonneg (m+6)
  have hsplit := lambda_pow_split k p m
  have h1 := inv_lambda6_le p m (A (m+6)) (a p) (ha (m+6) p)
  have h2 := inv_lambda6_le p 0 (A 6) (a p) (by simpa using ha 6 p)
  have hb0 : ‖b (k-p)‖ ≤ B 0 := by simpa using hb 0 (k-p)
  have hbm := hb m (k-p)
  have hBk := WeightKernel.B_hasSum.summable
  have hBp : 0 ≤ WeightKernel.B p := le_trans (by have := lambda_pos p; positivity) (WeightKernel.kernel_majorant p)
  have hn1 := norm_nonneg (a p)
  have hn2 := norm_nonneg (b (k-p))
  have hlp := pow_nonneg (lambda_pos p).le m
  have hlq := pow_nonneg (lambda_pos (k-p)).le m
  simp only [pow_zero, one_mul] at h2
  calc lambda k ^ m * (‖a p‖ * ‖b (k - p)‖)
      ≤ 2^m * (lambda p ^ m + lambda (k - p) ^ m) * (‖a p‖ * ‖b (k - p)‖) :=
        mul_le_mul_of_nonneg_right hsplit (by positivity)
    _ = 2^m * ((lambda p ^ m * ‖a p‖) * ‖b (k - p)‖ + ‖a p‖ * (lambda (k-p) ^ m * ‖b (k - p)‖)) := by
        ring
    _ ≤ 2^m * ((A (m+6) * WeightKernel.B p) * B 0 + (A 6 * WeightKernel.B p) * B m) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul h1 hb0 hn2 (mul_nonneg hAm hBp))
          (mul_le_mul h2 hbm (mul_nonneg (pow_nonneg (lambda_pos _).le _) hn2) (mul_nonneg hA6 hBp))
    _ = 2^m * (A (m+6) * B 0 + A 6 * B m) * WeightKernel.B p := by ring

theorem conv_summable (a b : Frequency → CSpace) (A B : ℕ → ℝ) (ha : RapidSeq a A)
    (hb : RapidSeq b B) (k : Frequency) :
    Summable (fun p => A1.outer (a p) (b (k - p))) := by
  refine Summable.of_norm_bounded (WeightKernel.B_hasSum.summable.mul_left (2^0 * (A (0+6) * B 0 + A 6 * B 0)))
    (fun p => ?_)
  have := conv_term_le a b A B ha hb 0 k p
  simpa using this

theorem conv_bound (a b : Frequency → CSpace) (A B : ℕ → ℝ) (ha : RapidSeq a A)
    (hb : RapidSeq b B) (m : ℕ) (k : Frequency) :
    lambda k ^ m * ‖conv a b k‖ ≤ 2^m * (A (m+6) * B 0 + A 6 * B m) * (13/12 : ℝ)^3 := by
  have hl : 0 ≤ lambda k ^ m := pow_nonneg (lambda_pos k).le m
  have hs := conv_summable a b A B ha hb k
  have hBs := WeightKernel.B_hasSum
  calc lambda k ^ m * ‖conv a b k‖ ≤ lambda k ^ m * ∑' p, ‖A1.outer (a p) (b (k - p))‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs.norm) hl
    _ = ∑' p, lambda k ^ m * ‖A1.outer (a p) (b (k - p))‖ := (tsum_mul_left).symm
    _ ≤ ∑' p, 2^m * (A (m+6) * B 0 + A 6 * B m) * WeightKernel.B p :=
        (hs.norm.mul_left _).tsum_le_tsum (fun p => conv_term_le a b A B ha hb m k p)
          (hBs.summable.mul_left _)
    _ = 2^m * (A (m+6) * B 0 + A 6 * B m) * (13/12 : ℝ)^3 := by rw [tsum_mul_left, hBs.tsum_eq]


theorem conv_hasDerivWithinAt (T : ℝ) (hT : 0 < T) (a b a' b' : Frequency → ℝ → CSpace)
    (A B A' B' : ℕ → ℝ)
    (ha : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => a p t) A)
    (hb : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => b p t) B)
    (ha' : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => a' p t) A')
    (hb' : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => b' p t) B')
    (hda : ∀ p, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (a p) (a' p t) (Icc 0 T) t)
    (hdb : ∀ p, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (b p) (b' p t) (Icc 0 T) t)
    (hca' : ∀ p, ContinuousOn (a' p) (Icc 0 T)) (hcb' : ∀ p, ContinuousOn (b' p) (Icc 0 T))
    (k : Frequency) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => conv (fun p => a p s) (fun p => b p s) k)
      (conv (fun p => a' p t) (fun p => b p t) k + conv (fun p => a p t) (fun p => b' p t) k)
      (Icc 0 T) t := by
  have hca : ∀ p, ContinuousOn (a p) (Icc 0 T) := fun p s hs => (hda p s hs).continuousWithinAt
  have hcb : ∀ p, ContinuousOn (b p) (Icc 0 T) := fun p s hs => (hdb p s hs).continuousWithinAt
  have hBs := WeightKernel.B_hasSum.summable
  have key := tsumV_hasDerivWithinAt T hT
    (fun p s => A1.outer (a p s) (b (k - p) s))
    (fun p s => A1.outer (a' p s) (b (k - p) s) + A1.outer (a p s) (b' (k - p) s))
    (fun p => 2^0 * (A (0+6) * B 0 + A 6 * B 0) * WeightKernel.B p)
    (fun p => 2^0 * (A' (0+6) * B 0 + A' 6 * B 0) * WeightKernel.B p +
      2^0 * (A (0+6) * B' 0 + A 6 * B' 0) * WeightKernel.B p)
    (hBs.mul_left _) ((hBs.mul_left _).add (hBs.mul_left _))
    (fun p s hs => by
      have h := ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := outerB) (hda p s hs) (hdb (k-p) s hs)
      simp only [outerB_apply] at h
      convert h using 1
      abel)
    (fun p => by
      have h1 : ContinuousOn (fun s => outerB (a' p s) (b (k-p) s)) (Icc 0 T) :=
        outerB.continuous₂.comp_continuousOn ((hca' p).prodMk (hcb (k-p)))
      have h2 : ContinuousOn (fun s => outerB (a p s) (b' (k-p) s)) (Icc 0 T) :=
        outerB.continuous₂.comp_continuousOn ((hca p).prodMk (hcb' (k-p)))
      simp only [outerB_apply] at h1 h2
      exact h1.add h2)
    (fun p s hs => by simpa using conv_term_le _ _ A B (ha s hs) (hb s hs) 0 k p)
    (fun p s hs => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa using conv_term_le _ _ A' B (ha' s hs) (hb s hs) 0 k p
      · simpa using conv_term_le _ _ A B' (ha s hs) (hb' s hs) 0 k p)
    t ht
  unfold conv
  rw [← (conv_summable _ _ A' B (ha' t ht) (hb t ht) k).tsum_add
    (conv_summable _ _ A B' (ha t ht) (hb' t ht) k)]
  exact key


theorem conv_continuousOn (T : ℝ) (a b : Frequency → ℝ → CSpace) (A B : ℕ → ℝ)
    (ha : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => a p t) A)
    (hb : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => b p t) B)
    (hca : ∀ p, ContinuousOn (a p) (Icc 0 T)) (hcb : ∀ p, ContinuousOn (b p) (Icc 0 T))
    (k : Frequency) :
    ContinuousOn (fun s => conv (fun p => a p s) (fun p => b p s) k) (Icc 0 T) := by
  unfold conv
  refine continuousOn_tsum (u := fun p => 2^0 * (A (0+6) * B 0 + A 6 * B 0) * WeightKernel.B p)
    (fun p => ?_) (WeightKernel.B_hasSum.summable.mul_left _) (fun p s hs => ?_)
  · have h := outerB.continuous₂.comp_continuousOn ((hca p).prodMk (hcb (k-p)))
    simp only [Function.comp_def, outerB_apply] at h
    exact h
  · simpa using conv_term_le _ _ A B (ha s hs) (hb s hs) 0 k p

                                                                           
def dL (k : Frequency) : CTensor →L[ℝ] CSpace :=
  ((lerayMode k).comp (LinearMap.toContinuousLinearMap (divergenceLinear k))).restrictScalars ℝ

theorem dL_apply (k : Frequency) (X : CTensor) : dL k X = lerayMode k (divergenceLinear k X) := by
  simp [dL]

theorem dL_norm (k : Frequency) (X : CTensor) : ‖dL k X‖ ≤ lambda k * ‖X‖ := by
  rw [dL_apply]
  have h1 : ‖lerayMode k (divergenceLinear k X)‖ ≤ ‖divergenceLinear k X‖ := lerayLinear_norm_le k _
  have h2 := divergenceLinear_norm_le k X
  have h3 : 2 * Real.pi * Real.sqrt (kSq k) ≤ lambda k := by
    have hs := fourierSq_le_lambda_sq k
    have hk := kSq_nonneg k
    have e : (2 * Real.pi * Real.sqrt (kSq k))^2 = 4 * Real.pi^2 * kSq k := by
      rw [mul_pow, Real.sq_sqrt hk]; ring
    exact (pow_le_pow_iff_left₀ (by positivity) (lambda_pos k).le (by norm_num)).1 (e ▸ hs)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))

                                                                         
def recD (μ : Frequency → ℝ) (f : ℕ → Frequency → ℝ → CSpace) (w0 : Frequency → ℝ → CSpace) :
    ℕ → Frequency → ℝ → CSpace
  | 0 => w0
  | j+1 => fun k t => ((-(μ k) : ℝ) : ℂ) • recD μ f w0 j k t + f j k t -
      dL k (∑ ij ∈ (Finset.antidiagonal j).attach,
        (j.choose ij.1.1) • conv (fun p => recD μ f w0 ij.1.1 p t) (fun p => recD μ f w0 ij.1.2 p t) k)
termination_by j => j
decreasing_by
  all_goals first
    | omega
    | (have := Finset.mem_antidiagonal.1 ij.2; omega)

theorem recD_zero (μ f w0) : recD μ f w0 0 = w0 := by rw [recD]

theorem recD_succ (μ f w0) (j : ℕ) (k : Frequency) (t : ℝ) :
    recD μ f w0 (j+1) k t = ((-(μ k) : ℝ) : ℂ) • recD μ f w0 j k t + f j k t -
      dL k (∑ ij ∈ Finset.antidiagonal j,
        (j.choose ij.1) • conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k) := by
  rw [recD]
  simp only
  rw [Finset.sum_attach (Finset.antidiagonal j) (fun ij => (j.choose ij.1) •
    conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k)]


theorem recD_bounds (T : ℝ) (μ : Frequency → ℝ) (cμ : ℝ) (hμ0 : ∀ k, 0 ≤ μ k)
    (hμ : ∀ k, μ k ≤ cμ * lambda k ^ 2) (f : ℕ → Frequency → ℝ → CSpace) (w0 : Frequency → ℝ → CSpace)
    (hfb : ∀ j n, ∃ C, ∀ t ∈ Icc (0:ℝ) T, ∀ k, lambda k ^ n * ‖f j k t‖ ≤ C)
    (hwb : ∀ n, ∃ C, ∀ t ∈ Icc (0:ℝ) T, ∀ k, lambda k ^ n * ‖w0 k t‖ ≤ C) :
    ∀ j n, ∃ C, ∀ t ∈ Icc (0:ℝ) T, ∀ k, lambda k ^ n * ‖recD μ f w0 j k t‖ ≤ C := by
  have hc0 : 0 ≤ cμ := by
    have h := hμ 0; have h0 := hμ0 0; have hl := one_le_lambda' (0:Frequency)
    by_contra hneg; push_neg at hneg
    have : cμ * lambda 0 ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero => intro n; rw [recD_zero]; exact hwb n
  | succ j =>
    have hi : ∀ i, i ≤ j → ∀ n, ∃ C, ∀ t ∈ Icc (0:ℝ) T, ∀ k, lambda k ^ n * ‖recD μ f w0 i k t‖ ≤ C :=
      fun i hi => ih i (by omega)
    choose! A hA using hi
    intro n
    obtain ⟨Cf, hCf⟩ := hfb j n
    set β : ℝ := (13/12 : ℝ)^3
    refine ⟨cμ * A j (n+2) + Cf + ∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1 : ℝ) *
      (2^(n+1) * (A ij.1 (n+1+6) * A ij.2 0 + A ij.1 6 * A ij.2 (n+1)) * β), fun t ht k => ?_⟩
    rw [recD_succ]
    have hl := (lambda_pos k).le
    have hln : 0 ≤ lambda k ^ n := pow_nonneg hl n
    have h1 : lambda k ^ n * ‖((-(μ k) : ℝ) : ℂ) • recD μ f w0 j k t‖ ≤ cμ * A j (n+2) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hμ0 k)]
      have hb := hA j le_rfl (n+2) t ht k
      calc lambda k ^ n * (μ k * ‖recD μ f w0 j k t‖)
          ≤ lambda k ^ n * (cμ * lambda k ^ 2 * ‖recD μ f w0 j k t‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hμ k) (norm_nonneg _)) hln
        _ = cμ * (lambda k ^ (n+2) * ‖recD μ f w0 j k t‖) := by ring
        _ ≤ cμ * A j (n+2) := mul_le_mul_of_nonneg_left hb hc0
    have h3 : lambda k ^ n * ‖dL k (∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1) •
        conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k)‖ ≤
        ∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1 : ℝ) *
          (2^(n+1) * (A ij.1 (n+1+6) * A ij.2 0 + A ij.1 6 * A ij.2 (n+1)) * β) := by
      calc lambda k ^ n * ‖dL k (∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1) •
            conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k)‖
          ≤ lambda k ^ n * (lambda k * ∑ ij ∈ Finset.antidiagonal j, ‖(j.choose ij.1) •
            conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k‖) :=
            mul_le_mul_of_nonneg_left ((dL_norm k _).trans
              (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hl)) hln
        _ = ∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1 : ℝ) * (lambda k ^ (n+1) *
            ‖conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k‖) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ij _
            rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]; ring
        _ ≤ _ := by
            apply Finset.sum_le_sum; intro ij hij
            have hs := Finset.mem_antidiagonal.1 hij
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact conv_bound _ _ (A ij.1) (A ij.2) (fun m p => hA ij.1 (by omega) m t ht p)
              (fun m p => hA ij.2 (by omega) m t ht p) (n+1) k
    calc lambda k ^ n * ‖((-(μ k) : ℝ) : ℂ) • recD μ f w0 j k t + f j k t -
          dL k (∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1) •
            conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k)‖
        ≤ lambda k ^ n * ‖((-(μ k) : ℝ) : ℂ) • recD μ f w0 j k t‖ + lambda k ^ n * ‖f j k t‖ +
          lambda k ^ n * ‖dL k (∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1) •
            conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k)‖ := by
          rw [← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) hln
      _ ≤ _ := add_le_add (add_le_add h1 (hCf t ht k)) h3


theorem recD_stower (T : ℝ) (hT : 0 < T) (μ : Frequency → ℝ) (cμ : ℝ) (hμ0 : ∀ k, 0 ≤ μ k)
    (hμ : ∀ k, μ k ≤ cμ * lambda k ^ 2) (f : ℕ → Frequency → ℝ → CSpace) (w0 : Frequency → ℝ → CSpace)
    (hfd : ∀ j k, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (f j k) (f (j+1) k t) (Icc 0 T) t)
    (hfb : ∀ j n, ∃ C, ∀ t ∈ Icc (0:ℝ) T, ∀ k, lambda k ^ n * ‖f j k t‖ ≤ C)
    (hwb : ∀ n, ∃ C, ∀ t ∈ Icc (0:ℝ) T, ∀ k, lambda k ^ n * ‖w0 k t‖ ≤ C)
    (hwd : ∀ k, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (w0 k) (recD μ f w0 1 k t) (Icc 0 T) t) :
    STower T (recD μ f w0) := by
  have hB := recD_bounds T μ cμ hμ0 hμ f w0 hfb hwb
  choose A hA using hB
  have hR : ∀ i, ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => recD μ f w0 i p t) (A i) :=
    fun i t ht n p => hA i n t ht p
  have hfc : ∀ j k, ContinuousOn (f j k) (Icc 0 T) := fun j k t ht => (hfd j k t ht).continuousWithinAt
                                                            
  have hform : ∀ j k, recD μ f w0 (j+1) k = fun t => ((-(μ k) : ℝ) : ℂ) • recD μ f w0 j k t + f j k t -
      dL k (∑ ij ∈ Finset.antidiagonal j,
        (j.choose ij.1) • conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k) :=
    fun j k => funext fun t => recD_succ μ f w0 j k t
               
  have hC : ∀ j k, ContinuousOn (recD μ f w0 j k) (Icc 0 T) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    cases j with
    | zero => intro k t ht; rw [recD_zero]; exact (hwd k t ht).continuousWithinAt
    | succ j =>
      intro k
      rw [hform j k]
      have h1 : ContinuousOn (fun t => ((-(μ k) : ℝ) : ℂ) • recD μ f w0 j k t) (Icc 0 T) :=
        (ih j (by omega) k).const_smul (((-(μ k) : ℝ) : ℂ))
      have h3 : ContinuousOn (fun t => ∑ ij ∈ Finset.antidiagonal j,
          (j.choose ij.1) • conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k)
          (Icc 0 T) := by
        refine continuousOn_finset_sum _ (fun ij hij => ?_)
        have hs := Finset.mem_antidiagonal.1 hij
        exact (conv_continuousOn T _ _ (A ij.1) (A ij.2) (hR ij.1) (hR ij.2)
          (fun p => ih ij.1 (by omega) p) (fun p => ih ij.2 (by omega) p) k).const_smul (j.choose ij.1)
      have h4 : ContinuousOn (fun t => dL k (∑ ij ∈ Finset.antidiagonal j,
          (j.choose ij.1) • conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k))
          (Icc 0 T) := (dL k).continuous.comp_continuousOn h3
      exact (h1.add (hfc j k)).sub h4
                
  have hd : ∀ j k, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (recD μ f w0 j k) (recD μ f w0 (j+1) k t) (Icc 0 T) t := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    cases j with
    | zero => intro k t ht; rw [recD_zero]; exact hwd k t ht
    | succ j =>
      intro k t ht
      rw [hform j k]
      have hsum : HasDerivWithinAt (fun t => ∑ ij ∈ Finset.antidiagonal j,
          (j.choose ij.1) • conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 ij.2 p t) k)
          (∑ ij ∈ Finset.antidiagonal j, (j.choose ij.1) •
            (conv (fun p => recD μ f w0 (ij.1+1) p t) (fun p => recD μ f w0 ij.2 p t) k +
              conv (fun p => recD μ f w0 ij.1 p t) (fun p => recD μ f w0 (ij.2+1) p t) k)) (Icc 0 T) t := by
        apply HasDerivWithinAt.fun_sum
        intro ij hij
        have hs := Finset.mem_antidiagonal.1 hij
        exact (conv_hasDerivWithinAt T hT _ _ _ _ (A ij.1) (A ij.2) (A (ij.1+1)) (A (ij.2+1))
          (hR ij.1) (hR ij.2) (hR (ij.1+1)) (hR (ij.2+1))
          (fun p => ih ij.1 (by omega) p) (fun p => ih ij.2 (by omega) p)
          (fun p => hC (ij.1+1) p) (fun p => hC (ij.2+1) p) k t ht).const_smul _
      have hall := ((((ih j (by omega) k t ht).const_smul (((-(μ k) : ℝ) : ℂ))).add (hfd j k t ht)).sub
        ((dL k).hasFDerivAt.comp_hasDerivWithinAt t hsum))
      convert hall using 1
      · funext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp]
      rw [recD_succ μ f w0 (j+1) k t]
      congr 2
                      
      rw [Finset.sum_antidiagonal_choose_succ_nsmul
        (fun i l => conv (fun p => recD μ f w0 i p t) (fun p => recD μ f w0 l p t) k) j]
      simp only [smul_add, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro ij hij
      rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hij).symm]
  exact ⟨hd, fun j p => ⟨A j p, fun k t ht => hA j p t ht k⟩⟩



                      

theorem physicalPath_fseries {T : ℝ} (w : A1.Path T) (μ : Frequency → ℝ) (f : ℕ → Frequency → ℝ → CSpace)
    (z : SpaceTime) :
    physicalPath w z = realifyCLM (fseries (recD μ f
      (fun k t => physicalCoefficient (A1.evalPath w t) k)) z) := by
  unfold physicalPath A2.realField fseries
  rw [recD_zero]
  rfl

theorem evalPath_mem {T : ℝ} (w : A1.Path T) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    A1.evalPath w t = w ⟨t, ht⟩ := by
  unfold A1.evalPath; rw [dif_pos ht]

theorem evalPath_continuousOn {T : ℝ} (w : A1.Path T) : ContinuousOn (A1.evalPath w) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_restrict]
  have : (Icc (0:ℝ) T).domRestrict (A1.evalPath w) = w := by
    funext t; simp [Set.domRestrict, evalPath_mem w t.1 t.2]
  rw [this]; exact w.continuous

theorem coef_path_continuousOn {T : ℝ} (w : A1.Path T) (k : Frequency) :
    ContinuousOn (fun t => physicalCoefficient (A1.evalPath w t) k) (Icc 0 T) :=
  (stepF_coefCLM k).continuous.comp_continuousOn (evalPath_continuousOn w)

theorem force_tower_deriv (T : ℝ) (hT : 0 < T) (h : Velocity) (hh : SlabForce T h) (j : ℕ)
    (k : Frequency) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => projectedCoefficient ((slabTimePartial T)^[j] h) s k)
      (projectedCoefficient ((slabTimePartial T)^[j+1] h) t k) (Icc 0 T) t := by
  obtain ⟨hHs, _⟩ := iterate_slab T hT h hh.smooth hh.periodic j
  have hd := slab_coef_hasDerivWithinAt T hT _ hHs k t ht
  have hL := ((lerayMode k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  unfold projectedCoefficient
  rw [Function.iterate_succ_apply']
  exact hL

theorem force_tower_bound (T : ℝ) (hT : 0 < T) (h : Velocity) (hh : SlabForce T h) (j n : ℕ) :
    ∃ C, ∀ t ∈ Icc (0:ℝ) T, ∀ k,
      lambda k ^ n * ‖projectedCoefficient ((slabTimePartial T)^[j] h) t k‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := smooth_force_core T hT h hh j n
  refine ⟨C, fun t ht k => ?_⟩
  obtain ⟨hs, hle⟩ := hC t ht
  exact (hs.le_tsum k (fun i _ => mul_nonneg (pow_nonneg (lambda_pos i).le _) (norm_nonneg _))).trans hle

theorem data_good_rapid (v0 : Space → Space) (hv0 : SmoothDatum v0) (u0 : H3Vec)
    (hc : dataMatch v0 u0) : GoodCoefficients u0 ∧ A2.rapid u0 := by
  obtain ⟨u1, hg, hr, hc1⟩ := smooth_initial_core v0 hv0
  have he : u0 = u1 := by
    apply lp.ext; funext k
    have h1 := hc k; have h2 := hc1 k
    have hl : ((lambda k ^ 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (lambda_pos k) 3).ne'
    have := h1.trans h2.symm
    unfold physicalCoefficient at this
    exact (smul_right_injective _ (inv_ne_zero hl)) this
  subst he
  exact ⟨hg, hr⟩


theorem heatDivLinear_eq (ν σ : ℝ) (k : Frequency) (X : CTensor) :
    heatDivLinear ν σ k X = (heatFactor ν σ k) • dL k X := by
  rw [dL_apply, ← Complex.coe_smul]; rfl

theorem heatFactor_continuous (ν : ℝ) (k : Frequency) (s : ℝ) :
    Continuous (fun r => heatFactor ν (s - r) k) := by
  unfold heatFactor; fun_prop

theorem mode_duhamel (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (u0 : H3Vec) (hu0 : GoodCoefficients u0) (H w : A1.Path T) (hH : A1.GoodPath H)
    (hw : A1.GoodPath w) (hm : Mild ν u0 H w) (A : ℕ → ℝ)
    (hwb : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => physicalCoefficient (A1.evalPath w t) p) A)
    (k : Frequency) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
    physicalCoefficient (A1.evalPath w s) k =
      heatFactor ν s k • physicalCoefficient u0 k +
        ∫ r in Icc 0 s, heatFactor ν (s - r) k •
          (lerayMode k (physicalCoefficient (A1.evalPath H r) k) -
            dL k (conv (fun p => physicalCoefficient (A1.evalPath w r) p)
              (fun p => physicalCoefficient (A1.evalPath w r) p) k)) := by
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have hwc : ∀ p, ContinuousOn (fun r => physicalCoefficient (A1.evalPath w r) p) (Icc 0 T) :=
    fun p => coef_path_continuousOn w p
  have hcv := conv_continuousOn T _ _ A A hwb hwb hwc hwc k
  have hI1 : IntegrableOn (fun r => heatFactor ν (s - r) k •
      lerayMode k (physicalCoefficient (A1.evalPath H r) k)) (Icc 0 s) :=
    (((heatFactor_continuous ν k s).continuousOn).smul
      ((lerayMode k).continuous.comp_continuousOn ((coef_path_continuousOn H k).mono hsub))).integrableOn_Icc
  have hI2 : IntegrableOn (fun r => heatFactor ν (s - r) k •
      dL k (conv (fun p => physicalCoefficient (A1.evalPath w r) p)
        (fun p => physicalCoefficient (A1.evalPath w r) p) k)) (Icc 0 s) :=
    (((heatFactor_continuous ν k s).continuousOn).smul
      ((dL k).continuous.comp_continuousOn (hcv.mono hsub))).integrableOn_Icc
  have hmild := hm ⟨s, hs⟩
  rw [evalPath_mem w s hs, hmild, stepF_coef_sub, stepF_linear_mode ν T hν hT u0 hu0 H hH s hs k,
    stepF_nonlinear_mode ν T hν hT w hw s hs k, Complex.coe_smul]
  simp only [smul_sub]
  rw [integral_sub hI1 hI2, add_sub_assoc]
  congr 2
  all_goals (apply setIntegral_congr_fun measurableSet_Icc; intro r _)
  all_goals (try simp only [Complex.coe_smul])
  all_goals (try (rw [heatDivLinear_eq, stepF_tensor_coef]; rfl))


theorem mode_ode (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (u0 : H3Vec) (hu0 : GoodCoefficients u0) (H w : A1.Path T) (hH : A1.GoodPath H)
    (hw : A1.GoodPath w) (hm : Mild ν u0 H w) (A : ℕ → ℝ)
    (hwb : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => physicalCoefficient (A1.evalPath w t) p) A)
    (k : Frequency) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => physicalCoefficient (A1.evalPath w s) k)
      ((((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) • physicalCoefficient (A1.evalPath w t) k +
        (lerayMode k (physicalCoefficient (A1.evalPath H t) k) -
          dL k (conv (fun p => physicalCoefficient (A1.evalPath w t) p)
            (fun p => physicalCoefficient (A1.evalPath w t) p) k))) (Icc 0 T) t := by
  set μ : ℝ := ν * (4 * Real.pi^2 * kSq k) with hμ
  set G : ℝ → CSpace := fun r => lerayMode k (physicalCoefficient (A1.evalPath H r) k) -
    dL k (conv (fun p => physicalCoefficient (A1.evalPath w r) p)
      (fun p => physicalCoefficient (A1.evalPath w r) p) k) with hG
  have hwc : ∀ p, ContinuousOn (fun r => physicalCoefficient (A1.evalPath w r) p) (Icc 0 T) :=
    fun p => coef_path_continuousOn w p
  have hGc : ContinuousOn G (Icc 0 T) :=
    ((lerayMode k).continuous.comp_continuousOn (coef_path_continuousOn H k)).sub
      ((dL k).continuous.comp_continuousOn (conv_continuousOn T _ _ A A hwb hwb hwc hwc k))
  have hF : ∀ σ, heatFactor ν σ k = Real.exp (-μ * σ) := fun σ => by
    unfold heatFactor; congr 1; rw [hμ]; ring
  set c := stepA3_clamp T with hc
  set g : ℝ → CSpace := fun r => Real.exp (μ * c r) • G (c r) with hg
  have hgc : Continuous g :=
    ((Real.continuous_exp.comp (continuous_const.mul (stepA3_clamp_continuous T)))).smul
      (stepA3_comp_clamp_continuous T hT.le G hGc)
  set Φ : ℝ → CSpace := fun s => ∫ r in (0:ℝ)..s, g r with hΦ
  have hΦd : HasDerivAt Φ (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  set ψ : ℝ → CSpace := fun s => Real.exp (-μ * s) • (physicalCoefficient u0 k + Φ s) with hψ
  have hexp : HasDerivAt (fun s => Real.exp (-μ * s)) (Real.exp (-μ * t) * (-μ)) t := by
    have := ((hasDerivAt_id t).const_mul (-μ)).exp
    simpa [mul_comm] using this
  have hψd : HasDerivAt ψ (Real.exp (-μ * t) • (0 + g t) +
      (Real.exp (-μ * t) * (-μ)) • (physicalCoefficient u0 k + Φ t)) t :=
    hexp.smul ((hasDerivAt_const t _).add hΦd)
  have heq : ∀ s ∈ Icc (0:ℝ) T, physicalCoefficient (A1.evalPath w s) k = ψ s := by
    intro s hs
    rw [mode_duhamel ν T hν hT u0 hu0 H w hH hw hm A hwb k s hs]
    have hint : (∫ r in Icc 0 s, heatFactor ν (s - r) k • G r) =
        Real.exp (-μ * s) • Φ s := by
      have e1 : (fun r => heatFactor ν (s - r) k • G r) =
          fun r => Real.exp (-μ * s) • (Real.exp (μ * r) • G r) := by
        funext r; rw [hF, smul_smul, ← Real.exp_add]; congr 2; ring
      rw [e1, integral_smul]
      congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      have hrT : r ∈ Icc (0:ℝ) T := ⟨hr.1, hr.2.trans hs.2⟩
      simp only [hg, hc, stepA3_clamp_eq T r hrT]
    show _ = Real.exp (-μ * s) • (physicalCoefficient u0 k + Φ s)
    rw [hint, hF, smul_add]
  have hct : c t = t := stepA3_clamp_eq T t ht
  have h1 := (hψd.hasDerivWithinAt (s := Icc 0 T)).congr (fun s hs => heq s hs) (heq t ht)
  convert h1 using 1
  rw [heq t ht]
  simp only [hψ, hg, hct, zero_add, smul_smul, ← Real.exp_add, Complex.coe_smul]
  rw [show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_smul]
  rw [mul_comm (-μ) (Real.exp (-μ * t)), add_comm]


theorem s03_core (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (v0 : Space → Space) (hv0 : SmoothDatum v0) (u0 : H3Vec) (hc : dataMatch v0 u0)
    (h : Velocity) (hh : SlabForce T h) (H w : A1.Path T)
    (hH : A1.GoodPath H) (hw : A1.GoodPath w) (hf : forceMatch h H)
    (hm : Mild ν u0 H w) : ContDiffOn ℝ ∞ (physicalPath w) (slab T) := by
  obtain ⟨hu0, hr0⟩ := data_good_rapid v0 hv0 u0 hc
  set μ : Frequency → ℝ := fun k => ν * (4 * Real.pi^2 * kSq k) with hμdef
  set f : ℕ → Frequency → ℝ → CSpace :=
    fun j k t => projectedCoefficient ((slabTimePartial T)^[j] h) t k with hfdef
  set w0 : Frequency → ℝ → CSpace := fun k t => physicalCoefficient (A1.evalPath w t) k with hw0def
  have hHeq : ∀ t ∈ Icc (0:ℝ) T, ∀ k, physicalCoefficient (A1.evalPath H t) k = f 0 k t := by
    intro t ht k
    rw [evalPath_mem H t ht]
    exact hf ⟨t, ht⟩ k
  have hHr : ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) T, ∀ k,
      lambda k ^ m * ‖physicalCoefficient (A1.evalPath H t) k‖ ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := force_tower_bound T hT h hh 0 m
    exact ⟨C, fun t ht k => by rw [hHeq t ht k]; exact hC t ht k⟩
  have hwb := stepF_mild_rapid ν T hν hT u0 hu0 hr0 H w hH hw hHr hm
  choose A hA using hwb
  have hR : ∀ t ∈ Icc (0:ℝ) T, RapidSeq (fun p => physicalCoefficient (A1.evalPath w t) p) A :=
    fun t ht n p => hA n t ht p
  have hwd : ∀ k, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (w0 k) (recD μ f w0 1 k t) (Icc 0 T) t := by
    intro k t ht
    have h1 := mode_ode ν T hν hT u0 hu0 H w hH hw hm A hR k t ht
    convert h1 using 1
    rw [recD_succ, recD_zero, hHeq t ht k]
    have hL : lerayMode k (f 0 k t) = f 0 k t := by
      simp only [hfdef, Function.iterate_zero, id]
      unfold projectedCoefficient
      exact lerayMode_idempotent k _
    rw [hL]
    rw [add_sub_assoc, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.choose_self, one_smul, recD_zero]
    rfl
  have hDst := recD_stower T hT μ ν (fun k => by have := kSq_nonneg k; positivity)
    (fun k => mul_le_mul_of_nonneg_left (fourierSq_le_lambda_sq k) hν.le) f w0
    (fun j k t ht => force_tower_deriv T hT h hh j k t ht)
    (fun j n => force_tower_bound T hT h hh j n)
    (fun n => ⟨A n, fun t ht k => hA n t ht k⟩) hwd
  exact (realifyCLM.contDiff.comp_contDiffOn (sfseries_contDiffOn T hT hDst)).congr
    (fun z _ => physicalPath_fseries w μ f z)

end JustCheckin.A3
