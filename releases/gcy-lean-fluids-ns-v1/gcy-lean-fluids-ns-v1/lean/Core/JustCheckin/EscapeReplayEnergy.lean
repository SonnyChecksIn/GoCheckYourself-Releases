                                             
                                                   
                                                                         
import JustCheckin.EscapeReplayTransport
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace JustCheckin.A3
open JustCheckin


theorem corrector_props (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    GlobalForce (corrector ν f) ∧ (∀ z ∈ domain, Statement.divergence (corrector ν f) z = 0) ∧
      (∀ r : ℕ, ∀ t ∈ times, hnorm r (corrector ν f) t ≤ hnorm r (responseA ν f) t) := by
  obtain ⟨_, hF0, _, _, _⟩ := clay_force_core f hf
  set W := Statement.escapeSpeed ν f with hWdef
  have hW1 : 1 ≤ W := escapeSpeed_ge_one ν hν f hF0
  have hW0 : 0 < W := by linarith
  set DA := stepE_DA W f with hDAdef
  have hDA : Tower DA := stepE_DA_tower W hW0 f hf
  have hA : ∀ z ∈ domain, responseA ν f z = realifyCLM (fseries DA z) :=
    stepE_responseA_series ν hν f hf
  have hAc : ∀ t ∈ times, ∀ k j, DA 0 (-k) t j = star (DA 0 k t j) :=
    fun t ht => stepE_DA_conj W f hf t ht
  set Dc := stepE_lerT DA with hDcdef
  have hDc : Tower Dc := stepE_lerT_tower hDA
  have hcc : ∀ t ∈ times, ∀ k j, Dc 0 (-k) t j = star (Dc 0 k t j) :=
    fun t ht k j => stepE_leray_conj k _ _ (fun i => hAc t ht k i) j
  set c := corrector ν f with hcdef
  have hc : ∀ z ∈ domain, c z = realifyCLM (fseries Dc z) := by
    intro z hz
    rw [hcdef]
    unfold corrector projectField
    rw [realify_eq]
    congr 1
    unfold fseries
    congr 1; funext k
    unfold projectedCoefficient
    rw [stepE_series_coeff hDA hA z.2 hz.2 (hAc z.2 hz.2) k]
    rfl
  have hcs : Smooth c := stepE_series_smooth hDc hc
  have hcp : Statement.Periodic c := stepE_series_periodic hc
  have hcm : ∀ t ∈ times, spatialMean c t = 0 := by
    intro t ht
    rw [stepE_series_mean hDc hc t ht]
    show realifyCLM (lerayMode 0 (DA 0 0 t)) = 0
    rw [hDAdef, stepE_DA_zero]
    simp [forceTower, pmode]
  refine ⟨⟨hcs, hcp, hcm⟩, stepE_divergence_series hDc hc (fun t _ k => stepE_kj_leray k _), ?_⟩
  intro r t ht
  rw [stepE_series_hnorm hDc hc t ht (hcc t ht), stepE_series_hnorm hDA hA t ht (hAc t ht)]
  apply Real.sqrt_le_sqrt
  have hle : ∀ k, lambda k ^ (2*r) * ‖Dc 0 k t‖^2 ≤ lambda k ^ (2*r) * ‖DA 0 k t‖^2 := fun k =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (lerayLinear_norm_le k _) 2)
      (pow_nonneg (lambda_pos k).le _)
  exact (stepE_tower_summable hDc t ht r).tsum_le_tsum hle (stepE_tower_summable hDA t ht r)


theorem partial_slice (j : Fin 3) (G : Velocity) (hG : ContDiffOn ℝ ∞ G domain) (t : ℝ) (ht : t ∈ times)
    (x : Space) : Statement.«partial» j G (x,t) = sD (fun y => G (y,t)) j x := by
  unfold Statement.«partial» Statement.derivative sD
  rw [domain_slice_fderiv G (hG.differentiableOn (by simp)) t ht]; rfl

theorem laplacian_slice (G : Velocity) (hG : ContDiffOn ℝ ∞ G domain) (t : ℝ) (ht : t ∈ times)
    (x : Space) : Statement.laplacian G (x,t) = ∑ j : Fin 3, sD (sD (fun y => G (y,t)) j) j x := by
  unfold Statement.laplacian
  apply Finset.sum_congr rfl; intro j _
  rw [partial_slice j _ (partial_smooth j G hG) t ht]
  have e : (fun y => Statement.«partial» j G (y, t)) = sD (fun y => G (y,t)) j :=
    funext fun y => partial_slice j G hG t ht y
  rw [e]

theorem advection_slice (a b : Velocity) (hb : ContDiffOn ℝ ∞ b domain) (t : ℝ) (ht : t ∈ times)
    (x : Space) : advection a b (x,t) = sAdv (fun y => a (y,t)) (fun y => b (y,t)) x := by
  unfold advection Statement.derivative sAdv
  rw [domain_slice_fderiv b (hb.differentiableOn (by simp)) t ht]

theorem sAdv_add_left (a a' b : Space → Space) (x : Space) :
    sAdv (fun y => a y + a' y) b x = sAdv a b x + sAdv a' b x := by
  unfold sAdv; simp

theorem sAdv_add_right (a b b' : Space → Space) (hb : ContDiff ℝ ∞ b) (hb' : ContDiff ℝ ∞ b')
    (x : Space) : sAdv a (fun y => b y + b' y) x = sAdv a b x + sAdv a b' x := by
  unfold sAdv
  rw [fderiv_fun_add ((hb.differentiable (by simp)) x) ((hb'.differentiable (by simp)) x)]
  rfl

theorem sAdv_periodic (a b : Space → Space) (hb : ContDiff ℝ ∞ b)
    (hpa : ∀ x j, a (x + EuclideanSpace.single j 1) = a x)
    (hpb : ∀ x j, b (x + EuclideanSpace.single j 1) = b x) :
    ∀ x j, sAdv a b (x + EuclideanSpace.single j 1) = sAdv a b x := by
  intro x j
  have hq : (fun y => b (y + EuclideanSpace.single j 1)) = b := funext fun y => hpb y j
  have ht := ((hb.differentiable (by simp)) (x + EuclideanSpace.single j 1)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (EuclideanSpace.single j 1))
  change HasFDerivAt (fun y => b (y + EuclideanSpace.single j 1)) _ x at ht
  rw [hq] at ht
  unfold sAdv
  rw [hpa x j, ht.fderiv]; simp


theorem corrector_zero (ν : ℝ) (f : Velocity) (x : Space) : corrector ν f (x,0) = 0 := by
  have hA : (fun y => responseA ν f (y,(0:ℝ))) = fun _ => 0 := by
    funext y; unfold responseA; simp [chi_zero_of 0 (by norm_num)]
  unfold corrector projectField projectedCoefficient
  simp only
  rw [hA]
  have h0 : ∀ k, Statement.fourierCoefficient (fun _ : Space => (0:Space)) k = 0 := by
    intro k
    have : (fun _ : Space => (0:Space)) = 0 := rfl
    simp only [Statement.fourierCoefficient, Statement.complexify]
    have hz : (WithLp.toLp 2 fun _ : Fin 3 => (0:ℂ)) = (0 : CSpace) := rfl
    simp [hz]
  simp [h0, realify]
  rfl

theorem corrector_coef (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f)
    (t : ℝ) (ht : t ∈ times) (k : Frequency) :
    Statement.fourierCoefficient (fun x => corrector ν f (x,t)) k =
      lerayMode k (Statement.fourierCoefficient (fun x => responseA ν f (x,t)) k) := by
  obtain ⟨hAG, _⟩ := drift_response_core ν hν f hf
  exact (stepE_proj_slice _ t (stepE_slice_smooth _ hAG.smooth t ht)
    (fun x j => hAG.periodic (x,t) ⟨mem_univ _, ht⟩ j)).1 k

theorem corrector_coef_deriv (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f)
    (t : ℝ) (ht : t ∈ times) (k : Frequency) :
    HasDerivWithinAt (fun s => Statement.fourierCoefficient (fun x => corrector ν f (x,s)) k)
      (lerayMode k (Statement.fourierCoefficient (fun x => movedForce f (chosenDrift ν f) (x,t)) k -
        Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k)) times t := by
  obtain ⟨hAG, hBG, hid, _⟩ := drift_response_core ν hν f hf
  have hd := coef_hasDerivWithinAt _ hAG.smooth k t ht
  have hL := ((lerayMode k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hsplit : Statement.fourierCoefficient (fun x => Statement.timePartial (responseA ν f) (x,t)) k =
      Statement.fourierCoefficient (fun x => movedForce f (chosenDrift ν f) (x,t)) k -
        Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k := by
    have e : (fun x => Statement.timePartial (responseA ν f) (x,t)) =
        fun x => movedForce f (chosenDrift ν f) (x,t) + -(responseB ν f (x,t)) := by
      funext x; rw [hid (x,t) ⟨mem_univ _, ht⟩]; abel
    have hBc : Continuous fun x => responseB ν f (x,t) := (stepE_slice_smooth _ hBG.smooth t ht).continuous
    have hTc : Continuous fun x => Statement.timePartial (responseA ν f) (x,t) :=
      (stepE_slice_smooth _ (timePartial_smooth _ hAG.smooth) t ht).continuous
    have hMc : Continuous fun x => movedForce f (chosenDrift ν f) (x,t) := by
      have := hTc.add hBc
      refine this.congr (fun x => ?_)
      show Statement.timePartial (responseA ν f) (x,t) + responseB ν f (x,t) = _
      rw [hid (x,t) ⟨mem_univ _, ht⟩]
    rw [e]
    have := fourier_add (fun x => movedForce f (chosenDrift ν f) (x,t)) (fun x => -(responseB ν f (x,t))) hMc hBc.neg k
    rw [this, sub_eq_add_neg]
    rw [fourier_neg (fun x => responseB ν f (x,t)) k]
  rw [hsplit] at hL
  refine hL.congr (fun s hs => corrector_coef ν hν f hf s hs k) (corrector_coef ν hν f hf t ht k)


theorem mode_identity (k : Frequency) (ν : ℝ) (Z Ch N1 N2 N3 Ncc G H B : CSpace)
    (hZ : ∑ j : Fin 3, (k j : ℂ) * Z j = 0) (hG : inner ℂ Z G = 0) :
    (inner ℂ Z ((-((N1 + N2) + (N3 + Ncc))) + (((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) • (Z + Ch) - G + H -
        lerayMode k (H - B))).re =
      -(ν * (4 * Real.pi^2 * kSq k)) * ‖Z‖^2 +
        (inner ℂ Z ((((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) • Ch + lerayMode k B - lerayMode k Ncc)).re -
        (inner ℂ Z N1).re - (inner ℂ Z N2).re - (inner ℂ Z N3).re := by
  have hL : ∀ v, inner ℂ Z (lerayMode k v) = inner ℂ Z v := fun v => leray_inner k Z v hZ
  simp only [map_sub, inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right, hL, hG,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
  have e : ∀ x : ℝ, ((x : ℂ) ^ 2).re = x^2 := by intro x; rw [← Complex.ofReal_pow, Complex.ofReal_re]
  erw [e]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring


                                 

theorem fourier_zero_fun (k : Frequency) :
    Statement.fourierCoefficient (fun _ : Space => (0:Space)) k = 0 := by
  have := fourier_smul (fun _ : Space => (0:Space)) 0 k
  simpa using this

theorem fourier_sub (F G : Space → Space) (hF : Continuous F) (hG : Continuous G) (k : Frequency) :
    Statement.fourierCoefficient (fun x => F x - G x) k =
      Statement.fourierCoefficient F k - Statement.fourierCoefficient G k := by
  have e : (fun x => F x - G x) = fun x => F x + (fun y => -G y) x := by funext x; simp [sub_eq_add_neg]
  rw [e, fourier_add F (fun y => -G y) hF hG.neg k, fourier_neg G k, sub_eq_add_neg]

theorem cubeIntegral_sub (F G : Space → Space) (hF : Continuous F) (hG : Continuous G) :
    Statement.cubeIntegral (fun x => F x - G x) = Statement.cubeIntegral F - Statement.cubeIntegral G := by
  unfold Statement.cubeIntegral
  exact integral_sub (hF.comp coordinates.symm.continuous).integrableOn_Icc
    (hG.comp coordinates.symm.continuous).integrableOn_Icc

theorem one_le_kSq (k : Frequency) (hk : k ≠ 0) : 1 ≤ kSq k := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  have h1 : (1:ℝ) ≤ (k j : ℝ)^2 := by
    have : (1:ℤ) ≤ (k j)^2 := by nlinarith [Int.one_le_abs hj, sq_abs (k j)]
    exact_mod_cast this
  unfold kSq
  exact h1.trans (Finset.single_le_sum (f := fun i => (k i : ℝ)^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j))

theorem fourierSq_le_lambda_sq (k : Frequency) : 4 * Real.pi^2 * kSq k ≤ lambda k ^ 2 := by
  have := kSq_le_lambda_sq k
  rw [le_div_iff₀ (by positivity)] at this
  linarith

                                                     
theorem slice_energy_coef (a b : Space → Space) (ha : ContDiff ℝ ∞ a) (hpa : stepD_Per a)
    (hma : Statement.cubeIntegral a = 0) (hb : ContDiff ℝ ∞ b) (hpb : stepD_Per b)
    (hmb : Statement.cubeIntegral b = 0)
    (hdiv : ∀ x, ∑ j : Fin 3, (fderiv ℝ a x (EuclideanSpace.single j 1)) j = 0) :
    |∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient b k)
        (Statement.fourierCoefficient (sAdv a b) k)).re| ≤
      12 * Statement.sobolevNorm 3 a * (Statement.sobolevNorm 3 b)^2 := by
  have h := stepD_slice_energy a b ha hpa hma hb hpb hmb hdiv
  have hA := stepD_adv_smooth a b ha hb
  have hpA := stepD_adv_periodic a b hpa hpb
  obtain ⟨hJA, hpJA⟩ := stepD_J3_smooth _ hA hpA
  obtain ⟨hJb, hpJb⟩ := stepD_J3_smooth _ hb hpb
  rw [cube_inner_parseval _ _ hJA hJb hpJA hpJb] at h
  convert h using 3
  funext k
  rw [stepD_J3_coef _ hA hpA, stepD_J3_coef _ hb hpb, inner_smul_left, inner_smul_right,
    ← inner_conj_symm (Statement.fourierCoefficient b k)]
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, zero_mul, sub_zero, mul_zero]
  change _ = lambda k ^ 3 * (lambda k ^ 3 * _)
  rw [← mul_assoc, ← pow_add]
  rfl


                                                                             
theorem responseForce_slice (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f)
    (t : ℝ) (ht : t ∈ times) :
    (∀ k, Statement.fourierCoefficient (fun x => responseForce ν f (x,t)) k =
      (((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) •
          Statement.fourierCoefficient (fun x => corrector ν f (x,t)) k +
        lerayMode k (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k) -
        lerayMode k (Statement.fourierCoefficient
          (sAdv (fun x => corrector ν f (x,t)) (fun x => corrector ν f (x,t))) k)) ∧
    Summable (fun k => lambda k ^ (2*3) *
      ‖Statement.fourierCoefficient (fun x => responseForce ν f (x,t)) k‖^2) := by
  obtain ⟨hcG, _, _⟩ := corrector_props ν hν f hf
  obtain ⟨_, hBG, _⟩ := drift_response_core ν hν f hf
  set c := corrector ν f with hcdef
  set ct : Space → Space := fun x => c (x,t) with hctdef
  have hmem : ∀ x : Space, (x,t) ∈ domain := fun x => ⟨mem_univ _, ht⟩
  have hcst : ContDiff ℝ ∞ ct := stepE_slice_smooth c hcG.smooth t ht
  have hcpt : ∀ x j, ct (x + EuclideanSpace.single j 1) = ct x := fun x j => hcG.periodic (x,t) (hmem x) j
  set Lf : Space → Space := fun x => ∑ j : Fin 3, sD (sD ct j) j x with hLfdef
  have hLs : ContDiff ℝ ∞ Lf := by
    rw [hLfdef]
    exact ContDiff.sum fun j _ => sD_smooth _ (sD_smooth ct hcst j) j
  have hLp : ∀ x j, Lf (x + EuclideanSpace.single j 1) = Lf x := by
    intro x i
    simp only [hLfdef]
    apply Finset.sum_congr rfl; intro j _
    exact sD_periodic _ (sD_smooth ct hcst j) (sD_periodic ct hcst hcpt j) j x i
  have hBs := stepE_slice_smooth _ hBG.smooth t ht
  have hBp : ∀ x j, responseB ν f (x + EuclideanSpace.single j 1, t) = responseB ν f (x,t) :=
    fun x j => hBG.periodic (x,t) (hmem x) j
  set V := advection c c with hVdef
  have hVsl : (fun x => V (x,t)) = sAdv ct ct :=
    funext fun x => advection_slice c c hcG.smooth t ht x
  have hVs : ContDiff ℝ ∞ (fun x => V (x,t)) := by rw [hVsl]; exact sAdv_smooth _ _ hcst hcst
  have hVp : ∀ x j, V (x + EuclideanSpace.single j 1, t) = V (x,t) := by
    intro x j
    have e := congrFun hVsl
    rw [e, e]
    exact sAdv_periodic ct ct hcst hcpt hcpt x j
  obtain ⟨hPBc, hPBcont⟩ := stepE_proj_slice (responseB ν f) t hBs hBp
  obtain ⟨hPBs, _⟩ := stepE_proj_hnorm (responseB ν f) t hBs hBp 3
  obtain ⟨hPVc, hPVcont⟩ := stepE_proj_slice V t hVs hVp
  obtain ⟨hPVs, _⟩ := stepE_proj_hnorm V t hVs hVp 3
  set PB : Space → Space := fun x => projectField (responseB ν f) (x,t) with hPBdef
  set PV : Space → Space := fun x => projectField V (x,t) with hPVdef
  set F1 : Space → Space := fun x => ν • Lf x with hF1def
  set F3 : Space → Space := fun x => -(PV x) with hF3def
  have hF1c : Continuous F1 := hLs.continuous.const_smul ν
  have hF1s := smooth_sobolev_summable F1 (hLs.const_smul ν)
    (fun x j => by simp only [hF1def]; rw [hLp]) 3
  have hF3coef : ∀ k, Statement.fourierCoefficient F3 k = -Statement.fourierCoefficient PV k :=
    fun k => fourier_neg PV k
  have hF3s : Summable (fun k => lambda k ^ (2*3) * ‖Statement.fourierCoefficient F3 k‖^2) := by
    simp only [hF3coef, norm_neg]; exact hPVs
  have heq : (fun x => responseForce ν f (x,t)) = fun x => (F1 x + PB x) + F3 x := by
    funext x
    simp only [responseForce, hF1def, hPBdef, hF3def, hPVdef, hLfdef]
    rw [laplacian_slice c hcG.smooth t ht x]
    exact sub_eq_add_neg _ _
  have h12 := sobolevNorm_add_le F1 PB hF1c hPBcont 3 hF1s hPBs
  have h123 := sobolevNorm_add_le (fun x => F1 x + PB x) F3 (hF1c.add hPBcont) hPVcont.neg 3 h12.1 hF3s
  refine ⟨fun k => ?_, by rw [heq]; exact h123.1⟩
  have e1 := fourier_add (fun x => F1 x + PB x) F3 (hF1c.add hPBcont) hPVcont.neg k
  have e2 := fourier_add F1 PB hF1c hPBcont k
  have e3 := fourier_smul Lf ν k
  rw [heq, e1, e2, hF3coef, hPBc k, hPVc k, hF1def, e3, hLfdef, lap_coef ct hcst hcpt k, hVsl,
    smul_smul, sub_eq_add_neg]
  congr 3
  push_cast; ring


theorem response_energy_core (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (f : Velocity) (hf : Statement.ForceAdmissible f) (u : Velocity) (π : Pressure)
    (hu : LocalClassical ν T (movedForce f (chosenDrift ν f)) (fun _ => 0) u π) :
    let z : Velocity := fun p => u p - corrector ν f p
    let y : ℝ → ℝ := hnorm 3 z
    ContinuousOn y (Icc (0 : ℝ) T) ∧ y 0 = 0 ∧
      DifferentiableOn ℝ (fun t => (y t)^2) (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Ioo (0 : ℝ) T,
        (1/2 : ℝ) * deriv (fun s => (y s)^2) t + ν * dissipation z t ≤
          12 * (y t)^3 + beta ν f t * (y t)^2 + qForce ν f t * y t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, 4 * Real.pi^2 * (y t)^2 ≤ dissipation z t) := by
  intro z y
  obtain ⟨hcG, hcdiv, _⟩ := corrector_props ν hν f hf
  obtain ⟨hAG, hBG, hid, _⟩ := drift_response_core ν hν f hf
  set c := corrector ν f with hcdef
  have hsub : slab T ⊆ domain := fun p hp => ⟨mem_univ _, hp.2.1⟩
  have hIt : ∀ t ∈ Icc (0:ℝ) T, t ∈ times := fun t ht => ht.1
  have hcs : ContDiffOn ℝ ∞ c (slab T) := (show ContDiffOn ℝ ∞ c domain from hcG.smooth).mono hsub
  have hzs : ContDiffOn ℝ ∞ z (slab T) := hu.velocity_smooth.sub hcs
  have hzp : PeriodicOn T z := by
    intro p hp j
    show u _ - c _ = u p - c p
    rw [hu.velocity_periodic p hp j, hcG.periodic p (hsub hp) j]
  have hE := fun t ht => energy_hasDerivWithinAt T hT z hzs hzp t ht
  have hy0 : ∀ t, 0 ≤ y t := fun t => Real.sqrt_nonneg _
  have hdiff : DifferentiableOn ℝ (fun t => (y t)^2) (Icc 0 T) :=
    fun t ht => (hE t ht).differentiableWithinAt
                
  have hus : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => u (x,t)) :=
    fun t ht => slab_slice_smooth T u hu.velocity_smooth t ht
  have hup : ∀ t ∈ Icc (0:ℝ) T, ∀ x j, u (x + EuclideanSpace.single j 1, t) = u (x,t) :=
    fun t ht x j => hu.velocity_periodic (x,t) ⟨mem_univ _, ht⟩ j
  have hcst : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (x,t)) :=
    fun t ht => stepE_slice_smooth c hcG.smooth t (hIt t ht)
  have hcpt : ∀ t ∈ Icc (0:ℝ) T, ∀ x j, c (x + EuclideanSpace.single j 1, t) = c (x,t) :=
    fun t ht x j => hcG.periodic (x,t) ⟨mem_univ _, hIt t ht⟩ j
  have hzst : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => z (x,t)) :=
    fun t ht => (hus t ht).sub (hcst t ht)
  have hzpt : ∀ t ∈ Icc (0:ℝ) T, ∀ x j, z (x + EuclideanSpace.single j 1, t) = z (x,t) :=
    fun t ht x j => hzp (x,t) ⟨mem_univ _, ht⟩ j
  have hzc : ∀ t ∈ Icc (0:ℝ) T, ∀ k, Statement.fourierCoefficient (fun x => z (x,t)) k =
      Statement.fourierCoefficient (fun x => u (x,t)) k - Statement.fourierCoefficient (fun x => c (x,t)) k :=
    fun t ht k => fourier_sub _ _ (hus t ht).continuous (hcst t ht).continuous k
  have hudiv : ∀ t ∈ Icc (0:ℝ) T, ∀ k, ∑ j : Fin 3, (k j : ℂ) *
      Statement.fourierCoefficient (fun x => u (x,t)) k j = 0 := by
    intro t ht k
    apply divfree_coef _ (hus t ht) (hup t ht)
    intro x
    have h := hu.incompressible (x,t) ⟨mem_univ _, ht⟩
    unfold slabDivergence at h
    rw [← h]
    apply Finset.sum_congr rfl; intro j _
    rw [slabPartial_slice T j u hu.velocity_smooth t ht x]; rfl
  have hcdivk : ∀ t ∈ Icc (0:ℝ) T, ∀ k, ∑ j : Fin 3, (k j : ℂ) *
      Statement.fourierCoefficient (fun x => c (x,t)) k j = 0 := by
    intro t ht k
    apply divfree_coef _ (hcst t ht) (hcpt t ht)
    intro x
    have h := hcdiv (x,t) ⟨mem_univ _, hIt t ht⟩
    unfold Statement.divergence at h
    rw [← h]
    apply Finset.sum_congr rfl; intro j _
    rw [partial_slice j c hcG.smooth t (hIt t ht) x]
  have hzdiv : ∀ t ∈ Icc (0:ℝ) T, ∀ k, ∑ j : Fin 3, (k j : ℂ) *
      Statement.fourierCoefficient (fun x => z (x,t)) k j = 0 := by
    intro t ht k
    rw [hzc t ht k]
    simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, hudiv t ht k, hcdivk t ht k, sub_zero]
  have humean : ∀ t ∈ Icc (0:ℝ) T, Statement.cubeIntegral (fun x => u (x,t)) = 0 :=
    fun t ht => hu.mean_velocity t ht
  have hcmean : ∀ t ∈ Icc (0:ℝ) T, Statement.cubeIntegral (fun x => c (x,t)) = 0 :=
    fun t ht => hcG.mean_zero t (hIt t ht)
  have hzmean : ∀ t ∈ Icc (0:ℝ) T, Statement.cubeIntegral (fun x => z (x,t)) = 0 := by
    intro t ht
    rw [show (fun x => z (x,t)) = fun x => u (x,t) - c (x,t) from rfl,
      cubeIntegral_sub _ _ (hus t ht).continuous (hcst t ht).continuous, humean t ht, hcmean t ht, sub_zero]
  have hz0 : ∀ t ∈ Icc (0:ℝ) T, Statement.fourierCoefficient (fun x => z (x,t)) 0 = 0 :=
    fun t ht => stepD_coef_zero _ (hzst t ht).continuous (hzmean t ht)
  have hS : ∀ t ∈ Icc (0:ℝ) T, ∀ r : ℕ,
      Summable (fun k => lambda k ^ (2*r) * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2) :=
    fun t ht r => smooth_sobolev_summable _ (hzst t ht) (hzpt t ht) r
  have hy2 : ∀ t, (y t)^2 =
      ∑' k, lambda k ^ (2*3) * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2 := by
    intro t
    show (Real.sqrt _)^2 = _
    exact Real.sq_sqrt (tsum_nonneg fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _))
  have hdS : ∀ t ∈ Icc (0:ℝ) T, Summable (fun k => 4 * Real.pi^2 * kSq k * lambda k^6 *
      ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2) := by
    intro t ht
    refine (hS t ht 4).of_nonneg_of_le (fun k => by have := kSq_nonneg k; positivity) (fun k => ?_)
    have h1 := fourierSq_le_lambda_sq k
    have hl := (lambda_pos k).le
    calc 4 * Real.pi^2 * kSq k * lambda k^6 * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2
        ≤ lambda k ^ 2 * lambda k^6 * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2 := by
          gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, hdiff, ?_, ?_⟩
  ·              
    refine (hdiff.continuousOn.sqrt).congr (fun t _ => ?_)
    exact (Real.sqrt_sq (hy0 t)).symm
  ·                         
    have e : (fun x => z (x,0)) = fun _ => (0:Space) := by
      funext x
      show u (x,0) - c (x,0) = 0
      rw [hu.initial_trace, hcdef, corrector_zero, sub_zero]
    show Statement.sobolevNorm 3 (fun x => z (x,0)) = 0
    rw [e]
    unfold Statement.sobolevNorm Statement.sobolevSquare
    simp [fourier_zero_fun]
  ·                                        
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self ht
    have hnhds : Icc (0:ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hzt := hzst t ht'
    have hct := hcst t ht'
    have hzpt' := hzpt t ht'
    have hcpt' := hcpt t ht'
                                         
    have hudivx : ∀ x, ∑ j : Fin 3, (fderiv ℝ (fun y => u (y,t)) x (EuclideanSpace.single j 1)) j = 0 := by
      intro x
      have h := hu.incompressible (x,t) ⟨mem_univ _, ht'⟩
      unfold slabDivergence at h
      rw [← h]
      apply Finset.sum_congr rfl; intro j _
      rw [slabPartial_slice T j u hu.velocity_smooth t ht' x]
    have hcdivx : ∀ x, ∑ j : Fin 3, (fderiv ℝ (fun y => c (y,t)) x (EuclideanSpace.single j 1)) j = 0 := by
      intro x
      have h := hcdiv (x,t) ⟨mem_univ _, hIt t ht'⟩
      unfold Statement.divergence at h
      rw [← h]
      apply Finset.sum_congr rfl; intro j _
      rw [partial_slice j c hcG.smooth t (hIt t ht') x]; rfl
    have hzdivx : ∀ x, ∑ j : Fin 3, (fderiv ℝ (fun y => z (y,t)) x (EuclideanSpace.single j 1)) j = 0 := by
      intro x
      have e : fderiv ℝ (fun y => z (y,t)) x =
          fderiv ℝ (fun y => u (y,t)) x - fderiv ℝ (fun y => c (y,t)) x :=
        fderiv_fun_sub ((hus t ht').differentiable (by simp) x) (hct.differentiable (by simp) x)
      rw [e]
      simp only [ContinuousLinearMap.sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib, hudivx x,
        hcdivx x, sub_zero]
                               
    have hh : ContDiffOn ℝ ∞ (movedForce f (chosenDrift ν f)) domain :=
      ((timePartial_smooth _ hAG.smooth).add hBG.smooth).congr (fun p hp => hid p hp)
    have hZ' : ∀ k, Statement.fourierCoefficient (fun x => slabTimePartial T z (x,t)) k =
        Statement.fourierCoefficient (fun x => slabTimePartial T u (x,t)) k -
          lerayMode k (Statement.fourierCoefficient (fun x => movedForce f (chosenDrift ν f) (x,t)) k -
            Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k) := by
      intro k
      have h1 := slab_coef_hasDerivWithinAt T hT z hzs k t ht'
      have h2 := slab_coef_hasDerivWithinAt T hT u hu.velocity_smooth k t ht'
      have h3 := (corrector_coef_deriv ν hν f hf t (hIt t ht') k).mono (fun s hs => hIt s hs)
      have h4 := (h2.sub h3).congr (fun s hs => hzc s hs k) (hzc t ht' k)
      exact (h1.hasDerivAt hnhds).unique (h4.hasDerivAt hnhds)
    have hUe : (fun y => u (y,t)) = fun y => z (y,t) + c (y,t) :=
      funext fun y => (sub_add_cancel _ _).symm
    have hAdv : sAdv (fun y => u (y,t)) (fun y => u (y,t)) = fun x =>
        (sAdv (fun y => z (y,t)) (fun y => z (y,t)) x + sAdv (fun y => z (y,t)) (fun y => c (y,t)) x) +
        (sAdv (fun y => c (y,t)) (fun y => z (y,t)) x + sAdv (fun y => c (y,t)) (fun y => c (y,t)) x) := by
      funext x
      simp only [sAdv]
      rw [hUe, fderiv_fun_add (hzt.differentiable (by simp) x) (hct.differentiable (by simp) x)]
      simp only [ContinuousLinearMap.add_apply]
      rw [show u (x,t) = z (x,t) + c (x,t) from (sub_add_cancel _ _).symm, map_add, map_add]
      abel
    have hsm : ∀ a b : Space → Space, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → Continuous (sAdv a b) :=
      fun a b ha hb => (sAdv_smooth a b ha hb).continuous
    have hAdvC : ∀ k, Statement.fourierCoefficient (sAdv (fun y => u (y,t)) (fun y => u (y,t))) k =
        (Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => z (y,t))) k +
          Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => c (y,t))) k) +
        (Statement.fourierCoefficient (sAdv (fun y => c (y,t)) (fun y => z (y,t))) k +
          Statement.fourierCoefficient (sAdv (fun y => c (y,t)) (fun y => c (y,t))) k) := by
      intro k
      have e1 := fourier_add (fun x => sAdv (fun y => z (y,t)) (fun y => z (y,t)) x +
          sAdv (fun y => z (y,t)) (fun y => c (y,t)) x)
        (fun x => sAdv (fun y => c (y,t)) (fun y => z (y,t)) x + sAdv (fun y => c (y,t)) (fun y => c (y,t)) x)
        ((hsm _ _ hzt hzt).add (hsm _ _ hzt hct)) ((hsm _ _ hct hzt).add (hsm _ _ hct hct)) k
      have e2 := fourier_add _ _ (hsm _ _ hzt hzt) (hsm _ _ hzt hct) k
      have e3 := fourier_add _ _ (hsm _ _ hct hzt) (hsm _ _ hct hct) k
      try simp only at e1
      try simp only at e2
      try simp only at e3
      rw [hAdv, e1, e2, e3]
    have hUC : ∀ k, Statement.fourierCoefficient (fun y => u (y,t)) k =
        Statement.fourierCoefficient (fun y => z (y,t)) k + Statement.fourierCoefficient (fun y => c (y,t)) k := by
      intro k; rw [hUe, fourier_add _ _ hzt.continuous hct.continuous k]
    obtain ⟨hRc, hRs⟩ := responseForce_slice ν hν f hf t (hIt t ht')
    have hPs := slab_slice_smooth T π hu.pressure_smooth t ht'
    have hPp : ∀ x j, π (x + EuclideanSpace.single j 1, t) = π (x,t) :=
      fun x j => hu.pressure_periodic (x,t) ⟨mem_univ _, ht'⟩ j
    have hmode : ∀ k, (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
        (Statement.fourierCoefficient (fun x => slabTimePartial T z (x,t)) k)).re =
        -(ν * (4 * Real.pi^2 * kSq k)) * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2 +
          (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
            (Statement.fourierCoefficient (fun x => responseForce ν f (x,t)) k)).re -
          (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
            (Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => z (y,t))) k)).re -
          (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
            (Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => c (y,t))) k)).re -
          (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
            (Statement.fourierCoefficient (sAdv (fun y => c (y,t)) (fun y => z (y,t))) k)).re := by
      intro k
      rw [hZ' k, u_mode_eq ν T hT _ _ u π hu (hh.mono hsub) t ht' k, hAdvC k, hUC k, hRc k]
      exact mode_identity k ν _ _ _ _ _ _ _ _ _ (hzdiv t ht' k)
        (sGrad_coef_orth _ hPs hPp k _ (hzdiv t ht' k))
                                                      
    have e6 : ∀ k : Frequency, lambda k ^ (2*3) = lambda k ^ 6 := fun k => by norm_num
    have hw : ∀ k : Frequency, 0 ≤ lambda k ^ 6 := fun k => pow_nonneg (lambda_pos k).le _
    have s6 : ∀ g : Space → Space, ContDiff ℝ ∞ g → (∀ x j, g (x + EuclideanSpace.single j 1) = g x) →
        Summable (fun k => lambda k ^ 6 * ‖Statement.fourierCoefficient g k‖^2) := fun g hg hp =>
      (smooth_sobolev_summable g hg hp 3).congr (fun k => by rw [e6])
    have n6 : ∀ g : Space → Space, Statement.sobolevNorm 3 g =
        Real.sqrt (∑' k, lambda k ^ 6 * ‖Statement.fourierCoefficient g k‖^2) := fun g => by
      unfold Statement.sobolevNorm Statement.sobolevSquare
      congr 1
    have SZ := s6 _ hzt hzpt'
    have SR : Summable (fun k => lambda k ^ 6 *
        ‖Statement.fourierCoefficient (fun x => responseForce ν f (x,t)) k‖^2) :=
      hRs.congr (fun k => by rw [e6])
    have SN1 := s6 _ (sAdv_smooth _ _ hzt hzt) (sAdv_periodic _ _ hzt hzpt' hzpt')
    have SN2 := s6 _ (sAdv_smooth _ _ hzt hct) (sAdv_periodic _ _ hct hzpt' hcpt')
    have SN3 := s6 _ (sAdv_smooth _ _ hct hzt) (sAdv_periodic _ _ hzt hcpt' hzpt')
    obtain ⟨cR, bR⟩ := weighted_cs _ hw _ _ SZ SR
    obtain ⟨c1, _⟩ := weighted_cs _ hw _ _ SZ SN1
    obtain ⟨c2, b2⟩ := weighted_cs _ hw _ _ SZ SN2
    obtain ⟨c3, _⟩ := weighted_cs _ hw _ _ SZ SN3
                                                    
    have hder := ((hE t ht').hasDerivAt hnhds).deriv
    have hsum := (((((hdS t ht').hasSum.mul_left (-ν)).add cR.hasSum).sub c1.hasSum).sub c2.hasSum).sub
      c3.hasSum |>.mul_left 2
    have hD : deriv (fun s => (y s)^2) t = 2 * ((-ν * dissipation z t +
        ∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (fun x => responseForce ν f (x,t)) k)).re -
        ∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => z (y,t))) k)).re) -
        ∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => c (y,t))) k)).re -
        ∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (sAdv (fun y => c (y,t)) (fun y => z (y,t))) k)).re) := by
      show deriv (fun s => (hnorm 3 z s)^2) t = _
      rw [hder]
      refine HasSum.tsum_eq ?_
      convert hsum using 1
      all_goals first | rfl | (funext k; rw [hmode k]; ring)
                                                       
    have hyt : y t = Statement.sobolevNorm 3 (fun x => z (x,t)) := rfl
    have hqt : qForce ν f t = Statement.sobolevNorm 3 (fun x => responseForce ν f (x,t)) := rfl
    have hbt : beta ν f t = 20 * Statement.sobolevNorm 4 (fun x => c (x,t)) := rfl
    have hy := hy0 t
    have hc4 : 0 ≤ Statement.sobolevNorm 4 (fun x => c (x,t)) := Real.sqrt_nonneg _
    have hc34 : Statement.sobolevNorm 3 (fun x => c (x,t)) ≤ Statement.sobolevNorm 4 (fun x => c (x,t)) :=
      sobolevNorm_mono _ 3 4 (by norm_num) (smooth_sobolev_summable _ hct hcpt' 4)
    have B1 := slice_energy_coef _ _ hzt hzpt' (hzmean t ht') hzt hzpt' (hzmean t ht') hzdivx
    have B3 := slice_energy_coef _ _ hct hcpt' (hcmean t ht') hzt hzpt' (hzmean t ht') hcdivx
    have T2 : Statement.sobolevNorm 3 (sAdv (fun y => z (y,t)) (fun y => c (y,t))) ≤
        8 * Statement.sobolevNorm 3 (fun x => z (x,t)) * Statement.sobolevNorm 4 (fun x => c (x,t)) :=
      stepD_slice_transport _ _ hzt hzpt' (hzmean t ht') hct hcpt' (hcmean t ht')
    rw [← n6, ← n6] at bR
    rw [← n6, ← n6] at b2
    rw [← hyt] at B1 B3 T2 bR b2
    rw [← hqt] at bR
    have b2' : |∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => c (y,t))) k)).re| ≤
        8 * Statement.sobolevNorm 4 (fun x => c (x,t)) * (y t)^2 := by
      refine b2.trans ?_
      calc y t * Statement.sobolevNorm 3 (sAdv (fun y => z (y,t)) (fun y => c (y,t)))
          ≤ y t * (8 * y t * Statement.sobolevNorm 4 (fun x => c (x,t))) := mul_le_mul_of_nonneg_left T2 hy
        _ = _ := by ring
    have B3' : 12 * Statement.sobolevNorm 3 (fun x => c (x,t)) * (y t)^2 ≤
        12 * Statement.sobolevNorm 4 (fun x => c (x,t)) * (y t)^2 := by gcongr
    have B1' : 12 * y t * (y t)^2 = 12 * (y t)^3 := by ring
    rw [hD, hbt]
    have hRq : y t * qForce ν f t = qForce ν f t * y t := mul_comm _ _
    have a1 := le_abs_self (∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (fun x => responseForce ν f (x,t)) k)).re)
    have a2 := neg_abs_le (∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => z (y,t))) k)).re)
    have a3 := neg_abs_le (∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (sAdv (fun y => z (y,t)) (fun y => c (y,t))) k)).re)
    have a4 := neg_abs_le (∑' k, lambda k ^ 6 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
          (Statement.fourierCoefficient (sAdv (fun y => c (y,t)) (fun y => z (y,t))) k)).re)
    nlinarith [bR, B1, B3, b2', B3', B1', hRq, a1, a2, a3, a4]
  ·                
    intro t ht
    rw [hy2 t]
    show _ ≤ ∑' k, 4 * Real.pi^2 * kSq k * lambda k^6 * _
    rw [← tsum_mul_left]
    refine ((hS t ht 3).mul_left _).tsum_le_tsum (fun k => ?_) (hdS t ht)
    by_cases hk : k = 0
    · subst hk; simp [hz0 t ht]
    · have h1 := one_le_kSq k hk
      have hn : 0 ≤ lambda k ^ 6 * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2 :=
        mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _)
      have : 4 * Real.pi^2 * (lambda k ^ (2*3) * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2) =
          4 * Real.pi^2 * 1 * (lambda k ^ 6 * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2) := by
        ring
      rw [this]
      calc 4 * Real.pi^2 * 1 * (lambda k ^ 6 * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2)
          ≤ 4 * Real.pi^2 * kSq k * (lambda k ^ 6 * ‖Statement.fourierCoefficient (fun x => z (x,t)) k‖^2) := by
            gcongr
        _ = _ := by ring


                                                           

theorem inv_lambda4_summable : Summable (fun k : Frequency => 1 / lambda k ^ 4) := by
  refine (stepD_w4_summable.add ((hasSum_ite_eq (0:Frequency) (1:ℝ)).summable)).of_nonneg_of_le
    (fun k => by have := lambda_pos k; positivity) (fun k => ?_)
  unfold stepD_w4
  by_cases hk : k = 0
  · subst hk
    have h1 := one_le_lambda' (0:Frequency)
    simp only [if_true]
    have : 1 / lambda 0 ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ h1
    linarith
  · simp [hk]

theorem sob_continuousOn (r : ℕ) (s : Set ℝ) (a : Frequency → ℝ → CSpace)
    (hc : ∀ k, ContinuousOn (a k) s) (B : ℝ)
    (hb : ∀ t ∈ s, ∀ k, lambda k ^ (2*(r+2)) * ‖a k t‖ ≤ B) :
    ContinuousOn (fun t => Real.sqrt (∑' k, lambda k ^ (2*r) * ‖a k t‖^2)) s := by
  apply ContinuousOn.sqrt
  refine continuousOn_tsum (fun k => continuousOn_const.mul ((hc k).norm.pow 2))
    (inv_lambda4_summable.mul_left (B^2)) (fun k t ht => ?_)
  have hl := (lambda_pos k)
  have h1 := one_le_lambda' k
  have hn := norm_nonneg (a k t)
  have hbk := hb t ht k
  have hA : 0 ≤ lambda k ^ (2*r) * ‖a k t‖^2 := by positivity
  rw [Real.norm_of_nonneg hA]
  have hP : 1 ≤ lambda k ^ (2*r+4) := one_le_pow₀ h1
  have hsq : (lambda k ^ (2*(r+2)) * ‖a k t‖)^2 ≤ B^2 :=
    pow_le_pow_left₀ (by positivity) hbk 2
  have e : (lambda k ^ (2*(r+2)) * ‖a k t‖)^2 =
      (lambda k ^ (2*r) * ‖a k t‖^2) * lambda k ^ 4 * lambda k ^ (2*r+4) := by ring
  rw [e] at hsq
  have h4 : 0 < lambda k ^ 4 := by positivity
  rw [mul_one_div, le_div_iff₀ h4]
  nlinarith [mul_nonneg hA h4.le]

theorem coef_continuousOn_times (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain) (k : Frequency) :
    ContinuousOn (fun t => Statement.fourierCoefficient (fun x => G (x,t)) k) times :=
  fun t ht => (coef_hasDerivWithinAt G hG k t ht).continuousWithinAt

theorem continuousOn_times_of_Icc (g : ℝ → ℝ) (h : ∀ T' : ℝ, 0 < T' → ContinuousOn g (Icc 0 T')) :
    ContinuousOn g times := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hT := h (t+1) (by linarith)
  have hmem : Icc (0:ℝ) (t+1) ∈ 𝓝[times] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  exact (hT t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hmem

theorem global_slab_decay (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain)
    (hp : Statement.Periodic G) (T' : ℝ) (hT' : 0 < T') (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) T', ∀ k,
      lambda k ^ (2*N) * ‖Statement.fourierCoefficient (fun x => G (x,t)) k‖ ≤ B := by
  have hsub : slab T' ⊆ domain := fun p hp => ⟨mem_univ _, hp.2.1⟩
  exact slab_coeff_decay T' hT' G (hG.mono hsub) (fun p hq j => hp p (hsub hq) j) N

theorem hnorm_continuousOn_times (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain)
    (hp : Statement.Periodic G) (r : ℕ) : ContinuousOn (hnorm r G) times := by
  apply continuousOn_times_of_Icc
  intro T' hT'
  obtain ⟨B, _, hB⟩ := global_slab_decay G hG hp T' hT' (r+2)
  exact sob_continuousOn r _ _ (fun k => (coef_continuousOn_times G hG k).mono (fun t ht => ht.1)) B hB

theorem hnorm_continuousOn_of_coef (G : Velocity) (r : ℕ) (a : Frequency → ℝ → CSpace)
    (heq : ∀ t ∈ times, ∀ k, Statement.fourierCoefficient (fun x => G (x,t)) k = a k t)
    (hc : ∀ T' : ℝ, 0 < T' → ∀ k, ContinuousOn (a k) (Icc 0 T'))
    (hb : ∀ T' : ℝ, 0 < T' → ∃ B, ∀ t ∈ Icc (0:ℝ) T', ∀ k, lambda k ^ (2*(r+2)) * ‖a k t‖ ≤ B) :
    ContinuousOn (hnorm r G) times := by
  apply continuousOn_times_of_Icc
  intro T' hT'
  obtain ⟨B, hB⟩ := hb T' hT'
  have h := sob_continuousOn r (Icc 0 T') a (hc T' hT') B hB
  refine h.congr (fun t ht => ?_)
  show Real.sqrt (∑' k, lambda k ^ (2*r) * ‖Statement.fourierCoefficient (fun x => G (x,t)) k‖^2) = _
  congr 1
  exact tsum_congr fun k => by rw [heq t ht.1 k]

theorem beta_continuousOn (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    ContinuousOn (beta ν f) times := by
  obtain ⟨hcG, _, _⟩ := corrector_props ν hν f hf
  exact continuousOn_const.mul (hnorm_continuousOn_times _ hcG.smooth hcG.periodic 4)

theorem qForce_continuousOn (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    ContinuousOn (qForce ν f) times := by
  obtain ⟨hcG, _, _⟩ := corrector_props ν hν f hf
  obtain ⟨_, hBG, _⟩ := drift_response_core ν hν f hf
  set c := corrector ν f with hcdef
  have hcs : ContDiffOn ℝ ∞ c domain := hcG.smooth
  set V := advection c c with hVdef
  have hVs : ContDiffOn ℝ ∞ V domain := by
    rw [hVdef]
    unfold advection Statement.derivative
    exact (hcs.fderivWithin domain_unique (m := ∞) (by simp)).clm_apply (hcs.prodMk contDiffOn_const)
  have hVsl : ∀ t ∈ times, (fun x => V (x,t)) = sAdv (fun x => c (x,t)) (fun x => c (x,t)) :=
    fun t ht => funext fun x => advection_slice c c hcs t ht x
  have hVp : Statement.Periodic V := by
    intro p hp j
    have e := congrFun (hVsl p.2 hp.2)
    try simp only at e
    rw [e, e]
    exact sAdv_periodic _ _ (stepE_slice_smooth c hcG.smooth p.2 hp.2)
      (fun x i => hcG.periodic (x,p.2) ⟨mem_univ _, hp.2⟩ i)
      (fun x i => hcG.periodic (x,p.2) ⟨mem_univ _, hp.2⟩ i) p.1 j
  have hR : ∀ t ∈ times, ∀ k, Statement.fourierCoefficient (fun x => responseForce ν f (x,t)) k =
      (((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) • Statement.fourierCoefficient (fun x => c (x,t)) k +
        lerayMode k (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k) -
        lerayMode k (Statement.fourierCoefficient (fun x => V (x,t)) k) := by
    intro t ht k
    rw [(responseForce_slice ν hν f hf t ht).1 k, hVsl t ht]
  show ContinuousOn (hnorm 3 (responseForce ν f)) times
  refine hnorm_continuousOn_of_coef (responseForce ν f) 3 (fun k t =>
      (((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) • Statement.fourierCoefficient (fun x => c (x,t)) k +
        lerayMode k (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k) -
        lerayMode k (Statement.fourierCoefficient (fun x => V (x,t)) k)) hR (fun T' hT' k => ?_)
    (fun T' hT' => ?_)
  · have hsub : Icc (0:ℝ) T' ⊆ times := fun t ht => ht.1
    have hcc : ContinuousOn (fun t => Statement.fourierCoefficient (fun x => c (x,t)) k) (Icc 0 T') :=
      (coef_continuousOn_times c hcs k).mono hsub
    have hcc' : ContinuousOn (fun t => (((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) •
        Statement.fourierCoefficient (fun x => c (x,t)) k) (Icc 0 T') :=
      hcc.const_smul ((((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ))
    have hBc : ContinuousOn (fun t => lerayMode k
        (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k)) (Icc 0 T') :=
      (lerayMode k).continuous.comp_continuousOn ((coef_continuousOn_times _ hBG.smooth k).mono hsub)
    have hVc : ContinuousOn (fun t => lerayMode k
        (Statement.fourierCoefficient (fun x => V (x,t)) k)) (Icc 0 T') :=
      (lerayMode k).continuous.comp_continuousOn ((coef_continuousOn_times V hVs k).mono hsub)
    exact (hcc'.add hBc).sub hVc
  have hsub : Icc (0:ℝ) T' ⊆ times := fun t ht => ht.1
  obtain ⟨Bc, hBc0, hBc⟩ := global_slab_decay c hcs hcG.periodic T' hT' 6
  obtain ⟨BB, _, hBB⟩ := global_slab_decay _ hBG.smooth hBG.periodic T' hT' 5
  obtain ⟨BV, _, hBV⟩ := global_slab_decay V hVs hVp T' hT' 5
  refine ⟨ν * Bc + BB + BV, fun t ht k => ?_⟩
  · have hl := (lambda_pos k).le
    have h1 := one_le_lambda' k
    have hcn := norm_nonneg (Statement.fourierCoefficient (fun x => c (x,t)) k)
    have hLB := lerayLinear_norm_le k (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k)
    have hLV := lerayLinear_norm_le k (Statement.fourierCoefficient (fun x => V (x,t)) k)
    change ‖lerayLinear k _‖ ≤ _ at hLB
    have hLB' : ‖lerayMode k (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k)‖ ≤
        ‖Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k‖ := hLB
    have hLV' : ‖lerayMode k (Statement.fourierCoefficient (fun x => V (x,t)) k)‖ ≤
        ‖Statement.fourierCoefficient (fun x => V (x,t)) k‖ := hLV
    have hs : ‖(((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ)‖ ≤ ν * lambda k ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by have := kSq_nonneg k; positivity)]
      exact mul_le_mul_of_nonneg_left (fourierSq_le_lambda_sq k) hν.le
    have hP : 0 ≤ lambda k ^ (2*(3+2)) := pow_nonneg hl _
    have hc6 := hBc t ht k
    have hB5 := hBB t ht k
    have hV5 := hBV t ht k
    have e12 : lambda k ^ (2*6) = lambda k ^ (2*(3+2)) * lambda k ^ 2 := by ring
    rw [e12] at hc6
    calc lambda k ^ (2*(3+2)) * ‖(((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) •
            Statement.fourierCoefficient (fun x => c (x,t)) k +
          lerayMode k (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k) -
          lerayMode k (Statement.fourierCoefficient (fun x => V (x,t)) k)‖
        ≤ lambda k ^ (2*(3+2)) * (ν * lambda k ^ 2 * ‖Statement.fourierCoefficient (fun x => c (x,t)) k‖ +
            ‖Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k‖ +
            ‖Statement.fourierCoefficient (fun x => V (x,t)) k‖) := by
          apply mul_le_mul_of_nonneg_left _ hP
          refine (norm_sub_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hLB')) hLV'
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right hs hcn
      _ = ν * (lambda k ^ (2*(3+2)) * lambda k ^ 2 * ‖Statement.fourierCoefficient (fun x => c (x,t)) k‖) +
          lambda k ^ (2*5) * ‖Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k‖ +
          lambda k ^ (2*5) * ‖Statement.fourierCoefficient (fun x => V (x,t)) k‖ := by ring
      _ ≤ ν * Bc + BB + BV := by gcongr

end JustCheckin.A3
