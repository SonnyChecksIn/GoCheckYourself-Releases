                                             
                                                   
                                                                         
import JustCheckin.SlabDefinitions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Normed.Operator.Prod
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace JustCheckin.A3
open JustCheckin Statement


theorem flat_eq_glue : flat = expNegInvGlue := by
  funext s
  unfold flat expNegInvGlue
  by_cases h : 0 < s
  · simp [h, not_le.mpr h, neg_div]
  · simp [h, le_of_not_gt h]

theorem step_eq_transition : step = Real.smoothTransition := by
  funext s
  simp [step, flat_eq_glue, Real.smoothTransition]

theorem rho_eq (s : ℝ) : rho s = Real.smoothTransition (2*s) := by
  simp [rho, step_eq_transition]

theorem chi_eq (s : ℝ) : chi s = Real.smoothTransition (2*s-1) := by
  simp [chi, step_eq_transition]

theorem rho_contDiff : ContDiff ℝ ∞ rho := by
  have : rho = fun s => Real.smoothTransition (2*s) := funext rho_eq
  rw [this]
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.mul contDiff_id)

theorem chi_contDiff : ContDiff ℝ ∞ chi := by
  have : chi = fun s => Real.smoothTransition (2*s-1) := funext chi_eq
  rw [this]
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem chi_monotone : Monotone chi := by
  intro a b hab
  rw [chi_eq, chi_eq]
  exact Real.smoothTransition.monotone (by linarith)

theorem rho_one_of (s : ℝ) (hs : 1/2 ≤ s) : rho s = 1 := by
  rw [rho_eq]; exact Real.smoothTransition.one_of_one_le (by linarith)

theorem rho_zero_of (s : ℝ) (hs : s ≤ 0) : rho s = 0 := by
  rw [rho_eq]; exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem chi_zero_of (s : ℝ) (hs : s ≤ 1/2) : chi s = 0 := by
  rw [chi_eq]; exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem chi_one_of (s : ℝ) (hs : 1 ≤ s) : chi s = 1 := by
  rw [chi_eq]; exact Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_chi_zero_outside (s : ℝ) (hs : s < 1/2 ∨ 1 < s) : deriv chi s = 0 := by
  rcases hs with hs | hs
  · have hev : chi =ᶠ[nhds s] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (show s < 1/2 from hs)] with x hx
      exact chi_zero_of x (le_of_lt hx)
    rw [hev.deriv_eq]; simp
  · have hev : chi =ᶠ[nhds s] fun _ => (1:ℝ) := by
      filter_upwards [Ioi_mem_nhds (show 1 < s from hs)] with x hx
      exact chi_one_of x (le_of_lt hx)
    rw [hev.deriv_eq]; simp

theorem deriv_chi_continuous : Continuous (deriv chi) :=
  chi_contDiff.continuous_deriv (by simp)

                                                                                
theorem deriv_chi_integral (W : ℝ) (hW : 0 < W) :
    IntegrableOn (fun t => deriv chi (W*t)) times ∧
      (∫ t in times, deriv chi (W*t)) = 1/W := by
  have hc : Continuous fun t => deriv chi (W*t) :=
    deriv_chi_continuous.comp (continuous_const.mul continuous_id)
  have hsub : Icc (0:ℝ) (1/W) ⊆ times := fun x hx => hx.1
  have hzero : ∀ x ∈ times \ Icc (0:ℝ) (1/W), deriv chi (W*x) = 0 := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : 1/W < x := by
      by_contra h; exact hx.2 ⟨hx0, le_of_not_gt h⟩
    apply deriv_chi_zero_outside; right
    have := (div_lt_iff₀ hW).1 hx1
    linarith [mul_comm W x]
  have hInt : IntegrableOn (fun t => deriv chi (W*t)) (Icc 0 (1/W)) :=
    hc.continuousOn.integrableOn_Icc
  refine ⟨hInt.of_forall_sdiff_eq_zero measurableSet_Ici hzero, ?_⟩
  change ∫ t in Ici (0:ℝ), deriv chi (W*t) = 1/W
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici hsub hzero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  have hd : ∀ x ∈ uIcc (0:ℝ) (1/W),
      HasDerivAt (fun t => chi (W*t) / W) (deriv chi (W*x)) x := by
    intro x _
    have h1 : HasDerivAt chi (deriv chi (W*x)) (W*x) :=
      (chi_contDiff.differentiable (by simp) (W*x)).hasDerivAt
    have h2 : HasDerivAt (fun t => W*t) W x := by
      simpa using (hasDerivAt_id x).const_mul W
    have h3 := (h1.comp x h2).div_const W
    have hW0 : W ≠ 0 := hW.ne'
    convert h3 using 1
    · rfl
    · rw [mul_div_assoc, div_self hW0, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have hW0 : W ≠ 0 := hW.ne'
  have e1 : W * (1/W) = 1 := by field_simp
  simp only [e1, mul_zero]
  rw [chi_one_of 1 le_rfl, chi_zero_of 0 (by norm_num)]
  ring

theorem rho_bounds (s : ℝ) : 0 ≤ rho s ∧ rho s ≤ 1 := by
  rw [rho_eq]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem chi_bounds (s : ℝ) : 0 ≤ chi s ∧ chi s ≤ 1 := by
  rw [chi_eq]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem rho_one_of_chi (s : ℝ) (h : chi s ≠ 0) : rho s = 1 := by
  apply rho_one_of
  by_contra hs
  exact h (chi_zero_of s (le_of_lt (not_le.mp hs)))

                                          
def rhoPrim (W : ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, rho (W*s)

theorem rhoScaled_continuous (W : ℝ) : Continuous fun s => rho (W*s) :=
  rho_contDiff.continuous.comp (continuous_const.mul continuous_id)

theorem rhoPrim_hasDerivAt (W t : ℝ) : HasDerivAt (rhoPrim W) (rho (W*t)) t :=
  ((rhoScaled_continuous W).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem rhoPrim_contDiff (W : ℝ) : ContDiff ℝ ∞ (rhoPrim W) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (rhoPrim_hasDerivAt W t).differentiableAt, ?_⟩
  have : deriv (rhoPrim W) = fun t => rho (W*t) := funext fun t => (rhoPrim_hasDerivAt W t).deriv
  rw [this]
  exact rho_contDiff.comp (contDiff_const.mul contDiff_id)

theorem driftPathWith_eq (W t : ℝ) (ht : t ∈ times) :
    driftPathWith W t = (W * rhoPrim W t) • Statement.driftDirection := by
  unfold driftPathWith rhoPrim
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]

theorem driftPathWith_speed (W t : ℝ) (ht : t ∈ times) :
    Statement.speed (driftPathWith W) t = (W * rho (W*t)) • Statement.driftDirection := by
  unfold Statement.speed
  have hd : HasDerivAt (fun t => (W * rhoPrim W t) • Statement.driftDirection)
      ((W * rho (W*t)) • Statement.driftDirection) t :=
    ((rhoPrim_hasDerivAt W t).const_mul W).smul_const _
  rw [derivWithin_congr (fun x hx => driftPathWith_eq W x hx) (driftPathWith_eq W t ht)]
  exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)


section Comparison
open Filter Topology

                           
def primInt (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, g s

theorem primInt_hasDerivWithinAt (g : ℝ → ℝ) (hg : ContinuousOn g times)
    (hi : IntegrableOn g times) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (primInt g) (g x) (Ici x) x := by
  have hII : IntervalIntegrable g volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact hi.mono_set (fun s hs => hs.1)
  have hsub : Ioi x ⊆ times := fun s hs => le_trans hx (le_of_lt hs)
  exact intervalIntegral.integral_hasDerivWithinAt_right hII
    ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x)
    ((hg x hx).mono hsub)

theorem primInt_nonneg (g : ℝ → ℝ) (hpos : ∀ t ∈ times, 0 ≤ g t) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ primInt g t :=
  intervalIntegral.integral_nonneg ht (fun s hs => hpos s hs.1)

theorem primInt_le (g : ℝ → ℝ) (hpos : ∀ t ∈ times, 0 ≤ g t) (hi : IntegrableOn g times)
    (t : ℝ) (ht : 0 ≤ t) : primInt g t ≤ ∫ s in times, g s := by
  unfold primInt
  rw [intervalIntegral.integral_of_le ht]
  have hsub : Ioc (0:ℝ) t ⊆ times := fun s hs => le_of_lt hs.1
  refine setIntegral_mono_set hi ?_ hsub.eventuallyLE
  exact (ae_restrict_iff' (measurableSet_Ici : MeasurableSet (Ici (0:ℝ)))).2
    (Eventually.of_forall hpos)

theorem primInt_continuousOn (g : ℝ → ℝ) (hi : IntegrableOn g times) (T : ℝ) (hT : 0 ≤ T) :
    ContinuousOn (primInt g) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval (f := g) (μ := volume)
    (a := 0) (b := T) (hi.mono_set (by rw [uIcc_of_le hT]; exact fun s hs => hs.1))
  rw [uIcc_of_le hT] at h
  exact h

theorem integral_times_nonneg (g : ℝ → ℝ) (hpos : ∀ t ∈ times, 0 ≤ g t) :
    0 ≤ ∫ s in times, g s :=
  setIntegral_nonneg (measurableSet_Ici : MeasurableSet (Ici (0:ℝ))) hpos

theorem comparison_core (T a b c : ℝ) (hT : 0 < T) (y β q : ℝ → ℝ)
    (hyp : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ y t) (hy0 : y 0 = 0)
    (hdy : DifferentiableOn ℝ (fun t => (y t)^2) (Icc 0 T))
    (hβ : ContinuousOn β times) (hq : ContinuousOn q times)
    (hpos : ∀ t ∈ times, 0 ≤ β t ∧ 0 ≤ q t)
    (hiβ : IntegrableOn β times) (hiq : IntegrableOn q times)
    (hbβ : (∫ t in times, β t) ≤ a) (hbq : (∫ t in times, q t) ≤ b)
    (hsmall : Real.exp a * b < c)
    (he : ∀ t ∈ Ioo (0:ℝ) T, y t < c →
      (1/2:ℝ) * deriv (fun s => (y s)^2) t ≤ β t * (y t)^2 + q t * y t) :
    ∀ t ∈ Icc (0:ℝ) T, y t ≤ Real.exp a * b := by
  set B := primInt β with hBdef
  set Q := primInt q with hQdef
  have hβp : ∀ t ∈ times, 0 ≤ β t := fun t ht => (hpos t ht).1
  have hqp : ∀ t ∈ times, 0 ≤ q t := fun t ht => (hpos t ht).2
  have hB0 : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ B t ∧ B t ≤ a := fun t ht =>
    ⟨primInt_nonneg β hβp t ht.1, (primInt_le β hβp hiβ t ht.1).trans hbβ⟩
  have hQ0 : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ Q t ∧ Q t ≤ b := fun t ht =>
    ⟨primInt_nonneg q hqp t ht.1, (primInt_le q hqp hiq t ht.1).trans hbq⟩
  have hea : 0 < Real.exp a := Real.exp_pos a
                                       
  have key : ∀ ε : ℝ, 0 < ε → Real.exp a * (ε*(1+T) + b) < c →
      ∀ t ∈ Icc (0:ℝ) T, y t ≤ Real.exp (B t) * (ε*(1+t) + Q t) := by
    intro ε hε hεc
    set G : ℝ → ℝ := fun t => Real.exp (2 * B t) * (ε*(1+t) + Q t)^2 with hG
    set G' : ℝ → ℝ := fun x => Real.exp (2 * B x) * (2 * β x) * (ε*(1+x) + Q x)^2 +
      Real.exp (2 * B x) * (2 * (ε*(1+x) + Q x) * (ε + q x)) with hG'
    have hGd : ∀ x ∈ Ico (0:ℝ) T, HasDerivWithinAt G (G' x) (Ici x) x := by
      intro x hx
      have hBx := primInt_hasDerivWithinAt β hβ hiβ x hx.1
      have hQx := primInt_hasDerivWithinAt q hq hiq x hx.1
      have h1 := (hBx.const_mul 2).exp
      have hg : HasDerivWithinAt (fun t => ε*(1+t) + Q t) (ε + q x) (Ici x) x := by
        have := (((hasDerivWithinAt_id x (Ici x)).const_add 1).const_mul ε).add hQx
        convert this using 1
        · funext t; rfl
        · simp
      have h2 := hg.pow 2
      convert h1.mul h2 using 1
      simp only [hG', hBdef, hQdef, Pi.pow_apply]
      push_cast
      ring
    have hGc : ContinuousOn G (Icc 0 T) := by
      have hBc := primInt_continuousOn β hiβ T hT.le
      have hQc := primInt_continuousOn q hiq T hT.le
      refine ((continuous_const.mul continuous_id).comp_continuousOn hBc |>.rexp).mul ?_
      exact ((continuous_const.mul (continuous_const.add continuous_id)).continuousOn.add hQc).pow 2
    set f : ℝ → ℝ := fun t => (y t)^2 with hf
    have hfd : ∀ x ∈ Ico (0:ℝ) T,
        HasDerivWithinAt f (derivWithin f (Icc 0 T) x) (Ici x) x := by
      intro x hx
      refine (hdy x (Ico_subset_Icc_self hx)).hasDerivWithinAt.mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)
    have hcmp := image_le_of_deriv_right_lt_deriv_boundary' (f := f)
      (f' := fun x => derivWithin f (Icc 0 T) x) hdy.continuousOn hfd
      (B := G) (B' := G') (by
        show (y 0)^2 ≤ G 0
        have : 0 ≤ G 0 := by simp only [hG]; positivity
        rw [hy0]; nlinarith) hGc hGd ?_
    · intro t ht
      have h := hcmp ht
      have hR : 0 ≤ Real.exp (B t) * (ε*(1+t) + Q t) := by
        have := (hQ0 t ht).1
        have : 0 ≤ ε*(1+t) := mul_nonneg hε.le (by linarith [ht.1])
        positivity
      have he2 : Real.exp (2 * B t) = Real.exp (B t) * Real.exp (B t) := by
        rw [two_mul, Real.exp_add]
      simp only [hf, hG, he2] at h
      nlinarith [hyp t ht]
    · intro x hx heq
      simp only [hf, hG] at heq
      have hgx : 0 < ε*(1+x) + Q x := by
        have := (hQ0 x (Ico_subset_Icc_self hx)).1
        have : 0 < ε*(1+x) := mul_pos hε (by linarith [hx.1])
        linarith
      rcases eq_or_lt_of_le hx.1 with h0 | hxpos
      · subst h0
        have hB00 : B 0 = 0 := by simp [hBdef, primInt]
        rw [hy0, hB00] at heq
        have : 0 < Real.exp (2 * 0) * (ε * (1 + 0) + Q 0) ^ 2 := by positivity
        exfalso; norm_num at heq this; linarith
      · have hxI : x ∈ Ioo (0:ℝ) T := ⟨hxpos, hx.2⟩
        have hxc : x ∈ Icc (0:ℝ) T := Ico_subset_Icc_self hx
        have hdw : derivWithin f (Icc 0 T) x = deriv f x :=
          derivWithin_of_mem_nhds (Icc_mem_nhds hxpos hx.2)
        set E := Real.exp (B x) with hE
        set g := ε*(1+x) + Q x with hgdef
        have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (hB0 x hxc).1
        have he2 : Real.exp (2 * B x) = E * E := by rw [hE, two_mul, Real.exp_add]
        rw [he2] at heq
        have hyx : y x = E * g := by
          have h1 : (y x)^2 = (E*g)^2 := by rw [heq]; ring
          exact (pow_left_inj₀ (hyp x hxc) (by positivity) two_ne_zero).1 h1
        have hylt : y x < c := by
          rw [hyx]
          have hEa : E ≤ Real.exp a := by rw [hE]; exact Real.exp_le_exp.2 (hB0 x hxc).2
          have hgb : g ≤ ε*(1+T) + b := by
            have := (hQ0 x hxc).2
            have : ε*(1+x) ≤ ε*(1+T) := by nlinarith [hx.2]
            linarith
          calc E * g ≤ Real.exp a * (ε*(1+T) + b) :=
                mul_le_mul hEa hgb hgx.le hea.le
            _ < c := hεc
        have hd := he x hxI hylt
        have hqx : 0 ≤ q x := hqp x (le_of_lt hxpos)
        have h3 : 0 ≤ q x * E * g * (E - 1) := by
          have : 0 ≤ E - 1 := by linarith
          have : 0 ≤ E := by linarith
          positivity
        have h4 : 0 < E * E * g * ε := by
          have : 0 < E := by linarith
          positivity
        show derivWithin f (Icc 0 T) x < G' x
        rw [hdw]
        simp only [hG', he2]
        rw [hyx] at hd
        simp only [hf] at *
        nlinarith [hd, h3, h4]
                           
  intro t ht
  have hb0 : 0 ≤ b := (integral_times_nonneg q hqp).trans hbq
  have hgap : 0 < c - Real.exp a * b := by linarith
  set ε0 := (c - Real.exp a * b) / (2 * (Real.exp a * (1+T))) with hε0
  have hk : 0 < Real.exp a * (1+T) := by positivity
  have hε0p : 0 < ε0 := by positivity
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  set ε := min ε0 (ε' / (Real.exp a * (1+T))) with hεdef
  have hεp : 0 < ε := lt_min hε0p (by positivity)
  have hε1 : ε ≤ ε0 := min_le_left _ _
  have hε2 : ε ≤ ε' / (Real.exp a * (1+T)) := min_le_right _ _
  have hm1 : Real.exp a * (1+T) * ε ≤ Real.exp a * (1+T) * ε0 :=
    mul_le_mul_of_nonneg_left hε1 hk.le
  have hm2 : Real.exp a * (1+T) * ε ≤ ε' := by
    have := mul_le_mul_of_nonneg_left hε2 hk.le
    rwa [mul_div_cancel₀ _ hk.ne'] at this
  have hm0 : Real.exp a * (1+T) * ε0 = (c - Real.exp a * b) / 2 := by
    rw [hε0]; field_simp
  have hsm : Real.exp a * (ε*(1+T) + b) < c := by nlinarith
  have hy := key ε hεp hsm t ht
  have hEa : Real.exp (B t) ≤ Real.exp a := Real.exp_le_exp.2 (hB0 t ht).2
  have hgb : ε*(1+t) + Q t ≤ ε*(1+T) + b := by
    have := (hQ0 t ht).2
    have : ε*(1+t) ≤ ε*(1+T) := by nlinarith [ht.2]
    linarith
  have hg0 : 0 ≤ ε*(1+t) + Q t := by
    have := (hQ0 t ht).1
    have : 0 ≤ ε*(1+t) := mul_nonneg hεp.le (by linarith [ht.1])
    linarith
  calc y t ≤ Real.exp (B t) * (ε*(1+t) + Q t) := hy
    _ ≤ Real.exp a * (ε*(1+T) + b) := mul_le_mul hEa hgb hg0 hea.le
    _ ≤ Real.exp a * b + ε' := by nlinarith

end Comparison

theorem exp_half_lt_two : Real.exp (1/2) < 2 := by
  have h1 : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1/2)
  nlinarith


theorem cubic_descent : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n →
    a^3 + 2*b^3 + 4*c^3 = 6*a*b*c → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro n
  induction n with
  | zero => intro a b c hn _; omega
  | succ n ih =>
    intro a b c hn h
    have ha : (2:ℤ) ∣ a := by
      have : (2:ℤ) ∣ a^3 := ⟨3*a*b*c - b^3 - 2*c^3, by linear_combination h⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨a', rfl⟩ := ha
    have hb : (2:ℤ) ∣ b := by
      have : (2:ℤ) ∣ b^3 := ⟨3*a'*b*c - 2*a'^3 - c^3, by
        have h2 : 2 * b^3 = 2 * (2 * (3*a'*b*c - 2*a'^3 - c^3)) := by linear_combination h
        exact mul_left_cancel₀ two_ne_zero h2⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨b', rfl⟩ := hb
    have hc : (2:ℤ) ∣ c := by
      have : (2:ℤ) ∣ c^3 := ⟨3*a'*b'*c - a'^3 - 2*b'^3, by
        have h2 : 4 * c^3 = 4 * (2 * (3*a'*b'*c - a'^3 - 2*b'^3)) := by linear_combination h
        exact mul_left_cancel₀ (by norm_num) h2⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨c', rfl⟩ := hc
    have h' : a'^3 + 2*b'^3 + 4*c'^3 = 6*a'*b'*c' := by
      have h2 : 8 * (a'^3 + 2*b'^3 + 4*c'^3) = 8 * (6*a'*b'*c') := by linear_combination h
      exact mul_left_cancel₀ (by norm_num) h2
    by_cases hz : a' = 0 ∧ b' = 0 ∧ c' = 0
    · obtain ⟨h1, h2, h3⟩ := hz; subst h1 h2 h3; simp
    · exfalso
      have hs : a'.natAbs + b'.natAbs + c'.natAbs ≤ n := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at hn
        have : 0 < a'.natAbs + b'.natAbs + c'.natAbs := by
          by_contra h0
          apply hz; omega
        simp at hn; omega
      exact hz (ih a' b' c' hs h')

theorem cubic_norm_ne_zero (a b c : ℤ) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    a^3 + 2*b^3 + 4*c^3 - 6*a*b*c ≠ 0 := by
  intro h0
  exact h (cubic_descent _ a b c le_rfl (by linarith))

theorem theta_cube : Statement.theta ^ 3 = 2 := by
  unfold Statement.theta
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem theta_pos : 0 < Statement.theta := by
  unfold Statement.theta; positivity

theorem inner_frequency_direction (k : Frequency) :
    inner ℝ (frequencyReal k) Statement.driftDirection =
      Statement.directionLength⁻¹ *
        ((k 0 : ℝ) + (k 1 : ℝ) * Statement.theta + (k 2 : ℝ) * Statement.theta^2) := by
  unfold Statement.driftDirection frequencyReal
  rw [inner_smul_right]
  congr 1
  simp [coordinates, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem cubic_small_divisor (k : Frequency) (hk : k ≠ 0) :
    1 / (Statement.directionLength^3 * kSq k) ≤
      |inner ℝ (frequencyReal k) Statement.driftDirection| := by
  have hθ := theta_cube
  have hθp := theta_pos
  have hdl : 0 < Statement.directionLength := by
    unfold Statement.directionLength; apply Real.sqrt_pos.2; positivity
  have hdl2 : Statement.directionLength^2 = 1 + Statement.theta^2 + Statement.theta^4 := by
    unfold Statement.directionLength; rw [Real.sq_sqrt (by positivity)]
  set θ := Statement.theta
  set a : ℝ := (k 0 : ℝ)
  set b : ℝ := (k 1 : ℝ)
  set c : ℝ := (k 2 : ℝ)
  have hkS : kSq k = a^2 + b^2 + c^2 := by
    simp [kSq, Fin.sum_univ_succ, a, b, c]; ring
  have hnz : ¬ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0) := by
    rintro ⟨h0, h1, h2⟩; apply hk; funext j; fin_cases j <;> simp [h0, h1, h2]
  have hNint := cubic_norm_ne_zero (k 0) (k 1) (k 2) hnz
  set α := a + b*θ + c*θ^2
  set Q := (a^2 - 2*b*c) + (2*c^2 - a*b)*θ + (b^2 - a*c)*θ^2
  have hN : α * Q = ((k 0^3 + 2*k 1^3 + 4*k 2^3 - 6*k 0*k 1*k 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (b^3 + 2*c^3 - 2*a*b*c + (b^2*c - a*c^2)*θ) * hθ
  have hN1 : 1 ≤ |α * Q| := by
    rw [hN, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hNint
                                   
  set A := |a|; set B := |b|; set C := |c|
  have hA : 0 ≤ A := abs_nonneg a
  have hB : 0 ≤ B := abs_nonneg b
  have hC : 0 ≤ C := abs_nonneg c
  have hq0 : |a^2 - 2*b*c| ≤ A^2 + 2*(B*C) := by
    calc |a^2 - 2*b*c| ≤ |a^2| + |2*b*c| := abs_sub _ _
      _ = A^2 + 2*(B*C) := by rw [abs_pow, abs_mul, abs_mul, abs_two]; ring
  have hq1 : |2*c^2 - a*b| ≤ 2*C^2 + A*B := by
    calc |2*c^2 - a*b| ≤ |2*c^2| + |a*b| := abs_sub _ _
      _ = 2*C^2 + A*B := by rw [abs_mul, abs_pow, abs_mul, abs_two]
  have hq2 : |b^2 - a*c| ≤ B^2 + A*C := by
    calc |b^2 - a*c| ≤ |b^2| + |a*c| := abs_sub _ _
      _ = B^2 + A*C := by rw [abs_pow, abs_mul]
  have hQ1 : |Q| ≤ (A^2 + 2*(B*C)) + (2*C^2 + A*B)*θ + (B^2 + A*C)*θ^2 := by
    have e1 : |(2*c^2 - a*b)*θ| = |2*c^2 - a*b| * θ := by rw [abs_mul, abs_of_pos hθp]
    have e2 : |(b^2 - a*c)*θ^2| = |b^2 - a*c| * θ^2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < θ^2)]
    calc |Q| ≤ |a^2 - 2*b*c| + |(2*c^2 - a*b)*θ| + |(b^2 - a*c)*θ^2| := abs_add_three _ _ _
      _ ≤ _ := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_right hq1 hθp.le
        have := mul_le_mul_of_nonneg_right hq2 (by positivity : (0:ℝ) ≤ θ^2)
        linarith
  have hQ2 : (A^2 + 2*(B*C)) + (2*C^2 + A*B)*θ + (B^2 + A*C)*θ^2 ≤ (A + B*θ + C*θ^2)^2 := by
    have hsq : (A + B*θ + C*θ^2)^2 = (A^2 + 4*(B*C)) + (2*C^2 + 2*(A*B))*θ + (B^2 + 2*(A*C))*θ^2 := by
      linear_combination (2*B*C + C^2*θ) * hθ
    rw [hsq]
    have : 0 ≤ A*B*θ := by positivity
    have : 0 ≤ A*C*θ^2 := by positivity
    have : 0 ≤ B*C := by positivity
    nlinarith
  have hQ3 : (A + B*θ + C*θ^2)^2 ≤ (1 + θ^2 + θ^4) * (A^2 + B^2 + C^2) := by
    nlinarith [sq_nonneg (A*θ - B), sq_nonneg (A*θ^2 - C), sq_nonneg (B*θ^2 - C*θ)]
  have hABC : A^2 + B^2 + C^2 = kSq k := by rw [hkS, sq_abs, sq_abs, sq_abs]
  have hQM : |Q| ≤ Statement.directionLength^2 * kSq k := by
    rw [hdl2, ← hABC]; linarith
  have hk0 : 0 < kSq k := by
    rw [hkS]
    by_contra hle
    apply hnz
    have e0 : a^2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have e1 : b^2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have e2 : c^2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have h0 : (k 0 : ℝ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 e0
    have h1 : (k 1 : ℝ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 e1
    have h2 : (k 2 : ℝ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 e2
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hkey : 1 ≤ |α| * (Statement.directionLength^2 * kSq k) := by
    rw [abs_mul] at hN1
    calc 1 ≤ |α| * |Q| := hN1
      _ ≤ _ := mul_le_mul_of_nonneg_left hQM (abs_nonneg _)
  rw [inner_frequency_direction, abs_mul, abs_inv, abs_of_pos hdl]
  rw [div_le_iff₀ (by positivity)]
  have : Statement.directionLength⁻¹ * |α| * (Statement.directionLength ^ 3 * kSq k) =
      |α| * (Statement.directionLength^2 * kSq k) := by
    field_simp
  rw [this]; exact hkey

section Translation

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

theorem int_periodic {E : Type*} (G : Coords → E) (hG : ∀ x j, G (x + Pi.single j 1) = G x)
    (x : Coords) (n : Fin 3 → ℤ) : G (x + fun j => (n j : ℝ)) = G x := by
  have hj : ∀ (j : Fin 3) (y : Coords) (m : ℤ), G (y + (m:ℝ) • Pi.single j 1) = G y := by
    intro j y m
    have hp : Function.Periodic (fun s : ℝ => G (y + s • Pi.single j 1)) 1 := by
      intro s
      simp only [add_smul, one_smul, ← add_assoc]
      exact hG _ j
    have := (hp.int_mul m) 0
    simpa using this
  have hv : (fun j => (n j : ℝ)) = (n 0:ℝ) • (Pi.single 0 1 : Coords) +
      (n 1:ℝ) • (Pi.single 1 1 : Coords) + (n 2:ℝ) • (Pi.single 2 1 : Coords) := by
    funext j; fin_cases j <;> simp
  rw [hv, ← add_assoc, ← add_assoc, hj, hj, hj]

theorem quotientPoint_eq_iff (a b : Coords) :
    A2.quotientPoint a = A2.quotientPoint b → ∃ n : Fin 3 → ℤ, a = b + fun j => (n j : ℝ) := by
  intro h
  have hj : ∀ j, ∃ m : ℤ, a j = b j + m := by
    intro j
    have := congrFun h j
    simp only [A2.quotientPoint] at this
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 this)
    refine ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    push_cast
    linarith
  choose n hn using hj
  exact ⟨n, funext fun j => hn j⟩

theorem cube_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Coords → E)
    (hG : ∀ x j, G (x + Pi.single j 1) = G x) (b : Coords) :
    ∫ x in A2.cube, G (x + b) = ∫ x in A2.cube, G x := by
  classical
  let rep : A2.Torus → Coords := fun t j =>
    Classical.choose (QuotientAddGroup.mk_surjective (t j))
  have hrep : ∀ t, A2.quotientPoint (rep t) = t := by
    intro t; funext j
    exact Classical.choose_spec (QuotientAddGroup.mk_surjective (t j))
  let F : A2.Torus → E := fun t => G (rep t)
  have hF : ∀ y, F (A2.quotientPoint y) = G y := by
    intro y
    obtain ⟨n, hn⟩ := quotientPoint_eq_iff (rep (A2.quotientPoint y)) y (hrep _)
    show G (rep (A2.quotientPoint y)) = G y
    rw [hn]; exact int_periodic G hG y n
  have hadd : ∀ x, A2.quotientPoint (x + b) = A2.quotientPoint b + A2.quotientPoint x := by
    intro x; funext j
    simp only [A2.quotientPoint, Pi.add_apply]
    rw [add_comm (x j), AddCircle.coe_add]
  calc (∫ x in A2.cube, G (x + b))
      = ∫ x in A2.cube, F (A2.quotientPoint b + A2.quotientPoint x) := by
        congr 1; funext x; rw [← hadd, hF]
    _ = ∫ t : A2.Torus, F (A2.quotientPoint b + t) :=
        (A2.torus_cube_integral (fun t => F (A2.quotientPoint b + t))).symm
    _ = ∫ t : A2.Torus, F t := integral_add_left_eq_self F (A2.quotientPoint b)
    _ = ∫ x in A2.cube, F (A2.quotientPoint x) := A2.torus_cube_integral F
    _ = ∫ x in A2.cube, G x := by congr 1; funext x; exact hF x

theorem coords_symm_add_single (x : Coords) (j : Fin 3) :
    coordinates.symm (x + Pi.single j 1) = coordinates.symm x + EuclideanSpace.single j 1 := by
  rw [map_add]; congr 1

theorem coords_symm_add (x : Coords) (b : Space) :
    coordinates.symm (x + coordinates b) = coordinates.symm x + b := by
  rw [map_add, ContinuousLinearEquiv.symm_apply_apply]

theorem phase_periodic (k : Frequency) (x : Coords) (j : Fin 3) :
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
      (∑ i : Fin 3, (k i : ℂ) * (((x + Pi.single j 1 : Coords) i : ℝ) : ℂ))) =
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (∑ i : Fin 3, (k i : ℂ) * ((x i : ℝ) : ℂ))) := by
  have hs : (∑ i : Fin 3, (k i : ℂ) * (((x + Pi.single j 1 : Coords) i : ℝ) : ℂ)) =
      (∑ i : Fin 3, (k i : ℂ) * ((x i : ℝ) : ℂ)) + (k j : ℂ) := by
    simp only [Fin.sum_univ_three]
    fin_cases j <;> simp [Pi.single_apply] <;> ring
  rw [hs, mul_add, Complex.exp_add]
  have : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (k j : ℂ)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I (-(k j))
    rw [← this]; congr 1; push_cast; ring
  rw [this, mul_one]

theorem phase_shift (k : Frequency) (x c : Coords) :
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (∑ i : Fin 3, (k i : ℂ) * ((x i : ℝ) : ℂ))) =
    Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (∑ i : Fin 3, (k i : ℂ) * ((c i : ℝ) : ℂ))) *
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
      (∑ i : Fin 3, (k i : ℂ) * (((x + c) i : ℝ) : ℂ))) := by
  rw [← Complex.exp_add]; congr 1
  simp only [Pi.add_apply, Complex.ofReal_add, Fin.sum_univ_three]; ring

theorem fourier_translate (v : Space → Space)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x) (b : Space) (k : Frequency) :
    ‖Statement.fourierCoefficient (fun x => v (x+b)) k‖ = ‖Statement.fourierCoefficient v k‖ := by
  set c := coordinates b
  let H : Coords → CSpace := fun x =>
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (∑ i : Fin 3, (k i : ℂ) * ((x i : ℝ) : ℂ))) •
      Statement.complexify (v (coordinates.symm x))
  have hH : ∀ x j, H (x + Pi.single j 1) = H x := by
    intro x j
    simp only [H]
    rw [phase_periodic, coords_symm_add_single, hp]
  have h1 : Statement.fourierCoefficient (fun x => v (x+b)) k =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (∑ i : Fin 3, (k i : ℂ) * ((c i : ℝ) : ℂ))) •
        ∫ x in A2.cube, H (x + c) := by
    unfold Statement.fourierCoefficient
    rw [← integral_smul]
    show (∫ x in A2.cube, _) = _
    congr 1; funext x
    simp only [H, smul_smul]
    rw [coords_symm_add, ← phase_shift]
  rw [h1, cube_translate H hH c, norm_smul]
  have hn : ‖Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
      (∑ i : Fin 3, (k i : ℂ) * ((c i : ℝ) : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    have : ((2 * (Real.pi : ℂ) * Complex.I) * (∑ i : Fin 3, (k i : ℂ) * ((c i : ℝ) : ℂ))).re = 0 := by
      simp [Fin.sum_univ_three, Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [hn, one_mul]
  rfl

theorem translation_isometry_core (v : Space → Space)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x) (b : Space) (r : ℕ) :
    Statement.sobolevNorm r (fun x => v (x+b)) = Statement.sobolevNorm r v ∧
      Statement.cubeIntegral (fun x => ‖v (x+b)‖^2) = Statement.cubeIntegral (fun x => ‖v x‖^2) := by
  constructor
  · unfold Statement.sobolevNorm Statement.sobolevSquare
    congr 1; congr 1; funext k
    rw [fourier_translate v hp b k]
  · unfold Statement.cubeIntegral
    let G : Coords → ℝ := fun x => ‖v (coordinates.symm x)‖^2
    have hG : ∀ x j, G (x + Pi.single j 1) = G x := by
      intro x j; simp only [G]; rw [coords_symm_add_single, hp]
    have := cube_translate G hG (coordinates b)
    simp only [G, coords_symm_add] at this
    exact this

end Translation

section SmoothData
open A2

def dirD (Q : Coords → CSpace) (j : Fin 3) : Coords → CSpace :=
  fun x => fderiv ℝ Q x (Pi.single j 1)
def shiftE (Q : Coords → CSpace) : Coords → CSpace :=
  fun x => Q x - ∑ j : Fin 3, dirD (dirD Q j) j x

theorem dirD_smooth (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q) (j : Fin 3) :
    ContDiff ℝ ∞ (dirD Q j) :=
  (hQ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem dirD_periodic (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
    (hpQ : periodicVector Q) (j : Fin 3) : periodicVector (dirD Q j) := by
  intro x i
  have hq : (fun y : Coords => Q (y + Pi.single i 1)) = Q :=
    funext (fun y => hpQ y i)
  have ht := (hQ.differentiable (by norm_num) (x + Pi.single i 1)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (Pi.single i 1))
  change HasFDerivAt (fun y : Coords => Q (y + Pi.single i 1)) _ x at ht
  rw [hq] at ht
  have he := congrArg (fun L : Coords →L[ℝ] CSpace => L (Pi.single j 1)) ht.fderiv.symm
  simpa only [dirD, ContinuousLinearMap.comp_id] using he

theorem shiftE_smooth (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (shiftE Q) := by
  change ContDiff ℝ ∞ (fun x => Q x - ∑ j : Fin 3, dirD (dirD Q j) j x)
  exact hQ.sub (ContDiff.sum (fun j _ => dirD_smooth (dirD Q j) (dirD_smooth Q hQ j) j))

theorem shiftE_periodic (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
    (hpQ : periodicVector Q) : periodicVector (shiftE Q) := by
  intro x i
  change Q (x + Pi.single i 1) - ∑ j : Fin 3, dirD (dirD Q j) j (x + Pi.single i 1) =
    Q x - ∑ j : Fin 3, dirD (dirD Q j) j x
  rw [hpQ x i]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact dirD_periodic (dirD Q j) (dirD_smooth Q hQ j) (dirD_periodic Q hQ hpQ j) j x i

theorem shiftE_coefficient (Q : Coords → CSpace) (hQ : ContDiff ℝ ∞ Q)
    (hpQ : periodicVector Q) (k : Frequency) :
    coefficient (shiftE Q) k = (((lambda k^2 : ℝ) : ℂ)) • coefficient Q k := by
  let omega (k : Frequency) (j : Fin 3) : ℂ := (2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)
  have hiQ : IntegrableOn (fun x : Coords => character (-k) x • Q x) A2.cube :=
    ((character_properties (-k)).2.smul hQ.continuous).integrableOn_Icc
  have hiD (j : Fin 3) :
      IntegrableOn (fun x : Coords => character (-k) x • dirD (dirD Q j) j x) A2.cube :=
    ((character_properties (-k)).2.smul
      (dirD_smooth (dirD Q j) (dirD_smooth Q hQ j) j).continuous).integrableOn_Icc
  have hiS : IntegrableOn (fun x : Coords =>
      ∑ j : Fin 3, character (-k) x • dirD (dirD Q j) j x) A2.cube :=
    (continuous_finset_sum Finset.univ (fun j _ =>
      (character_properties (-k)).2.smul
        (dirD_smooth (dirD Q j) (dirD_smooth Q hQ j) j).continuous)).integrableOn_Icc
  have hc1 (j : Fin 3) : coefficient (dirD Q j) k = omega k j • coefficient Q k :=
    physical_coefficient_derivative Q hQ hpQ j k
  have hc2 (j : Fin 3) :
      coefficient (dirD (dirD Q j) j) k = omega k j • coefficient (dirD Q j) k :=
    physical_coefficient_derivative (dirD Q j) (dirD_smooth Q hQ j) (dirD_periodic Q hQ hpQ j) j k
  have heq : coefficient (shiftE Q) k =
      coefficient Q k - ∑ j : Fin 3, coefficient (dirD (dirD Q j) j) k := by
    unfold coefficient
    dsimp only [shiftE]
    simp_rw [smul_sub, Finset.smul_sum]
    rw [integral_sub hiQ hiS, integral_finset_sum Finset.univ (fun j _ => hiD j)]
  rw [heq]
  simp_rw [hc2, hc1, smul_smul]
  calc
    coefficient Q k - ∑ j : Fin 3, (omega k j * omega k j) • coefficient Q k =
        (1 - ∑ j : Fin 3, omega k j * omega k j) • coefficient Q k := by
      rw [sub_smul, one_smul, Finset.sum_smul]
    _ = (((lambda k^2 : ℝ) : ℂ)) • coefficient Q k := by
      congr 1
      have hl := Real.sq_sqrt (show 0 ≤ 1 + 4 * Real.pi^2 * kSq k by
        have := kSq_nonneg k; positivity)
      change lambda k^2 = 1 + 4 * Real.pi^2 * kSq k at hl
      rw [hl]
      simp [omega, kSq, Fin.sum_univ_succ]
      <;> push_cast
      <;> ring_nf
      <;> simp only [Complex.I_sq]
      <;> ring

theorem coefficient_norm_le (Q : Coords → CSpace) (k : Frequency) :
    ‖coefficient Q k‖ ≤ ∫ x in A2.cube, ‖Q x‖ := by
  calc ‖coefficient Q k‖ ≤ ∫ x in A2.cube, ‖character (-k) x • Q x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in A2.cube, ‖Q x‖ := by simp only [norm_smul, (character_properties (-k)).1, one_mul]

theorem coefficient_decay : ∀ n : ℕ, ∀ Q : Coords → CSpace, ContDiff ℝ ∞ Q →
    periodicVector Q → ∃ B : ℝ, 0 ≤ B ∧ ∀ k, lambda k^(2*n) * ‖coefficient Q k‖ ≤ B := by
  intro n
  induction n with
  | zero =>
    intro Q _ _
    exact ⟨∫ x in A2.cube, ‖Q x‖, integral_nonneg (fun _ => norm_nonneg _),
      fun k => by simpa using coefficient_norm_le Q k⟩
  | succ n ih =>
    intro Q hQ hpQ
    obtain ⟨B, hB, hb⟩ := ih (shiftE Q) (shiftE_smooth Q hQ) (shiftE_periodic Q hQ hpQ)
    refine ⟨B, hB, fun k => ?_⟩
    have h := hb k
    rw [shiftE_coefficient Q hQ hpQ k, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (lambda_pos k).le 2)] at h
    calc lambda k ^ (2 * (n+1)) * ‖coefficient Q k‖ =
        lambda k ^ (2*n) * (lambda k ^ 2 * ‖coefficient Q k‖) := by ring
      _ ≤ B := h

theorem one_le_lambda' (k : Frequency) : 1 ≤ lambda k := by
  unfold lambda
  calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by have := kSq_nonneg k; nlinarith [Real.pi_pos])

theorem smooth_rapid (F : Coords → CSpace) (hF : ContDiff ℝ ∞ F) (hpF : periodicVector F)
    (m : ℕ) : Summable (fun k => lambda k ^ m * ‖coefficient F k‖) := by
  obtain ⟨B, hB, hb⟩ := coefficient_decay (m+3) F hF hpF
  apply (WeightKernel.B_hasSum.summable.mul_left B).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le m) (norm_nonneg _))
  intro k
  have hl := one_le_lambda' k
  have hl6 : 0 < lambda k ^ 6 := pow_pos (lambda_pos k) 6
  have hmaj := WeightKernel.kernel_majorant k
  have h1 : lambda k ^ m * ‖coefficient F k‖ ≤ B * (1 / lambda k ^ 6) := by
    rw [mul_one_div, le_div_iff₀ hl6]
    have hlm : 1 ≤ lambda k ^ m := one_le_pow₀ hl
    calc lambda k ^ m * ‖coefficient F k‖ * lambda k ^ 6
        ≤ lambda k ^ m * ‖coefficient F k‖ * lambda k ^ 6 * lambda k ^ m := by
          have : 0 ≤ lambda k ^ m * ‖coefficient F k‖ * lambda k ^ 6 := by positivity
          nlinarith
      _ = lambda k ^ (2 * (m+3)) * ‖coefficient F k‖ := by ring
      _ ≤ B := hb k
  exact h1.trans (mul_le_mul_of_nonneg_left hmaj hB)


                                                                
def complexifyCLM : Space →L[ℝ] CSpace :=
  ((EuclideanSpace.equiv (Fin 3) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (EuclideanSpace.proj j))

theorem complexify_eq (v : Space) : Statement.complexify v = complexifyCLM v := rfl

theorem fourier_bridge (v : Space → Space) (k : Frequency) :
    Statement.fourierCoefficient v k =
      A2.coefficient (fun x => Statement.complexify (v (coordinates.symm x))) k := by
                                                              
  unfold Statement.fourierCoefficient A2.coefficient Statement.cube A2.cube
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have he : -(2 * (Real.pi : ℂ) * Complex.I) *
      (∑ j : Fin 3, (k j : ℂ) * (x j : ℂ)) =
      (A2.phase (-k) x : ℂ) * Complex.I := by
    simp [A2.phase, Fin.sum_univ_succ]
    <;> push_cast
    <;> ring
  exact congrArg (fun c : ℂ => Complex.exp c • Statement.complexify (v (coordinates.symm x))) he

theorem coords_symm_single (j : Fin 3) :
    coordinates.symm (Pi.single j 1 : Coords) = EuclideanSpace.single j 1 := by
  have := coords_symm_add_single 0 j
  simpa using this


theorem h3_eq_lambda_smul (u : H3Vec) (k : Frequency) :
    u k = (((lambda k ^ 3 : ℝ) : ℂ)) • physicalCoefficient u k := by
  unfold physicalCoefficient
  have hn : (((lambda k^3 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 3 (ne_of_gt (lambda_pos k)))
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem coefficient_component (Q : Coords → CSpace) (hQ : Continuous Q) (k : Frequency)
    (j : Fin 3) : coefficient Q k j = ∫ x in A2.cube, character (-k) x * Q x j := by
  unfold coefficient
  have hi : IntegrableOn (fun x : Coords => character (-k) x • Q x) A2.cube :=
    ((character_properties (-k)).2.smul hQ).integrableOn_Icc
  have := (EuclideanSpace.proj j : CSpace →L[ℂ] ℂ).integral_comp_comm hi
  simpa using this.symm

theorem star_character (k : Frequency) (x : Coords) :
    star (character (-k) x) = character k x := by
  unfold character phase
  rw [show star (Complex.exp (((2 * Real.pi * ∑ j, ((-k) j : ℝ) * x j : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (star (((2 * Real.pi * ∑ j, ((-k) j : ℝ) * x j : ℝ) : ℂ) * Complex.I)) from
      (Complex.exp_conj _).symm]
  congr 1
  simp [Complex.conj_ofReal, Fin.sum_univ_succ]
  ring


theorem smooth_initial_core (v0 : Space → Space) (hv0 : SmoothDatum v0) :
    ∃ u0 : H3Vec, GoodCoefficients u0 ∧ A2.rapid u0 ∧ dataMatch v0 u0 := by
  classical
  set F : Coords → CSpace := fun x => complexifyCLM (v0 (coordinates.symm x)) with hFdef
  have hvc : ContDiff ℝ ∞ (fun x : Coords => v0 (coordinates.symm x)) :=
    hv0.smooth.comp coordinates.symm.contDiff
  have hF : ContDiff ℝ ∞ F := complexifyCLM.contDiff.comp hvc
  have hpF : periodicVector F := by
    intro x j
    simp only [hFdef]
    rw [coords_symm_add_single, hv0.periodic]
  obtain ⟨u, ⟨hcoef, _⟩, _⟩ := smooth_physical_roundtrip F hF hpF
  have hFF : (fun x => Statement.complexify (v0 (coordinates.symm x))) = F := rfl
  have hbr : ∀ k, Statement.fourierCoefficient v0 k = coefficient F k := by
    intro k; rw [fourier_bridge, hFF]
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  ·             
    have h0 : coefficient F 0 = 0 := by
      unfold coefficient
      have hc0 : ∀ x, character (-0) x = 1 := by intro x; simp [character, phase]
      simp only [hc0, one_smul, hFdef]
      have hi : IntegrableOn (fun x : Coords => v0 (coordinates.symm x)) A2.cube :=
        hvc.continuous.integrableOn_Icc
      rw [complexifyCLM.integral_comp_comm hi]
      have hm := hv0.mean_zero
      unfold Statement.cubeIntegral Statement.cube at hm
      unfold A2.cube
      rw [hm, map_zero]
    rw [h3_eq_lambda_smul u 0, hcoef 0, h0, smul_zero]
  ·           
    intro k j
    rw [h3_eq_lambda_smul u (-k), h3_eq_lambda_smul u k, lambda_neg, hcoef, hcoef]
    have hcomp : ∀ q : Frequency, coefficient F q j = ∫ x in A2.cube, character (-q) x * F x j :=
      fun q => coefficient_component F hF.continuous q j
    have hreal : ∀ x, star (F x j) = F x j := by
      intro x; simp [hFdef, complexifyCLM]
    show (((lambda k ^ 3 : ℝ) : ℂ)) * coefficient F (-k) j =
      star ((((lambda k ^ 3 : ℝ) : ℂ)) * coefficient F k j)
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hcomp, hcomp, ← Complex.star_def]
    congr 1
    rw [Complex.star_def, ← integral_conj]
    congr 1; funext x
    have h1 := star_character k x
    have h2 := hreal x
    rw [Complex.star_def] at h1 h2
    rw [map_mul, h1, h2, neg_neg]
  ·              
    intro k
    have hd : ∀ x, ∑ j : Fin 3, dirD F j x j = 0 := by
      intro x
      have hfd : HasFDerivAt F (complexifyCLM.comp
          ((fderiv ℝ v0 (coordinates.symm x)).comp
            (coordinates.symm : Coords ≃L[ℝ] Space).toContinuousLinearMap)) x := by
        have h1 := (hv0.smooth.differentiable (by simp) (coordinates.symm x)).hasFDerivAt
        have h2 := h1.comp x (coordinates.symm : Coords ≃L[ℝ] Space).hasFDerivAt
        exact complexifyCLM.hasFDerivAt.comp x h2
      have hdiv := hv0.divergence_zero (coordinates.symm x)
      simp only [dirD, hfd.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, coords_symm_single]
      simp only [complexifyCLM, ContinuousLinearMap.comp_apply]
      simp
      exact_mod_cast hdiv
    have hsum : ∑ j : Fin 3, coefficient (dirD F j) k j = 0 := by
      have hcj : ∀ j, coefficient (dirD F j) k j =
          ∫ x in A2.cube, character (-k) x * dirD F j x j :=
        fun j => coefficient_component _ (dirD_smooth F hF j).continuous k j
      simp only [hcj]
      have hint : ∀ j ∈ (Finset.univ : Finset (Fin 3)), IntegrableOn
          (fun x => character (-k) x * dirD F j x j) A2.cube := by
        intro j _
        exact ((character_properties (-k)).2.mul
          ((EuclideanSpace.proj j : CSpace →L[ℂ] ℂ).continuous.comp
            (dirD_smooth F hF j).continuous)).integrableOn_Icc
      rw [← integral_finset_sum _ hint]
      simp_rw [← Finset.mul_sum]
      simp [hd]
    have hD : ∀ j, coefficient (dirD F j) k j =
        ((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)) * coefficient F k j := by
      intro j
      rw [show coefficient (dirD F j) k = _ from physical_coefficient_derivative F hF hpF j k]
      rfl
    simp only [hD] at hsum
    have hne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hs2 : (2 * Real.pi : ℂ) * Complex.I * ∑ j : Fin 3, (k j : ℂ) * coefficient F k j = 0 := by
      rw [Finset.mul_sum]; rw [← hsum]; apply Finset.sum_congr rfl; intro j _; ring
    have hs3 : ∑ j : Fin 3, (k j : ℂ) * coefficient F k j = 0 :=
      (mul_eq_zero.1 hs2).resolve_left hne
    calc ∑ j : Fin 3, (k j : ℂ) * u k j
        = ((lambda k ^ 3 : ℝ) : ℂ) * ∑ j : Fin 3, (k j : ℂ) * coefficient F k j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          rw [h3_eq_lambda_smul u k, hcoef]
          show (k j : ℂ) * ((((lambda k ^ 3 : ℝ) : ℂ)) * coefficient F k j) = _
          ring
      _ = 0 := by rw [hs3, mul_zero]
  · intro m
    have := smooth_rapid F hF hpF m
    simpa only [hcoef] using this
  · intro k
    rw [hcoef, hbr]

end SmoothData

section CellEnergy

theorem norm_complexify (v : Space) : ‖complexifyCLM v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; congr 1; funext j
  simp [complexifyCLM]

theorem cell_l2_le_h3 (g : Space → Space) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x j, g (x + EuclideanSpace.single j 1) = g x) :
    Statement.cubeIntegral (fun x => ‖g x‖^2) ≤ Statement.sobolevSquare 3 g := by
  classical
  set F : Coords → CSpace := fun x => complexifyCLM (g (coordinates.symm x)) with hFdef
  have hgc : ContDiff ℝ ∞ (fun x : Coords => g (coordinates.symm x)) :=
    hg.comp coordinates.symm.contDiff
  have hF : ContDiff ℝ ∞ F := complexifyCLM.contDiff.comp hgc
  have hpF : A2.periodicVector F := by
    intro x j; simp only [hFdef]; rw [coords_symm_add_single, hp]
  obtain ⟨u, ⟨hcoef, hrec⟩, _⟩ := A2.smooth_physical_roundtrip F hF hpF
  have hpars := A2.cell_parseval u
  rw [hrec] at hpars
  have hL : Statement.cubeIntegral (fun x => ‖g x‖^2) = ∑' k, ‖A2.coefficient F k‖^2 := by
    unfold Statement.cubeIntegral
    simp_rw [hcoef] at hpars
    rw [← hpars]
    show (∫ x in A2.cube, _) = _
    congr 1; funext x
    simp only [hFdef, norm_complexify]
  have hbr : ∀ k, Statement.fourierCoefficient g k = A2.coefficient F k := by
    intro k; rw [fourier_bridge]; rfl
  rw [hL]
  unfold Statement.sobolevSquare
  simp_rw [hbr]
  obtain ⟨C, hC, hCb⟩ := coefficient_decay 0 F hF hpF
  have hs6 : Summable (fun k => lambda k ^ (2*3) * ‖A2.coefficient F k‖^2) := by
    apply ((smooth_rapid F hF hpF 6).mul_left C).of_nonneg_of_le
      (fun k => by have := (lambda_pos k).le; positivity)
    intro k
    have hc := hCb k
    simp only [pow_zero, one_mul, mul_zero] at hc
    have : 0 ≤ lambda k ^ 6 * ‖A2.coefficient F k‖ := by
      have := (lambda_pos k).le; positivity
    calc lambda k ^ (2*3) * ‖A2.coefficient F k‖^2
        = (lambda k ^ 6 * ‖A2.coefficient F k‖) * ‖A2.coefficient F k‖ := by ring
      _ ≤ (lambda k ^ 6 * ‖A2.coefficient F k‖) * C := mul_le_mul_of_nonneg_left hc this
      _ = C * (lambda k ^ 6 * ‖A2.coefficient F k‖) := by ring
  refine Summable.tsum_le_tsum (fun k => ?_) ?_ hs6
  · have hl : 1 ≤ lambda k ^ (2*3) := one_le_pow₀ (one_le_lambda' k)
    have := sq_nonneg ‖A2.coefficient F k‖
    nlinarith
  · exact hs6.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      have hl : 1 ≤ lambda k ^ (2*3) := one_le_pow₀ (one_le_lambda' k)
      have := sq_nonneg ‖A2.coefficient F k‖
      nlinarith)


theorem cube_volume : volume (Statement.cube) = 1 := by
  unfold Statement.cube
  rw [Real.volume_Icc_pi]; simp

theorem cell_shift_bound (G : Coords → Space) (hG : Continuous G) (a : Space) :
    Real.sqrt (∫ x in Statement.cube, ‖G x + a‖^2) ≤
      Real.sqrt (∫ x in Statement.cube, ‖G x‖^2) + ‖a‖ := by
  have hfin : volume (Statement.cube) ≠ ⊤ := by rw [cube_volume]; simp
  have hI : ∀ f : Coords → ℝ, Continuous f → IntegrableOn f Statement.cube := by
    intro f hf; unfold Statement.cube; exact hf.integrableOn_Icc
  have hn : Continuous fun x => ‖G x‖ := hG.norm
  have hn2 : Continuous fun x => ‖G x‖^2 := hn.pow 2
  set m := ∫ x in Statement.cube, ‖G x‖ with hm
  set S := ∫ x in Statement.cube, ‖G x‖^2 with hS
  have hm0 : 0 ≤ m := setIntegral_nonneg (by unfold Statement.cube; exact measurableSet_Icc)
    (fun x _ => norm_nonneg _)
  have hS0 : 0 ≤ S := setIntegral_nonneg (by unfold Statement.cube; exact measurableSet_Icc)
    (fun x _ => sq_nonneg _)
  have hconst : ∀ c : ℝ, (∫ x in Statement.cube, c) = c := by
    intro c; rw [setIntegral_const]; simp [Measure.real, cube_volume]
                      
  have hvar : m^2 ≤ S := by
    have h0 : 0 ≤ ∫ x in Statement.cube, (‖G x‖ - m)^2 :=
      setIntegral_nonneg (by unfold Statement.cube; exact measurableSet_Icc)
        (fun x _ => sq_nonneg _)
    have hexp : (fun x => (‖G x‖ - m)^2) =
        fun x => ‖G x‖^2 - (2*m) * ‖G x‖ + m^2 := by funext x; ring
    rw [hexp, integral_add (hI (fun x => ‖G x‖^2 - 2*m*‖G x‖) (by fun_prop))
        (hI (fun _ => m^2) continuous_const),
      integral_sub (hI _ hn2) (hI (fun x => 2*m*‖G x‖) (by fun_prop)), integral_const_mul,
      hconst] at h0
    nlinarith
  have hmS : m ≤ Real.sqrt S := Real.le_sqrt_of_sq_le hvar
  have hmono : (∫ x in Statement.cube, ‖G x + a‖^2) ≤
      ∫ x in Statement.cube, (‖G x‖^2 + (2*‖a‖) * ‖G x‖ + ‖a‖^2) := by
    apply setIntegral_mono (hI (fun x => ‖G x + a‖^2) (by fun_prop))
      (hI (fun x => ‖G x‖^2 + (2*‖a‖) * ‖G x‖ + ‖a‖^2) (by fun_prop))
    intro x
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (G x) a) 2
    calc ‖G x + a‖^2 ≤ (‖G x‖ + ‖a‖)^2 := h
      _ = _ := by ring
  rw [integral_add (hI (fun x => ‖G x‖^2 + 2*‖a‖*‖G x‖) (by fun_prop))
      (hI (fun _ => ‖a‖^2) continuous_const),
    integral_add (hI _ hn2) (hI (fun x => 2*‖a‖*‖G x‖) (by fun_prop)), integral_const_mul,
    hconst] at hmono
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
  have hle : (∫ x in Statement.cube, ‖G x + a‖^2) ≤ (Real.sqrt S + ‖a‖)^2 := by
    have : 2*‖a‖*m ≤ 2*‖a‖*Real.sqrt S := by
      have := norm_nonneg a; nlinarith
    nlinarith
  calc Real.sqrt (∫ x in Statement.cube, ‖G x + a‖^2) ≤ Real.sqrt ((Real.sqrt S + ‖a‖)^2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt S + ‖a‖ := Real.sqrt_sq (by positivity)

theorem pulled_cell_energy_core (w : Velocity) (hw : Smooth w) (hp : Statement.Periodic w)
    (Y : ℝ → Space) (W M : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hb : ∀ t ∈ times, hnorm 3 w t ≤ M)
    (hs : ∀ t ∈ times, ‖Statement.speed Y t‖ ≤ W) : ∀ t ∈ times,
    IntegrableOn (fun x : Coords => ‖pullVelocity w Y (coordinates.symm x,t)‖^2) Statement.cube ∧
      Real.sqrt (Statement.cubeIntegral (fun x => ‖pullVelocity w Y (x,t)‖^2)) ≤ W+M := by
  intro t ht
  set g : Space → Space := fun x => w (x,t) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    hw.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun x => ⟨mem_univ _, ht⟩)
  have hpg : ∀ x j, g (x + EuclideanSpace.single j 1) = g x :=
    fun x j => hp (x,t) ⟨mem_univ _, ht⟩ j
  set c := Y t
  set a := Statement.speed Y t
  set G : Coords → Space := fun x => g (coordinates.symm x - c) with hGdef
  have hGc : Continuous G := hg.continuous.comp (coordinates.symm.continuous.sub continuous_const)
  have hpull : ∀ x : Coords, pullVelocity w Y (coordinates.symm x, t) = G x + a := fun x => rfl
  constructor
  · simp only [hpull]
    unfold Statement.cube
    exact ((hGc.add continuous_const).norm.pow 2).integrableOn_Icc
  · have hcub : Statement.cubeIntegral (fun x => ‖pullVelocity w Y (x,t)‖^2) =
        ∫ x in Statement.cube, ‖G x + a‖^2 := by
      unfold Statement.cubeIntegral; rfl
    rw [hcub]
    refine (cell_shift_bound G hGc a).trans ?_
    have htr := (translation_isometry_core g hpg (-c) 3).2
    have hGS : (∫ x in Statement.cube, ‖G x‖^2) = Statement.cubeIntegral (fun x => ‖g x‖^2) := by
      rw [← htr]; unfold Statement.cubeIntegral
      congr 1
    rw [hGS]
    have h3 : Real.sqrt (Statement.cubeIntegral (fun x => ‖g x‖^2)) ≤ hnorm 3 w t := by
      unfold hnorm Statement.sobolevNorm
      exact Real.sqrt_le_sqrt (cell_l2_le_h3 g hg hpg)
    linarith [hb t ht, hs t ht]

end CellEnergy

section SlabForces

                                                                       
theorem fderivWithin_periodic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (hU : UniqueDiffOn ℝ S) (a : E)
    (hSa : ∀ w ∈ S, w + a ∈ S) (H : E → F) (hH : DifferentiableOn ℝ H S)
    (hp : ∀ w ∈ S, H (w + a) = H w) :
    ∀ z ∈ S, fderivWithin ℝ H S (z + a) = fderivWithin ℝ H S z := by
  intro z hz
  have h1 : HasFDerivWithinAt H (fderivWithin ℝ H S (z + a)) S (z + a) :=
    (hH (z + a) (hSa z hz)).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun w => H (w + a)) (fderivWithin ℝ H S (z + a)) S z := by
    have ht : HasFDerivWithinAt (fun w : E => w + a) (ContinuousLinearMap.id ℝ E) S z :=
      (hasFDerivAt_id z).add_const a |>.hasFDerivWithinAt
    have := h1.comp z ht (fun w hw => hSa w hw)
    simpa [Function.comp_def] using this
  have h3 : fderivWithin ℝ (fun w => H (w + a)) S z = fderivWithin ℝ H S z :=
    fderivWithin_congr (fun w hw => hp w hw) (hp z hz)
  rw [← h3, h2.fderivWithin (hU z hz)]

theorem slab_unique (T : ℝ) (hT : 0 < T) : UniqueDiffOn ℝ (slab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

theorem slabTimePartial_smooth (T : ℝ) (hT : 0 < T) (H : Velocity)
    (hH : ContDiffOn ℝ ∞ H (slab T)) : ContDiffOn ℝ ∞ (slabTimePartial T H) (slab T) := by
  have := (hH.fderivWithin (slab_unique T hT) (m := ∞) (by simp))
  exact this.clm_apply contDiffOn_const

theorem slabTimePartial_periodic (T : ℝ) (hT : 0 < T) (H : Velocity)
    (hH : ContDiffOn ℝ ∞ H (slab T)) (hp : PeriodicOn T H) :
    PeriodicOn T (slabTimePartial T H) := by
  intro z hz j
  have hSa : ∀ w ∈ slab T, w + (EuclideanSpace.single j 1, (0:ℝ)) ∈ slab T := by
    intro w hw; exact ⟨mem_univ _, by simpa using hw.2⟩
  have hpp : ∀ w ∈ slab T, H (w + (EuclideanSpace.single j 1, (0:ℝ))) = H w := by
    intro w hw
    have he : w + (EuclideanSpace.single j 1, (0:ℝ)) = (w.1 + EuclideanSpace.single j 1, w.2) := by
      ext <;> simp
    rw [he]; exact hp w hw j
  have := fderivWithin_periodic (slab T) (slab_unique T hT) _ hSa H
    (hH.differentiableOn (by simp)) hpp z hz
  unfold slabTimePartial slabDerivative
  have he : (z.1 + EuclideanSpace.single j 1, z.2) = z + (EuclideanSpace.single j 1, (0:ℝ)) := by
    ext <;> simp
  rw [he, this]

theorem iterate_slab (T : ℝ) (hT : 0 < T) (h : Velocity) (hs : ContDiffOn ℝ ∞ h (slab T))
    (hp : PeriodicOn T h) (n : ℕ) :
    ContDiffOn ℝ ∞ ((slabTimePartial T)^[n] h) (slab T) ∧
      PeriodicOn T ((slabTimePartial T)^[n] h) := by
  induction n with
  | zero => exact ⟨hs, hp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨slabTimePartial_smooth T hT _ ih.1, slabTimePartial_periodic T hT _ ih.1 ih.2⟩


                                                
def cellSlab (T : ℝ) : Set (Coords × ℝ) := univ ×ˢ Icc 0 T

theorem cellSlab_unique (T : ℝ) (hT : 0 < T) : UniqueDiffOn ℝ (cellSlab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

def JD (T : ℝ) (Φ : Coords × ℝ → CSpace) (j : Fin 3) : Coords × ℝ → CSpace :=
  fun p => fderivWithin ℝ Φ (cellSlab T) p (Pi.single j 1, 0)
def JE (T : ℝ) (Φ : Coords × ℝ → CSpace) : Coords × ℝ → CSpace :=
  fun p => Φ p - ∑ j : Fin 3, JD T (JD T Φ j) j p

def cellPeriodic (T : ℝ) (Φ : Coords × ℝ → CSpace) : Prop :=
  ∀ p ∈ cellSlab T, ∀ i : Fin 3, Φ (p + ((Pi.single i 1 : Coords), (0:ℝ))) = Φ p

theorem cellSlab_shift (T : ℝ) (i : Fin 3) :
    ∀ p ∈ cellSlab T, p + ((Pi.single i 1 : Coords), (0:ℝ)) ∈ cellSlab T := by
  intro p hp; exact ⟨mem_univ _, by simpa using hp.2⟩

theorem JD_smooth (T : ℝ) (hT : 0 < T) (Φ : Coords × ℝ → CSpace)
    (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T)) (j : Fin 3) : ContDiffOn ℝ ∞ (JD T Φ j) (cellSlab T) :=
  (hΦ.fderivWithin (cellSlab_unique T hT) (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem JD_periodic (T : ℝ) (hT : 0 < T) (Φ : Coords × ℝ → CSpace)
    (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T)) (hp : cellPeriodic T Φ) (j : Fin 3) :
    cellPeriodic T (JD T Φ j) := by
  intro p hpS i
  unfold JD
  rw [fderivWithin_periodic (cellSlab T) (cellSlab_unique T hT) _ (cellSlab_shift T i) Φ
    (hΦ.differentiableOn (by simp)) (fun w hw => hp w hw i) p hpS]

theorem JE_smooth (T : ℝ) (hT : 0 < T) (Φ : Coords × ℝ → CSpace)
    (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T)) : ContDiffOn ℝ ∞ (JE T Φ) (cellSlab T) := by
  unfold JE
  exact hΦ.sub (ContDiffOn.sum (fun j _ => JD_smooth T hT _ (JD_smooth T hT Φ hΦ j) j))

theorem JE_periodic (T : ℝ) (hT : 0 < T) (Φ : Coords × ℝ → CSpace)
    (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T)) (hp : cellPeriodic T Φ) : cellPeriodic T (JE T Φ) := by
  intro p hpS i
  unfold JE
  rw [hp p hpS i]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact JD_periodic T hT _ (JD_smooth T hT Φ hΦ j) (JD_periodic T hT Φ hΦ hp j) j p hpS i

theorem slice_fderiv (T : ℝ) (Φ : Coords × ℝ → CSpace) (hΦ : DifferentiableOn ℝ Φ (cellSlab T))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x v : Coords) :
    fderiv ℝ (fun y => Φ (y,t)) x v = fderivWithin ℝ Φ (cellSlab T) (x,t) (v,0) := by
  have h1 : HasFDerivWithinAt Φ (fderivWithin ℝ Φ (cellSlab T) (x,t)) (cellSlab T) (x,t) :=
    (hΦ (x,t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : Coords => (y,t)) (ContinuousLinearMap.inl ℝ Coords ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h3 := h1.comp x (h2.hasFDerivWithinAt (s := univ))
    (fun y _ => (⟨mem_univ _, ht⟩ : (y,t) ∈ cellSlab T))
  rw [hasFDerivWithinAt_univ] at h3
  have h4 : HasFDerivAt (fun y => Φ (y,t))
      (fderivWithin ℝ Φ (cellSlab T) (x, t) ∘SL ContinuousLinearMap.inl ℝ Coords ℝ) x := h3
  rw [h4.fderiv]
  rfl

theorem slice_smooth (T : ℝ) (Φ : Coords × ℝ → CSpace) (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T))
    (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (fun x => Φ (x,t)) :=
  hΦ.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun x => ⟨mem_univ _, ht⟩)

theorem slice_periodic (T : ℝ) (Φ : Coords × ℝ → CSpace) (hp : cellPeriodic T Φ)
    (t : ℝ) (ht : t ∈ Icc 0 T) : A2.periodicVector (fun x => Φ (x,t)) := by
  intro x i
  have := hp (x,t) ⟨mem_univ _, ht⟩ i
  simpa using this

theorem slice_shiftE (T : ℝ) (hT : 0 < T) (Φ : Coords × ℝ → CSpace)
    (hΦ : ContDiffOn ℝ ∞ Φ (cellSlab T)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    shiftE (fun x => Φ (x,t)) = fun x => JE T Φ (x,t) := by
  have hd1 : ∀ (Ψ : Coords × ℝ → CSpace), ContDiffOn ℝ ∞ Ψ (cellSlab T) → ∀ j,
      dirD (fun x => Ψ (x,t)) j = fun x => JD T Ψ j (x,t) := by
    intro Ψ hΨ j; funext x
    exact slice_fderiv T Ψ (hΨ.differentiableOn (by simp)) t ht x _
  funext x
  unfold shiftE JE
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hd1 Φ hΦ j, hd1 _ (JD_smooth T hT Φ hΦ j) j]

theorem slice_iterate (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ N : ℕ, ∀ Φ : Coords × ℝ → CSpace, ContDiffOn ℝ ∞ Φ (cellSlab T) →
      shiftE^[N] (fun x => Φ (x,t)) = fun x => (JE T)^[N] Φ (x,t) := by
  intro N
  induction N with
  | zero => intro Φ _; rfl
  | succ N ih =>
    intro Φ hΦ
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, slice_shiftE T hT Φ hΦ t ht]
    exact ih (JE T Φ) (JE_smooth T hT Φ hΦ)

theorem iterate_JE_smooth (T : ℝ) (hT : 0 < T) :
    ∀ N : ℕ, ∀ Φ : Coords × ℝ → CSpace, ContDiffOn ℝ ∞ Φ (cellSlab T) →
      ContDiffOn ℝ ∞ ((JE T)^[N] Φ) (cellSlab T) := by
  intro N
  induction N with
  | zero => intro Φ h; exact h
  | succ N ih => intro Φ hΦ; rw [Function.iterate_succ_apply]; exact ih _ (JE_smooth T hT Φ hΦ)

theorem coefficient_iterate : ∀ N : ℕ, ∀ Q : Coords → CSpace, ContDiff ℝ ∞ Q →
    A2.periodicVector Q → ∀ k, A2.coefficient (shiftE^[N] Q) k =
      (((lambda k ^ (2*N) : ℝ) : ℂ)) • A2.coefficient Q k := by
  intro N
  induction N with
  | zero => intro Q _ _ k; simp
  | succ N ih =>
    intro Q hQ hpQ k
    rw [Function.iterate_succ_apply, ih _ (shiftE_smooth Q hQ) (shiftE_periodic Q hQ hpQ) k,
      shiftE_coefficient Q hQ hpQ k, smul_smul]
    congr 1; push_cast; ring


theorem smooth_force_core (T : ℝ) (hT : 0 < T) (h : Velocity) (hh : SlabForce T h) :
    ∀ n m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Summable (fun k => lambda k^m * ‖projectedCoefficient ((slabTimePartial T)^[n] h) t k‖) ∧
      (∑' k, lambda k^m * ‖projectedCoefficient ((slabTimePartial T)^[n] h) t k‖) ≤ C := by
  intro n m
  obtain ⟨hHs, hHp⟩ := iterate_slab T hT h hh.smooth hh.periodic n
  set H := (slabTimePartial T)^[n] h with hHdef
  set Φ : Coords × ℝ → CSpace := fun p => complexifyCLM (H (coordinates.symm p.1, p.2)) with hΦdef
  have hψ : ContDiff ℝ ∞ (fun p : Coords × ℝ => ((coordinates.symm p.1 : Space), p.2)) :=
    (coordinates.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hΦs : ContDiffOn ℝ ∞ Φ (cellSlab T) :=
    complexifyCLM.contDiff.comp_contDiffOn
      (hHs.comp hψ.contDiffOn (fun p hp => ⟨mem_univ _, hp.2⟩))
  have hΦp : cellPeriodic T Φ := by
    intro p hp i
    simp only [hΦdef, Prod.fst_add, Prod.snd_add, add_zero]
    rw [coords_symm_add_single, hHp (coordinates.symm p.1, p.2) ⟨mem_univ _, hp.2⟩ i]
  set N := m + 3
  set Ψ := (JE T)^[N] Φ
  have hΨ : ContDiffOn ℝ ∞ Ψ (cellSlab T) := iterate_JE_smooth T hT N Φ hΦs
  have hK : IsCompact ((A2.cube : Set Coords) ×ˢ Icc (0:ℝ) T) := by
    unfold A2.cube; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn
    (hΨ.continuousOn.mono (fun p hp => ⟨mem_univ _, hp.2⟩))
  set B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B * (13/12 : ℝ)^3, by positivity, ?_⟩
  intro t ht
  set Q : Coords → CSpace := fun x => Φ (x,t) with hQdef
  have hQs : ContDiff ℝ ∞ Q := slice_smooth T Φ hΦs t ht
  have hQp : A2.periodicVector Q := slice_periodic T Φ hΦp t ht
  have hbr : ∀ k, Statement.fourierCoefficient (fun x => H (x,t)) k = A2.coefficient Q k := by
    intro k; rw [fourier_bridge]; rfl
  have hdec : ∀ k, lambda k ^ (2*N) * ‖A2.coefficient Q k‖ ≤ B := by
    intro k
    have hc := coefficient_iterate N Q hQs hQp k
    have hn : lambda k ^ (2*N) * ‖A2.coefficient Q k‖ = ‖A2.coefficient (shiftE^[N] Q) k‖ := by
      rw [hc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (lambda_pos k).le _)]
    rw [hn]
    refine (coefficient_norm_le _ k).trans ?_
    rw [slice_iterate T hT t ht N Φ hΦs]
    have hcont : Continuous fun x => ‖Ψ (x,t)‖ :=
      ((slice_smooth T Ψ hΨ t ht).continuous).norm
    calc (∫ x in A2.cube, ‖Ψ (x,t)‖) ≤ ∫ x in A2.cube, B := by
          apply setIntegral_mono_on (by unfold A2.cube; exact hcont.integrableOn_Icc)
            (by unfold A2.cube; exact continuous_const.integrableOn_Icc)
            (by unfold A2.cube; exact measurableSet_Icc)
          intro x hx
          exact (hB0 (x,t) ⟨hx, ht⟩).trans (le_max_left _ _)
      _ = B := by
          rw [setIntegral_const]
          have : volume (A2.cube) = 1 := cube_volume
          simp [Measure.real, this]
  have hterm : ∀ k, lambda k^m * ‖projectedCoefficient H t k‖ ≤ B * WeightKernel.B k := by
    intro k
    have hl := one_le_lambda' k
    have hl6 : 0 < lambda k ^ 6 := pow_pos (lambda_pos k) 6
    have hP : ‖projectedCoefficient H t k‖ ≤ ‖A2.coefficient Q k‖ := by
      unfold projectedCoefficient
      rw [hbr]
      exact lerayLinear_norm_le k _
    have hlm : 1 ≤ lambda k ^ m := one_le_pow₀ hl
    have h1 : lambda k ^ m * ‖A2.coefficient Q k‖ ≤ B * (1 / lambda k ^ 6) := by
      rw [mul_one_div, le_div_iff₀ hl6]
      calc lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6
          ≤ lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6 * lambda k ^ m := by
            have : 0 ≤ lambda k ^ m * ‖A2.coefficient Q k‖ * lambda k ^ 6 := by positivity
            nlinarith
        _ = lambda k ^ (2 * N) * ‖A2.coefficient Q k‖ := by ring
        _ ≤ B := hdec k
    calc lambda k^m * ‖projectedCoefficient H t k‖ ≤ lambda k^m * ‖A2.coefficient Q k‖ :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ B * (1 / lambda k ^ 6) := h1
      _ ≤ B * WeightKernel.B k := mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) hB
  have hsB := WeightKernel.B_hasSum.mul_left B
  have hsum : Summable (fun k => lambda k^m * ‖projectedCoefficient H t k‖) :=
    hsB.summable.of_nonneg_of_le (fun k => by have := (lambda_pos k).le; positivity) hterm
  refine ⟨hsum, ?_⟩
  calc (∑' k, lambda k^m * ‖projectedCoefficient H t k‖) ≤ ∑' k, B * WeightKernel.B k :=
        hsum.tsum_le_tsum hterm hsB.summable
    _ = B * (13/12 : ℝ)^3 := hsB.tsum_eq

end SlabForces

section TimeIntegrals
open Filter Topology
                                                                                   

theorem stepA_domain_uniqueDiffOn : UniqueDiffOn ℝ domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem stepA_timePartial_contDiffOn (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F domain) :
    ContDiffOn ℝ ∞ (Statement.timePartial F) domain := by
  have h := hF.fderivWithin stepA_domain_uniqueDiffOn (m := ∞) (by simp)
  exact h.clm_apply contDiffOn_const

theorem stepA_slice_hasDerivWithinAt (F : SpaceTime → Space) (hF : DifferentiableOn ℝ F domain)
    (x : Space) (r : ℝ) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun s => F (x, s)) (Statement.timePartial F (x, r)) (Ici 0) r := by
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F domain (x, r)) domain (x, r) :=
    (hF (x, r) ⟨mem_univ _, hr⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => ((x, s) : SpaceTime)) ((0 : Space), (1 : ℝ)) (Ici 0) r :=
    (hasDerivWithinAt_const r (Ici 0) x).prodMk (hasDerivWithinAt_id r (Ici 0))
  have h3 := h1.comp_hasDerivWithinAt r h2 (fun s hs => (⟨mem_univ _, hs⟩ : (x, s) ∈ domain))
  exact h3

theorem stepA_ext_continuous (F : SpaceTime → Space) (hc : ContinuousOn F domain) :
    Continuous (fun p : Coords × ℝ => F (coordinates.symm p.1, max p.2 0)) :=
  hc.comp_continuous (by fun_prop) (fun p => ⟨mem_univ _, mem_Ici.mpr (le_max_right _ _)⟩)

theorem stepA_param_continuous (F : SpaceTime → Space) (hc : ContinuousOn F domain) :
    Continuous (fun t : ℝ => ∫ x in Statement.cube, F (coordinates.symm x, max t 0)) := by
  have hK := stepA_ext_continuous F hc
  have : Continuous (Function.uncurry fun (t : ℝ) (x : Coords) => F (coordinates.symm x, max t 0)) :=
    hK.comp (continuous_snd.prodMk continuous_fst)
  exact continuous_parametric_integral_of_continuous this (isCompact_Icc)

theorem stepA_swap (K : Coords × ℝ → Space) (hK : Continuous K) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x in Statement.cube, ∫ r in (0:ℝ)..s, K (x, r)) =
      ∫ r in (0:ℝ)..s, ∫ x in Statement.cube, K (x, r) := by
  simp_rw [intervalIntegral.integral_of_le hs]
  apply integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcomp : IsCompact (Statement.cube ×ˢ Icc (0:ℝ) s) := isCompact_Icc.prod isCompact_Icc
  exact (hK.continuousOn.integrableOn_compact hcomp).mono_set
    (prod_mono subset_rfl Ioc_subset_Icc_self)

theorem stepA_ftc (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F domain) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x in Statement.cube, F (coordinates.symm x, s)) =
      (∫ x in Statement.cube, F (coordinates.symm x, 0)) +
        ∫ r in (0:ℝ)..s, ∫ x in Statement.cube,
          Statement.timePartial F (coordinates.symm x, max r 0) := by
  have hd : DifferentiableOn ℝ F domain := hF.differentiableOn (by simp)
  have hGc : ContinuousOn (Statement.timePartial F) domain :=
    (stepA_timePartial_contDiffOn F hF).continuousOn
  have hK := stepA_ext_continuous _ hGc
  have hpt : ∀ x : Coords, F (coordinates.symm x, s) - F (coordinates.symm x, 0) =
      ∫ r in (0:ℝ)..s, Statement.timePartial F (coordinates.symm x, max r 0) := by
    intro x
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
    · intro r hr
      exact (stepA_slice_hasDerivWithinAt F hd _ r hr.1).continuousWithinAt.mono Icc_subset_Ici_self
    · intro r hr
      have := (stepA_slice_hasDerivWithinAt F hd (coordinates.symm x) r hr.1.le).mono
        (Ioi_subset_Ici hr.1.le)
      rwa [max_eq_left hr.1.le]
    · exact (hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun x : Coords => F (coordinates.symm x, t)) Statement.cube := by
    intro t ht
    have : Continuous (fun x : Coords => F (coordinates.symm x, t)) :=
      hF.continuousOn.comp_continuous (by fun_prop) (fun p => ⟨mem_univ _, ht⟩)
    exact this.continuousOn.integrableOn_compact isCompact_Icc
  have h := stepA_swap _ hK s hs
  have key : (∫ x in Statement.cube, F (coordinates.symm x, s)) -
      (∫ x in Statement.cube, F (coordinates.symm x, 0)) =
        ∫ r in (0:ℝ)..s, ∫ x in Statement.cube,
          Statement.timePartial F (coordinates.symm x, max r 0) := by
    rw [← integral_sub (hint s hs) (hint 0 le_rfl)]
    simp_rw [hpt]
    exact h
  rw [← key, add_sub_cancel]

theorem cubeIntegral_time_hasDerivWithinAt (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F domain)
    (t : ℝ) (ht : t ∈ times) :
    HasDerivWithinAt (fun s => Statement.cubeIntegral (fun x => F (x,s)))
      (Statement.cubeIntegral (fun x => Statement.timePartial F (x,t))) times t := by
  have ht0 : 0 ≤ t := ht
  have hGc : ContinuousOn (Statement.timePartial F) domain :=
    (stepA_timePartial_contDiffOn F hF).continuousOn
  have hH := stepA_param_continuous _ hGc
  set H := fun r : ℝ => ∫ x in Statement.cube, Statement.timePartial F (coordinates.symm x, max r 0)
    with hHdef
  have hD : HasDerivAt (fun u => (∫ x in Statement.cube, F (coordinates.symm x, 0)) +
      ∫ r in (0:ℝ)..u, H r) (H t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable _ _)
      (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt).const_add _
  have hHt : H t = Statement.cubeIntegral (fun x => Statement.timePartial F (x,t)) := by
    simp only [hHdef, max_eq_left ht0]; rfl
  rw [← hHt]
  apply hD.hasDerivWithinAt.congr
  · intro s hs
    exact stepA_ftc F hF s hs
  · exact stepA_ftc F hF t ht0

theorem stepA_contDiffOn_nat (n : ℕ) : ∀ F : SpaceTime → Space, ContDiffOn ℝ ∞ F domain →
    ContDiffOn ℝ n (fun t => Statement.cubeIntegral (fun x => F (x,t))) times := by
  induction n with
  | zero =>
    intro F hF
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (cubeIntegral_time_hasDerivWithinAt F hF t ht).continuousWithinAt
  | succ n ih =>
    intro F hF
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (s := times) (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (cubeIntegral_time_hasDerivWithinAt F hF t ht).differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    apply (ih _ (stepA_timePartial_contDiffOn F hF)).congr
    intro t ht
    exact (cubeIntegral_time_hasDerivWithinAt F hF t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem cubeIntegral_time_contDiffOn (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F domain) :
    ContDiffOn ℝ ∞ (fun t => Statement.cubeIntegral (fun x => F (x,t))) times :=
  contDiffOn_infty.mpr fun n => stepA_contDiffOn_nat n F hF

end TimeIntegrals

section ForceDecay

theorem domain_unique : UniqueDiffOn ℝ domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem partial_smooth (j : Fin 3) (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain) :
    ContDiffOn ℝ ∞ (Statement.«partial» j G) domain :=
  (hG.fderivWithin domain_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem timePartial_smooth (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain) :
    ContDiffOn ℝ ∞ (Statement.timePartial G) domain :=
  (hG.fderivWithin domain_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem iterate_partial_smooth (j : Fin 3) : ∀ n : ℕ, ∀ G : SpaceTime → Space,
    ContDiffOn ℝ ∞ G domain → ContDiffOn ℝ ∞ ((Statement.«partial» j)^[n] G) domain := by
  intro n
  induction n with
  | zero => intro G h; exact h
  | succ n ih =>
    intro G hG; rw [Function.iterate_succ_apply']; exact partial_smooth j _ (ih G hG)

                                                 
theorem domain_slice_fderiv (G : SpaceTime → Space) (hG : DifferentiableOn ℝ G domain)
    (t : ℝ) (ht : t ∈ times) (x v : Space) :
    fderiv ℝ (fun y => G (y,t)) x v = fderivWithin ℝ G domain (x,t) (v,0) := by
  have h1 : HasFDerivWithinAt G (fderivWithin ℝ G domain (x,t)) domain (x,t) :=
    (hG (x,t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : Space => (y,t)) (ContinuousLinearMap.inl ℝ Space ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h3 := h1.comp x (h2.hasFDerivWithinAt (s := univ))
    (fun y _ => (⟨mem_univ _, ht⟩ : (y,t) ∈ domain))
  rw [hasFDerivWithinAt_univ] at h3
  have h4 : HasFDerivAt (fun y => G (y,t))
      (fderivWithin ℝ G domain (x, t) ∘SL ContinuousLinearMap.inl ℝ Space ℝ) x := h3
  rw [h4.fderiv]
  rfl

                                                                            
def cellSlice (G : SpaceTime → Space) (t : ℝ) (c : Space) : Coords → CSpace :=
  fun x => complexifyCLM (G (coordinates.symm x, t) - c)

theorem cellSlice_smooth (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain)
    (t : ℝ) (ht : t ∈ times) (c : Space) : ContDiff ℝ ∞ (cellSlice G t c) := by
  have h1 : ContDiff ℝ ∞ (fun y : Space => G (y,t)) :=
    hG.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun y => ⟨mem_univ _, ht⟩)
  exact complexifyCLM.contDiff.comp ((h1.comp coordinates.symm.contDiff).sub contDiff_const)

theorem cellSlice_periodic (G : SpaceTime → Space) (hp : Statement.Periodic G)
    (t : ℝ) (ht : t ∈ times) (c : Space) : A2.periodicVector (cellSlice G t c) := by
  intro x j
  simp only [cellSlice]
  rw [coords_symm_add_single, hp (coordinates.symm x, t) ⟨mem_univ _, ht⟩ j]

theorem dirD_cellSlice (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain)
    (t : ℝ) (ht : t ∈ times) (c : Space) (j : Fin 3) :
    dirD (cellSlice G t c) j = cellSlice (Statement.«partial» j G) t 0 := by
  funext x
  have hd : DifferentiableOn ℝ G domain := hG.differentiableOn (by simp)
  have h1 : DifferentiableAt ℝ (fun y : Space => G (y,t)) (coordinates.symm x) :=
    ((hG.comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun y => ⟨mem_univ _, ht⟩)).differentiable (by simp)) _
  have hF : HasFDerivAt (cellSlice G t c)
      (complexifyCLM.comp ((fderiv ℝ (fun y : Space => G (y,t)) (coordinates.symm x)).comp
        (coordinates.symm : Coords ≃L[ℝ] Space).toContinuousLinearMap)) x := by
    have h2 := (h1.hasFDerivAt.comp x (coordinates.symm : Coords ≃L[ℝ] Space).hasFDerivAt).sub_const c
    exact complexifyCLM.hasFDerivAt.comp x h2
  simp only [dirD, hF.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    coords_symm_single]
  rw [domain_slice_fderiv G hd t ht]
  simp [cellSlice, Statement.«partial», Statement.derivative, spatialDirection]


theorem iterate_dirD_cellSlice (G : SpaceTime → Space) (t : ℝ) (ht : t ∈ times) (j : Fin 3) :
    ∀ n : ℕ, ∀ G : SpaceTime → Space, ContDiffOn ℝ ∞ G domain → ∀ c : Space,
      (fun Q => dirD Q j)^[n+1] (cellSlice G t c) =
        cellSlice ((Statement.«partial» j)^[n+1] G) t 0 := by
  intro n
  induction n with
  | zero => intro G hG c; simp only [zero_add, Function.iterate_one]; exact dirD_cellSlice G hG t ht c j
  | succ n ih =>
    intro G hG c
    rw [Function.iterate_succ_apply, dirD_cellSlice G hG t ht c j,
      ih _ (partial_smooth j G hG) 0, ← Function.iterate_succ_apply]

theorem iterate_dirD_coefficient (j : Fin 3) (k : Frequency) : ∀ n : ℕ, ∀ Q : Coords → CSpace,
    ContDiff ℝ ∞ Q → A2.periodicVector Q →
      A2.coefficient ((fun Q => dirD Q j)^[n] Q) k =
        ((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ))^n • A2.coefficient Q k := by
  intro n
  induction n with
  | zero => intro Q _ _; simp
  | succ n ih =>
    intro Q hQ hpQ
    rw [Function.iterate_succ_apply, ih _ (dirD_smooth Q hQ j) (dirD_periodic Q hQ hpQ j),
      show A2.coefficient (dirD Q j) k = _ from A2.physical_coefficient_derivative Q hQ hpQ j k,
      smul_smul, pow_succ]

theorem cellSlice_integral_le (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain)
    (t : ℝ) (ht : t ∈ times) (c : Space) (ρ : ℝ)
    (hb : ∀ x : Space, ‖G (x,t) - c‖ ≤ ρ) :
    (∫ x in A2.cube, ‖cellSlice G t c x‖) ≤ ρ := by
  have hcont : Continuous fun x => ‖cellSlice G t c x‖ := (cellSlice_smooth G hG t ht c).continuous.norm
  calc (∫ x in A2.cube, ‖cellSlice G t c x‖) ≤ ∫ x in A2.cube, ρ := by
        apply setIntegral_mono_on (by unfold A2.cube; exact hcont.integrableOn_Icc)
          (by unfold A2.cube; exact continuous_const.integrableOn_Icc)
          (by unfold A2.cube; exact measurableSet_Icc)
        intro x _
        simp only [cellSlice, norm_complexify]
        exact hb _
    _ = ρ := by
        rw [setIntegral_const]
        have : volume (A2.cube) = 1 := cube_volume
        simp [Measure.real, this]

theorem four_pow_le (N : ℕ) (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d)^N ≤ 4^N * (a^N + b^N + c^N + d^N) := by
  set M := max (max a b) (max c d)
  have hM : a + b + c + d ≤ 4 * M := by
    have := le_max_left (max a b) (max c d); have := le_max_right (max a b) (max c d)
    have := le_max_left a b; have := le_max_right a b
    have := le_max_left c d; have := le_max_right c d
    linarith
  have hMN : M^N ≤ a^N + b^N + c^N + d^N := by
    have h0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y^N := fun y hy => pow_nonneg hy N
    rcases max_cases (max a b) (max c d) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    [rcases max_cases a b with ⟨h2, _⟩ | ⟨h2, _⟩; rcases max_cases c d with ⟨h2, _⟩ | ⟨h2, _⟩] <;>
    · simp only [M, h1, h2]
      nlinarith [h0 a ha, h0 b hb, h0 c hc, h0 d hd]
  calc (a + b + c + d)^N ≤ (4 * M)^N := pow_le_pow_left₀ (by positivity) hM N
    _ = 4^N * M^N := mul_pow _ _ _
    _ ≤ 4^N * (a^N + b^N + c^N + d^N) := mul_le_mul_of_nonneg_left hMN (by positivity)


theorem slice_coeff_decay (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain)
    (hp : Statement.Periodic G) (N : ℕ) (t : ℝ) (ht : t ∈ times) (c : Space) (ρ : ℝ)
    (h0 : ∀ x, ‖G (x,t) - c‖ ≤ ρ)
    (hN : ∀ j x, ‖(Statement.«partial» j)^[2*N+2] G (x,t)‖ ≤ ρ) (k : Frequency) :
    lambda k^(2*(N+1)) * ‖Statement.fourierCoefficient (fun x => G (x,t) - c) k‖ ≤
      4^(N+1) * (4 * ρ) := by
  set Q := cellSlice G t c with hQ
  have hQs := cellSlice_smooth G hG t ht c
  have hQp := cellSlice_periodic G hp t ht c
  have hbr : Statement.fourierCoefficient (fun x => G (x,t) - c) k = A2.coefficient Q k := by
    rw [fourier_bridge]; rfl
  rw [hbr]
  set a := ‖A2.coefficient Q k‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (h0 0)
  have hA : a ≤ ρ := (coefficient_norm_le Q k).trans (cellSlice_integral_le G hG t ht c ρ h0)
  set M := N + 1
  have hj : ∀ j : Fin 3, (((2*Real.pi)^2 * (k j : ℝ)^2))^M * a ≤ ρ := by
    intro j
    have hc := iterate_dirD_coefficient j k (2*N+2) Q hQs hQp
    have hn : ‖A2.coefficient ((fun Q => dirD Q j)^[2*N+2] Q) k‖ =
        (((2*Real.pi)^2 * (k j : ℝ)^2))^M * a := by
      rw [hc, norm_smul, norm_pow]
      have hω : ‖(2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)‖ = 2 * Real.pi * |(k j : ℝ)| := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
        have : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [this]; congr 1
        rw [show ((k j : ℤ) : ℂ) = (((k j : ℤ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs]
      rw [hω]
      have : (2 * Real.pi * |(k j : ℝ)|) ^ (2*N+2) = ((2*Real.pi)^2 * (k j : ℝ)^2)^M := by
        rw [show 2*N+2 = 2*M by omega, pow_mul, mul_pow, sq_abs]
      rw [this]
    rw [← hn]
    refine (coefficient_norm_le _ k).trans ?_
    rw [iterate_dirD_cellSlice G t ht j (2*N+1) G hG c]
    exact cellSlice_integral_le _ (iterate_partial_smooth j _ G hG) t ht 0 ρ
      (fun x => by simpa using hN j x)
  have hl : lambda k ^ 2 = 1 + (2*Real.pi)^2 * (k 0 : ℝ)^2 + (2*Real.pi)^2 * (k 1 : ℝ)^2 +
      (2*Real.pi)^2 * (k 2 : ℝ)^2 := by
    have := Real.sq_sqrt (show 0 ≤ 1 + 4 * Real.pi^2 * kSq k by
      have := kSq_nonneg k; positivity)
    change lambda k^2 = _ at this
    rw [this]; simp [kSq, Fin.sum_univ_succ]; ring
  have hpow : lambda k ^ (2*M) ≤ 4^M * (1 + ((2*Real.pi)^2 * (k 0 : ℝ)^2)^M +
      ((2*Real.pi)^2 * (k 1 : ℝ)^2)^M + ((2*Real.pi)^2 * (k 2 : ℝ)^2)^M) := by
    rw [pow_mul, hl]
    have := four_pow_le M 1 ((2*Real.pi)^2 * (k 0 : ℝ)^2) ((2*Real.pi)^2 * (k 1 : ℝ)^2)
      ((2*Real.pi)^2 * (k 2 : ℝ)^2) zero_le_one (by positivity) (by positivity) (by positivity)
    simpa using this
  have h4 : (0:ℝ) ≤ 4^M := by positivity
  calc lambda k ^ (2*M) * a ≤ 4^M * (1 + ((2*Real.pi)^2 * (k 0 : ℝ)^2)^M +
      ((2*Real.pi)^2 * (k 1 : ℝ)^2)^M + ((2*Real.pi)^2 * (k 2 : ℝ)^2)^M) * a :=
        mul_le_mul_of_nonneg_right hpow ha0
    _ = 4^M * (a + ((2*Real.pi)^2 * (k 0 : ℝ)^2)^M * a +
      ((2*Real.pi)^2 * (k 1 : ℝ)^2)^M * a + ((2*Real.pi)^2 * (k 2 : ℝ)^2)^M * a) := by ring
    _ ≤ 4^M * (4 * ρ) := by
        apply mul_le_mul_of_nonneg_left _ h4
        linarith [hj 0, hj 1, hj 2]

end ForceDecay

section ForceBudget
open Filter Topology

theorem cube_real_volume : volume.real (Statement.cube) = 1 := by
  simp [Measure.real, cube_volume]

theorem cubeIntegral_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Space → E) (C : ℝ) (hC : ∀ x, ‖G x‖ ≤ C) : ‖Statement.cubeIntegral G‖ ≤ C := by
  unfold Statement.cubeIntegral
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Statement.cube)
    (f := fun x => G (coordinates.symm x)) (by rw [cube_volume]; simp) (fun x _ => hC _)
  rwa [cube_real_volume, mul_one] at this

theorem cubeIntegral_const_sub (G : Space → Space) (hG : Continuous G) (c : Space) :
    Statement.cubeIntegral (fun x => G x - c) = Statement.cubeIntegral G - c := by
  unfold Statement.cubeIntegral
  rw [integral_sub (by unfold Statement.cube; exact (hG.comp coordinates.symm.continuous).integrableOn_Icc)
    (by unfold Statement.cube; exact continuous_const.integrableOn_Icc), setIntegral_const,
    cube_real_volume, one_smul]

theorem timePartial_centered (f : Velocity) (hf : ContDiffOn ℝ ∞ f domain) (z : SpaceTime)
    (hz : z ∈ domain) :
    Statement.timePartial (Statement.centeredForce f) z =
      Statement.timePartial f z - Statement.cubeIntegral (fun x => Statement.timePartial f (x, z.2)) := by
  have hm := cubeIntegral_time_hasDerivWithinAt f hf z.2 hz.2
  have hd1 : DifferentiableWithinAt ℝ f domain z := (hf.differentiableOn (by simp)) z hz
  have hm2 : HasFDerivWithinAt (fun w : SpaceTime => Statement.meanForce f w.2)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (Statement.cubeIntegral (fun x => Statement.timePartial f (x, z.2)))).comp
        (ContinuousLinearMap.snd ℝ Space ℝ)) domain z := by
    have := hm.hasFDerivWithinAt.comp z (hasFDerivAt_snd.hasFDerivWithinAt (s := domain))
      (fun w hw => hw.2)
    exact this
  have hs : HasFDerivWithinAt (fun w => f w - Statement.meanForce f w.2) _ domain z :=
    hd1.hasFDerivWithinAt.sub hm2
  show (fderivWithin ℝ (fun w => f w - Statement.meanForce f w.2) domain z) timeDirection = _
  rw [hs.fderivWithin (domain_unique z hz)]
  simp [timeDirection, Statement.timePartial, Statement.derivative]


theorem coef_continuousOn (G : SpaceTime → Space) (hG : ContinuousOn G domain) (c : ℝ → Space)
    (hc : ContinuousOn c times) (k : Frequency) :
    ContinuousOn (fun t => Statement.fourierCoefficient (fun x => G (x,t) - c t) k) times := by
  have hext := stepA_ext_continuous G hG
  have hcm : Continuous fun t : ℝ => c (max t 0) :=
    hc.comp_continuous (continuous_id.max continuous_const) (fun t => mem_Ici.mpr (le_max_right _ _))
  let H : ℝ → Coords → CSpace := fun t x =>
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (∑ j : Fin 3, (k j : ℂ) * (x j : ℂ))) •
      Statement.complexify (G (coordinates.symm x, max t 0) - c (max t 0))
  have hH : Continuous (Function.uncurry H) := by
    simp only [H, complexify_eq]
    refine Continuous.smul (f := fun p : ℝ × Coords =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (∑ j : Fin 3, (k j : ℂ) * (p.2 j : ℂ)))) ?_ ?_
    · fun_prop
    · exact complexifyCLM.continuous.comp ((hext.comp (continuous_snd.prodMk continuous_fst)).sub
        (hcm.comp continuous_fst))
  have hI : Continuous fun t => ∫ x in Statement.cube, H t x :=
    continuous_parametric_integral_of_continuous hH (by unfold Statement.cube; exact isCompact_Icc)
  refine hI.continuousOn.congr ?_
  intro t ht
  have : max t 0 = t := max_eq_left ht
  simp only [H, this, Statement.fourierCoefficient]

                                                       
theorem sobolev_from_decay (a : Frequency → ℝ) (ha : ∀ k, 0 ≤ a k) (M r : ℕ) (hr : 2*r + 6 ≤ 4*M)
    (A : ℝ) (hA : ∀ k, lambda k ^ (2*M) * a k ≤ A) :
    Summable (fun k => lambda k ^ (2*r) * a k ^ 2) ∧
      (∑' k, lambda k ^ (2*r) * a k ^ 2) ≤ A^2 * (13/12 : ℝ)^3 ∧
      (∀ k, lambda k ^ (2*r) * a k ^ 2 ≤ A^2 * WeightKernel.B k) := by
  have hterm : ∀ k, lambda k ^ (2*r) * a k ^ 2 ≤ A^2 * WeightKernel.B k := by
    intro k
    have hl := one_le_lambda' k
    have hl0 : 0 < lambda k := lambda_pos k
    have hmaj := WeightKernel.kernel_majorant k
    have hA0 : 0 ≤ lambda k ^ (2*M) * a k := mul_nonneg (pow_nonneg hl0.le _) (ha k)
    have hsq : (lambda k ^ (2*M) * a k)^2 ≤ A^2 := pow_le_pow_left₀ hA0 (hA k) 2
    have h6 : 0 < lambda k ^ 6 := pow_pos hl0 6
                                  
    have hp : lambda k ^ (2*r) * lambda k ^ 6 ≤ lambda k ^ (4*M) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hl (by omega)
    have h1 : lambda k ^ (2*r) * a k ^ 2 * lambda k ^ 6 ≤ A^2 := by
      calc lambda k ^ (2*r) * a k ^ 2 * lambda k ^ 6
          = (lambda k ^ (2*r) * lambda k ^ 6) * a k ^ 2 := by ring
        _ ≤ lambda k ^ (4*M) * a k ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
        _ = (lambda k ^ (2*M) * a k)^2 := by rw [show 4*M = 2*M + 2*M by ring, pow_add]; ring
        _ ≤ A^2 := hsq
    have h2 : lambda k ^ (2*r) * a k ^ 2 ≤ A^2 * (1 / lambda k ^ 6) := by
      rw [mul_one_div, le_div_iff₀ h6]; exact h1
    exact h2.trans (mul_le_mul_of_nonneg_left hmaj (sq_nonneg A))
  have hsB := WeightKernel.B_hasSum.mul_left (A^2)
  have hs : Summable (fun k => lambda k ^ (2*r) * a k ^ 2) :=
    hsB.summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _)
      (sq_nonneg _)) hterm
  exact ⟨hs, (hs.tsum_le_tsum hterm hsB.summable).trans_eq hsB.tsum_eq, hterm⟩


theorem timePartial_periodic (f : Velocity) (hf : ContDiffOn ℝ ∞ f domain)
    (hp : Statement.Periodic f) : Statement.Periodic (Statement.timePartial f) := by
  intro z hz j
  have hSa : ∀ w ∈ domain, w + (EuclideanSpace.single j 1, (0:ℝ)) ∈ domain := by
    intro w hw; exact ⟨mem_univ _, by simpa using hw.2⟩
  have hpp : ∀ w ∈ domain, f (w + (EuclideanSpace.single j 1, (0:ℝ))) = f w := by
    intro w hw
    have he : w + (EuclideanSpace.single j 1, (0:ℝ)) = (w.1 + EuclideanSpace.single j 1, w.2) := by
      ext <;> simp
    rw [he]; exact hp w hw j
  have := fderivWithin_periodic domain domain_unique _ hSa f (hf.differentiableOn (by simp)) hpp z hz
  unfold Statement.timePartial Statement.derivative
  have he : (z.1 + EuclideanSpace.single j 1, z.2) = z + (EuclideanSpace.single j 1, (0:ℝ)) := by
    ext <;> simp
  rw [he, this]

def decayIndex (j : Fin 3) : Fin 3 → ℕ := fun i => if i = j then 16 else 0

theorem mixed_decayIndex (j : Fin 3) (m : ℕ) (f : Velocity) :
    Statement.mixedPartial (decayIndex j) m f =
      (Statement.«partial» j)^[16] (Statement.timePartial^[m] f) := by
  fin_cases j <;> simp [Statement.mixedPartial, decayIndex]

theorem mixed_zero (m : ℕ) (f : Velocity) :
    Statement.mixedPartial (fun _ => 0) m f = Statement.timePartial^[m] f := by
  simp [Statement.mixedPartial]


theorem B_nonneg' (k : Frequency) : 0 ≤ WeightKernel.B k := by
  unfold WeightKernel.B
  have := WeightKernel.b_nonneg (k 0); have := WeightKernel.b_nonneg (k 1); have := WeightKernel.b_nonneg (k 2)
  positivity

def rho0 (t : ℝ) : ℝ := (1 + |t|) ^ (-(2:ℝ))

theorem rho0_pos (t : ℝ) : 0 < rho0 t := by unfold rho0; positivity

theorem rho0_le_one (t : ℝ) : rho0 t ≤ 1 := by
  unfold rho0
  apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)

theorem budget_package (G : SpaceTime → Space) (hG : ContDiffOn ℝ ∞ G domain)
    (hp : Statement.Periodic G) (c : ℝ → Space) (hc : ContinuousOn c times) (K : ℝ)
    (h0 : ∀ t ∈ times, ∀ x, ‖G (x,t) - c t‖ ≤ K * rho0 t)
    (hN : ∀ t ∈ times, ∀ j x, ‖(Statement.«partial» j)^[16] G (x,t)‖ ≤ K * rho0 t)
    (r : ℕ) (hr : r ≤ 7) :
    (∀ t ∈ times, Summable (fun k => lambda k ^ (2*r) *
        ‖Statement.fourierCoefficient (fun x => G (x,t) - c t) k‖ ^ 2)) ∧
    (∀ t ∈ times, Statement.sobolevNorm r (fun x => G (x,t) - c t) ≤
        (4^8 * (4 * K) * Real.sqrt ((13/12 : ℝ)^3)) * rho0 t) ∧
    ContinuousOn (fun t => Statement.sobolevNorm r (fun x => G (x,t) - c t)) times := by
  set A := 4^8 * (4 * K) with hAdef
  have hK : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (h0 0 (show (0:ℝ) ∈ times from le_refl (0:ℝ)) 0)
    have h2 := rho0_pos 0
    by_contra hneg
    nlinarith
  have hdec : ∀ t ∈ times, ∀ k, lambda k ^ (2*8) *
      ‖Statement.fourierCoefficient (fun x => G (x,t) - c t) k‖ ≤ A * rho0 t := by
    intro t ht k
    have := slice_coeff_decay G hG hp 7 t ht (c t) (K * rho0 t) (h0 t ht) (hN t ht) k
    calc _ ≤ 4 ^ (7 + 1) * (4 * (K * rho0 t)) := this
      _ = A * rho0 t := by rw [hAdef]; ring
  have hpk : ∀ t ∈ times, _ := fun t ht => sobolev_from_decay
    (fun k => ‖Statement.fourierCoefficient (fun x => G (x,t) - c t) k‖) (fun _ => norm_nonneg _)
    8 r (by omega) (A * rho0 t) (hdec t ht)
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  refine ⟨fun t ht => (hpk t ht).1, ?_, ?_⟩
  · intro t ht
    unfold Statement.sobolevNorm Statement.sobolevSquare
    have h1 := (hpk t ht).2.1
    calc Real.sqrt _ ≤ Real.sqrt ((A * rho0 t)^2 * (13/12 : ℝ)^3) := Real.sqrt_le_sqrt h1
      _ = A * rho0 t * Real.sqrt ((13/12 : ℝ)^3) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hA0 (rho0_pos t).le)]
      _ = _ := by ring
  · unfold Statement.sobolevNorm Statement.sobolevSquare
    apply Real.continuous_sqrt.comp_continuousOn
    apply continuousOn_tsum (u := fun k => A^2 * WeightKernel.B k)
    · intro k
      have hcf := coef_continuousOn G hG.continuousOn c hc k
      exact (continuousOn_const.mul ((hcf.norm).pow 2))
    · exact (WeightKernel.B_hasSum.summable.mul_left _)
    · intro k t ht
      have h3 := (hpk t ht).2.2 k
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (lambda_pos k).le _)
        (sq_nonneg _))]
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (B_nonneg' k))
      have := rho0_le_one t
      have := rho0_pos t
      have : A * rho0 t ≤ A := by nlinarith
      exact pow_le_pow_left₀ (by positivity) this 2


theorem clay_force_core (f : Velocity) (hf : Statement.ForceAdmissible f) :
    Statement.BudgetWellDefined f ∧ 0 ≤ Statement.forceSize f ∧
      ContDiffOn ℝ ∞ (Statement.meanForce f) times ∧ GlobalForce (Statement.centeredForce f) ∧
      (∀ t ∈ times, Statement.gNorm f 7 t ≤ Statement.forceSize f) := by
  have hfs : ContDiffOn ℝ ∞ f domain := hf.force_smooth
  have hfp := hf.force_periodic
  set ft := Statement.timePartial f with hftdef
  have hfts : ContDiffOn ℝ ∞ ft domain := timePartial_smooth f hfs
  have hftp : Statement.Periodic ft := timePartial_periodic f hfs hfp
  have hmean : ContDiffOn ℝ ∞ (Statement.meanForce f) times := cubeIntegral_time_contDiffOn f hfs
  set m' : ℝ → Space := fun t => Statement.cubeIntegral (fun x => ft (x,t)) with hm'def
  have hm' : ContinuousOn m' times := (cubeIntegral_time_contDiffOn ft hfts).continuousOn
                                             
  obtain ⟨C0, hC0, hb0⟩ := hf.force_decay (fun _ => 0) 0 2 (by norm_num)
  obtain ⟨D0, hD0, hd0⟩ := hf.force_decay (fun _ => 0) 1 2 (by norm_num)
  choose Cs hCs hbs using fun j : Fin 3 => hf.force_decay (decayIndex j) 0 2 (by norm_num)
  choose Ds hDs hds using fun j : Fin 3 => hf.force_decay (decayIndex j) 1 2 (by norm_num)
  set K := 2*C0 + 2*D0 + (∑ j, Cs j) + ∑ j, Ds j with hKdef
  have hsC : ∀ j, Cs j ≤ ∑ i, Cs i := fun j =>
    Finset.single_le_sum (fun i _ => (hCs i).le) (Finset.mem_univ j)
  have hsD : ∀ j, Ds j ≤ ∑ i, Ds i := fun j =>
    Finset.single_le_sum (fun i _ => (hDs i).le) (Finset.mem_univ j)
  have hsC0 : 0 ≤ ∑ i, Cs i := Finset.sum_nonneg (fun i _ => (hCs i).le)
  have hsD0 : 0 ≤ ∑ i, Ds i := Finset.sum_nonneg (fun i _ => (hDs i).le)
  have hCs' : ∀ j, 0 < Cs j := hCs
  have hDs' : ∀ j, 0 < Ds j := hDs
  have hCj : ∀ j, Cs j ≤ K := fun j => by linarith [hsC j]
  have hDj : ∀ j, Ds j ≤ K := fun j => by linarith [hsD j]
  have hC0K : 2*C0 ≤ K := by linarith
  have hD0K : 2*D0 ≤ K := by linarith
  have hmem : ∀ t ∈ times, ∀ x : Space, (x,t) ∈ domain := fun t ht x => ⟨mem_univ _, ht⟩
                 
  have hf0 : ∀ t ∈ times, ∀ x, ‖f (x,t)‖ ≤ C0 * rho0 t := by
    intro t ht x
    have := hb0 (x,t) (hmem t ht x)
    rwa [mixed_zero, Function.iterate_zero, id] at this
  have hft0 : ∀ t ∈ times, ∀ x, ‖ft (x,t)‖ ≤ D0 * rho0 t := by
    intro t ht x
    have := hd0 (x,t) (hmem t ht x)
    rwa [mixed_zero, Function.iterate_one] at this
  have hfN : ∀ t ∈ times, ∀ j x, ‖(Statement.«partial» j)^[16] f (x,t)‖ ≤ K * rho0 t := by
    intro t ht j x
    have := hbs j (x,t) (hmem t ht x)
    rw [mixed_decayIndex, Function.iterate_zero, id] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hCj j) (rho0_pos t).le)
  have hftN : ∀ t ∈ times, ∀ j x, ‖(Statement.«partial» j)^[16] ft (x,t)‖ ≤ K * rho0 t := by
    intro t ht j x
    have := hds j (x,t) (hmem t ht x)
    rw [mixed_decayIndex, Function.iterate_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hDj j) (rho0_pos t).le)
  have hcf0 : ∀ t ∈ times, ∀ x, ‖f (x,t) - Statement.meanForce f t‖ ≤ K * rho0 t := by
    intro t ht x
    have h1 := hf0 t ht x
    have h2 : ‖Statement.meanForce f t‖ ≤ C0 * rho0 t :=
      cubeIntegral_norm_le _ _ (fun y => hf0 t ht y)
    have := norm_sub_le (f (x,t)) (Statement.meanForce f t)
    have := rho0_pos t
    nlinarith
  have hcft0 : ∀ t ∈ times, ∀ x, ‖ft (x,t) - m' t‖ ≤ K * rho0 t := by
    intro t ht x
    have h1 := hft0 t ht x
    have h2 : ‖m' t‖ ≤ D0 * rho0 t := cubeIntegral_norm_le _ _ (fun y => hft0 t ht y)
    have := norm_sub_le (ft (x,t)) (m' t)
    have := rho0_pos t
    nlinarith
  have hpkg := fun r (hr : r ≤ 7) => budget_package f hfs hfp (Statement.meanForce f)
    hmean.continuousOn K hcf0 hfN r hr
  have hpkt := fun r (hr : r ≤ 7) => budget_package ft hfts hftp m' hm' K hcft0 hftN r hr
                        
  have hcent : ∀ t, (fun x => Statement.centeredForce f (x,t)) =
      fun x => f (x,t) - Statement.meanForce f t := fun t => rfl
  have htcent : ∀ t ∈ times, (fun x => Statement.timePartial (Statement.centeredForce f) (x,t)) =
      fun x => ft (x,t) - m' t := by
    intro t ht; funext x
    exact timePartial_centered f hfs (x,t) (hmem t ht x)
  have hgN : ∀ t, Statement.gNorm f 7 t =
      Statement.sobolevNorm 7 (fun x => f (x,t) - Statement.meanForce f t) := fun t => rfl
  have hgtN : ∀ t ∈ times, Statement.gtNorm f 5 t =
      Statement.sobolevNorm 5 (fun x => ft (x,t) - m' t) := by
    intro t ht; unfold Statement.gtNorm; rw [htcent t ht]
  set A' := 4^8 * (4 * K) * Real.sqrt ((13/12 : ℝ)^3) with hA'def
  have hK0 : 0 ≤ K := by linarith
  have hA'0 : 0 ≤ A' := by positivity
  have hgb : ∀ t ∈ times, Statement.gNorm f 7 t ≤ A' * rho0 t := fun t ht => by
    rw [hgN]; exact (hpkg 7 le_rfl).2.1 t ht
  have hgtb : ∀ t ∈ times, Statement.gtNorm f 5 t ≤ A' * rho0 t := fun t ht => by
    rw [hgtN t ht]; exact (hpkt 5 (by norm_num)).2.1 t ht
  have hgc : ContinuousOn (Statement.gNorm f 7) times := (hpkg 7 le_rfl).2.2.congr (fun t _ => hgN t)
  have hgtc : ContinuousOn (Statement.gtNorm f 5) times :=
    (hpkt 5 (by norm_num)).2.2.congr (fun t ht => hgtN t ht)
  have hmaj : IntegrableOn (fun t : ℝ => A' * rho0 t) times := by
    have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).const_mul A'
    simpa [rho0, Real.norm_eq_abs] using this.integrableOn
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g times → (∀ t ∈ times, 0 ≤ g t) →
      (∀ t ∈ times, g t ≤ A' * rho0 t) → IntegrableOn g times := by
    intro g hgc' hg0 hgb'
    refine hmaj.mono' (hgc'.aestronglyMeasurable measurableSet_Ici) ?_
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 t ht)]; exact hgb' t ht
  have hg0 : ∀ t, 0 ≤ Statement.gNorm f 7 t := fun t => Real.sqrt_nonneg _
  have hgt0 : ∀ t, 0 ≤ Statement.gtNorm f 5 t := fun t => Real.sqrt_nonneg _
  have hbdd : BddAbove ((Statement.gNorm f 7) '' times) := by
    refine ⟨A', ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have := hgb t ht; have := rho0_le_one t; have := rho0_pos t
    nlinarith
  have hI1 : IntegrableOn (Statement.gNorm f 7) times :=
    hint _ hgc (fun t _ => hg0 t) hgb
  have hI2 : IntegrableOn (Statement.gtNorm f 5) times :=
    hint _ hgtc (fun t _ => hgt0 t) hgtb
  have hi1 : 0 ≤ ∫ t in times, Statement.gNorm f 7 t :=
    setIntegral_nonneg measurableSet_Ici (fun t _ => hg0 t)
  have hi2 : 0 ≤ ∫ t in times, Statement.gtNorm f 5 t :=
    setIntegral_nonneg measurableSet_Ici (fun t _ => hgt0 t)
  have hsup : ∀ t ∈ times, Statement.gNorm f 7 t ≤ sSup ((Statement.gNorm f 7) '' times) :=
    fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  have hfs0 : 0 ≤ Statement.forceSize f := by
    unfold Statement.forceSize
    have := (hg0 0).trans (hsup 0 (show (0:ℝ) ∈ times from le_refl (0:ℝ)))
    linarith
  refine ⟨⟨?_, ?_, hbdd, hI1, hI2⟩, hfs0, hmean, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht r hr
    rw [hcent]; exact (hpkg r hr).1 t ht
  · intro t ht
    rw [htcent t ht]
    have := (hpkt 5 (by norm_num)).1 t ht
    simpa using this
  · exact hfs.sub (hmean.comp contDiff_snd.contDiffOn (fun z hz => hz.2))
  · intro z hz j
    show f (z.1 + EuclideanSpace.single j 1, z.2) - Statement.meanForce f z.2 =
      f z - Statement.meanForce f z.2
    rw [hfp z hz j]
  · intro t ht
    show Statement.cubeIntegral (fun x => f (x,t) - Statement.meanForce f t) = 0
    have hcs : Continuous fun x : Space => f (x,t) :=
      (hfs.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun x => hmem t ht x)).continuous
    rw [cubeIntegral_const_sub _ hcs]
    simp [Statement.meanForce]
  · intro t ht
    unfold Statement.forceSize
    linarith [hsup t ht]

end ForceBudget

section Uniqueness
open Filter Topology
open scoped BigOperators
                                                                      

theorem stepC_slice_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : SpaceTime → E) (hF : DifferentiableOn ℝ F (slab T)) (t : ℝ)
    (ht : t ∈ Icc 0 T) (y : Coords) :
    HasFDerivAt (fun y' : Coords => F (coordinates.symm y', t))
      ((fderivWithin ℝ F (slab T) (coordinates.symm y, t)).comp
        ((coordinates.symm.toContinuousLinearMap).prod 0)) y := by
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F (slab T) (coordinates.symm y, t)) (slab T)
      (coordinates.symm y, t) := (hF _ ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y' : Coords => ((coordinates.symm y', t) : SpaceTime))
      ((coordinates.symm.toContinuousLinearMap).prod 0) y :=
    (coordinates.symm.hasFDerivAt (x := y)).prodMk (hasFDerivAt_const t y)
  have h3 := h1.comp y (h2.hasFDerivWithinAt (s := univ))
    (fun y' _ => (⟨mem_univ _, ht⟩ : (coordinates.symm y', t) ∈ slab T))
  rwa [hasFDerivWithinAt_univ] at h3

theorem stepC_scalar_D (T : ℝ) (F : SpaceTime → ℝ) (hF : DifferentiableOn ℝ F (slab T)) (t : ℝ)
    (ht : t ∈ Icc 0 T) (y : Coords) (i : Fin 3) :
    fderiv ℝ (fun y' : Coords => F (coordinates.symm y', t)) y (Pi.single i 1) =
      slabPartial T i F (coordinates.symm y, t) := by
  rw [(stepC_slice_hasFDerivAt T F hF t ht y).fderiv]
  simp [slabPartial, slabDerivative, spatialDirection, coords_symm_single]

theorem stepC_comp_D (T : ℝ) (F : SpaceTime → Space) (hF : DifferentiableOn ℝ F (slab T)) (t : ℝ)
    (ht : t ∈ Icc 0 T) (y : Coords) (i k : Fin 3) :
    fderiv ℝ (fun y' : Coords => F (coordinates.symm y', t) k) y (Pi.single i 1) =
      slabPartial T i F (coordinates.symm y, t) k := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).comp y
    (stepC_slice_hasFDerivAt T F hF t ht y)
  rw [show (fun y' : Coords => F (coordinates.symm y', t) k) =
    (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ (fun y' : Coords => F (coordinates.symm y', t)) from rfl,
    h.fderiv]
  simp [slabPartial, slabDerivative, spatialDirection, coords_symm_single]

theorem stepC_slice_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F (slab T)) (t : ℝ)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (fun y : Coords => F (coordinates.symm y, t)) :=
  hF.comp_contDiff (coordinates.symm.contDiff.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)

theorem stepC_comp_smooth (T : ℝ) (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F (slab T)) (t : ℝ)
    (ht : t ∈ Icc 0 T) (k : Fin 3) : ContDiff ℝ ∞ (fun y : Coords => F (coordinates.symm y, t) k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (stepC_slice_smooth T F hF t ht)

theorem stepC_slice_periodic {E : Type*} (T : ℝ) (F : SpaceTime → E) (hp : PeriodicOn T F)
    (t : ℝ) (ht : t ∈ Icc 0 T) (y : Coords) (i : Fin 3) :
    F (coordinates.symm (y + Pi.single i 1), t) = F (coordinates.symm y, t) := by
  rw [coords_symm_add_single]
  exact hp (coordinates.symm y, t) ⟨mem_univ _, ht⟩ i

theorem stepC_partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 < T) (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F (slab T)) (j : Fin 3) :
    ContDiffOn ℝ ∞ (slabPartial T j F) (slab T) :=
  (hF.fderivWithin (slab_unique T hT) (m := ∞) (by simp)).clm_apply contDiffOn_const

                                                        
theorem stepC_D_periodic (a : Coords → ℝ) (ha : ∀ y i, a (y + Pi.single i 1) = a y)
    (y : Coords) (i j : Fin 3) :
    fderiv ℝ a (y + Pi.single i 1) (Pi.single j 1) = fderiv ℝ a y (Pi.single j 1) := by
  rw [← fderiv_comp_add_right]
  congr 2
  funext x; exact ha x i



theorem stepC_D_smooth (a : Coords → ℝ) (ha : ContDiff ℝ ∞ a) (j : Fin 3) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ a y (Pi.single j 1)) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem stepC_D_periodic' (a : Coords → ℝ) (ha : ∀ y i, a (y + Pi.single i 1) = a y)
    (j : Fin 3) : ∀ y i, fderiv ℝ a (y + Pi.single i 1) (Pi.single j 1) = fderiv ℝ a y (Pi.single j 1) := by
  intro y i
  rw [← fderiv_comp_add_right]
  congr 2
  funext x; exact ha x i

theorem stepC_visc (a : Coords → ℝ) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ y i, a (y + Pi.single i 1) = a y) (j : Fin 3) :
    (∫ y in Icc (0 : Coords) 1, a y *
      fderiv ℝ (fun y => fderiv ℝ a y (Pi.single j 1)) y (Pi.single j 1)) ≤ 0 := by
  rw [JustCheckinRoadB0.coordinate_integration_by_parts a _ ha (stepC_D_smooth a ha j) hp
    (stepC_D_periodic' a hp j) j]
  have : 0 ≤ ∫ y in Icc (0 : Coords) 1, fderiv ℝ a y (Pi.single j 1) * fderiv ℝ a y (Pi.single j 1) :=
    setIntegral_nonneg measurableSet_Icc (fun y _ => mul_self_nonneg _)
  linarith

theorem stepC_press (w : Fin 3 → Coords → ℝ) (r : Coords → ℝ)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (hr : ContDiff ℝ ∞ r)
    (hpw : ∀ k y i, w k (y + Pi.single i 1) = w k y) (hpr : ∀ y i, r (y + Pi.single i 1) = r y)
    (hdiv : ∀ y, ∑ k : Fin 3, fderiv ℝ (w k) y (Pi.single k 1) = 0) :
    (∫ y in Icc (0 : Coords) 1, ∑ k : Fin 3, w k y * fderiv ℝ r y (Pi.single k 1)) = 0 := by
  have hint : ∀ k, IntegrableOn (fun y => w k y * fderiv ℝ r y (Pi.single k 1)) (Icc (0 : Coords) 1) :=
    fun k => ((hw k).continuous.mul (stepC_D_smooth r hr k).continuous).integrableOn_Icc
  have hint2 : ∀ k, IntegrableOn (fun y => r y * fderiv ℝ (w k) y (Pi.single k 1)) (Icc (0 : Coords) 1) :=
    fun k => (hr.continuous.mul (stepC_D_smooth (w k) (hw k) k).continuous).integrableOn_Icc
  rw [integral_finsetSum _ (fun k _ => hint k)]
  simp_rw [JustCheckinRoadB0.coordinate_integration_by_parts _ _ (hw _) hr (hpw _) hpr]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun k _ => hint2 k)]
  simp_rw [← Finset.mul_sum, hdiv, mul_zero, integral_zero, neg_zero]

theorem stepC_pair_le (a b d L : ℝ) (hd : |d| ≤ L) : -2 * (a * d * b) ≤ L * (a^2 + b^2) := by
  have h1 : -2 * (a * d * b) ≤ 2 * |a * b| * |d| := by
    have := neg_abs_le (a * d * b)
    rw [abs_mul, abs_mul] at this
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg d]
  have h2 : 2 * |a * b| ≤ a^2 + b^2 := by
    rw [abs_mul]; nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  have hL : 0 ≤ L := le_trans (abs_nonneg _) hd
  nlinarith [abs_nonneg (a*b), abs_nonneg d]

theorem stepC_stretch_point (W : Fin 3 → ℝ) (Du : Fin 3 → Fin 3 → ℝ) (L : ℝ)
    (hb : ∀ i k, |Du i k| ≤ L) :
    -2 * (∑ k : Fin 3, ∑ i : Fin 3, W i * Du i k * W k) ≤ 6 * L * ∑ k : Fin 3, W k ^ 2 := by
  have h : ∀ k i, -2 * (W i * Du i k * W k) ≤ L * (W i ^ 2 + W k ^ 2) :=
    fun k i => stepC_pair_le _ _ _ _ (hb i k)
  calc -2 * (∑ k : Fin 3, ∑ i : Fin 3, W i * Du i k * W k)
      = ∑ k : Fin 3, ∑ i : Fin 3, -2 * (W i * Du i k * W k) := by
        rw [Finset.mul_sum]; congr 1; funext k; rw [Finset.mul_sum]
    _ ≤ ∑ k : Fin 3, ∑ i : Fin 3, L * (W i ^ 2 + W k ^ 2) :=
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun i _ => h k i))
    _ = 6 * L * ∑ k : Fin 3, W k ^ 2 := by
        simp only [Fin.sum_univ_three]; ring



theorem stepC_gronwall (T K : ℝ) (E G : ℝ → ℝ) (hG : Continuous G)
    (hE : ∀ t ∈ Icc 0 T, E t = ∫ r in (0:ℝ)..t, G r) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hb : ∀ t ∈ Icc 0 T, G t ≤ K * E t) : ∀ t ∈ Icc 0 T, E t = 0 := by
  set F : ℝ → ℝ := fun t => ∫ r in (0:ℝ)..t, G r with hF
  have hFd : ∀ t, HasDerivAt F (G t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt
  set H : ℝ → ℝ := fun t => Real.exp (-K * t) * F t with hH
  have hHd : ∀ t, HasDerivAt H (Real.exp (-K * t) * (G t - K * F t)) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * t) * (-K)) t := by
      have := ((hasDerivAt_id t).const_mul (-K)).exp
      simpa using this
    have := h1.mul (hFd t)
    convert this using 1; ring
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t => (hHd t).continuousAt
  have hle : ∀ ⦃x⦄, x ∈ Icc 0 T → H x ≤ (fun _ => (0:ℝ)) x := by
    apply image_le_of_deriv_right_le_deriv_boundary hHc.continuousOn
      (fun x _ => (hHd x).hasDerivWithinAt) (B' := fun _ => 0)
    · simp [hH, hF]
    · exact continuousOn_const
    · intro x _; exact hasDerivWithinAt_const _ _ _
    · intro x hx
      have hx' : x ∈ Icc 0 T := Ico_subset_Icc_self hx
      have : G x - K * F x ≤ 0 := by
        have h3 : F x = E x := (hE x hx').symm
        rw [h3]; linarith [hb x hx']
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le this
  intro t ht
  have h1 := hle ht
  simp only [hH] at h1
  have h2 : F t ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_pos (Real.exp_pos (-K * t)) hc
    linarith
  have := hnn t ht
  rw [hE t ht] at this ⊢
  linarith

def stepC_clamp (T r : ℝ) : ℝ := min (max r 0) T

theorem stepC_clamp_mem (T : ℝ) (hT : 0 ≤ T) (r : ℝ) : stepC_clamp T r ∈ Icc 0 T :=
  ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩

theorem stepC_clamp_eq (T r : ℝ) (hr : r ∈ Icc 0 T) : stepC_clamp T r = r := by
  unfold stepC_clamp; rw [max_eq_left hr.1, min_eq_left hr.2]

theorem stepC_clamp_cont (T : ℝ) : Continuous (stepC_clamp T) := by
  unfold stepC_clamp; fun_prop

theorem stepC_ext_cont {E : Type*} [TopologicalSpace E] (T : ℝ) (hT : 0 ≤ T) (f : SpaceTime → E)
    (hf : ContinuousOn f (slab T)) :
    Continuous (fun p : Coords × ℝ => f (coordinates.symm p.1, stepC_clamp T p.2)) :=
  hf.comp_continuous (by have := stepC_clamp_cont T; fun_prop)
    (fun p => ⟨mem_univ _, stepC_clamp_mem T hT _⟩)

theorem stepC_swap (K : Coords × ℝ → ℝ) (hK : Continuous K) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x in Statement.cube, ∫ r in (0:ℝ)..s, K (x, r)) =
      ∫ r in (0:ℝ)..s, ∫ x in Statement.cube, K (x, r) := by
  simp_rw [intervalIntegral.integral_of_le hs]
  apply integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcomp : IsCompact (Statement.cube ×ˢ Icc (0:ℝ) s) := isCompact_Icc.prod isCompact_Icc
  exact (hK.continuousOn.integrableOn_compact hcomp).mono_set
    (prod_mono subset_rfl Ioc_subset_Icc_self)

theorem stepC_ftc (T : ℝ) (hT : 0 ≤ T) (f f' : SpaceTime → ℝ)
    (hf : ContinuousOn f (slab T)) (hf' : ContinuousOn f' (slab T))
    (hd : ∀ x : Space, ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => f (x, s)) (f' (x, s)) (Icc 0 T) s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫ y in Statement.cube, f (coordinates.symm y, t)) =
      (∫ y in Statement.cube, f (coordinates.symm y, 0)) +
        ∫ r in (0:ℝ)..t, ∫ y in Statement.cube, f' (coordinates.symm y, stepC_clamp T r) := by
  have hK := stepC_ext_cont T hT f' hf'
  have hpt : ∀ y : Coords, f (coordinates.symm y, t) - f (coordinates.symm y, 0) =
      ∫ r in (0:ℝ)..t, f' (coordinates.symm y, stepC_clamp T r) := by
    intro y
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    · intro r hr
      exact (hd _ r ⟨hr.1, hr.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc le_rfl ht.2)
    · intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans ht.2⟩
      have h1 := (hd (coordinates.symm y) r hrT).hasDerivAt
        (Icc_mem_nhds hr.1 (lt_of_lt_of_le hr.2 ht.2))
      rw [stepC_clamp_eq T r hrT]
      exact h1.hasDerivWithinAt
    · exact (hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint : ∀ s ∈ Icc 0 T, IntegrableOn (fun y : Coords => f (coordinates.symm y, s)) Statement.cube := by
    intro s hs
    have : Continuous (fun y : Coords => f (coordinates.symm y, s)) :=
      hf.comp_continuous (by fun_prop) (fun p => ⟨mem_univ _, hs⟩)
    exact this.continuousOn.integrableOn_compact isCompact_Icc
  have h := stepC_swap _ hK t ht.1
  have key : (∫ y in Statement.cube, f (coordinates.symm y, t)) -
      (∫ y in Statement.cube, f (coordinates.symm y, 0)) =
        ∫ r in (0:ℝ)..t, ∫ y in Statement.cube, f' (coordinates.symm y, stepC_clamp T r) := by
    rw [← integral_sub (hint t ht) (hint 0 ⟨le_rfl, hT⟩)]
    simp_rw [hpt]
    exact h
  rw [← key, add_sub_cancel]

theorem stepC_G_cont (T : ℝ) (hT : 0 ≤ T) (f' : SpaceTime → ℝ) (hf' : ContinuousOn f' (slab T)) :
    Continuous (fun r => ∫ y in Statement.cube, f' (coordinates.symm y, stepC_clamp T r)) := by
  have hK := stepC_ext_cont T hT f' hf'
  have : Continuous (Function.uncurry fun (r : ℝ) (y : Coords) =>
      f' (coordinates.symm y, stepC_clamp T r)) :=
    hK.comp (continuous_snd.prodMk continuous_fst)
  exact continuous_parametric_integral_of_continuous this isCompact_Icc

theorem stepC_time_deriv (T : ℝ) (F : SpaceTime → Space) (hF : DifferentiableOn ℝ F (slab T))
    (x : Space) (s : ℝ) (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => F (x, s)) (slabTimePartial T F (x, s)) (Icc 0 T) s := by
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F (slab T) (x, s)) (slab T) (x, s) :=
    (hF (x, s) ⟨mem_univ _, hs⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => ((x, s) : SpaceTime)) ((0 : Space), (1 : ℝ)) (Icc 0 T) s :=
    (hasDerivWithinAt_const s _ x).prodMk (hasDerivWithinAt_id s _)
  exact h1.comp_hasDerivWithinAt s h2 (fun s hs => (⟨mem_univ _, hs⟩ : (x, s) ∈ slab T))



theorem stepC_tp_formula (ν T : ℝ) (h : Velocity) (v0 : Space → Space)
    (u v : Velocity) (p q : Pressure)
    (hu : LocalClassical ν T h v0 u p) (hv : LocalClassical ν T h v0 v q)
    (z : SpaceTime) (hz : z ∈ slab T) :
    slabTimePartial T u z - slabTimePartial T v z =
      -(slabAdvection T u u z - slabAdvection T v v z) +
        ν • (slabLaplacian T u z - slabLaplacian T v z) -
          (slabGradient T p z - slabGradient T q z) := by
  have h1 := hu.momentum z hz
  have h2 := hv.momentum z hz
  unfold slabResidual at h1 h2
  rw [← sub_eq_zero]
  rw [smul_sub]
  have : slabTimePartial T u z - slabTimePartial T v z -
      (-(slabAdvection T u u z - slabAdvection T v v z) +
        (ν • slabLaplacian T u z - ν • slabLaplacian T v z) -
          (slabGradient T p z - slabGradient T q z)) =
      (slabTimePartial T u z + slabAdvection T u u z - ν • slabLaplacian T u z +
        slabGradient T p z - h z) -
      (slabTimePartial T v z + slabAdvection T v v z - ν • slabLaplacian T v z +
        slabGradient T q z - h z) := by abel
  rw [this, h1, h2, sub_zero]

theorem stepC_adv_comp (T : ℝ) (u : Velocity) (z : SpaceTime) (k : Fin 3) :
    slabAdvection T u u z k = ∑ i : Fin 3, u z i * slabPartial T i u z k := by
  have he : ((u z, (0:ℝ)) : SpaceTime) = ∑ i : Fin 3, (u z i) • spatialDirection i := by
    ext m
    · simp [spatialDirection, Fin.sum_univ_three]
      fin_cases m <;> simp
    · simp [spatialDirection, Fin.sum_univ_three]
  unfold slabAdvection
  rw [he, map_sum]
  simp [slabPartial, Fin.sum_univ_three]

theorem stepC_lap_comp (T : ℝ) (u : Velocity) (z : SpaceTime) (k : Fin 3) :
    slabLaplacian T u z k = ∑ j : Fin 3, slabPartial T j (slabPartial T j u) z k := by
  simp [slabLaplacian, Fin.sum_univ_three]

theorem stepC_grad_comp (T : ℝ) (p : Pressure) (z : SpaceTime) (k : Fin 3) :
    slabGradient T p z k = slabPartial T k p z := rfl

theorem stepC_div_eq (T : ℝ) (u : Velocity) (z : SpaceTime) :
    slabDivergence T u z = ∑ j : Fin 3, slabPartial T j u z j := rfl

theorem stepC_inner_eq (a b : Space) : inner ℝ a b = ∑ k : Fin 3, a k * b k := by
  simp [PiLp.inner_apply, mul_comm]

theorem stepC_normsq_eq (a : Space) : ‖a‖ ^ 2 = ∑ k : Fin 3, a k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp



theorem stepC_rate (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T) (h : Velocity) (v0 : Space → Space)
    (u v : Velocity) (p q : Pressure)
    (hu : LocalClassical ν T h v0 u p) (hv : LocalClassical ν T h v0 v q)
    (L : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hL : ∀ y ∈ Statement.cube, ∀ i k : Fin 3, |slabPartial T i u (coordinates.symm y, t) k| ≤ L) :
    (∫ y in Statement.cube, 2 * inner ℝ (u (coordinates.symm y, t) - v (coordinates.symm y, t))
        (slabTimePartial T u (coordinates.symm y, t) - slabTimePartial T v (coordinates.symm y, t)))
      ≤ 6 * L * ∫ y in Statement.cube,
          ‖u (coordinates.symm y, t) - v (coordinates.symm y, t)‖ ^ 2 := by
  have hus := hu.velocity_smooth
  have hvs := hv.velocity_smooth
  have hud : DifferentiableOn ℝ u (slab T) := hus.differentiableOn (by simp)
  have hvd : DifferentiableOn ℝ v (slab T) := hvs.differentiableOn (by simp)
  have hpd : DifferentiableOn ℝ p (slab T) := hu.pressure_smooth.differentiableOn (by simp)
  have hqd : DifferentiableOn ℝ q (slab T) := hv.pressure_smooth.differentiableOn (by simp)
  obtain ⟨U, hU⟩ : ∃ U : Fin 3 → Coords → ℝ, U = fun k y => u (coordinates.symm y, t) k := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Fin 3 → Coords → ℝ, V = fun k y => v (coordinates.symm y, t) k := ⟨_, rfl⟩
  obtain ⟨Wv, hWv⟩ : ∃ Wv : Coords → Coords,
    Wv = fun y => coordinates (u (coordinates.symm y, t) - v (coordinates.symm y, t)) := ⟨_, rfl⟩
  obtain ⟨Vv, hVv⟩ : ∃ Vv : Coords → Coords,
    Vv = fun y => coordinates (v (coordinates.symm y, t)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Coords → ℝ,
    R = fun y => p (coordinates.symm y, t) - q (coordinates.symm y, t) := ⟨_, rfl⟩
               
  have hUs : ∀ k, ContDiff ℝ ∞ (U k) := fun k => by
    rw [hU]; exact stepC_comp_smooth T u hus t ht k
  have hVs : ∀ k, ContDiff ℝ ∞ (V k) := fun k => by
    rw [hV]; exact stepC_comp_smooth T v hvs t ht k
  have hWk : ∀ k, (fun y => Wv y k) = fun y => U k y - V k y := by
    intro k; rw [hWv, hU, hV]; rfl
  have hWks : ∀ k, ContDiff ℝ ∞ (fun y => Wv y k) := fun k => by
    rw [hWk k]; exact (hUs k).sub (hVs k)
  have hWvs : ContDiff ℝ ∞ Wv := by
    rw [hWv]
    exact coordinates.contDiff.comp ((stepC_slice_smooth T u hus t ht).sub
      (stepC_slice_smooth T v hvs t ht))
  have hVvs : ContDiff ℝ ∞ Vv := by
    rw [hVv]; exact coordinates.contDiff.comp (stepC_slice_smooth T v hvs t ht)
  have hRs : ContDiff ℝ ∞ R := by
    rw [hR]
    exact (stepC_slice_smooth T p hu.pressure_smooth t ht).sub
      (stepC_slice_smooth T q hv.pressure_smooth t ht)
                
  have hWvp : ∀ y i, Wv (y + Pi.single i 1) = Wv y := by
    intro y i; rw [hWv]; dsimp only
    rw [stepC_slice_periodic T u hu.velocity_periodic t ht,
      stepC_slice_periodic T v hv.velocity_periodic t ht]
  have hVvp : ∀ y i, Vv (y + Pi.single i 1) = Vv y := by
    intro y i; rw [hVv]; dsimp only
    rw [stepC_slice_periodic T v hv.velocity_periodic t ht]
  have hRp : ∀ y i, R (y + Pi.single i 1) = R y := by
    intro y i; rw [hR]; dsimp only
    rw [stepC_slice_periodic T p hu.pressure_periodic t ht,
      stepC_slice_periodic T q hv.pressure_periodic t ht]
                      
  have dU : ∀ i k y, fderiv ℝ (U k) y (Pi.single i 1) = slabPartial T i u (coordinates.symm y, t) k := by
    intro i k y; rw [hU]; exact stepC_comp_D T u hud t ht y i k
  have dV : ∀ i k y, fderiv ℝ (V k) y (Pi.single i 1) = slabPartial T i v (coordinates.symm y, t) k := by
    intro i k y; rw [hV]; exact stepC_comp_D T v hvd t ht y i k
  have dW : ∀ i k y, fderiv ℝ (fun y => Wv y k) y (Pi.single i 1) =
      slabPartial T i u (coordinates.symm y, t) k - slabPartial T i v (coordinates.symm y, t) k := by
    intro i k y
    rw [hWk k, ← dU, ← dV]
    rw [show (fun y => U k y - V k y) = U k - V k from rfl,
      fderiv_sub ((hUs k).differentiable (by simp) y) ((hVs k).differentiable (by simp) y)]
    rfl
  have dR : ∀ k y, fderiv ℝ R y (Pi.single k 1) =
      slabPartial T k p (coordinates.symm y, t) - slabPartial T k q (coordinates.symm y, t) := by
    intro k y
    rw [← stepC_scalar_D T p hpd t ht y k, ← stepC_scalar_D T q hqd t ht y k, hR]
    rw [show (fun y => p (coordinates.symm y, t) - q (coordinates.symm y, t)) =
      (fun y => p (coordinates.symm y, t)) - (fun y => q (coordinates.symm y, t)) from rfl,
      fderiv_sub ((stepC_slice_smooth T p hu.pressure_smooth t ht).differentiable (by simp) y)
        ((stepC_slice_smooth T q hv.pressure_smooth t ht).differentiable (by simp) y)]
    rfl
                       
  have ddU : ∀ j k y, slabPartial T j (slabPartial T j u) (coordinates.symm y, t) k =
      fderiv ℝ (fun y => fderiv ℝ (U k) y (Pi.single j 1)) y (Pi.single j 1) := by
    intro j k y
    rw [← stepC_comp_D T _ ((stepC_partial_smooth T hT u hus j).differentiableOn (by simp)) t ht y j k]
    congr 2; funext y'; rw [dU]
  have ddV : ∀ j k y, slabPartial T j (slabPartial T j v) (coordinates.symm y, t) k =
      fderiv ℝ (fun y => fderiv ℝ (V k) y (Pi.single j 1)) y (Pi.single j 1) := by
    intro j k y
    rw [← stepC_comp_D T _ ((stepC_partial_smooth T hT v hvs j).differentiableOn (by simp)) t ht y j k]
    congr 2; funext y'; rw [dV]
  have ddW : ∀ j k y, fderiv ℝ (fun y => fderiv ℝ (fun y => Wv y k) y (Pi.single j 1)) y (Pi.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ (U k) y (Pi.single j 1)) y (Pi.single j 1) -
      fderiv ℝ (fun y => fderiv ℝ (V k) y (Pi.single j 1)) y (Pi.single j 1) := by
    intro j k y
    have e : (fun y => fderiv ℝ (fun y => Wv y k) y (Pi.single j 1)) =
        (fun y => fderiv ℝ (U k) y (Pi.single j 1)) - (fun y => fderiv ℝ (V k) y (Pi.single j 1)) := by
      funext y'; rw [Pi.sub_apply, dW, dU, dV]
    rw [e, fderiv_sub ((stepC_D_smooth _ (hUs k) j).differentiable (by simp) y)
      ((stepC_D_smooth _ (hVs k) j).differentiable (by simp) y)]
    rfl
  have hWy : ∀ y k, Wv y k = u (coordinates.symm y, t) k - v (coordinates.symm y, t) k := by
    intro y k; rw [hWv]; rfl
  have hVy : ∀ y k, Vv y k = v (coordinates.symm y, t) k := by
    intro y k; rw [hVv]; rfl
  obtain ⟨A, hA⟩ : ∃ A : Coords → ℝ, A = fun y => -2 * ∑ k : Fin 3, ∑ i : Fin 3,
      Wv y i * fderiv ℝ (U k) y (Pi.single i 1) * Wv y k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Coords → ℝ, B = fun y => -2 * ∑ j : Fin 3, ∑ i : Fin 3,
      Vv y i * fderiv ℝ (fun z => Wv z j) y (Pi.single i 1) * Wv y j := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Coords → ℝ, C = fun y => 2 * ν * ∑ k : Fin 3, ∑ j : Fin 3,
      Wv y k * fderiv ℝ (fun y => fderiv ℝ (fun y => Wv y k) y (Pi.single j 1)) y (Pi.single j 1) :=
    ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Coords → ℝ, P = fun y => -2 * ∑ k : Fin 3,
      Wv y k * fderiv ℝ R y (Pi.single k 1) := ⟨_, rfl⟩
  have hpoint : ∀ y : Coords, 2 * inner ℝ (u (coordinates.symm y, t) - v (coordinates.symm y, t))
        (slabTimePartial T u (coordinates.symm y, t) - slabTimePartial T v (coordinates.symm y, t)) =
      A y + B y + C y + P y := by
    intro y
    have hz : (coordinates.symm y, t) ∈ slab T := ⟨mem_univ _, ht⟩
    rw [stepC_tp_formula ν T h v0 u v p q hu hv _ hz, stepC_inner_eq]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      stepC_adv_comp, stepC_lap_comp, stepC_grad_comp, ddU, ddV]
    rw [hA, hB, hC, hP]
    simp only [ddW]
    simp only [dW, dR]
    simp only [hWy, hVy, dU, dV]
    simp only [Fin.sum_univ_three]
    ring
               
  have cWk : ∀ k, Continuous (fun y => Wv y k) := fun k => (hWks k).continuous
  have cVk : ∀ k, Continuous (fun y => Vv y k) := fun k => (continuous_apply k).comp hVvs.continuous
  have cDU : ∀ i k, Continuous (fun y => fderiv ℝ (U k) y (Pi.single i 1)) :=
    fun i k => (stepC_D_smooth _ (hUs k) i).continuous
  have cDW : ∀ i k, Continuous (fun y => fderiv ℝ (fun z => Wv z k) y (Pi.single i 1)) :=
    fun i k => (stepC_D_smooth _ (hWks k) i).continuous
  have cDDW : ∀ j k, Continuous (fun y =>
      fderiv ℝ (fun y => fderiv ℝ (fun y => Wv y k) y (Pi.single j 1)) y (Pi.single j 1)) :=
    fun j k => (stepC_D_smooth _ (stepC_D_smooth _ (hWks k) j) j).continuous
  have cDR : ∀ k, Continuous (fun y => fderiv ℝ R y (Pi.single k 1)) :=
    fun k => (stepC_D_smooth _ hRs k).continuous
  have cA : Continuous A := by
    rw [hA]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
      ((cWk i).mul (cDU i k)).mul (cWk k))
  have cB : Continuous B := by
    rw [hB]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
      ((cVk i).mul (cDW i j)).mul (cWk j))
  have cC : Continuous C := by
    rw [hC]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
      (cWk k).mul (cDDW j k))
  have cP : Continuous P := by
    rw [hP]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ => (cWk k).mul (cDR k))
  have iI : ∀ f : Coords → ℝ, Continuous f → IntegrableOn f Statement.cube :=
    fun f hf => hf.integrableOn_Icc
                       
  have IB : (∫ y in Statement.cube, B y) = 0 := by
    have hdivV : ∀ y, ∑ i : Fin 3, (fderiv ℝ Vv y (Pi.single i 1)) i = 0 := by
      intro y
      have e : ∀ i, (fderiv ℝ Vv y (Pi.single i 1)) i = fderiv ℝ (V i) y (Pi.single i 1) := by
        intro i
        rw [show V i = fun y => Vv y i by rw [hV, hVv]; rfl,
          fderiv_apply (hVvs.differentiable (by simp) y) i]
        rfl
      simp only [e, dV]
      rw [← stepC_div_eq]
      exact hv.incompressible _ ⟨mem_univ _, ht⟩
    have h0 := JustCheckinRoadB0.transport_cancellation_from_ibp Vv Wv hVvs hWvs hVvp hWvp hdivV
    unfold JustCheckinRoadBProbe.coordinateTransportPairing at h0
    rw [hB, integral_const_mul]
    unfold Statement.cube
    rw [h0, mul_zero]
  have IP : (∫ y in Statement.cube, P y) = 0 := by
    have hdivW : ∀ y, ∑ k : Fin 3, fderiv ℝ (fun y => Wv y k) y (Pi.single k 1) = 0 := by
      intro y
      simp only [dW, Finset.sum_sub_distrib]
      rw [← stepC_div_eq, ← stepC_div_eq, hu.incompressible _ ⟨mem_univ _, ht⟩,
        hv.incompressible _ ⟨mem_univ _, ht⟩, sub_zero]
    have h0 := stepC_press (fun k y => Wv y k) R hWks hRs (fun k y i => by rw [hWvp]) hRp hdivW
    rw [hP, integral_const_mul]
    unfold Statement.cube
    rw [h0, mul_zero]
  have IC : (∫ y in Statement.cube, C y) ≤ 0 := by
    rw [hC, integral_const_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have i1 : ∀ k ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun y => ∑ j : Fin 3, Wv y k *
        fderiv ℝ (fun y => fderiv ℝ (fun y => Wv y k) y (Pi.single j 1)) y (Pi.single j 1))
        (volume.restrict Statement.cube) := fun k _ =>
      (continuous_finsetSum _ fun j _ => (cWk k).mul (cDDW j k)).integrableOn_Icc
    rw [integral_finsetSum _ i1]
    apply Finset.sum_nonpos
    intro k _
    have i2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun y => Wv y k *
        fderiv ℝ (fun y => fderiv ℝ (fun y => Wv y k) y (Pi.single j 1)) y (Pi.single j 1))
        (volume.restrict Statement.cube) := fun j _ => ((cWk k).mul (cDDW j k)).integrableOn_Icc
    rw [integral_finsetSum _ i2]
    apply Finset.sum_nonpos
    intro j _
    exact stepC_visc (fun y => Wv y k) (hWks k) (fun y i => by rw [hWvp]) j
  have IA : (∫ y in Statement.cube, A y) ≤ 6 * L * ∫ y in Statement.cube,
      ‖u (coordinates.symm y, t) - v (coordinates.symm y, t)‖ ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (iI _ cA)
      ((continuous_const.mul ((continuous_norm.comp ((stepC_slice_smooth T u hus t ht).continuous.sub
        (stepC_slice_smooth T v hvs t ht).continuous)).pow 2)).integrableOn_Icc)
      measurableSet_Icc
    intro y hy
    show A y ≤ 6 * L * ‖u (coordinates.symm y, t) - v (coordinates.symm y, t)‖ ^ 2
    rw [hA, stepC_normsq_eq]
    simp only [PiLp.sub_apply, ← hWy]
    exact stepC_stretch_point (Wv y) (fun i k => fderiv ℝ (U k) y (Pi.single i 1)) L
      (fun i k => by rw [dU]; exact hL y hy i k)
  simp_rw [hpoint]
  have jA : Integrable A (volume.restrict Statement.cube) := cA.integrableOn_Icc
  have jB : Integrable B (volume.restrict Statement.cube) := cB.integrableOn_Icc
  have jC : Integrable C (volume.restrict Statement.cube) := cC.integrableOn_Icc
  have jP : Integrable P (volume.restrict Statement.cube) := cP.integrableOn_Icc
  rw [integral_add (f := fun y => A y + B y + C y) ((jA.add jB).add jC) jP,
    integral_add (f := fun y => A y + B y) (jA.add jB) jC,
    integral_add jA jB, IB, IP]
  linarith

theorem stepC_bound (T : ℝ) (hT : 0 < T) (u : Velocity) (hus : ContDiffOn ℝ ∞ u (slab T)) :
    ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ y ∈ Statement.cube, ∀ i k : Fin 3,
      |slabPartial T i u (coordinates.symm y, t) k| ≤ L := by
  set S : Set SpaceTime := (fun p : Coords × ℝ => ((coordinates.symm p.1, p.2) : SpaceTime)) ''
    (Statement.cube ×ˢ Icc 0 T) with hS
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hSs : S ⊆ slab T := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨mem_univ _, hp.2⟩
  have hc : ContinuousOn (fun z => fderivWithin ℝ u (slab T) z) S :=
    (hus.continuousOn_fderivWithin (slab_unique T hT) (by simp)).mono hSs
  obtain ⟨C0, hC0⟩ := hSc.exists_bound_of_continuousOn hc
  refine ⟨C0, fun t ht y hy i k => ?_⟩
  have hz : ((coordinates.symm y, t) : SpaceTime) ∈ S := ⟨(y, t), ⟨hy, ht⟩, rfl⟩
  have h1 : |slabPartial T i u (coordinates.symm y, t) k| ≤ ‖slabPartial T i u (coordinates.symm y, t)‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ k
  have h2 : ‖slabPartial T i u (coordinates.symm y, t)‖ ≤
      ‖fderivWithin ℝ u (slab T) (coordinates.symm y, t)‖ * ‖spatialDirection i‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖spatialDirection i‖ = 1 := by simp [spatialDirection]
  have h4 := hC0 _ hz
  rw [h3, mul_one] at h2
  linarith

theorem stepC_zero_of_cube {E : Type*} [NormedAddCommGroup E] (G : Coords → E)
    (hG : ∀ y j, G (y + Pi.single j 1) = G y) (h0 : ∀ y ∈ Statement.cube, G y = 0) :
    ∀ y, G y = 0 := by
  intro y
  have hy : y = (fun j => Int.fract (y j)) + fun j => ((⌊y j⌋ : ℤ) : ℝ) := by
    funext j; rw [Pi.add_apply]; exact (Int.fract_add_floor (y j)).symm
  rw [hy, int_periodic G hG _ (fun j => ⌊y j⌋)]
  apply h0
  exact ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩

theorem stepC_clm_zero (φ : Coords →L[ℝ] ℝ) (h : ∀ k : Fin 3, φ (Pi.single k 1) = 0) : φ = 0 := by
  ext v
  have hv : v = v 0 • (Pi.single 0 1 : Coords) + v 1 • (Pi.single 1 1 : Coords) +
      v 2 • (Pi.single 2 1 : Coords) := by
    funext j; fin_cases j <;> simp
  rw [hv]
  simp [h]

theorem stepC_classical_uniqueness (ν T : ℝ) (hν : 0 < ν) (hT : 0 < T)
    (h : Velocity) (v0 : Space → Space) (u v : Velocity) (p q : Pressure)
    (hu : LocalClassical ν T h v0 u p) (hv : LocalClassical ν T h v0 v q) :
    (∀ z ∈ slab T, u z = v z) ∧ (∀ z ∈ slab T, p z = q z) := by
  have hus := hu.velocity_smooth
  have hvs := hv.velocity_smooth
  have hud : DifferentiableOn ℝ u (slab T) := hus.differentiableOn (by simp)
  have hvd : DifferentiableOn ℝ v (slab T) := hvs.differentiableOn (by simp)
  obtain ⟨L, hL⟩ := stepC_bound T hT u hus
                      
  set f : SpaceTime → ℝ := fun z => ‖u z - v z‖ ^ 2 with hf
  set f' : SpaceTime → ℝ := fun z =>
    2 * inner ℝ (u z - v z) (slabTimePartial T u z - slabTimePartial T v z) with hf'
  have hfc : ContinuousOn f (slab T) := ((hus.continuousOn.sub hvs.continuousOn).norm).pow 2
  have hf'c : ContinuousOn f' (slab T) :=
    continuousOn_const.mul ((hus.continuousOn.sub hvs.continuousOn).inner
      ((slabTimePartial_smooth T hT u hus).continuousOn.sub
        (slabTimePartial_smooth T hT v hvs).continuousOn))
  have hd : ∀ x : Space, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun s => f (x, s)) (f' (x, s)) (Icc 0 T) s := by
    intro x s hs
    exact ((stepC_time_deriv T u hud x s hs).sub (stepC_time_deriv T v hvd x s hs)).norm_sq
  set E : ℝ → ℝ := fun t => ∫ y in Statement.cube, f (coordinates.symm y, t) with hE
  set G : ℝ → ℝ := fun r => ∫ y in Statement.cube, f' (coordinates.symm y, stepC_clamp T r)
    with hG
  have hE0 : E 0 = 0 := by
    simp only [hE, hf, hu.initial_trace, hv.initial_trace, sub_self, norm_zero]
    simp
  have hEt : ∀ t ∈ Icc 0 T, E t = ∫ r in (0:ℝ)..t, G r := by
    intro t ht
    have := stepC_ftc T hT.le f f' hfc hf'c hd t ht
    rw [show (∫ y in Statement.cube, f (coordinates.symm y, 0)) = E 0 from rfl, hE0, zero_add] at this
    exact this
  have hEnn : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun t _ =>
    setIntegral_nonneg measurableSet_Icc (fun y _ => sq_nonneg _)
  have hGb : ∀ t ∈ Icc 0 T, G t ≤ (6 * L) * E t := by
    intro t ht
    simp only [hG, hE, hf, hf', stepC_clamp_eq T t ht]
    exact stepC_rate ν T hν hT h v0 u v p q hu hv L t ht (hL t ht)
  have hEz := stepC_gronwall T (6 * L) E G (stepC_G_cont T hT.le f' hf'c) hEt hEnn hGb
             
  have hvel : ∀ t ∈ Icc 0 T, ∀ x : Space, u (x, t) = v (x, t) := by
    intro t ht x
    have hc : Continuous (fun x : Space => u (x, t) - v (x, t)) :=
      (hus.continuousOn.sub hvs.continuousOn).comp_continuous (by fun_prop)
        (fun _ => ⟨mem_univ _, ht⟩)
    have hcube := NavierStokes.PeriodicIntegration.eq_zero_on_cube_of_integral_norm_sq_eq_zero hc
      (hEz t ht)
    have hall := stepC_zero_of_cube (fun y => u (coordinates.symm y, t) - v (coordinates.symm y, t))
      (fun y j => by
        beta_reduce
        rw [stepC_slice_periodic T u hu.velocity_periodic t ht,
          stepC_slice_periodic T v hv.velocity_periodic t ht])
      hcube (coordinates x)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hall
    exact sub_eq_zero.mp hall
  have huv : ∀ z ∈ slab T, u z = v z := fun z hz => hvel z.2 hz.2 z.1
  refine ⟨huv, ?_⟩
             
  have hD : ∀ z ∈ slab T, fderivWithin ℝ u (slab T) z = fderivWithin ℝ v (slab T) z :=
    fun z hz => fderivWithin_congr huv (huv z hz)
  have hPj : ∀ j, ∀ z ∈ slab T, slabPartial T j u z = slabPartial T j v z := by
    intro j z hz; simp only [slabPartial, slabDerivative, hD z hz]
  have hLap : ∀ z ∈ slab T, slabLaplacian T u z = slabLaplacian T v z := by
    intro z hz
    unfold slabLaplacian
    apply Finset.sum_congr rfl
    intro j _
    simp only [slabPartial, slabDerivative]
    rw [fderivWithin_congr (fun z hz => hPj j z hz) (hPj j z hz)]
  have hgrad : ∀ z ∈ slab T, ∀ k : Fin 3, slabPartial T k p z = slabPartial T k q z := by
    intro z hz k
    have h1 := stepC_tp_formula ν T h v0 u v p q hu hv z hz
    have hA : slabAdvection T u u z = slabAdvection T v v z := by
      simp only [slabAdvection, slabDerivative, hD z hz, huv z hz]
    have hTt : slabTimePartial T u z = slabTimePartial T v z := by
      simp only [slabTimePartial, slabDerivative, hD z hz]
    rw [hA, hLap z hz, hTt, sub_self, sub_self, sub_self, smul_zero, neg_zero, zero_add,
      zero_sub, zero_eq_neg, sub_eq_zero] at h1
    rw [← stepC_grad_comp, ← stepC_grad_comp, h1]
  have hpd : DifferentiableOn ℝ p (slab T) := hu.pressure_smooth.differentiableOn (by simp)
  have hqd : DifferentiableOn ℝ q (slab T) := hv.pressure_smooth.differentiableOn (by simp)
  intro z hz
  obtain ⟨x, t⟩ := z
  have ht : t ∈ Icc 0 T := hz.2
  set R : Coords → ℝ := fun y => p (coordinates.symm y, t) - q (coordinates.symm y, t) with hR
  have hps := stepC_slice_smooth T p hu.pressure_smooth t ht
  have hqs := stepC_slice_smooth T q hv.pressure_smooth t ht
  have hRd : Differentiable ℝ R := (hps.sub hqs).differentiable (by simp)
  have hR0 : ∀ y, fderiv ℝ R y = 0 := by
    intro y
    apply stepC_clm_zero
    intro k
    rw [show R = (fun y => p (coordinates.symm y, t)) - (fun y => q (coordinates.symm y, t)) from rfl,
      fderiv_sub (hps.differentiable (by simp) y) (hqs.differentiable (by simp) y)]
    rw [sub_apply, stepC_scalar_D T p hpd t ht y k,
      stepC_scalar_D T q hqd t ht y k, hgrad _ ⟨mem_univ _, ht⟩ k, sub_self]
  have hconst := is_const_of_fderiv_eq_zero hRd hR0
  have hint : (∫ y in Statement.cube, R y) = 0 := by
    have h1 := hu.mean_pressure t ht
    have h2 := hv.mean_pressure t ht
    unfold scalarMean Statement.cubeIntegral at h1 h2
    have ip : Integrable (fun y : Coords => p (coordinates.symm y, t))
        (volume.restrict Statement.cube) := hps.continuous.integrableOn_Icc
    have iq : Integrable (fun y : Coords => q (coordinates.symm y, t))
        (volume.restrict Statement.cube) := hqs.continuous.integrableOn_Icc
    rw [hR]; beta_reduce
    rw [integral_sub ip iq, h1, h2, sub_zero]
  have hint2 : (∫ y in Statement.cube, R y) = R 0 := by
    rw [show (fun y => R y) = fun _ => R 0 from funext fun y => hconst y 0, setIntegral_const,
      cube_real_volume, one_smul]
  have h3 := hconst (coordinates x) 0
  rw [← hint2, hint] at h3
  simp only [hR, ContinuousLinearEquiv.symm_apply_apply] at h3
  exact sub_eq_zero.mp h3
end Uniqueness

section TimeIntegralsGeneral
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem stepA2_domain_uniqueDiffOn : UniqueDiffOn ℝ domain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

omit [CompleteSpace E] in
theorem stepA2_timePartial_contDiffOn (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F domain) :
    ContDiffOn ℝ ∞ (Statement.timePartial F) domain := by
  have h := hF.fderivWithin stepA2_domain_uniqueDiffOn (m := ∞) (by simp)
  exact h.clm_apply contDiffOn_const

omit [CompleteSpace E] in
theorem stepA2_slice_hasDerivWithinAt (F : SpaceTime → E) (hF : DifferentiableOn ℝ F domain)
    (x : Space) (r : ℝ) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun s => F (x, s)) (Statement.timePartial F (x, r)) (Ici 0) r := by
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F domain (x, r)) domain (x, r) :=
    (hF (x, r) ⟨mem_univ _, hr⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => ((x, s) : SpaceTime)) ((0 : Space), (1 : ℝ)) (Ici 0) r :=
    (hasDerivWithinAt_const r (Ici 0) x).prodMk (hasDerivWithinAt_id r (Ici 0))
  have h3 := h1.comp_hasDerivWithinAt r h2 (fun s hs => (⟨mem_univ _, hs⟩ : (x, s) ∈ domain))
  exact h3

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem stepA2_ext_continuous (F : SpaceTime → E) (hc : ContinuousOn F domain) :
    Continuous (fun p : Coords × ℝ => F (coordinates.symm p.1, max p.2 0)) :=
  hc.comp_continuous (by fun_prop) (fun p => ⟨mem_univ _, mem_Ici.mpr (le_max_right _ _)⟩)

omit [CompleteSpace E] in
theorem stepA2_param_continuous (F : SpaceTime → E) (hc : ContinuousOn F domain) :
    Continuous (fun t : ℝ => ∫ x in Statement.cube, F (coordinates.symm x, max t 0)) := by
  have hK := stepA2_ext_continuous F hc
  have : Continuous (Function.uncurry fun (t : ℝ) (x : Coords) => F (coordinates.symm x, max t 0)) :=
    hK.comp (continuous_snd.prodMk continuous_fst)
  exact continuous_parametric_integral_of_continuous this (isCompact_Icc)

omit [CompleteSpace E] in
theorem stepA2_swap (K : Coords × ℝ → E) (hK : Continuous K) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x in Statement.cube, ∫ r in (0:ℝ)..s, K (x, r)) =
      ∫ r in (0:ℝ)..s, ∫ x in Statement.cube, K (x, r) := by
  simp_rw [intervalIntegral.integral_of_le hs]
  apply integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcomp : IsCompact (Statement.cube ×ˢ Icc (0:ℝ) s) := isCompact_Icc.prod isCompact_Icc
  exact (hK.continuousOn.integrableOn_compact hcomp).mono_set
    (prod_mono subset_rfl Ioc_subset_Icc_self)

theorem stepA2_ftc (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F domain) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x in Statement.cube, F (coordinates.symm x, s)) =
      (∫ x in Statement.cube, F (coordinates.symm x, 0)) +
        ∫ r in (0:ℝ)..s, ∫ x in Statement.cube,
          Statement.timePartial F (coordinates.symm x, max r 0) := by
  have hd : DifferentiableOn ℝ F domain := hF.differentiableOn (by simp)
  have hGc : ContinuousOn (Statement.timePartial F) domain :=
    (stepA2_timePartial_contDiffOn F hF).continuousOn
  have hK := stepA2_ext_continuous _ hGc
  have hpt : ∀ x : Coords, F (coordinates.symm x, s) - F (coordinates.symm x, 0) =
      ∫ r in (0:ℝ)..s, Statement.timePartial F (coordinates.symm x, max r 0) := by
    intro x
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
    · intro r hr
      exact (stepA2_slice_hasDerivWithinAt F hd _ r hr.1).continuousWithinAt.mono Icc_subset_Ici_self
    · intro r hr
      have := (stepA2_slice_hasDerivWithinAt F hd (coordinates.symm x) r hr.1.le).mono
        (Ioi_subset_Ici hr.1.le)
      rwa [max_eq_left hr.1.le]
    · exact (hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun x : Coords => F (coordinates.symm x, t)) Statement.cube := by
    intro t ht
    have : Continuous (fun x : Coords => F (coordinates.symm x, t)) :=
      hF.continuousOn.comp_continuous (by fun_prop) (fun p => ⟨mem_univ _, ht⟩)
    exact this.continuousOn.integrableOn_compact isCompact_Icc
  have h := stepA2_swap _ hK s hs
  have key : (∫ x in Statement.cube, F (coordinates.symm x, s)) -
      (∫ x in Statement.cube, F (coordinates.symm x, 0)) =
        ∫ r in (0:ℝ)..s, ∫ x in Statement.cube,
          Statement.timePartial F (coordinates.symm x, max r 0) := by
    rw [← integral_sub (hint s hs) (hint 0 le_rfl)]
    simp_rw [hpt]
    exact h
  rw [← key, add_sub_cancel]

theorem stepA2_cubeIntegral_time_hasDerivWithinAt (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F domain)
    (t : ℝ) (ht : t ∈ times) :
    HasDerivWithinAt (fun s => Statement.cubeIntegral (fun x => F (x,s)))
      (Statement.cubeIntegral (fun x => Statement.timePartial F (x,t))) times t := by
  have ht0 : 0 ≤ t := ht
  have hGc : ContinuousOn (Statement.timePartial F) domain :=
    (stepA2_timePartial_contDiffOn F hF).continuousOn
  have hH := stepA2_param_continuous _ hGc
  set H := fun r : ℝ => ∫ x in Statement.cube, Statement.timePartial F (coordinates.symm x, max r 0)
    with hHdef
  have hD : HasDerivAt (fun u => (∫ x in Statement.cube, F (coordinates.symm x, 0)) +
      ∫ r in (0:ℝ)..u, H r) (H t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable _ _)
      (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt).const_add _
  have hHt : H t = Statement.cubeIntegral (fun x => Statement.timePartial F (x,t)) := by
    simp only [hHdef, max_eq_left ht0]; rfl
  rw [← hHt]
  apply hD.hasDerivWithinAt.congr
  · intro s hs
    exact stepA2_ftc F hF s hs
  · exact stepA2_ftc F hF t ht0

theorem stepA2_contDiffOn_nat (n : ℕ) : ∀ F : SpaceTime → E, ContDiffOn ℝ ∞ F domain →
    ContDiffOn ℝ n (fun t => Statement.cubeIntegral (fun x => F (x,t))) times := by
  induction n with
  | zero =>
    intro F hF
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (stepA2_cubeIntegral_time_hasDerivWithinAt F hF t ht).continuousWithinAt
  | succ n ih =>
    intro F hF
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (s := times) (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (stepA2_cubeIntegral_time_hasDerivWithinAt F hF t ht).differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    apply (ih _ (stepA2_timePartial_contDiffOn F hF)).congr
    intro t ht
    exact (stepA2_cubeIntegral_time_hasDerivWithinAt F hF t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem stepA2_cubeIntegral_time_contDiffOn (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F domain) :
    ContDiffOn ℝ ∞ (fun t => Statement.cubeIntegral (fun x => F (x,t))) times :=
  contDiffOn_infty.mpr fun n => stepA2_contDiffOn_nat n F hF

end TimeIntegralsGeneral

section FourierSeriesSmooth
open Filter Topology

                                                 
def thetaL (k : Frequency) : Space →L[ℝ] ℝ :=
  (2 * Real.pi) • ∑ j : Fin 3, (k j : ℝ) • (EuclideanSpace.proj j : Space →L[ℝ] ℝ)

theorem thetaL_apply (k : Frequency) (v : Space) :
    thetaL k v = 2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * v j := by
  simp [thetaL, Finset.mul_sum]

theorem abs_k_le_lambda (k : Frequency) (j : Fin 3) : |(k j : ℝ)| ≤ lambda k := by
  have h1 : (k j : ℝ)^2 ≤ kSq k := by
    unfold kSq
    exact Finset.single_le_sum (f := fun i => ((k i : ℝ))^2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h2 : (k j : ℝ)^2 ≤ lambda k ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ 1 + 4 * Real.pi^2 * kSq k by
      have := kSq_nonneg k; positivity)
    change lambda k^2 = _ at this
    rw [this]
    have hp : (1:ℝ) ≤ 4 * Real.pi^2 := by nlinarith [Real.two_le_pi]
    nlinarith [kSq_nonneg k]
  exact abs_le_of_sq_le_sq' h2 (lambda_pos k).le |> fun h => abs_le.2 h

theorem norm_thetaL_le (k : Frequency) : ‖thetaL k‖ ≤ 6 * Real.pi * lambda k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by have := (lambda_pos k).le; positivity)
  intro v
  rw [thetaL_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  have hv : ∀ j : Fin 3, |v j| ≤ ‖v‖ := fun j => by
    simpa using PiLp.norm_apply_le v j
  calc 2 * Real.pi * |∑ j : Fin 3, (k j : ℝ) * v j|
      ≤ 2 * Real.pi * ∑ j : Fin 3, |(k j : ℝ)| * |v j| := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ 2 * Real.pi * ∑ j : Fin 3, lambda k * ‖v‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul (abs_k_le_lambda k j) (hv j) (abs_nonneg _) (lambda_pos k).le
    _ = 6 * Real.pi * lambda k * ‖v‖ := by simp; ring

theorem character_hasFDerivAt' (k : Frequency) (x : Space) :
    HasFDerivAt (fun y : Space => A2.character k (coordinates y))
      (A2.character k (coordinates x) •
        (Complex.I • (Complex.ofRealCLM.comp (thetaL k)))) x := by
  have hlin : ∀ y : Space, (((A2.phase k (coordinates y) : ℝ) : ℂ) * Complex.I) =
      (Complex.I • (Complex.ofRealCLM.comp (thetaL k))) y := by
    intro y
    simp [A2.phase, thetaL_apply, coordinates]
    ring
  have h1 := (Complex.I • (Complex.ofRealCLM.comp (thetaL k))).hasFDerivAt (x := x)
  have h2 := h1.cexp
  show HasFDerivAt (fun y : Space => Complex.exp (((A2.phase k (coordinates y) : ℝ) : ℂ) * Complex.I)) _ x
  simp only [hlin]
  unfold A2.character
  rw [hlin x]
  exact h2

theorem norm_character (k : Frequency) (x : Space) : ‖A2.character k (coordinates x)‖ = 1 :=
  (A2.character_properties k).1 _


section Series
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

                                                                             
structure Tower (D : ℕ → Frequency → ℝ → G) : Prop where
  deriv : ∀ j k, ∀ t ∈ times, HasDerivWithinAt (D j k) (D (j+1) k t) times t
  bound : ∀ j p : ℕ, ∃ C, ∀ k, ∀ t ∈ times, lambda k ^ p * ‖D j k t‖ ≤ C

def fseries (D : ℕ → Frequency → ℝ → G) (z : SpaceTime) : G :=
  ∑' k, A2.character k (coordinates z.1) • D 0 k z.2

def dTower (D : ℕ → Frequency → ℝ → G) : ℕ → Frequency → ℝ → (SpaceTime →L[ℝ] G) :=
  fun j k t =>
    ((thetaL k).comp (ContinuousLinearMap.fst ℝ Space ℝ)).smulRight (Complex.I • D j k t) +
    (ContinuousLinearMap.snd ℝ Space ℝ).smulRight (D (j+1) k t)

theorem Tower.bB {D : ℕ → Frequency → ℝ → G} (hD : Tower D) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ k, ∀ t ∈ times, ‖D j k t‖ ≤ C * WeightKernel.B k := by
  obtain ⟨C, hC⟩ := hD.bound j 6
  refine ⟨max C 0, le_max_right _ _, fun k t ht => ?_⟩
  have h6 : 0 < lambda k ^ 6 := pow_pos (lambda_pos k) 6
  have h1 : ‖D j k t‖ ≤ max C 0 * (1 / lambda k ^ 6) := by
    rw [mul_one_div, le_div_iff₀ h6]
    have := hC k t ht
    nlinarith [le_max_left C 0]
  exact h1.trans (mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) (le_max_right _ _))

theorem Tower.contOn {D : ℕ → Frequency → ℝ → G} (hD : Tower D) (j : ℕ) (k : Frequency) :
    ContinuousOn (D j k) times :=
  fun t ht => (hD.deriv j k t ht).continuousWithinAt

theorem fseries_continuousOn {D : ℕ → Frequency → ℝ → G} (hD : Tower D) :
    ContinuousOn (fseries D) domain := by
  obtain ⟨C, hC0, hC⟩ := hD.bB 0
  unfold fseries
  apply continuousOn_tsum (u := fun k => C * WeightKernel.B k)
  · intro k
    have h1 : Continuous fun z : SpaceTime => A2.character k (coordinates z.1) :=
      (A2.character_properties k).2.comp (coordinates.continuous.comp continuous_fst)
    exact h1.continuousOn.smul ((hD.contOn 0 k).comp continuous_snd.continuousOn (fun z hz => hz.2))
  · exact WeightKernel.B_hasSum.summable.mul_left C
  · intro k z hz
    rw [norm_smul, norm_character, one_mul]
    exact hC k z.2 hz.2


theorem dTower_tower {D : ℕ → Frequency → ℝ → G} (hD : Tower D) : Tower (dTower D) := by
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


def openU : Set SpaceTime := univ ×ˢ Ioi 0

theorem openU_isOpen : IsOpen openU := isOpen_univ.prod isOpen_Ioi
theorem openU_convex : Convex ℝ openU := convex_univ.prod (convex_Ioi 0)
theorem openU_sub : openU ⊆ domain := fun z hz => ⟨mem_univ _, mem_Ici.2 (le_of_lt (mem_Ioi.1 hz.2))⟩
theorem closure_openU : closure openU = domain := by
  unfold openU domain
  rw [closure_prod_eq, closure_univ, closure_Ioi]

theorem term_hasFDerivAt {D : ℕ → Frequency → ℝ → G} (hD : Tower D) (k : Frequency)
    (z : SpaceTime) (hz : z ∈ openU) :
    HasFDerivAt (fun w : SpaceTime => A2.character k (coordinates w.1) • D 0 k w.2)
      (A2.character k (coordinates z.1) • dTower D 0 k z.2) z := by
  have ht : 0 < z.2 := hz.2
  have hDt : HasDerivAt (D 0 k) (D 1 k z.2) z.2 :=
    (hD.deriv 0 k z.2 (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)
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


theorem fseries_hasFDerivAt {D : ℕ → Frequency → ℝ → G} (hD : Tower D) (z : SpaceTime)
    (hz : z ∈ openU) : HasFDerivAt (fseries D) (fseries (dTower D) z) z := by
  obtain ⟨C, hC0, hC⟩ := (dTower_tower hD).bB 0
  obtain ⟨C', hC0', hC'⟩ := hD.bB 0
  have hx0 : ((0 : Space), (1 : ℝ)) ∈ openU := ⟨mem_univ _, by norm_num⟩
  have h := hasFDerivAt_tsum_of_isPreconnected (u := fun k => C * WeightKernel.B k)
    (f := fun k (w : SpaceTime) => A2.character k (coordinates w.1) • D 0 k w.2)
    (f' := fun k (w : SpaceTime) => A2.character k (coordinates w.1) • dTower D 0 k w.2)
    (WeightKernel.B_hasSum.summable.mul_left C) openU_isOpen openU_convex.isPreconnected
    (fun k w hw => term_hasFDerivAt hD k w hw)
    (fun k w hw => by rw [norm_smul, norm_character, one_mul]; exact hC k w.2 (openU_sub hw).2)
    hx0 ?_ hz
  · exact h
  · refine (WeightKernel.B_hasSum.summable.mul_left C').of_norm_bounded ?_
    intro k
    rw [norm_smul, norm_character, one_mul]
    exact hC' k 1 (by norm_num : (0:ℝ) ≤ 1)

theorem fseries_hasFDerivWithinAt {D : ℕ → Frequency → ℝ → G} (hD : Tower D) (z : SpaceTime)
    (hz : z ∈ domain) : HasFDerivWithinAt (fseries D) (fseries (dTower D) z) domain z := by
  rw [← closure_openU]
  have hdiff : DifferentiableOn ℝ (fseries D) openU :=
    fun w hw => (fseries_hasFDerivAt hD w hw).differentiableAt.differentiableWithinAt
  have hcont : ∀ y ∈ closure openU, ContinuousWithinAt (fseries D) openU y := by
    intro y hy
    rw [closure_openU] at hy
    exact ((fseries_continuousOn hD) y hy).mono openU_sub
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff openU_convex openU_isOpen hcont
  have h1 : ContinuousWithinAt (fseries (dTower D)) openU z :=
    ((fseries_continuousOn (dTower_tower hD)) z hz).mono openU_sub
  refine h1.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (fseries_hasFDerivAt hD w hw).fderiv.symm

theorem fseries_contDiffOn_nat (n : ℕ) : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] (D : ℕ → Frequency → ℝ → G), Tower D →
    ContDiffOn ℝ n (fseries D) domain := by
  induction n with
  | zero =>
    intro G _ _ _ D hD
    exact contDiffOn_zero.2 (fseries_continuousOn hD)
  | succ n ih =>
    intro G _ _ _ D hD
    rw [show ((n+1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderivWithin domain_unique]
    refine ⟨fun z hz => (fseries_hasFDerivWithinAt hD z hz).differentiableWithinAt,
      by simp, ?_⟩
    have := ih (SpaceTime →L[ℝ] G) (dTower D) (dTower_tower hD)
    refine this.congr (fun z hz => ?_)
    exact (fseries_hasFDerivWithinAt hD z hz).fderivWithin (domain_unique z hz)

theorem fseries_contDiffOn {D : ℕ → Frequency → ℝ → G} (hD : Tower D) :
    ContDiffOn ℝ ∞ (fseries D) domain :=
  contDiffOn_infty.2 fun n => fseries_contDiffOn_nat n G D hD

end Series


section Primitive
open A2

theorem reconstruction_real' (u : H3Vec) (hs : ∀ k j, u (-k) j = star (u k j)) :
    ∀ x j, star (reconstruct u x j) = reconstruct u x j := by
  have hp (k : Frequency) (x : Coords) : character (-k) x = star (character k x) := by
    have he : phase (-k) x = -phase k x := by simp [phase, neg_mul, Finset.sum_neg_distrib]
    unfold character
    rw [he]
    change Complex.exp ((-phase k x : ℝ) * Complex.I) = (starRingEnd ℂ) (Complex.exp ((phase k x : ℂ)*Complex.I))
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hreal (k : Frequency) (j : Fin 3) : physicalCoefficient u (-k) j = star (physicalCoefficient u k j) := by
    change (((lambda (-k)^3 : ℝ) : ℂ)⁻¹) * u (-k) j = star ((((lambda k^3 : ℝ) : ℂ)⁻¹) * u k j)
    rw [lambda_neg, hs k j]
    simp [star_mul, mul_comm]
  have heval (x : Coords) (j : Fin 3) : reconstruct u x j = ∑' k, character k x * physicalCoefficient u k j := by
    have h := (EuclideanSpace.proj j).map_tsum ((reconstruction_summable u).1 x)
    change (∑' k, term u k x) j = ∑' k, term u k x j at h
    simpa only [reconstruct, term, PiLp.smul_apply, smul_eq_mul] using h
  intro x j
  rw [heval]
  let e : Frequency ≃ Frequency :=
    { toFun := fun k => -k
      invFun := fun k => -k
      left_inv := by intro k; simp
      right_inv := by intro k; simp }
  calc
    star (∑' k, character k x * physicalCoefficient u k j) = ∑' k, star (character k x * physicalCoefficient u k j) := tsum_star
    _ = ∑' k, character (-k) x * physicalCoefficient u (-k) j := by
      apply tsum_congr
      intro k
      rw [hp, hreal]
      simp [star_mul, mul_comm]
    _ = ∑' k, character k x * physicalCoefficient u k j :=
      e.tsum_eq (fun k => character k x * physicalCoefficient u k j)

                                                                 
def mkH3 (m : Frequency → CSpace)
    (hm : Summable (fun k => ‖(((lambda k ^ 3 : ℝ) : ℂ)) • m k‖ ^ 2)) : H3Vec :=
  let vseq : Frequency → CSpace := fun k => (((lambda k ^ 3 : ℝ) : ℂ)) • m k
  have hv : Memℓp vseq 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
  ⟨vseq, hv⟩

theorem mkH3_phys (m : Frequency → CSpace) (hm) (k : Frequency) :
    physicalCoefficient (mkH3 m hm) k = m k := by
  have hn : (((lambda k^3 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 3 (ne_of_gt (lambda_pos k)))
  change (((lambda k^3 : ℝ) : ℂ)⁻¹) • ((((lambda k^3 : ℝ) : ℂ)) • m k) = m k
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem mkH3_reconstruct (m : Frequency → CSpace) (hm) (x : Coords) :
    reconstruct (mkH3 m hm) x = ∑' k, character k x • m k := by
  unfold reconstruct term
  simp only [mkH3_phys]

theorem complexify_realify (v : CSpace) (hv : ∀ j, star (v j) = v j) :
    Statement.complexify (realify v) = v := by
  ext j
  simp only [Statement.complexify, realify]
  have := hv j
  have him : (v j).im = 0 := by
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  simp [coordinates]
  apply Complex.ext <;> simp [him]

theorem fourier_realify_reconstruct (u : H3Vec) (hs : ∀ k j, u (-k) j = star (u k j))
    (k : Frequency) :
    Statement.fourierCoefficient (fun y => realify (reconstruct u (coordinates y))) k =
      physicalCoefficient u k := by
  rw [fourier_bridge, ← coefficient_recovery u k]
  congr 1
  funext x
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact complexify_realify _ (fun j => reconstruction_real' u hs x j)

end Primitive

end FourierSeriesSmooth

section DirectionalPrimitive
open Filter Topology

def omegaInv (k : Frequency) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I *
      (inner ℝ (frequencyReal k) Statement.driftDirection : ℝ))⁻¹)

def pmode (c : Frequency → CSpace) (k : Frequency) : CSpace :=
  if k = 0 then 0 else omegaInv k • c k

theorem kSq_le_lambda_sq (k : Frequency) : kSq k ≤ lambda k ^ 2 / (4 * Real.pi^2) := by
  have := Real.sq_sqrt (show 0 ≤ 1 + 4 * Real.pi^2 * kSq k by have := kSq_nonneg k; positivity)
  change lambda k^2 = _ at this
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith [kSq_nonneg k]

theorem norm_omegaInv_le (k : Frequency) (hk : k ≠ 0) :
    ‖omegaInv k‖ ≤ Statement.primitiveConstant * lambda k ^ 2 := by
  have hsd := cubic_small_divisor k hk
  set a := inner ℝ (frequencyReal k) Statement.driftDirection
  have hdl : 0 < Statement.directionLength := by
    unfold Statement.directionLength; apply Real.sqrt_pos.2; positivity
  have hk0 : 0 < kSq k := by
    by_contra h
    apply hk
    have h0 : kSq k = 0 := le_antisymm (not_lt.1 h) (kSq_nonneg k)
    unfold kSq at h0
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((k i : ℝ)))).1 h0 j
      (Finset.mem_univ j)
    exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hpos : 0 < 1 / (Statement.directionLength^3 * kSq k) := by positivity
  have ha : 0 < |a| := lt_of_lt_of_le hpos hsd
  unfold omegaInv
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have h2 : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2]
  have hb : (2 * Real.pi * |a|)⁻¹ ≤ Statement.directionLength^3 * kSq k / (2 * Real.pi) := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div,
      div_le_iff₀ (by positivity : 0 < Statement.directionLength^3 * kSq k)]
    have := (div_le_iff₀ (by positivity : 0 < Statement.directionLength^3 * kSq k)).1
      (show 1 / (Statement.directionLength^3 * kSq k) ≤ |a| from hsd)
    nlinarith [Real.pi_pos]
  refine hb.trans ?_
  unfold Statement.primitiveConstant
  have hk2 := kSq_le_lambda_sq k
  rw [div_le_iff₀ (by positivity)]
  calc Statement.directionLength ^ 3 * kSq k
      ≤ Statement.directionLength ^ 3 * (lambda k ^ 2 / (4 * Real.pi ^ 2)) :=
        mul_le_mul_of_nonneg_left hk2 (by positivity)
    _ = Statement.directionLength ^ 3 / (8 * Real.pi ^ 3) * lambda k ^ 2 * (2 * Real.pi) := by
        field_simp; ring

theorem norm_pmode_le (c : Frequency → CSpace) (k : Frequency) :
    ‖pmode c k‖ ≤ Statement.primitiveConstant * lambda k ^ 2 * ‖c k‖ := by
  unfold pmode
  split_ifs with hk
  · have h0 : 0 ≤ Statement.primitiveConstant := by
      unfold Statement.primitiveConstant Statement.directionLength; positivity
    simp only [norm_zero]
    exact mul_nonneg (mul_nonneg h0 (pow_nonneg (lambda_pos k).le 2)) (norm_nonneg _)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_omegaInv_le k hk) (norm_nonneg _)

theorem pmode_sum_bound (c : Frequency → CSpace) (r : ℕ)
    (hs : Summable (fun k => lambda k ^ (2*(r+2)) * ‖c k‖^2)) :
    Summable (fun k => lambda k ^ (2*r) * ‖pmode c k‖^2) ∧
    Real.sqrt (∑' k, lambda k ^ (2*r) * ‖pmode c k‖^2) ≤
      Statement.primitiveConstant * Real.sqrt (∑' k, lambda k ^ (2*(r+2)) * ‖c k‖^2) := by
  have hD : 0 ≤ Statement.primitiveConstant := by unfold Statement.primitiveConstant Statement.directionLength; positivity
  have hterm : ∀ k, lambda k ^ (2*r) * ‖pmode c k‖^2 ≤
      Statement.primitiveConstant^2 * (lambda k ^ (2*(r+2)) * ‖c k‖^2) := by
    intro k
    have h1 := norm_pmode_le c k
    have hl := (lambda_pos k).le
    have h2 : ‖pmode c k‖^2 ≤ (Statement.primitiveConstant * lambda k ^ 2 * ‖c k‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc lambda k ^ (2*r) * ‖pmode c k‖^2
        ≤ lambda k ^ (2*r) * (Statement.primitiveConstant * lambda k ^ 2 * ‖c k‖)^2 :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hl _)
      _ = Statement.primitiveConstant^2 * (lambda k ^ (2*(r+2)) * ‖c k‖^2) := by ring
  have hS := (hs.mul_left (Statement.primitiveConstant^2)).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _)) hterm
  refine ⟨hS, ?_⟩
  have hle := hS.tsum_le_tsum hterm (hs.mul_left _)
  rw [tsum_mul_left] at hle
  calc Real.sqrt (∑' k, lambda k ^ (2*r) * ‖pmode c k‖^2)
      ≤ Real.sqrt (Statement.primitiveConstant^2 * ∑' k, lambda k ^ (2*(r+2)) * ‖c k‖^2) :=
        Real.sqrt_le_sqrt hle
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD]


def phaseFun (k : Frequency) (y : Space) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (∑ l : Fin 3, (k l : ℂ) * ((coordinates y l : ℝ) : ℂ)))

def phiF (k : Frequency) (F : SpaceTime → Space) (z : SpaceTime) : CSpace :=
  phaseFun k z.1 • complexifyCLM (F z)

theorem phaseFun_contDiff (k : Frequency) : ContDiff ℝ ∞ (phaseFun k) := by
  unfold phaseFun
  apply Complex.contDiff_exp.comp
  apply contDiff_const.mul
  apply ContDiff.sum; intro l _
  apply contDiff_const.mul
  exact Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.proj l).contDiff.comp coordinates.contDiff)

theorem fourier_eq_cubeIntegral (F : SpaceTime → Space) (k : Frequency) (t : ℝ) :
    Statement.fourierCoefficient (fun x => F (x,t)) k =
      Statement.cubeIntegral (fun y => phiF k F (y,t)) := by
  unfold Statement.fourierCoefficient Statement.cubeIntegral phiF phaseFun
  simp [complexify_eq]

theorem phiF_smooth (k : Frequency) (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F domain) :
    ContDiffOn ℝ ∞ (phiF k F) domain :=
  ((phaseFun_contDiff k).comp contDiff_fst).contDiffOn.smul
    (complexifyCLM.contDiff.comp_contDiffOn hF)

theorem timePartial_phiF (k : Frequency) (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F domain)
    (z : SpaceTime) (hz : z ∈ domain) :
    Statement.timePartial (phiF k F) z = phiF k (Statement.timePartial F) z := by
  have hd1 : HasFDerivWithinAt F (fderivWithin ℝ F domain z) domain z :=
    ((hF.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hd2 : HasFDerivWithinAt (fun w : SpaceTime => complexifyCLM (F w))
      (complexifyCLM.comp (fderivWithin ℝ F domain z)) domain z :=
    complexifyCLM.hasFDerivAt.comp_hasFDerivWithinAt z hd1
  have hp : HasFDerivWithinAt (fun w : SpaceTime => phaseFun k w.1)
      ((fderiv ℝ (phaseFun k) z.1).comp (ContinuousLinearMap.fst ℝ Space ℝ)) domain z :=
    ((((phaseFun_contDiff k).differentiable (by simp)) z.1).hasFDerivAt.comp z
      hasFDerivAt_fst).hasFDerivWithinAt
  have h : HasFDerivWithinAt (fun w : SpaceTime => phaseFun k w.1 • complexifyCLM (F w)) _ domain z :=
    hp.smul hd2
  unfold Statement.timePartial Statement.derivative
  show (fderivWithin ℝ (fun w => phaseFun k w.1 • complexifyCLM (F w)) domain z) timeDirection = _
  rw [h.fderivWithin (domain_unique z hz)]
  simp [phiF, timeDirection, Statement.timePartial, Statement.derivative]

theorem coef_hasDerivWithinAt (F : SpaceTime → Space) (hF : ContDiffOn ℝ ∞ F domain)
    (k : Frequency) (t : ℝ) (ht : t ∈ times) :
    HasDerivWithinAt (fun s => Statement.fourierCoefficient (fun x => F (x,s)) k)
      (Statement.fourierCoefficient (fun x => Statement.timePartial F (x,t)) k) times t := by
  have h := stepA2_cubeIntegral_time_hasDerivWithinAt (phiF k F) (phiF_smooth k F hF) t ht
  simp only [fourier_eq_cubeIntegral]
  convert h using 2
  funext x
  exact (timePartial_phiF k F hF (x, t) ⟨mem_univ _, ht⟩).symm


def Gj (f : Velocity) (j : ℕ) : Velocity := Statement.timePartial^[j] f

theorem Gj_smooth (f : Velocity) (hf : ContDiffOn ℝ ∞ f domain) (j : ℕ) :
    ContDiffOn ℝ ∞ (Gj f j) domain := by
  induction j with
  | zero => exact hf
  | succ j ih => unfold Gj at *; rw [Function.iterate_succ_apply']; exact timePartial_smooth _ ih

theorem Gj_periodic (f : Velocity) (hf : ContDiffOn ℝ ∞ f domain) (hp : Statement.Periodic f)
    (j : ℕ) : Statement.Periodic (Gj f j) := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    unfold Gj at *; rw [Function.iterate_succ_apply']
    exact timePartial_periodic _ (Gj_smooth f hf j) ih

def decayIdx (n : ℕ) (i : Fin 3) : Fin 3 → ℕ := fun l => if l = i then n else 0

theorem mixed_decayIdx (n : ℕ) (i : Fin 3) (m : ℕ) (f : Velocity) :
    Statement.mixedPartial (decayIdx n i) m f =
      (Statement.«partial» i)^[n] (Statement.timePartial^[m] f) := by
  fin_cases i <;> simp [Statement.mixedPartial, decayIdx]

def forceTower (f : Velocity) : ℕ → Frequency → ℝ → CSpace := fun j k t =>
  pmode (fun q => Statement.fourierCoefficient (fun x => Gj f j (x,t)) q) k

theorem forceTower_tower (f : Velocity) (hf : Statement.ForceAdmissible f) :
    Tower (forceTower f) := by
  have hfs : ContDiffOn ℝ ∞ f domain := hf.force_smooth
  constructor
  · intro j k t ht
    unfold forceTower pmode
    split_ifs with hk
    · exact hasDerivWithinAt_const _ _ _
    · have h := coef_hasDerivWithinAt (Gj f j) (Gj_smooth f hfs j) k t ht
      have he : Statement.timePartial (Gj f j) = Gj f (j+1) := by
        unfold Gj; rw [Function.iterate_succ_apply']
      rw [he] at h
      exact h.const_smul (omegaInv k)
  · intro j p
                                              
    obtain ⟨C0, hC0, hb0⟩ := hf.force_decay (fun _ => 0) j 0 le_rfl
    choose Cs hCs hbs using fun i : Fin 3 => hf.force_decay (decayIdx (2*p+2) i) j 0 le_rfl
    set K := C0 + ∑ i, Cs i with hK
    have hsC : ∀ i, Cs i ≤ ∑ l, Cs l := fun i =>
      Finset.single_le_sum (fun l _ => (hCs l).le) (Finset.mem_univ i)
    have hsC0 : 0 ≤ ∑ l, Cs l := Finset.sum_nonneg (fun l _ => (hCs l).le)
    have hpow : ∀ t : ℝ, (1 + |t|) ^ (-(0:ℝ)) = 1 := by intro t; simp
    refine ⟨Statement.primitiveConstant * (4^(p+1) * (4 * K)), fun k t ht => ?_⟩
    have hmem : ∀ x : Space, (x,t) ∈ domain := fun x => ⟨mem_univ _, ht⟩
    have h0 : ∀ x, ‖Gj f j (x,t) - 0‖ ≤ K := by
      intro x
      have := hb0 (x,t) (hmem x)
      rw [mixed_zero, hpow, mul_one] at this
      rw [sub_zero]; unfold Gj; linarith
    have hN : ∀ i x, ‖(Statement.«partial» i)^[2*p+2] (Gj f j) (x,t)‖ ≤ K := by
      intro i x
      have := hbs i (x,t) (hmem x)
      rw [mixed_decayIdx, hpow, mul_one] at this
      unfold Gj; linarith [hsC i]
    have hdec := slice_coeff_decay (Gj f j) (Gj_smooth f hfs j) (Gj_periodic f hfs hf.force_periodic j)
      p t ht 0 K h0 hN k
    simp only [sub_zero] at hdec
    have hD0 : 0 ≤ Statement.primitiveConstant := by
      unfold Statement.primitiveConstant Statement.directionLength; positivity
    have hl := one_le_lambda' k
    have hpm := norm_pmode_le (fun q => Statement.fourierCoefficient (fun x => Gj f j (x,t)) q) k
    have hlp : lambda k ^ (p+2) ≤ lambda k ^ (2*(p+1)) := pow_le_pow_right₀ hl (by omega)
    calc lambda k ^ p * ‖forceTower f j k t‖
        ≤ lambda k ^ p * (Statement.primitiveConstant * lambda k ^ 2 *
            ‖Statement.fourierCoefficient (fun x => Gj f j (x,t)) k‖) :=
          mul_le_mul_of_nonneg_left hpm (pow_nonneg (lambda_pos k).le _)
      _ = Statement.primitiveConstant * (lambda k ^ (p+2) *
            ‖Statement.fourierCoefficient (fun x => Gj f j (x,t)) k‖) := by ring
      _ ≤ Statement.primitiveConstant * (lambda k ^ (2*(p+1)) *
            ‖Statement.fourierCoefficient (fun x => Gj f j (x,t)) k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlp (norm_nonneg _)) hD0
      _ ≤ Statement.primitiveConstant * (4^(p+1) * (4 * K)) :=
          mul_le_mul_of_nonneg_left hdec hD0


def realifyCLM : CSpace →L[ℝ] Space :=
  (coordinates.symm : Coords ≃L[ℝ] Space).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => Complex.reCLM.comp
      ((EuclideanSpace.proj j : CSpace →L[ℂ] ℂ).restrictScalars ℝ))

theorem realify_eq (v : CSpace) : realify v = realifyCLM v := rfl

theorem character_integral_zero (k : Frequency) (hk : k ≠ 0) :
    (∫ x in A2.cube, A2.character (-k) x) = 0 := by
  have h := A2.character_orthogonality k 0
  have h0 : ∀ x, A2.character 0 x = 1 := by intro x; simp [A2.character, A2.phase]
  simp only [h0, mul_one, hk, if_false] at h
  exact h

theorem fourier_sub_const (F : Space → Space) (hF : Continuous F) (c : Space) (k : Frequency)
    (hk : k ≠ 0) :
    Statement.fourierCoefficient (fun x => F x - c) k = Statement.fourierCoefficient F k := by
  rw [fourier_bridge, fourier_bridge]
  unfold A2.coefficient
  simp only [complexify_eq, map_sub, smul_sub]
  have hi1 : IntegrableOn (fun x : Coords => A2.character (-k) x •
      complexifyCLM (F (coordinates.symm x))) A2.cube :=
    ((A2.character_properties (-k)).2.smul
      (complexifyCLM.continuous.comp (hF.comp coordinates.symm.continuous))).integrableOn_Icc
  have hi2 : IntegrableOn (fun x : Coords => A2.character (-k) x • complexifyCLM c) A2.cube :=
    ((A2.character_properties (-k)).2.smul continuous_const).integrableOn_Icc
  rw [integral_sub hi1 hi2, integral_smul_const, character_integral_zero k hk, zero_smul, sub_zero]

theorem primitiveMode_eq (f : Velocity) (hf : Statement.ForceAdmissible f) (t : ℝ) (ht : t ∈ times)
    (k : Frequency) : primitiveMode f t k = forceTower f 0 k t := by
  unfold primitiveMode forceTower pmode
  split_ifs with hk
  · rfl
  · unfold omegaInv Gj
    congr 1
    show Statement.fourierCoefficient (fun x => f (x,t) - Statement.meanForce f t) k = _
    have hc : Continuous fun x : Space => f (x,t) :=
      (hf.force_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const)
        (fun x => (⟨mem_univ _, ht⟩ : (x,t) ∈ domain))).continuous
    rw [fourier_sub_const _ hc _ k hk]
    rfl

theorem primitive_eq (f : Velocity) (hf : Statement.ForceAdmissible f) (z : SpaceTime)
    (hz : z ∈ domain) : primitive f z = realifyCLM (fseries (forceTower f) z) := by
  unfold primitive fseries
  rw [realify_eq]
  congr 2; funext k
  rw [primitiveMode_eq f hf z.2 hz.2 k]

theorem primitive_smooth (f : Velocity) (hf : Statement.ForceAdmissible f) :
    Smooth (primitive f) := by
  have h := realifyCLM.contDiff.comp_contDiffOn (fseries_contDiffOn (forceTower_tower f hf))
  exact h.congr (fun z hz => primitive_eq f hf z hz)


theorem coef_conj (F : Space → Space) (hF : Continuous F) (k : Frequency) (j : Fin 3) :
    Statement.fourierCoefficient F (-k) j = star (Statement.fourierCoefficient F k j) := by
  set Q : Coords → CSpace := fun x => complexifyCLM (F (coordinates.symm x)) with hQ
  have hQc : Continuous Q := complexifyCLM.continuous.comp (hF.comp coordinates.symm.continuous)
  have hbr : ∀ q, Statement.fourierCoefficient F q = A2.coefficient Q q := by
    intro q; rw [fourier_bridge]; rfl
  rw [hbr, hbr, coefficient_component Q hQc, coefficient_component Q hQc]
  have hreal : ∀ x, star (Q x j) = Q x j := by intro x; simp [hQ, complexifyCLM]
  rw [Complex.star_def, ← integral_conj]
  congr 1; funext x
  have h1 := star_character k x
  have h2 := hreal x
  rw [Complex.star_def] at h1 h2
  rw [map_mul, h1, h2, neg_neg]

theorem omegaInv_neg (k : Frequency) : omegaInv (-k) = star (omegaInv k) := by
  unfold omegaInv
  have hf : frequencyReal (-k) = -frequencyReal k := by
    unfold frequencyReal; rw [← map_neg]; congr 1; funext j; simp
  rw [hf, inner_neg_left, star_inv₀]
  congr 1
  simp [Complex.conj_ofReal]

theorem pmode_conj (c : Frequency → CSpace) (hc : ∀ k j, c (-k) j = star (c k j))
    (k : Frequency) (j : Fin 3) : pmode c (-k) j = star (pmode c k j) := by
  unfold pmode
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    rw [if_neg hk', if_neg hk]
    simp only [PiLp.smul_apply, smul_eq_mul, star_mul', omegaInv_neg, hc k j]

theorem Tower.h3_summable {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (t : ℝ) (ht : t ∈ times) :
    Summable (fun k => ‖(((lambda k ^ 3 : ℝ) : ℂ)) • D 0 k t‖ ^ 2) := by
  obtain ⟨C, hC⟩ := hD.bound 0 9
  have hterm : ∀ k, ‖(((lambda k ^ 3 : ℝ) : ℂ)) • D 0 k t‖ ^ 2 ≤ C^2 * WeightKernel.B k := by
    intro k
    have hl := one_le_lambda' k
    have hl0 := lambda_pos k
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl0.le 3)]
    have h1 := hC k t ht
    have hA : 0 ≤ lambda k ^ 9 * ‖D 0 k t‖ := mul_nonneg (pow_nonneg hl0.le _) (norm_nonneg _)
    have h12 : 0 < lambda k ^ 6 := pow_pos hl0 6
    have hsq : (lambda k ^ 9 * ‖D 0 k t‖)^2 ≤ C^2 := pow_le_pow_left₀ hA h1 2
    have hm := WeightKernel.kernel_majorant k
    have h2 : (lambda k ^ 3 * ‖D 0 k t‖) ^ 2 ≤ C^2 * (1 / lambda k ^ 6) := by
      rw [mul_one_div, le_div_iff₀ h12]
      have : lambda k ^ 6 ≤ lambda k ^ 12 := pow_le_pow_right₀ hl (by norm_num)
      calc (lambda k ^ 3 * ‖D 0 k t‖) ^ 2 * lambda k ^ 6
          ≤ (lambda k ^ 3 * ‖D 0 k t‖) ^ 2 * lambda k ^ 12 :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = (lambda k ^ 9 * ‖D 0 k t‖)^2 := by ring
        _ ≤ C^2 := hsq
    exact h2.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg C))
  exact (WeightKernel.B_hasSum.summable.mul_left (C^2)).of_nonneg_of_le (fun _ => sq_nonneg _) hterm


def uT {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (t : ℝ) (ht : t ∈ times) : H3Vec :=
  mkH3 (fun k => D 0 k t) (hD.h3_summable t ht)

theorem fseries_eq_reconstruct {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (t : ℝ)
    (ht : t ∈ times) (x : Space) :
    fseries D (x,t) = A2.reconstruct (uT hD t ht) (coordinates x) := by
  unfold uT fseries; rw [mkH3_reconstruct]

theorem uT_conj {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (t : ℝ) (ht : t ∈ times)
    (hs : ∀ k j, D 0 (-k) t j = star (D 0 k t j)) :
    ∀ k j, (uT hD t ht) (-k) j = star ((uT hD t ht) k j) := by
  intro k j
  show ((((lambda (-k) ^ 3 : ℝ) : ℂ)) • D 0 (-k) t) j = star (((((lambda k ^ 3 : ℝ) : ℂ)) • D 0 k t) j)
  rw [lambda_neg]
  simp only [PiLp.smul_apply, smul_eq_mul, star_mul', hs k j, Complex.star_def, Complex.conj_ofReal]

theorem slice_coeffs {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (t : ℝ) (ht : t ∈ times)
    (hs : ∀ k j, D 0 (-k) t j = star (D 0 k t j)) (k : Frequency) :
    Statement.fourierCoefficient (fun x => realifyCLM (fseries D (x,t))) k = D 0 k t := by
  have : (fun x => realifyCLM (fseries D (x,t))) =
      fun y => realify (A2.reconstruct (uT hD t ht) (coordinates y)) := by
    funext y; rw [fseries_eq_reconstruct hD t ht y, realify_eq]
  rw [this, fourier_realify_reconstruct _ (uT_conj hD t ht hs), uT, mkH3_phys]

theorem slice_mean {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (t : ℝ) (ht : t ∈ times) :
    Statement.cubeIntegral (fun x => realifyCLM (fseries D (x,t))) = realifyCLM (D 0 0 t) := by
  unfold Statement.cubeIntegral
  simp only [fseries_eq_reconstruct hD t ht, ContinuousLinearEquiv.apply_symm_apply]
  have hi : IntegrableOn (fun x => A2.reconstruct (uT hD t ht) x) Statement.cube :=
    (A2.reconstruction_continuous _).integrableOn_Icc
  rw [realifyCLM.integral_comp_comm hi]
  congr 1
  have h := A2.coefficient_recovery (uT hD t ht) 0
  have h0 : ∀ x, A2.character (-0) x = 1 := by intro x; simp [A2.character, A2.phase]
  unfold A2.coefficient at h
  simp only [h0, one_smul] at h
  rw [show Statement.cube = A2.cube from rfl, h, uT, mkH3_phys]

theorem forceTower_conj (f : Velocity) (hf : Statement.ForceAdmissible f) (j : ℕ) (t : ℝ)
    (ht : t ∈ times) : ∀ k l, forceTower f j (-k) t l = star (forceTower f j k t l) := by
  intro k l
  unfold forceTower
  apply pmode_conj
  intro q i
  apply coef_conj
  exact ((Gj_smooth f hf.force_smooth j).comp_contDiff (contDiff_id.prodMk contDiff_const)
    (fun x => (⟨mem_univ _, ht⟩ : (x,t) ∈ domain))).continuous


def shiftT (D : ℕ → Frequency → ℝ → CSpace) : ℕ → Frequency → ℝ → CSpace := fun j => D (j+1)

theorem shiftT_tower {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) : Tower (shiftT D) :=
  ⟨fun j k t ht => hD.deriv (j+1) k t ht, fun j p => hD.bound (j+1) p⟩

theorem fseries_dTower_apply {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (z : SpaceTime)
    (hz : z ∈ domain) (w : SpaceTime) :
    fseries (dTower D) z w = ∑' k, A2.character k (coordinates z.1) • dTower D 0 k z.2 w := by
  obtain ⟨C, hC0, hC⟩ := (dTower_tower hD).bB 0
  have hsum : Summable (fun k => A2.character k (coordinates z.1) • dTower D 0 k z.2) := by
    refine (WeightKernel.B_hasSum.summable.mul_left C).of_norm_bounded ?_
    intro k; rw [norm_smul, norm_character, one_mul]; exact hC k z.2 hz.2
  unfold fseries
  have := (ContinuousLinearMap.apply ℝ CSpace w).map_tsum hsum
  simpa using this

theorem fderivWithin_real_series {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (P : Velocity)
    (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z)) (z : SpaceTime) (hz : z ∈ domain) :
    fderivWithin ℝ P domain z = realifyCLM.comp (fseries (dTower D) z) := by
  have h1 := (realifyCLM.hasFDerivAt (x := fseries D z)).comp_hasFDerivWithinAt z
    (fseries_hasFDerivWithinAt hD z hz)
  have h1' : HasFDerivWithinAt (fun w => realifyCLM (fseries D w))
      (realifyCLM.comp (fseries (dTower D) z)) domain z := h1
  have h2 : HasFDerivWithinAt P (realifyCLM.comp (fseries (dTower D) z)) domain z :=
    h1'.congr (fun w hw => hP w hw) (hP z hz)
  exact h2.fderivWithin (domain_unique z hz)

theorem timePartial_real_series {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (P : Velocity)
    (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z)) (z : SpaceTime) (hz : z ∈ domain) :
    Statement.timePartial P z = realifyCLM (fseries (shiftT D) z) := by
  unfold Statement.timePartial Statement.derivative
  rw [fderivWithin_real_series hD P hP z hz, ContinuousLinearMap.comp_apply,
    fseries_dTower_apply hD z hz]
  congr 1
  unfold fseries shiftT
  congr 1; funext k
  simp [dTower, timeDirection]

theorem direction_real_series {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (P : Velocity)
    (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z)) (z : SpaceTime) (hz : z ∈ domain)
    (v : Space) :
    Statement.derivative P z (v,0) = realifyCLM (∑' k, A2.character k (coordinates z.1) •
      ((thetaL k v : ℂ) * Complex.I) • D 0 k z.2) := by
  unfold Statement.derivative
  rw [fderivWithin_real_series hD P hP z hz, ContinuousLinearMap.comp_apply,
    fseries_dTower_apply hD z hz]
  congr 1
  congr 1; funext k
  congr 1
  simp only [dTower, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    zero_smul, add_zero]
  rw [← Complex.coe_smul, smul_smul]


theorem thetaL_inner (k : Frequency) (v : Space) :
    thetaL k v = 2 * Real.pi * inner ℝ (frequencyReal k) v := by
  rw [thetaL_apply]
  congr 1
  simp [frequencyReal, PiLp.inner_apply, coordinates, mul_comm]

theorem realify_complexify' (v : Space) : realifyCLM (complexifyCLM v) = v := by
  ext j; simp [realifyCLM, complexifyCLM, coordinates]

theorem pmode_congr (c c' : Frequency → CSpace) (h : ∀ k, k ≠ 0 → c k = c' k) :
    pmode c = pmode c' := by
  funext k; unfold pmode; split_ifs with hk
  · rfl
  · rw [h k hk]

theorem coords_single (j : Fin 3) : coordinates (EuclideanSpace.single j 1) = Pi.single j 1 := by
  rw [← coords_symm_single]; simp

theorem directional_primitive_core (f : Velocity) (hf : Statement.ForceAdmissible f) :
    GlobalForce (primitive f) ∧
      (∀ z ∈ domain, Statement.derivative (primitive f) z (Statement.driftDirection,0) =
        Statement.centeredForce f z) ∧
      (∀ r : ℕ, r ≤ 5 → ∀ t ∈ times,
        hnorm r (primitive f) t ≤ Statement.primitiveConstant * Statement.gNorm f (r+2) t) ∧
      (∀ r : ℕ, r ≤ 3 → ∀ t ∈ times,
        hnorm r (Statement.timePartial (primitive f)) t ≤
          Statement.primitiveConstant * Statement.gtNorm f (r+2) t) := by
  have hfs : ContDiffOn ℝ ∞ f domain := hf.force_smooth
  obtain ⟨hbud, _, _, hcent, _⟩ := clay_force_core f hf
  set D := forceTower f with hDdef
  have hD : Tower D := forceTower_tower f hf
  have hP : ∀ z ∈ domain, primitive f z = realifyCLM (fseries D z) := primitive_eq f hf
  have hmem : ∀ t ∈ times, ∀ x : Space, (x,t) ∈ domain := fun t ht x => ⟨mem_univ _, ht⟩
  have hD00 : ∀ t, D 0 0 t = 0 := by intro t; simp [hDdef, forceTower, pmode]
                     
  have hfc : ∀ t ∈ times, Continuous fun x : Space => f (x,t) := fun t ht =>
    (hfs.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun x => hmem t ht x)).continuous
  have hftc : ∀ t ∈ times, Continuous fun x : Space => Statement.timePartial f (x,t) := fun t ht =>
    ((timePartial_smooth f hfs).comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun x => hmem t ht x)).continuous
                             
  set cc : ℝ → Frequency → CSpace := fun t k =>
    Statement.fourierCoefficient (fun x => Statement.centeredForce f (x,t)) k with hccdef
  have hD0 : ∀ t ∈ times, (fun k => D 0 k t) = pmode (cc t) := by
    intro t ht
    have : (fun k => D 0 k t) = pmode (fun q => Statement.fourierCoefficient (fun x => Gj f 0 (x,t)) q) := rfl
    rw [this]
    apply pmode_congr
    intro k hk
    show Statement.fourierCoefficient (fun x => f (x,t)) k =
      Statement.fourierCoefficient (fun x => f (x,t) - Statement.meanForce f t) k
    rw [fourier_sub_const _ (hfc t ht) _ k hk]
  refine ⟨⟨primitive_smooth f hf, ?_, ?_⟩, ?_, ?_, ?_⟩
  ·            
    intro z hz j
    unfold primitive
    congr 2; funext k
    rw [map_add, coords_single, A2.character_periodic]
  ·             
    intro t ht
    show Statement.cubeIntegral (fun x => primitive f (x,t)) = 0
    have : (fun x => primitive f (x,t)) = fun x => realifyCLM (fseries D (x,t)) :=
      funext fun x => hP (x,t) (hmem t ht x)
    rw [this, slice_mean hD t ht, hD00, map_zero]
  ·                                        
    intro z hz
    rw [direction_real_series hD (primitive f) hP z hz]
    set t := z.2
    have ht : t ∈ times := hz.2
                                                    
    set Fc : Coords → CSpace := fun x => complexifyCLM (Statement.centeredForce f (coordinates.symm x, t))
      with hFcdef
    have hcs : ContDiff ℝ ∞ (fun x : Space => Statement.centeredForce f (x,t)) :=
      hcent.smooth.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun x => hmem t ht x)
    have hFc : ContDiff ℝ ∞ Fc := complexifyCLM.contDiff.comp (hcs.comp coordinates.symm.contDiff)
    have hpFc : A2.periodicVector Fc := by
      intro x j; simp only [hFcdef]
      rw [coords_symm_add_single, hcent.periodic (coordinates.symm x, t) (hmem t ht _) j]
    obtain ⟨u, ⟨hcoef, hrec⟩, _⟩ := A2.smooth_physical_roundtrip Fc hFc hpFc
    have hbr : ∀ k, cc t k = A2.coefficient Fc k := by
      intro k; show Statement.fourierCoefficient _ k = _; rw [fourier_bridge]; rfl
    have hc0 : cc t 0 = 0 := by
      have hm := hcent.mean_zero t ht
      unfold spatialMean at hm
      rw [hbr]
      unfold A2.coefficient
      have h0 : ∀ x, A2.character (-0) x = 1 := by intro x; simp [A2.character, A2.phase]
      simp only [h0, one_smul, hFcdef]
      have hi : IntegrableOn (fun x : Coords => Statement.centeredForce f (coordinates.symm x, t)) A2.cube :=
        (hcs.continuous.comp coordinates.symm.continuous).integrableOn_Icc
      rw [complexifyCLM.integral_comp_comm hi]
      unfold Statement.cubeIntegral at hm
      rw [show A2.cube = Statement.cube from rfl, hm, map_zero]
    have hterm : ∀ k, ((thetaL k Statement.driftDirection : ℂ) * Complex.I) • D 0 k t = cc t k := by
      intro k
      have : D 0 k t = pmode (cc t) k := congrFun (hD0 t ht) k
      rw [this]
      unfold pmode
      split_ifs with hk
      · rw [smul_zero, hk, hc0]
      · rw [smul_smul]
        have hsd := cubic_small_divisor k hk
        have hdl : 0 < Statement.directionLength := by
          unfold Statement.directionLength; apply Real.sqrt_pos.2; positivity
        have hk0 : 0 < kSq k := by
          by_contra h
          apply hk
          have h0 : kSq k = 0 := le_antisymm (not_lt.1 h) (kSq_nonneg k)
          unfold kSq at h0
          funext j
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((k i : ℝ)))).1 h0 j
            (Finset.mem_univ j)
          exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 this
        have hpos : 0 < 1 / (Statement.directionLength^3 * kSq k) := by positivity
        have ha : (inner ℝ (frequencyReal k) Statement.driftDirection : ℝ) ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hsd; linarith
        have hone : ((thetaL k Statement.driftDirection : ℂ) * Complex.I) * omegaInv k = 1 := by
          unfold omegaInv
          rw [thetaL_inner]
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          have ha' : ((inner ℝ (frequencyReal k) Statement.driftDirection : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast ha
          push_cast
          field_simp
        rw [hone, one_smul]
    simp only [hterm, hbr]
    have hrc : (∑' k, A2.character k (coordinates z.1) • A2.coefficient Fc k) = Fc (coordinates z.1) := by
      have := congrFun hrec (coordinates z.1)
      unfold A2.reconstruct A2.term at this
      simp only [hcoef] at this
      exact this
    rw [hrc, hFcdef]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [realify_complexify']
  ·                  
    intro r hr t ht
    have hsl : (fun x => primitive f (x,t)) = fun x => realifyCLM (fseries D (x,t)) :=
      funext fun x => hP (x,t) (hmem t ht x)
    unfold hnorm Statement.sobolevNorm Statement.sobolevSquare
    rw [hsl]
    have hco : ∀ k, Statement.fourierCoefficient (fun x => realifyCLM (fseries D (x,t))) k =
        pmode (cc t) k := by
      intro k
      rw [slice_coeffs hD t ht (forceTower_conj f hf 0 t ht)]
      exact congrFun (hD0 t ht) k
    simp only [hco]
    have hs := hbud.1 t ht (r+2) (by omega)
    exact (pmode_sum_bound (cc t) r hs).2
  ·                          
    intro r hr t ht
    have hsl : (fun x => Statement.timePartial (primitive f) (x,t)) =
        fun x => realifyCLM (fseries (shiftT D) (x,t)) :=
      funext fun x => timePartial_real_series hD (primitive f) hP (x,t) (hmem t ht x)
    unfold hnorm Statement.sobolevNorm Statement.sobolevSquare
    rw [hsl]
    set ct : Frequency → CSpace := fun k =>
      Statement.fourierCoefficient (fun x => Statement.timePartial (Statement.centeredForce f) (x,t)) k
      with hctdef
    have hco : ∀ k, Statement.fourierCoefficient (fun x => realifyCLM (fseries (shiftT D) (x,t))) k =
        pmode ct k := by
      intro k
      rw [slice_coeffs (shiftT_tower hD) t ht (forceTower_conj f hf 1 t ht)]
      show forceTower f 1 k t = _
      unfold forceTower
      revert k
      rw [← funext_iff]
      apply pmode_congr
      intro k hk
      rw [hctdef]; simp only
      have he : (fun x => Statement.timePartial (Statement.centeredForce f) (x,t)) =
          fun x => Statement.timePartial f (x,t) -
            Statement.cubeIntegral (fun y => Statement.timePartial f (y, t)) :=
        funext fun x => timePartial_centered f hfs (x,t) (hmem t ht x)
      rw [he, fourier_sub_const _ (hftc t ht) _ k hk]
      rfl
    simp only [hco]
    have hs10 := hbud.2.1 t ht
    have hs : Summable (fun k => lambda k ^ (2*(r+2)) * ‖ct k‖^2) := by
      refine hs10.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _))
        (fun k => mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (one_le_lambda' k) (by omega)) (sq_nonneg _))
    exact (pmode_sum_bound ct r hs).2

end DirectionalPrimitive

section ResponseDecomposition
open Filter Topology

theorem fourier_add (F G : Space → Space) (hF : Continuous F) (hG : Continuous G) (k : Frequency) :
    Statement.fourierCoefficient (fun x => F x + G x) k =
      Statement.fourierCoefficient F k + Statement.fourierCoefficient G k := by
  unfold Statement.fourierCoefficient
  simp only [complexify_eq, map_add, smul_add]
  have hc : Continuous fun x : Coords =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (∑ j : Fin 3, (k j : ℂ) * (x j : ℂ))) := by
    fun_prop
  rw [integral_add]
  · exact (hc.smul (complexifyCLM.continuous.comp (hF.comp coordinates.symm.continuous))).integrableOn_Icc
  · exact (hc.smul (complexifyCLM.continuous.comp (hG.comp coordinates.symm.continuous))).integrableOn_Icc

theorem fourier_smul (F : Space → Space) (c : ℝ) (k : Frequency) :
    Statement.fourierCoefficient (fun x => c • F x) k = (c : ℂ) • Statement.fourierCoefficient F k := by
  unfold Statement.fourierCoefficient
  simp only [complexify_eq, map_smul]
  rw [← integral_smul]
  congr 1; funext x
  rw [smul_comm, ← Complex.coe_smul]

theorem fourier_neg (F : Space → Space) (k : Frequency) :
    Statement.fourierCoefficient (fun x => -F x) k = -Statement.fourierCoefficient F k := by
  have := fourier_smul F (-1) k
  simp only [neg_smul, one_smul] at this
  rw [this]; simp

theorem sobolevNorm_smul (F : Space → Space) (c : ℝ) (r : ℕ) :
    Statement.sobolevNorm r (fun x => c • F x) = |c| * Statement.sobolevNorm r F := by
  unfold Statement.sobolevNorm Statement.sobolevSquare
  simp only [fourier_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have : ∀ k, lambda k ^ (2*r) * (|c|^2 * ‖Statement.fourierCoefficient F k‖^2) =
      |c|^2 * (lambda k ^ (2*r) * ‖Statement.fourierCoefficient F k‖^2) := fun k => by ring
  simp only [this, tsum_mul_left]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

                                        
theorem weighted_minkowski (w : Frequency → ℝ) (hw : ∀ k, 0 ≤ w k) (a b : Frequency → CSpace)
    (ha : Summable (fun k => w k * ‖a k‖^2)) (hb : Summable (fun k => w k * ‖b k‖^2)) :
    Summable (fun k => w k * ‖a k + b k‖^2) ∧
    Real.sqrt (∑' k, w k * ‖a k + b k‖^2) ≤
      Real.sqrt (∑' k, w k * ‖a k‖^2) + Real.sqrt (∑' k, w k * ‖b k‖^2) := by
               
  let A : Frequency → CSpace := fun k => (Real.sqrt (w k) : ℂ) • a k
  let B : Frequency → CSpace := fun k => (Real.sqrt (w k) : ℂ) • b k
  have hn : ∀ (c : Frequency → CSpace) k, ‖(Real.sqrt (w k) : ℂ) • c k‖^2 = w k * ‖c k‖^2 := by
    intro c k
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hw k)]
  have hmem : ∀ c : Frequency → CSpace, Summable (fun k => w k * ‖c k‖^2) →
      Memℓp (fun k => (Real.sqrt (w k) : ℂ) • c k) 2 := by
    intro c hc
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hn] using hc
  let a' : lp (fun _ : Frequency => CSpace) 2 := ⟨_, hmem a ha⟩
  let b' : lp (fun _ : Frequency => CSpace) 2 := ⟨_, hmem b hb⟩
  have hnorm : ∀ x : lp (fun _ : Frequency => CSpace) 2, ‖x‖ = Real.sqrt (∑' k, ‖x k‖^2) := by
    intro x
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [Real.sqrt_eq_rpow]
  have hsum : Summable (fun k => w k * ‖a k + b k‖^2) := by
    have := lp.memℓp (a' + b')
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at this
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    convert this using 1; funext k
    show w k * ‖a k + b k‖^2 = ‖(Real.sqrt (w k) : ℂ) • a k + (Real.sqrt (w k) : ℂ) • b k‖^2
    rw [← smul_add]; exact (hn (fun k => a k + b k) k).symm
  refine ⟨hsum, ?_⟩
  have htri := norm_add_le a' b'
  rw [hnorm, hnorm, hnorm] at htri
  have e1 : (∑' k, ‖(a' + b') k‖^2) = ∑' k, w k * ‖a k + b k‖^2 := by
    congr 1; funext k
    show ‖(Real.sqrt (w k) : ℂ) • a k + (Real.sqrt (w k) : ℂ) • b k‖^2 = _
    rw [← smul_add]; exact hn (fun k => a k + b k) k
  have e2 : (∑' k, ‖a' k‖^2) = ∑' k, w k * ‖a k‖^2 := by
    congr 1; funext k; exact hn a k
  have e3 : (∑' k, ‖b' k‖^2) = ∑' k, w k * ‖b k‖^2 := by
    congr 1; funext k; exact hn b k
  rw [e1, e2, e3] at htri
  exact htri


theorem sobolevNorm_add_le (F G : Space → Space) (hF : Continuous F) (hG : Continuous G) (r : ℕ)
    (hsF : Summable (fun k => lambda k ^ (2*r) * ‖Statement.fourierCoefficient F k‖^2))
    (hsG : Summable (fun k => lambda k ^ (2*r) * ‖Statement.fourierCoefficient G k‖^2)) :
    Summable (fun k => lambda k ^ (2*r) * ‖Statement.fourierCoefficient (fun x => F x + G x) k‖^2) ∧
    Statement.sobolevNorm r (fun x => F x + G x) ≤ Statement.sobolevNorm r F + Statement.sobolevNorm r G := by
  have h := weighted_minkowski (fun k => lambda k ^ (2*r)) (fun k => pow_nonneg (lambda_pos k).le _)
    _ _ hsF hsG
  simp only [← fourier_add F G hF hG] at h
  exact h

theorem tsum_toReal_ofReal (g : Frequency → ℝ) (hg : ∀ k, 0 ≤ g k) :
    (∑' k, g k) = (∑' k, ENNReal.ofReal (g k)).toReal := by
  by_cases hs : Summable g
  · rw [← ENNReal.ofReal_tsum_of_nonneg hg hs, ENNReal.toReal_ofReal (tsum_nonneg hg)]
  · rw [tsum_eq_zero_of_not_summable hs]
    have : (∑' k, ENNReal.ofReal (g k)) = ⊤ := by
      by_contra hne
      apply hs
      exact (ENNReal.summable_toReal hne).congr (fun k => ENNReal.toReal_ofReal (hg k))
    rw [this]; rfl

theorem hnorm_aesm (F : Velocity) (hF : ContinuousOn F domain) (r : ℕ) :
    AEStronglyMeasurable (hnorm r F) (volume.restrict times) := by
  have hg : ∀ k, ContinuousOn (fun t => lambda k ^ (2*r) *
      ‖Statement.fourierCoefficient (fun x => F (x,t)) k‖^2) times := by
    intro k
    have h := coef_continuousOn F hF (fun _ => 0) continuousOn_const k
    simp only [sub_zero] at h
    exact continuousOn_const.mul (h.norm.pow 2)
  have heq : hnorm r F = fun t => Real.sqrt ((∑' k, ENNReal.ofReal (lambda k ^ (2*r) *
      ‖Statement.fourierCoefficient (fun x => F (x,t)) k‖^2)).toReal) := by
    funext t
    unfold hnorm Statement.sobolevNorm Statement.sobolevSquare
    rw [tsum_toReal_ofReal _ (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _))]
  rw [heq]
  have hm : AEMeasurable (fun t => ∑' k, ENNReal.ofReal (lambda k ^ (2*r) *
      ‖Statement.fourierCoefficient (fun x => F (x,t)) k‖^2)) (volume.restrict times) :=
    AEMeasurable.ennreal_tsum (fun k =>
      ENNReal.measurable_ofReal.comp_aemeasurable ((hg k).aemeasurable measurableSet_Ici))
  exact (Real.continuous_sqrt.measurable.comp_aemeasurable hm.ennreal_toReal).aestronglyMeasurable


section Decomposition
variable (W : ℝ)

def Ys (t : ℝ) : Space := (W * rhoPrim W t) • Statement.driftDirection
def sig (z : SpaceTime) : SpaceTime := (z.1 + Ys W z.2, z.2)

theorem Ys_hasDerivAt (t : ℝ) : HasDerivAt (Ys W) ((W * rho (W*t)) • Statement.driftDirection) t :=
  ((rhoPrim_hasDerivAt W t).const_mul W).smul_const _

theorem Ys_contDiff : ContDiff ℝ ∞ (Ys W) :=
  (contDiff_const.mul (rhoPrim_contDiff W)).smul contDiff_const

theorem sig_contDiff : ContDiff ℝ ∞ (sig W) :=
  (contDiff_fst.add ((Ys_contDiff W).comp contDiff_snd)).prodMk contDiff_snd

theorem sig_maps : MapsTo (sig W) domain domain := fun z hz => ⟨mem_univ _, hz.2⟩

theorem sig_hasFDerivAt (z : SpaceTime) :
    HasFDerivAt (sig W)
      ((ContinuousLinearMap.fst ℝ Space ℝ +
          (ContinuousLinearMap.snd ℝ Space ℝ).smulRight ((W * rho (W*z.2)) • Statement.driftDirection)).prod
        (ContinuousLinearMap.snd ℝ Space ℝ)) z := by
  have h1 : HasFDerivAt (fun w : SpaceTime => Ys W w.2)
      ((ContinuousLinearMap.snd ℝ Space ℝ).smulRight ((W * rho (W*z.2)) • Statement.driftDirection)) z := by
    have := (Ys_hasDerivAt W z.2).hasFDerivAt.comp z hasFDerivAt_snd
    convert this using 1
    · ext v <;> simp
    · ext v <;> simp
  exact (hasFDerivAt_fst.add h1).prodMk hasFDerivAt_snd

                                                          
theorem timePartial_comp_sig (P : Velocity) (hP : ContDiffOn ℝ ∞ P domain) (z : SpaceTime)
    (hz : z ∈ domain) :
    Statement.timePartial (fun w => P (sig W w)) z =
      Statement.derivative P (sig W z) ((W * rho (W*z.2)) • Statement.driftDirection, 0) +
        Statement.timePartial P (sig W z) := by
  have hPd : HasFDerivWithinAt P (fderivWithin ℝ P domain (sig W z)) domain (sig W z) :=
    ((hP.differentiableOn (by simp)) _ (sig_maps W hz)).hasFDerivWithinAt
  have h := hPd.comp z (sig_hasFDerivAt W z).hasFDerivWithinAt (sig_maps W)
  unfold Statement.timePartial Statement.derivative
  have h' : HasFDerivWithinAt (fun w => P (sig W w)) _ domain z := h
  rw [h'.fderivWithin (domain_unique z hz)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', timeDirection, one_smul, zero_add]
  rw [← map_add]
  congr 1
  ext <;> simp


theorem timePartial_smul_time (a : ℝ → ℝ) (Q : Velocity) (hQ : ContDiffOn ℝ ∞ Q domain)
    (z : SpaceTime) (hz : z ∈ domain) (ha : DifferentiableAt ℝ a z.2) :
    Statement.timePartial (fun w => a w.2 • Q w) z = deriv a z.2 • Q z + a z.2 • Statement.timePartial Q z := by
  have hQd : HasFDerivWithinAt Q (fderivWithin ℝ Q domain z) domain z :=
    ((hQ.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hA : HasFDerivAt (fun w : SpaceTime => a w.2)
      ((ContinuousLinearMap.snd ℝ Space ℝ).smulRight (deriv a z.2)) z := by
    have := ha.hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd
    convert this using 1
    · ext v <;> simp
    · ext v <;> simp
  have h := hA.hasFDerivWithinAt.smul hQd
  have h' : HasFDerivWithinAt (fun w => a w.2 • Q w) _ domain z := h
  unfold Statement.timePartial Statement.derivative
  rw [h'.fderivWithin (domain_unique z hz)]
  simp [timeDirection, add_comm]

theorem comp_sig_smooth (P : Velocity) (hP : ContDiffOn ℝ ∞ P domain) :
    ContDiffOn ℝ ∞ (fun w => P (sig W w)) domain :=
  hP.comp (sig_contDiff W).contDiffOn (sig_maps W)

end Decomposition


theorem cubeIntegral_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Space → E)
    (hp : ∀ x j, G (x + EuclideanSpace.single j 1) = G x) (b : Space) :
    Statement.cubeIntegral (fun x => G (x + b)) = Statement.cubeIntegral G := by
  unfold Statement.cubeIntegral
  have hG : ∀ x j, (fun y : Coords => G (coordinates.symm y)) (x + Pi.single j 1) =
      (fun y : Coords => G (coordinates.symm y)) x := by
    intro x j; simp only; rw [coords_symm_add_single, hp]
  have := cube_translate (fun y : Coords => G (coordinates.symm y)) hG (coordinates b)
  simp only [coords_symm_add] at this
  exact this

theorem smooth_sobolev_summable (g : Space → Space) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x j, g (x + EuclideanSpace.single j 1) = g x) (r : ℕ) :
    Summable (fun k => lambda k ^ (2*r) * ‖Statement.fourierCoefficient g k‖^2) := by
  set F : Coords → CSpace := fun x => complexifyCLM (g (coordinates.symm x)) with hFdef
  have hF : ContDiff ℝ ∞ F := complexifyCLM.contDiff.comp (hg.comp coordinates.symm.contDiff)
  have hpF : A2.periodicVector F := by
    intro x j; simp only [hFdef]; rw [coords_symm_add_single, hp]
  have hbr : ∀ k, Statement.fourierCoefficient g k = A2.coefficient F k := by
    intro k; rw [fourier_bridge]; rfl
  simp only [hbr]
  obtain ⟨C, hC, hCb⟩ := coefficient_decay 0 F hF hpF
  apply ((smooth_rapid F hF hpF (2*r)).mul_left C).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _))
  intro k
  have hc := hCb k
  simp only [pow_zero, one_mul, mul_zero] at hc
  have : 0 ≤ lambda k ^ (2*r) * ‖A2.coefficient F k‖ :=
    mul_nonneg (pow_nonneg (lambda_pos k).le _) (norm_nonneg _)
  calc lambda k ^ (2*r) * ‖A2.coefficient F k‖^2
      = (lambda k ^ (2*r) * ‖A2.coefficient F k‖) * ‖A2.coefficient F k‖ := by ring
    _ ≤ (lambda k ^ (2*r) * ‖A2.coefficient F k‖) * C := mul_le_mul_of_nonneg_left hc this
    _ = C * (lambda k ^ (2*r) * ‖A2.coefficient F k‖) := by ring

theorem sobolevNorm_mono (g : Space → Space) (r s : ℕ) (hrs : r ≤ s)
    (hs : Summable (fun k => lambda k ^ (2*s) * ‖Statement.fourierCoefficient g k‖^2)) :
    Statement.sobolevNorm r g ≤ Statement.sobolevNorm s g := by
  unfold Statement.sobolevNorm Statement.sobolevSquare
  apply Real.sqrt_le_sqrt
  have hle : ∀ k, lambda k ^ (2*r) * ‖Statement.fourierCoefficient g k‖^2 ≤
      lambda k ^ (2*s) * ‖Statement.fourierCoefficient g k‖^2 := fun k =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_lambda' k) (by omega)) (sq_nonneg _)
  exact (hs.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _))
    hle).tsum_le_tsum hle hs

theorem mean_timePartial_zero (P : Velocity) (hP : ContDiffOn ℝ ∞ P domain)
    (hm : ∀ t ∈ times, Statement.cubeIntegral (fun x => P (x,t)) = 0) (t : ℝ) (ht : t ∈ times) :
    Statement.cubeIntegral (fun x => Statement.timePartial P (x,t)) = 0 := by
  have h := cubeIntegral_time_hasDerivWithinAt P hP t ht
  have h0 : HasDerivWithinAt (fun s => Statement.cubeIntegral (fun x => P (x,s))) 0 times t :=
    (hasDerivWithinAt_const t times (0:Space)).congr (fun s hs => hm s hs) (hm t ht)
  exact (uniqueDiffOn_Ici 0 t ht).eq_deriv _ h h0


theorem escapeSpeed_ge_one (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hF : 0 ≤ Statement.forceSize f) :
    1 ≤ Statement.escapeSpeed ν f := by
  have hD : 0 ≤ Statement.primitiveConstant := by
    unfold Statement.primitiveConstant Statement.directionLength; positivity
  have hR : 0 ≤ Statement.responseBudget ν f := by unfold Statement.responseBudget; positivity
  unfold Statement.escapeSpeed
  have : 0 ≤ 24 * Statement.responseBudget ν f / (ν * Real.pi ^ 2) := by positivity
  nlinarith

theorem chosenDrift_eq (ν : ℝ) (f : Velocity) (t : ℝ) (ht : t ∈ times) :
    chosenDrift ν f t = Ys (Statement.escapeSpeed ν f) t := by
  unfold chosenDrift Ys; exact driftPathWith_eq _ t ht

def cA (W t : ℝ) : ℝ := chi (W * t) / W

theorem cA_hasDerivAt (W t : ℝ) (hW : W ≠ 0) : HasDerivAt (cA W) (deriv chi (W * t)) t := by
  have h1 : HasDerivAt chi (deriv chi (W * t)) (W * t) :=
    (chi_contDiff.differentiable (by simp) (W * t)).hasDerivAt
  have h2 : HasDerivAt (fun s => W * s) W t := by simpa using (hasDerivAt_id t).const_mul W
  have h3 := (h1.comp t h2).div_const W
  convert h3 using 1
  · funext x; rfl
  · field_simp

theorem cA_smooth (W : ℝ) : ContDiff ℝ ∞ (cA W) :=
  (chi_contDiff.comp (contDiff_const.mul contDiff_id)).div_const W

theorem deriv_chi_smooth : ContDiff ℝ ∞ (deriv chi) :=
  (contDiff_infty_iff_deriv.1 chi_contDiff).2

theorem cubeIntegral_lin3 (A B C : Space → Space) (a b c : ℝ) (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) :
    Statement.cubeIntegral (fun x => a • A x - b • B x - c • C x) =
      a • Statement.cubeIntegral A - b • Statement.cubeIntegral B - c • Statement.cubeIntegral C := by
  unfold Statement.cubeIntegral
  have hi : ∀ G : Space → Space, Continuous G →
      IntegrableOn (fun x : Coords => G (coordinates.symm x)) Statement.cube := by
    intro G hG; unfold Statement.cube; exact (hG.comp coordinates.symm.continuous).integrableOn_Icc
  show (∫ x in Statement.cube, (a • A (coordinates.symm x) - b • B (coordinates.symm x) -
    c • C (coordinates.symm x))) = _
  have h1 := hi (fun y => a • A y) (by fun_prop)
  have h2 := hi (fun y => b • B y) (by fun_prop)
  have h3 := hi (fun y => c • C y) (by fun_prop)
  have h12 := hi (fun y => a • A y - b • B y) (by fun_prop)
  rw [integral_sub h12 h3, integral_sub h1 h2, integral_smul, integral_smul, integral_smul]

theorem response_structure (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    GlobalForce (responseA ν f) ∧ GlobalForce (responseB ν f) ∧
      (∀ z ∈ domain, movedForce f (chosenDrift ν f) z =
        Statement.timePartial (responseA ν f) z + responseB ν f z) := by
  obtain ⟨hbud, hF0, hmean, hcent, hgle⟩ := clay_force_core f hf
  obtain ⟨hPG, hPd, hPb, hPtb⟩ := directional_primitive_core f hf
  set W := Statement.escapeSpeed ν f with hWdef
  have hW1 : 1 ≤ W := escapeSpeed_ge_one ν hν f hF0
  have hW0 : W ≠ 0 := by linarith
  set P := primitive f
  set g := Statement.centeredForce f
  have hPs : ContDiffOn ℝ ∞ P domain := hPG.smooth
  have hgs : ContDiffOn ℝ ∞ g domain := hcent.smooth
  have hPts : ContDiffOn ℝ ∞ (Statement.timePartial P) domain := timePartial_smooth P hPs
  have hsigA : ∀ z ∈ domain, (z.1 + chosenDrift ν f z.2, z.2) = sig W z := by
    intro z hz; rw [chosenDrift_eq ν f z.2 hz.2]; rfl
  have hA : ∀ z ∈ domain, responseA ν f z = cA W z.2 • P (sig W z) := by
    intro z hz; unfold responseA; rw [hsigA z hz]; rfl
  have hB : ∀ z ∈ domain, responseB ν f z = (1 - chi (W * z.2)) • g (sig W z) -
      deriv chi (W * z.2) • P (sig W z) - cA W z.2 • Statement.timePartial P (sig W z) := by
    intro z hz; unfold responseB movedForce; rw [hsigA z hz]; rfl
  have hM : ∀ z ∈ domain, movedForce f (chosenDrift ν f) z = g (sig W z) := by
    intro z hz; unfold movedForce; rw [hsigA z hz]
                                     
  have hAs : ContDiffOn ℝ ∞ (fun z => cA W z.2 • P (sig W z)) domain :=
    ((cA_smooth W).comp contDiff_snd).contDiffOn.smul (comp_sig_smooth W P hPs)
  have hBs : ContDiffOn ℝ ∞ (fun z => (1 - chi (W * z.2)) • g (sig W z) -
      deriv chi (W * z.2) • P (sig W z) - cA W z.2 • Statement.timePartial P (sig W z)) domain := by
    refine ((((contDiff_const.sub (chi_contDiff.comp (contDiff_const.mul contDiff_snd))).contDiffOn.smul
      (comp_sig_smooth W g hgs)).sub
      ((deriv_chi_smooth.comp (contDiff_const.mul contDiff_snd)).contDiffOn.smul
      (comp_sig_smooth W P hPs))).sub
      (((cA_smooth W).comp contDiff_snd).contDiffOn.smul (comp_sig_smooth W _ hPts)))
                
  have hshift : ∀ z ∈ domain, ∀ j, sig W (z.1 + EuclideanSpace.single j 1, z.2) =
      ((sig W z).1 + EuclideanSpace.single j 1, (sig W z).2) := by
    intro z hz j; simp only [sig]; ext <;> simp [add_right_comm]
  have hsigd : ∀ z ∈ domain, sig W z ∈ domain := fun z hz => sig_maps W hz
  have hPper := hPG.periodic
  have hgper := hcent.periodic
  have hPtper : Statement.Periodic (Statement.timePartial P) := timePartial_periodic P hPs hPper
  have hdom : ∀ z ∈ domain, ∀ j, (z.1 + EuclideanSpace.single j 1, z.2) ∈ domain :=
    fun z hz j => ⟨mem_univ _, hz.2⟩
                                
  have hmean0 : ∀ (Q : Velocity), ContDiffOn ℝ ∞ Q domain → Statement.Periodic Q →
      (∀ t ∈ times, Statement.cubeIntegral (fun x => Q (x,t)) = 0) →
      ∀ t ∈ times, Statement.cubeIntegral (fun x => Q (sig W (x,t))) = 0 := by
    intro Q hQ hQp hQm t ht
    have hp : ∀ x j, (fun y => Q (y,t)) (x + EuclideanSpace.single j 1) = (fun y => Q (y,t)) x :=
      fun x j => hQp (x,t) ⟨mem_univ _, ht⟩ j
    have := cubeIntegral_translate (fun y => Q (y,t)) hp (Ys W t)
    show Statement.cubeIntegral (fun x => Q (x + Ys W t, t)) = 0
    rw [this, hQm t ht]
  have hcont : ∀ (Q : Velocity), ContDiffOn ℝ ∞ Q domain → ∀ t ∈ times,
      Continuous (fun x : Space => Q (sig W (x,t))) := by
    intro Q hQ t ht
    exact ((comp_sig_smooth W Q hQ).comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun x => (⟨mem_univ _, ht⟩ : (x,t) ∈ domain))).continuous
  have hPm : ∀ t ∈ times, Statement.cubeIntegral (fun x => P (x,t)) = 0 := hPG.mean_zero
  have hgm : ∀ t ∈ times, Statement.cubeIntegral (fun x => g (x,t)) = 0 := hcent.mean_zero
  have hPtm : ∀ t ∈ times, Statement.cubeIntegral (fun x => Statement.timePartial P (x,t)) = 0 :=
    fun t ht => mean_timePartial_zero P hPs hPm t ht
  have hint : ∀ (Q : Velocity), ContDiffOn ℝ ∞ Q domain → ∀ t ∈ times,
      IntegrableOn (fun x : Coords => Q (sig W (coordinates.symm x, t))) Statement.cube := by
    intro Q hQ t ht
    unfold Statement.cube
    exact ((hcont Q hQ t ht).comp coordinates.symm.continuous).integrableOn_Icc
  refine ⟨⟨hAs.congr hA, ?_, ?_⟩, ⟨hBs.congr hB, ?_, ?_⟩, ?_⟩
  · intro z hz j
    rw [hA _ (hdom z hz j), hA z hz, hshift z hz j, hPper _ (hsigd z hz) j]
  · intro t ht
    show Statement.cubeIntegral (fun x => responseA ν f (x,t)) = 0
    have : (fun x => responseA ν f (x,t)) = fun x => cA W t • P (sig W (x,t)) :=
      funext fun x => hA (x,t) ⟨mem_univ _, ht⟩
    rw [this]
    unfold Statement.cubeIntegral
    rw [integral_smul]
    have := hmean0 P hPs hPper hPm t ht
    unfold Statement.cubeIntegral at this
    rw [this, smul_zero]
  · intro z hz j
    rw [hB _ (hdom z hz j), hB z hz, hshift z hz j, hPper _ (hsigd z hz) j,
      hgper _ (hsigd z hz) j, hPtper _ (hsigd z hz) j]
  · intro t ht
    show Statement.cubeIntegral (fun x => responseB ν f (x,t)) = 0
    have : (fun x => responseB ν f (x,t)) = fun x => (1 - chi (W * t)) • g (sig W (x,t)) -
        deriv chi (W * t) • P (sig W (x,t)) - cA W t • Statement.timePartial P (sig W (x,t)) :=
      funext fun x => hB (x,t) ⟨mem_univ _, ht⟩
    rw [this]
    rw [cubeIntegral_lin3 _ _ _ _ _ _ (hcont g hgs t ht) (hcont P hPs t ht) (hcont _ hPts t ht)]
    have e1 := hmean0 g hgs hgper hgm t ht
    have e2 := hmean0 P hPs hPper hPm t ht
    have e3 := hmean0 _ hPts hPtper hPtm t ht
    rw [e1, e2, e3]; simp
  · intro z hz
    have ht : z.2 ∈ times := hz.2
    have hTA : Statement.timePartial (responseA ν f) z =
        Statement.timePartial (fun w => cA W w.2 • P (sig W w)) z := by
      unfold Statement.timePartial Statement.derivative
      rw [fderivWithin_congr (fun w hw => hA w hw) (hA z hz)]
    rw [hTA, timePartial_smul_time (cA W) _ (comp_sig_smooth W P hPs) z hz
      ((cA_hasDerivAt W z.2 hW0).differentiableAt),
      (cA_hasDerivAt W z.2 hW0).deriv, timePartial_comp_sig W P hPs z hz, hB z hz, hM z hz]
    have hdir : Statement.derivative P (sig W z) ((W * rho (W * z.2)) • Statement.driftDirection, 0) =
        (W * rho (W * z.2)) • g (sig W z) := by
      have e : ((W * rho (W * z.2)) • Statement.driftDirection, (0:ℝ)) =
          (W * rho (W * z.2)) • (Statement.driftDirection, (0:ℝ)) := by simp
      rw [e, map_smul, hPd _ (hsigd z hz)]
    rw [hdir]
    have hcr : cA W z.2 * (W * rho (W * z.2)) = chi (W * z.2) := by
      unfold cA
      by_cases hc : chi (W * z.2) = 0
      · rw [hc]; simp
      · rw [rho_one_of_chi _ hc]; field_simp
    rw [smul_add, smul_smul, hcr]
    module


theorem one_sub_chi_integral (W : ℝ) (hW : 0 < W) :
    IntegrableOn (fun t => 1 - chi (W * t)) times ∧ (∫ t in times, (1 - chi (W * t))) ≤ 1 / W := by
  have hc : Continuous fun t => 1 - chi (W * t) :=
    continuous_const.sub (chi_contDiff.continuous.comp (continuous_const.mul continuous_id))
  have hsub : Icc (0:ℝ) (1/W) ⊆ times := fun x hx => hx.1
  have hzero : ∀ x ∈ times \ Icc (0:ℝ) (1/W), 1 - chi (W * x) = 0 := by
    intro x hx
    have hx1 : 1/W < x := by
      by_contra h; exact hx.2 ⟨hx.1, le_of_not_gt h⟩
    have : 1 ≤ W * x := by
      have := (div_lt_iff₀ hW).1 hx1; linarith [mul_comm W x]
    rw [chi_one_of _ this]; ring
  have hInt : IntegrableOn (fun t => 1 - chi (W * t)) (Icc 0 (1/W)) := hc.continuousOn.integrableOn_Icc
  refine ⟨hInt.of_forall_sdiff_eq_zero measurableSet_Ici hzero, ?_⟩
  change (∫ t in Ici (0:ℝ), (1 - chi (W * t))) ≤ 1 / W
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici hsub hzero]
  have hb : ∀ x ∈ Icc (0:ℝ) (1/W), ‖1 - chi (W * x)‖ ≤ 1 := by
    intro x _
    have := chi_bounds (W * x)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0:ℝ) (1/W))
    (f := fun t => 1 - chi (W * t)) (by simp) hb
  rw [Real.volume_real_Icc_of_le (by positivity), sub_zero, one_mul] at this
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)


theorem response_bounds (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
      (∀ r : ℕ, r ≤ 5 →
        (∀ t ∈ times, hnorm r (responseA ν f) t ≤
          Statement.primitiveConstant * Statement.forceSize f / Statement.escapeSpeed ν f) ∧
        IntegrableOn (hnorm r (responseA ν f)) times ∧
        (∫ t in times, hnorm r (responseA ν f) t) ≤
          Statement.primitiveConstant * Statement.forceSize f / Statement.escapeSpeed ν f) ∧
      IntegrableOn (hnorm 3 (responseB ν f)) times ∧
      (∫ t in times, hnorm 3 (responseB ν f) t) ≤
        (1+2*Statement.primitiveConstant) * Statement.forceSize f / Statement.escapeSpeed ν f := by
  obtain ⟨hbud, hF0, hmean, hcent, hgle⟩ := clay_force_core f hf
  obtain ⟨hPG, hPd, hPb, hPtb⟩ := directional_primitive_core f hf
  obtain ⟨hAG, hBG, _⟩ := response_structure ν hν f hf
  set W := Statement.escapeSpeed ν f with hWdef
  have hW1 : 1 ≤ W := escapeSpeed_ge_one ν hν f hF0
  have hW0 : 0 < W := by linarith
  set P := primitive f
  set g := Statement.centeredForce f
  set D := Statement.primitiveConstant with hDdef
  set F := Statement.forceSize f with hFdef
  have hD0 : 0 ≤ D := by rw [hDdef]; unfold Statement.primitiveConstant Statement.directionLength; positivity
  have hPs : ContDiffOn ℝ ∞ P domain := hPG.smooth
  have hgs : ContDiffOn ℝ ∞ g domain := hcent.smooth
  have hPts : ContDiffOn ℝ ∞ (Statement.timePartial P) domain := timePartial_smooth P hPs
  have hPtper : Statement.Periodic (Statement.timePartial P) :=
    timePartial_periodic P hPs hPG.periodic
  have hmem : ∀ t ∈ times, ∀ x : Space, (x,t) ∈ domain := fun t ht x => ⟨mem_univ _, ht⟩
  have hsigA : ∀ z ∈ domain, (z.1 + chosenDrift ν f z.2, z.2) = sig W z := by
    intro z hz; rw [chosenDrift_eq ν f z.2 hz.2]; rfl
           
  have hslice : ∀ (Q : Velocity), ContDiffOn ℝ ∞ Q domain → ∀ t ∈ times,
      ContDiff ℝ ∞ (fun x : Space => Q (x,t)) := fun Q hQ t ht =>
    hQ.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun x => hmem t ht x)
  have hper : ∀ (Q : Velocity), Statement.Periodic Q → ∀ t ∈ times,
      ∀ x j, (fun y => Q (y,t)) (x + EuclideanSpace.single j 1) = (fun y => Q (y,t)) x :=
    fun Q hQ t ht x j => hQ (x,t) (hmem t ht x) j
  have htr : ∀ (Q : Velocity), Statement.Periodic Q → ∀ t ∈ times, ∀ r : ℕ,
      Statement.sobolevNorm r (fun x => Q (x + Ys W t, t)) = hnorm r Q t := fun Q hQ t ht r =>
    (translation_isometry_core (fun y => Q (y,t)) (hper Q hQ t ht) (Ys W t) r).1
                                  
  set S := sSup ((Statement.gNorm f 7) '' times) with hSdef
  have hbdd := hbud.2.2.1
  have hgS : ∀ t ∈ times, Statement.gNorm f 7 t ≤ S := fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  have hg0 : ∀ t, 0 ≤ Statement.gNorm f 7 t := fun t => Real.sqrt_nonneg _
  have hgt0 : ∀ t, 0 ≤ Statement.gtNorm f 5 t := fun t => Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := (hg0 0).trans (hgS 0 (show (0:ℝ) ∈ times from le_refl (0:ℝ)))
  have hIg := hbud.2.2.2.1
  have hIgt := hbud.2.2.2.2
  have hig0 : 0 ≤ ∫ t in times, Statement.gNorm f 7 t := setIntegral_nonneg measurableSet_Ici (fun t _ => hg0 t)
  have higt0 : 0 ≤ ∫ t in times, Statement.gtNorm f 5 t := setIntegral_nonneg measurableSet_Ici (fun t _ => hgt0 t)
  have hFdecomp : F = S + (∫ t in times, Statement.gNorm f 7 t) + ∫ t in times, Statement.gtNorm f 5 t := rfl
                   
  have hgmono : ∀ t ∈ times, ∀ r ≤ 7, Statement.gNorm f r t ≤ Statement.gNorm f 7 t := by
    intro t ht r hr
    exact sobolevNorm_mono _ r 7 hr (hbud.1 t ht 7 le_rfl)
  refine ⟨fun r hr => ?_, ?_⟩
  ·             
    have hAt : ∀ t ∈ times, hnorm r (responseA ν f) t = cA W t * hnorm r P t := by
      intro t ht
      unfold hnorm
      have : (fun x => responseA ν f (x,t)) = fun x => cA W t • P (x + Ys W t, t) := by
        funext x; unfold responseA; rw [hsigA (x,t) (hmem t ht x)]; rfl
      rw [this, sobolevNorm_smul, htr P hPG.periodic t ht r]
      have hc := chi_bounds (W * t)
      rw [abs_of_nonneg (by unfold cA; exact div_nonneg hc.1 hW0.le)]
      rfl
    have hcA : ∀ t, cA W t ≤ 1 / W := fun t => by
      unfold cA; exact div_le_div_of_nonneg_right (chi_bounds _).2 hW0.le
    have hcA0 : ∀ t, 0 ≤ cA W t := fun t => by unfold cA; exact div_nonneg (chi_bounds _).1 hW0.le
    have hpt : ∀ t ∈ times, hnorm r (responseA ν f) t ≤ D / W * Statement.gNorm f 7 t := by
      intro t ht
      rw [hAt t ht]
      have h1 := hPb r hr t ht
      have h2 := hgmono t ht (r+2) (by omega)
      have h3 : 0 ≤ hnorm r P t := Real.sqrt_nonneg _
      calc cA W t * hnorm r P t ≤ (1 / W) * (D * Statement.gNorm f 7 t) :=
            mul_le_mul (hcA t) (h1.trans (mul_le_mul_of_nonneg_left h2 hD0)) h3 (by positivity)
        _ = D / W * Statement.gNorm f 7 t := by ring
    have hint : IntegrableOn (hnorm r (responseA ν f)) times := by
      refine (hIg.const_mul (D / W)).mono' (hnorm_aesm _ hAG.smooth.continuousOn r) ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold hnorm Statement.sobolevNorm; exact Real.sqrt_nonneg _)]; exact hpt t ht
    refine ⟨fun t ht => ?_, hint, ?_⟩
    · calc hnorm r (responseA ν f) t ≤ D / W * Statement.gNorm f 7 t := hpt t ht
        _ ≤ D / W * F := mul_le_mul_of_nonneg_left (hgle t ht) (by positivity)
        _ = D * F / W := by ring
    · calc (∫ t in times, hnorm r (responseA ν f) t) ≤ ∫ t in times, D / W * Statement.gNorm f 7 t :=
            setIntegral_mono_on hint (hIg.const_mul _) measurableSet_Ici hpt
        _ = D / W * ∫ t in times, Statement.gNorm f 7 t := integral_const_mul _ _
        _ ≤ D / W * F := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hFdecomp]; linarith
        _ = D * F / W := by ring
  ·             
    have hBt : ∀ t ∈ times, hnorm 3 (responseB ν f) t ≤
        (1 - chi (W * t)) * Statement.gNorm f 7 t + deriv chi (W * t) * (D * Statement.gNorm f 7 t) +
          (1 / W) * (D * Statement.gtNorm f 5 t) := by
      intro t ht
      set X : Space → Space := fun x => g (x + Ys W t, t)
      set Y : Space → Space := fun x => P (x + Ys W t, t)
      set Z : Space → Space := fun x => Statement.timePartial P (x + Ys W t, t)
      have hsm : ∀ (Q : Velocity), ContDiffOn ℝ ∞ Q domain → Statement.Periodic Q →
          ContDiff ℝ ∞ (fun x => Q (x + Ys W t, t)) ∧
          ∀ x j, (fun x => Q (x + Ys W t, t)) (x + EuclideanSpace.single j 1) =
            (fun x => Q (x + Ys W t, t)) x := by
        intro Q hQ hQp
        refine ⟨(hslice Q hQ t ht).comp (contDiff_id.add contDiff_const), fun x j => ?_⟩
        simp only
        rw [add_right_comm]; exact hQp (x + Ys W t, t) (hmem t ht _) j
      obtain ⟨hXs, hXp⟩ := hsm g hgs hcent.periodic
      obtain ⟨hYs, hYp⟩ := hsm P hPs hPG.periodic
      obtain ⟨hZs, hZp⟩ := hsm _ hPts hPtper
      have hscal : ∀ (V : Space → Space) (c : ℝ), ContDiff ℝ ∞ V →
          (∀ x j, V (x + EuclideanSpace.single j 1) = V x) →
          ContDiff ℝ ∞ (fun x => c • V x) ∧ ∀ x j, (fun x => c • V x) (x + EuclideanSpace.single j 1) =
            (fun x => c • V x) x := by
        intro V c hV hVp
        exact ⟨hV.const_smul c, fun x j => by simp only; rw [hVp]⟩
      set a := 1 - chi (W * t)
      set b := deriv chi (W * t)
      set c := cA W t
      have hrep : (fun x => responseB ν f (x,t)) =
          fun x => ((a • X x + (-b) • Y x) + (-c) • Z x) := by
        funext x
        unfold responseB movedForce
        rw [hsigA (x,t) (hmem t ht x)]
        simp only [sig, a, b, c, X, Y, Z, neg_smul, cA]
        abel
      unfold hnorm
      rw [hrep]
      obtain ⟨hsa, hpa⟩ := hscal X a hXs hXp
      obtain ⟨hsb, hpb⟩ := hscal Y (-b) hYs hYp
      obtain ⟨hsc, hpc⟩ := hscal Z (-c) hZs hZp
      have hab_s : ContDiff ℝ ∞ (fun x => a • X x + (-b) • Y x) := hsa.add hsb
      have hab_p : ∀ x j, (fun x => a • X x + (-b) • Y x) (x + EuclideanSpace.single j 1) =
          (fun x => a • X x + (-b) • Y x) x := by
        have hXp' : ∀ x j, X (x + EuclideanSpace.single j 1) = X x := hXp
        have hYp' : ∀ x j, Y (x + EuclideanSpace.single j 1) = Y x := hYp
        intro x j; simp only; rw [hXp', hYp']
      have m1 := (sobolevNorm_add_le _ _ hab_s.continuous hsc.continuous 3
        (smooth_sobolev_summable _ hab_s hab_p 3) (smooth_sobolev_summable _ hsc hpc 3)).2
      have m2 := (sobolevNorm_add_le _ _ hsa.continuous hsb.continuous 3
        (smooth_sobolev_summable _ hsa hpa 3) (smooth_sobolev_summable _ hsb hpb 3)).2
      rw [sobolevNorm_smul, sobolevNorm_smul] at m2
      rw [sobolevNorm_smul] at m1
      have hXn : Statement.sobolevNorm 3 X = Statement.gNorm f 3 t := htr g hcent.periodic t ht 3
      have hYn : Statement.sobolevNorm 3 Y = hnorm 3 P t := htr P hPG.periodic t ht 3
      have hZn : Statement.sobolevNorm 3 Z = hnorm 3 (Statement.timePartial P) t :=
        htr _ hPtper t ht 3
      rw [hXn, hYn] at m2
      rw [hZn] at m1
      have hca : |a| = a := abs_of_nonneg (by have := chi_bounds (W*t); simp only [a]; linarith)
      have hcb : |-b| = b := by
        rw [abs_neg]; exact abs_of_nonneg chi_monotone.deriv_nonneg
      have hcc : |-c| = c := by
        rw [abs_neg]; exact abs_of_nonneg (by simp only [c, cA]; exact div_nonneg (chi_bounds _).1 hW0.le)
      rw [hca, hcb] at m2
      rw [hcc] at m1
      have hPn := hPb 3 (by norm_num) t ht
      have hPtn := hPtb 3 le_rfl t ht
      have hg3 := hgmono t ht 3 (by norm_num)
      have hg5 := hgmono t ht 5 (by norm_num)
      have ha0 : 0 ≤ a := by have := chi_bounds (W*t); simp only [a]; linarith
      have hb0 : 0 ≤ b := chi_monotone.deriv_nonneg
      have hc1 : c ≤ 1 / W := by simp only [c, cA]; exact div_le_div_of_nonneg_right (chi_bounds _).2 hW0.le
      have hc0 : 0 ≤ c := by simp only [c, cA]; exact div_nonneg (chi_bounds _).1 hW0.le
      have hZ0 : 0 ≤ hnorm 3 (Statement.timePartial P) t := Real.sqrt_nonneg _
      calc _ ≤ (a * Statement.gNorm f 3 t + b * hnorm 3 P t) + c * hnorm 3 (Statement.timePartial P) t :=
            m1.trans (add_le_add m2 le_rfl)
        _ ≤ a * Statement.gNorm f 7 t + b * (D * Statement.gNorm f 7 t) +
              (1 / W) * (D * Statement.gtNorm f 5 t) := by
            have e1 := mul_le_mul_of_nonneg_left hg3 ha0
            have e2 := mul_le_mul_of_nonneg_left (hPn.trans (mul_le_mul_of_nonneg_left hg5 hD0)) hb0
            have e3 := mul_le_mul hc1 hPtn hZ0 (by positivity)
            linarith
                                           
    obtain ⟨hI1, hJ1⟩ := one_sub_chi_integral W hW0
    obtain ⟨hI2, hJ2⟩ := deriv_chi_integral W hW0
    have hM1 : IntegrableOn (fun t => (1 - chi (W * t)) * S) times := hI1.mul_const S
    have hM2 : IntegrableOn (fun t => deriv chi (W * t) * (D * S)) times := hI2.mul_const _
    have hM3 : IntegrableOn (fun t => (1 / W) * (D * Statement.gtNorm f 5 t)) times :=
      (hIgt.const_mul D).const_mul _
    have hM12 : IntegrableOn (fun t => (1 - chi (W * t)) * S + deriv chi (W * t) * (D * S)) times :=
      hM1.add hM2
    have hMsum : IntegrableOn (fun t => (1 - chi (W * t)) * S + deriv chi (W * t) * (D * S) +
        (1 / W) * (D * Statement.gtNorm f 5 t)) times := hM12.add hM3
    have hpt : ∀ t ∈ times, hnorm 3 (responseB ν f) t ≤ (1 - chi (W * t)) * S +
        deriv chi (W * t) * (D * S) + (1 / W) * (D * Statement.gtNorm f 5 t) := by
      intro t ht
      have h := hBt t ht
      have ha0 : 0 ≤ 1 - chi (W * t) := by have := chi_bounds (W*t); linarith
      have hb0 : 0 ≤ deriv chi (W * t) := chi_monotone.deriv_nonneg
      have e1 := mul_le_mul_of_nonneg_left (hgS t ht) ha0
      have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgS t ht) hD0) hb0
      linarith
    have hint : IntegrableOn (hnorm 3 (responseB ν f)) times := by
      refine hMsum.mono' (hnorm_aesm _ hBG.smooth.continuousOn 3) ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold hnorm Statement.sobolevNorm; exact Real.sqrt_nonneg _)]; exact hpt t ht
    refine ⟨hint, ?_⟩
    have hle := setIntegral_mono_on hint hMsum measurableSet_Ici hpt
    rw [integral_add hM12 hM3, integral_add hM1 hM2, integral_mul_const, integral_mul_const,
      integral_const_mul, integral_const_mul, hJ2] at hle
    have hJ1' := mul_le_mul_of_nonneg_right hJ1 hS0
    have hgtF : (∫ t in times, Statement.gtNorm f 5 t) ≤ F := by rw [hFdecomp]; linarith
    have hSF : S ≤ F := by rw [hFdecomp]; linarith
    calc (∫ t in times, hnorm 3 (responseB ν f) t)
        ≤ (∫ t in times, (1 - chi (W * t))) * S + 1 / W * (D * S) +
            1 / W * (D * ∫ t in times, Statement.gtNorm f 5 t) := hle
      _ ≤ 1 / W * S + 1 / W * (D * S) + 1 / W * (D * ∫ t in times, Statement.gtNorm f 5 t) := by
          linarith
      _ ≤ 1 / W * F + 1 / W * (D * F) + 1 / W * (D * F) := by
          have hw : 0 ≤ 1 / W := by positivity
          have := mul_le_mul_of_nonneg_left hSF hw
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSF hD0) hw
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgtF hD0) hw
          linarith
      _ = (1 + 2 * D) * F / W := by ring

theorem drift_response_core (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    GlobalForce (responseA ν f) ∧ GlobalForce (responseB ν f) ∧
      (∀ z ∈ domain, movedForce f (chosenDrift ν f) z =
        Statement.timePartial (responseA ν f) z + responseB ν f z) ∧
      (∀ r : ℕ, r ≤ 5 →
        (∀ t ∈ times, hnorm r (responseA ν f) t ≤
          Statement.primitiveConstant * Statement.forceSize f / Statement.escapeSpeed ν f) ∧
        IntegrableOn (hnorm r (responseA ν f)) times ∧
        (∫ t in times, hnorm r (responseA ν f) t) ≤
          Statement.primitiveConstant * Statement.forceSize f / Statement.escapeSpeed ν f) ∧
      IntegrableOn (hnorm 3 (responseB ν f)) times ∧
      (∫ t in times, hnorm 3 (responseB ν f) t) ≤
        (1+2*Statement.primitiveConstant) * Statement.forceSize f / Statement.escapeSpeed ν f := by
  obtain ⟨h1, h2, h3⟩ := response_structure ν hν f hf
  obtain ⟨h4, h5, h6⟩ := response_bounds ν hν f hf
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end ResponseDecomposition

section SlabTime
open Filter Topology

def stepA3_clamp (T r : ℝ) : ℝ := max (min r T) 0

theorem stepA3_clamp_mem (T : ℝ) (hT : 0 ≤ T) (r : ℝ) : stepA3_clamp T r ∈ Icc (0:ℝ) T :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) hT⟩

theorem stepA3_clamp_eq (T r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : stepA3_clamp T r = r := by
  unfold stepA3_clamp; rw [min_eq_left hr.2, max_eq_left hr.1]

theorem stepA3_clamp_continuous (T : ℝ) : Continuous (stepA3_clamp T) :=
  (continuous_id.min continuous_const).max continuous_const

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem stepA3_comp_clamp_continuous (T : ℝ) (hT : 0 ≤ T) (f : ℝ → E)
    (hc : ContinuousOn f (Icc 0 T)) : Continuous (fun r => f (stepA3_clamp T r)) :=
  hc.comp_continuous (stepA3_clamp_continuous T) (stepA3_clamp_mem T hT)

                                                                          
theorem stepA3_ftc1 (T : ℝ) (hT : 0 < T) (f f' : ℝ → E)
    (hf : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hc : ContinuousOn f' (Icc 0 T)) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
    f s = f 0 + ∫ r in (0:ℝ)..s, f' (stepA3_clamp T r) := by
  have key : (∫ r in (0:ℝ)..s, f' (stepA3_clamp T r)) = f s - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
    · intro r hr
      exact (hf r ⟨hr.1, hr.2.trans hs.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc le_rfl hs.2)
    · intro r hr
      have hrT : r ∈ Icc (0:ℝ) T := ⟨hr.1.le, (hr.2.trans_le hs.2).le⟩
      have h := (hf r hrT).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
      rw [stepA3_clamp_eq T r hrT]
      exact h.hasDerivWithinAt
    · exact (stepA3_comp_clamp_continuous T hT.le f' hc).intervalIntegrable _ _
  rw [key, add_sub_cancel]

theorem stepA3_slab_uniqueDiffOn (T : ℝ) (hT : 0 < T) : UniqueDiffOn ℝ (slab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

omit [CompleteSpace E] in
theorem stepA3_slabTimePartial_contDiffOn (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) : ContDiffOn ℝ ∞ (slabTimePartial T F) (slab T) := by
  have h := hF.fderivWithin (stepA3_slab_uniqueDiffOn T hT) (m := ∞) (by simp)
  exact h.clm_apply contDiffOn_const

omit [CompleteSpace E] in
theorem stepA3_slab_slice_hasDerivWithinAt (T : ℝ) (F : SpaceTime → E)
    (hF : DifferentiableOn ℝ F (slab T)) (x : Space) (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => F (x, s)) (slabTimePartial T F (x, r)) (Icc 0 T) r := by
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F (slab T) (x, r)) (slab T) (x, r) :=
    (hF (x, r) ⟨mem_univ _, hr⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => ((x, s) : SpaceTime)) ((0 : Space), (1 : ℝ))
      (Icc 0 T) r :=
    (hasDerivWithinAt_const r (Icc 0 T) x).prodMk (hasDerivWithinAt_id r (Icc 0 T))
  exact h1.comp_hasDerivWithinAt r h2 (fun s hs => (⟨mem_univ _, hs⟩ : (x, s) ∈ slab T))

theorem stepA3_cubeIntegral_slab_hasDerivWithinAt (T : ℝ) (hT : 0 < T) (F : SpaceTime → E)
    (hF : ContDiffOn ℝ ∞ F (slab T)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => Statement.cubeIntegral (fun x => F (x,s)))
      (Statement.cubeIntegral (fun x => slabTimePartial T F (x,t))) (Icc 0 T) t := by
  have hd : DifferentiableOn ℝ F (slab T) := hF.differentiableOn (by simp)
  have hGc : ContinuousOn (slabTimePartial T F) (slab T) :=
    (stepA3_slabTimePartial_contDiffOn T hT F hF).continuousOn
  set G := slabTimePartial T F with hGdef
  have hK : Continuous (fun p : Coords × ℝ => G (coordinates.symm p.1, stepA3_clamp T p.2)) :=
    hGc.comp_continuous ((coordinates.symm.continuous.comp continuous_fst).prodMk
      ((stepA3_clamp_continuous T).comp continuous_snd))
      (fun p => ⟨mem_univ _, stepA3_clamp_mem T hT.le p.2⟩)
  have hH : Continuous (fun r : ℝ => ∫ x in Statement.cube,
      G (coordinates.symm x, stepA3_clamp T r)) := by
    have : Continuous (Function.uncurry fun (r : ℝ) (x : Coords) =>
        G (coordinates.symm x, stepA3_clamp T r)) :=
      hK.comp (continuous_snd.prodMk continuous_fst)
    exact continuous_parametric_integral_of_continuous this isCompact_Icc
  set H := fun r : ℝ => ∫ x in Statement.cube, G (coordinates.symm x, stepA3_clamp T r)
    with hHdef
  have hint : ∀ s ∈ Icc (0:ℝ) T,
      IntegrableOn (fun x : Coords => F (coordinates.symm x, s)) Statement.cube := by
    intro s hs
    have : Continuous (fun x : Coords => F (coordinates.symm x, s)) :=
      hF.continuousOn.comp_continuous (by fun_prop) (fun p => ⟨mem_univ _, hs⟩)
    exact this.continuousOn.integrableOn_compact isCompact_Icc
  have hftc : ∀ s ∈ Icc (0:ℝ) T,
      (∫ x in Statement.cube, F (coordinates.symm x, s)) =
        (∫ x in Statement.cube, F (coordinates.symm x, 0)) + ∫ r in (0:ℝ)..s, H r := by
    intro s hs
    have hpt : ∀ x : Coords, F (coordinates.symm x, s) - F (coordinates.symm x, 0) =
        ∫ r in (0:ℝ)..s, G (coordinates.symm x, stepA3_clamp T r) := by
      intro x
      have := stepA3_ftc1 T hT (fun r => F (coordinates.symm x, r))
        (fun r => G (coordinates.symm x, r))
        (fun r hr => stepA3_slab_slice_hasDerivWithinAt T F hd _ r hr)
        (hGc.comp (by fun_prop) (fun r hr => ⟨mem_univ _, hr⟩)) s hs
      rw [this, add_sub_cancel_left]
    have h := stepA2_swap _ hK s hs.1
    have key : (∫ x in Statement.cube, F (coordinates.symm x, s)) -
        (∫ x in Statement.cube, F (coordinates.symm x, 0)) = ∫ r in (0:ℝ)..s, H r := by
      rw [← integral_sub (hint s hs) (hint 0 ⟨le_rfl, hT.le⟩)]
      simp_rw [hpt]
      exact h
    rw [← key, add_sub_cancel]
  have hD : HasDerivAt (fun u => (∫ x in Statement.cube, F (coordinates.symm x, 0)) +
      ∫ r in (0:ℝ)..u, H r) (H t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable _ _)
      (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt).const_add _
  have hHt : H t = Statement.cubeIntegral (fun x => slabTimePartial T F (x,t)) := by
    simp only [hHdef, stepA3_clamp_eq T t ht]; rfl
  rw [← hHt]
  apply hD.hasDerivWithinAt.congr
  · intro s hs
    exact hftc s hs
  · exact hftc t ht

end

theorem stepA3_tsum_hasDerivWithinAt {ι : Type*} [Countable ι] (T : ℝ) (hT : 0 < T)
    (φ ψ : ι → ℝ → ℝ) (u v : ι → ℝ) (hu : Summable u) (hv : Summable v)
    (hφ : ∀ i, ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (φ i) (ψ i t) (Icc 0 T) t)
    (hψc : ∀ i, ContinuousOn (ψ i) (Icc 0 T))
    (hbφ : ∀ i, ∀ t ∈ Icc (0:ℝ) T, |φ i t| ≤ u i) (hbψ : ∀ i, ∀ t ∈ Icc (0:ℝ) T, |ψ i t| ≤ v i)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => ∑' i, φ i s) (∑' i, ψ i t) (Icc 0 T) t := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  set g : ι → ℝ → ℝ := fun i s => φ i 0 + ∫ r in (0:ℝ)..s, ψ i (stepA3_clamp T r) with hg
  have hgd : ∀ i y, HasDerivAt (g i) (ψ i (stepA3_clamp T y)) y := by
    intro i y
    have hc := stepA3_comp_clamp_continuous T hT.le (ψ i) (hψc i)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have hgb : ∀ i y, ‖ψ i (stepA3_clamp T y)‖ ≤ v i := fun i y => by
    rw [Real.norm_eq_abs]; exact hbψ i _ (stepA3_clamp_mem T hT.le y)
  have hg0 : Summable fun i => g i 0 := by
    have : (fun i => g i 0) = fun i => φ i 0 := by
      funext i; simp [hg]
    rw [this]
    exact Summable.of_norm_bounded hu (fun i => by rw [Real.norm_eq_abs]; exact hbφ i 0 h0)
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

end SlabTime

section EnergyInfra
open Filter Topology

                                                
def sD (v : Space → Space) (j : Fin 3) (x : Space) : Space := fderiv ℝ v x (EuclideanSpace.single j 1)

theorem cellOf_dirD (v : Space → Space) (hv : ContDiff ℝ ∞ v) (j : Fin 3) :
    dirD (fun x : Coords => complexifyCLM (v (coordinates.symm x))) j =
      fun x => complexifyCLM (sD v j (coordinates.symm x)) := by
  funext x
  have h1 := ((hv.differentiable (by simp)) (coordinates.symm x)).hasFDerivAt.comp x
    (coordinates.symm : Coords ≃L[ℝ] Space).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Coords => complexifyCLM (v (coordinates.symm x))) _ x :=
    complexifyCLM.hasFDerivAt.comp x h1
  unfold dirD
  rw [h2.fderiv]
  simp [sD, coords_symm_single]

theorem sD_smooth (v : Space → Space) (hv : ContDiff ℝ ∞ v) (j : Fin 3) : ContDiff ℝ ∞ (sD v j) :=
  (hv.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem sD_periodic (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x) (i : Fin 3) :
    ∀ x j, sD v i (x + EuclideanSpace.single j 1) = sD v i x := by
  intro x j
  have hq : (fun y => v (y + EuclideanSpace.single j 1)) = v := funext fun y => hp y j
  have ht := ((hv.differentiable (by simp)) (x + EuclideanSpace.single j 1)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (EuclideanSpace.single j 1))
  change HasFDerivAt (fun y => v (y + EuclideanSpace.single j 1)) _ x at ht
  rw [hq] at ht
  unfold sD
  rw [ht.fderiv]; simp

theorem sD_coef (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x) (j : Fin 3) (k : Frequency) :
    Statement.fourierCoefficient (sD v j) k =
      ((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)) • Statement.fourierCoefficient v k := by
  set F : Coords → CSpace := fun x => complexifyCLM (v (coordinates.symm x)) with hF
  have hFs : ContDiff ℝ ∞ F := complexifyCLM.contDiff.comp (hv.comp coordinates.symm.contDiff)
  have hFp : A2.periodicVector F := by
    intro x i; simp only [hF]; rw [coords_symm_add_single, hp]
  rw [fourier_bridge, fourier_bridge]
  have h := A2.physical_coefficient_derivative F hFs hFp j k
  have e : (fun x => fderiv ℝ F x (Pi.single j 1)) = fun x => complexifyCLM (sD v j (coordinates.symm x)) := by
    have := cellOf_dirD v hv j
    unfold dirD at this
    exact this
  rw [e] at h
  simpa [complexify_eq] using h

theorem lap_coef (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x) (k : Frequency) :
    Statement.fourierCoefficient (fun x => ∑ j : Fin 3, sD (sD v j) j x) k =
      (-(4 * Real.pi^2 * kSq k : ℝ) : ℂ) • Statement.fourierCoefficient v k := by
  have hsum : ∀ (s : Finset (Fin 3)), Statement.fourierCoefficient (fun x => ∑ j ∈ s, sD (sD v j) j x) k =
      ∑ j ∈ s, Statement.fourierCoefficient (sD (sD v j) j) k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Statement.fourierCoefficient, complexify_eq]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [fourier_add _ _ (sD_smooth _ (sD_smooth v hv a) a).continuous
        (continuous_finset_sum _ (fun j _ => (sD_smooth _ (sD_smooth v hv j) j).continuous)), ih]
  rw [hsum]
  have hj : ∀ j, Statement.fourierCoefficient (sD (sD v j) j) k =
      (((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ))^2) • Statement.fourierCoefficient v k := by
    intro j
    rw [sD_coef _ (sD_smooth v hv j) (sD_periodic v hv hp j) j k, sD_coef v hv hp j k, smul_smul, sq]
  simp only [hj, ← Finset.sum_smul]
  congr 1
  simp [Fin.sum_univ_succ, kSq]
  ring_nf
  simp only [Complex.I_sq]
  ring


theorem fourier_component (G : Space → Space) (hG : Continuous G) (k : Frequency) (j : Fin 3) :
    Statement.fourierCoefficient G k j =
      ∫ x in A2.cube, A2.character (-k) x * ((G (coordinates.symm x) j : ℝ) : ℂ) := by
  rw [fourier_bridge]
  simp only [complexify_eq]
  rw [coefficient_component (fun x => complexifyCLM (G (coordinates.symm x))) (complexifyCLM.continuous.comp
    (hG.comp coordinates.symm.continuous)) k j]
  rfl

theorem divfree_coef (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x)
    (hdiv : ∀ x, ∑ j : Fin 3, (sD v j x) j = 0) (k : Frequency) :
    ∑ j : Fin 3, (k j : ℂ) * Statement.fourierCoefficient v k j = 0 := by
  have hD : ∀ j, Statement.fourierCoefficient (sD v j) k j =
      ((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ)) * Statement.fourierCoefficient v k j := by
    intro j; rw [sD_coef v hv hp j k]; rfl
  have hsum : ∑ j : Fin 3, Statement.fourierCoefficient (sD v j) k j = 0 := by
    simp only [fun j => fourier_component (sD v j) (sD_smooth v hv j).continuous k j]
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin 3)), IntegrableOn
        (fun x => A2.character (-k) x * ((sD v j (coordinates.symm x) j : ℝ) : ℂ)) A2.cube := by
      intro j _
      exact ((A2.character_properties (-k)).2.mul (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
          ((sD_smooth v hv j).continuous.comp coordinates.symm.continuous)))).integrableOn_Icc
    rw [← integral_finset_sum _ hint]
    simp_rw [← Finset.mul_sum]
    have : ∀ x : Coords, (∑ j : Fin 3, ((sD v j (coordinates.symm x) j : ℝ) : ℂ)) = 0 := by
      intro x; rw [← Complex.ofReal_sum, hdiv]; simp
    simp [this]
  simp only [hD] at hsum
  have hne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hs2 : (2 * Real.pi : ℂ) * Complex.I * ∑ j : Fin 3, (k j : ℂ) * Statement.fourierCoefficient v k j = 0 := by
    rw [Finset.mul_sum, ← hsum]; apply Finset.sum_congr rfl; intro j _; ring
  exact (mul_eq_zero.1 hs2).resolve_left hne

                                      
def sGrad (p : Space → ℝ) (x : Space) : Space :=
  coordinates.symm (fun j => fderiv ℝ p x (EuclideanSpace.single j 1))

theorem sGrad_coef_orth (p : Space → ℝ) (hp : ContDiff ℝ ∞ p)
    (hper : ∀ x j, p (x + EuclideanSpace.single j 1) = p x) (k : Frequency) (w : CSpace)
    (hw : ∑ j : Fin 3, (k j : ℂ) * w j = 0) :
    inner ℂ w (Statement.fourierCoefficient (sGrad p) k) = 0 := by
  set φ : Coords → ℂ := fun x => ((p (coordinates.symm x) : ℝ) : ℂ) with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp (hp.comp coordinates.symm.contDiff)
  have hφp : A2.periodicScalar φ := by
    intro x j; simp only [hφ]; rw [coords_symm_add_single, hper]
  have hsc := fun j => A2.scalarCoefficient_derivative φ hφs hφp j k
  have hcomp : ∀ j, Statement.fourierCoefficient (sGrad p) k j =
      A2.frequencyFactor k j * A2.scalarCoefficient φ k := by
    intro j
    have hc : Continuous (sGrad p) := by
      unfold sGrad
      exact coordinates.symm.continuous.comp (continuous_pi fun j =>
        (hp.continuous_fderiv (by simp)).clm_apply continuous_const)
    rw [fourier_component _ hc k j, ← hsc j]
    unfold A2.scalarCoefficient
    congr 1; funext x
    congr 1
    have h1 := ((hp.differentiable (by simp)) (coordinates.symm x)).hasFDerivAt.comp x
      (coordinates.symm : Coords ≃L[ℝ] Space).hasFDerivAt
    have h2 : HasFDerivAt φ (Complex.ofRealCLM.comp ((fderiv ℝ p (coordinates.symm x)).comp
        (coordinates.symm : Coords ≃L[ℝ] Space).toContinuousLinearMap)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h1
    show _ = fderiv ℝ φ x (Pi.single j 1)
    rw [h2.fderiv]
    simp [sGrad, coords_symm_single, coordinates]
  rw [PiLp.inner_apply]
  simp only [hcomp, A2.frequencyFactor]
  have : ∑ j : Fin 3, inner ℂ (w j) ((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ) * A2.scalarCoefficient φ k) =
      (2 * Real.pi : ℂ) * Complex.I * A2.scalarCoefficient φ k * star (∑ j : Fin 3, (k j : ℂ) * w j) := by
    rw [star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [RCLike.inner_apply, star_mul', map_mul, map_intCast, Complex.star_def]
    ring
  rw [this, hw, star_zero, mul_zero]


theorem cube_parseval_slice (v : Space → Space) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ x j, v (x + EuclideanSpace.single j 1) = v x) :
    Summable (fun k => ‖Statement.fourierCoefficient v k‖^2) ∧
    Statement.cubeIntegral (fun x => ‖v x‖^2) = ∑' k, ‖Statement.fourierCoefficient v k‖^2 := by
  set F : Coords → CSpace := fun x => complexifyCLM (v (coordinates.symm x)) with hFdef
  have hF : ContDiff ℝ ∞ F := complexifyCLM.contDiff.comp (hv.comp coordinates.symm.contDiff)
  have hpF : A2.periodicVector F := by
    intro x j; simp only [hFdef]; rw [coords_symm_add_single, hp]
  obtain ⟨u, ⟨hcoef, hrec⟩, _⟩ := A2.smooth_physical_roundtrip F hF hpF
  have hbr : ∀ k, Statement.fourierCoefficient v k = A2.coefficient F k := by
    intro k; rw [fourier_bridge]; rfl
  have hs0 := smooth_sobolev_summable v hv hp 0
  simp only [mul_zero, pow_zero, one_mul] at hs0
  refine ⟨hs0, ?_⟩
  have hpars := A2.cell_parseval u
  rw [hrec] at hpars
  simp_rw [hcoef] at hpars
  simp only [hbr]
  rw [← hpars]
  unfold Statement.cubeIntegral
  show (∫ x in A2.cube, _) = _
  congr 1; funext x
  simp only [hFdef, norm_complexify]

theorem cube_inner_parseval (a b : Space → Space) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : ∀ x j, a (x + EuclideanSpace.single j 1) = a x)
    (hpb : ∀ x j, b (x + EuclideanSpace.single j 1) = b x) :
    Statement.cubeIntegral (fun x => inner ℝ (a x) (b x)) =
      ∑' k, (inner ℂ (Statement.fourierCoefficient a k) (Statement.fourierCoefficient b k)).re := by
  have hpp : ∀ x j, (fun y => a y + b y) (x + EuclideanSpace.single j 1) = a x + b x := by
    intro x j; simp only; rw [hpa, hpb]
  have hpm : ∀ x j, (fun y => a y - b y) (x + EuclideanSpace.single j 1) = a x - b x := by
    intro x j; simp only; rw [hpa, hpb]
  obtain ⟨hsp, hp1⟩ := cube_parseval_slice (fun y => a y + b y) (ha.add hb) hpp
  obtain ⟨hsm, hp2⟩ := cube_parseval_slice (fun y => a y - b y) (ha.sub hb) hpm
  have hca : ∀ k, Statement.fourierCoefficient (fun y => a y + b y) k =
      Statement.fourierCoefficient a k + Statement.fourierCoefficient b k :=
    fun k => fourier_add a b ha.continuous hb.continuous k
  have hcs : ∀ k, Statement.fourierCoefficient (fun y => a y - b y) k =
      Statement.fourierCoefficient a k - Statement.fourierCoefficient b k := by
    intro k
    have := fourier_add a (fun y => -b y) ha.continuous hb.continuous.neg k
    simp only [← sub_eq_add_neg] at this
    rw [this, fourier_neg, sub_eq_add_neg]
  have hpol : ∀ x, inner ℝ (a x) (b x) = (‖a x + b x‖^2 - ‖a x - b x‖^2) / 4 := by
    intro x
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hpolC : ∀ k, (inner ℂ (Statement.fourierCoefficient a k) (Statement.fourierCoefficient b k)).re =
      (‖Statement.fourierCoefficient (fun y => a y + b y) k‖^2 -
        ‖Statement.fourierCoefficient (fun y => a y - b y) k‖^2) / 4 := by
    intro k
    rw [hca, hcs, @norm_add_sq ℂ, @norm_sub_sq ℂ]; simp only [RCLike.re_to_complex]; ring
  have hci : ∀ G : Space → ℝ, Continuous G → IntegrableOn (fun x : Coords => G (coordinates.symm x)) Statement.cube :=
    fun G hG => by unfold Statement.cube; exact (hG.comp coordinates.symm.continuous).integrableOn_Icc
  calc Statement.cubeIntegral (fun x => inner ℝ (a x) (b x))
      = (Statement.cubeIntegral (fun x => ‖a x + b x‖^2) - Statement.cubeIntegral (fun x => ‖a x - b x‖^2)) / 4 := by
        unfold Statement.cubeIntegral
        simp only [hpol]
        rw [integral_div, integral_sub (hci (fun y => ‖a y + b y‖^2) (by fun_prop))
          (hci (fun y => ‖a y - b y‖^2) (by fun_prop))]
    _ = ((∑' k, ‖Statement.fourierCoefficient (fun y => a y + b y) k‖^2) -
          ∑' k, ‖Statement.fourierCoefficient (fun y => a y - b y) k‖^2) / 4 := by rw [hp1, hp2]
    _ = ∑' k, (inner ℂ (Statement.fourierCoefficient a k) (Statement.fourierCoefficient b k)).re := by
        simp only [hpolC]
        rw [tsum_div_const, hsp.tsum_sub hsm]


theorem slab_coeff_decay (T : ℝ) (hT : 0 < T) (H : Velocity) (hHs : ContDiffOn ℝ ∞ H (slab T))
    (hHp : PeriodicOn T H) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ k,
      lambda k ^ (2*N) * ‖Statement.fourierCoefficient (fun x => H (x,t)) k‖ ≤ B := by
  set Φ : Coords × ℝ → CSpace := fun p => complexifyCLM (H (coordinates.symm p.1, p.2)) with hΦdef
  have hψ : ContDiff ℝ ∞ (fun p : Coords × ℝ => ((coordinates.symm p.1 : Space), p.2)) :=
    (coordinates.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hΦs : ContDiffOn ℝ ∞ Φ (cellSlab T) :=
    complexifyCLM.contDiff.comp_contDiffOn
      (hHs.comp hψ.contDiffOn (fun p hp => ⟨mem_univ _, hp.2⟩))
  have hΦp : cellPeriodic T Φ := by
    intro p hp i
    simp only [hΦdef, Prod.fst_add, Prod.snd_add, add_zero]
    rw [coords_symm_add_single, hHp (coordinates.symm p.1, p.2) ⟨mem_univ _, hp.2⟩ i]
  set Ψ := (JE T)^[N] Φ
  have hΨ : ContDiffOn ℝ ∞ Ψ (cellSlab T) := iterate_JE_smooth T hT N Φ hΦs
  have hK : IsCompact ((A2.cube : Set Coords) ×ˢ Icc (0:ℝ) T) := by
    unfold A2.cube; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn
    (hΨ.continuousOn.mono (fun p hp => ⟨mem_univ _, hp.2⟩))
  set B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B, hB, ?_⟩
  intro t ht k
  set Q : Coords → CSpace := fun x => Φ (x,t) with hQdef
  have hQs : ContDiff ℝ ∞ Q := slice_smooth T Φ hΦs t ht
  have hQp : A2.periodicVector Q := slice_periodic T Φ hΦp t ht
  have hbr : Statement.fourierCoefficient (fun x => H (x,t)) k = A2.coefficient Q k := by
    rw [fourier_bridge]; rfl
  rw [hbr]
  have hc := coefficient_iterate N Q hQs hQp k
  have hn : lambda k ^ (2*N) * ‖A2.coefficient Q k‖ = ‖A2.coefficient (shiftE^[N] Q) k‖ := by
    rw [hc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (lambda_pos k).le _)]
  rw [hn]
  refine (coefficient_norm_le _ k).trans ?_
  rw [slice_iterate T hT t ht N Φ hΦs]
  have hcont : Continuous fun x => ‖Ψ (x,t)‖ :=
    ((slice_smooth T Ψ hΨ t ht).continuous).norm
  calc (∫ x in A2.cube, ‖Ψ (x,t)‖) ≤ ∫ x in A2.cube, B := by
        apply setIntegral_mono_on (by unfold A2.cube; exact hcont.integrableOn_Icc)
          (by unfold A2.cube; exact continuous_const.integrableOn_Icc)
          (by unfold A2.cube; exact measurableSet_Icc)
        intro x hx
        exact (hB0 (x,t) ⟨hx, ht⟩).trans (le_max_left _ _)
    _ = B := by
        rw [setIntegral_const]
        have : volume (A2.cube) = 1 := cube_volume
        simp [Measure.real, this]

end EnergyInfra

section EnergyInfra2
open Filter Topology

theorem slabTimePartial_phiF (T : ℝ) (hT : 0 < T) (k : Frequency) (F : SpaceTime → Space)
    (hF : ContDiffOn ℝ ∞ F (slab T)) (z : SpaceTime) (hz : z ∈ slab T) :
    slabTimePartial T (phiF k F) z = phiF k (slabTimePartial T F) z := by
  have hd1 : HasFDerivWithinAt F (fderivWithin ℝ F (slab T) z) (slab T) z :=
    ((hF.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hd2 : HasFDerivWithinAt (fun w : SpaceTime => complexifyCLM (F w))
      (complexifyCLM.comp (fderivWithin ℝ F (slab T) z)) (slab T) z :=
    complexifyCLM.hasFDerivAt.comp_hasFDerivWithinAt z hd1
  have hp : HasFDerivWithinAt (fun w : SpaceTime => phaseFun k w.1)
      ((fderiv ℝ (phaseFun k) z.1).comp (ContinuousLinearMap.fst ℝ Space ℝ)) (slab T) z :=
    ((((phaseFun_contDiff k).differentiable (by simp)) z.1).hasFDerivAt.comp z
      hasFDerivAt_fst).hasFDerivWithinAt
  have h : HasFDerivWithinAt (fun w : SpaceTime => phaseFun k w.1 • complexifyCLM (F w)) _ (slab T) z :=
    hp.smul hd2
  unfold slabTimePartial slabDerivative
  show (fderivWithin ℝ (fun w => phaseFun k w.1 • complexifyCLM (F w)) (slab T) z) timeDirection = _
  rw [h.fderivWithin (slab_unique T hT z hz)]
  simp [phiF, timeDirection, slabTimePartial, slabDerivative]

theorem slab_coef_hasDerivWithinAt (T : ℝ) (hT : 0 < T) (F : SpaceTime → Space)
    (hF : ContDiffOn ℝ ∞ F (slab T)) (k : Frequency) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => Statement.fourierCoefficient (fun x => F (x,s)) k)
      (Statement.fourierCoefficient (fun x => slabTimePartial T F (x,t)) k) (Icc 0 T) t := by
  have hΦ : ContDiffOn ℝ ∞ (phiF k F) (slab T) :=
    ((phaseFun_contDiff k).comp contDiff_fst).contDiffOn.smul
      (complexifyCLM.contDiff.comp_contDiffOn hF)
  have h := stepA3_cubeIntegral_slab_hasDerivWithinAt T hT (phiF k F) hΦ t ht
  simp only [fourier_eq_cubeIntegral]
  convert h using 2
  funext x
  exact (slabTimePartial_phiF T hT k F hF (x, t) ⟨mem_univ _, ht⟩).symm


theorem slab_slice_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (G : SpaceTime → E) (hG : DifferentiableOn ℝ G (slab T))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (x v : Space) :
    fderiv ℝ (fun y => G (y,t)) x v = fderivWithin ℝ G (slab T) (x,t) (v,0) := by
  have h1 : HasFDerivWithinAt G (fderivWithin ℝ G (slab T) (x,t)) (slab T) (x,t) :=
    (hG (x,t) ⟨mem_univ _, ht⟩).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : Space => (y,t)) (ContinuousLinearMap.inl ℝ Space ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h3 := h1.comp x (h2.hasFDerivWithinAt (s := univ))
    (fun y _ => (⟨mem_univ _, ht⟩ : (y,t) ∈ slab T))
  rw [hasFDerivWithinAt_univ] at h3
  have h4 : HasFDerivAt (fun y => G (y,t))
      (fderivWithin ℝ G (slab T) (x, t) ∘SL ContinuousLinearMap.inl ℝ Space ℝ) x := h3
  rw [h4.fderiv]
  rfl

theorem slabPartial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (hT : 0 < T)
    (j : Fin 3) (G : SpaceTime → E) (hG : ContDiffOn ℝ ∞ G (slab T)) :
    ContDiffOn ℝ ∞ (slabPartial T j G) (slab T) :=
  (hG.fderivWithin (slab_unique T hT) (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem slab_slice_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (G : SpaceTime → E) (hG : ContDiffOn ℝ ∞ G (slab T)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    ContDiff ℝ ∞ (fun x => G (x,t)) :=
  hG.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun x => ⟨mem_univ _, ht⟩)

theorem slabPartial_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (j : Fin 3) (G : SpaceTime → E) (hG : ContDiffOn ℝ ∞ G (slab T)) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) T) (x : Space) :
    slabPartial T j G (x,t) = fderiv ℝ (fun y => G (y,t)) x (EuclideanSpace.single j 1) := by
  rw [slab_slice_fderiv T G (hG.differentiableOn (by simp)) t ht]; rfl

def sAdv (a b : Space → Space) (x : Space) : Space := fderiv ℝ b x (a x)

theorem slabAdvection_slice (T : ℝ) (u v : Velocity) (hv : ContDiffOn ℝ ∞ v (slab T)) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) T) (x : Space) :
    slabAdvection T u v (x,t) = sAdv (fun y => u (y,t)) (fun y => v (y,t)) x := by
  unfold slabAdvection slabDerivative sAdv
  rw [slab_slice_fderiv T v (hv.differentiableOn (by simp)) t ht]

theorem slabLaplacian_slice (T : ℝ) (hT : 0 < T) (u : Velocity) (hu : ContDiffOn ℝ ∞ u (slab T))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (x : Space) :
    slabLaplacian T u (x,t) = ∑ j : Fin 3, sD (sD (fun y => u (y,t)) j) j x := by
  unfold slabLaplacian
  apply Finset.sum_congr rfl; intro j _
  rw [slabPartial_slice T j _ (slabPartial_smooth T hT j u hu) t ht]
  unfold sD
  have e : (fun y => slabPartial T j u (y, t)) =
      fun y => fderiv ℝ (fun y => u (y, t)) y (EuclideanSpace.single j 1) :=
    funext fun y => slabPartial_slice T j u hu t ht y
  rw [e]

theorem slabGradient_slice (T : ℝ) (p : Pressure) (hp : ContDiffOn ℝ ∞ p (slab T))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (x : Space) :
    slabGradient T p (x,t) = sGrad (fun y => p (y,t)) x := by
  unfold slabGradient sGrad
  congr 1; funext j
  exact slabPartial_slice T j p hp t ht x


theorem leray_inner (k : Frequency) (w v : CSpace) (hw : ∑ j : Fin 3, (k j : ℂ) * w j = 0) :
    inner ℂ w (lerayMode k v) = inner ℂ w v := by
  change inner ℂ w (lerayLinear k v) = inner ℂ w v
  have hq : inner ℂ w (frequencyComplex k) = 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, frequencyComplex]
    have : ∑ j : Fin 3, (starRingEnd ℂ) (w j) * (k j : ℂ) = (starRingEnd ℂ) (∑ j : Fin 3, (k j : ℂ) * w j) := by
      rw [map_sum]; apply Finset.sum_congr rfl; intro j _; simp [mul_comm]
    simpa [mul_comm] using this.trans (by rw [hw, map_zero])
  simp [lerayLinear, inner_sub_right, inner_smul_right, hq]

                              
theorem weighted_cs (w : Frequency → ℝ) (hw : ∀ k, 0 ≤ w k) (a b : Frequency → CSpace)
    (ha : Summable (fun k => w k * ‖a k‖^2)) (hb : Summable (fun k => w k * ‖b k‖^2)) :
    Summable (fun k => w k * (inner ℂ (a k) (b k)).re) ∧
    |∑' k, w k * (inner ℂ (a k) (b k)).re| ≤
      Real.sqrt (∑' k, w k * ‖a k‖^2) * Real.sqrt (∑' k, w k * ‖b k‖^2) := by
  have hn : ∀ (c : Frequency → CSpace) k, ‖(Real.sqrt (w k) : ℂ) • c k‖^2 = w k * ‖c k‖^2 := by
    intro c k
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hw k)]
  have hmem : ∀ c : Frequency → CSpace, Summable (fun k => w k * ‖c k‖^2) →
      Memℓp (fun k => (Real.sqrt (w k) : ℂ) • c k) 2 := by
    intro c hc
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hn] using hc
  let a' : lp (fun _ : Frequency => CSpace) 2 := ⟨_, hmem a ha⟩
  let b' : lp (fun _ : Frequency => CSpace) 2 := ⟨_, hmem b hb⟩
  have hnorm : ∀ x : lp (fun _ : Frequency => CSpace) 2, ‖x‖ = Real.sqrt (∑' k, ‖x k‖^2) := by
    intro x
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [Real.sqrt_eq_rpow]
  have hterm : ∀ k, (inner ℂ (a' k) (b' k)).re = w k * (inner ℂ (a k) (b k)).re := by
    intro k
    show (inner ℂ ((Real.sqrt (w k) : ℂ) • a k) ((Real.sqrt (w k) : ℂ) • b k)).re = _
    rw [inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw k)]
    simp
  have hsum := lp.summable_inner (𝕜 := ℂ) (G := fun _ : Frequency => CSpace) a' b'
  have hsre : Summable (fun k => (inner ℂ (a' k) (b' k)).re) := Complex.reCLM.summable hsum
  refine ⟨hsre.congr hterm, ?_⟩
  have hcs' : |(inner ℂ a' b').re| ≤ ‖a'‖ * ‖b'‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm a' b')
  rw [lp.inner_eq_tsum (𝕜 := ℂ) (G := fun _ : Frequency => CSpace), Complex.re_tsum hsum] at hcs'
  simp only [hterm] at hcs'
  rw [hnorm, hnorm] at hcs'
  have e1 : (∑' k, ‖a' k‖^2) = ∑' k, w k * ‖a k‖^2 := by congr 1; funext k; exact hn a k
  have e2 : (∑' k, ‖b' k‖^2) = ∑' k, w k * ‖b k‖^2 := by congr 1; funext k; exact hn b k
  rw [e1, e2] at hcs'
  exact hcs'


attribute [local instance] InnerProductSpace.rclikeToReal in
theorem energy_hasDerivWithinAt (T : ℝ) (hT : 0 < T) (z : Velocity) (hzs : ContDiffOn ℝ ∞ z (slab T))
    (hzp : PeriodicOn T z) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => (hnorm 3 z s)^2)
      (∑' k, lambda k ^ 6 * (2 * (inner ℂ (Statement.fourierCoefficient (fun x => z (x,t)) k)
        (Statement.fourierCoefficient (fun x => slabTimePartial T z (x,t)) k)).re)) (Icc 0 T) t := by
  set zh : Frequency → ℝ → CSpace := fun k s => Statement.fourierCoefficient (fun x => z (x,s)) k
  set zd : Frequency → ℝ → CSpace := fun k s =>
    Statement.fourierCoefficient (fun x => slabTimePartial T z (x,s)) k
  have hzts := slabTimePartial_smooth T hT z hzs
  have hztp := slabTimePartial_periodic T hT z hzs hzp
  have hd : ∀ k, ∀ s ∈ Icc (0:ℝ) T, HasDerivWithinAt (zh k) (zd k s) (Icc 0 T) s :=
    fun k s hs => slab_coef_hasDerivWithinAt T hT z hzs k s hs
  have hdd : ∀ k, ∀ s ∈ Icc (0:ℝ) T, HasDerivWithinAt (zd k)
      (Statement.fourierCoefficient (fun x => slabTimePartial T (slabTimePartial T z) (x,s)) k) (Icc 0 T) s :=
    fun k s hs => slab_coef_hasDerivWithinAt T hT _ hzts k s hs
  obtain ⟨B1, hB1, hb1⟩ := slab_coeff_decay T hT z hzs hzp 6
  obtain ⟨B2, hB2, hb2⟩ := slab_coeff_decay T hT _ hzts hztp 6
                   
  have hsq : ∀ s ∈ Icc (0:ℝ) T, (hnorm 3 z s)^2 = ∑' k, lambda k ^ 6 * ‖zh k s‖^2 := by
    intro s hs
    unfold hnorm Statement.sobolevNorm Statement.sobolevSquare
    rw [Real.sq_sqrt (tsum_nonneg fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _))]
  have hbound : ∀ (B : ℝ), 0 ≤ B → ∀ (v : CSpace) (k : Frequency), lambda k ^ (2*6) * ‖v‖ ≤ B →
      ‖v‖ ≤ B * (1 / lambda k ^ 12) := by
    intro B hB v k h
    rw [mul_one_div, le_div_iff₀ (pow_pos (lambda_pos k) 12)]
    have e : lambda k ^ (2*6) = lambda k ^ 12 := by norm_num
    rw [e] at h; linarith [mul_comm (lambda k ^ 12) ‖v‖]
  have hl6 : ∀ k, lambda k ^ 6 * (1 / lambda k ^ 12) ≤ WeightKernel.B k := by
    intro k
    have hl := one_le_lambda' k
    have h6 : 0 < lambda k ^ 6 := pow_pos (lambda_pos k) 6
    calc lambda k ^ 6 * (1 / lambda k ^ 12) = 1 / lambda k ^ 6 := by
          field_simp
      _ ≤ WeightKernel.B k := WeightKernel.kernel_majorant k
  have hφ : ∀ k, ∀ s ∈ Icc (0:ℝ) T, HasDerivWithinAt (fun r => lambda k ^ 6 * ‖zh k r‖^2)
      (lambda k ^ 6 * (2 * (inner ℂ (zh k s) (zd k s)).re)) (Icc 0 T) s := by
    intro k s hs
    have := (hd k s hs).norm_sq
    rw [real_inner_eq_re_inner] at this
    exact this.const_mul _
  have hcont : ∀ k, ContinuousOn (fun r => lambda k ^ 6 * (2 * (inner ℂ (zh k r) (zd k r)).re)) (Icc 0 T) := by
    intro k
    have c1 : ContinuousOn (zh k) (Icc 0 T) := fun s hs => (hd k s hs).continuousWithinAt
    have c2 : ContinuousOn (zd k) (Icc 0 T) := fun s hs => (hdd k s hs).continuousWithinAt
    exact continuousOn_const.mul (continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn (c1.inner c2)))
  have h := stepA3_tsum_hasDerivWithinAt T hT
    (fun k r => lambda k ^ 6 * ‖zh k r‖^2) (fun k r => lambda k ^ 6 * (2 * (inner ℂ (zh k r) (zd k r)).re))
    (fun k => B1^2 * WeightKernel.B k) (fun k => 2 * (B1 * B2) * WeightKernel.B k)
    (WeightKernel.B_hasSum.summable.mul_left _) (WeightKernel.B_hasSum.summable.mul_left _)
    hφ hcont ?_ ?_ t ht
  · exact h.congr (fun s hs => hsq s hs) (hsq t ht)
  · intro k s hs
    have e1 := hbound B1 hB1 _ k (hb1 s hs k)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _))]
    have hz0 : 0 ≤ ‖zh k s‖ := norm_nonneg _
    have hc : 0 ≤ B1 * (1 / lambda k ^ 12) := by
      have := (lambda_pos k).le; positivity
    have hsq' : ‖zh k s‖^2 ≤ (B1 * (1 / lambda k ^ 12))^2 := pow_le_pow_left₀ hz0 e1 2
    have hl12 : (1 / lambda k ^ 12) ≤ 1 := by
      rw [div_le_one (pow_pos (lambda_pos k) 12)]; exact one_le_pow₀ (one_le_lambda' k)
    have hl0 : 0 ≤ 1 / lambda k ^ 12 := by have := (lambda_pos k).le; positivity
    calc lambda k ^ 6 * ‖zh k s‖^2 ≤ lambda k ^ 6 * (B1 * (1 / lambda k ^ 12))^2 :=
          mul_le_mul_of_nonneg_left hsq' (pow_nonneg (lambda_pos k).le _)
      _ = B1^2 * (lambda k ^ 6 * (1 / lambda k ^ 12)) * (1 / lambda k ^ 12) := by ring
      _ ≤ B1^2 * WeightKernel.B k * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hl6 k) (sq_nonneg _)) hl12 hl0
          exact mul_nonneg (sq_nonneg _) (B_nonneg' k)
      _ = B1^2 * WeightKernel.B k := by ring
  · intro k s hs
    have e1 := hbound B1 hB1 _ k (hb1 s hs k)
    have e2 := hbound B2 hB2 _ k (hb2 s hs k)
    have hin : |(inner ℂ (zh k s) (zd k s)).re| ≤ ‖zh k s‖ * ‖zd k s‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have hl12 : (1 / lambda k ^ 12) ≤ 1 := by
      rw [div_le_one (pow_pos (lambda_pos k) 12)]; exact one_le_pow₀ (one_le_lambda' k)
    have hl0 : 0 ≤ 1 / lambda k ^ 12 := by have := (lambda_pos k).le; positivity
    have hp6 : 0 ≤ lambda k ^ 6 := pow_nonneg (lambda_pos k).le _
    rw [abs_mul, abs_of_nonneg hp6, abs_mul, abs_two]
    calc lambda k ^ 6 * (2 * |(inner ℂ (zh k s) (zd k s)).re|)
        ≤ lambda k ^ 6 * (2 * ((B1 * (1 / lambda k ^ 12)) * (B2 * (1 / lambda k ^ 12)))) := by
          apply mul_le_mul_of_nonneg_left _ hp6
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hin.trans (mul_le_mul e1 e2 (norm_nonneg _) (by positivity))
      _ = 2 * (B1 * B2) * (lambda k ^ 6 * (1 / lambda k ^ 12)) * (1 / lambda k ^ 12) := by ring
      _ ≤ 2 * (B1 * B2) * WeightKernel.B k * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hl6 k) (by positivity)) hl12 hl0
          exact mul_nonneg (by positivity) (B_nonneg' k)
      _ = 2 * (B1 * B2) * WeightKernel.B k := by ring


theorem sAdv_smooth (a b : Space → Space) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (sAdv a b) :=
  (hb.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk ha)

theorem sGrad_smooth (p : Space → ℝ) (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (sGrad p) := by
  unfold sGrad
  exact coordinates.symm.contDiff.comp (contDiff_pi.2 fun j =>
    (hp.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const))

theorem u_mode_eq (ν T : ℝ) (hT : 0 < T) (h : Velocity) (v0 : Space → Space) (u : Velocity)
    (π : Pressure) (hu : LocalClassical ν T h v0 u π) (hh : ContDiffOn ℝ ∞ h (slab T))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (k : Frequency) :
    Statement.fourierCoefficient (fun x => slabTimePartial T u (x,t)) k =
      -Statement.fourierCoefficient (sAdv (fun y => u (y,t)) (fun y => u (y,t))) k +
      (((-(ν * (4 * Real.pi^2 * kSq k))) : ℝ) : ℂ) • Statement.fourierCoefficient (fun x => u (x,t)) k -
      Statement.fourierCoefficient (sGrad (fun y => π (y,t))) k +
      Statement.fourierCoefficient (fun x => h (x,t)) k := by
  set U := fun y => u (y,t)
  have hus := hu.velocity_smooth
  have hUs : ContDiff ℝ ∞ U := slab_slice_smooth T u hus t ht
  have hUp : ∀ x j, U (x + EuclideanSpace.single j 1) = U x :=
    fun x j => hu.velocity_periodic (x,t) ⟨mem_univ _, ht⟩ j
  have hPs : ContDiff ℝ ∞ (fun y => π (y,t)) := slab_slice_smooth T π hu.pressure_smooth t ht
  have hHs : ContDiff ℝ ∞ (fun y => h (y,t)) := slab_slice_smooth T h hh t ht
  have hpt : ∀ x, slabTimePartial T u (x,t) =
      -(sAdv U U x) + ν • (∑ j : Fin 3, sD (sD U j) j x) - sGrad (fun y => π (y,t)) x + h (x,t) := by
    intro x
    have hm := hu.momentum (x,t) ⟨mem_univ _, ht⟩
    unfold slabResidual at hm
    rw [slabAdvection_slice T u u hus t ht, slabLaplacian_slice T hT u hus t ht,
      slabGradient_slice T π hu.pressure_smooth t ht] at hm
    have : slabTimePartial T u (x,t) = -(sAdv U U x) + ν • (∑ j : Fin 3, sD (sD U j) j x) -
        sGrad (fun y => π (y,t)) x + h (x,t) := by
      rw [← sub_eq_zero]; rw [← hm]; abel
    exact this
  have hL : ContDiff ℝ ∞ (fun x => ∑ j : Fin 3, sD (sD U j) j x) :=
    ContDiff.sum (fun j _ => sD_smooth _ (sD_smooth U hUs j) j)
  have hA : ContDiff ℝ ∞ (sAdv U U) := sAdv_smooth U U hUs hUs
  have hG : ContDiff ℝ ∞ (sGrad (fun y => π (y,t))) := sGrad_smooth _ hPs
  rw [show (fun x => slabTimePartial T u (x,t)) = fun x =>
      ((-(sAdv U U x) + ν • (∑ j : Fin 3, sD (sD U j) j x)) + -(sGrad (fun y => π (y,t)) x)) + h (x,t) from
      funext fun x => by rw [hpt]; abel]
  rw [fourier_add (fun x => (-(sAdv U U x) + ν • (∑ j : Fin 3, sD (sD U j) j x)) +
      -(sGrad (fun y => π (y,t)) x)) (fun x => h (x,t)) (by fun_prop) hHs.continuous,
    fourier_add (fun x => -(sAdv U U x) + ν • (∑ j : Fin 3, sD (sD U j) j x))
      (fun x => -(sGrad (fun y => π (y,t)) x)) (by fun_prop) hG.continuous.neg,
    fourier_add (fun x => -(sAdv U U x)) (fun x => ν • (∑ j : Fin 3, sD (sD U j) j x))
      hA.continuous.neg (hL.continuous.const_smul ν), fourier_neg, fourier_neg,
    fourier_smul, lap_coef U hUs hUp k, smul_smul]
  congr 1
  rw [sub_eq_add_neg]
  congr 2
  push_cast; ring_nf

end EnergyInfra2

section ForcingBudget
open Filter Topology
open scoped BigOperators
                                                                

section stepE_TowerAlgebra
set_option linter.unusedSectionVars false
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

def stepE_S (Q : ℕ → ℕ → Frequency → ℝ → G) : ℕ → ℕ → Frequency → ℝ → G :=
  fun m j k t => Q (m+1) j k t + Q m (j+1) k t

structure stepE_PT (Q : ℕ → ℕ → Frequency → ℝ → G) : Prop where
  deriv : ∀ m j k, ∀ t ∈ times, HasDerivWithinAt (Q m j k) (Q (m+1) j k t + Q m (j+1) k t) times t
  bound : ∀ m j p : ℕ, ∃ C, ∀ k, ∀ t ∈ times, lambda k ^ p * ‖Q m j k t‖ ≤ C

theorem stepE_PT_S {Q : ℕ → ℕ → Frequency → ℝ → G} (hQ : stepE_PT Q) : stepE_PT (stepE_S Q) := by
  constructor
  · intro m j k t ht
    have h := (hQ.deriv (m+1) j k t ht).add (hQ.deriv m (j+1) k t ht)
    convert h using 1
    all_goals rfl
  · intro m j p
    obtain ⟨C1, h1⟩ := hQ.bound (m+1) j p
    obtain ⟨C2, h2⟩ := hQ.bound m (j+1) p
    refine ⟨C1 + C2, fun k t ht => ?_⟩
    have := norm_add_le (Q (m+1) j k t) (Q m (j+1) k t)
    have hp := pow_nonneg (lambda_pos k).le p
    calc lambda k ^ p * ‖stepE_S Q m j k t‖
        ≤ lambda k ^ p * (‖Q (m+1) j k t‖ + ‖Q m (j+1) k t‖) := mul_le_mul_of_nonneg_left this hp
      _ ≤ C1 + C2 := by rw [mul_add]; linarith [h1 k t ht, h2 k t ht]

theorem stepE_PT_iter (n : ℕ) : ∀ Q : ℕ → ℕ → Frequency → ℝ → G, stepE_PT Q →
    stepE_PT (stepE_S^[n] Q) := by
  induction n with
  | zero => intro Q hQ; exact hQ
  | succ n ih => intro Q hQ; rw [Function.iterate_succ_apply]; exact ih _ (stepE_PT_S hQ)

theorem stepE_PT_tower {Q : ℕ → ℕ → Frequency → ℝ → G} (hQ : stepE_PT Q) :
    Tower (fun n => stepE_S^[n] Q 0 0) := by
  constructor
  · intro n k t ht
    have h := (stepE_PT_iter n Q hQ).deriv 0 0 k t ht
    rw [Function.iterate_succ_apply']; exact h
  · intro n p; exact (stepE_PT_iter n Q hQ).bound 0 0 p

theorem stepE_PT_mul (μ : ℕ → Frequency → ℝ → ℂ)
    (hμd : ∀ m k, ∀ t ∈ times, HasDerivWithinAt (μ m k) (μ (m+1) k t) times t)
    (hμb : ∀ m, ∃ M, 0 ≤ M ∧ ∀ k, ∀ t ∈ times, ‖μ m k t‖ ≤ M * lambda k ^ m)
    {D : ℕ → Frequency → ℝ → G} (hD : Tower D) :
    stepE_PT (fun m j k t => μ m k t • D j k t) := by
  constructor
  · intro m j k t ht
    have h := (hμd m k t ht).smul (hD.deriv j k t ht)
    convert h using 1
    rw [add_comm]
  · intro m j p
    obtain ⟨M, hM0, hM⟩ := hμb m
    obtain ⟨C, hC⟩ := hD.bound j (p+m)
    refine ⟨M * C, fun k t ht => ?_⟩
    have hl := (lambda_pos k).le
    rw [norm_smul]
    have h1 := hM k t ht
    have h2 := hC k t ht
    calc lambda k ^ p * (‖μ m k t‖ * ‖D j k t‖)
        ≤ lambda k ^ p * ((M * lambda k ^ m) * ‖D j k t‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (pow_nonneg hl _)
      _ = M * (lambda k ^ (p+m) * ‖D j k t‖) := by ring
      _ ≤ M * C := mul_le_mul_of_nonneg_left h2 hM0

                                                  
def stepE_mulTower (μ : ℕ → Frequency → ℝ → ℂ) (D : ℕ → Frequency → ℝ → G) :
    ℕ → Frequency → ℝ → G :=
  fun n => stepE_S^[n] (fun m j k t => μ m k t • D j k t) 0 0

theorem stepE_mulTower_tower (μ : ℕ → Frequency → ℝ → ℂ)
    (hμd : ∀ m k, ∀ t ∈ times, HasDerivWithinAt (μ m k) (μ (m+1) k t) times t)
    (hμb : ∀ m, ∃ M, 0 ≤ M ∧ ∀ k, ∀ t ∈ times, ‖μ m k t‖ ≤ M * lambda k ^ m)
    {D : ℕ → Frequency → ℝ → G} (hD : Tower D) : Tower (stepE_mulTower μ D) :=
  stepE_PT_tower (stepE_PT_mul μ hμd hμb hD)

theorem stepE_mulTower_zero (μ : ℕ → Frequency → ℝ → ℂ) (D : ℕ → Frequency → ℝ → G) (k : Frequency)
    (t : ℝ) : stepE_mulTower μ D 0 k t = μ 0 k t • D 0 k t := rfl

                                           
def stepE_cmul (κ : Frequency → ℂ) (D : ℕ → Frequency → ℝ → G) : ℕ → Frequency → ℝ → G :=
  fun n k t => κ k • D n k t

theorem stepE_cmul_tower (κ : Frequency → ℂ) (q : ℕ) (K : ℝ) (hK0 : 0 ≤ K)
    (hκ : ∀ k, ‖κ k‖ ≤ K * lambda k ^ q) {D : ℕ → Frequency → ℝ → G} (hD : Tower D) :
    Tower (stepE_cmul κ D) := by
  constructor
  · intro n k t ht; exact (hD.deriv n k t ht).const_smul (κ k)
  · intro n p
    obtain ⟨C, hC⟩ := hD.bound n (p+q)
    refine ⟨K * C, fun k t ht => ?_⟩
    have hl := (lambda_pos k).le
    unfold stepE_cmul
    rw [norm_smul]
    calc lambda k ^ p * (‖κ k‖ * ‖D n k t‖)
        ≤ lambda k ^ p * ((K * lambda k ^ q) * ‖D n k t‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hκ k) (norm_nonneg _)) (pow_nonneg hl _)
      _ = K * (lambda k ^ (p+q) * ‖D n k t‖) := by ring
      _ ≤ K * C := mul_le_mul_of_nonneg_left (hC k t ht) hK0

end stepE_TowerAlgebra

                                                        
def stepE_lerT (D : ℕ → Frequency → ℝ → CSpace) : ℕ → Frequency → ℝ → CSpace :=
  fun n k t => lerayMode k (D n k t)

theorem stepE_lerT_tower {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) : Tower (stepE_lerT D) := by
  constructor
  · intro n k t ht
    exact ((lerayMode k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hD.deriv n k t ht)
  · intro n p
    obtain ⟨C, hC⟩ := hD.bound n p
    refine ⟨C, fun k t ht => ?_⟩
    have h : ‖lerayMode k (D n k t)‖ ≤ ‖D n k t‖ := lerayLinear_norm_le k _
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (lambda_pos k).le _)).trans (hC k t ht)

                        

theorem stepE_chi_iter_bound (m : ℕ) : ∃ B, 0 ≤ B ∧ ∀ s, |iteratedDeriv m chi s| ≤ B := by
  cases m with
  | zero =>
    refine ⟨1, zero_le_one, fun s => ?_⟩
    simp only [iteratedDeriv_zero]
    have := chi_bounds s
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  | succ m =>
    have hcs : HasCompactSupport (deriv chi) := by
      apply HasCompactSupport.intro (isCompact_Icc (a := (1/2 : ℝ)) (b := 1))
      intro x hx
      apply deriv_chi_zero_outside
      by_contra h
      push_neg at h
      exact hx ⟨h.1, h.2⟩
    have hit : ∀ n : ℕ, HasCompactSupport (deriv^[n] (deriv chi)) := by
      intro n
      induction n with
      | zero => exact hcs
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.deriv
    have hcont : Continuous (iteratedDeriv (m+1) chi) :=
      chi_contDiff.continuous_iteratedDeriv (m+1) (by exact_mod_cast le_top)
    have hsupp : HasCompactSupport (iteratedDeriv (m+1) chi) := by
      rw [iteratedDeriv_succ', iteratedDeriv_eq_iterate]; exact hit m
    obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
    refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
    have := hC s
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

                                  
def stepE_cAchain (W : ℝ) : ℕ → Frequency → ℝ → ℂ :=
  fun m _ t => ((W ^ m / W * iteratedDeriv m chi (W * t) : ℝ) : ℂ)

theorem stepE_cAchain_deriv (W : ℝ) (m : ℕ) (k : Frequency) (t : ℝ) :
    HasDerivAt (stepE_cAchain W m k) (stepE_cAchain W (m+1) k t) t := by
  have hd : Differentiable ℝ (iteratedDeriv m chi) :=
    chi_contDiff.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top _)
  have h1 : HasDerivAt (iteratedDeriv m chi) (iteratedDeriv (m+1) chi (W*t)) (W*t) := by
    rw [iteratedDeriv_succ]; exact (hd (W*t)).hasDerivAt
  have h2 : HasDerivAt (fun s => W * s) W t := by simpa using (hasDerivAt_id t).const_mul W
  have h3 := ((h1.comp t h2).const_mul (W ^ m / W)).ofReal_comp
  unfold stepE_cAchain
  convert h3 using 1
  · funext s; simp [Function.comp]
  · congr 1; rw [pow_succ]; ring

theorem stepE_cAchain_bound (W : ℝ) (hW : 0 < W) (m : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ k, ∀ t ∈ times, ‖stepE_cAchain W m k t‖ ≤ M * lambda k ^ m := by
  obtain ⟨B, hB0, hB⟩ := stepE_chi_iter_bound m
  refine ⟨W ^ m / W * B, by positivity, fun k t _ => ?_⟩
  unfold stepE_cAchain
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < W ^ m / W)]
  have hl : 1 ≤ lambda k ^ m := one_le_pow₀ (one_le_lambda' k)
  calc W ^ m / W * |iteratedDeriv m chi (W * t)| ≤ W ^ m / W * B :=
        mul_le_mul_of_nonneg_left (hB _) (by positivity)
    _ ≤ W ^ m / W * B * lambda k ^ m := le_mul_of_one_le_right (by positivity) hl

                                                              
def stepE_expchain (a : Frequency → ℝ) (t0 : ℝ) : ℕ → Frequency → ℝ → ℂ :=
  fun m k t => (Complex.I * (a k : ℂ)) ^ m * Complex.exp (Complex.I * (a k : ℂ) * ((t : ℂ) - t0))

theorem stepE_expchain_deriv (a : Frequency → ℝ) (t0 : ℝ) (m : ℕ) (k : Frequency) (t : ℝ) :
    HasDerivAt (stepE_expchain a t0 m k) (stepE_expchain a t0 (m+1) k t) t := by
  have h0 : HasDerivAt (fun s : ℝ => ((s : ℂ) - t0)) 1 t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).sub_const (t0 : ℂ)
  have h1 := ((h0.const_mul (Complex.I * (a k : ℂ))).cexp).const_mul ((Complex.I * (a k : ℂ)) ^ m)
  unfold stepE_expchain
  convert h1 using 1
  ring

theorem stepE_expchain_bound (a : Frequency → ℝ) (t0 K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ K * lambda k) (m : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ k, ∀ t ∈ times, ‖stepE_expchain a t0 m k t‖ ≤ M * lambda k ^ m := by
  refine ⟨K ^ m, by positivity, fun k t _ => ?_⟩
  unfold stepE_expchain
  have he : Complex.I * (a k : ℂ) * ((t : ℂ) - t0) = ((a k * (t - t0) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha k) m


                                                             

def stepE_a (W : ℝ) (k : Frequency) : ℝ := W * thetaL k Statement.driftDirection
def stepE_t0 (W : ℝ) : ℝ := 1/(2*W) - rhoPrim W (1/(2*W))
def stepE_DA (W : ℝ) (f : Velocity) : ℕ → Frequency → ℝ → CSpace :=
  stepE_mulTower (stepE_cAchain W)
    (stepE_mulTower (stepE_expchain (stepE_a W) (stepE_t0 W)) (forceTower f))

theorem stepE_thetaL_neg (k : Frequency) (v : Space) : thetaL (-k) v = - thetaL k v := by
  rw [thetaL_apply, thetaL_apply]
  simp [Finset.sum_neg_distrib]

theorem stepE_thetaL_bound (k : Frequency) (v : Space) :
    |thetaL k v| ≤ 6 * Real.pi * ‖v‖ * lambda k := by
  have h1 : |thetaL k v| ≤ ‖thetaL k‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact (thetaL k).le_opNorm _
  have h2 := norm_thetaL_le k
  calc |thetaL k v| ≤ 6 * Real.pi * lambda k * ‖v‖ :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ = _ := by ring

theorem stepE_DA_tower (W : ℝ) (hW : 0 < W) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    Tower (stepE_DA W f) := by
  apply stepE_mulTower_tower
  · intro m k t _; exact (stepE_cAchain_deriv W m k t).hasDerivWithinAt
  · intro m; exact stepE_cAchain_bound W hW m
  · apply stepE_mulTower_tower
    · intro m k t _; exact (stepE_expchain_deriv _ _ m k t).hasDerivWithinAt
    · intro m
      apply stepE_expchain_bound _ _ (W * (6 * Real.pi * ‖Statement.driftDirection‖)) (by positivity)
      intro k
      unfold stepE_a
      rw [abs_mul, abs_of_pos hW]
      calc W * |thetaL k Statement.driftDirection|
          ≤ W * (6 * Real.pi * ‖Statement.driftDirection‖ * lambda k) :=
            mul_le_mul_of_nonneg_left (stepE_thetaL_bound k _) hW.le
        _ = _ := by ring
    · exact forceTower_tower f hf

theorem stepE_DA_zero (W : ℝ) (f : Velocity) (k : Frequency) (t : ℝ) :
    stepE_DA W f 0 k t = ((cA W t : ℝ) : ℂ) •
      (Complex.exp (Complex.I * (stepE_a W k : ℂ) * ((t : ℂ) - stepE_t0 W)) • forceTower f 0 k t) := by
  show (((W ^ 0 / W * iteratedDeriv 0 chi (W * t) : ℝ) : ℂ)) •
      (((Complex.I * (stepE_a W k : ℂ)) ^ 0 *
        Complex.exp (Complex.I * (stepE_a W k : ℂ) * ((t : ℂ) - stepE_t0 W))) • forceTower f 0 k t) = _
  rw [pow_zero, pow_zero, one_mul, iteratedDeriv_zero]
  congr 2
  unfold cA; ring

theorem stepE_char_add (k : Frequency) (x y : Space) :
    A2.character k (coordinates (x + y)) =
      A2.character k (coordinates x) * A2.character k (coordinates y) := by
  unfold A2.character A2.phase
  rw [← Complex.exp_add]
  congr 1
  simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  push_cast; ring

theorem stepE_char_theta (k : Frequency) (y : Space) :
    A2.character k (coordinates y) = Complex.exp (((thetaL k y : ℝ) : ℂ) * Complex.I) := by
  unfold A2.character A2.phase
  rw [thetaL_apply]
  rfl

theorem stepE_rhoPrim_tail (W t : ℝ) (hW : 0 < W) (ht : 1/(2*W) ≤ t) :
    rhoPrim W t = rhoPrim W (1/(2*W)) + (t - 1/(2*W)) := by
  unfold rhoPrim
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => rho (W*s)) volume a b :=
    fun a b => (rhoScaled_continuous W).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/(2*W))) (hi (1/(2*W)) t)]
  congr 1
  have : (∫ s in (1/(2*W))..t, rho (W*s)) = ∫ s in (1/(2*W))..t, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    apply rho_one_of
    have h1 : W * (1/(2*W)) ≤ W * s := mul_le_mul_of_nonneg_left hs.1 hW.le
    have h2 : W * (1/(2*W)) = 1/2 := by field_simp
    linarith
  rw [this, intervalIntegral.integral_const]; simp

theorem stepE_phase_eq (W : ℝ) (hW : 0 < W) (k : Frequency) (t : ℝ) :
    ((cA W t : ℝ) : ℂ) * A2.character k (coordinates (Ys W t)) =
      ((cA W t : ℝ) : ℂ) * Complex.exp (Complex.I * (stepE_a W k : ℂ) * ((t : ℂ) - stepE_t0 W)) := by
  by_cases hc : W * t ≤ 1/2
  · have : cA W t = 0 := by unfold cA; rw [chi_zero_of _ hc]; simp
    rw [this]; simp
  · push_neg at hc
    have ht : 1/(2*W) ≤ t := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hr := stepE_rhoPrim_tail W t hW ht
    congr 1
    rw [stepE_char_theta]
    congr 1
    unfold Ys stepE_a stepE_t0
    rw [map_smul, smul_eq_mul, hr]
    push_cast; ring

theorem stepE_responseA_series (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f)
    (z : SpaceTime) (hz : z ∈ domain) :
    responseA ν f z = realifyCLM (fseries (stepE_DA (Statement.escapeSpeed ν f) f) z) := by
  obtain ⟨_, hF0, _, _, _⟩ := clay_force_core f hf
  set W := Statement.escapeSpeed ν f with hWdef
  have hW1 : 1 ≤ W := escapeSpeed_ge_one ν hν f hF0
  have hW0 : 0 < W := by linarith
  have hd : (z.1 + chosenDrift ν f z.2, z.2) ∈ domain := ⟨mem_univ _, hz.2⟩
  unfold responseA
  rw [primitive_eq f hf _ hd, chosenDrift_eq ν f z.2 hz.2, ← realifyCLM.map_smul]
  congr 1
  unfold fseries
  rw [← tsum_const_smul'']
  congr 1; funext k
  simp only
  rw [stepE_DA_zero, stepE_char_add, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hp := stepE_phase_eq W hW0 k z.2
  change ((cA W z.2 : ℝ) : ℂ) * _ = _
  linear_combination (A2.character k (coordinates z.1)) * hp

theorem stepE_DA_conj (W : ℝ) (f : Velocity) (hf : Statement.ForceAdmissible f) (t : ℝ)
    (ht : t ∈ times) : ∀ k j, stepE_DA W f 0 (-k) t j = star (stepE_DA W f 0 k t j) := by
  intro k j
  rw [stepE_DA_zero, stepE_DA_zero]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [forceTower_conj f hf 0 t ht k j]
  have he : Complex.exp (Complex.I * (stepE_a W (-k) : ℂ) * ((t : ℂ) - stepE_t0 W)) =
      star (Complex.exp (Complex.I * (stepE_a W k : ℂ) * ((t : ℂ) - stepE_t0 W))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [stepE_a, stepE_thetaL_neg, Complex.conj_ofReal, map_mul, map_sub]
  rw [he]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]


                                                                 
section stepE_SeriesField

theorem stepE_tower_summable {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (t : ℝ)
    (ht : t ∈ times) (r : ℕ) : Summable (fun k => lambda k ^ (2*r) * ‖D 0 k t‖^2) := by
  obtain ⟨C, hC⟩ := hD.bound 0 (r+3)
  have hterm : ∀ k, lambda k ^ (2*r) * ‖D 0 k t‖^2 ≤ C^2 * WeightKernel.B k := by
    intro k
    have hl0 := lambda_pos k
    have hA : 0 ≤ lambda k ^ (r+3) * ‖D 0 k t‖ := mul_nonneg (pow_nonneg hl0.le _) (norm_nonneg _)
    have hsq : (lambda k ^ (r+3) * ‖D 0 k t‖)^2 ≤ C^2 := pow_le_pow_left₀ hA (hC k t ht) 2
    have h6 : 0 < lambda k ^ 6 := pow_pos hl0 6
    have h2 : lambda k ^ (2*r) * ‖D 0 k t‖^2 ≤ C^2 * (1 / lambda k ^ 6) := by
      rw [mul_one_div, le_div_iff₀ h6]
      calc lambda k ^ (2*r) * ‖D 0 k t‖^2 * lambda k ^ 6 = (lambda k ^ (r+3) * ‖D 0 k t‖)^2 := by ring
        _ ≤ C^2 := hsq
    exact h2.trans (mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) (sq_nonneg C))
  exact (WeightKernel.B_hasSum.summable.mul_left (C^2)).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _)) hterm

theorem stepE_fseries_summable {D : ℕ → Frequency → ℝ → CSpace} (hD : Tower D) (z : SpaceTime)
    (hz : z ∈ domain) : Summable (fun k => A2.character k (coordinates z.1) • D 0 k z.2) := by
  obtain ⟨C, _, hC⟩ := hD.bB 0
  refine (WeightKernel.B_hasSum.summable.mul_left C).of_norm_bounded ?_
  intro k; rw [norm_smul, norm_character, one_mul]; exact hC k z.2 hz.2

theorem stepE_thetaL_single (k : Frequency) (j : Fin 3) :
    thetaL k (EuclideanSpace.single j 1) = 2 * Real.pi * (k j : ℝ) := by
  rw [thetaL_apply]
  simp

theorem stepE_char_periodic (k : Frequency) (x : Space) (j : Fin 3) :
    A2.character k (coordinates (x + EuclideanSpace.single j 1)) = A2.character k (coordinates x) := by
  rw [stepE_char_add, stepE_char_theta k (EuclideanSpace.single j 1), stepE_thetaL_single]
  have : Complex.exp (((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * Complex.I) = (k j : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (k j)
  rw [this, mul_one]

theorem stepE_fseries_periodic {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (D : ℕ → Frequency → ℝ → G) (x : Space) (t : ℝ) (j : Fin 3) :
    fseries D (x + EuclideanSpace.single j 1, t) = fseries D (x,t) := by
  unfold fseries; simp only [stepE_char_periodic]

variable {D : ℕ → Frequency → ℝ → CSpace} {P : Velocity}

theorem stepE_series_smooth (hD : Tower D) (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z)) :
    Smooth P :=
  (realifyCLM.contDiff.comp_contDiffOn (fseries_contDiffOn hD)).congr hP

theorem stepE_series_periodic (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z)) :
    Statement.Periodic P := by
  intro z hz j
  rw [hP z hz, hP (z.1 + EuclideanSpace.single j 1, z.2) ⟨mem_univ _, hz.2⟩, stepE_fseries_periodic]

theorem stepE_series_slice (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z)) (t : ℝ)
    (ht : t ∈ times) : (fun x => P (x,t)) = fun x => realifyCLM (fseries D (x,t)) :=
  funext fun x => hP (x,t) ⟨mem_univ _, ht⟩

theorem stepE_series_coeff (hD : Tower D) (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z))
    (t : ℝ) (ht : t ∈ times) (hs : ∀ k j, D 0 (-k) t j = star (D 0 k t j)) (k : Frequency) :
    Statement.fourierCoefficient (fun x => P (x,t)) k = D 0 k t := by
  rw [stepE_series_slice hP t ht]; exact slice_coeffs hD t ht hs k

theorem stepE_series_hnorm (hD : Tower D) (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z))
    (t : ℝ) (ht : t ∈ times) (hs : ∀ k j, D 0 (-k) t j = star (D 0 k t j)) (r : ℕ) :
    hnorm r P t = Real.sqrt (∑' k, lambda k ^ (2*r) * ‖D 0 k t‖^2) := by
  unfold hnorm Statement.sobolevNorm Statement.sobolevSquare
  simp only [stepE_series_coeff hD hP t ht hs]

theorem stepE_series_mean (hD : Tower D) (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z))
    (t : ℝ) (ht : t ∈ times) : spatialMean P t = realifyCLM (D 0 0 t) := by
  unfold spatialMean; rw [stepE_series_slice hP t ht]; exact slice_mean hD t ht

def stepE_kj (j : Fin 3) (k : Frequency) : ℂ :=
  ((thetaL k (EuclideanSpace.single j 1) : ℝ) : ℂ) * Complex.I

theorem stepE_kj_bound (j : Fin 3) (k : Frequency) :
    ‖stepE_kj j k‖ ≤ 6 * Real.pi * lambda k ^ 1 := by
  unfold stepE_kj
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, pow_one]
  have := stepE_thetaL_bound k (EuclideanSpace.single j 1)
  rwa [PiLp.norm_single, norm_one, mul_one] at this

theorem stepE_kj_conj (j : Fin 3) (k : Frequency) : stepE_kj j (-k) = star (stepE_kj j k) := by
  unfold stepE_kj
  rw [stepE_thetaL_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem stepE_cmul_conj (κ : Frequency → ℂ) (hκ : ∀ k, κ (-k) = star (κ k)) (t : ℝ)
    (hs : ∀ k j, D 0 (-k) t j = star (D 0 k t j)) :
    ∀ k j, stepE_cmul κ D 0 (-k) t j = star (stepE_cmul κ D 0 k t j) := by
  intro k j
  simp only [stepE_cmul, PiLp.smul_apply, smul_eq_mul, hκ, hs, star_mul']

theorem stepE_kj_tower (j : Fin 3) (hD : Tower D) : Tower (stepE_cmul (stepE_kj j) D) :=
  stepE_cmul_tower _ 1 (6 * Real.pi) (by positivity) (stepE_kj_bound j) hD

theorem stepE_partial_series (hD : Tower D) (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z))
    (j : Fin 3) (z : SpaceTime) (hz : z ∈ domain) :
    Statement.«partial» j P z = realifyCLM (fseries (stepE_cmul (stepE_kj j) D) z) := by
  unfold Statement.«partial» spatialDirection
  rw [direction_real_series hD P hP z hz]
  rfl

def stepE_kL (k : Frequency) : ℂ := -(((4 * Real.pi^2 * kSq k : ℝ)) : ℂ)

theorem stepE_kj_sq (k : Frequency) : ∑ j, stepE_kj j k * stepE_kj j k = stepE_kL k := by
  simp only [stepE_kj, stepE_kL, stepE_thetaL_single, kSq, Fin.sum_univ_three]
  push_cast
  linear_combination (4 * (Real.pi:ℂ)^2 * ((k 0 : ℂ)^2 + (k 1 : ℂ)^2 + (k 2 : ℂ)^2)) * Complex.I_sq

theorem stepE_kL_bound (k : Frequency) : ‖stepE_kL k‖ ≤ 1 * lambda k ^ 2 := by
  unfold stepE_kL
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := kSq_nonneg k; positivity)]
  have := kSq_le_lambda_sq k
  rw [le_div_iff₀ (by positivity)] at this
  linarith

theorem stepE_kL_conj (k : Frequency) : stepE_kL (-k) = star (stepE_kL k) := by
  unfold stepE_kL; rw [kSq_neg, star_neg, Complex.star_def, Complex.conj_ofReal]

theorem stepE_kL_tower (hD : Tower D) : Tower (stepE_cmul stepE_kL D) :=
  stepE_cmul_tower _ 2 1 zero_le_one stepE_kL_bound hD

theorem stepE_laplacian_series (hD : Tower D) (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z))
    (z : SpaceTime) (hz : z ∈ domain) :
    Statement.laplacian P z = realifyCLM (fseries (stepE_cmul stepE_kL D) z) := by
  unfold Statement.laplacian
  have h1 : ∀ j, Statement.«partial» j (Statement.«partial» j P) z =
      realifyCLM (fseries (stepE_cmul (stepE_kj j) (stepE_cmul (stepE_kj j) D)) z) := fun j =>
    stepE_partial_series (stepE_kj_tower j hD) (fun w hw => stepE_partial_series hD hP j w hw) j z hz
  simp only [h1]
  rw [← map_sum]
  congr 1
  unfold fseries
  rw [← Summable.tsum_finsetSum]
  · congr 1; funext k
    simp only [stepE_cmul, smul_smul]
    rw [← Finset.sum_smul, ← Finset.mul_sum, stepE_kj_sq]
  · intro j _
    exact stepE_fseries_summable (stepE_kj_tower j (stepE_kj_tower j hD)) z hz

theorem stepE_realify_apply (v : CSpace) (j : Fin 3) : realifyCLM v j = (v j).re := by
  simp [realifyCLM, coordinates]

theorem stepE_divergence_series (hD : Tower D) (hP : ∀ z ∈ domain, P z = realifyCLM (fseries D z))
    (hdiv : ∀ t ∈ times, ∀ k, ∑ j, stepE_kj j k * D 0 k t j = 0) (z : SpaceTime) (hz : z ∈ domain) :
    Statement.divergence P z = 0 := by
  unfold Statement.divergence
  simp only [stepE_partial_series hD hP _ z hz, stepE_realify_apply]
  have hcomp : ∀ j, fseries (stepE_cmul (stepE_kj j) D) z j =
      ∑' k, A2.character k (coordinates z.1) * (stepE_kj j k * D 0 k z.2 j) := by
    intro j
    have h := (EuclideanSpace.proj j : CSpace →L[ℂ] ℂ).map_tsum
      (stepE_fseries_summable (stepE_kj_tower j hD) z hz)
    simpa [fseries, stepE_cmul, smul_eq_mul] using h
  simp only [hcomp]
  rw [← Complex.re_sum, ← Summable.tsum_finsetSum]
  · have : ∀ k, ∑ j, A2.character k (coordinates z.1) * (stepE_kj j k * D 0 k z.2 j) = 0 := by
      intro k; rw [← Finset.mul_sum, hdiv z.2 hz.2 k, mul_zero]
    simp [this]
  · intro j _
    have h := (stepE_fseries_summable (stepE_kj_tower j hD) z hz).mapL (EuclideanSpace.proj j : CSpace →L[ℂ] ℂ)
    simpa [stepE_cmul, smul_eq_mul] using h

end stepE_SeriesField

theorem stepE_dot_leray (k : Frequency) (v : CSpace) : frequencyDot k (lerayMode k v) = 0 := by
  change frequencyDot k (lerayLinear k v) = 0
  by_cases hk : kSq k = 0
  · have hj : ∀ j, (k j : ℝ) = 0 := by
      intro j
      unfold kSq at hk
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((k i : ℝ)))).1 hk j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hj' : ∀ j, (k j : ℂ) = 0 := fun j => by exact_mod_cast hj j
    simp [frequencyDot, hj']
  · have hkC : (kSq k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hq : frequencyDot k (frequencyComplex k) = (kSq k : ℂ) := by
      simp [frequencyDot, frequencyComplex, kSq, Fin.sum_univ_succ, pow_two]
    change frequencyDot k (v - (kSq k : ℂ)⁻¹ • (frequencyDot k v • frequencyComplex k)) = 0
    rw [map_sub, map_smul, map_smul, hq]
    simp only [smul_eq_mul]
    field_simp
    ring

theorem stepE_kj_leray (k : Frequency) (v : CSpace) :
    ∑ j, stepE_kj j k * (lerayMode k v) j = 0 := by
  have hd := stepE_dot_leray k v
  have hd' : frequencyDot k (lerayMode k v) = ∑ j, (k j : ℂ) * (lerayMode k v) j := by
    simp [frequencyDot]
  rw [hd'] at hd
  simp only [stepE_kj, stepE_thetaL_single]
  calc ∑ j, ((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) * Complex.I * (lerayMode k v) j
      = (2 * Real.pi * Complex.I) * ∑ j, (k j : ℂ) * (lerayMode k v) j := by
        rw [Finset.mul_sum]; congr 1; funext j; push_cast; ring
    _ = 0 := by rw [hd, mul_zero]

theorem stepE_leray_conj (k : Frequency) (v w : CSpace) (hw : ∀ j, w j = star (v j)) (j : Fin 3) :
    lerayMode (-k) w j = star (lerayMode k v j) := by
  change lerayLinear (-k) w j = star (lerayLinear k v j)
  fin_cases j <;>
    simp [lerayLinear, frequencyDot, frequencyComplex, kSq_neg, Fin.sum_univ_succ, hw, star_mul,
      mul_comm] <;> ring


                                                                 

theorem stepE_proj_slice (X : Velocity) (t : ℝ) (hs : ContDiff ℝ ∞ (fun x => X (x,t)))
    (hp : ∀ x j, X (x + EuclideanSpace.single j 1, t) = X (x,t)) :
    (∀ k, Statement.fourierCoefficient (fun x => projectField X (x,t)) k =
      lerayMode k (Statement.fourierCoefficient (fun x => X (x,t)) k)) ∧
    Continuous (fun x => projectField X (x,t)) := by
  set g : Space → Space := fun x => X (x,t) with hg
  have hgp : ∀ x j, g (x + EuclideanSpace.single j 1) = g x := fun x j => hp x j
  set m : Frequency → CSpace := fun k => lerayMode k (Statement.fourierCoefficient g k) with hm
  have hsum : Summable (fun k => ‖(((lambda k ^ 3 : ℝ) : ℂ)) • m k‖ ^ 2) := by
    have h6 := smooth_sobolev_summable g hs hgp 3
    refine h6.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (lambda_pos k).le 3),
      mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (lerayLinear_norm_le k _) 2)
      (pow_nonneg (lambda_pos k).le _)
  set u := mkH3 m hsum with hu
  have hconj : ∀ k j, u (-k) j = star (u k j) := by
    intro k j
    show ((((lambda (-k) ^ 3 : ℝ) : ℂ)) • m (-k)) j = star (((((lambda k ^ 3 : ℝ) : ℂ)) • m k) j)
    rw [lambda_neg]
    simp only [PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    congr 1
    rw [hm]
    exact stepE_leray_conj k _ _ (fun i => coef_conj g hs.continuous k i) j
  have hrec : (fun x => projectField X (x,t)) = fun y => realify (A2.reconstruct u (coordinates y)) := by
    funext y
    unfold projectField projectedCoefficient
    rw [hu, mkH3_reconstruct]
  refine ⟨fun k => ?_, ?_⟩
  · rw [hrec, fourier_realify_reconstruct u hconj k, hu, mkH3_phys]
  · rw [hrec]
    exact realifyCLM.continuous.comp ((A2.reconstruction_continuous u).comp coordinates.continuous)

theorem stepE_proj_hnorm (X : Velocity) (t : ℝ) (hs : ContDiff ℝ ∞ (fun x => X (x,t)))
    (hp : ∀ x j, X (x + EuclideanSpace.single j 1, t) = X (x,t)) (r : ℕ) :
    Summable (fun k => lambda k ^ (2*r) *
      ‖Statement.fourierCoefficient (fun x => projectField X (x,t)) k‖^2) ∧
    hnorm r (projectField X) t ≤ hnorm r X t := by
  obtain ⟨hc, _⟩ := stepE_proj_slice X t hs hp
  have hS := smooth_sobolev_summable (fun x => X (x,t)) hs hp r
  have hle : ∀ k, lambda k ^ (2*r) * ‖Statement.fourierCoefficient (fun x => projectField X (x,t)) k‖^2 ≤
      lambda k ^ (2*r) * ‖Statement.fourierCoefficient (fun x => X (x,t)) k‖^2 := by
    intro k
    rw [hc k]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (lerayLinear_norm_le k _) 2)
      (pow_nonneg (lambda_pos k).le _)
  have hS' := hS.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _)) hle
  refine ⟨hS', ?_⟩
  unfold hnorm Statement.sobolevNorm Statement.sobolevSquare
  exact Real.sqrt_le_sqrt (hS'.tsum_le_tsum hle hS)

theorem stepE_hnorm_aesm (F : Velocity)
    (hF : ∀ k, ContinuousOn (fun t => Statement.fourierCoefficient (fun x => F (x,t)) k) times) (r : ℕ) :
    AEStronglyMeasurable (hnorm r F) (volume.restrict times) := by
  have hg : ∀ k, ContinuousOn (fun t => lambda k ^ (2*r) *
      ‖Statement.fourierCoefficient (fun x => F (x,t)) k‖^2) times :=
    fun k => continuousOn_const.mul ((hF k).norm.pow 2)
  have heq : hnorm r F = fun t => Real.sqrt ((∑' k, ENNReal.ofReal (lambda k ^ (2*r) *
      ‖Statement.fourierCoefficient (fun x => F (x,t)) k‖^2)).toReal) := by
    funext t
    unfold hnorm Statement.sobolevNorm Statement.sobolevSquare
    rw [tsum_toReal_ofReal _ (fun k => mul_nonneg (pow_nonneg (lambda_pos k).le _) (sq_nonneg _))]
  rw [heq]
  have hm : AEMeasurable (fun t => ∑' k, ENNReal.ofReal (lambda k ^ (2*r) *
      ‖Statement.fourierCoefficient (fun x => F (x,t)) k‖^2)) (volume.restrict times) :=
    AEMeasurable.ennreal_tsum (fun k =>
      ENNReal.measurable_ofReal.comp_aemeasurable ((hg k).aemeasurable measurableSet_Ici))
  exact (Real.continuous_sqrt.measurable.comp_aemeasurable hm.ennreal_toReal).aestronglyMeasurable

theorem stepE_fourier_sub (F G : Space → Space) (hF : Continuous F) (hG : Continuous G) (k : Frequency) :
    Statement.fourierCoefficient (fun x => F x - G x) k =
      Statement.fourierCoefficient F k - Statement.fourierCoefficient G k := by
  have h := fourier_add F (fun x => -G x) hF hG.neg k
  simp only [← sub_eq_add_neg] at h
  rw [h, fourier_neg, sub_eq_add_neg]

theorem stepE_slice_smooth (X : Velocity) (hX : Smooth X) (t : ℝ) (ht : t ∈ times) :
    ContDiff ℝ ∞ (fun x => X (x,t)) :=
  (show ContDiffOn ℝ ∞ X domain from hX).comp_contDiff (contDiff_id.prodMk contDiff_const)
    (fun x => (⟨mem_univ _, ht⟩ : (x,t) ∈ domain))


                                              

theorem stepE_forcing_budget (htr : ∀ u v : Velocity, GlobalForce u → GlobalForce v →
      (∀ z ∈ domain, Statement.divergence u z = 0) → ∀ t ∈ times,
      hnorm 3 (advection u v) t ≤ 8 * hnorm 3 u t * hnorm 4 v t)
    (ν : ℝ) (hν : 0 < ν) (f : Velocity) (hf : Statement.ForceAdmissible f) :
    IntegrableOn (qForce ν f) times ∧ IntegrableOn (beta ν f) times ∧
      (∀ t ∈ times, 0 ≤ qForce ν f t ∧ 0 ≤ beta ν f t) ∧
      (∫ t in times, qForce ν f t) ≤ Statement.responseBudget ν f / Statement.escapeSpeed ν f ∧
      (∫ t in times, beta ν f t) ≤
        20 * Statement.primitiveConstant * Statement.forceSize f / Statement.escapeSpeed ν f := by
  obtain ⟨hAG, hBG, _, hAb, hBint, hBbound⟩ := drift_response_core ν hν f hf
  obtain ⟨_, hF0, _, _, _⟩ := clay_force_core f hf
  set W := Statement.escapeSpeed ν f with hWdef
  set D := Statement.primitiveConstant with hDdef
  set F := Statement.forceSize f with hFdef
  have hW1 : 1 ≤ W := escapeSpeed_ge_one ν hν f hF0
  have hW0 : 0 < W := by linarith
  have hD0 : 0 ≤ D := by
    rw [hDdef]; unfold Statement.primitiveConstant Statement.directionLength; positivity
  have hmem : ∀ t ∈ times, ∀ x : Space, (x,t) ∈ domain := fun t ht x => ⟨mem_univ _, ht⟩
                                                          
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
  have hcG : GlobalForce c := ⟨hcs, hcp, hcm⟩
  have hdiv : ∀ z ∈ domain, Statement.divergence c z = 0 :=
    stepE_divergence_series hDc hc (fun t _ k => stepE_kj_leray k _)
  have hcA : ∀ r : ℕ, ∀ t ∈ times, hnorm r c t ≤ hnorm r (responseA ν f) t := by
    intro r t ht
    rw [stepE_series_hnorm hDc hc t ht (hcc t ht), stepE_series_hnorm hDA hA t ht (hAc t ht)]
    apply Real.sqrt_le_sqrt
    have hle : ∀ k, lambda k ^ (2*r) * ‖Dc 0 k t‖^2 ≤ lambda k ^ (2*r) * ‖DA 0 k t‖^2 := fun k =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (lerayLinear_norm_le k _) 2)
        (pow_nonneg (lambda_pos k).le _)
    exact (stepE_tower_summable hDc t ht r).tsum_le_tsum hle (stepE_tower_summable hDA t ht r)
                                   
  have hLT : Tower (stepE_cmul stepE_kL Dc) := stepE_kL_tower hDc
  have hL : ∀ z ∈ domain, Statement.laplacian c z = realifyCLM (fseries (stepE_cmul stepE_kL Dc) z) :=
    stepE_laplacian_series hDc hc
  have hLc : ∀ t ∈ times, ∀ k j, stepE_cmul stepE_kL Dc 0 (-k) t j =
      star (stepE_cmul stepE_kL Dc 0 k t j) :=
    fun t ht => stepE_cmul_conj stepE_kL stepE_kL_conj t (hcc t ht)
  have hLs : Smooth (Statement.laplacian c) := stepE_series_smooth hLT hL
  have hLp : Statement.Periodic (Statement.laplacian c) := stepE_series_periodic hL
  have hLn : ∀ t ∈ times, hnorm 3 (Statement.laplacian c) t ≤ hnorm 5 c t := by
    intro t ht
    rw [stepE_series_hnorm hLT hL t ht (hLc t ht) 3, stepE_series_hnorm hDc hc t ht (hcc t ht) 5]
    apply Real.sqrt_le_sqrt
    have hle : ∀ k, lambda k ^ (2*3) * ‖stepE_cmul stepE_kL Dc 0 k t‖^2 ≤
        lambda k ^ (2*5) * ‖Dc 0 k t‖^2 := by
      intro k
      have hb := stepE_kL_bound k
      rw [one_mul] at hb
      have hl := (lambda_pos k).le
      show lambda k ^ (2*3) * ‖stepE_kL k • Dc 0 k t‖^2 ≤ _
      rw [norm_smul, mul_pow]
      calc lambda k ^ (2*3) * (‖stepE_kL k‖^2 * ‖Dc 0 k t‖^2)
          ≤ lambda k ^ (2*3) * ((lambda k ^ 2)^2 * ‖Dc 0 k t‖^2) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hl _)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)
        _ = lambda k ^ (2*5) * ‖Dc 0 k t‖^2 := by ring
    exact (stepE_tower_summable hLT t ht 3).tsum_le_tsum hle (stepE_tower_summable hDc t ht 5)
                       
  set V := advection c c with hVdef
  have hVs : Smooth V := by
    rw [hVdef]
    unfold advection Statement.derivative
    exact (hcs.fderivWithin domain_unique (m := ∞) (by simp)).clm_apply
      ((show ContDiffOn ℝ ∞ c domain from hcs).prodMk contDiffOn_const)
  have hVp : ∀ t ∈ times, ∀ x j, V (x + EuclideanSpace.single j 1, t) = V (x,t) := by
    intro t ht x j
    have hshift : ∀ w : SpaceTime, w + (EuclideanSpace.single j 1, (0:ℝ)) =
        (w.1 + EuclideanSpace.single j 1, w.2) := by intro w; ext <;> simp
    have hfd := fderivWithin_periodic domain domain_unique (EuclideanSpace.single j 1, (0:ℝ))
      (fun w hw => by rw [hshift]; exact ⟨mem_univ _, hw.2⟩) c
      ((show ContDiffOn ℝ ∞ c domain from hcs).differentiableOn (by simp))
      (fun w hw => by rw [hshift]; exact hcp w hw j) (x,t) (hmem t ht x)
    rw [hshift] at hfd
    rw [hVdef]
    unfold advection Statement.derivative
    rw [hfd, hcp (x,t) (hmem t ht x) j]
  have hadv : ∀ t ∈ times, hnorm 3 V t ≤ 8 * hnorm 3 c t * hnorm 4 c t :=
    htr c c hcG hcG hdiv
  have hBp : ∀ t ∈ times, ∀ x j, responseB ν f (x + EuclideanSpace.single j 1, t) = responseB ν f (x,t) :=
    fun t ht x j => hBG.periodic (x,t) (hmem t ht x) j
                                            
  have hslice : ∀ t ∈ times,
      (∀ k, Statement.fourierCoefficient (fun x => responseForce ν f (x,t)) k =
        (ν : ℂ) • (stepE_kL k • Dc 0 k t) +
          lerayMode k (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k) +
          -(lerayMode k (Statement.fourierCoefficient (fun x => V (x,t)) k))) ∧
      qForce ν f t ≤ ν * hnorm 3 (Statement.laplacian c) t + hnorm 3 (projectField (responseB ν f)) t +
        hnorm 3 (projectField V) t := by
    intro t ht
    set L : Space → Space := fun x => Statement.laplacian c (x,t) with hLdef
    set PB : Space → Space := fun x => projectField (responseB ν f) (x,t) with hPBdef
    set PV : Space → Space := fun x => projectField V (x,t) with hPVdef
    have hLsl : ContDiff ℝ ∞ L := stepE_slice_smooth _ hLs t ht
    have hLper : ∀ x j, L (x + EuclideanSpace.single j 1) = L x := fun x j => hLp (x,t) (hmem t ht x) j
    obtain ⟨hPBc, hPBcont⟩ := stepE_proj_slice (responseB ν f) t (stepE_slice_smooth _ hBG.smooth t ht)
      (hBp t ht)
    obtain ⟨hPBs, _⟩ := stepE_proj_hnorm (responseB ν f) t (stepE_slice_smooth _ hBG.smooth t ht)
      (hBp t ht) 3
    obtain ⟨hPVc, hPVcont⟩ := stepE_proj_slice V t (stepE_slice_smooth _ hVs t ht) (hVp t ht)
    obtain ⟨hPVs, _⟩ := stepE_proj_hnorm V t (stepE_slice_smooth _ hVs t ht) (hVp t ht) 3
    set F1 : Space → Space := fun x => ν • L x with hF1def
    set F3 : Space → Space := fun x => -(PV x) with hF3def
    have hF1c : Continuous F1 := hLsl.continuous.const_smul ν
    have hF1s := smooth_sobolev_summable F1 (hLsl.const_smul ν)
      (fun x j => by simp only [hF1def]; rw [hLper]) 3
    have hF3coef : ∀ k, Statement.fourierCoefficient F3 k = -Statement.fourierCoefficient PV k :=
      fun k => fourier_neg PV k
    have hF3s : Summable (fun k => lambda k ^ (2*3) * ‖Statement.fourierCoefficient F3 k‖^2) := by
      simp only [hF3coef, norm_neg]; exact hPVs
    have hF3n : Statement.sobolevNorm 3 F3 = Statement.sobolevNorm 3 PV := by
      unfold Statement.sobolevNorm Statement.sobolevSquare
      simp only [hF3coef, norm_neg]
    have heq : (fun x => responseForce ν f (x,t)) = fun x => (F1 x + PB x) + F3 x := by
      funext x; exact sub_eq_add_neg _ _
    have h12 := sobolevNorm_add_le F1 PB hF1c hPBcont 3 hF1s hPBs
    have h123 := sobolevNorm_add_le (fun x => F1 x + PB x) F3 (hF1c.add hPBcont) hPVcont.neg 3 h12.1 hF3s
    refine ⟨fun k => ?_, ?_⟩
    · have e1 := fourier_add (fun x => F1 x + PB x) F3 (hF1c.add hPBcont) hPVcont.neg k
      have e2 := fourier_add F1 PB hF1c hPBcont k
      have e3 := fourier_smul L ν k
      try simp only at e1
      try simp only at e2
      try simp only at e3
      rw [heq, e1, e2, hF3coef, hPBc k, hPVc k, hF1def, e3, hLdef,
        stepE_series_coeff hLT hL t ht (hLc t ht) k]
      rfl
    · have hF1n : Statement.sobolevNorm 3 F1 = ν * hnorm 3 (Statement.laplacian c) t := by
        rw [hF1def, sobolevNorm_smul, abs_of_pos hν]; rfl
      show Statement.sobolevNorm 3 (fun x => responseForce ν f (x,t)) ≤ _
      rw [heq]
      calc Statement.sobolevNorm 3 (fun x => (F1 x + PB x) + F3 x)
          ≤ Statement.sobolevNorm 3 (fun x => F1 x + PB x) + Statement.sobolevNorm 3 F3 := h123.2
        _ ≤ Statement.sobolevNorm 3 F1 + Statement.sobolevNorm 3 PB + Statement.sobolevNorm 3 F3 := by
            linarith [h12.2]
        _ = _ := by rw [hF1n, hF3n]; rfl
                     
  have hnn : ∀ (r : ℕ) (X : Velocity) (t : ℝ), 0 ≤ hnorm r X t := fun r X t => Real.sqrt_nonneg _
  have hA3 : ∀ t ∈ times, hnorm 3 (responseA ν f) t ≤ D * F / W := fun t ht => (hAb 3 (by norm_num)).1 t ht
  set K : ℝ := 8 * (D * F / W) with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; have := hF0; positivity
  set g : ℝ → ℝ := fun t => ν * hnorm 5 (responseA ν f) t + hnorm 3 (responseB ν f) t +
    K * hnorm 4 (responseA ν f) t with hgdef
  have hqg : ∀ t ∈ times, qForce ν f t ≤ g t := by
    intro t ht
    have h1 := (hslice t ht).2
    have hL5 := (hLn t ht).trans (hcA 5 t ht)
    have hPB := (stepE_proj_hnorm (responseB ν f) t (stepE_slice_smooth _ hBG.smooth t ht)
      (hBp t ht) 3).2
    have hPV := (stepE_proj_hnorm V t (stepE_slice_smooth _ hVs t ht) (hVp t ht) 3).2
    have hV := hadv t ht
    have hc3 := (hcA 3 t ht).trans (hA3 t ht)
    have hc4 := hcA 4 t ht
    have hprod : 8 * hnorm 3 c t * hnorm 4 c t ≤ K * hnorm 4 (responseA ν f) t := by
      rw [hKdef]
      have := mul_le_mul hc3 hc4 (hnn 4 c t) (by have := hF0; positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_left hL5 hν.le
    simp only [hgdef]
    linarith
                                    
  have hqm : AEStronglyMeasurable (qForce ν f) (volume.restrict times) := by
    unfold qForce
    apply stepE_hnorm_aesm
    intro k
    have hBk := coef_continuousOn (responseB ν f) hBG.smooth.continuousOn (fun _ => 0) continuousOn_const k
    have hVk := coef_continuousOn V hVs.continuousOn (fun _ => 0) continuousOn_const k
    simp only [sub_zero] at hBk hVk
    have hcont : ContinuousOn (fun t => (ν : ℂ) • (stepE_kL k • Dc 0 k t) +
        lerayMode k (Statement.fourierCoefficient (fun x => responseB ν f (x,t)) k) +
        -(lerayMode k (Statement.fourierCoefficient (fun x => V (x,t)) k))) times :=
      ((((hDc.contOn 0 k).const_smul (stepE_kL k)).const_smul (ν : ℂ)).add
        ((lerayMode k).continuous.comp_continuousOn hBk)).add
        ((lerayMode k).continuous.comp_continuousOn hVk).neg
    exact hcont.congr (fun t ht => (hslice t ht).1 k)
  have hA5i := (hAb 5 (by norm_num)).2.1
  have hA4i := (hAb 4 (by norm_num)).2.1
  have hgi : IntegrableOn g times :=
    ((hA5i.const_mul ν).add hBint).add (hA4i.const_mul K)
  have hqi : IntegrableOn (qForce ν f) times := by
    refine hgi.mono' hqm ?_
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ qForce ν f t from hnn _ _ _)]; exact hqg t ht
  have hbm : AEStronglyMeasurable (beta ν f) (volume.restrict times) :=
    (hnorm_aesm c hcs.continuousOn 4).const_mul 20
  have hbg : ∀ t ∈ times, beta ν f t ≤ 20 * hnorm 4 (responseA ν f) t := fun t ht =>
    mul_le_mul_of_nonneg_left (hcA 4 t ht) (by norm_num)
  have hbi : IntegrableOn (beta ν f) times := by
    refine (hA4i.const_mul 20).mono' hbm ?_
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold beta; have := hnn 4 c t; positivity)]
    exact hbg t ht
  refine ⟨hqi, hbi, fun t _ => ⟨hnn _ _ _, by unfold beta; have := hnn 4 c t; positivity⟩, ?_, ?_⟩
  · have hle := setIntegral_mono_on hqi hgi measurableSet_Ici hqg
    have hgint : (∫ t in times, g t) = ν * (∫ t in times, hnorm 5 (responseA ν f) t) +
        (∫ t in times, hnorm 3 (responseB ν f) t) + K * (∫ t in times, hnorm 4 (responseA ν f) t) := by
      have i1 : Integrable (fun t => ν * hnorm 5 (responseA ν f) t) (volume.restrict times) :=
        hA5i.const_mul ν
      have i2 : Integrable (fun t => hnorm 3 (responseB ν f) t) (volume.restrict times) := hBint
      have i3 : Integrable (fun t => K * hnorm 4 (responseA ν f) t) (volume.restrict times) :=
        hA4i.const_mul K
      have i12 : Integrable (fun t => ν * hnorm 5 (responseA ν f) t + hnorm 3 (responseB ν f) t)
        (volume.restrict times) := i1.add i2
      simp only [hgdef]
      rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
    have h5 := (hAb 5 (by norm_num)).2.2
    have h4 := (hAb 4 (by norm_num)).2.2
    have e1 := mul_le_mul_of_nonneg_left h5 hν.le
    have e2 := mul_le_mul_of_nonneg_left h4 hK0
    have hsq : (D * F / W) * (D * F / W) ≤ D^2 * F^2 / W := by
      rw [div_mul_div_comm, show D * F * (D * F) = D^2 * F^2 by ring]
      apply div_le_div_of_nonneg_left (by have := hF0; positivity) hW0
      nlinarith
    have hfin : ν * (D * F / W) + (1 + 2 * D) * F / W + K * (D * F / W) ≤
        Statement.responseBudget ν f / W := by
      have e : Statement.responseBudget ν f / W =
          ν * (D * F / W) + (1 + 2 * D) * F / W + 8 * (D^2 * F^2 / W) := by
        unfold Statement.responseBudget
        rw [← hDdef, ← hFdef]
        field_simp
        ring
      rw [e, hKdef]
      nlinarith
    linarith
  · have hle := setIntegral_mono_on hbi (hA4i.const_mul 20) measurableSet_Ici hbg
    rw [integral_const_mul] at hle
    have h4 := (hAb 4 (by norm_num)).2.2
    have : 20 * D * F / W = 20 * (D * F / W) := by ring
    rw [this]
    linarith



end ForcingBudget

end JustCheckin.A3
