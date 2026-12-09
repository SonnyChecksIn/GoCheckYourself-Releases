/-
weak-class part, 28 Oct 2026. GCY.
Product test functions g0(x0) g1(x1) g2(x2) on R³, their partial derivatives and integrals (Fubini), a
one-dimensional bump supported in [1/16, 3/16], and the one-dimensional integrals needed by the witness
computations: integrals of derivatives vanish, and integration by parts against sin(2πt), cos(2πt).
The trigonometric functions are the book's `CloseReadings.Witness.s`, `c` (the primitive start uses them).
-/
import ZeroExtendedCore
import InitialWitness

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakClass
open CClosures

/-! ### Product functions on R³ -/

def pf (g : Fin 3 → ℝ → ℝ) (x : R3) : ℝ := g 0 (x 0) * g 1 (x 1) * g 2 (x 2)

theorem pf_eq_prod (g : Fin 3 → ℝ → ℝ) (x : R3) : pf g x = ∏ i, g i (x i) := by
  simp [pf, Fin.prod_univ_three]

theorem pf_integral (g : Fin 3 → ℝ → ℝ) :
    ∫ x : R3, pf g x = (∫ s, g 0 s) * (∫ s, g 1 s) * (∫ s, g 2 s) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (fun y : Fin 3 → ℝ => ∏ i, g i (y i))
  have e : (fun x : R3 => pf g x)
      = fun x => (fun y : Fin 3 → ℝ => ∏ i, g i (y i)) ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm x) := by
    funext x; rw [pf_eq_prod]; rfl
  rw [e, h, integral_fintype_prod_volume_eq_prod]
  simp [Fin.prod_univ_three]

theorem hasFDerivAt_coord (x : R3) (i : Fin 3) :
    HasFDerivAt (fun y : R3 => y i) (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt

theorem hasFDerivAt_factor (h : ℝ → ℝ) (hh : Differentiable ℝ h) (x : R3) (i : Fin 3) :
    HasFDerivAt (fun y : R3 => h (y i)) (deriv h (x i) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)) x :=
  (hh (x i)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_coord x i)

theorem pf_differentiable (g : Fin 3 → ℝ → ℝ) (hg : ∀ i, Differentiable ℝ (g i)) :
    Differentiable ℝ (pf g) := fun x =>
  (((hasFDerivAt_factor (g 0) (hg 0) x 0).mul (hasFDerivAt_factor (g 1) (hg 1) x 1)).mul
    (hasFDerivAt_factor (g 2) (hg 2) x 2)).differentiableAt

theorem pf_fderiv (g : Fin 3 → ℝ → ℝ) (hg : ∀ i, Differentiable ℝ (g i)) (x : R3) (j : Fin 3) :
    fderiv ℝ (pf g) x (EuclideanSpace.single j 1) = pf (Function.update g j (deriv (g j))) x := by
  have h := ((hasFDerivAt_factor (g 0) (hg 0) x 0).mul (hasFDerivAt_factor (g 1) (hg 1) x 1)).mul
    (hasFDerivAt_factor (g 2) (hg 2) x 2)
  have h' : HasFDerivAt (pf g) _ x := h
  rw [h'.fderiv]
  fin_cases j <;> simp [pf, Function.update] <;> ring

/-- The function form of `pf_fderiv`. -/
theorem pf_fderiv_fun (g : Fin 3 → ℝ → ℝ) (hg : ∀ i, Differentiable ℝ (g i)) (j : Fin 3) :
    (fun x => fderiv ℝ (pf g) x (EuclideanSpace.single j 1))
      = pf (Function.update g j (deriv (g j))) := by
  funext x; exact pf_fderiv g hg x j

theorem coord_contDiff (i : Fin 3) : ContDiff ℝ ∞ (fun y : R3 => y i) :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff

theorem pf_contDiff (g : Fin 3 → ℝ → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) : ContDiff ℝ ∞ (pf g) := by
  have h : ∀ i, ContDiff ℝ ∞ (fun y : R3 => g i (y i)) := fun i => (hg i).comp (coord_contDiff i)
  exact ((h 0).mul (h 1)).mul (h 2)

/-! ### Supports in the box [1/16, 3/16]³ -/

/-- A function of one variable vanishing outside [1/16, 3/16]. -/
def Zb (f : ℝ → ℝ) : Prop := ∀ t, t ∉ Icc (1 / 16 : ℝ) (3 / 16) → f t = 0

theorem Zb.deriv {f : ℝ → ℝ} (hf : Zb f) : Zb (deriv f) := by
  intro t ht
  have hU : ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∀ s ∈ U, s ∉ Icc (1 / 16 : ℝ) (3 / 16) := by
    by_cases h1 : t < 1 / 16
    · exact ⟨Iio (1 / 16), isOpen_Iio, h1, fun s hs hs' => absurd hs'.1 (not_le.2 hs)⟩
    · have h2 : 3 / 16 < t := by
        by_contra h2
        exact ht ⟨not_lt.1 h1, not_lt.1 h2⟩
      exact ⟨Ioi (3 / 16), isOpen_Ioi, h2, fun s hs hs' => absurd hs'.2 (not_le.2 hs)⟩
  obtain ⟨U, hUo, htU, hUs⟩ := hU
  have hev : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hUo.mem_nhds htU] with s hs
    exact hf s (hUs s hs)
  rw [hev.deriv_eq]; simp

theorem Zb.mul_left {f : ℝ → ℝ} (hf : Zb f) (h : ℝ → ℝ) : Zb (fun t => h t * f t) := by
  intro t ht; simp [hf t ht]

theorem Zb.integrable {f : ℝ → ℝ} (hf : Zb f) (hc : Continuous f) : Integrable f :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hf)

theorem box_norm_lt (x : R3) (hx : ∀ i, x i ∈ Icc (1 / 16 : ℝ) (3 / 16)) : ‖x‖ < 1 / 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp only [mem_Icc] at h0 h1 h2
  nlinarith

theorem pf_box (g : Fin 3 → ℝ → ℝ) (hg : ∀ i, Zb (g i)) (x : R3) (hx : pf g x ≠ 0) :
    ∀ i, x i ∈ Icc (1 / 16 : ℝ) (3 / 16) := by
  intro i
  by_contra h
  apply hx
  rw [pf_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hg i (x i) h)

theorem pf_zero_off (g : Fin 3 → ℝ → ℝ) (hg : ∀ i, Zb (g i)) (x : R3)
    (hx : x ∉ Metric.closedBall (0 : R3) (1 / 2)) : pf g x = 0 := by
  by_contra h
  apply hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (box_norm_lt x (pf_box g hg x h)).le

theorem pf_continuous (g : Fin 3 → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) : Continuous (pf g) := by
  have h : ∀ i, Continuous (fun y : R3 => g i (y i)) := fun i =>
    (hg i).comp (coord_contDiff i).continuous
  exact ((h 0).mul (h 1)).mul (h 2)

theorem pf_integrable (g : Fin 3 → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) (hz : ∀ i, Zb (g i)) :
    Integrable (pf g) :=
  (pf_continuous g hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : R3) (1 / 2)) (pf_zero_off g hz))

/-! ### The one-dimensional bump and its derivatives -/

def bbump : ContDiffBump (1 / 8 : ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

def β0 (t : ℝ) : ℝ := bbump t
def β1 : ℝ → ℝ := deriv β0
def β2 : ℝ → ℝ := deriv β1
def β3 : ℝ → ℝ := deriv β2

theorem β0_smooth : ContDiff ℝ ∞ β0 := bbump.contDiff
theorem β1_smooth : ContDiff ℝ ∞ β1 := (contDiff_infty_iff_deriv.1 β0_smooth).2
theorem β2_smooth : ContDiff ℝ ∞ β2 := (contDiff_infty_iff_deriv.1 β1_smooth).2
theorem β3_smooth : ContDiff ℝ ∞ β3 := (contDiff_infty_iff_deriv.1 β2_smooth).2

theorem β0_Zb : Zb β0 := by
  intro t ht
  apply bbump.zero_of_le_dist
  show (1 / 16 : ℝ) ≤ dist t (1 / 8)
  rw [Real.dist_eq]
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem β1_Zb : Zb β1 := β0_Zb.deriv
theorem β2_Zb : Zb β2 := β1_Zb.deriv
theorem β3_Zb : Zb β3 := β2_Zb.deriv

theorem β0_nonneg (t : ℝ) : 0 ≤ β0 t := bbump.nonneg

theorem β0_center : β0 (1 / 8) = 1 :=
  bbump.one_of_mem_closedBall (Metric.mem_closedBall_self (by show (0 : ℝ) ≤ 1 / 32; norm_num))

theorem β0_int_pos : 0 < ∫ t, β0 t := bbump.integral_pos

theorem integral_deriv_zero (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hz : Zb f) :
    ∫ t, deriv f t = 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  apply integral_eq_zero_of_hasDerivAt_of_integrable (fun t => (hd t).hasDerivAt)
  · exact hz.deriv.integrable (hf.continuous_deriv (by simp))
  · exact hz.integrable hf.continuous

theorem β1_int : ∫ t, β1 t = 0 := integral_deriv_zero β0 β0_smooth β0_Zb
theorem β2_int : ∫ t, β2 t = 0 := integral_deriv_zero β1 β1_smooth β1_Zb
theorem β3_int : ∫ t, β3 t = 0 := integral_deriv_zero β2 β2_smooth β2_Zb

/-! ### Integration by parts against the trigonometric functions -/

abbrev sn : ℝ → ℝ := CloseReadings.Witness.s
abbrev cs : ℝ → ℝ := CloseReadings.Witness.c
abbrev kk : ℝ := CloseReadings.Witness.k

theorem sn_cont : Continuous sn := by
  unfold sn CloseReadings.Witness.s; fun_prop
theorem cs_cont : Continuous cs := by
  unfold cs CloseReadings.Witness.c; fun_prop

/-- `∫ u v' = - ∫ u' v` for `u` differentiable everywhere and `v` smooth, vanishing off the box. -/
theorem ibp (u u' : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (u' t) t) (huc : Continuous u)
    (hu'c : Continuous u') (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hz : Zb v) :
    ∫ t, u t * deriv v t = -∫ t, u' t * v t := by
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hv'c : Continuous (deriv v) := hv.continuous_deriv (by simp)
  apply integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => hu t)
    (fun t _ => (hvd t).hasDerivAt)
  · exact (hz.deriv.mul_left u).integrable (huc.mul hv'c)
  · exact (hz.mul_left u').integrable (hu'c.mul hv.continuous)
  · exact (hz.mul_left u).integrable (huc.mul hv.continuous)

theorem sn_hasDeriv (t : ℝ) : HasDerivAt sn (kk * cs t) t := CloseReadings.Witness.hs t
theorem cs_hasDeriv (t : ℝ) : HasDerivAt cs (-kk * sn t) t := CloseReadings.Witness.hc t

theorem int_sn_β1 : ∫ t, sn t * β1 t = -kk * ∫ t, cs t * β0 t := by
  have := ibp sn (fun t => kk * cs t) sn_hasDeriv sn_cont (continuous_const.mul cs_cont) β0 β0_smooth
    β0_Zb
  rw [show (fun t => sn t * β1 t) = fun t => sn t * deriv β0 t from rfl, this]
  simp_rw [mul_assoc]
  rw [integral_const_mul]; ring

theorem int_cs_β2 : ∫ t, cs t * β2 t = kk * ∫ t, sn t * β1 t := by
  have := ibp cs (fun t => -kk * sn t) cs_hasDeriv cs_cont (continuous_const.mul sn_cont) β1 β1_smooth
    β1_Zb
  rw [show (fun t => cs t * β2 t) = fun t => cs t * deriv β1 t from rfl, this]
  simp_rw [mul_assoc]
  rw [integral_const_mul]; ring

theorem int_sn_β3 : ∫ t, sn t * β3 t = -kk * ∫ t, cs t * β2 t := by
  have := ibp sn (fun t => kk * cs t) sn_hasDeriv sn_cont (continuous_const.mul cs_cont) β2 β2_smooth
    β2_Zb
  rw [show (fun t => sn t * β3 t) = fun t => sn t * deriv β2 t from rfl, this]
  simp_rw [mul_assoc]
  rw [integral_const_mul]; ring

theorem int_sn_β3_val : ∫ t, sn t * β3 t = kk ^ 3 * ∫ t, cs t * β0 t := by
  rw [int_sn_β3, int_cs_β2, int_sn_β1]; ring

theorem cs_pos_box (t : ℝ) (ht : t ∈ Icc (1 / 16 : ℝ) (3 / 16)) : 0 < cs t := by
  show 0 < Real.cos (CloseReadings.Witness.k * t)
  apply Real.cos_pos_of_mem_Ioo
  unfold CloseReadings.Witness.k
  obtain ⟨h1, h2⟩ := ht
  constructor <;> nlinarith [Real.pi_pos]

theorem int_cs_β0_pos : 0 < ∫ t, cs t * β0 t := by
  have hnn : ∀ t, 0 ≤ cs t * β0 t := by
    intro t
    by_cases ht : t ∈ Icc (1 / 16 : ℝ) (3 / 16)
    · exact mul_nonneg (cs_pos_box t ht).le (β0_nonneg t)
    · rw [β0_Zb t ht, mul_zero]
  have hc : Continuous (fun t => cs t * β0 t) := cs_cont.mul β0_smooth.continuous
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.intro isCompact_Icc (β0_Zb.mul_left cs)) hnn (x := 1 / 8)
  rw [β0_center, mul_one]
  exact (cs_pos_box _ ⟨by norm_num, by norm_num⟩).ne'

theorem kk_pos : 0 < kk := CloseReadings.Witness.k_pos

end WeakClass

#print axioms WeakClass.pf_integral
#print axioms WeakClass.pf_fderiv
#print axioms WeakClass.int_sn_β3_val
#print axioms WeakClass.int_sn_β1
#print axioms WeakClass.int_cs_β0_pos
