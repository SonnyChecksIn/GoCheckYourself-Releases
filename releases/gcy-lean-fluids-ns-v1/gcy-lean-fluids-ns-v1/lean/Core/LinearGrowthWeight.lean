import LinearGrowthBound
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Linear-growth part (28 Oct 2026). GCY.
   The weight psi = chi(x/R)^2 exp(-lambda(t)(1+|x|^2)), lambda(t) = 1 + K(t - t0):
   smoothness, sign, support, time derivative, and the size of its spatial gradient. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace OriginalWording.LinearGrowth
open JustCheckin

/-! ### The cutoff -/

/-- A smooth bump on `R^3`: one on the unit ball, zero outside the ball of radius two. -/
def bump : ContDiffBump (0 : Space) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def chi1 : Space → ℝ := fun y => bump y

theorem chi1_contDiff : ContDiff ℝ ∞ chi1 := bump.contDiff

theorem chi1_nonneg (y : Space) : 0 ≤ chi1 y := bump.nonneg

theorem chi1_le_one (y : Space) : chi1 y ≤ 1 := bump.le_one

theorem chi1_eq_one {y : Space} (hy : ‖y‖ ≤ 1) : chi1 y = 1 :=
  bump.one_of_mem_closedBall (by simpa [bump] using hy)

theorem chi1_eq_zero {y : Space} (hy : 2 ≤ ‖y‖) : chi1 y = 0 := by
  have h : y ∉ Function.support (fun y => bump y) := by
    rw [bump.support_eq]
    simp [bump, hy]
  simpa [chi1] using h

theorem fderiv_chi1_inner {y : Space} (hy : ‖y‖ < 1) : fderiv ℝ chi1 y = 0 := by
  have hopen : IsOpen {w : Space | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
  have : chi1 =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with w hw
    exact chi1_eq_one (le_of_lt hw)
  rw [this.fderiv_eq]
  simp

theorem fderiv_chi1_outer {y : Space} (hy : 2 < ‖y‖) : fderiv ℝ chi1 y = 0 := by
  have hopen : IsOpen {w : Space | 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have : chi1 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with w hw
    exact chi1_eq_zero (le_of_lt hw)
  rw [this.fderiv_eq]
  simp

theorem chi1_grad_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Space, ‖fderiv ℝ chi1 y‖ ≤ C := by
  have hc : Continuous (fderiv ℝ chi1) := chi1_contDiff.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ chi1) :=
    (bump.hasCompactSupport (E := Space)).fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

/-- The cutoff at radius `R`. -/
def cut (R : ℝ) (x : Space) : ℝ := chi1 (R⁻¹ • x)

theorem cut_contDiff (R : ℝ) : ContDiff ℝ ∞ (cut R) :=
  chi1_contDiff.comp (contDiff_const_smul R⁻¹)

theorem hasFDerivAt_cut (R : ℝ) (x : Space) :
    HasFDerivAt (cut R) ((fderiv ℝ chi1 (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Space)) x := by
  have h1 : HasFDerivAt (fun y : Space => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  exact (chi1_contDiff.differentiable (by simp) _).hasFDerivAt.comp x h1

theorem cut_grad_le {R : ℝ} (hR : 1 ≤ R) {C : ℝ} (hC : ∀ y : Space, ‖fderiv ℝ chi1 y‖ ≤ C)
    (x : Space) : ‖fderiv ℝ (cut R) x‖ ≤ C := by
  rw [(hasFDerivAt_cut R x).fderiv]
  have hR0 : 0 < R := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro v
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq]
  calc ‖fderiv ℝ chi1 (R⁻¹ • x) (R⁻¹ • v)‖ ≤ ‖fderiv ℝ chi1 (R⁻¹ • x)‖ * ‖R⁻¹ • v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖v‖ := by
        apply mul_le_mul (hC _) _ (norm_nonneg _) hC0
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0)]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)

theorem cut_grad_zone {R : ℝ} (hR : 0 < R) {x : Space} (h : fderiv ℝ (cut R) x ≠ 0) :
    R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R := by
  rw [(hasFDerivAt_cut R x).fderiv] at h
  have hn : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]; ring
  constructor
  · by_contra hlt
    push_neg at hlt
    have : ‖R⁻¹ • x‖ < 1 := by rw [hn, div_lt_one hR]; exact hlt
    exact h (by rw [fderiv_chi1_inner this]; simp)
  · by_contra hlt
    push_neg at hlt
    have : 2 < ‖R⁻¹ • x‖ := by rw [hn, lt_div_iff₀ hR]; exact hlt
    exact h (by rw [fderiv_chi1_outer this]; simp)

theorem cut_nonneg (R : ℝ) (x : Space) : 0 ≤ cut R x := chi1_nonneg _

theorem cut_le_one (R : ℝ) (x : Space) : cut R x ≤ 1 := chi1_le_one _

theorem cut_eq_one {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≤ R) : cut R x = 1 := by
  apply chi1_eq_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  rw [inv_mul_le_iff₀ hR, mul_one]; exact hx

theorem cut_eq_zero {R : ℝ} (hR : 0 < R) {x : Space} (hx : 2 * R ≤ ‖x‖) : cut R x = 0 := by
  apply chi1_eq_zero
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  rw [le_inv_mul_iff₀ hR]; linarith

/-! ### The weight -/

def lam (K t0 t : ℝ) : ℝ := 1 + K * (t - t0)

def gauss (K t0 : ℝ) (z : SpaceTime) : ℝ := Real.exp (-(lam K t0 z.2 * (1 + ‖z.1‖ ^ 2)))

def weight (R K t0 : ℝ) (z : SpaceTime) : ℝ := cut R z.1 ^ 2 * gauss K t0 z

theorem gauss_contDiff (K t0 : ℝ) : ContDiff ℝ ∞ (gauss K t0) := by
  unfold gauss lam
  have h1 : ContDiff ℝ ∞ (fun z : SpaceTime => ‖z.1‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun z : SpaceTime => z.2) := contDiff_snd
  exact Real.contDiff_exp.comp
    (((contDiff_const.add (contDiff_const.mul (h2.sub contDiff_const))).mul
      (contDiff_const.add h1)).neg)

theorem weight_contDiff (R K t0 : ℝ) : ContDiff ℝ ∞ (weight R K t0) := by
  unfold weight
  exact (((cut_contDiff R).comp contDiff_fst).pow 2).mul (gauss_contDiff K t0)

theorem gauss_pos (K t0 : ℝ) (z : SpaceTime) : 0 < gauss K t0 z := Real.exp_pos _

theorem weight_nonneg (R K t0 : ℝ) (z : SpaceTime) : 0 ≤ weight R K t0 z := by
  unfold weight; have := gauss_pos K t0 z; positivity

theorem weight_far {R K t0 : ℝ} (hR : 0 < R) (z : SpaceTime) (hz : 2 * R < ‖z.1‖) :
    weight R K t0 z = 0 := by
  unfold weight; rw [cut_eq_zero hR hz.le]; ring

theorem weight_near {R K t0 : ℝ} (hR : 0 < R) (z : SpaceTime) (hz : ‖z.1‖ ≤ R) :
    weight R K t0 z = gauss K t0 z := by
  unfold weight; rw [cut_eq_one hR hz]; ring

theorem gauss_le {K t0 : ℝ} (z : SpaceTime) (hl : 1 ≤ lam K t0 z.2) {R : ℝ} (hR : R ≤ ‖z.1‖)
    (hR0 : 0 ≤ R) : gauss K t0 z ≤ Real.exp (-(R ^ 2)) := by
  unfold gauss
  apply Real.exp_le_exp.2
  have h1 : R ^ 2 ≤ ‖z.1‖ ^ 2 := pow_le_pow_left₀ hR0 hR 2
  have h2 : 0 ≤ ‖z.1‖ ^ 2 := sq_nonneg _
  nlinarith

/-- The time derivative of the weight. -/
theorem dir_time_weight (R K t0 : ℝ) (z : SpaceTime) :
    dir timeDirection (weight R K t0) z = -(K * (1 + ‖z.1‖ ^ 2)) * weight R K t0 z := by
  obtain ⟨x, t⟩ := z
  have hd := hasDerivAt_time (F := weight R K t0) (x := x) (t := t)
    ((weight_contDiff R K t0).differentiable (by simp) _)
  have hq : HasDerivAt (fun s : ℝ => -(lam K t0 s * (1 + ‖x‖ ^ 2))) (-(K * (1 + ‖x‖ ^ 2))) t := by
    unfold lam
    have := ((((hasDerivAt_id t).sub_const t0).const_mul K).const_add 1).mul_const (1 + ‖x‖ ^ 2)
    have h2 := this.neg
    simp only [one_mul, mul_one, zero_add, id_eq] at h2
    exact h2
  have he := (hq.exp).const_mul (cut R x ^ 2)
  have : (fun s : ℝ => weight R K t0 (x, s)) =
      fun s => cut R x ^ 2 * Real.exp (-(lam K t0 s * (1 + ‖x‖ ^ 2))) := rfl
  rw [this] at hd
  rw [hd.unique he]
  simp only [weight, gauss]
  ring

/-- The gradient vector of a field at a point. -/
def gvec (f : Fin 3 → ℝ) : Space := WithLp.toLp 2 f

theorem gvec_apply (f : Fin 3 → ℝ) (k : Fin 3) : gvec f k = f k := rfl

/-- The size of the spatial gradient is at most the norm of the slice derivative. -/
theorem norm_gvec_le {F : SpaceTime → ℝ} {x : Space} {t : ℝ} (hF : DifferentiableAt ℝ F (x, t)) :
    ‖gvec (fun k => dir (e k) F (x, t))‖ ≤ ‖fderiv ℝ (fun y : Space => F (y, t)) x‖ := by
  set L := fderiv ℝ (fun y : Space => F (y, t)) x
  set G := gvec (fun k => dir (e k) F (x, t))
  have hGk : ∀ k, G k = L (EuclideanSpace.single k 1) := fun k => by
    rw [gvec_apply, fderiv_slice_apply hF k]
  have hsum : G = ∑ k : Fin 3, G k • (EuclideanSpace.single k (1 : ℝ) : Space) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  have hLG : L G = ‖G‖ ^ 2 := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, ← hGk]
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have h1 : ‖G‖ ^ 2 ≤ ‖L‖ * ‖G‖ := by
    rw [← hLG]
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact L.le_opNorm G)
  rcases (norm_nonneg G).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- The size of the weight's spatial gradient. -/
theorem weight_grad_le (R K t0 : ℝ) (x : Space) (t : ℝ) (hl : 0 ≤ lam K t0 t) :
    ‖gvec (fun k => dir (e k) (weight R K t0) (x, t))‖ ≤
      2 * cut R x * gauss K t0 (x, t) * ‖fderiv ℝ (cut R) x‖ +
        2 * lam K t0 t * cut R x ^ 2 * gauss K t0 (x, t) * ‖x‖ := by
  refine (norm_gvec_le ((weight_contDiff R K t0).differentiable (by simp) _)).trans ?_
  set l := lam K t0 t
  have hc : HasFDerivAt (cut R) (fderiv ℝ (cut R) x) x :=
    ((cut_contDiff R).differentiable (by simp) x).hasFDerivAt
  have hc2 := hc.pow 2
  have hn : HasFDerivAt (fun y : Space => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hq : HasFDerivAt (fun y : Space => -(l * (1 + ‖y‖ ^ 2))) (-(l • (2 • innerSL ℝ x))) x :=
    ((hn.const_add 1).const_mul l).neg
  have he := hq.exp
  have hprod := hc2.mul he
  have hfun : (fun y : Space => weight R K t0 (y, t)) =
      fun y => cut R y ^ 2 * Real.exp (-(l * (1 + ‖y‖ ^ 2))) := rfl
  rw [hfun]
  change ‖fderiv ℝ ((fun y : Space => cut R y ^ 2) * fun y => Real.exp (-(l * (1 + ‖y‖ ^ 2)))) x‖ ≤ _
  rw [hprod.fderiv]
  set w := Real.exp (-(l * (1 + ‖x‖ ^ 2)))
  have hw : gauss K t0 (x, t) = w := rfl
  rw [hw]
  have hw0 : 0 ≤ w := (Real.exp_pos _).le
  have hc0 : 0 ≤ cut R x := cut_nonneg R x
  refine (norm_add_le _ _).trans ?_
  have hn2 : ‖(2 : ℕ) • innerSL ℝ x‖ ≤ 2 * ‖x‖ := by
    have := norm_nsmul_le (n := (2 : ℕ)) (a := innerSL ℝ x)
    rw [innerSL_apply_norm] at this
    simpa using this
  have t1 : ‖cut R x ^ 2 • (w • -(l • ((2 : ℕ) • innerSL ℝ x)))‖ ≤
      cut R x ^ 2 * (w * (l * (2 * ‖x‖))) := by
    rw [norm_smul, norm_smul, norm_neg, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_nonneg hw0, abs_of_nonneg hl, abs_pow, abs_of_nonneg hc0]
    gcongr
  have t2 : ‖w • (((2 : ℕ) • cut R x ^ (2 - 1)) • fderiv ℝ (cut R) x)‖ ≤
      w * (2 * cut R x * ‖fderiv ℝ (cut R) x‖) := by
    rw [norm_smul, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_nonneg hw0, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [abs_of_nonneg (by positivity)]
  have := add_le_add t1 t2
  linarith [this]

end OriginalWording.LinearGrowth
