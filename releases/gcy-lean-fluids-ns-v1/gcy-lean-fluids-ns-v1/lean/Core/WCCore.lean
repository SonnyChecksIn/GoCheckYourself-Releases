/-
weak-class part, 28 Oct 2026. GCY.
The analytic core of the trace weak class (Mathlib only, plus the two existing weak-class definitions
`CClosures.LocallySquareIntegrable` and `CClosures.HasInitialTrace` of ZeroExtendedCore.lean).

* `StrongInitialTrace u u0`: u(t) → u0 strongly in L² of every closed ball, as t ↓ 0, along almost every t
  (the trace of the closure proofs, section 1). Membership in L² of the ball is part of the condition, so the
  condition is never satisfied vacuously.
* `StrongInitialTrace.hasInitialTrace`: the strong trace gives the existing distributional trace.
* `trace_pairing`: the strong trace makes every quadratic pairing ∫ u_i u_j D_ij + c ∫ u · L, with D and L
  continuous and zero outside a ball, converge to its value at u0 (the product-trace estimate of section 2).
* `avg_zero` and `limit_identity`: if such a pairing, averaged against the time bumps `psi ε` (supported in
  [ε, 3ε]), vanishes for every small ε, then its value at u0 vanishes.
-/
import ZeroExtendedCore

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakClass
open CClosures

/-- Strong local L² initial trace: for every closed ball and tolerance, for almost every small `t > 0`, the
slice `u(·,t) - u0` is square integrable on the ball and its squared L² norm there is below the tolerance. -/
def StrongInitialTrace (u : R3 × ℝ → R3) (u0 : R3 → R3) : Prop :=
  ∀ R : ℝ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) δ)),
      MemLp (fun x => u (x, t) - u0 x) 2 (volume.restrict (Metric.closedBall (0 : R3) R)) ∧
      ∫ x in Metric.closedBall (0 : R3) R, ‖u (x, t) - u0 x‖ ^ 2 < η

theorem two_mul_le_sq (a b τ : ℝ) (hτ : 0 < τ) : 2 * a * b ≤ a ^ 2 * τ + b ^ 2 / τ := by
  have h : 0 ≤ (a * τ - b) ^ 2 / τ := div_nonneg (sq_nonneg _) hτ.le
  have e : (a * τ - b) ^ 2 / τ = a ^ 2 * τ - 2 * a * b + b ^ 2 / τ := by
    field_simp; ring
  linarith

theorem quad_scalar (ai aj bi bj W M τ : ℝ) (hτ : 0 < τ) (hi : |ai - bi| ≤ W)
    (hj : |aj - bj| ≤ W) (hbi : |bi| ≤ M) (hbj : |bj| ≤ M) :
    |ai * aj - bi * bj| ≤ W ^ 2 + M ^ 2 * τ + W ^ 2 / τ := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hi
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hbi
  have e : ai * aj - bi * bj = (ai - bi) * (aj - bj) + (ai - bi) * bj + bi * (aj - bj) := by ring
  have h1 : |(ai - bi) * (aj - bj)| ≤ W * W := by
    rw [abs_mul]; exact mul_le_mul hi hj (abs_nonneg _) hW
  have h2 : |(ai - bi) * bj| ≤ W * M := by
    rw [abs_mul]; exact mul_le_mul hi hbj (abs_nonneg _) hW
  have h3 : |bi * (aj - bj)| ≤ M * W := by
    rw [abs_mul]; exact mul_le_mul hbi hj (abs_nonneg _) hM
  have h4 := two_mul_le_sq M W τ hτ
  rw [e]
  calc |(ai - bi) * (aj - bj) + (ai - bi) * bj + bi * (aj - bj)|
      ≤ |(ai - bi) * (aj - bj) + (ai - bi) * bj| + |bi * (aj - bj)| := abs_add_le _ _
    _ ≤ |(ai - bi) * (aj - bj)| + |(ai - bi) * bj| + |bi * (aj - bj)| := by
        linarith [abs_add_le ((ai - bi) * (aj - bj)) ((ai - bi) * bj)]
    _ ≤ W * W + W * M + M * W := by linarith
    _ ≤ W ^ 2 + M ^ 2 * τ + W ^ 2 / τ := by nlinarith

/-- The combined integrand: the quadratic pairing of the velocity value `y` with `D` at `x`, plus `c` times
its linear pairing with `Lb` at `x`. -/
def pairing (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (c : ℝ) (x y : R3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, y i * y j * D x i j) + c * inner ℝ y (Lb x)

theorem comp_abs_le (a : R3) (i : Fin 3) : |a i| ≤ ‖a‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a i

theorem pairing_diff (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (c : ℝ) (x a b : R3)
    (CD CL M τ : ℝ) (hD : ∀ i j, |D x i j| ≤ CD) (hL : ‖Lb x‖ ≤ CL) (hb : ‖b‖ ≤ M) (hτ : 0 < τ) :
    |pairing D Lb c x a - pairing D Lb c x b|
      ≤ (9 * CD * M ^ 2 + |c| * CL) * τ + (9 * CD * (1 + 1 / τ) + |c| * CL / τ) * ‖a - b‖ ^ 2 := by
  have hCD : 0 ≤ CD := le_trans (abs_nonneg _) (hD 0 0)
  have hCL : 0 ≤ CL := le_trans (norm_nonneg _) hL
  set W := ‖a - b‖ with hWdef
  have hW0 : 0 ≤ W := norm_nonneg _
  have hcomp : ∀ i, |a i - b i| ≤ W := fun i => by
    have := comp_abs_le (a - b) i
    simpa using this
  have hbc : ∀ i, |b i| ≤ M := fun i => (comp_abs_le b i).trans hb
  have hterm : ∀ i j, |(a i * a j - b i * b j) * D x i j| ≤ (W ^ 2 + M ^ 2 * τ + W ^ 2 / τ) * CD := by
    intro i j
    rw [abs_mul]
    exact mul_le_mul (quad_scalar _ _ _ _ W M τ hτ (hcomp i) (hcomp j) (hbc i) (hbc j)) (hD i j)
      (abs_nonneg _) (by positivity)
  have hsum : |∑ i : Fin 3, ∑ j : Fin 3, (a i * a j - b i * b j) * D x i j|
      ≤ 9 * ((W ^ 2 + M ^ 2 * τ + W ^ 2 / τ) * CD) := by
    calc |∑ i : Fin 3, ∑ j : Fin 3, (a i * a j - b i * b j) * D x i j|
        ≤ ∑ i : Fin 3, |∑ j : Fin 3, (a i * a j - b i * b j) * D x i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(a i * a j - b i * b j) * D x i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (W ^ 2 + M ^ 2 * τ + W ^ 2 / τ) * CD :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = 9 * ((W ^ 2 + M ^ 2 * τ + W ^ 2 / τ) * CD) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hWle : W ≤ τ + W ^ 2 / τ := by
    have := two_mul_le_sq 1 W τ hτ
    have h2 : 0 ≤ W ^ 2 / τ := by positivity
    nlinarith
  have hlin : |c * inner ℝ (a - b) (Lb x)| ≤ |c| * (CL * (τ + W ^ 2 / τ)) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    calc |inner ℝ (a - b) (Lb x)| ≤ W * ‖Lb x‖ := abs_real_inner_le_norm _ _
      _ ≤ W * CL := mul_le_mul_of_nonneg_left hL hW0
      _ ≤ (τ + W ^ 2 / τ) * CL := mul_le_mul_of_nonneg_right hWle hCL
      _ = CL * (τ + W ^ 2 / τ) := mul_comm _ _
  have e : pairing D Lb c x a - pairing D Lb c x b
      = (∑ i : Fin 3, ∑ j : Fin 3, (a i * a j - b i * b j) * D x i j) + c * inner ℝ (a - b) (Lb x) := by
    simp only [pairing, inner_sub_left, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e]
  calc |(∑ i : Fin 3, ∑ j : Fin 3, (a i * a j - b i * b j) * D x i j) + c * inner ℝ (a - b) (Lb x)|
      ≤ |∑ i : Fin 3, ∑ j : Fin 3, (a i * a j - b i * b j) * D x i j| + |c * inner ℝ (a - b) (Lb x)| :=
        abs_add_le _ _
    _ ≤ 9 * ((W ^ 2 + M ^ 2 * τ + W ^ 2 / τ) * CD) + |c| * (CL * (τ + W ^ 2 / τ)) :=
        add_le_add hsum hlin
    _ = (9 * CD * M ^ 2 + |c| * CL) * τ + (9 * CD * (1 + 1 / τ) + |c| * CL / τ) * W ^ 2 := by ring

theorem pairing_zero_off (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (c : ℝ) (x y : R3)
    (hD : ∀ i j, D x i j = 0) (hL : Lb x = 0) : pairing D Lb c x y = 0 := by
  simp [pairing, hD, hL]

theorem pairing_aesm {μ : Measure R3} (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (c : ℝ)
    (a : R3 → R3) (ha : AEStronglyMeasurable a μ) (hDc : ∀ i j, Continuous fun x => D x i j)
    (hLc : Continuous Lb) : AEStronglyMeasurable (fun x => pairing D Lb c x (a x)) μ := by
  have hai : ∀ i : Fin 3, AEStronglyMeasurable (fun x => a x i) μ := fun i =>
    (show Continuous fun y : R3 => y i by fun_prop).comp_aestronglyMeasurable ha
  unfold pairing
  refine AEStronglyMeasurable.add ?_ ?_
  · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    exact ((hai i).mul (hai j)).mul (hDc i j).aestronglyMeasurable
  · exact aestronglyMeasurable_const.mul (ha.inner hLc.aestronglyMeasurable)

theorem pairing_continuous (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (c : ℝ)
    (b : R3 → R3) (hb : Continuous b) (hDc : ∀ i j, Continuous fun x => D x i j)
    (hLc : Continuous Lb) : Continuous (fun x => pairing D Lb c x (b x)) := by
  have hbi : ∀ i : Fin 3, Continuous (fun x => b x i) := fun i =>
    (show Continuous fun y : R3 => y i by fun_prop).comp hb
  unfold pairing
  refine Continuous.add ?_ ?_
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((hbi i).mul (hbi j)).mul (hDc i j)
  · exact continuous_const.mul (hb.inner hLc)

/-- One slice: the pairing at `a` is close to the pairing at `b` when `a - b` is small in L² of the ball. -/
theorem slice_estimate (R : ℝ) (a b : R3 → R3) (hb : Continuous b) (M : ℝ)
    (hM : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖b x‖ ≤ M)
    (hw : MemLp (fun x => a x - b x) 2 (volume.restrict (Metric.closedBall (0 : R3) R)))
    (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (c : ℝ)
    (hDc : ∀ i j, Continuous fun x => D x i j) (hLc : Continuous Lb) (CD CL : ℝ)
    (hD : ∀ x i j, |D x i j| ≤ CD) (hL : ∀ x, ‖Lb x‖ ≤ CL)
    (hDS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → ∀ i j, D x i j = 0)
    (hLS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → Lb x = 0) (τ : ℝ) (hτ : 0 < τ) :
    |(∫ x, pairing D Lb c x (a x)) - ∫ x, pairing D Lb c x (b x)|
      ≤ (9 * CD * M ^ 2 + |c| * CL) * τ * (volume (Metric.closedBall (0 : R3) R)).toReal
        + (9 * CD * (1 + 1 / τ) + |c| * CL / τ) *
          ∫ x in Metric.closedBall (0 : R3) R, ‖a x - b x‖ ^ 2 := by
  set S := Metric.closedBall (0 : R3) R with hSdef
  set μS := volume.restrict S with hμS
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hSf : volume S ≠ ⊤ := hSc.measure_lt_top.ne
  set K1 := 9 * CD * M ^ 2 + |c| * CL with hK1
  set K2 := 9 * CD * (1 + 1 / τ) + |c| * CL / τ with hK2
  have hwm : AEStronglyMeasurable (fun x => a x - b x) μS := hw.aestronglyMeasurable
  have hw2 : Integrable (fun x => ‖a x - b x‖ ^ 2) μS :=
    (memLp_two_iff_integrable_sq_norm hwm).1 hw
  have ham : AEStronglyMeasurable a μS :=
    (hwm.add hb.aestronglyMeasurable).congr (ae_of_all _ fun x => by simp)
  have hpb_cont := pairing_continuous D Lb c b hb hDc hLc
  have hpb : Integrable (fun x => pairing D Lb c x (b x)) μS :=
    hpb_cont.continuousOn.integrableOn_compact hSc
  have hbound : ∀ x ∈ S, |pairing D Lb c x (a x) - pairing D Lb c x (b x)|
      ≤ K1 * τ + K2 * ‖a x - b x‖ ^ 2 := fun x hx =>
    pairing_diff D Lb c x (a x) (b x) CD CL M τ (hD x) (hL x) (hM x hx) hτ
  have hgint : Integrable (fun x => K1 * τ + K2 * ‖a x - b x‖ ^ 2) μS :=
    (integrableOn_const hSf).add (hw2.const_mul K2)
  have hpa : Integrable (fun x => pairing D Lb c x (a x)) μS := by
    refine Integrable.mono' (hpb.abs.add hgint) (pairing_aesm D Lb c a ham hDc hLc) ?_
    refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun x hx => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hbound x hx
    have h2 : |pairing D Lb c x (a x)| ≤ |pairing D Lb c x (b x)|
        + |pairing D Lb c x (a x) - pairing D Lb c x (b x)| := by
      have := abs_add_le (pairing D Lb c x (b x)) (pairing D Lb c x (a x) - pairing D Lb c x (b x))
      simpa using this
    simp only [Pi.add_apply]
    linarith
  have hoffa : ∀ x, x ∉ S → pairing D Lb c x (a x) = 0 := fun x hx =>
    pairing_zero_off D Lb c x _ (hDS x hx) (hLS x hx)
  have hoffb : ∀ x, x ∉ S → pairing D Lb c x (b x) = 0 := fun x hx =>
    pairing_zero_off D Lb c x _ (hDS x hx) (hLS x hx)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoffa,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hoffb, ← integral_sub hpa hpb]
  calc |∫ x in S, (pairing D Lb c x (a x) - pairing D Lb c x (b x))|
      = ‖∫ x in S, (pairing D Lb c x (a x) - pairing D Lb c x (b x))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in S, (K1 * τ + K2 * ‖a x - b x‖ ^ 2) := by
        refine norm_integral_le_of_norm_le hgint ?_
        refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun x hx => ?_)
        rw [Real.norm_eq_abs]; exact hbound x hx
    _ = K1 * τ * (volume S).toReal + K2 * ∫ x in S, ‖a x - b x‖ ^ 2 := by
        have hc' : Integrable (fun _ : R3 => K1 * τ) μS := integrableOn_const hSf
        rw [integral_add hc' (hw2.const_mul K2), integral_const_mul K2, setIntegral_const]
        simp only [smul_eq_mul, Measure.real]
        ring

/-- A bound for a continuous field vanishing outside a ball. -/
theorem bound_of_ball {E : Type*} [NormedAddCommGroup E] (g : R3 → E) (hg : Continuous g) (R : ℝ)
    (hS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → g x = 0) : ∃ C, ∀ x, ‖g x‖ ≤ C :=
  (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) hS).exists_bound_of_continuous hg

/-- The product-trace estimate: with a strong local L² initial trace, the pairing of the slice `u(·,t)`
converges to the pairing of `u0`. -/
theorem trace_pairing (u : R3 × ℝ → R3) (u0 : R3 → R3) (hu0 : Continuous u0)
    (htr : StrongInitialTrace u u0) (R : ℝ) (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (c : ℝ)
    (hDc : ∀ i j, Continuous fun x => D x i j) (hLc : Continuous Lb)
    (hDS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → ∀ i j, D x i j = 0)
    (hLS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → Lb x = 0) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) δ)),
      |(∫ x, pairing D Lb c x (u (x, t))) - ∫ x, pairing D Lb c x (u0 x)| < η := by
  intro η hη
  -- bounds
  have hDm : Continuous (fun x => fun i j => D x i j) :=
    continuous_pi fun i => continuous_pi fun j => hDc i j
  obtain ⟨CD0, hCD0⟩ := bound_of_ball (fun x => fun i j => D x i j) hDm R
    (fun x hx => by funext i j; exact hDS x hx i j)
  have hD : ∀ x i j, |D x i j| ≤ CD0 := by
    intro x i j
    have h1 : ‖D x i j‖ ≤ ‖fun j => D x i j‖ := norm_le_pi_norm (fun j => D x i j) j
    have h2 : ‖fun j => D x i j‖ ≤ ‖fun i j => D x i j‖ := norm_le_pi_norm (fun i j => D x i j) i
    rw [← Real.norm_eq_abs]; linarith [hCD0 x]
  obtain ⟨CL0, hCL0⟩ := bound_of_ball Lb hLc R hLS
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    hu0.continuousOn
  set CD := max CD0 0
  set CL := max CL0 0
  set M := max M0 0
  have hCD : 0 ≤ CD := le_max_right _ _
  have hCL : 0 ≤ CL := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hD' : ∀ x i j, |D x i j| ≤ CD := fun x i j => (hD x i j).trans (le_max_left _ _)
  have hL' : ∀ x, ‖Lb x‖ ≤ CL := fun x => (hCL0 x).trans (le_max_left _ _)
  have hM' : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖u0 x‖ ≤ M := fun x hx =>
    (hM0 x hx).trans (le_max_left _ _)
  set V := (volume (Metric.closedBall (0 : R3) R)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set K1 := 9 * CD * M ^ 2 + |c| * CL
  have hK1 : 0 ≤ K1 := by positivity
  set τ := η / (2 * (K1 * V + 1))
  have hτ : 0 < τ := by positivity
  set K2 := 9 * CD * (1 + 1 / τ) + |c| * CL / τ
  have hK2 : 0 ≤ K2 := by positivity
  set η' := η / (2 * (K2 + 1))
  have hη' : 0 < η' := by positivity
  obtain ⟨δ, hδ, hae⟩ := htr R η' hη'
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hae] with t ht
  obtain ⟨hmem, hsmall⟩ := ht
  have hest := slice_estimate R (fun x => u (x, t)) u0 hu0 M hM' hmem D Lb c hDc hLc CD CL hD' hL'
    hDS hLS τ hτ
  have hI0 : 0 ≤ ∫ x in Metric.closedBall (0 : R3) R, ‖u (x, t) - u0 x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun x _ => by positivity
  have h1 : K1 * τ * V < η / 2 := by
    have e : K1 * τ * V = η / 2 * (K1 * V / (K1 * V + 1)) := by
      simp only [τ]; field_simp
    rw [e]
    have : K1 * V / (K1 * V + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have h2 : K2 * ∫ x in Metric.closedBall (0 : R3) R, ‖u (x, t) - u0 x‖ ^ 2 ≤ η / 2 := by
    have h3 : K2 * ∫ x in Metric.closedBall (0 : R3) R, ‖u (x, t) - u0 x‖ ^ 2 ≤ K2 * η' :=
      mul_le_mul_of_nonneg_left hsmall.le hK2
    have e : K2 * η' = η / 2 * (K2 / (K2 + 1)) := by
      simp only [η']; field_simp
    have h4 : K2 / (K2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  linarith

/-- The strong trace gives the existing distributional initial trace. -/
theorem StrongInitialTrace.hasInitialTrace {u : R3 × ℝ → R3} {u0 : R3 → R3} (hu0 : Continuous u0)
    (h : StrongInitialTrace u u0) : HasInitialTrace u u0 := by
  intro φ hφ hφc η hη
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : R3)
  have hLS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h' => hx (hR h'))
  obtain ⟨δ, hδ, hae⟩ := trace_pairing u u0 hu0 h R (fun _ _ _ => 0) φ 1
    (fun _ _ => continuous_const) hφ.continuous (fun _ _ _ _ => rfl) hLS η hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hae] with t ht
  simpa [pairing] using ht

/-! ### Time averaging -/

/-- A smooth bump in time: values in [0,1], zero outside (1,3). -/
def tbump : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def tb (s : ℝ) : ℝ := tbump s

/-- The time test `psi ε`, supported in [ε, 3ε]. -/
def psi (ε t : ℝ) : ℝ := tb (t / ε)

theorem tb_contDiff : ContDiff ℝ ∞ tb := tbump.contDiff

theorem psi_contDiff (ε : ℝ) : ContDiff ℝ ∞ (psi ε) :=
  tb_contDiff.comp (contDiff_id.div_const ε)

theorem psi_nonneg (ε t : ℝ) : 0 ≤ psi ε t := tbump.nonneg

theorem tb_zero (s : ℝ) (hs : s ≤ 1 ∨ 3 ≤ s) : tb s = 0 := by
  apply tbump.zero_of_le_dist
  show (1 : ℝ) ≤ dist s 2
  rw [Real.dist_eq]
  rcases hs with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem psi_zero (ε t : ℝ) (hε : 0 < ε) (ht : t ≤ ε ∨ 3 * ε ≤ t) : psi ε t = 0 := by
  apply tb_zero
  rcases ht with h | h
  · left; rw [div_le_one hε]; exact h
  · right; rw [le_div_iff₀ hε]; linarith

theorem psi_continuous (ε : ℝ) : Continuous (psi ε) := (psi_contDiff ε).continuous

theorem psi_integrable (ε : ℝ) (hε : 0 < ε) : Integrable (psi ε) := by
  apply (psi_continuous ε).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc ε (3 * ε)))
  intro t ht
  apply psi_zero ε t hε
  by_contra h
  push Not at h
  exact ht ⟨h.1.le, h.2.le⟩

theorem tb_integral_pos : 0 < ∫ s, tb s := tbump.integral_pos

theorem psi_integral (ε : ℝ) (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), psi ε t = ε * ∫ s, tb s := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun t ht => psi_zero ε t hε
    (Or.inl ((not_lt.1 ht).trans hε.le)))]
  have := Measure.integral_comp_div tb ε
  simp only [smul_eq_mul, abs_of_pos hε] at this
  exact this

/-- If `g(t) → G0` along almost every small `t`, and every average of `g` against `psi ε` vanishes,
then `G0 = 0`. -/
theorem avg_zero (G : ℝ → ℝ) (G0 : ℝ)
    (hG : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) δ)), |G t - G0| < η)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      IntegrableOn (fun t => psi ε t * G t) (Ioi (0 : ℝ)) ∧ ∫ t in Ioi (0 : ℝ), psi ε t * G t = 0) :
    G0 = 0 := by
  by_contra hne
  have hpos : 0 < |G0| := abs_pos.2 hne
  obtain ⟨δ, hδ, hae⟩ := hG (|G0| / 2) (by positivity)
  set ε := min 1 (δ / 3) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : 3 * ε ≤ δ := by
    have := min_le_right 1 (δ / 3); linarith
  obtain ⟨hint, hzero⟩ := h ε hε hε1
  set I := ∫ s, tb s
  have hI : 0 < I := tb_integral_pos
  have hpsiI : IntegrableOn (psi ε) (Ioi (0 : ℝ)) := (psi_integrable ε hε).integrableOn
  have hdiff : ∫ t in Ioi (0 : ℝ), psi ε t * (G t - G0) = -(G0 * (ε * I)) := by
    have e : ∀ t, psi ε t * (G t - G0) = psi ε t * G t - G0 * psi ε t := fun t => by ring
    simp_rw [e]
    rw [integral_sub hint (hpsiI.const_mul G0), hzero, integral_const_mul, psi_integral ε hε]
    ring
  have hbd : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖psi ε t * (G t - G0)‖ ≤ |G0| / 2 * psi ε t := by
    have hae' := (ae_restrict_iff' measurableSet_Ioo).1 hae
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [hae'] with t ht h0
    by_cases htδ : t < δ
    · have h1 : |G t - G0| < |G0| / 2 := ht ⟨h0, htδ⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (psi_nonneg ε t)]
      calc psi ε t * |G t - G0| ≤ psi ε t * (|G0| / 2) :=
            mul_le_mul_of_nonneg_left h1.le (psi_nonneg ε t)
        _ = |G0| / 2 * psi ε t := mul_comm _ _
    · rw [psi_zero ε t hε (Or.inr (hεδ.trans (not_lt.1 htδ)))]; simp
  have hle : |G0 * (ε * I)| ≤ |G0| / 2 * (ε * I) := by
    have := norm_integral_le_of_norm_le (hpsiI.const_mul (|G0| / 2)) hbd
    rw [hdiff, integral_const_mul, psi_integral ε hε, norm_neg, Real.norm_eq_abs] at this
    exact this
  rw [abs_mul, abs_of_pos (mul_pos hε hI)] at hle
  have : 0 < |G0| * (ε * I) := mul_pos hpos (mul_pos hε hI)
  linarith

/-- Fubini for a field multiplied by a time test. -/
theorem fubini_time (H : R3 × ℝ → ℝ) (ψ : ℝ → ℝ)
    (h : IntegrableOn (fun z : R3 × ℝ => ψ z.2 * H z) (univ ×ˢ Ioi (0 : ℝ))) :
    IntegrableOn (fun t => ψ t * ∫ x, H (x, t)) (Ioi (0 : ℝ)) ∧
      ∫ z in univ ×ˢ Ioi (0 : ℝ), ψ z.2 * H z = ∫ t in Ioi (0 : ℝ), ψ t * ∫ x, H (x, t) := by
  have hmeas : (volume : Measure (R3 × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ))
      = (volume.restrict (univ : Set R3)).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.prod_restrict]; rfl
  have hint' : Integrable (fun z : R3 × ℝ => ψ z.2 * H z)
      ((volume.restrict (univ : Set R3)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [← hmeas]; exact h
  have hinner : ∀ t : ℝ, (∫ x, ψ t * H (x, t) ∂(volume.restrict (univ : Set R3)))
      = ψ t * ∫ x, H (x, t) := by
    intro t
    rw [Measure.restrict_univ, integral_const_mul]
  refine ⟨?_, ?_⟩
  · exact hint'.integral_prod_right.congr (Filter.Eventually.of_forall fun t => hinner t)
  · show ∫ z, _ ∂((volume : Measure (R3 × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ))) = _
    rw [hmeas, integral_prod_symm _ hint']
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => hinner t)

/-- The limit theorem: a pairing identity tested against `psi ε` for all small `ε` passes to the
initial value. -/
theorem limit_identity (u : R3 × ℝ → R3) (u0 : R3 → R3) (hu0 : Continuous u0)
    (htr : StrongInitialTrace u u0) (R : ℝ) (D : R3 → Fin 3 → Fin 3 → ℝ) (Lb : R3 → R3) (c : ℝ)
    (hDc : ∀ i j, Continuous fun x => D x i j) (hLc : Continuous Lb)
    (hDS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → ∀ i j, D x i j = 0)
    (hLS : ∀ x, x ∉ Metric.closedBall (0 : R3) R → Lb x = 0)
    (hid : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      IntegrableOn (fun z : R3 × ℝ => psi ε z.2 * pairing D Lb c z.1 (u z)) (univ ×ˢ Ioi (0 : ℝ)) ∧
      ∫ z in univ ×ˢ Ioi (0 : ℝ), psi ε z.2 * pairing D Lb c z.1 (u z) = 0) :
    ∫ x, pairing D Lb c x (u0 x) = 0 := by
  apply avg_zero (fun t => ∫ x, pairing D Lb c x (u (x, t))) _
    (trace_pairing u u0 hu0 htr R D Lb c hDc hLc hDS hLS)
  intro ε hε hε1
  obtain ⟨hint, hzero⟩ := hid ε hε hε1
  obtain ⟨h1, h2⟩ := fubini_time (fun z => pairing D Lb c z.1 (u z)) (psi ε) hint
  exact ⟨h1, h2 ▸ hzero⟩

end WeakClass

#print axioms WeakClass.StrongInitialTrace.hasInitialTrace
#print axioms WeakClass.trace_pairing
#print axioms WeakClass.avg_zero
#print axioms WeakClass.limit_identity
