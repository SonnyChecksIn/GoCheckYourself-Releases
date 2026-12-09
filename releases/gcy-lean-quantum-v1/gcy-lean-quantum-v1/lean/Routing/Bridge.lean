import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From the dark projection to eventual capture


Setting: `E` is a finite-dimensional complex inner product space, `A` is a symmetric
(self-adjoint) operator on `E` (the network couplings), `w` is the receiver vector and
`γ > 0` is the absorption rate. The evolution is `ψ(t) = exp(t G) s` with

  `G = -i A - (γ/2) |w⟩⟨w|`.

`walkSpace A w` is the span of `w, A w, A² w, …` and `darkSpace A w` is its orthogonal
complement.  The main statement is `norm_sq_tendsto_dark`:

  `‖ψ(t)‖² → ‖P_D s‖²` as `t → ∞`,

so the eventual captured probability `1 - ‖ψ(t)‖²` tends to `1 - ‖P_D s‖²` for a unit
source (`capture_tendsto`).  `darkSpace_largest` shows `D` is the largest `A`-invariant
subspace with no overlap with the receiver.
-/

open scoped InnerProductSpace ComplexConjugate
open Filter Topology NormedSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BridgeProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

instance instProperSpaceBridge : ProperSpace E := FiniteDimensional.proper_rclike ℂ E

/-- The exponential turns sums of commuting operators into products. -/
lemma exp_add_comm' {x y : E →L[ℂ] E} (h : Commute x y) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    (by rw [expSeries_radius_eq_top, Metric.mem_eball]; exact edist_lt_top _ _)
    (by rw [expSeries_radius_eq_top, Metric.mem_eball]; exact edist_lt_top _ _)

/-- The span of the receiver walks `w, A w, A² w, …`. -/
def walkSpace (A : E →L[ℂ] E) (w : E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun k : ℕ => (A ^ k) w)

/-- The dark subspace: everything orthogonal to every receiver walk. -/
def darkSpace (A : E →L[ℂ] E) (w : E) : Submodule ℂ E := (walkSpace A w)ᗮ

/-- The rank-one sink `x ↦ ⟪w, x⟫ w`. -/
def sinkOp (w : E) : E →L[ℂ] E := (innerSL ℂ w).smulRight w

lemma sinkOp_apply (w x : E) : sinkOp w x = ⟪w, x⟫_ℂ • w := rfl

/-- The generator `G = -i A - (γ/2) |w⟩⟨w|`. -/
def gen (A : E →L[ℂ] E) (w : E) (γ : ℝ) : E →L[ℂ] E :=
  -(Complex.I • A) - ((γ / 2 : ℝ) : ℂ) • sinkOp w

lemma gen_apply (A : E →L[ℂ] E) (w : E) (γ : ℝ) (x : E) :
    gen A w γ x = -(Complex.I • A x) - ((γ / 2 : ℝ) : ℂ) • (⟪w, x⟫_ℂ • w) := by
  simp [gen, sinkOp_apply]

variable (A : E →L[ℂ] E) (w : E) (γ : ℝ)

/-! ## Algebraic part -/

lemma w_mem_walk : w ∈ walkSpace A w :=
  Submodule.subset_span ⟨0, by simp⟩

lemma walk_invariant {x : E} (hx : x ∈ walkSpace A w) : A x ∈ walkSpace A w := by
  have h : walkSpace A w ≤ (walkSpace A w).comap (A : E →ₗ[ℂ] E) := by
    unfold walkSpace
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    apply Submodule.subset_span
    exact ⟨k + 1, by simp [pow_succ']⟩
  exact h hx

variable {A} (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
include hA

lemma dark_invariant {y : E} (hy : y ∈ darkSpace A w) : A y ∈ darkSpace A w := by
  rw [darkSpace, Submodule.mem_orthogonal] at hy ⊢
  intro u hu
  have := hA u y
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this]
  exact hy _ (walk_invariant A w hu)

omit hA in
lemma dark_inner_w {y : E} (hy : y ∈ darkSpace A w) : ⟪w, y⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal _ _).1 hy w (w_mem_walk A w)

omit hA in
lemma walk_gen_invariant {x : E} (hx : x ∈ walkSpace A w) : gen A w γ x ∈ walkSpace A w := by
  rw [gen_apply]
  refine Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ (walk_invariant A w hx)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (w_mem_walk A w)))

lemma gen_on_dark {y : E} (hy : y ∈ darkSpace A w) : gen A w γ y = -(Complex.I • A y) := by
  rw [gen_apply, dark_inner_w w hy]
  simp

lemma dark_gen_invariant {y : E} (hy : y ∈ darkSpace A w) : gen A w γ y ∈ darkSpace A w := by
  rw [gen_on_dark w γ hA hy]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (dark_invariant w hA hy))

/-- `D` is the largest `A`-invariant subspace orthogonal to the receiver. -/
theorem darkSpace_largest :
    (∀ y ∈ darkSpace A w, A y ∈ darkSpace A w) ∧ (∀ y ∈ darkSpace A w, ⟪w, y⟫_ℂ = 0) ∧
    ∀ F : Submodule ℂ E, (∀ y ∈ F, A y ∈ F) → (∀ y ∈ F, ⟪w, y⟫_ℂ = 0) → F ≤ darkSpace A w := by
  refine ⟨fun y hy => dark_invariant w hA hy, fun y hy => dark_inner_w w hy, ?_⟩
  intro F hF hFw y hy
  rw [darkSpace, Submodule.mem_orthogonal]
  intro u hu
  -- every walk vector is orthogonal to y
  have key : ∀ k : ℕ, ⟪(A ^ k) w, y⟫_ℂ = 0 := by
    intro k
    induction k generalizing y with
    | zero => simpa using hFw y hy
    | succ k ih =>
      have h1 := hA ((A ^ k) w) y
      simp only [ContinuousLinearMap.coe_coe] at h1
      rw [pow_succ', ContinuousLinearMap.mul_apply, h1]
      exact ih (hF y hy)
  unfold walkSpace at hu
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact key k
  | zero => simp
  | add x z _ _ hx hz => rw [inner_add_left, hx, hz, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

lemma pow_symm (k : ℕ) (x y : E) : ⟪(A ^ k) x, y⟫_ℂ = ⟪x, (A ^ k) y⟫_ℂ := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have h1 := hA ((A ^ k) x) y
    simp only [ContinuousLinearMap.coe_coe] at h1
    rw [pow_succ', ContinuousLinearMap.mul_apply, h1, ih, ← ContinuousLinearMap.mul_apply, ← pow_succ,
      pow_succ']

/-- If every power of the generator sends `z` to something the receiver cannot see,
then `z` is dark. -/
lemma dark_of_gen_orth {z : E} (hz : ∀ k : ℕ, ⟪w, (gen A w γ ^ k) z⟫_ℂ = 0) :
    z ∈ darkSpace A w := by
  have key : ∀ k : ℕ, (gen A w γ ^ k) z = (-Complex.I) ^ k • (A ^ k) z ∧
      ⟪w, (A ^ k) z⟫_ℂ = 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simp, by simpa using hz 0⟩
    | succ k ih =>
      have hG : (gen A w γ ^ (k + 1)) z = (-Complex.I) ^ (k + 1) • (A ^ (k + 1)) z := by
        rw [pow_succ', ContinuousLinearMap.mul_apply, ih.1, map_smul, gen_apply, ih.2,
          show (A ^ (k + 1)) z = A ((A ^ k) z) by rw [pow_succ', ContinuousLinearMap.mul_apply],
          pow_succ']
        simp only [zero_smul, smul_zero, sub_zero, smul_neg, smul_smul]
        rw [← neg_smul]
        congr 1
        ring
      refine ⟨hG, ?_⟩
      have h := hz (k + 1)
      rw [hG, inner_smul_right] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
  rw [darkSpace, Submodule.mem_orthogonal]
  intro u hu
  unfold walkSpace at hu
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; rw [pow_symm hA]; exact (key k).2
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-! ## The projection onto the dark subspace commutes with the generator -/

lemma walk_eq_dark_orth : (darkSpace A w)ᗮ = walkSpace A w := by
  rw [darkSpace]; exact Submodule.orthogonal_orthogonal _

lemma proj_comm : Commute (darkSpace A w).starProjection (gen A w γ) := by
  set P := (darkSpace A w).starProjection
  set G := gen A w γ
  show P * G = G * P
  ext x
  change P (G x) = G (P x)
  have h1 : x - P x ∈ walkSpace A w := by
    rw [← walk_eq_dark_orth w hA]; exact Submodule.sub_starProjection_mem_orthogonal x
  have h2 : P x ∈ darkSpace A w := Submodule.starProjection_apply_mem _ x
  have h3 : G (x - P x) ∈ (darkSpace A w)ᗮ := by
    rw [walk_eq_dark_orth w hA]; exact walk_gen_invariant w γ h1
  have hx : x = P x + (x - P x) := by abel
  calc P (G x) = P (G (P x) + G (x - P x)) := by rw [← map_add, ← hx]
    _ = G (P x) := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (dark_gen_invariant w γ hA h2),
        (Submodule.starProjection_apply_eq_zero_iff _).mpr h3, add_zero]

lemma proj_flow (t : ℝ) :
    Commute (darkSpace A w).starProjection (exp (t • gen A w γ)) := by
  apply Commute.exp_right
  have h := proj_comm w γ hA
  show _ * _ = _ * _
  ext x
  have h' := congrArg (fun T : E →L[ℂ] E => T x) h
  simp only [ContinuousLinearMap.mul_apply] at h'
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, h']
  rw [← h', ContinuousLinearMap.map_smul_of_tower]

omit hA in
lemma flow_hasDerivAt (x : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • gen A w γ) x)
      (gen A w γ (exp (t • gen A w γ) x)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (gen A w γ) t
  have h2 := (((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t h
  simpa [Function.comp_def] using h2

omit hA in
lemma flow_hasDerivAt_right (x : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • gen A w γ) x)
      (exp (t • gen A w γ) (gen A w γ x)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (gen A w γ) t
  have h2 := (((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t h
  simpa [Function.comp_def] using h2

lemma re_inner_gen (v : E) :
    (⟪v, gen A w γ v⟫_ℂ).re = -(γ / 2) * ‖⟪w, v⟫_ℂ‖ ^ 2 := by
  have hreal : (⟪v, A v⟫_ℂ).im = 0 := by
    have h1 := hA v v
    simp only [ContinuousLinearMap.coe_coe] at h1
    have h2 := inner_conj_symm (𝕜 := ℂ) v (A v)
    rw [h1] at h2
    exact Complex.conj_eq_iff_im.mp h2
  have hw : ⟪v, w⟫_ℂ = conj ⟪w, v⟫_ℂ := (inner_conj_symm v w).symm
  rw [gen_apply, inner_sub_right, inner_neg_right, inner_smul_right, inner_smul_right,
    inner_smul_right, hw, Complex.mul_conj]
  simp [Complex.sub_re, Complex.mul_re, hreal, Complex.normSq_eq_norm_sq]
  exact Or.inl (by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _)

lemma normsq_hasDerivAt (x : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ‖exp (u • gen A w γ) x‖ ^ 2)
      (-γ * ‖⟪w, exp (t • gen A w γ) x⟫_ℂ‖ ^ 2) t := by
  have hψ := flow_hasDerivAt (A := A) w γ x t
  have hi := hψ.inner ℂ hψ
  have hre := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hi
  have heq : (fun u : ℝ => ‖exp (u • gen A w γ) x‖ ^ 2) =
      (Complex.reCLM ∘ fun u : ℝ => ⟪exp (u • gen A w γ) x, exp (u • gen A w γ) x⟫_ℂ) := by
    funext u
    change ‖exp (u • gen A w γ) x‖ ^ 2 = (⟪exp (u • gen A w γ) x, exp (u • gen A w γ) x⟫_ℂ).re
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [heq]
  refine hre.congr_deriv ?_
  change (⟪exp (t • gen A w γ) x, gen A w γ (exp (t • gen A w γ) x)⟫_ℂ +
    ⟪gen A w γ (exp (t • gen A w γ) x), exp (t • gen A w γ) x⟫_ℂ).re = -γ * _
  rw [Complex.add_re, ← inner_conj_symm (gen A w γ (exp (t • gen A w γ) x)) (exp (t • gen A w γ) x),
    Complex.conj_re, re_inner_gen w γ hA]
  ring

lemma flow_antitone (hγ : 0 ≤ γ) (x : E) :
    Antitone (fun u : ℝ => ‖exp (u • gen A w γ) x‖ ^ 2) := by
  apply antitone_of_deriv_nonpos
  · exact fun u => (normsq_hasDerivAt w γ hA x u).differentiableAt
  · intro u
    rw [(normsq_hasDerivAt w γ hA x u).deriv]
    have : 0 ≤ γ * ‖⟪w, exp (u • gen A w γ) x⟫_ℂ‖ ^ 2 := by positivity
    linarith

omit hA in
lemma flow_zero (x : E) : exp ((0 : ℝ) • gen A w γ) x = x := by
  rw [zero_smul, exp_zero, ContinuousLinearMap.one_apply]

/-- The dark part is carried without loss. -/
lemma dark_norm_const {y : E} (hy : y ∈ darkSpace A w) (t : ℝ) :
    ‖exp (t • gen A w γ) y‖ = ‖y‖ := by
  have hmem : ∀ u : ℝ, exp (u • gen A w γ) y ∈ darkSpace A w := by
    intro u
    rw [← Submodule.starProjection_eq_self_iff]
    have h := congrArg (fun T : E →L[ℂ] E => T y) (proj_flow w γ hA u).eq
    simp only [ContinuousLinearMap.mul_apply] at h
    rw [h, Submodule.starProjection_eq_self_iff.mpr hy]
  have hc := is_const_of_deriv_eq_zero (f := fun u : ℝ => ‖exp (u • gen A w γ) y‖ ^ 2)
    (fun u => (normsq_hasDerivAt w γ hA y u).differentiableAt)
    (fun u => by rw [(normsq_hasDerivAt w γ hA y u).deriv, dark_inner_w w (hmem u)]; simp) t 0
  simp only [flow_zero w γ] at hc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hc

lemma walk_flow {x : E} (hx : x ∈ walkSpace A w) (t : ℝ) :
    exp (t • gen A w γ) x ∈ walkSpace A w := by
  rw [← walk_eq_dark_orth w hA, ← Submodule.starProjection_apply_eq_zero_iff (darkSpace A w)]
  have h := congrArg (fun T : E →L[ℂ] E => T x) (proj_flow w γ hA t).eq
  simp only [ContinuousLinearMap.mul_apply] at h
  rw [h, (Submodule.starProjection_apply_eq_zero_iff _).mpr (by rwa [walk_eq_dark_orth w hA]),
    map_zero]

/-! ## Strict loss on the walk space -/

lemma strict_contraction (hγ : 0 < γ) {x : E} (hx : x ∈ walkSpace A w) (hx0 : x ≠ 0) :
    ‖exp ((1 : ℝ) • gen A w γ) x‖ < ‖x‖ := by
  set G := gen A w γ
  by_contra hcon
  push Not at hcon
  set f := fun u : ℝ => ‖exp (u • G) x‖ ^ 2 with hf
  have hanti := flow_antitone w γ hA hγ.le x
  have hconst : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = f 0 := by
    intro u hu
    apply le_antisymm (hanti hu.1)
    calc f 0 = ‖x‖ ^ 2 := by simp [f]
      _ ≤ f 1 := by
        simp only [f]
        exact pow_le_pow_left₀ (norm_nonneg _) hcon 2
      _ ≤ f u := hanti hu.2
  -- the receiver sees nothing on (0,1), for every power of G
  have hzero : ∀ k : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ⟪w, exp (u • G) ((G ^ k) x)⟫_ℂ = 0 := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hev : f =ᶠ[𝓝 u] fun _ => f 0 := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        exact hconst v (Set.Ioo_subset_Icc_self hv)
      have hd0 : HasDerivAt f 0 u := (hasDerivAt_const u (f 0)).congr_of_eventuallyEq hev
      have hd := normsq_hasDerivAt w γ hA x u
      have h := hd.unique hd0
      have h2 : ‖⟪w, exp (u • G) x⟫_ℂ‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · linarith
        · exact h
      simpa using h2
    | succ k ih =>
      intro u hu
      set g := fun v : ℝ => ⟪w, exp (v • G) ((G ^ k) x)⟫_ℂ
      have hev : g =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        exact ih v hv
      have hd0 : HasDerivAt g 0 u := (hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hev
      have hd : HasDerivAt g ⟪w, exp (u • G) (G ((G ^ k) x))⟫_ℂ u := by
        have := (hasDerivAt_const u w).inner ℂ (flow_hasDerivAt_right (A := A) w γ ((G ^ k) x) u)
        rw [inner_zero_left, add_zero] at this
        exact this
      have h := hd.unique hd0
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact h
  set z := exp ((1 / 2 : ℝ) • G) x
  have hz : ∀ k : ℕ, ⟪w, (G ^ k) z⟫_ℂ = 0 := by
    intro k
    have hcomm : Commute (exp ((1 / 2 : ℝ) • G)) (G ^ k) :=
      (Commute.exp_left ((Commute.refl G).smul_left (1 / 2 : ℝ))).pow_right k
    have h := congrArg (fun T : E →L[ℂ] E => T x) hcomm.eq
    simp only [ContinuousLinearMap.mul_apply] at h
    simp only [z]
    rw [← h]
    exact hzero k (1 / 2) ⟨by norm_num, by norm_num⟩
  have hzD : z ∈ darkSpace A w := dark_of_gen_orth w γ hA hz
  have hzK : z ∈ walkSpace A w := walk_flow w γ hA hx _
  have hz0 : z = 0 := by
    have := (Submodule.mem_orthogonal _ _).1 hzD z hzK
    exact inner_self_eq_zero.mp this
  apply hx0
  have hinv : exp (-((1 / 2 : ℝ) • G)) * exp ((1 / 2 : ℝ) • G) = 1 := by
    rw [← exp_add_comm' (Commute.refl ((1 / 2 : ℝ) • G)).neg_left, neg_add_cancel, exp_zero]
  have h := congrArg (fun T : E →L[ℂ] E => T x) hinv
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at h
  rw [← h]
  change exp (-((1 / 2 : ℝ) • G)) z = 0
  rw [hz0, map_zero]

/-- A uniform loss factor per unit time on the walk space. -/
lemma uniform_contraction (hγ : 0 < γ) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x ∈ walkSpace A w, ‖exp ((1 : ℝ) • gen A w γ) x‖ ≤ c * ‖x‖ := by
  set T := exp ((1 : ℝ) • gen A w γ)
  set S := (walkSpace A w : Set E) ∩ Metric.sphere (0 : E) 1
  have hS : IsCompact S :=
    (isCompact_sphere (0 : E) 1).inter_left (Submodule.closed_of_finiteDimensional _)
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0, hmax⟩ := hS.exists_isMaxOn hne T.continuous.norm.continuousOn
    have hn0 : ‖x0‖ = 1 := mem_sphere_zero_iff_norm.mp hx0.2
    refine ⟨‖T x0‖, norm_nonneg _, ?_, ?_⟩
    · have hx0ne : x0 ≠ 0 := by
        intro h; rw [h, norm_zero] at hn0; exact zero_ne_one hn0
      have := strict_contraction w γ hA hγ hx0.1 hx0ne
      rwa [hn0] at this
    · intro x hx
      by_cases h0 : x = 0
      · simp [h0]
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
      have hu : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ S := by
        refine ⟨Submodule.smul_mem _ _ hx, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul]
        simp [hpos.ne']
      have h1 := hmax hu
      simp only [Set.mem_setOf_eq, map_smul, norm_smul] at h1
      have h2 : ‖((‖x‖⁻¹ : ℝ) : ℂ)‖ = ‖x‖⁻¹ := by simp
      rw [h2] at h1
      rw [inv_mul_le_iff₀ hpos] at h1
      linarith [mul_comm ‖x‖ ‖T x0‖]
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    exfalso
    apply hne
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul]
    simp [hpos.ne']

lemma walk_decay (hγ : 0 < γ) {x : E} (hx : x ∈ walkSpace A w) :
    Tendsto (fun t : ℝ => ‖exp (t • gen A w γ) x‖) atTop (𝓝 0) := by
  set G := gen A w γ
  obtain ⟨c, hc0, hc1, hc⟩ := uniform_contraction w γ hA hγ
  have hgeom : ∀ n : ℕ, ∀ y ∈ walkSpace A w, ‖exp ((n : ℝ) • G) y‖ ≤ c ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      have hsplit : exp (((n + 1 : ℕ) : ℝ) • G) = exp ((1 : ℝ) • G) * exp ((n : ℝ) • G) := by
        rw [← exp_add_comm' (((Commute.refl G).smul_left (1 : ℝ)).smul_right (n : ℝ))]
        congr 1
        push_cast
        rw [add_smul, add_comm]
      rw [hsplit, ContinuousLinearMap.mul_apply]
      calc ‖exp ((1 : ℝ) • G) (exp ((n : ℝ) • G) y)‖ ≤ c * ‖exp ((n : ℝ) • G) y‖ :=
            hc _ (walk_flow w γ hA hy _)
        _ ≤ c * (c ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (ih y hy) hc0
        _ = c ^ (n + 1) * ‖y‖ := by ring
  have hle : ∀ t : ℝ, 0 ≤ t → ‖exp (t • G) x‖ ≤ c ^ (⌊t⌋₊) * ‖x‖ := by
    intro t ht
    have h1 := flow_antitone w γ hA hγ.le x (Nat.floor_le ht)
    have h2 : ‖exp (t • G) x‖ ≤ ‖exp ((⌊t⌋₊ : ℝ) • G) x‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
    exact h2.trans (hgeom _ x hx)
  have hlim : Tendsto (fun t : ℝ => c ^ (⌊t⌋₊) * ‖x‖) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
      (tendsto_nat_floor_atTop (α := ℝ))).mul_const ‖x‖
    simpa using this
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact hle t ht

/-! ## Main statements -/

/-- Norm of the evolved state tends to the squared length of the source's dark projection. -/
theorem norm_sq_tendsto_dark (hγ : 0 < γ) (s : E) :
    Tendsto (fun t : ℝ => ‖exp (t • gen A w γ) s‖ ^ 2) atTop
      (𝓝 (‖(darkSpace A w).starProjection s‖ ^ 2)) := by
  set G := gen A w γ
  set P := (darkSpace A w).starProjection
  have h1 : ∀ t : ℝ, ‖exp (t • G) s‖ ^ 2 = ‖P s‖ ^ 2 + ‖exp (t • G) (s - P s)‖ ^ 2 := by
    intro t
    rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (exp (t • G) s) (darkSpace A w),
      Submodule.starProjection_orthogonal]
    have h := congrArg (fun T : E →L[ℂ] E => T s) (proj_flow w γ hA t).eq
    simp only [ContinuousLinearMap.mul_apply] at h
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
    change ‖P (exp (t • G) s)‖ ^ 2 + ‖exp (t • G) s - P (exp (t • G) s)‖ ^ 2 = _
    rw [h, dark_norm_const w γ hA (Submodule.starProjection_apply_mem _ s), map_sub]
  have h2 : s - P s ∈ walkSpace A w := by
    rw [← walk_eq_dark_orth w hA]; exact Submodule.sub_starProjection_mem_orthogonal s
  have h3 := ((walk_decay w γ hA hγ h2).pow 2).const_add (‖P s‖ ^ 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
  simpa only [h1] using h3

/-- Eventual capture: for a unit source, the captured probability `1 - ‖ψ(t)‖²` tends to
`1 - ‖P_D s‖²`. -/
theorem capture_tendsto (hγ : 0 < γ) (s : E) :
    Tendsto (fun t : ℝ => 1 - ‖exp (t • gen A w γ) s‖ ^ 2) atTop
      (𝓝 (1 - ‖(darkSpace A w).starProjection s‖ ^ 2)) :=
  (norm_sq_tendsto_dark w γ hA hγ s).const_sub 1

/-- For a unit source the eventual capture equals the squared projection onto the walk space
(the quantity computed exactly in the finite tables). -/
theorem capture_eq_walk_projection (s : E) (hs : ‖s‖ = 1) :
    1 - ‖(darkSpace A w).starProjection s‖ ^ 2 = ‖(darkSpace A w)ᗮ.starProjection s‖ ^ 2 ∧
      (darkSpace A w)ᗮ = walkSpace A w := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection s (darkSpace A w)
  rw [hs] at h
  exact ⟨by linarith, walk_eq_dark_orth w hA⟩

/-- Capture never exceeds the eventual value at any time (the dark part is never lost). -/
theorem capture_le (s : E) (t : ℝ) :
    1 - ‖exp (t • gen A w γ) s‖ ^ 2 ≤ 1 - ‖(darkSpace A w).starProjection s‖ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (exp (t • gen A w γ) s) (darkSpace A w)
  have h2 := congrArg (fun T : E →L[ℂ] E => T s) (proj_flow w γ hA t).eq
  simp only [ContinuousLinearMap.mul_apply] at h2
  rw [h2, dark_norm_const w γ hA (Submodule.starProjection_apply_mem _ s)] at h
  nlinarith [sq_nonneg ‖(darkSpace A w)ᗮ.starProjection (exp (t • gen A w γ) s)‖]

end BridgeProof
