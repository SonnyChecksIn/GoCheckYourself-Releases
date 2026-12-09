import NSClose.Literal
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Exp

/- Linear-growth part (28 Oct 2026). Sonny.
   Calculus on the open half space-time `t > 0`: directional derivatives, product rules,
   space slices, the vanishing flux of a compactly supported field, and the book's operators
   read as ordinary derivatives. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

namespace OriginalWording.LinearGrowth
open JustCheckin

/-- Positive times. -/
def P : Set SpaceTime := univ ×ˢ Ioi (0 : ℝ)

theorem isOpen_P : IsOpen P := isOpen_univ.prod isOpen_Ioi

theorem mem_P {z : SpaceTime} : z ∈ P ↔ 0 < z.2 := by simp [P]

theorem P_subset : P ⊆ domain := fun z hz => ⟨mem_univ _, le_of_lt (mem_P.1 hz)⟩

theorem domain_mem_nhds {z : SpaceTime} (hz : z ∈ P) : domain ∈ 𝓝 z :=
  Filter.mem_of_superset (isOpen_P.mem_nhds hz) P_subset

/-- Directional derivative of a field of space-time. -/
def dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : SpaceTime) (F : SpaceTime → E) (z : SpaceTime) : E := fderiv ℝ F z d

/-- The spatial unit directions. -/
abbrev e (k : Fin 3) : SpaceTime := spatialDirection k

section Rules
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dir_add {F G : SpaceTime → E} {z : SpaceTime} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) (d : SpaceTime) :
    dir d (fun w => F w + G w) z = dir d F z + dir d G z := by
  simp only [dir, fderiv_fun_add hF hG, ContinuousLinearMap.add_apply]

theorem dir_sub {F G : SpaceTime → E} {z : SpaceTime} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) (d : SpaceTime) :
    dir d (fun w => F w - G w) z = dir d F z - dir d G z := by
  simp only [dir, fderiv_fun_sub hF hG, ContinuousLinearMap.sub_apply]

theorem dir_mul {f g : SpaceTime → ℝ} {z : SpaceTime} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (d : SpaceTime) :
    dir d (fun w => f w * g w) z = dir d f z * g z + f z * dir d g z := by
  simp only [dir, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem dir_const_mul {f : SpaceTime → ℝ} {z : SpaceTime} (hf : DifferentiableAt ℝ f z)
    (c : ℝ) (d : SpaceTime) :
    dir d (fun w => c * f w) z = c * dir d f z := by
  simp only [dir, fderiv_const_mul hf c, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem dir_inner {F G : SpaceTime → Space} {z : SpaceTime} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) (d : SpaceTime) :
    dir d (fun w => ⟪F w, G w⟫_ℝ) z = ⟪dir d F z, G z⟫_ℝ + ⟪F z, dir d G z⟫_ℝ := by
  simp only [dir, fderiv_inner_apply ℝ hF hG]
  ring

theorem hasFDerivAt_comp_apply {F : SpaceTime → Space} {z : SpaceTime}
    (hF : DifferentiableAt ℝ F z) (i : Fin 3) :
    HasFDerivAt (fun w => F w i)
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ F z)) z :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp z hF.hasFDerivAt

theorem differentiableAt_apply {F : SpaceTime → Space} {z : SpaceTime}
    (hF : DifferentiableAt ℝ F z) (i : Fin 3) : DifferentiableAt ℝ (fun w => F w i) z :=
  (hasFDerivAt_comp_apply hF i).differentiableAt

theorem dir_apply {F : SpaceTime → Space} {z : SpaceTime} (hF : DifferentiableAt ℝ F z)
    (i : Fin 3) (d : SpaceTime) : dir d (fun w => F w i) z = dir d F z i := by
  simp only [dir, (hasFDerivAt_comp_apply hF i).fderiv]
  rfl

end Rules

/-! ### Smooth fields on `t > 0` -/

theorem differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : ContDiffOn ℝ ∞ F P) {z : SpaceTime} (hz : z ∈ P) :
    DifferentiableAt ℝ F z :=
  (hF.contDiffAt (isOpen_P.mem_nhds hz)).differentiableAt (by simp)

theorem contDiffOn_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : ContDiffOn ℝ ∞ F P) (d : SpaceTime) :
    ContDiffOn ℝ ∞ (dir d F) P :=
  (hF.fderiv_of_isOpen isOpen_P (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_apply {F : SpaceTime → Space} (hF : ContDiffOn ℝ ∞ F P) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun w => F w i) P :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hF

/-! ### The book's operators at `t > 0` -/

theorem derivative_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) {z : SpaceTime} (hz : z ∈ P) :
    Statement.derivative F z = fderiv ℝ F z :=
  fderivWithin_of_mem_nhds (domain_mem_nhds hz)

theorem partial_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin 3) (F : SpaceTime → E) {z : SpaceTime} (hz : z ∈ P) :
    Statement.«partial» k F z = dir (e k) F z := by
  simp only [Statement.«partial», derivative_eq F hz, dir]

theorem timePartial_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) {z : SpaceTime} (hz : z ∈ P) :
    Statement.timePartial F z = dir timeDirection F z := by
  simp only [Statement.timePartial, derivative_eq F hz, dir]

theorem laplacian_eq (F : Velocity) {z : SpaceTime} (hz : z ∈ P) :
    Statement.laplacian F z = ∑ k : Fin 3, dir (e k) (dir (e k) F) z := by
  unfold Statement.laplacian
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [partial_eq k _ hz]
  simp only [dir]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_P.mem_nhds hz] with w hw
  rw [partial_eq k _ hw]

theorem divergence_eq (F : Velocity) {z : SpaceTime} (hz : z ∈ P) :
    Statement.divergence F z = ∑ k : Fin 3, dir (e k) F z k := by
  unfold Statement.divergence
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [partial_eq k _ hz]

theorem spatial_argument (a : Space) : ((a, 0) : SpaceTime) = ∑ i : Fin 3, a i • e i := by
  apply Prod.ext
  · ext j
    simp [spatialDirection, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [spatialDirection, Prod.snd_sum]

theorem fderiv_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime → E) (z : SpaceTime) (a : Space) :
    fderiv ℝ F z (a, 0) = ∑ i : Fin 3, a i • dir (e i) F z := by
  rw [spatial_argument a, map_sum]
  simp [dir, map_smul]

/-! ### Space slices and the vanishing flux -/

theorem hasFDerivAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} {x : Space} {t : ℝ} (hF : DifferentiableAt ℝ F (x, t)) :
    HasFDerivAt (fun y : Space => F (y, t))
      ((fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ Space ℝ)) x := by
  have h1 : HasFDerivAt (fun y : Space => ((y, t) : SpaceTime))
      (ContinuousLinearMap.inl ℝ Space ℝ) x :=
    (ContinuousLinearMap.inl ℝ Space ℝ).hasFDerivAt.add_const (0, t) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y => by simp))
  exact hF.hasFDerivAt.comp x h1

theorem fderiv_slice_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} {x : Space} {t : ℝ} (hF : DifferentiableAt ℝ F (x, t)) (k : Fin 3) :
    fderiv ℝ (fun y : Space => F (y, t)) x (EuclideanSpace.single k 1) = dir (e k) F (x, t) := by
  rw [(hasFDerivAt_slice hF).fderiv]
  rfl

theorem hasDerivAt_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} {x : Space} {t : ℝ} (hF : DifferentiableAt ℝ F (x, t)) :
    HasDerivAt (fun s : ℝ => F (x, s)) (dir timeDirection F (x, t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((x, s) : SpaceTime)) timeDirection t := by
    have := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    simpa [timeDirection] using this
  exact hF.hasFDerivAt.comp_hasDerivAt t h1

/-- A field that vanishes for `‖x‖ > ρ` vanishes on a neighbourhood of each such point,
so its derivatives vanish there too. -/
theorem fderiv_eq_zero_of_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} {ρ : ℝ} (hF : ∀ z : SpaceTime, ρ < ‖z.1‖ → F z = 0)
    {z : SpaceTime} (hz : ρ < ‖z.1‖) : fderiv ℝ F z = 0 := by
  have hopen : IsOpen {w : SpaceTime | ρ < ‖w.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have : F =ᶠ[𝓝 z] fun _ => (0 : E) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact hF w hw
  rw [this.fderiv_eq]
  simp

theorem dir_eq_zero_of_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} {ρ : ℝ} (hF : ∀ z : SpaceTime, ρ < ‖z.1‖ → F z = 0)
    (d : SpaceTime) {z : SpaceTime} (hz : ρ < ‖z.1‖) : dir d F z = 0 := by
  simp [dir, fderiv_eq_zero_of_far hF hz]

/-- Integrability of a slice that is continuous and vanishes outside a ball. -/
theorem integrable_of_far {g : Space → ℝ} (hg : Continuous g) {ρ : ℝ}
    (hfar : ∀ x : Space, ρ < ‖x‖ → g x = 0) : Integrable g := by
  have hK : IsCompact (Metric.closedBall (0 : Space) ρ) := isCompact_closedBall 0 ρ
  have h1 : IntegrableOn g (Metric.closedBall (0 : Space) ρ) :=
    hg.continuousOn.integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp h1
  intro x hx
  by_contra h
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
  exact hx (hfar x h)

theorem continuous_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : ContinuousOn F domain) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun y : Space => F (y, t)) :=
  hF.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨mem_univ _, ht⟩)

/-- The vanishing flux: the integral over space of a spatial derivative of a field that is
smooth on `t > 0` and vanishes far out is zero. -/
theorem integral_dir_eq_zero {F : SpaceTime → ℝ} (hF : ContDiffOn ℝ ∞ F P) {ρ : ℝ}
    (hfar : ∀ z : SpaceTime, ρ < ‖z.1‖ → F z = 0) {t : ℝ} (ht : 0 < t) (k : Fin 3) :
    ∫ x : Space, dir (e k) F (x, t) = 0 := by
  have hP : ∀ x : Space, ((x, t) : SpaceTime) ∈ P := fun x => mem_P.2 ht
  set g : Space → ℝ := fun y => F (y, t) with hgdef
  have hgd : ∀ x, DifferentiableAt ℝ g x := fun x =>
    (hasFDerivAt_slice (differentiableAt_of_contDiffOn hF (hP x))).differentiableAt
  have hgfar : ∀ x : Space, ρ < ‖x‖ → g x = 0 := fun x hx => hfar (x, t) hx
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 (fun x => (hgd x).continuousAt)
  have hdc : Continuous (fun x => dir (e k) F (x, t)) := by
    have h1 : ContinuousOn (dir (e k) F) P := (contDiffOn_dir hF (e k)).continuousOn
    exact h1.comp_continuous (continuous_id.prodMk continuous_const) hP
  have heq : ∀ x, fderiv ℝ g x (EuclideanSpace.single k 1) = dir (e k) F (x, t) := fun x =>
    fderiv_slice_apply (differentiableAt_of_contDiffOn hF (hP x)) k
  have hdfar : ∀ x : Space, ρ < ‖x‖ → dir (e k) F (x, t) = 0 := fun x hx =>
    dir_eq_zero_of_far hfar (e k) (z := (x, t)) hx
  have hint1 : Integrable (fun x => dir (e k) F (x, t)) := integrable_of_far hdc hdfar
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
    (f := fun _ : Space => (1 : ℝ)) (g := g) (v := EuclideanSpace.single k 1)
    (by simp) (by simpa [heq] using hint1) (by simpa using integrable_of_far hgc hgfar)
    (fun _ _ => differentiableAt_const _) (fun x _ => hgd x)
  simpa [heq] using key

end OriginalWording.LinearGrowth
