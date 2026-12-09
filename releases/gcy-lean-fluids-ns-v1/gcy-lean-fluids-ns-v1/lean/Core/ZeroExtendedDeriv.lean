/-
c-closures, 27 Oct 2026. GCY.
Derivatives of product test fields `θ(x,t) = φ(t) • c(x)` in the book's operators
(`JustCheckin.Statement.timePartial`, `partial`, `laplacian`, `divergence`).
-/
import NSLemmas.UnprovedTargets
import ZeroExtendedCore

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace CClosures
open JustCheckin JustCheckin.Statement

theorem uniqueDiffOn_dom : UniqueDiffOn ℝ domain := by
  change UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ))
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))

/-- The Fréchet derivative of a product field. -/
theorem fderiv_prod_field (φ : ℝ → ℝ) (c : R3 → R3) (hφ : Differentiable ℝ φ)
    (hc : Differentiable ℝ c) (z : R3 × ℝ) (v : R3) (s : ℝ) :
    fderiv ℝ (fun w : R3 × ℝ => φ w.2 • c w.1) z (v, s)
      = φ z.2 • fderiv ℝ c z.1 v + (s * deriv φ z.2) • c z.1 := by
  have h1 : HasFDerivAt (fun w : R3 × ℝ => φ w.2)
      ((fderiv ℝ φ z.2).comp (ContinuousLinearMap.snd ℝ R3 ℝ)) z :=
    (hφ z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h2 : HasFDerivAt (fun w : R3 × ℝ => c w.1)
      ((fderiv ℝ c z.1).comp (ContinuousLinearMap.fst ℝ R3 ℝ)) z :=
    (hc z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h3 : HasFDerivAt (fun w : R3 × ℝ => φ w.2 • c w.1)
      (φ z.2 • (fderiv ℝ c z.1).comp (ContinuousLinearMap.fst ℝ R3 ℝ) +
        ((fderiv ℝ φ z.2).comp (ContinuousLinearMap.snd ℝ R3 ℝ)).smulRight (c z.1)) z := h1.smul h2
  rw [h3.fderiv]
  have h4 : fderiv ℝ φ z.2 s = s * deriv φ z.2 := by
    have : fderiv ℝ φ z.2 s = s • fderiv ℝ φ z.2 1 := by
      rw [← map_smul]; simp
    rw [this, smul_eq_mul]; rfl
  simp [h4]

theorem derivative_prod_field (φ : ℝ → ℝ) (c : R3 → R3) (hφ : ContDiff ℝ ∞ φ)
    (hc : ContDiff ℝ ∞ c) (z : R3 × ℝ) (hz : z ∈ domain) :
    derivative (fun w : R3 × ℝ => φ w.2 • c w.1) z = fderiv ℝ (fun w : R3 × ℝ => φ w.2 • c w.1) z := by
  have hF : ContDiff ℝ ∞ (fun w : R3 × ℝ => φ w.2 • c w.1) :=
    (hφ.comp contDiff_snd).smul (hc.comp contDiff_fst)
  unfold derivative
  exact DifferentiableAt.fderivWithin (hF.differentiable (by simp) z) (uniqueDiffOn_dom z hz)

theorem partial_prod_field (φ : ℝ → ℝ) (c : R3 → R3) (hφ : ContDiff ℝ ∞ φ)
    (hc : ContDiff ℝ ∞ c) (j : Fin 3) (z : R3 × ℝ) (hz : z ∈ domain) :
    «partial» j (fun w : R3 × ℝ => φ w.2 • c w.1) z
      = φ z.2 • fderiv ℝ c z.1 (EuclideanSpace.single j 1) := by
  unfold «partial»
  rw [derivative_prod_field φ c hφ hc z hz]
  have := fderiv_prod_field φ c (hφ.differentiable (by simp)) (hc.differentiable (by simp)) z
    (EuclideanSpace.single j 1) 0
  simpa [spatialDirection] using this

theorem timePartial_prod_field (φ : ℝ → ℝ) (c : R3 → R3) (hφ : ContDiff ℝ ∞ φ)
    (hc : ContDiff ℝ ∞ c) (z : R3 × ℝ) (hz : z ∈ domain) :
    timePartial (fun w : R3 × ℝ => φ w.2 • c w.1) z = deriv φ z.2 • c z.1 := by
  unfold timePartial
  rw [derivative_prod_field φ c hφ hc z hz]
  have := fderiv_prod_field φ c (hφ.differentiable (by simp)) (hc.differentiable (by simp)) z 0 1
  simpa [timeDirection] using this

/-- The spatial Laplacian of a product field, in the book's `laplacian`. -/
theorem laplacian_prod_field (φ : ℝ → ℝ) (c : R3 → R3) (hφ : ContDiff ℝ ∞ φ)
    (hc : ContDiff ℝ ∞ c) (z : R3 × ℝ) (hz : z ∈ domain) :
    laplacian (fun w : R3 × ℝ => φ w.2 • c w.1) z
      = φ z.2 • ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ c y (EuclideanSpace.single j 1)) z.1
          (EuclideanSpace.single j 1) := by
  unfold laplacian
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcj : ContDiff ℝ ∞ (fun y => fderiv ℝ c y (EuclideanSpace.single j 1)) :=
    (hc.fderiv_right (by simp)).clm_apply contDiff_const
  have heq : EqOn («partial» j (fun w : R3 × ℝ => φ w.2 • c w.1))
      (fun w : R3 × ℝ => φ w.2 • fderiv ℝ c w.1 (EuclideanSpace.single j 1)) domain :=
    fun w hw => partial_prod_field φ c hφ hc j w hw
  have hsplit : «partial» j («partial» j (fun w : R3 × ℝ => φ w.2 • c w.1)) z
      = fderivWithin ℝ («partial» j (fun w : R3 × ℝ => φ w.2 • c w.1)) domain z
          (spatialDirection j) := rfl
  rw [hsplit, fderivWithin_congr heq (heq hz)]
  exact partial_prod_field φ (fun y => fderiv ℝ c y (EuclideanSpace.single j 1)) hφ hcj j z hz

/-- The divergence of a product field. -/
theorem divergence_prod_field (φ : ℝ → ℝ) (c : R3 → R3) (hφ : ContDiff ℝ ∞ φ)
    (hc : ContDiff ℝ ∞ c) (z : R3 × ℝ) (hz : z ∈ domain) :
    divergence (fun w : R3 × ℝ => φ w.2 • c w.1) z
      = φ z.2 * ∑ j : Fin 3, (fderiv ℝ c z.1 (EuclideanSpace.single j 1)) j := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partial_prod_field φ c hφ hc j z hz]
  simp

end CClosures
