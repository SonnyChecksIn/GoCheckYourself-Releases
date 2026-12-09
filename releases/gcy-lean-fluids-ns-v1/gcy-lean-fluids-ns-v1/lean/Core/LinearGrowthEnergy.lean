import LinearGrowthWeight

/- Linear-growth part (28 Oct 2026). GCY.
   The energy step. On a step [t0, t0 + 1/K] inside the growth slab, with the defect zero at
   t0, the weighted energy E_R(t) of the defect with the cutoff at radius R grows at most like
   (t - t0) c R^6 exp(-R^2); a nonzero defect at a later time gives a lower bound that does not
   depend on R. Hence the defect stays zero on the step. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff InnerProductSpace

namespace OriginalWording.LinearGrowth
open JustCheckin

/-! ### Differentiating an energy under the integral sign -/

theorem continuous_slice_P {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpaceTime → E} (hF : ContinuousOn F P) {t : ℝ} (ht : 0 < t) :
    Continuous (fun y : Space => F (y, t)) :=
  hF.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => mem_P.2 ht)

theorem hasDerivAt_energy {Φ : SpaceTime → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ P) {ρ : ℝ}
    (hfar : ∀ z : SpaceTime, ρ < ‖z.1‖ → Φ z = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x : Space, Φ (x, s)) (∫ x : Space, dir timeDirection Φ (x, t)) t := by
  have hD : ContinuousOn (dir timeDirection Φ) P := (contDiffOn_dir hΦ _).continuousOn
  set S : Set ℝ := Icc (t / 2) (3 * t / 2)
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hSpos : ∀ s ∈ S, 0 < s := fun s hs => by have := hs.1; linarith
  have hKc : IsCompact (closedBall (0 : Space) ρ ×ˢ S) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKP : closedBall (0 : Space) ρ ×ˢ S ⊆ P := fun z hz => mem_P.2 (hSpos _ hz.2)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hD.mono hKP)
  have hbound : ∀ x : Space, ∀ s ∈ S,
      ‖dir timeDirection Φ (x, s)‖ ≤ (closedBall (0 : Space) ρ).indicator (fun _ => C) x := by
    intro x s hs
    by_cases hx : x ∈ closedBall (0 : Space) ρ
    · rw [indicator_of_mem hx]
      exact hC _ ⟨hx, hs⟩
    · rw [indicator_of_notMem hx]
      have : ρ < ‖x‖ := by simpa using hx
      rw [dir_eq_zero_of_far hfar _ (z := (x, s)) this, norm_zero]
  have hbint : Integrable ((closedBall (0 : Space) ρ).indicator (fun _ => C)) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have hslice : ∀ s, 0 < s → Integrable (fun x : Space => Φ (x, s)) := fun s hs =>
    integrable_of_far (continuous_slice_P hΦ.continuousOn hs) (fun x hx => hfar (x, s) hx)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Space))
    (F := fun s x => Φ (x, s)) (F' := fun s x => dir timeDirection Φ (x, s)) (x₀ := t)
    (bound := (closedBall (0 : Space) ρ).indicator (fun _ => C)) hS
    (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (continuous_slice_P hΦ.continuousOn hs).aestronglyMeasurable)
    (hslice t ht)
    (continuous_slice_P hD ht).aestronglyMeasurable
    (ae_of_all _ (fun x s hs => hbound x s hs)) hbint
    (ae_of_all _ (fun x s hs => hasDerivAt_time
      (differentiableAt_of_contDiffOn hΦ (mem_P.2 (hSpos s hs)))))
  exact key.2

/-! ### The step -/

theorem density_contDiffOn {ψ : SpaceTime → ℝ} (hψ : ContDiff ℝ ∞ ψ) {δ : SpaceTime → Space}
    (hδ : ContDiffOn ℝ ∞ δ P) : ContDiffOn ℝ ∞ (density ψ δ) P :=
  hψ.contDiffOn.mul (hδ.inner ℝ hδ)

theorem flux_contDiffOn {ν : ℝ} {ψ : SpaceTime → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {δ a b : SpaceTime → Space} (h : DefectData ν δ a b) (k : Fin 3) :
    ContDiffOn ℝ ∞ (flux ν ψ δ a b k) P := by
  unfold flux
  have hδ := h.δ_smooth
  have hD := contDiffOn_dir hδ (e k)
  exact hψ.contDiffOn.mul (((contDiffOn_const.mul (hδ.inner ℝ hD)).sub
    ((contDiffOn_apply h.a_smooth k).mul (hδ.inner ℝ hδ))).sub
    (contDiffOn_const.mul ((contDiffOn_apply hδ k).mul (hδ.inner ℝ h.b_smooth))))

/-- Growth hypotheses on the slab `0 ≤ t ≤ T`. -/
structure Growth (M T : ℝ) (δ a b : SpaceTime → Space) : Prop where
  a_le : ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ T → ‖a z‖ ≤ M * (2 + ‖z.1‖)
  b_le : ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ T → ‖b z‖ ≤ M * (2 + ‖z.1‖)
  δ_le : ∀ z : SpaceTime, 0 ≤ z.2 → z.2 ≤ T → ‖δ z‖ ≤ 2 * (M * (2 + ‖z.1‖))

/-- The zone error at radius `R`. -/
def zoneErr (M ν C R : ℝ) (x : Space) : ℝ :=
  (closedBall (0 : Space) (2 * R)).indicator (fun _ => Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2))) x

/-- The source is at most the zone error, at every point of the step. -/
theorem source_le_zoneErr {ν M T C R t0 : ℝ} {δ a b : SpaceTime → Space} (hν : 0 < ν)
    (hM : 0 ≤ M) (hg : Growth M T δ a b) (hC0 : 0 ≤ C)
    (hC : ∀ y : Space, ‖fderiv ℝ chi1 y‖ ≤ C) (hR : 1 ≤ R) {x : Space} {t : ℝ}
    (ht0 : t0 ≤ t) (htK : t ≤ t0 + 1 / Kc M ν) (htT : t ≤ T) (h0 : 0 ≤ t0) :
    source ν (weight R (Kc M ν) t0) δ a b (x, t) ≤ zoneErr M ν C R x := by
  set K := Kc M ν
  have hK : 0 < K := Kc_pos hM hν
  set z : SpaceTime := (x, t)
  set ψ := weight R K t0
  set l := lam K t0 t
  have hl1 : 1 ≤ l := by
    have : 0 ≤ K * (t - t0) := mul_nonneg hK.le (by linarith)
    simp only [l, lam]; linarith
  have hl2 : l ≤ 2 := by
    have h1 : K * (t - t0) ≤ K * (1 / K) := mul_le_mul_of_nonneg_left (by linarith) hK.le
    rw [mul_one_div_cancel hK.ne'] at h1
    simp only [l, lam]; linarith
  set c := cut R x
  set w := gauss K t0 z
  set g := ‖fderiv ℝ (cut R) x‖
  set r := ‖x‖
  set G : Space := gvec (fun k => dir (e k) ψ z)
  set Θ := 8 * w * (g ^ 2 + l ^ 2 * c ^ 2 * r ^ 2)
  have hc0 : 0 ≤ c := cut_nonneg R x
  have hw0 : 0 ≤ w := (gauss_pos K t0 z).le
  have hg0 : 0 ≤ g := norm_nonneg _
  have hψz : ψ z = c ^ 2 * w := rfl
  have hnG : ‖G‖ ≤ 2 * c * w * g + 2 * l * c ^ 2 * w * r :=
    weight_grad_le R K t0 x t (by linarith)
  have hGsq : ‖G‖ ^ 2 ≤ ψ z * Θ := by
    rw [hψz]
    exact grad_sq_le hc0 hw0 hg0 (by linarith) (norm_nonneg _) (norm_nonneg _) hnG
  have hΘ : 0 ≤ Θ := by positivity
  have hsb := source_bound (Tψ := dir timeDirection ψ z) hν (weight_nonneg R K t0 z) hΘ G (δ z)
    (a z) (b z) (fun k => dir (e k) δ z) hGsq
  have hT : dir timeDirection ψ z = -(K * (1 + r ^ 2)) * (c ^ 2 * w) := by
    rw [dir_time_weight]; rfl
  rw [hT] at hsb
  have ht : 0 ≤ t := by linarith
  have hwb := weight_bound (M := M) (ν := ν) (r := r) (l := l) (c := c) (w := w) (g := g) (C := C)
    (R := R) (na := ‖a z‖) (nb := ‖b z‖) (nd := ‖δ z‖) (nG := ‖G‖) hM hν (norm_nonneg _) hl1 hl2
    hc0 (cut_le_one R x) hw0
    (fun hRr => gauss_le z hl1 hRr (by linarith))
    hg0 (cut_grad_le hR hC x)
    (fun hne => cut_grad_zone (by linarith) (fun h => hne (by simp [g, h])))
    hR (hg.a_le z ht htT) (norm_nonneg _) (hg.b_le z ht htT) (norm_nonneg _) (hg.δ_le z ht htT)
    hnG (norm_nonneg _)
  have hzone : zoneErr M ν C R x =
      if r ≤ 2 * R then Ac M ν C * R ^ 3 * Real.exp (-(R ^ 2)) else 0 := by
    unfold zoneErr
    by_cases hr : r ≤ 2 * R
    · rw [if_pos hr, indicator_of_mem (by simpa [r] using hr)]
    · rw [if_neg hr, indicator_of_notMem (by simpa [r] using hr)]
  rw [hzone]
  unfold source
  rw [hT]
  exact hsb.trans hwb

end OriginalWording.LinearGrowth
