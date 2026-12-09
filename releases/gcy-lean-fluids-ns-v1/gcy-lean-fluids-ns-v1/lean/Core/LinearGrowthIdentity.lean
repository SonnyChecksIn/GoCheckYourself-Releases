import LinearGrowthCalc

/- Linear-growth part (28 Oct 2026). GCY.
   The pointwise energy identity for the period-defect system, at `t > 0`:
     d/dt (psi |d|^2) = sum_k d_k (flux_k) + source,
   using the defect equation, div d = 0 and div a = 0. No derivative of `b` survives in the
   source: the stretching term has been moved onto `d`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

namespace OriginalWording.LinearGrowth
open JustCheckin

/-- The period-defect system on `t > 0`, in ordinary derivatives:
`∂ₜd + (a·∇)d + (d·∇)b − νΔd = 0`, `div d = 0`, `div a = 0`. -/
structure DefectData (ν : ℝ) (δ a b : SpaceTime → Space) : Prop where
  δ_smooth : ContDiffOn ℝ ∞ δ P
  a_smooth : ContDiffOn ℝ ∞ a P
  b_smooth : ContDiffOn ℝ ∞ b P
  eqn : ∀ z ∈ P, dir timeDirection δ z + ∑ k : Fin 3, a z k • dir (e k) δ z +
      ∑ k : Fin 3, δ z k • dir (e k) b z - ν • ∑ k : Fin 3, dir (e k) (dir (e k) δ) z = 0
  div_δ : ∀ z ∈ P, ∑ k : Fin 3, dir (e k) δ z k = 0
  div_a : ∀ z ∈ P, ∑ k : Fin 3, dir (e k) a z k = 0

/-- The weighted energy density `ψ |d|²`. -/
def density (ψ : SpaceTime → ℝ) (δ : SpaceTime → Space) : SpaceTime → ℝ :=
  fun w => ψ w * ⟪δ w, δ w⟫_ℝ

/-- The flux in direction `k`. -/
def flux (ν : ℝ) (ψ : SpaceTime → ℝ) (δ a b : SpaceTime → Space) (k : Fin 3) :
    SpaceTime → ℝ :=
  fun w => ψ w * (2 * ν * ⟪δ w, dir (e k) δ w⟫_ℝ - a w k * ⟪δ w, δ w⟫_ℝ -
    2 * (δ w k * ⟪δ w, b w⟫_ℝ))

/-- The source: what is left after the fluxes. -/
def source (ν : ℝ) (ψ : SpaceTime → ℝ) (δ a b : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  dir timeDirection ψ z * ⟪δ z, δ z⟫_ℝ +
    ∑ k : Fin 3, dir (e k) ψ z * (a z k * ⟪δ z, δ z⟫_ℝ + 2 * (δ z k * ⟪δ z, b z⟫_ℝ) -
      2 * ν * ⟪δ z, dir (e k) δ z⟫_ℝ) +
    ∑ k : Fin 3, (2 * ψ z * (δ z k * ⟪dir (e k) δ z, b z⟫_ℝ) -
      2 * ν * ψ z * ⟪dir (e k) δ z, dir (e k) δ z⟫_ℝ)

theorem dir_flux {ν : ℝ} {ψ : SpaceTime → ℝ} {δ a b : SpaceTime → Space}
    (h : DefectData ν δ a b) (hψ : ContDiff ℝ ∞ ψ) {z : SpaceTime} (hz : z ∈ P) (k : Fin 3) :
    dir (e k) (flux ν ψ δ a b k) z =
      dir (e k) ψ z * (2 * ν * ⟪δ z, dir (e k) δ z⟫_ℝ - a z k * ⟪δ z, δ z⟫_ℝ -
        2 * (δ z k * ⟪δ z, b z⟫_ℝ)) +
      ψ z * (2 * ν * (⟪dir (e k) δ z, dir (e k) δ z⟫_ℝ + ⟪δ z, dir (e k) (dir (e k) δ) z⟫_ℝ) -
        (dir (e k) a z k * ⟪δ z, δ z⟫_ℝ +
          a z k * (⟪dir (e k) δ z, δ z⟫_ℝ + ⟪δ z, dir (e k) δ z⟫_ℝ)) -
        2 * (dir (e k) δ z k * ⟪δ z, b z⟫_ℝ +
          δ z k * (⟪dir (e k) δ z, b z⟫_ℝ + ⟪δ z, dir (e k) b z⟫_ℝ))) := by
  have hδ := differentiableAt_of_contDiffOn h.δ_smooth hz
  have ha := differentiableAt_of_contDiffOn h.a_smooth hz
  have hb := differentiableAt_of_contDiffOn h.b_smooth hz
  have hDδ : DifferentiableAt ℝ (dir (e k) δ) z :=
    differentiableAt_of_contDiffOn (contDiffOn_dir h.δ_smooth _) hz
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
  have hak := differentiableAt_apply ha k
  have hδk := differentiableAt_apply hδ k
  have hII : DifferentiableAt ℝ (fun w => ⟪δ w, δ w⟫_ℝ) z := hδ.inner ℝ hδ
  have hID : DifferentiableAt ℝ (fun w => ⟪δ w, dir (e k) δ w⟫_ℝ) z := hδ.inner ℝ hDδ
  have hIb : DifferentiableAt ℝ (fun w => ⟪δ w, b w⟫_ℝ) z := hδ.inner ℝ hb
  have h1 : DifferentiableAt ℝ (fun w => 2 * ν * ⟪δ w, dir (e k) δ w⟫_ℝ) z := hID.const_mul _
  have h2 : DifferentiableAt ℝ (fun w => a w k * ⟪δ w, δ w⟫_ℝ) z := hak.mul hII
  have h3 : DifferentiableAt ℝ (fun w => δ w k * ⟪δ w, b w⟫_ℝ) z := hδk.mul hIb
  have h4 : DifferentiableAt ℝ (fun w => 2 * (δ w k * ⟪δ w, b w⟫_ℝ)) z := h3.const_mul _
  have h12 : DifferentiableAt ℝ
      (fun w => 2 * ν * ⟪δ w, dir (e k) δ w⟫_ℝ - a w k * ⟪δ w, δ w⟫_ℝ) z := h1.sub h2
  have h124 : DifferentiableAt ℝ (fun w => 2 * ν * ⟪δ w, dir (e k) δ w⟫_ℝ -
      a w k * ⟪δ w, δ w⟫_ℝ - 2 * (δ w k * ⟪δ w, b w⟫_ℝ)) z := h12.sub h4
  unfold flux
  rw [dir_mul hψd h124, dir_sub h12 h4, dir_sub h1 h2, dir_const_mul hID,
    dir_mul hak hII, dir_const_mul h3, dir_mul hδk hIb, dir_inner hδ hDδ, dir_inner hδ hδ,
    dir_inner hδ hb, dir_apply ha, dir_apply hδ]

/-- THE POINTWISE ENERGY IDENTITY. -/
theorem energy_identity {ν : ℝ} {ψ : SpaceTime → ℝ} {δ a b : SpaceTime → Space}
    (h : DefectData ν δ a b) (hψ : ContDiff ℝ ∞ ψ) {z : SpaceTime} (hz : z ∈ P) :
    dir timeDirection (density ψ δ) z =
      ∑ k : Fin 3, dir (e k) (flux ν ψ δ a b k) z + source ν ψ δ a b z := by
  have hδ := differentiableAt_of_contDiffOn h.δ_smooth hz
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
  have hII : DifferentiableAt ℝ (fun w => ⟪δ w, δ w⟫_ℝ) z := hδ.inner ℝ hδ
  have hT : dir timeDirection δ z = ν • ∑ k : Fin 3, dir (e k) (dir (e k) δ) z -
      ∑ k : Fin 3, a z k • dir (e k) δ z - ∑ k : Fin 3, δ z k • dir (e k) b z := by
    have := h.eqn z hz
    rw [← sub_eq_zero, ← this]
    abel
  have hdδ := h.div_δ z hz
  have hda := h.div_a z hz
  simp only [Fin.sum_univ_three] at hdδ hda
  unfold density
  rw [dir_mul hψd hII, dir_inner hδ hδ]
  simp only [dir_flux h hψ hz, source, hT, Fin.sum_univ_three, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm (δ z) (dir (e 0) δ z), real_inner_comm (δ z) (dir (e 1) δ z),
    real_inner_comm (δ z) (dir (e 2) δ z),
    real_inner_comm (δ z) (dir (e 0) (dir (e 0) δ) z),
    real_inner_comm (δ z) (dir (e 1) (dir (e 1) δ) z),
    real_inner_comm (δ z) (dir (e 2) (dir (e 2) δ) z),
    real_inner_comm (δ z) (dir (e 0) b z), real_inner_comm (δ z) (dir (e 1) b z),
    real_inner_comm (δ z) (dir (e 2) b z)]
  linear_combination (ψ z * ⟪δ z, δ z⟫_ℝ) * hda + (2 * ψ z * ⟪δ z, b z⟫_ℝ) * hdδ

end OriginalWording.LinearGrowth
