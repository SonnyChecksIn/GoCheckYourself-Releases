import NavierStokes.PeriodicPaperTheorem
import NavierStokes.PeriodicUniqueness

noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes.LPerPAnalysis
open NavierStokes ProblemStatement PeriodicLocalization PeriodicPaper
open NavierStokesR3.ParabolicScaling

/-- (1a) For any compression scale `l > 1`, the quiet-window endpoint `1 - l⁻²` is
strictly positive. -/
theorem quiet_time_pos {l : ℝ} (hl : 1 < l) : 0 < 1 - l⁻¹ ^ 2 := by
  have hl0 : 0 < l := lt_trans zero_lt_one hl
  have hsq : 1 < l ^ 2 := by nlinarith
  have hinv : l⁻¹ ^ 2 < 1 := by
    rw [inv_pow]
    exact inv_lt_one_of_one_lt₀ hsq
  linarith

/-- (1b) For `l > 1` and `t ≤ 1 - l⁻²`, the affine parabolic clock `clock l t` is
nonpositive (`clock l t ≤ 0`). -/
theorem clock_nonpos_of_le_quiet_time {l t : ℝ} (hl : 1 < l) (ht : t ≤ 1 - l⁻¹ ^ 2) :
    clock l t ≤ 0 := by
  have hl0 : 0 < l := lt_trans zero_lt_one hl
  have hle : l ^ 2 * (t - 1) ≤ l ^ 2 * (-(l⁻¹ ^ 2)) := by
    apply mul_le_mul_of_nonneg_left
    · linarith
    · positivity
  have hprod : l ^ 2 * (-(l⁻¹ ^ 2)) = -1 := by
    field_simp [hl0.ne']
  dsimp [clock]
  linarith

/-- (1c) On the quiet window `t ≤ 1 - l⁻²`, the compressed whole-space force
`ParabolicScaling.force l f` vanishes identically across space. -/
theorem compressed_force_eq_zero_on_quiet_window {f : VelocityField}
    (hf : NavierStokesR3.ProblemStatement.CompactPositiveTimeSupport f)
    {l t : ℝ} (hl : 1 < l) (ht : t ≤ 1 - l⁻¹ ^ 2) (x : Space) :
    force l f (t, x) = 0 := by
  dsimp [force, pull]
  rw [hf.eq_zero_of_nonpos (clock_nonpos_of_le_quiet_time hl ht) (l • x), smul_zero]

/-- (1d) Consequently, the periodized compressed force `periodize (force l f)`
vanishes identically for every `t ≤ 1 - l⁻²` and every `x : Space`. -/
theorem periodized_compressed_force_eq_zero_on_quiet_window {f : VelocityField}
    (hf : NavierStokesR3.ProblemStatement.CompactPositiveTimeSupport f)
    {l t : ℝ} (hl : 1 < l) (ht : t ≤ 1 - l⁻¹ ^ 2) (x : Space) :
    periodize (force l f) (t, x) = 0 :=
  periodize_eq_zero_of_timeSlice (compressed_force_eq_zero_on_quiet_window hf hl ht) x

/-- (1e) OpenAI's actual periodic candidate construction at any `ν > 0` has a
strictly positive initial quiet window `[0, t₀]` (`0 < t₀ < 1`) on which the
prescribed periodic force `f_per (t, x) = 0` identically, so any unforced
solution `(v, q)` on `(0, t₀]` automatically solves the forced equation with
OpenAI's periodic force `f_per` on `(0, t₀]`. -/
theorem openai_periodic_candidate_quiet_window (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
        PeriodicPaper.CandidateProperties ν u p f K ∧
        ¬ Nonempty (PeriodicPaper.GlobalSmoothSolution ν f) ∧
        (∀ t ≤ t₀, ∀ x : Space, f (t, x) = 0) ∧
        (∀ (v : VelocityField) (q : PressureField),
          (∀ t ∈ Ioc 0 t₀, ∀ x : Space,
            NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x = 0) →
          (∀ t ∈ Ioc 0 t₀, ∀ x : Space,
            NavierStokesR3.ProblemStatement.navierStokesResidual ν v q t x = f (t, x))) := by
  obtain ⟨u, p, f, K, hc, hrest⟩ :=
    NavierStokes.PeriodicCandidateReplay.candidate_from_rest ν hν
  obtain ⟨l, hl, hK, hu, hp, hf⟩ := exists_compression_scale hc
  have hcompressed := NavierStokesR3.ParabolicScaling.compressedCandidate hc hrest hl
  have hperiodic := of_compact_candidate hcompressed hK hu hp hf
  have hl0 : 0 < l := lt_trans zero_lt_one hl
  have ht0_pos : 0 < 1 - l⁻¹ ^ 2 := quiet_time_pos hl
  have ht0_lt : 1 - l⁻¹ ^ 2 < 1 := by
    have : 0 < l⁻¹ ^ 2 := by positivity
    linarith
  refine ⟨_, _, _, _, 1 - l⁻¹ ^ 2, ht0_pos, ht0_lt, hperiodic,
    hperiodic.no_global_solution hν, ?_, ?_⟩
  · intro t ht x
    exact periodized_compressed_force_eq_zero_on_quiet_window hc.force_support hl ht x
  · intro v q hvq t ht x
    rw [hvq t ht x,
      periodized_compressed_force_eq_zero_on_quiet_window hc.force_support hl ht.2 x]

/-- (2a) Support obstruction for unidirectional shears: a field on `Space` supported
in the quarter cube `|x i| ≤ 1/4` that is invariant along a direction `d` with
`d i ≠ 0` must vanish identically. -/
theorem quarter_cube_support_no_invariant_direction {g : Space → Space}
    (hsupp : ∀ x : Space, g x ≠ 0 → ∀ i : Fin 3, |x i| ≤ 1 / 4)
    {d : Space} {i : Fin 3} (hdi : d i ≠ 0)
    (hinv : ∀ (x : Space) (s : ℝ), g (x + s • d) = g x) :
    ∀ x : Space, g x = 0 := by
  intro x
  by_contra hne
  let s : ℝ := (1 - x i) / d i
  have hshift : g (x + s • d) ≠ 0 := by rwa [hinv x s]
  have hbound := hsupp (x + s • d) hshift i
  have hcoord : (x + s • d) i = 1 := by
    change x i + s * d i = 1
    dsimp [s]
    have := div_mul_cancel₀ (1 - x i) hdi
    linarith
  rw [hcoord, abs_one] at hbound
  linarith

/-- (2b) Algebraic cross-term obstruction for an additive shear `u = v + H(t, <k, x>) d`:
if `α • d + β • w = 0` (where `β = δ_j H(t, <k, x>) ≠ 0` and `w = (d · ∇)v(t, x)`), then
for every vector `n` orthogonal to `d` (`⟪n, d⟫_ℝ = 0`), `⟪n, w⟫_ℝ = 0`. -/
theorem shear_cross_term_orthogonal_projection_zero {d w n : Space} {α β : ℝ}
    (hcross : α • d + β • w = 0) (hβ : β ≠ 0) (horth : ⟪n, d⟫_ℝ = 0) :
    ⟪n, w⟫_ℝ = 0 := by
  have h0 : ⟪n, α • d + β • w⟫_ℝ = 0 := by rw [hcross, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, horth,
    mul_zero, zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left hβ

/-- (3) Linear velocity ansatz obstruction: if `c + g x = 0` for all `x : Space`
(where `c = A'(t) e_j + A(t)^2 e_j` and `g x = (A(t) e_j · ∇)v(t, x)`) and `g x₀ = 0`
at a spatial critical point `x₀` of the periodic velocity `v`, then `c = 0` and
`g x = 0` for every `x : Space`. -/
theorem linear_ansatz_decomposition_at_critical_point {c : Space} {g : Space → Space}
    (hpoint : ∀ x : Space, c + g x = 0) {x₀ : Space} (hcrit : g x₀ = 0) :
    c = 0 ∧ ∀ x : Space, g x = 0 := by
  have hc : c = 0 := by
    have h0 := hpoint x₀
    rwa [hcrit, add_zero] at h0
  refine ⟨hc, ?_⟩
  intro x
  have hx := hpoint x
  rwa [hc, zero_add] at hx

/-- (4) Weighted period-defect Gronwall recovery: if a competitor `(v, q)` in `L_per_p`
has weighted period-defect energies `E : Fin 3 → ℝ → ℝ` on `[0, T]` (`0 ≤ T`) that are
continuous, nonnegative, vanish at `t = 0`, satisfy `E' i t ≤ K * E i t` on `(0, T)`
(from the pressureless, unforced period-defect equation under bounded `v, D_x v`), and
control the coordinate period defects (`E i t = 0 → ∀ x, v (t, x + e_i) = v (t, x)`),
then `v` is `1`-periodic on `[0, T]` (`UnitSpatialPeriodsOn (Icc 0 T) v`), and hence
by `PeriodicUniqueness.classical_uniqueness_on_Icc` agrees identically with any periodic
reference solution `(u, p)` on `[0, T] × Space`. -/
theorem weighted_period_defect_gronwall_uniqueness {T K : ℝ} (hT : 0 ≤ T)
    {u v : VelocityField} {p q : PressureField} {f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (PeriodicUniqueness.slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (PeriodicUniqueness.slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (PeriodicUniqueness.slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (PeriodicUniqueness.slab 0 T))
    (hpu : UnitSpatialPeriodsOn (Icc 0 T) u)
    (hpp : UnitSpatialPeriodsOn (Icc 0 T) p)
    (hpq : UnitSpatialPeriodsOn (Icc 0 T) q)
    (hdu : ∀ t ∈ Ioo 0 T, ∀ x : Space, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo 0 T, ∀ x : Space, spatialDivergence v t x = 0)
    (hNSu : ∀ t ∈ Ioo 0 T, ∀ x : Space, navierStokesResidual u p t x = f (t, x))
    (hNSv : ∀ t ∈ Ioo 0 T, ∀ x : Space, navierStokesResidual v q t x = f (t, x))
    (hinitial : ∀ x : Space, u (0, x) = v (0, x))
    {E E' : Fin 3 → ℝ → ℝ}
    (hcont : ∀ i : Fin 3, ContinuousOn (E i) (Icc 0 T))
    (hE0 : ∀ i : Fin 3, E i 0 = 0)
    (hnonneg : ∀ i : Fin 3, ∀ t ∈ Icc 0 T, 0 ≤ E i t)
    (hderiv : ∀ i : Fin 3, ∀ t ∈ Ioo 0 T, HasDerivAt (E i) (E' i t) t)
    (hbound : ∀ i : Fin 3, ∀ t ∈ Ioo 0 T, E' i t ≤ K * E i t)
    (hdefect : ∀ i : Fin 3, ∀ t ∈ Icc 0 T, E i t = 0 →
      ∀ x : Space, v (t, x + coordinateVector i) = v (t, x)) :
    UnitSpatialPeriodsOn (Icc 0 T) v ∧
      ∀ t ∈ Icc 0 T, ∀ x : Space, u (t, x) = v (t, x) := by
  have hpv : UnitSpatialPeriodsOn (Icc 0 T) v := by
    intro t ht x i
    have hzero := PeriodicUniqueness.gronwall_zero hT (hcont i) (hE0 i)
      (hnonneg i) (hderiv i) (hbound i) t ht
    exact hdefect i t ht hzero x
  refine ⟨hpv, ?_⟩
  exact PeriodicUniqueness.classical_uniqueness_on_Icc hu hv hp hq
    hpu hpv hpp hpq hdu hdv hNSu hNSv hinitial

end NavierStokes.LPerPAnalysis

#print axioms NavierStokes.LPerPAnalysis.openai_periodic_candidate_quiet_window
#print axioms NavierStokes.LPerPAnalysis.quarter_cube_support_no_invariant_direction
#print axioms NavierStokes.LPerPAnalysis.shear_cross_term_orthogonal_projection_zero
#print axioms NavierStokes.LPerPAnalysis.linear_ansatz_decomposition_at_critical_point
#print axioms NavierStokes.LPerPAnalysis.weighted_period_defect_gronwall_uniqueness
