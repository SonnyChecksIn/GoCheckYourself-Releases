/-
c-closures, 27 Oct 2026. GCY.
A nonzero smooth, compactly supported, divergence-free start `b` (the curl of a bump function), and its
membership in the book's Lean class of printed starts (condition (4), `Comparator.InitialVelocityConditionDecay`).
-/
import ZeroExtendedCore
import NavierStokes.ComparatorDefinitions

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace CClosures

/-- The bump function used for the potential. -/
def bumpPot : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

def potential : R3 → ℝ := fun x => bumpPot x

theorem potential_smooth : ContDiff ℝ ∞ potential := bumpPot.contDiff

theorem potential_compact : HasCompactSupport potential := bumpPot.hasCompactSupport

theorem potential_zero : potential 0 = 1 :=
  bumpPot.one_of_mem_closedBall (by simp [bumpPot])

/-- Partial derivative of the potential in direction `i`. -/
def dpot (i : Fin 3) : R3 → ℝ := fun x => fderiv ℝ potential x (EuclideanSpace.single i 1)

theorem dpot_smooth (i : Fin 3) : ContDiff ℝ ∞ (dpot i) :=
  (potential_smooth.fderiv_right (by simp)).clm_apply contDiff_const

/-- The start: `b = (∂₁φ, -∂₀φ, 0)`. -/
def startField (x : R3) : R3 := WithLp.toLp 2 ![dpot 1 x, -(dpot 0 x), 0]

theorem startField_apply (x : R3) (i : Fin 3) :
    startField x i = ![dpot 1 x, -(dpot 0 x), 0] i := rfl

theorem startField_smooth : ContDiff ℝ ∞ startField := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact dpot_smooth 1
  · exact (dpot_smooth 0).neg
  · exact contDiff_const

theorem dpot_zero_outside (x : R3) (hx : x ∉ tsupport potential) (i : Fin 3) : dpot i x = 0 := by
  have : fderiv ℝ potential x = 0 := by
    by_contra hne
    exact hx (support_fderiv_subset ℝ hne)
  simp [dpot, this]

theorem startField_compact : HasCompactSupport startField := by
  apply HasCompactSupport.intro potential_compact
  intro x hx
  ext i
  fin_cases i <;> simp [startField_apply, dpot_zero_outside x hx]

/-- Symmetry of mixed second partials of the potential. -/
theorem dpot_symm (x : R3) (i j : Fin 3) :
    fderiv ℝ (dpot i) x (EuclideanSpace.single j 1)
      = fderiv ℝ (dpot j) x (EuclideanSpace.single i 1) := by
  have hs : IsSymmSndFDerivAt ℝ potential x :=
    (potential_smooth.contDiffAt (x := x)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd : Differentiable ℝ (fderiv ℝ potential) :=
    (potential_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have key : ∀ a b : Fin 3, fderiv ℝ (dpot a) x (EuclideanSpace.single b 1)
      = fderiv ℝ (fderiv ℝ potential) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    intro a b
    unfold dpot
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  rw [key i j, key j i]
  exact hs _ _

theorem coord_fderiv (b : R3 → R3) (x : R3) (hb : DifferentiableAt ℝ b x) (v : R3) (j : Fin 3) :
    (fderiv ℝ b x v) j = fderiv ℝ (fun y => b y j) x v := by
  have h : HasFDerivAt (fun y => b y j) ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).comp (fderiv ℝ b x)) x :=
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt.comp x hb.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem startField_div (x : R3) :
    ∑ j : Fin 3, (fderiv ℝ startField x (EuclideanSpace.single j 1)) j = 0 := by
  have hb : DifferentiableAt ℝ startField x := (startField_smooth.differentiable (by simp)) x
  simp only [coord_fderiv startField x hb]
  rw [Fin.sum_univ_three]
  have h0 : (fun y => startField y 0) = dpot 1 := by funext y; rfl
  have h1 : (fun y => startField y 1) = fun y => -(dpot 0 y) := by funext y; rfl
  have h2 : (fun y => startField y 2) = fun _ => (0 : ℝ) := by funext y; rfl
  rw [h0, h1, h2]
  have hd0 : DifferentiableAt ℝ (dpot 0) x := (dpot_smooth 0).differentiable (by simp) x
  have e2 : fderiv ℝ (fun _ : R3 => (0 : ℝ)) x (EuclideanSpace.single 2 1) = 0 := by simp
  have e1 : fderiv ℝ (fun y => -(dpot 0 y)) x (EuclideanSpace.single 1 1)
      = -(fderiv ℝ (dpot 0) x (EuclideanSpace.single 1 1)) := by
    rw [fderiv_fun_neg]; rfl
  rw [e1, e2]
  linarith [dpot_symm x 1 0]

theorem startField_ne_zero : ∃ x, startField x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hd : ∀ x, dpot 0 x = 0 := by
    intro x
    have := congrArg (fun v : R3 => v 1) (hall x)
    simpa [startField_apply] using this
  -- potential is constant along the x0 axis, hence zero everywhere on it, contradicting potential 0 = 1
  let e0 : R3 := EuclideanSpace.single 0 1
  let g : ℝ → ℝ := fun s => potential (s • e0)
  have hgd : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s • e0) e0 s := by
      simpa using (hasDerivAt_id s).smul_const e0
    have h2 : HasFDerivAt potential (fderiv ℝ potential (s • e0)) (s • e0) :=
      ((potential_smooth.differentiable (by simp)) _).hasFDerivAt
    have h3 := h2.comp_hasDerivAt s h1
    have h4 : fderiv ℝ potential (s • e0) e0 = 0 := hd (s • e0)
    rw [h4] at h3
    exact h3
  have hgc : ∀ s, g s = g 0 := fun s =>
    is_const_of_deriv_eq_zero (fun s => (hgd s).differentiableAt) (fun s => (hgd s).deriv) s 0
  have hg0 : g 0 = 1 := by simp [g, potential_zero]
  obtain ⟨R, hRpos, hR⟩ := potential_compact.exists_pos_le_norm
  have h1 : potential (R • e0) = 0 := hR _ (by simp [e0, norm_smul, abs_of_pos hRpos])
  have h2 : potential (R • e0) = 1 := by
    have := hgc R
    rw [hg0] at this
    exact this
  linarith

theorem divergence_eq_sum (b : R3 → R3) (x : R3) :
    NavierStokes.Comparator.divergence b x
      = ∑ j : Fin 3, (fderiv ℝ b x (EuclideanSpace.single j 1)) j := by
  rw [NavierStokes.Comparator.divergence,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- Smooth compactly supported fields decay faster than any power (condition (4), decay clause). -/
theorem decay_of_compact_support (b : R3 → R3) (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ∀ (m : ℕ) (K : ℝ), ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m b x‖ ≤ C / (1 + ‖x‖) ^ K := by
  intro m K
  have hcm : HasCompactSupport (iteratedFDeriv ℝ m b) := hc.iteratedFDeriv m
  have hcont : Continuous (iteratedFDeriv ℝ m b) := hs.continuous_iteratedFDeriv (by simp)
  obtain ⟨C0, hC0⟩ := hcm.exists_bound_of_continuous hcont
  obtain ⟨R, hRpos, hR⟩ := hcm.exists_pos_le_norm
  refine ⟨max C0 0 * (1 + R) ^ |K|, fun x => ?_⟩
  have hbase : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hCnn : 0 ≤ max C0 0 * (1 + R) ^ |K| := by positivity
  by_cases hx : R ≤ ‖x‖
  · rw [hR x hx, norm_zero]
    exact div_nonneg hCnn (Real.rpow_nonneg hbase.le _)
  · push Not at hx
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hbase _)]
    have h1 : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ |K| :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (le_abs_self K)
    have h2 : (1 + ‖x‖) ^ |K| ≤ (1 + R) ^ |K| :=
      Real.rpow_le_rpow hbase.le (by linarith) (abs_nonneg K)
    calc ‖iteratedFDeriv ℝ m b x‖ * (1 + ‖x‖) ^ K ≤ max C0 0 * (1 + R) ^ |K| := by
          apply mul_le_mul ((hC0 x).trans (le_max_left _ _)) (h1.trans h2)
            (Real.rpow_nonneg hbase.le _) (le_max_right _ _)
      _ = _ := rfl

/-- The start `b` is in the book's Lean class of printed starts (conditions (2) and (4)). -/
theorem startField_clay : NavierStokes.Comparator.InitialVelocityConditionDecay startField :=
  ⟨⟨fun x => by rw [divergence_eq_sum]; exact startField_div x, startField_smooth⟩,
    decay_of_compact_support startField startField_smooth startField_compact⟩

end CClosures
