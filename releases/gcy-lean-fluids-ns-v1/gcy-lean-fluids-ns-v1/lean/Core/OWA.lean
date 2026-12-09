import OWDefs
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Support

/- Original-wording part (27-28 Oct 2026). GCY.
   (A), all of space, no push, original wording.
   A nonzero start satisfying Clay's condition (4): the rotation field (-d1 phi, d0 phi, 0)
   of a smooth bump phi. It is smooth, divergence free (equality of mixed second derivatives),
   compactly supported (so every derivative decays faster than any power), and nonzero. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace OriginalWording
open NavierStokes.Comparator

/-- The bump: equal to 1 on the unit ball, zero outside the ball of radius 2. -/
def bump : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

def phi : R3 → ℝ := fun x => bump x

theorem phi_smooth : ContDiff ℝ ∞ phi := bump.contDiff

theorem phi_compact : HasCompactSupport phi := bump.hasCompactSupport

theorem phi_zero : phi 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])

/-- The start: `u0 x = (-(d phi / d x1)(x), (d phi / d x0)(x), 0)`. -/
def startA (x : R3) : R3 :=
  (-(fderiv ℝ phi x (EuclideanSpace.single 1 1))) • (EuclideanSpace.single 0 1 : R3) +
    (fderiv ℝ phi x (EuclideanSpace.single 0 1)) • (EuclideanSpace.single 1 1 : R3)

theorem fderiv_phi_smooth (w : R3) : ContDiff ℝ ∞ (fun x => fderiv ℝ phi x w) :=
  (phi_smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem startA_smooth : ContDiff ℝ ∞ startA := by
  unfold startA
  exact ((fderiv_phi_smooth _).neg.smul contDiff_const).add
    ((fderiv_phi_smooth _).smul contDiff_const)

theorem startA_compact : HasCompactSupport startA := by
  have hc : HasCompactSupport (fderiv ℝ phi) := phi_compact.fderiv (𝕜 := ℝ)
  apply HasCompactSupport.intro hc.isCompact
  intro x hx
  have h0 : fderiv ℝ phi x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [startA, h0]

theorem startA_ne_zero : ∃ x0, startA x0 ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  -- then d phi / d x0 vanishes everywhere
  have hD : ∀ x, fderiv ℝ phi x (EuclideanSpace.single 0 1) = 0 := by
    intro x
    have h := congrArg (fun w : R3 => w 1) (hcon x)
    simpa [startA] using h
  -- phi is constant along the x0-axis
  have hdiff : Differentiable ℝ (fun t : ℝ => phi (t • (EuclideanSpace.single 0 1 : R3))) := by
    intro t
    exact (phi_smooth.differentiable (by simp) _).comp t
      ((differentiableAt_id.smul_const _))
  have hconst : ∀ t : ℝ, deriv (fun t : ℝ => phi (t • (EuclideanSpace.single 0 1 : R3))) t = 0 := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single 0 1 : R3))
        (EuclideanSpace.single 0 1 : R3) t := by
      simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single 0 1 : R3)
    have h2 := (phi_smooth.differentiable (by simp) (t • (EuclideanSpace.single 0 1 : R3))).hasFDerivAt
    have h3 := h2.comp_hasDerivAt t h1
    exact h3.deriv.trans (hD _)
  have hcst := is_const_of_deriv_eq_zero hdiff hconst 0 2
  have h0 : phi ((0 : ℝ) • (EuclideanSpace.single 0 1 : R3)) = 1 := by simpa using phi_zero
  have hd2 : dist ((2 : ℝ) • (EuclideanSpace.single 0 1 : R3)) 0 = 2 := by
    rw [dist_zero_right, norm_smul]
    simp [EuclideanSpace.norm_single]
  have h2 : phi ((2 : ℝ) • (EuclideanSpace.single 0 1 : R3)) = 0 :=
    bump.zero_of_le_dist (show (2 : ℝ) ≤ dist ((2 : ℝ) • (EuclideanSpace.single 0 1 : R3)) 0 by
      rw [hd2])
  rw [h0, h2] at hcst
  norm_num at hcst

theorem startA_hasFDerivAt (x : R3) :
    HasFDerivAt startA
      (((-(fderiv ℝ (fderiv ℝ phi) x).flip (EuclideanSpace.single 1 1 : R3)).smulRight
          (EuclideanSpace.single 0 1 : R3)) +
        ((fderiv ℝ (fderiv ℝ phi) x).flip (EuclideanSpace.single 0 1 : R3)).smulRight
          (EuclideanSpace.single 1 1 : R3)) x := by
  have hc : DifferentiableAt ℝ (fderiv ℝ phi) x :=
    (phi_smooth.fderiv_right (m := ∞) le_rfl).differentiable (by simp) x
  have hA : ∀ w : R3, HasFDerivAt (fun y => fderiv ℝ phi y w)
      ((fderiv ℝ (fderiv ℝ phi) x).flip w) x := by
    intro w
    have h := hc.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    simpa using h
  exact ((hA _).neg.smul_const (EuclideanSpace.single 0 1 : R3)).add
    ((hA _).smul_const (EuclideanSpace.single 1 1 : R3))

theorem startA_div_free (x : R3) : divergence startA x = 0 := by
  have hsym := (phi_smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have h01 := hsym.eq (EuclideanSpace.single 0 1 : R3) (EuclideanSpace.single 1 1 : R3)
  rw [divergence, (startA_hasFDerivAt x).fderiv,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply,
    Pi.single_apply, h01]

theorem startA_decay (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x : R3, ‖iteratedFDeriv ℝ m startA x‖ ≤ C / (1 + ‖x‖) ^ K := by
  have hcs : HasCompactSupport (iteratedFDeriv ℝ m startA) := startA_compact.iteratedFDeriv m
  have hcont : Continuous (iteratedFDeriv ℝ m startA) :=
    startA_smooth.continuous_iteratedFDeriv (m := m) (by simp)
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : R3)
  refine ⟨max B 0 * (1 + max R 0) ^ |K|, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ m startA)
  · have hxR : ‖x‖ ≤ max R 0 := by
      have := hR hx
      rw [mem_closedBall_zero_iff] at this
      exact this.trans (le_max_left _ _)
    have hpos : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
    rw [le_div_iff₀ hpos]
    have hS : (1 + ‖x‖) ^ K ≤ (1 + max R 0) ^ |K| := by
      rcases le_or_gt 0 K with hK | hK
      · rw [abs_of_nonneg hK]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hK
      · calc (1 + ‖x‖) ^ K ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) hK.le
          _ ≤ (1 + max R 0) ^ |K| :=
            Real.one_le_rpow (by linarith [le_max_right R 0]) (abs_nonneg K)
    exact mul_le_mul ((hB x).trans (le_max_left _ _)) hS hpos.le (le_max_right _ _)
  · have h0 : iteratedFDeriv ℝ m startA x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, norm_zero]
    positivity

theorem startA_condition : InitialVelocityConditionDecay startA where
  div_free := startA_div_free
  smooth := startA_smooth
  decay := startA_decay

/-! ## (A), original wording: a smooth zero extension makes (A) NOT MET -/

theorem A_smooth_zero_extension_not_met (ν : ℝ) (_hν : 0 < ν) :
    ¬ ClayAWith ν SmoothZeroExtension := by
  intro h
  obtain ⟨v, p, hs, hx⟩ := h startA startA_condition
  obtain ⟨x0, hx0⟩ := startA_ne_zero
  exact nonzero_start_no_zero_extension ν startA (fun _ _ => 0) x0 hx0
    ⟨v, p, hs.toNavierStokesExistenceAndSmoothness, hx⟩

end OriginalWording

#print axioms OriginalWording.startA_condition
#print axioms OriginalWording.startA_ne_zero
#print axioms OriginalWording.A_smooth_zero_extension_not_met
