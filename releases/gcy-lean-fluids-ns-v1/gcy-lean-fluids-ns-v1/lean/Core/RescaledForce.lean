import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section
namespace StepThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sampledForce {Z Y : Type*} (f : Y → E) (sample : ℝ → Z → Y)
    (r : ℝ) (z : Z) : E := (r ^ 3) • f (sample r z)

theorem sampled_force_bound {Z Y : Type*} (f : Y → E) (sample : ℝ → Z → Y)
    (r M : ℝ) (hr : 0 ≤ r) (hbound : ∀ z, ‖f (sample r z)‖ ≤ M) (z : Z) :
    ‖sampledForce f sample r z‖ ≤ r ^ 3 * M := by
  rw [sampledForce, norm_smul, Real.norm_of_nonneg (pow_nonneg hr 3)]
  exact mul_le_mul_of_nonneg_left (hbound z) (pow_nonneg hr 3)

theorem uniform_force_epsilon {Z Y : Type*} (f : Y → E) (sample : ℝ → Z → Y)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ r, 0 < r → r ≤ 1 → ∀ z,
      ‖f (sample r z)‖ ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ → ∀ z, ‖sampledForce f sample r z‖ < ε := by
  intro ε hε
  refine ⟨min 1 (ε / (M+1)), lt_min zero_lt_one (div_pos hε (by linarith)), ?_⟩
  intro r hr hrδ z
  have hr1 : r ≤ 1 := (hrδ.trans_le (min_le_left _ _)).le
  have hrε : r < ε / (M+1) := hrδ.trans_le (min_le_right _ _)
  have hpow : r ^ 3 ≤ r := by nlinarith [sq_nonneg r, mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hmul : r*(M+1) < ε := (lt_div_iff₀ (by linarith : 0 < M+1)).mp hrε
  calc
    ‖sampledForce f sample r z‖ ≤ r^3*M := sampled_force_bound f sample r M hr.le (hbound r hr hr1) z
    _ ≤ r*M := mul_le_mul_of_nonneg_right hpow hM
    _ < ε := by nlinarith

theorem nonzero_force_not_removed {Y : Type*} (f : Y → E) (y : Y)
    (r : ℝ) (hr : r ≠ 0) : (r ^ 3) • f y = 0 ↔ f y = 0 := by
  exact smul_eq_zero_iff_right (pow_ne_zero 3 hr)

theorem fixed_gap_leaves_compact_window (d R : ℝ) (hd : 0 < d) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → r * R < d := by
  refine ⟨d/R, div_pos hd hR, ?_⟩
  intro r hr hrδ
  exact (lt_div_iff₀ hR).mp hrδ

theorem defect_limit_zero (a : ℕ → E) (b : ℕ → E) (a0 : E)
    (hab : ∀ n, a n = b n)
    (ha : Filter.Tendsto a Filter.atTop (nhds a0))
    (hb : Filter.Tendsto b Filter.atTop (nhds 0)) : a0 = 0 := by
  have heq : a = b := funext hab
  rw [heq] at ha
  exact tendsto_nhds_unique ha hb

#print axioms sampled_force_bound
#print axioms uniform_force_epsilon
#print axioms nonzero_force_not_removed
#print axioms fixed_gap_leaves_compact_window
#print axioms defect_limit_zero

end StepThree
