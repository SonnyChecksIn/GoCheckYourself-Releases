import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

                                                
                                                                                                  

namespace ClayWording.NonlinearSource.Projected

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem hilbert_projection_balance (w b : V) (nu : ℝ)
    (hw : 0 < ⟪w,w⟫_ℝ) :
    let bp := (⟪w,b⟫_ℝ / ⟪w,w⟫_ℝ) • w
    (2 * nu * ⟪w,b⟫_ℝ - 2 * nu^2 * ⟪w,w⟫_ℝ) +
      ⟪bp - nu • w, bp - nu • w⟫_ℝ + nu^2 * ⟪w,w⟫_ℝ = ⟪bp,bp⟫_ℝ := by
  dsimp
  have hne := ne_of_gt hw
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  field_simp
  <;> ring

theorem projection_source_le_full (w b : V) (hw : 0 < ⟪w,w⟫_ℝ) :
    ⟪w,b⟫_ℝ^2 / ⟪w,w⟫_ℝ ≤ ⟪b,b⟫_ℝ := by
  apply (div_le_iff₀ hw).mpr
  simpa only [pow_two, mul_comm] using real_inner_mul_inner_self_le w b

noncomputable def positiveSource (v q : ℝ) : ℝ := if 0 < v then (max q 0)^2 / v else 0

theorem one_sided_source (v q nu : ℝ) (hv : 0 ≤ v) (hnu : 0 ≤ nu)
    (hzero : v = 0 → q = 0) :
    (2*nu*q-2*nu^2*v)+nu^2*v ≤ positiveSource v q := by
  by_cases hp : 0 < v
  · dsimp [positiveSource]
    rw [if_pos hp]
    by_cases hq : 0 ≤ q
    · rw [max_eq_left hq]
      apply (le_div_iff₀ hp).mpr
      nlinarith [sq_nonneg (q - nu*v)]
    · rw [max_eq_right (le_of_not_ge hq)]
      norm_num
      have hqn : q ≤ 0 := le_of_lt (lt_of_not_ge hq)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hnu hqn, mul_nonneg (sq_nonneg nu) hv]
  · have hz : v = 0 := le_antisymm (le_of_not_gt hp) hv
    have hq := hzero hz
    simp [positiveSource, hz, hq]

theorem positive_source_le_full (v q r : ℝ) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hcauchy : q^2 ≤ v*r) : positiveSource v q ≤ r := by
  by_cases hp : 0 < v
  · dsimp [positiveSource]
    rw [if_pos hp]
    apply (div_le_iff₀ hp).mpr
    by_cases hq : 0 ≤ q
    · rw [max_eq_left hq]
      nlinarith
    · rw [max_eq_right (le_of_not_ge hq)]
      simpa using mul_nonneg hr hv
  · simp [positiveSource, hp, hr]

end ClayWording.NonlinearSource.Projected

#print axioms ClayWording.NonlinearSource.Projected.hilbert_projection_balance
#print axioms ClayWording.NonlinearSource.Projected.projection_source_le_full
#print axioms ClayWording.NonlinearSource.Projected.positiveSource
#print axioms ClayWording.NonlinearSource.Projected.one_sided_source
#print axioms ClayWording.NonlinearSource.Projected.positive_source_le_full
