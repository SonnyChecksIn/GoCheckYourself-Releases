import ZeroMode
import FourierProjection

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown
open ZeroModeAttempt

theorem modeRadius_squared (k : Frequency) :
    (modeRadius k)^2 = ∑ i : Fin 3, (k i : ℝ)^2 := by
  exact EuclideanSpace.real_norm_sq_eq (wave k)

theorem frequency_coordinate_abs_le (k : Frequency) (i : Fin 3) :
    |(k i : ℝ)| ≤ modeRadius k := by
  have hi : (k i : ℝ)^2 ≤ (modeRadius k)^2 := by
    rw [modeRadius_squared]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  have hn : 0 ≤ modeRadius k := norm_nonneg (wave k)
  exact (sq_le_sq₀ (abs_nonneg _) hn).mp (by simpa only [sq_abs] using hi)

theorem wave_add (k p : Frequency) : wave (k+p) = wave k+wave p := by
  ext i
  simp [wave]

theorem modeRadius_triangle (k p : Frequency) :
    modeRadius (k+p) ≤ modeRadius k+modeRadius p := by
  simp only [modeRadius,wave_add]
  exact norm_add_le _ _

theorem modeRadius_pos {k : Frequency} (hk : k ≠ 0) : 0 < modeRadius k := by
  apply norm_pos_iff.mpr
  intro hw
  apply hk
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hw
  simpa [wave] using hi

theorem physical_projector_l1_bound (k : Frequency) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    componentNorm (fourierProject (fun i => (k i : ℝ)) v) ≤ 4*componentNorm v :=
  fourierProject_norm_bound _ v (modeRadius k) (modeRadius_pos hk)
    (frequency_coordinate_abs_le k) (modeRadius_squared k).symm

def physicalRadius (k : Frequency) : ℝ := 2*Real.pi*modeRadius k

theorem physicalRadius_nonneg (k : Frequency) : 0 ≤ physicalRadius k :=
  mul_nonneg (by positivity) (norm_nonneg (wave k))

theorem physicalRadius_triangle (k p : Frequency) :
    physicalRadius (k+p) ≤ physicalRadius k+physicalRadius p := by
  have h := mul_le_mul_of_nonneg_left (modeRadius_triangle k p)
    (by positivity : 0 ≤ (2:ℝ)*Real.pi)
  simpa only [physicalRadius,mul_add] using h

theorem physicalRadius_pos {k : Frequency} (hk : k ≠ 0) : 0 < physicalRadius k :=
  mul_pos (by positivity) (modeRadius_pos hk)

#print axioms modeRadius_squared
#print axioms frequency_coordinate_abs_le
#print axioms wave_add
#print axioms modeRadius_triangle
#print axioms modeRadius_pos
#print axioms physical_projector_l1_bound
#print axioms physicalRadius_nonneg
#print axioms physicalRadius_triangle
#print axioms physicalRadius_pos
end ForcedBreakdown
