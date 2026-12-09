import DirectBootstrap

noncomputable section
open Set
namespace ForcedBreakdown

theorem exists_small_bootstrap_time (L A C : ℝ) (hL : 0 < L) (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ T : ℝ, 0 < T ∧ T ≤ L ∧ (2*C*Real.sqrt T)*(2*A) ≤ 1/4 := by
  let D : ℝ := 16*(C+1)*A
  have hD : 0 < D := by dsimp [D]; positivity
  let T : ℝ := min L ((1/D)^2)
  have hT : 0 < T := by dsimp [T]; exact lt_min hL (sq_pos_of_pos (one_div_pos.mpr hD))
  have hcap : T ≤ (1/D)^2 := by dsimp [T]; exact min_le_right _ _
  have hs : Real.sqrt T ≤ 1/D :=
    (Real.sqrt_le_iff).mpr ⟨(one_div_pos.mpr hD).le,hcap⟩
  have hmul : D*Real.sqrt T ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hs hD.le
    simpa only [mul_one_div_cancel hD.ne'] using hm
  refine ⟨T,hT,(by dsimp [T]; exact min_le_left _ _),?_⟩
  dsimp [D] at hmul
  nlinarith [mul_nonneg hA.le (Real.sqrt_nonneg T)]

#print axioms exists_small_bootstrap_time
end ForcedBreakdown
