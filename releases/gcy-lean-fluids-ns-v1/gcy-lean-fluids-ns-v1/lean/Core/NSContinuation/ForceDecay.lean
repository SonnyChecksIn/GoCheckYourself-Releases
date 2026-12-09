import NSContinuation.CrossedShear
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- GCY. All real power decay of the written exponential. -/
noncomputable section
open Set Filter
open scoped Topology
namespace NSContinuation

theorem exponential_polynomial_decay (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ C*(1+t)^(-N) := by
  let q : ℝ → ℝ := fun x => x^N * Real.exp (-x)
  have hlim : Tendsto q atTop (𝓝 0) := by
    simpa only [q,neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N 1 (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  let U := max T 1
  have hcont : ContinuousOn q (Ici 1) := by
    apply ContinuousOn.mul
    · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hx)))
    · exact Real.continuous_exp.comp continuous_neg |>.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (1 : ℝ) U)).bddAbove_image
    (hcont.mono (fun x hx => hx.1))
  let K := max B 1 + 1
  have hK : 0 < K := by dsimp [K]; linarith [le_max_right B 1]
  have hbound : ∀ x : ℝ, 1 ≤ x → q x ≤ K := by
    intro x hx
    by_cases hu : x ≤ U
    · have hb := hB ⟨x,⟨hx,hu⟩,rfl⟩
      exact hb.trans (by dsimp [K]; linarith [le_max_left B 1])
    · have ht : T ≤ x := (le_max_left T 1).trans (le_of_not_ge hu)
      exact (hT x ht).le.trans (by dsimp [K]; linarith [le_max_right B 1])
  refine ⟨Real.exp 1*K,mul_pos (Real.exp_pos _) hK,?_⟩
  intro t ht
  have hb := mul_le_mul_of_nonneg_left (hbound (1+t) (by linarith)) (Real.exp_pos 1).le
  have he : Real.exp 1 * Real.exp (-(1+t)) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm : Real.exp (-t)*(1+t)^N ≤ Real.exp 1*K := by
    calc
      _ = Real.exp 1*q (1+t) := by dsimp [q]; rw [← he]; ring
      _ ≤ _ := hb
  rw [Real.rpow_neg (by linarith : 0 ≤ 1+t),← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr hm

end NSContinuation
