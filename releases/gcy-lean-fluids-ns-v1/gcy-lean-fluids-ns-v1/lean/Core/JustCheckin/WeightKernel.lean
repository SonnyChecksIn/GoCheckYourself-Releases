import JustCheckin.Foundation
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
open Set
open scoped BigOperators
namespace JustCheckin.WeightKernel

def b (n : ℤ) : ℝ := (if n = 0 then 1 else 0) + (1 / (4 * Real.pi ^ 2)) * (1 / (n : ℝ)^2)

theorem b_nonneg (n : ℤ) : 0 ≤ b n := by unfold b; positivity

theorem b_hasSum : HasSum b (13 / 12 : ℝ) := by
  have hshift : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) (Real.pi^2 / 6) := by
    have hs : HasSum (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)^2)) (Real.pi^2 / 6) := by
      apply (hasSum_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ)^2)).2
      simpa using hasSum_zeta_two
    simpa using hs
  have hpos : HasSum (fun n : ℕ => 1 / (((n : ℤ) : ℝ)^2)) (Real.pi^2 / 6) := by
    simpa using hasSum_zeta_two
  have hneg : HasSum (fun n : ℕ => 1 / (((-(n + 1 : ℤ) : ℤ) : ℝ)^2)) (Real.pi^2 / 6) := by
    convert hshift using 1
    funext n
    congr 1
    push_cast
    ring
  have hz : HasSum (fun n : ℤ => 1 / (n : ℝ)^2) (Real.pi^2 / 3) := by
    have h : HasSum (fun n : ℤ => 1 / (n : ℝ)^2) (Real.pi^2 / 6 + Real.pi^2 / 6) :=
      HasSum.of_nat_of_neg_add_one hpos hneg
    convert h using 1 <;> ring
  have h := (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).add (hz.mul_left (1 / (4 * Real.pi^2)))
  convert h using 1
  · rfl
  · field_simp [ne_of_gt Real.pi_pos]
    <;> ring

def triple : Frequency ≃ ℤ × (ℤ × ℤ) where
  toFun k := (k 0, k 1, k 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv k := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

def B (k : Frequency) : ℝ := b (k 0) * (b (k 1) * b (k 2))

theorem B_hasSum : HasSum B ((13 / 12 : ℝ)^3) := by
  have hh : HasSum (fun p : ℤ × ℤ => b p.1 * b p.2) ((13 / 12 : ℝ)^2) := by
    convert b_hasSum.mul b_hasSum (b_hasSum.summable.mul_of_nonneg b_hasSum.summable b_nonneg b_nonneg) using 1 <;> ring
  have hh' := b_hasSum.mul hh
    (b_hasSum.summable.mul_of_nonneg hh.summable b_nonneg (by intro p; exact mul_nonneg (b_nonneg _) (b_nonneg _)))
  have h := triple.hasSum_iff.mpr hh'
  convert h using 1
  · rfl
  · ring

theorem inv_lambda_sq_le_b (k : Frequency) (i : Fin 3) : 1 / lambda k ^ 2 ≤ b (k i) := by
  have hl : lambda k ^ 2 = 1 + 4 * Real.pi^2 * kSq k := by
    exact Real.sq_sqrt (by have := kSq_nonneg k; positivity)
  have hki : (k i : ℝ)^2 ≤ kSq k := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  by_cases hz : k i = 0
  · simp only [b, hz, Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero, mul_zero, add_zero, ite_true]
    apply (div_le_one (pow_pos (lambda_pos k) 2)).2
    rw [hl]
    have hp := mul_nonneg (sq_nonneg Real.pi) (kSq_nonneg k)
    nlinarith
  · have hkr : (k i : ℝ) ≠ 0 := by exact_mod_cast hz
    have hp : 0 < 4 * Real.pi^2 * (k i : ℝ)^2 := by positivity
    simp only [b, hz, ite_false, zero_add]
    rw [show (1 / (4 * Real.pi ^ 2)) * (1 / (k i : ℝ)^2) = 1 / (4 * Real.pi^2 * (k i : ℝ)^2) by field_simp]
    apply one_div_le_one_div_of_le hp
    rw [hl]
    nlinarith [sq_nonneg Real.pi]

theorem kernel_majorant (k : Frequency) : 1 / lambda k ^ 6 ≤ B k := by
  have ha := inv_lambda_sq_le_b k 0
  have hb := inv_lambda_sq_le_b k 1
  have hc := inv_lambda_sq_le_b k 2
  have hn : 0 ≤ 1 / lambda k ^ 2 := by positivity
  have h := mul_le_mul ha (mul_le_mul hb hc hn (b_nonneg _))
    (mul_nonneg hn hn) (b_nonneg _)
  have he : (1 / lambda k ^ 2) * ((1 / lambda k ^ 2) * (1 / lambda k ^ 2)) = 1 / lambda k ^ 6 := by ring
  simpa only [he, B] using h

def weight (k : Frequency) : ℝ := if k = 0 then 0 else 1 / lambda k ^ 3

theorem weight_sq_sum : Summable (fun k => weight k ^ 2) ∧ (∑' k, weight k ^ 2) ≤ 1 := by
  have hmajor : ∀ k, weight k ^ 2 ≤ B k - (if k = 0 then 1 else 0) := by
    intro k
    by_cases hz : k = 0
    · subst k
      norm_num [weight, B, b]
    · simp only [weight, hz, ite_false, sub_zero]
      convert kernel_majorant k using 1 <;> ring
  have hsum := B_hasSum.sub (hasSum_ite_eq (0 : Frequency) (1 : ℝ))
  have hw : Summable (fun k => weight k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hmajor hsum.summable
  refine ⟨hw, (hw.tsum_le_tsum hmajor hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq]
  norm_num

end JustCheckin.WeightKernel
