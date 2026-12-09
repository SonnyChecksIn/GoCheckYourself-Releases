import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/- Parameter inequalities only; external proof-complexity theorems are not axioms. -/
namespace Pvnp
noncomputable section
def sharpQ (p : ℚ) : ℚ := (p - 1) / p
def oddTau (p : ℚ) : ℚ := (2 * p - 1) / p ^ 2
def pairsAt (H : ℕ) : ℕ := H / 2 + 1

theorem pairs_rounding (H : ℕ) : H < 2 * pairsAt H ∧ 2 * (pairsAt H - 1) ≤ H := by
  unfold pairsAt
  omega

theorem large_prime_scalar (p : ℚ) (hp : 5 ≤ p) :
    0 < oddTau p ∧ oddTau p ≤ (sharpQ p) ^ 2 ∧ 0 < sharpQ p ∧ sharpQ p < 1 := by
  have hp0 : 0 < p := by linarith
  have hnum : 0 < 2*p-1 := by linarith
  have hnumq : 0 < p-1 := by linarith
  have hpoly : 0 ≤ p ^ 2 - 4 * p + 2 := by nlinarith [sq_nonneg (p - 2)]
  unfold oddTau sharpQ
  constructor
  · positivity
  constructor
  · apply (div_le_iff₀ (sq_pos_of_pos hp0)).mpr
    field_simp
    nlinarith
  constructor
  · positivity
  · exact (div_lt_one hp0).mpr (by linarith)

theorem rank_closes_sharp_family (S : ℚ) (h H : ℕ) (q tau : ℚ)
    (hS : 1 < S) (hh : h ≤ H) (hq0 : 0 < q) (hq1 : q < 1)
    (ht0 : 0 ≤ tau) (htq : tau ≤ q ^ 2) :
    tau ^ pairsAt H < S * q ^ h := by
  have hk : h < 2 * pairsAt H := lt_of_le_of_lt hh (pairs_rounding H).1
  have hpow : q ^ (2 * pairsAt H) < q ^ h := by
    exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 hk
  calc
    tau ^ pairsAt H ≤ (q ^ 2) ^ pairsAt H := by gcongr
    _ = q ^ (2 * pairsAt H) := (pow_mul _ _ _).symm
    _ < q ^ h := hpow
    _ < S * q ^ h := by nlinarith [pow_pos hq0 h]

theorem large_prime_family (p S : ℚ) (h H : ℕ) (hp : 5 ≤ p) (hS : 1 < S)
    (hh : h ≤ H) : (oddTau p) ^ pairsAt H < S * (sharpQ p) ^ h := by
  obtain ⟨ht0, htq, hq0, hq1⟩ := large_prime_scalar p hp
  exact rank_closes_sharp_family S h H (sharpQ p) (oddTau p) hS hh hq0 hq1 ht0.le htq

theorem residual_interval (L rho gamma : ℚ) :
    (L < gamma ∧ gamma ≤ rho) ↔ gamma ∈ Set.Ioc L rho := Iff.rfl

theorem window_exists (L rho : ℚ) : (∃ gamma, L < gamma ∧ gamma ≤ rho) ↔ L < rho := by
  constructor
  · rintro ⟨gamma,hg,hr⟩
    exact hg.trans_le hr
  · intro h
    exact ⟨rho,h,le_rfl⟩

theorem parity_exponent (h ell r : ℕ) (hr : r = (h + ell) % 2) :
    2 * pairsAt (h + ell) = h + ell + 2 - r := by
  unfold pairsAt
  omega

theorem parity_window_equivalence (S q tau : ℚ) (h k ell r : ℕ)
    (hS : 0 < S) (hq : 0 < q) (ht : 0 < tau)
    (he : 2 * k = h + ell + 2 - r) (hr : r ≤ ell + 2) :
    (S * q ^ h < tau ^ k) ↔
      (S ^ 2 * q ^ (2 * h) < tau ^ h * tau ^ (ell + 2 - r)) := by
  have heq : 2 * k = h + (ell + 2 - r) := by omega
  have hs0 : 0 < S * q ^ h := mul_pos hS (pow_pos hq _)
  have ht0 : 0 < tau ^ k := pow_pos ht _
  have hsquare : S * q ^ h < tau ^ k ↔ (S * q ^ h) ^ 2 < (tau ^ k) ^ 2 :=
    (sq_lt_sq₀ hs0.le ht0.le).symm
  rw [hsquare, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, heq, pow_add]
  congr 1
  ring

theorem parity_ratio_test (S q tau : ℚ) (h k ell r : ℕ)
    (hS : 0 < S) (hq : 0 < q) (ht : 0 < tau)
    (he : 2 * k = h + ell + 2 - r) (hr : r ≤ ell + 2) :
    (S * q ^ h < tau ^ k) ↔
      (tau / q ^ 2) ^ h > S ^ 2 / tau ^ (ell + 2 - r) := by
  rw [parity_window_equivalence S q tau h k ell r hS hq ht he hr]
  rw [div_pow, ← pow_mul]
  exact (div_lt_div_iff₀ (pow_pos ht _) (pow_pos hq _)).symm

theorem exponential_window_test (S tau p : ℝ) (h k : ℕ)
    (hS : 0 < S) (ht : 0 < tau) :
    (S * Real.exp (-(h : ℝ) / p) < tau ^ k) ↔
      (h : ℝ) / p - Real.log S - k * Real.log (1 / tau) > 0 := by
  have hl : 0 < S * Real.exp (-(h : ℝ) / p) := mul_pos hS (Real.exp_pos _)
  have hr : 0 < tau ^ k := pow_pos ht _
  rw [← Real.log_lt_log_iff hl hr]
  rw [Real.log_mul (ne_of_gt hS) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_pow]
  rw [one_div,Real.log_inv]
  simp only [neg_div,mul_neg,sub_neg_eq_add]
  constructor <;> intro hx <;> linarith

theorem small_prime_ratios :
    (5 / 8 : ℚ) / (1 / 2) ^ 2 = 5 / 2 ∧
    (5 / 9 : ℚ) / (2 / 3) ^ 2 = 5 / 4 := by norm_num

theorem sharp_example_two :
    (2 : ℚ) * (1 / 2) ^ 4 < 3 / 16 ∧
      (3 / 16 : ℚ) < (5 / 8) ^ pairsAt 5 := by norm_num [pairsAt]

theorem sharp_example_three :
    (2 : ℚ) * (2 / 3) ^ 12 < 1 / 64 ∧
      (1 / 64 : ℚ) < (5 / 9) ^ pairsAt 13 := by norm_num [pairsAt]

theorem parity_gap_three :
    ¬((2 : ℚ) * (2 / 3) ^ 13 < (5 / 9) ^ pairsAt 14) ∧
      (2 : ℚ) * (2 / 3) ^ 14 < (5 / 9) ^ pairsAt 15 := by norm_num [pairsAt]

theorem minimum_rank_mass (gamma a b w : ℚ) (hab : b < a)
    (h : gamma ≤ w * a + (1-w) * b) : (gamma-b)/(a-b) ≤ w := by
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  nlinarith

theorem example_mass_two :
    ((3 / 16 : ℚ) - (9 / 16) ^ 3) / ((5 / 8) ^ 3 - (9 / 16) ^ 3) = 39 / 271 := by norm_num

theorem example_mass_three :
    ((1 / 64 : ℚ) - (11 / 27) ^ 7) / ((5 / 9) ^ 7 - (11 / 27) ^ 7) =
      9213174259 / 9687821056 := by norm_num

theorem sharp_loss_below_exp (p : ℝ) (hp : 1 < p) (h : ℕ) (hh : 0 < h) :
    ((p-1)/p) ^ h < Real.exp (-(h : ℝ) / p) := by
  have hp0 : 0 < p := by linarith
  have hnonzero : -(1 / p) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (ne_of_gt hp0))
  have he := Real.add_one_lt_exp hnonzero
  have hbase : (p-1)/p < Real.exp (-(1 / p)) := by
    convert he using 1 <;> field_simp <;> ring
  have hpow := pow_lt_pow_left₀ hbase (by positivity : 0 ≤ (p-1)/p) (by omega : h ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  convert hpow using 1 <;> congr 1 <;> ring

theorem large_prime_exponential_family (p S : ℚ) (h H : ℕ) (hp : 5 ≤ p) (hS : 1 < S)
    (hh : h ≤ H) (hh0 : 0 < h) :
    ((oddTau p : ℚ) : ℝ) ^ pairsAt H < (S : ℝ) * Real.exp (-(h : ℝ) / p) := by
  have hsharp : ((oddTau p : ℚ) : ℝ) ^ pairsAt H < (S : ℝ) * ((sharpQ p : ℚ) : ℝ) ^ h := by
    exact_mod_cast large_prime_family p S h H hp hS hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by linarith : (1 : ℚ) < p)
  have hq : ((sharpQ p : ℚ) : ℝ) ^ h < Real.exp (-(h : ℝ) / p) := by
    simpa [sharpQ] using sharp_loss_below_exp (p : ℝ) hp1 h hh0
  exact hsharp.trans (mul_lt_mul_of_pos_left hq (by exact_mod_cast (by linarith : (0 : ℚ) < S)))

theorem small_prime_exponential_slopes :
    0 < (1 : ℝ) - Real.log (8 / 5) ∧ 0 < (2 / 3 : ℝ) - Real.log (9 / 5) := by
  have ht := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 8/5) (by norm_num : (8/5 : ℝ) ≠ 1)
  have hu := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 11/9) (by norm_num : (11/9 : ℝ) ≠ 1)
  have hv := Real.log_lt_log (by norm_num : (0 : ℝ) < 9/5)
    (by norm_num : (9/5 : ℝ) < (11/9) ^ 3)
  rw [Real.log_pow] at hv
  constructor <;> norm_num at * <;> linarith

theorem parity_ratio_unbounded (a C : ℚ) (offset : ℕ) (ha : 1 < a) :
    ∃ h : ℕ, 0 < h ∧ h % 2 = offset % 2 ∧ C < a ^ h := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ha
  refine ⟨2*n+offset+2,by omega,by omega,hn.trans_le ?_⟩
  gcongr <;> linarith

end
end Pvnp
