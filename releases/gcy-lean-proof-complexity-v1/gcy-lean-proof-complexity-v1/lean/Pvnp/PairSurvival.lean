import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/- Exact uniform finite counting; no measure-theory assumptions. -/
namespace Pvnp
noncomputable section
open scoped Classical
open Finset Matrix Module

def dotLinear {K : Type*} [Field K] {m : ℕ} (w : Fin m → K) :
    (Fin m → K) →ₗ[K] K where
  toFun v := dotProduct w v
  map_add' v z := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [dotProduct, Finset.mul_sum, mul_left_comm, mul_assoc]

theorem kernel_card_identity {p n m : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)) :
    Fintype.card f.ker * p ^ Module.finrank (ZMod p) f.range = p ^ n := by
  classical
  have hn := f.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] at hn
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, ← pow_add]
  congr 1
  omega

theorem nonzero_dot_count {p m : ℕ} [Fact p.Prime] (w : Fin m → ZMod p)
    (hw : w ≠ 0) :
    (Fintype.card (dotLinear w).ker : ℚ) / p ^ m = 1 / (p : ℚ) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hwi : w i ≠ 0 := hi
  have hs : Function.Surjective (dotLinear w) := by
    intro b
    refine ⟨Pi.single i (b / w i), ?_⟩
    change dotProduct w (Pi.single i (b / w i)) = b
    simp only [dotProduct_single]
    field_simp
  have hr : Module.finrank (ZMod p) (dotLinear w).range = 1 := by
    rw [LinearMap.range_eq_top.mpr hs]
    simp
  have hc : Fintype.card (dotLinear w).ker * p = p ^ m := by
    have h := (dotLinear w).finrank_range_add_finrank_ker
    simp only [hr, Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] at h
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    rw [← pow_succ]
    congr 1
    omega
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq : (Fintype.card (dotLinear w).ker : ℚ) * p = (p : ℚ) ^ m := by exact_mod_cast hc
  field_simp [hp]
  exact hq

def pairProbability {p n m : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)) : ℚ :=
  (∑ u : Fin n → ZMod p, (Fintype.card (dotLinear (f u)).ker : ℚ) / p ^ m) / p ^ n

theorem exact_pair_probability {p n m : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)) :
    pairProbability f = 1 / (p : ℚ) + (1 - 1 / (p : ℚ)) /
      (p : ℚ) ^ Module.finrank (ZMod p) f.range := by
  classical
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hz : ∀ u : Fin n → ZMod p,
      (Fintype.card (dotLinear (f u)).ker : ℚ) / p ^ m =
      1 / (p : ℚ) + (1 - 1 / (p : ℚ)) * (if f u = 0 then 1 else 0) := by
    intro u
    by_cases hu : f u = 0
    · have he : dotLinear (f u) = 0 := by ext v; simp [dotLinear, hu]
      rw [he, LinearMap.ker_zero]
      simp [hu, Fintype.card_fun, ZMod.card, hp]
    · rw [nonzero_dot_count _ hu]
      simp [hu]
  have hi : (∑ u : Fin n → ZMod p, if f u = 0 then (1 : ℚ) else 0) =
      (Fintype.card f.ker : ℚ) := by
    rw [Fintype.card_subtype]
    simp [LinearMap.mem_ker]
  have hc : (Fintype.card f.ker : ℚ) * (p : ℚ) ^ Module.finrank (ZMod p) f.range =
      (p : ℚ) ^ n := by exact_mod_cast kernel_card_identity f
  unfold pairProbability
  simp_rw [hz]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hi]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow]
  field_simp [hp]
  nlinarith

theorem f2_pair_survival {n m : ℕ}
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hr : 2 ≤ Module.finrank (ZMod 2) f.range) : pairProbability f ≤ 5 / 8 := by
  rw [exact_pair_probability]
  have hp : (4 : ℚ) ≤ (2 : ℚ) ^ Module.finrank (ZMod 2) f.range := by
    calc (4 : ℚ) = 2 ^ 2 := by norm_num
         _ ≤ 2 ^ Module.finrank (ZMod 2) f.range := by gcongr <;> norm_num
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4) hp
  norm_num [div_eq_mul_inv] at *
  linarith

theorem prime_pair_survival {p n m : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
    (hr : 1 ≤ Module.finrank (ZMod p) f.range) :
    pairProbability f ≤ (2 * (p : ℚ) - 1) / p ^ 2 := by
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpow : (p : ℚ) ≤ (p : ℚ) ^ Module.finrank (ZMod p) f.range := by
    calc (p : ℚ) = p ^ 1 := by simp
         _ ≤ p ^ Module.finrank (ZMod p) f.range := by gcongr <;> linarith
  have hi := one_div_le_one_div_of_le (by linarith : (0 : ℚ) < p) hpow
  rw [exact_pair_probability]
  have hpos : 0 ≤ 1 - 1 / (p : ℚ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hp.le
    norm_num only [one_div, inv_one] at this ⊢
    linarith
  have h := mul_le_mul_of_nonneg_left hi hpos
  have he : 1 / (p : ℚ) + (1 - 1 / p) * (1 / p) = (2 * (p : ℚ) - 1) / p ^ 2 := by
    field_simp [ne_of_gt (by linarith : (0 : ℚ) < p)]
    ring
  calc
    1 / (p : ℚ) + (1 - 1 / p) / p ^ Module.finrank (ZMod p) f.range =
        1 / p + (1 - 1 / p) * (1 / p ^ Module.finrank (ZMod p) f.range) := by ring
    _ ≤ 1 / p + (1 - 1 / p) * (1 / p) := add_le_add (le_refl _) h
    _ = _ := he

theorem matrix_pair_probability {p n m : ℕ} [Fact p.Prime]
    (B : Matrix (Fin n) (Fin m) (ZMod p)) :
    pairProbability B.transpose.mulVecLin = 1 / (p : ℚ) +
      (1 - 1 / (p : ℚ)) / (p : ℚ) ^ B.rank := by
  rw [exact_pair_probability]
  change _ = 1 / (p : ℚ) + (1 - 1 / (p : ℚ)) / (p : ℚ) ^ B.rank
  rw [← Matrix.rank, Matrix.rank_transpose]

theorem bilinear_orientation {p n m : ℕ} [Fact p.Prime]
    (B : Matrix (Fin n) (Fin m) (ZMod p)) (u : Fin n → ZMod p) (v : Fin m → ZMod p) :
    dotProduct (B.transpose.mulVecLin u) v = dotProduct u (B.mulVec v) := by
  rw [Matrix.mulVecLin_apply,dotProduct_comm]
  exact Matrix.dotProduct_transpose_mulVec B v u

theorem matrix_f2_pair_survival {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (hr : 2 ≤ B.rank) : pairProbability B.transpose.mulVecLin ≤ 5 / 8 := by
  apply f2_pair_survival
  change 2 ≤ B.transpose.rank
  rwa [Matrix.rank_transpose]

theorem matrix_prime_pair_survival {p n m : ℕ} [Fact p.Prime]
    (B : Matrix (Fin n) (Fin m) (ZMod p)) (hr : 1 ≤ B.rank) :
    pairProbability B.transpose.mulVecLin ≤ (2 * (p : ℚ) - 1) / p ^ 2 := by
  apply prime_pair_survival
  change 1 ≤ B.transpose.rank
  rwa [Matrix.rank_transpose]

end
end Pvnp
