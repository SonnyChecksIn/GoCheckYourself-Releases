import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

namespace FiniteLadder
open Matrix
abbrev IV (N : Nat) := Fin N → ℤ
abbrev IM (N : Nat) := Matrix (Fin N) (Fin N) ℤ
def realV {N} (v : IV N) : Fin N → ℝ := fun i => (v i : ℝ)
def realM {N} (M : IM N) : Matrix (Fin N) (Fin N) ℝ := fun i j => (M i j : ℝ)
def unitI (N s : Nat) : IV N := fun i => if i.val=s then 1 else 0

def DataCertificate {N} (W : IM N) (s p c : IV N) (t d a b : ℤ) : Prop :=
  0 < t ∧ 0 < d ∧ 0 < b ∧
  (∀ i, t * (W.mulVec c) i = d * p i) ∧
  (∀ j, dotProduct (fun i => W i j) (fun i => t*s i-p i) = 0) ∧
  b * dotProduct p p = a*t*t

def ProjectionClaim {N} (W : Matrix (Fin N) (Fin N) ℝ)
    (s p : Fin N → ℝ) (q : ℝ) : Prop :=
  (∃ c, W.mulVec c = p) ∧
  (∀ z, dotProduct (s-p) (W.mulVec z) = 0) ∧ dotProduct p p = q

theorem integer_to_real_projection {N} (W : IM N) (s p c : IV N) (t d a b : ℤ)
    (h : DataCertificate W s p c t d a b) :
    ProjectionClaim (realM W) (realV s) (fun i => (p i : ℝ)/(t:ℝ)) ((a:ℝ)/(b:ℝ)) := by
  rcases h with ⟨ht,hd,hb,hm,ho,hn⟩
  have htR : (t:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast ht)
  have hdR : (d:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hd)
  have hbR : (b:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb)
  have mem : (realM W).mulVec (fun j => (c j:ℝ)/(d:ℝ)) = (fun i => (p i:ℝ)/(t:ℝ)) := by
    funext i
    have e : (t:ℝ) * (∑ j, (W i j:ℝ)*(c j:ℝ)) = (d:ℝ)*(p i:ℝ) := by
      exact_mod_cast hm i
    change (∑ j, (W i j:ℝ)*((c j:ℝ)/(d:ℝ))) = (p i:ℝ)/(t:ℝ)
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    apply (div_eq_div_iff hdR htR).mpr
    nlinarith [e]
  have orth : (realM W).transpose.mulVec (realV s - (fun i => (p i:ℝ)/(t:ℝ))) = 0 := by
    funext j
    have e : (∑ i, (W i j:ℝ)*((t:ℝ)*(s i:ℝ)-(p i:ℝ)))=0 := by
      exact_mod_cast ho j
    change (∑ i, (W i j:ℝ)*((s i:ℝ)-(p i:ℝ)/(t:ℝ)))=0
    calc
      _ = (∑ i, (W i j:ℝ)*((t:ℝ)*(s i:ℝ)-(p i:ℝ)))/(t:ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [htR]
        <;> ring
      _ = 0 := by rw [e]; simp
  refine ⟨⟨_,mem⟩, ?_, ?_⟩
  · intro z
    rw [← Matrix.dotProduct_transpose_mulVec, orth]
    simp
  · have e : (b:ℝ)*(∑ i, (p i:ℝ)*(p i:ℝ))=(a:ℝ)*(t:ℝ)*(t:ℝ) := by
      exact_mod_cast hn
    change (∑ i, ((p i:ℝ)/(t:ℝ))*((p i:ℝ)/(t:ℝ)))=(a:ℝ)/(b:ℝ)
    simp_rw [div_mul_div_comm]
    rw [← Finset.sum_div]
    apply (div_eq_div_iff (mul_ne_zero htR htR) hbR).mpr
    nlinarith [e]

#print axioms integer_to_real_projection
end FiniteLadder



