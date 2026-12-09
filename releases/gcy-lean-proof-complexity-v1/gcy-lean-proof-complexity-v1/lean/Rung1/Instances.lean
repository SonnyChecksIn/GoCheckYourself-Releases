import Rung1.CaseSplit

/-!
# Instances (kernel-checked) for pvnp-rung1-001

24 October 2026.

1. **The numerical core, recomputed by the kernel** (`decide +kernel`, standard axioms, no `native_decide`) for
   `K = 1, 2, 4, 8, 16` and every `u, v < K`, independently of the generating-function and Lucas proofs of `Binom.lean`;
   `core_K8` restates the result in the exact `ZMod 2` form of `Rung1.core_eq_one`.
2. **The general theorems at concrete sizes** on `Fin (n+1)` pigeons and `Fin n` holes (`Finset.univ`):
   PHP_2, PHP_6, PHP_14, PHP_30 at degrees 2, 4, 8, 16 (closed form) and PHP_3, PHP_7, PHP_15, PHP_31 at degrees
   3, 5, 9, 17 (case split), plus one in the `HasExtRefutation … Package.empty` form of lean-theorem-i-002.
3. `coreAllUV`, `coreAllDeg`: variants used only by the planted false statements in `replay/Rung1False.lean`.
-/

open Finset

namespace Rung1

open ENS

/-! ## 1. The numerical core by kernel computation -/

/-- `C(n, k)` through `n!/(n-k)! / k!` (kernel-fast; equal to `Nat.choose`). -/
def chooseF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseF_eq (n k : ℕ) : chooseF n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- The core sum with `u < U`, `v < V`, inner range `1..(top - a)`, computed with lists. -/
def coreL (top N u v : ℕ) : ℕ :=
  ((List.range (u + 1)).map fun a => chooseF u a *
    ((List.range (top - a)).map fun j => chooseF (top - a) (j + 1) * (chooseF (u + v) (j + 1) + chooseF N (j + 1))).sum).sum % 2

def coreAllUV (K N U V : ℕ) : Bool :=
  (List.range U).all fun u => (List.range V).all fun v => coreL K N u v == 1

def coreAllDeg (K N : ℕ) : Bool :=
  (List.range K).all fun u => (List.range K).all fun v => coreL (K - 1) N u v == 1

theorem sum_range_list {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_Icc_shift {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 r, f k = ∑ j ∈ range r, f (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (c := 1)]
  rfl

theorem coreL_cast (K N u v : ℕ) :
    ((coreL K N u v : ℕ) : ZMod 2) = ∑ a ∈ range (u + 1), c u a *
      ∑ k ∈ Icc 1 (K - a), c (K - a) k * (c (u + v) k + c N k) := by
  simp only [coreL, ZMod.natCast_mod, sum_range_list, chooseF_eq, Nat.cast_sum, Nat.cast_mul, Nat.cast_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_Icc_shift]

theorem core_of_all {K N : ℕ} (h : coreAllUV K N K K = true) {u v : ℕ} (hu : u < K) (hv : v < K) :
    ∑ a ∈ range (u + 1), c u a * ∑ k ∈ Icc 1 (K - a), c (K - a) k * (c (u + v) k + c N k) = 1 := by
  simp only [coreAllUV, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [← coreL_cast, h u hu v hv]; rfl

theorem coreAll_K1 : coreAllUV 1 1 1 1 = true := by decide +kernel
theorem coreAll_K2 : coreAllUV 2 3 2 2 = true := by decide +kernel
theorem coreAll_K4 : coreAllUV 4 7 4 4 = true := by decide +kernel
theorem coreAll_K8 : coreAllUV 8 15 8 8 = true := by decide +kernel
theorem coreAll_K16 : coreAllUV 16 31 16 16 = true := by decide +kernel

/-- The core identity at `K = 8` from the kernel computation alone (no use of `core_eq_one`). -/
theorem core_K8 (u v : ℕ) (hu : u < 8) (hv : v < 8) :
    ∑ a ∈ range (u + 1), c u a * ∑ k ∈ Icc 1 (8 - a), c (8 - a) k * (c (u + v) k + c 15 k) = 1 :=
  core_of_all coreAll_K8 hu hv

/-! ## 2. The general theorems at concrete sizes -/

/-- PHP_2 (3 pigeons, 2 holes): NS degree 2 over F2. -/
theorem php2 : Refutes 2 (univ : Finset (Fin 3)) (univ : Finset (Fin 2)) :=
  refutes_closed_form 1 _ _ (by simp) (by simp)
/-- PHP_6: degree 4. -/
theorem php6 : Refutes 4 (univ : Finset (Fin 7)) (univ : Finset (Fin 6)) :=
  refutes_closed_form 2 _ _ (by simp) (by simp)
/-- PHP_14: degree 8. -/
theorem php14 : Refutes 8 (univ : Finset (Fin 15)) (univ : Finset (Fin 14)) :=
  refutes_closed_form 3 _ _ (by simp) (by simp)
/-- PHP_30: degree 16. -/
theorem php30 : Refutes 16 (univ : Finset (Fin 31)) (univ : Finset (Fin 30)) :=
  refutes_closed_form 4 _ _ (by simp) (by simp)
/-- PHP_3: degree 3. -/
theorem php3 : Refutes 3 (univ : Finset (Fin 4)) (univ : Finset (Fin 3)) :=
  refutes_two_pow_sub_one 1 _ _ (by simp) (by simp)
/-- PHP_7: degree 5. -/
theorem php7 : Refutes 5 (univ : Finset (Fin 8)) (univ : Finset (Fin 7)) :=
  refutes_two_pow_sub_one 2 _ _ (by simp) (by simp)
/-- PHP_15: degree 9. -/
theorem php15 : Refutes 9 (univ : Finset (Fin 16)) (univ : Finset (Fin 15)) :=
  refutes_two_pow_sub_one 3 _ _ (by simp) (by simp)
/-- PHP_31: degree 17. -/
theorem php31 : Refutes 17 (univ : Finset (Fin 32)) (univ : Finset (Fin 31)) :=
  refutes_two_pow_sub_one 4 _ _ (by simp) (by simp)

/-- PHP_14 at degree 8 in lean-theorem-i-002's own vocabulary: an extended refutation with the empty package. -/
theorem php14_hasExtRefutation :
    HasExtRefutation ((univ : Finset (Fin 15)) ×ˢ (univ : Finset (Fin 14))) 8
      (phpGens (univ : Finset (Fin 15)) (univ : Finset (Fin 14))) Package.empty :=
  (refutes_iff_hasExtRefutation _ _ _).1 php14

/-- `d(15) ≤ d(14) + 1`: the instance of `case_split_card` at `n = 14`, fed by the closed form at `t = 3`. -/
theorem php15_from_php14 : Refutes 9 (univ : Finset (Fin 16)) (univ : Finset (Fin 15)) :=
  case_split_card (n := 14) (fun P H hH hP => refutes_closed_form 3 P H (by simp [hH]) (by simp [hP])) _ _
    (by simp) (by simp)

end Rung1
