import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The binomial core of the closed-form certificate (pvnp-rung1-001 FINDING §2(c))

24 October 2026.

Every statement here is about binomial coefficients read in `ZMod 2`.  Notation `c m k := (m.choose k : ZMod 2)`.

* `vandermonde_diag`   : `Σ_{k ≤ r} C(r,k) C(w,k) = C(r+w, r)` (Vandermonde, FINDING §2(c), bullet one).
* `inner_eq`           : the inner sum of the certificate, `Σ_{k=1}^{r} c(r,k)(c(w,k) + c(N,k)) = c(r+w,r) + c(r+N,r)`.
* `genfun_sum`         : for `u ≤ K`, `Σ_{a ≤ u} c(u,a) c(Y+u-a, K-a) = c(Y, K)` — the generating-function step of
  FINDING §2(c) second bullet, proved in `(ZMod 2)[X]` from `X + (X+1) = 1` (so no negative powers are needed).
* `choose_two_pow_add_lt`, `choose_two_two_pow_add_lt` : Lucas for `K = 2^t` (third bullet):
  `c(K+v, K) = 1` for `v < K` and `c(2K+s, K) = 0` for `s < K`, from `(X+1)^(2^t) = X^(2^t) + 1`.
* `core_eq_one`        : the whole numerical identity: for `K = 2^t`, `u, v < K`, `N = 2K - 1`,
  `Σ_{a ≤ u} c(u,a) Σ_{k=1}^{K-a} c(K-a,k)(c(u+v,k) + c(N,k)) = 1`.
-/

open Finset Polynomial

namespace Rung1

/-- `c m k`: the binomial coefficient `C(m, k)` read in F2. -/
abbrev c (m k : ℕ) : ZMod 2 := ((m.choose k : ℕ) : ZMod 2)

/-- **Vandermonde, diagonal form.** `Σ_{k ≤ r} C(r,k) C(w,k) = C(r+w, r)`. -/
theorem vandermonde_diag (r w : ℕ) :
    ∑ k ∈ range (r + 1), r.choose k * w.choose k = (r + w).choose r := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show r + 1 - 1 - k = r - k by omega, Nat.choose_symm hk']

theorem range_succ_eq_insert_Icc (r : ℕ) : range (r + 1) = insert 0 (Icc 1 r) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

/-- **The inner sum of the certificate.** For every `r, w, N`:
`Σ_{k=1}^{r} c(r,k) (c(w,k) + c(N,k)) = c(r+w, r) + c(r+N, r)` (the `k = 0` term `1·(1+1)` is `0` in F2). -/
theorem inner_eq (r w N : ℕ) :
    ∑ k ∈ Icc 1 r, c r k * (c w k + c N k) = c (r + w) r + c (r + N) r := by
  have hv : ∀ x, ∑ k ∈ range (r + 1), c r k * c x k = c (r + x) r := by
    intro x
    simp only [c]
    rw [← vandermonde_diag r x]
    push_cast; rfl
  have h0 : (0 : ℕ) ∉ Icc 1 r := by simp
  have h11 : ∀ x y : ZMod 2, x + y = 1 * 1 + x + (1 * 1 + y) := by decide
  rw [← hv w, ← hv N, range_succ_eq_insert_Icc, sum_insert h0, sum_insert h0]
  simp only [mul_add, sum_add_distrib]
  simp only [c, Nat.choose_zero_right, Nat.cast_one]
  exact h11 _ _

/-- In `(ZMod 2)[X]`, `X + (X + 1) = 1`. -/
theorem X_add_X_add_one : (X : (ZMod 2)[X]) + (X + 1) = 1 := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem coeff_natCast_mul (n : ℕ) (p : (ZMod 2)[X]) (d : ℕ) :
    ((n : (ZMod 2)[X]) * p).coeff d = (n : ZMod 2) * p.coeff d := by
  rw [← C_eq_natCast, coeff_C_mul]

/-- **Generating-function step.** For `u ≤ K` and any `Y`: `Σ_{a ≤ u} c(u,a) c(Y+u-a, K-a) = c(Y, K)`.
Proof: `(X+1)^Y = (X+1)^Y (X + (X+1))^u = Σ_a C(u,a) X^a (X+1)^(Y+u-a)`; read off the coefficient of `X^K`. -/
theorem genfun_sum (u K Y : ℕ) (huK : u ≤ K) :
    ∑ a ∈ range (u + 1), c u a * c (Y + u - a) (K - a) = c Y K := by
  have key : ((X : (ZMod 2)[X]) + 1) ^ Y =
      ∑ a ∈ range (u + 1), ((u.choose a : ℕ) : (ZMod 2)[X]) * (X ^ a * (X + 1) ^ (Y + u - a)) := by
    calc ((X : (ZMod 2)[X]) + 1) ^ Y = (X + 1) ^ Y * (X + (X + 1)) ^ u := by
          rw [X_add_X_add_one, one_pow, mul_one]
      _ = ∑ a ∈ range (u + 1), (X + 1) ^ Y * (X ^ a * (X + 1) ^ (u - a) * (u.choose a : (ZMod 2)[X])) := by
          rw [add_pow (X : (ZMod 2)[X]) (X + 1) u, Finset.mul_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' : a ≤ u := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
          rw [show Y + u - a = Y + (u - a) by omega, pow_add]
          ring
  have hc := congrArg (fun p => Polynomial.coeff p K) key
  simp only [coeff_X_add_one_pow, finsetSum_coeff, coeff_natCast_mul] at hc
  rw [show c Y K = ((Y.choose K : ℕ) : ZMod 2) from rfl, hc]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ K := (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)).trans huK
  rw [coeff_X_pow_mul', if_pos ha', coeff_X_add_one_pow]

/-- `(X+1)^(2^t) = X^(2^t) + 1` in `(ZMod 2)[X]`. -/
theorem X_add_one_pow_two_pow (t : ℕ) : ((X : (ZMod 2)[X]) + 1) ^ (2 ^ t) = X ^ (2 ^ t) + 1 := by
  rw [add_pow_char_pow, one_pow]

/-- **Lucas, case one.** `C(2^t + v, 2^t)` is odd for `v < 2^t`. -/
theorem choose_two_pow_add_lt (t v : ℕ) (hv : v < 2 ^ t) : c (2 ^ t + v) (2 ^ t) = 1 := by
  have h := congrArg (fun p => Polynomial.coeff p (2 ^ t))
    (show ((X : (ZMod 2)[X]) + 1) ^ (2 ^ t + v) = (X ^ (2 ^ t) + 1) * (X + 1) ^ v by
      rw [pow_add, X_add_one_pow_two_pow])
  simp only [coeff_X_add_one_pow, add_mul, one_mul, coeff_add, coeff_X_pow_mul', le_refl, if_true,
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.choose_eq_zero_of_lt hv, Nat.cast_zero,
    add_zero] at h
  exact h

/-- **Lucas, second case.** `C(2·2^t + s, 2^t)` is even for `s < 2^t`. -/
theorem choose_two_two_pow_add_lt (t s : ℕ) (hs : s < 2 ^ t) : c (2 * 2 ^ t + s) (2 ^ t) = 0 := by
  have h := congrArg (fun p => Polynomial.coeff p (2 ^ t))
    (show ((X : (ZMod 2)[X]) + 1) ^ (2 * 2 ^ t + s) = (X ^ (2 ^ (t + 1)) + 1) * (X + 1) ^ s by
      rw [pow_add, show 2 * 2 ^ t = 2 ^ (t + 1) by ring, X_add_one_pow_two_pow])
  have hlt : ¬ (2 ^ (t + 1) ≤ 2 ^ t) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := t); omega
  simp only [coeff_X_add_one_pow, add_mul, one_mul, coeff_add, coeff_X_pow_mul', hlt, if_false,
    Nat.choose_eq_zero_of_lt hs, Nat.cast_zero, add_zero] at h
  exact h

/-- **The numerical identity behind the closed form** (FINDING §2(c), "Proof of the identity").  For `K = 2^t`,
`u, v < K` and `N = 2K - 1`:
`Σ_{a ≤ u} c(u,a) Σ_{k=1}^{K-a} c(K-a,k) (c(u+v,k) + c(N,k)) = 1`. -/
theorem core_eq_one (t u v : ℕ) (hu : u < 2 ^ t) (hv : v < 2 ^ t) :
    ∑ a ∈ range (u + 1), c u a *
      ∑ k ∈ Icc 1 (2 ^ t - a), c (2 ^ t - a) k * (c (u + v) k + c (2 * 2 ^ t - 1) k) = 1 := by
  set K := 2 ^ t with hK
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  calc _ = ∑ a ∈ range (u + 1), c u a * (c ((K + v) + u - a) (K - a) + c ((K + (2 * K - 1) - u) + u - a) (K - a)) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' : a ≤ u := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
          rw [inner_eq]
          congr 3 <;> omega
    _ = c (K + v) K + c (K + (2 * K - 1) - u) K := by
          simp only [mul_add, sum_add_distrib]
          rw [genfun_sum u K _ hu.le, genfun_sum u K _ hu.le]
    _ = 1 + 0 := by
          rw [choose_two_pow_add_lt t v hv,
            show K + (2 * K - 1) - u = 2 * K + (K - 1 - u) by omega,
            choose_two_two_pow_add_lt t _ (by omega)]
    _ = 1 := add_zero 1

/-! ## A kernel-computable copy (for the instance checks and the planted controls) -/

/-- The same sum, computed in `ℕ` and reduced mod 2 (`decide`-friendly). -/
def coreNat (K N u v : ℕ) : ℕ :=
  (∑ a ∈ range (u + 1), u.choose a *
    ∑ k ∈ Icc 1 (K - a), (K - a).choose k * ((u + v).choose k + N.choose k)) % 2

/-- `coreAll K N = true` iff the core identity holds for every `u, v < K` with pigeon count `N`. -/
def coreAll (K N : ℕ) : Bool := (List.range K).all fun u => (List.range K).all fun v => coreNat K N u v == 1

theorem coreNat_cast (K N u v : ℕ) :
    ((coreNat K N u v : ℕ) : ZMod 2) = ∑ a ∈ range (u + 1), c u a *
      ∑ k ∈ Icc 1 (K - a), c (K - a) k * (c (u + v) k + c N k) := by
  simp only [coreNat, c, ZMod.natCast_mod]
  push_cast; rfl

end Rung1
