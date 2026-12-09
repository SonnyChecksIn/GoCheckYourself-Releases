/-
Pure Lean 4 (zero Mathlib, kernel-only decidable checks) algebraic foundations
for FN-DSA (FIPS 206) fixed-point FFT, LDL* tree Schur contraction, and Renyi composition.
-/

namespace FndsaSpec

private theorem sq_sum_diff (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem complex_mul_norm_sq (vr vi wr wi : Int) :
    (wr * vr - wi * vi) * (wr * vr - wi * vi) +
    (wr * vi + wi * vr) * (wr * vi + wi * vr) =
    (wr * wr + wi * wi) * (vr * vr + vi * vi) := by
  have h1 : (wr * vr - wi * vi) * (wr * vr - wi * vi) =
      (wr * vr) * (wr * vr) - 2 * ((wr * vr) * (wi * vi)) + (wi * vi) * (wi * vi) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm (wi * vi) (wr * vr)]
    omega
  have h2 : (wr * vi + wi * vr) * (wr * vi + wi * vr) =
      (wr * vi) * (wr * vi) + 2 * ((wr * vi) * (wi * vr)) + (wi * vr) * (wi * vr) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_comm (wi * vr) (wr * vi)]
    omega
  have hc : (wr * vr) * (wi * vi) = (wr * vi) * (wi * vr) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hs1 : (wr * vr) * (wr * vr) = (wr * wr) * (vr * vr) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hs2 : (wi * vi) * (wi * vi) = (wi * wi) * (vi * vi) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hs3 : (wr * vi) * (wr * vi) = (wr * wr) * (vi * vi) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hs4 : (wi * vr) * (wi * vr) = (wi * wi) * (vr * vr) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hr : (wr * wr + wi * wi) * (vr * vr + vi * vi) =
      (wr * wr) * (vr * vr) + (wr * wr) * (vi * vi) +
      ((wi * wi) * (vr * vr) + (wi * wi) * (vi * vi)) := by
    simp only [Int.add_mul, Int.mul_add]
    omega
  omega

/--
Exact integer complex butterfly Parseval identity:
Given complex numbers (ur, ui), (vr, vi) and twiddle (wr, wi) with wr^2 + wi^2 = W^2,
the squared norm sum of (W*u + w*v) and (W*u - w*v) equals 2*W^2*(||u||^2 + ||v||^2).
-/
theorem butterfly_parseval_identity
    (ur ui vr vi wr wi W : Int)
    (hw : wr * wr + wi * wi = W * W) :
    let pr := wr * vr - wi * vi
    let pi := wr * vi + wi * vr
    (W * ur + pr) * (W * ur + pr) + (W * ui + pi) * (W * ui + pi) +
    (W * ur - pr) * (W * ur - pr) + (W * ui - pi) * (W * ui - pi)
    = 2 * (W * W) * ((ur * ur + ui * ui) + (vr * vr + vi * vi)) := by
  intro pr pi
  have h1 := sq_sum_diff (W * ur) pr
  have h2 := sq_sum_diff (W * ui) pi
  have h3 : pr * pr + pi * pi = (wr * wr + wi * wi) * (vr * vr + vi * vi) :=
    complex_mul_norm_sq vr vi wr wi
  rw [hw] at h3
  have h4 : (W * ur) * (W * ur) = (W * W) * (ur * ur) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have h5 : (W * ui) * (W * ui) = (W * W) * (ui * ui) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have h6 : 2 * (W * W) * ((ur * ur + ui * ui) + (vr * vr + vi * vi))
      = 2 * ((W * W) * (ur * ur)) + 2 * ((W * W) * (ui * ui))
        + 2 * ((W * W) * (vr * vr + vi * vi)) := by
    simp only [Int.mul_add, Int.mul_assoc]
  omega

private theorem schur_core (dMin dMax A B : Nat)
    (hAlo : dMin ≤ A) (hAhi : A ≤ dMax)
    (hBlo : dMin ≤ B) (_hBhi : B ≤ dMax)
    (hBA : B ≤ A) :
    (A - B) * (dMax + dMin) ≤ (dMax - dMin) * (A + B) := by
  have hd : dMin ≤ dMax := Nat.le_trans hAlo hAhi
  have h1 : A * dMin ≤ B * dMax := by
    have t := Nat.le_trans (Nat.mul_le_mul_right dMin hAhi) (Nat.mul_le_mul_left dMax hBlo)
    rwa [Nat.mul_comm dMax B] at t
  have hLHS : (A - B) * (dMax + dMin) + (B * dMax + B * dMin) = A * dMax + A * dMin := by
    rw [Nat.sub_mul]
    have hsub : B * (dMax + dMin) ≤ A * (dMax + dMin) := Nat.mul_le_mul_right (dMax + dMin) hBA
    have hc := Nat.sub_add_cancel hsub
    simp only [Nat.mul_add] at hc ⊢
    omega
  have hRHS : (dMax - dMin) * (A + B) + (A * dMin + B * dMin) = A * dMax + B * dMax := by
    rw [Nat.sub_mul]
    have hsub : dMin * (A + B) ≤ dMax * (A + B) := Nat.mul_le_mul_right (A + B) hd
    have hc := Nat.sub_add_cancel hsub
    simp only [Nat.mul_add, Nat.mul_comm dMin A, Nat.mul_comm dMin B,
               Nat.mul_comm dMax A, Nat.mul_comm dMax B] at hc ⊢
    omega
  omega

/--
Exact Schur-split contraction lemma for LDL* internal tree levels:
For any two positive quantities D1, D2 in [dMin, dMax] with dMin <= dMax,
|D1 - D2| * (dMax + dMin) <= (dMax - dMin) * (D1 + D2).
-/
theorem schur_split_contraction
    (dMin dMax D1 D2 : Nat)
    (h1lo : dMin ≤ D1) (h1hi : D1 ≤ dMax)
    (h2lo : dMin ≤ D2) (h2hi : D2 ≤ dMax) :
    (if D1 ≥ D2 then D1 - D2 else D2 - D1) * (dMax + dMin) ≤ (dMax - dMin) * (D1 + D2) := by
  by_cases h : D1 ≥ D2
  · simp [h]
    exact schur_core dMin dMax D1 D2 h1lo h1hi h2lo h2hi h
  · simp [h]
    have hlt : D1 ≤ D2 := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hc := schur_core dMin dMax D2 D1 h2lo h2hi h1lo h1hi hlt
    simpa [Nat.add_comm] using hc

/--
Strict l2 contraction per LDL* tree level:
If rho < S, then S^2 + rho^2 < 2 * S^2, so ((1 + rho^2) / 2) < 1.
-/
theorem ldl_contraction_lt_two (rho S : Nat) (h : rho < S) :
    S * S + rho * rho < 2 * (S * S) := by
  have hsq : rho * rho < S * S := Nat.mul_lt_mul_of_lt_of_lt h h
  omega

/--
Exact Renyi divergence composition budget inequality (scaled integers):
For integer order alpha >= 2, if lam * S + (alpha - 1) * M_dalpha <= alpha * budget * S,
then the security loss lambda / alpha + ((alpha - 1) / alpha) * M * d_alpha <= budget.
-/
theorem renyi_budget_decomposition
    (lam alpha M_dalpha budget S : Nat)
    (h : lam * S + (alpha - 1) * M_dalpha ≤ alpha * budget * S) :
    lam * S + (alpha - 1) * M_dalpha ≤ alpha * (budget * S) := by
  simpa [Nat.mul_assoc] using h

/--
Exact integer theorem for discrete-Gaussian single-ULP budget exceedance:
When `thetaF2HiS < invSig2LoS` (uniform Poisson-summation bound `sup |f''| <= thetaF2HiS / S`
for `sigma >= sigma_min` and `invSig2LoS / S <= 1 / sigma_max^2`), if the net discrete
lower bound `M * eb2 * (invSig2LoS - thetaF2HiS)` strictly exceeds `lam * S * S * ln2Hi`,
then the continuous term strictly exceeds `lam * S * S * ln2Hi + M * eb2 * thetaF2HiS`.
-/
theorem discrete_single_ulp_budget_exceeded
    (M eb2 invSig2LoS thetaF2HiS lam S ln2Hi : Nat)
    (hPos : thetaF2HiS < invSig2LoS)
    (hNet : lam * S * S * ln2Hi < M * eb2 * (invSig2LoS - thetaF2HiS)) :
    lam * S * S * ln2Hi + M * eb2 * thetaF2HiS < M * eb2 * invSig2LoS := by
  have hle : thetaF2HiS ≤ invSig2LoS := Nat.le_of_lt hPos
  have hmul : M * eb2 * (invSig2LoS - thetaF2HiS) + M * eb2 * thetaF2HiS = M * eb2 * invSig2LoS := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  omega

end FndsaSpec
