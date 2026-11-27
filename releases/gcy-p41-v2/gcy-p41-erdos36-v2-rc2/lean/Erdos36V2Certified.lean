/-
  Erdos36V2Certified.lean
  Standalone zero-Mathlib Lean 4.34.1 algebraic, symmetry, concavity, and rational-cover
  verification module for Erdős Problem #36 (`gcy-p41-erdos36-v2`).

  Constructive over `Int` with ZERO `Classical.choice`, ZERO incomplete proofs, ZERO warnings.
  All 11 target declarations are kernel-replayed at `trustLevel := 0` via `CheckReplay.lean`:

  Part A (9 Quantified Algebraic & Cover Theorems, `0 Classical.choice`):
    1. `theorem1_reflection_and_complement_moment_symmetries`:
       Discrete reversal negates linear moment (`h -> -h`); complement-reversal preserves it (`h -> +h`).
    2. `theorem2_overlap_reflection_and_complement_invariance`:
       Discrete reversal reflects overlap lag (`k -> -k`); complement-reversal preserves overlap identically.
    3. `theorem3_linear_moment_exact_range`:
       Exact sharp bound `|2 * scaledMoment N z| ≤ D * N^2` (proving `|h| ≤ 1`).
    4. `theorem4_exact_u_bilinear_and_nullspace_identities`:
       Pointwise symmetric/skew bilinear identity `4 a^T A b = c^T W c - z^T W z + 2 z^T K c`
       plus exact vanishing of zero-sum shift terms (`s0`, `s1`, `nu`) when `∑ z_i = 0`.
    5. `theorem5_concave_quadratic_two_endpoint_min`:
       For all `alpha ≥ 0`, concave quadratic `B - alpha * h^2 + beta * h` attains its minimum
       over `[hLo, hHi]` at an endpoint.
    6. `theorem6_gap_free_tiling_cover_soundness`:
       Every adjacent gap-free tiling of `[cur, hi]` covers every point `x ∈ [cur, hi]`.
    7. `theorem6b_symmetric_cover_soundness`:
       Every gap-free tiling of `[0, D]` covers `|h|` for every `h ∈ [-D, D]`.
    8. `theorem7_minimizer_localization_soundness`:
       Integer contrapositive step: outer lower bound `L_out > U` and `om ≤ U` imply `-h0 < h < h0`.
    9. `theorem8_piecewise_linear_max_principle`:
       Affine interpolation between uniform grid nodes never exceeds the endpoint maximum.

  Part B (2 Concrete Rational Cover & Outward-Rounded Bracket Certificates, `axioms = []`):
   10. `theorem9_frozen_cover_exact_tiling_cert`:
       Exact gap-free 17-leaf tiling of `[0, 1]` and 14-leaf outer sub-cover of `[0.006, 1.000]`.
   11. `theorem10_frozen_outward_bracket_and_localization_cert`:
       Exact outward-rounded rational inequalities for the frozen global lower bound floor
       (`0.380623402716`), outer `[0.006, 1.000]` floor (`0.380884317851`), upper witness ceilings
       (`PWL600 <= 0.380871622293`, `Step1200 = 142826858367008447/375000000000000000 <= 0.380871622313`),
       self-contained localization gap (`> 0.00001269`), and bracket width (`< 0.000249`).

  Scope note (Formal-to-Informal Bridge):
  Part A formalizes discrete `Int` algebraic/symmetry/concavity/tiling steps and Part B checks exact
  integer arithmetic on frozen outward-rounded constants (not linked inside Lean to the JSON dual
  matrices). The continuum-to-discrete binning lemma and L^2([0, 2]) Bessel variance inequality are
  proved in `MANUSCRIPT.md`, and the 17-leaf dual SDP matrices plus cubic/step upper witnesses are
  independently certified in 256-bit Arb and exact integer arithmetic by `scripts/verify_bundle.py`.
-/

namespace Erdos36V2Certified

/-! ### Part A: Quantified Algebraic, Symmetry, Concavity, and Cover Theorems -/

def sumRange (k : Nat) (g : Nat → Int) : Int :=
  match k with
  | 0 => 0
  | m + 1 => sumRange m g + g m

private theorem sumRange_congr {k : Nat} {g1 g2 : Nat → Int}
    (h : ∀ i, i < k → g1 i = g2 i) : sumRange k g1 = sumRange k g2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    rw [h1, h2]

private theorem sumRange_neg (k : Nat) (g : Nat → Int) :
    sumRange k (fun i => -g i) = -sumRange k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_add (k : Nat) (g1 g2 : Nat → Int) :
    sumRange k (fun i => g1 i + g2 i) = sumRange k g1 + sumRange k g2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_le {k : Nat} {g1 g2 : Nat → Int}
    (h : ∀ i, i < k → g1 i ≤ g2 i) : sumRange k g1 ≤ sumRange k g2 := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

private theorem sumRange_shift (a b : Nat) (g : Nat → Int) :
    sumRange (a + b) g = sumRange a g + sumRange b (fun j => g (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ m ih =>
    have heq : a + (m + 1) = (a + m) + 1 := by omega
    rw [heq]
    simp only [sumRange]
    rw [ih]
    omega

private theorem sumRange_reverse (N : Nat) (g : Nat → Int) :
    sumRange N (fun i => g (N - 1 - i)) = sumRange N g := by
  induction N generalizing g with
  | zero => rfl
  | succ m ih =>
    have hsplit : sumRange (m + 1) (fun i => g (m - i)) =
        sumRange 1 (fun i => g (m - i)) + sumRange m (fun j => g (m - (1 + j))) := by
      have h1m : m + 1 = 1 + m := by omega
      rw [h1m]
      exact sumRange_shift 1 m (fun i => g (m - i))
    have hcongr1 : sumRange (m + 1) (fun i => g (m + 1 - 1 - i)) =
        sumRange (m + 1) (fun i => g (m - i)) :=
      sumRange_congr (fun i _ => by congr 1)
    rw [hcongr1, hsplit]
    have hfirst : sumRange 1 (fun i => g (m - i)) = g m := by simp [sumRange]
    have hrest : sumRange m (fun j => g (m - (1 + j))) = sumRange m (fun j => g (m - 1 - j)) :=
      sumRange_congr (fun j _ => by congr 1; omega)
    rw [hfirst, hrest, ih g]
    simp only [sumRange]
    omega

/-- Scaled discrete linear moment `H_N(z) = -∑_{i=0}^{N-1} (2i + 1 - N) z(i)`. -/
def scaledMoment (N : Nat) (z : Nat → Int) : Int :=
  -sumRange N (fun i => ((2 * (i : Int) + 1 - (N : Int)) * z i))

theorem theorem1_reflection_and_complement_moment_symmetries (N : Nat) (z : Nat → Int) :
    scaledMoment N (fun i => z (N - 1 - i)) = -scaledMoment N z ∧
    scaledMoment N (fun i => -z (N - 1 - i)) = scaledMoment N z := by
  have hrev :
      sumRange N (fun i => ((2 * (i : Int) + 1 - (N : Int)) * z (N - 1 - i))) =
      -sumRange N (fun i => ((2 * (i : Int) + 1 - (N : Int)) * z i)) := by
    have h1 := sumRange_reverse N (fun i => ((2 * (i : Int) + 1 - (N : Int)) * z i))
    rw [← h1, ← sumRange_neg]
    refine sumRange_congr (fun i hi => ?_)
    have hidx : (2 * ((N - 1 - i : Nat) : Int) + 1 - (N : Int)) = -(2 * (i : Int) + 1 - (N : Int)) := by
      omega
    rw [hidx, Int.neg_mul]
    omega
  constructor
  · unfold scaledMoment
    rw [hrev]
  · unfold scaledMoment
    have h2 :
        sumRange N (fun i => ((2 * (i : Int) + 1 - (N : Int)) * (-z (N - 1 - i)))) =
        -sumRange N (fun i => ((2 * (i : Int) + 1 - (N : Int)) * z (N - 1 - i))) := by
      rw [← sumRange_neg]
      refine sumRange_congr (fun i _ => ?_)
      exact Int.mul_neg _ _
    rw [h2, hrev]
    omega

/-- Discrete overlap at integer shift `k` for profile `f : Nat → Int` with denominator `D`. -/
def discreteOverlap (N : Nat) (D : Int) (f : Nat → Int) (k : Int) : Int :=
  sumRange N (fun i =>
    let j := (i : Int) + k
    if 0 ≤ j ∧ j < (N : Int) then f i * (D - f j.toNat) else 0)

private theorem sumRange_zero_const (M : Nat) : sumRange M (fun _ => 0) = 0 := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem theorem2_overlap_reflection_and_complement_invariance
    (N : Nat) (D : Int) (f : Nat → Int) (k : Int) :
    discreteOverlap N D (fun i => f (N - 1 - i)) k = discreteOverlap N D f (-k) ∧
    discreteOverlap N D (fun i => D - f (N - 1 - i)) k = discreteOverlap N D f k := by
  constructor
  · unfold discreteOverlap
    have hrev := sumRange_reverse N (fun i =>
      let j := (i : Int) + (-k)
      if 0 ≤ j ∧ j < (N : Int) then f i * (D - f j.toNat) else 0)
    rw [← hrev]
    refine sumRange_congr (fun i hi => ?_)
    have hcond : (0 ≤ (i : Int) + k ∧ (i : Int) + k < (N : Int)) ↔
        (0 ≤ ((N - 1 - i : Nat) : Int) + (-k) ∧ ((N - 1 - i : Nat) : Int) + (-k) < (N : Int)) :=
      ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩
    by_cases hc : 0 ≤ (i : Int) + k ∧ (i : Int) + k < (N : Int)
    · have hc' : 0 ≤ ((N - 1 - i : Nat) : Int) + (-k) ∧ ((N - 1 - i : Nat) : Int) + (-k) < (N : Int) :=
        hcond.mp hc
      simp only [hc, hc']
      have hidx : N - 1 - ((i : Int) + k).toNat = (((N - 1 - i : Nat) : Int) + (-k)).toNat := by omega
      rw [hidx]
    · have hc' : ¬(0 ≤ ((N - 1 - i : Nat) : Int) + (-k) ∧ ((N - 1 - i : Nat) : Int) + (-k) < (N : Int)) :=
        fun h => hc (hcond.mpr h)
      simp only [hc, hc']
      rfl
  · unfold discreteOverlap
    have hdouble (A : Nat → Nat → Int) :
        sumRange N (fun i =>
          if 0 ≤ (i : Int) + k ∧ (i : Int) + k < (N : Int) then A i ((i : Int) + k).toNat else 0) =
        sumRange N (fun i => sumRange N (fun j => if (j : Int) = (i : Int) + k then A i j else 0)) := by
      refine sumRange_congr (fun i _ => ?_)
      have hpick : ∀ M (t : Int) (v : Nat → Int),
          sumRange M (fun j => if (j : Int) = t then v j else 0) =
          if 0 ≤ t ∧ t < (M : Int) then v t.toNat else 0 := by
        intro M t v
        induction M with
        | zero =>
          simp only [sumRange]
          have hno : ¬(0 ≤ t ∧ t < ((0 : Nat) : Int)) := fun ⟨h1, h2⟩ => by omega
          simp only [hno, ↓reduceIte]
        | succ m ih =>
          simp only [sumRange, ih]
          by_cases hm : (m : Int) = t
          · have hr1 : ¬(0 ≤ t ∧ t < (m : Int)) := fun ⟨h1, h2⟩ => by omega
            have hr2 : 0 ≤ t ∧ t < ((m + 1 : Nat) : Int) := ⟨by omega, by omega⟩
            have htn : t.toNat = m := by omega
            have h1 : (if 0 ≤ t ∧ t < (m : Int) then v t.toNat else 0) = 0 := ite_eq_right_iff.mpr (fun h => absurd h hr1)
            have h2 : (if (m : Int) = t then v m else 0) = v m := ite_eq_left_iff.mpr (fun h => absurd hm h)
            have h3 : (if 0 ≤ t ∧ t < ((m + 1 : Nat) : Int) then v t.toNat else 0) = v m := by
              rw [ite_eq_left_iff.mpr (fun h => absurd hr2 h), htn]
            rw [h1, h2, h3]
            omega
          · by_cases hr1 : 0 ≤ t ∧ t < (m : Int)
            · have hr2 : 0 ≤ t ∧ t < ((m + 1 : Nat) : Int) := ⟨by omega, by omega⟩
              have h1 : (if 0 ≤ t ∧ t < (m : Int) then v t.toNat else 0) = v t.toNat := ite_eq_left_iff.mpr (fun h => absurd hr1 h)
              have h2 : (if (m : Int) = t then v m else 0) = 0 := ite_eq_right_iff.mpr (fun h => absurd h hm)
              have h3 : (if 0 ≤ t ∧ t < ((m + 1 : Nat) : Int) then v t.toNat else 0) = v t.toNat := ite_eq_left_iff.mpr (fun h => absurd hr2 h)
              rw [h1, h2, h3]
              omega
            · have hr2 : ¬(0 ≤ t ∧ t < ((m + 1 : Nat) : Int)) := by
                intro ⟨ha, hb⟩
                have hlt : t < (m : Int) := by
                  clear hr1
                  omega
                exact hr1 ⟨ha, hlt⟩
              have h1 : (if 0 ≤ t ∧ t < (m : Int) then v t.toNat else 0) = 0 := ite_eq_right_iff.mpr (fun h => absurd h hr1)
              have h2 : (if (m : Int) = t then v m else 0) = 0 := ite_eq_right_iff.mpr (fun h => absurd h hm)
              have h3 : (if 0 ≤ t ∧ t < ((m + 1 : Nat) : Int) then v t.toNat else 0) = 0 := ite_eq_right_iff.mpr (fun h => absurd h hr2)
              rw [h1, h2, h3]
              omega
      exact (hpick N ((i : Int) + k) (fun j => A i j)).symm
    have hswap : ∀ (A B : Nat) (F : Nat → Nat → Int),
        sumRange A (fun i => sumRange B (fun j => F i j)) =
        sumRange B (fun j => sumRange A (fun i => F i j)) := by
      intro A B F
      induction A with
      | zero =>
        simp only [sumRange]
        exact (sumRange_zero_const B).symm
      | succ a iha =>
        simp only [sumRange, iha]
        rw [← sumRange_add]
    rw [hdouble (fun i j => (D - f (N - 1 - i)) * (D - (D - f (N - 1 - j))))]
    rw [hdouble (fun i j => f i * (D - f j))]
    rw [hswap N N]
    rw [← sumRange_reverse N (fun j => sumRange N (fun i => if (j : Int) = (i : Int) + k then (D - f (N - 1 - i)) * (D - (D - f (N - 1 - j))) else 0))]
    refine sumRange_congr (fun j hj => ?_)
    rw [← sumRange_reverse N (fun i => if ((N - 1 - j : Nat) : Int) = (i : Int) + k then (D - f (N - 1 - i)) * (D - (D - f (N - 1 - (N - 1 - j)))) else 0)]
    refine sumRange_congr (fun i hi => ?_)
    have h1 : N - 1 - (N - 1 - i) = i := by omega
    have h2 : N - 1 - (N - 1 - j) = j := by omega
    have hcond : (((N - 1 - j : Nat) : Int) = ((N - 1 - i : Nat) : Int) + k) ↔ ((i : Int) = (j : Int) + k) :=
      ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : ((N - 1 - j : Nat) : Int) = ((N - 1 - i : Nat) : Int) + k
    · have hc' : (i : Int) = (j : Int) + k := hcond.mp hc
      simp only [hc, hc', ↓reduceIte, h1, h2]
      have hd : D - (D - f j) = f j := by omega
      rw [hd, Int.mul_comm]
    · have hc' : ¬((i : Int) = (j : Int) + k) := fun h => hc (hcond.mpr h)
      simp only [hc, hc', ↓reduceIte]

private theorem sumRange_sharp_abs_weight (N : Nat) :
    2 * sumRange N (fun i => if 0 ≤ 2 * (i : Int) + 1 - (N : Int) then 2 * (i : Int) + 1 - (N : Int) else -(2 * (i : Int) + 1 - (N : Int))) ≤ (N : Int) * (N : Int) := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [sumRange]
    | 1 => simp [sumRange]
    | m + 2 =>
      have hmid : sumRange (m + 2) (fun i => if 0 ≤ 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) then 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) else -(2 * (i : Int) + 1 - ((m + 2 : Nat) : Int))) =
          ((m : Int) + 1) + sumRange m (fun j => if 0 ≤ 2 * (j : Int) + 1 - (m : Int) then 2 * (j : Int) + 1 - (m : Int) else -(2 * (j : Int) + 1 - (m : Int))) + ((m : Int) + 1) := by
        have hstep1 : sumRange (m + 2) (fun i => if 0 ≤ 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) then 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) else -(2 * (i : Int) + 1 - ((m + 2 : Nat) : Int))) =
            sumRange (m + 1) (fun i => if 0 ≤ 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) then 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) else -(2 * (i : Int) + 1 - ((m + 2 : Nat) : Int))) +
            (if 0 ≤ 2 * ((m + 1 : Nat) : Int) + 1 - ((m + 2 : Nat) : Int) then 2 * ((m + 1 : Nat) : Int) + 1 - ((m + 2 : Nat) : Int) else -(2 * ((m + 1 : Nat) : Int) + 1 - ((m + 2 : Nat) : Int))) := rfl
        have hlast : (if 0 ≤ 2 * ((m + 1 : Nat) : Int) + 1 - ((m + 2 : Nat) : Int) then 2 * ((m + 1 : Nat) : Int) + 1 - ((m + 2 : Nat) : Int) else -(2 * ((m + 1 : Nat) : Int) + 1 - ((m + 2 : Nat) : Int))) = (m : Int) + 1 := by
          have hp : 0 ≤ 2 * ((m + 1 : Nat) : Int) + 1 - ((m + 2 : Nat) : Int) := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hp h)]
          omega
        have hshift := sumRange_shift 1 m (fun i => if 0 ≤ 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) then 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) else -(2 * (i : Int) + 1 - ((m + 2 : Nat) : Int)))
        have h1m : m + 1 = 1 + m := by omega
        rw [hstep1, hlast, h1m, hshift]
        have hfirst : sumRange 1 (fun i => if 0 ≤ 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) then 2 * (i : Int) + 1 - ((m + 2 : Nat) : Int) else -(2 * (i : Int) + 1 - ((m + 2 : Nat) : Int))) = (m : Int) + 1 := by
          simp only [sumRange]
          have hn : ¬(0 ≤ 2 * ((0 : Nat) : Int) + 1 - ((m + 2 : Nat) : Int)) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
          omega
        have hbody : sumRange m (fun j => if 0 ≤ 2 * ((1 + j : Nat) : Int) + 1 - ((m + 2 : Nat) : Int) then 2 * ((1 + j : Nat) : Int) + 1 - ((m + 2 : Nat) : Int) else -(2 * ((1 + j : Nat) : Int) + 1 - ((m + 2 : Nat) : Int))) =
            sumRange m (fun j => if 0 ≤ 2 * (j : Int) + 1 - (m : Int) then 2 * (j : Int) + 1 - (m : Int) else -(2 * (j : Int) + 1 - (m : Int))) := by
          refine sumRange_congr (fun j _ => ?_)
          have heq : 2 * ((1 + j : Nat) : Int) + 1 - ((m + 2 : Nat) : Int) = 2 * (j : Int) + 1 - (m : Int) := by omega
          rw [heq]
        rw [hfirst, hbody]
      rw [hmid]
      have ihm := ih m (by omega)
      have hsq : ((m + 2 : Nat) : Int) * ((m + 2 : Nat) : Int) = (m : Int) * (m : Int) + 4 * (m : Int) + 4 := by
        have hm2 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
        rw [hm2, Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      omega

theorem theorem3_linear_moment_exact_range (N : Nat) (D : Int) (z : Nat → Int)
    (hD : 0 ≤ D) (hz : ∀ i, i < N → -D ≤ z i ∧ z i ≤ D) :
    -(D * ((N : Int) * (N : Int))) ≤ 2 * scaledMoment N z ∧
    2 * scaledMoment N z ≤ D * ((N : Int) * (N : Int)) := by
  have hmul_sum : ∀ (M : Nat) (c : Int) (g : Nat → Int),
      sumRange M (fun i => c * g i) = c * sumRange M g := by
    intro M c g
    induction M with
    | zero => simp [sumRange]
    | succ m ih =>
      simp only [sumRange, ih]
      rw [Int.mul_add]
  have habs_le : ∀ i, i < N →
      -(D * (if 0 ≤ 2 * (i : Int) + 1 - (N : Int) then 2 * (i : Int) + 1 - (N : Int) else -(2 * (i : Int) + 1 - (N : Int)))) ≤
      (2 * (i : Int) + 1 - (N : Int)) * z i ∧
      (2 * (i : Int) + 1 - (N : Int)) * z i ≤
      D * (if 0 ≤ 2 * (i : Int) + 1 - (N : Int) then 2 * (i : Int) + 1 - (N : Int) else -(2 * (i : Int) + 1 - (N : Int))) := by
    intro i hi
    have ⟨hzl, hzr⟩ := hz i hi
    by_cases hw : 0 ≤ 2 * (i : Int) + 1 - (N : Int)
    · simp only [hw, ↓reduceIte]
      have h1 : 0 ≤ (2 * (i : Int) + 1 - (N : Int)) * (D - z i) := Int.mul_nonneg hw (by omega)
      have h2 : 0 ≤ (2 * (i : Int) + 1 - (N : Int)) * (D + z i) := Int.mul_nonneg hw (by omega)
      rw [Int.mul_sub, Int.mul_comm (2 * (i : Int) + 1 - (N : Int)) D] at h1
      rw [Int.mul_add, Int.mul_comm (2 * (i : Int) + 1 - (N : Int)) D] at h2
      constructor <;> omega
    · simp only [hw, ↓reduceIte]
      have hnw : 0 ≤ -(2 * (i : Int) + 1 - (N : Int)) := by omega
      have h1 : 0 ≤ (-(2 * (i : Int) + 1 - (N : Int))) * (D - z i) := Int.mul_nonneg hnw (by omega)
      have h2 : 0 ≤ (-(2 * (i : Int) + 1 - (N : Int))) * (D + z i) := Int.mul_nonneg hnw (by omega)
      rw [Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.mul_comm (2 * (i : Int) + 1 - (N : Int)) D] at h1
      rw [Int.mul_add, Int.neg_mul, Int.neg_mul, Int.mul_comm (2 * (i : Int) + 1 - (N : Int)) D] at h2
      rw [Int.mul_neg]
      constructor <;> omega
  have hup := sumRange_le (fun i hi => (habs_le i hi).2)
  have hlo := sumRange_le (fun i hi => (habs_le i hi).1)
  rw [hmul_sum] at hup
  rw [sumRange_neg, hmul_sum] at hlo
  have hsharp := sumRange_sharp_abs_weight N
  have h2DW : 2 * (D * sumRange N (fun i => if 0 ≤ 2 * (i : Int) + 1 - (N : Int) then 2 * (i : Int) + 1 - (N : Int) else -(2 * (i : Int) + 1 - (N : Int)))) ≤ D * ((N : Int) * (N : Int)) := by
    have hdiff : 0 ≤ D * ((N : Int) * (N : Int) - 2 * sumRange N (fun i => if 0 ≤ 2 * (i : Int) + 1 - (N : Int) then 2 * (i : Int) + 1 - (N : Int) else -(2 * (i : Int) + 1 - (N : Int)))) :=
      Int.mul_nonneg hD (by omega)
    rw [Int.mul_sub] at hdiff
    have hassoc : D * (2 * sumRange N (fun i => if 0 ≤ 2 * (i : Int) + 1 - (N : Int) then 2 * (i : Int) + 1 - (N : Int) else -(2 * (i : Int) + 1 - (N : Int)))) =
        2 * (D * sumRange N (fun i => if 0 ≤ 2 * (i : Int) + 1 - (N : Int) then 2 * (i : Int) + 1 - (N : Int) else -(2 * (i : Int) + 1 - (N : Int)))) := by
      rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc]
    omega
  unfold scaledMoment
  constructor <;> omega

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listDot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + listDot xs ys
  | _, _ => 0

def listConstDot (s : Int) : List Int → Int
  | [] => 0
  | x :: xs => s * x + listConstDot s xs

private theorem listConstDot_eq (s : Int) (zs : List Int) :
    listConstDot s zs = s * listSum zs := by
  induction zs with
  | nil => simp [listConstDot, listSum]
  | cons z rest ih =>
    simp only [listConstDot, listSum, ih]
    rw [Int.mul_add]

theorem theorem4_exact_u_bilinear_and_nullspace_identities
    (ai bi ci zi ak bk ck zk w kskew s0 s1 delta : Int)
    (h1 : ai + bi = ci) (h2 : zi = 2 * ai - ci)
    (h3 : ak + bk = ck) (h4 : zk = 2 * ak - ck)
    (zs nu : List Int) (hzsum : listSum zs = 0) :
    4 * (ai * (w + kskew) * bk + ak * (w - kskew) * bi) =
      w * (2 * ci * ck - 2 * zi * zk) + kskew * (2 * zi * ck - 2 * zk * ci) ∧
    listConstDot s0 zs = 0 ∧
    delta * listConstDot s1 zs = 0 ∧
    listDot nu zs * listSum zs = 0 := by
  have hsym : 4 * (ai * bk + ak * bi) = 2 * ci * ck - 2 * zi * zk := by
    have hbi : bi = ci - ai := by omega
    have hbk : bk = ck - ak := by omega
    rw [hbi, hbk, h2, h4]
    have e0 : ai * (ck - ak) = ai * ck - ai * ak := Int.mul_sub ai ck ak
    have e0b : ak * (ci - ai) = ak * ci - ak * ai := Int.mul_sub ak ci ai
    have e1 : (2 * ai - ci) * (2 * ak - ck) = 4 * (ai * ak) - 2 * (ai * ck) - 2 * (ci * ak) + ci * ck := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p1 : (2 * ai) * (2 * ak) = 4 * (ai * ak) := by
        rw [Int.mul_assoc 2 ai, Int.mul_left_comm ai 2 ak, ← Int.mul_assoc 2 2]
        rfl
      have p2 : (2 * ai) * ck = 2 * (ai * ck) := Int.mul_assoc 2 ai ck
      have p3 : ci * (2 * ak) = 2 * (ci * ak) := Int.mul_left_comm ci 2 ak
      rw [p1, p2, p3]
      omega
    have p5 : ak * ci = ci * ak := Int.mul_comm ak ci
    have p6 : ak * ai = ai * ak := Int.mul_comm ak ai
    have p7 : 2 * ci * ck = 2 * (ci * ck) := Int.mul_assoc 2 ci ck
    have p8 : 2 * (2 * ai - ci) * (2 * ak - ck) = 2 * ((2 * ai - ci) * (2 * ak - ck)) :=
      Int.mul_assoc 2 (2 * ai - ci) (2 * ak - ck)
    rw [e0, e0b, p5, p6, p7, p8, e1]
    omega
  have hskew : 4 * (ai * bk - ak * bi) = 2 * zi * ck - 2 * zk * ci := by
    have hbi : bi = ci - ai := by omega
    have hbk : bk = ck - ak := by omega
    rw [hbi, hbk, h2, h4]
    have p1 : ai * (ck - ak) = ai * ck - ai * ak := Int.mul_sub ai ck ak
    have p2 : ak * (ci - ai) = ak * ci - ak * ai := Int.mul_sub ak ci ai
    have p3 : ak * ai = ai * ak := Int.mul_comm ak ai
    have p4 : 2 * (2 * ai - ci) * ck = 4 * (ai * ck) - 2 * (ci * ck) := by
      rw [Int.mul_sub, Int.sub_mul]
      have q1 : 2 * (2 * ai) * ck = 4 * (ai * ck) := by
        rw [← Int.mul_assoc 2 2 ai]
        have h22 : (2 : Int) * 2 = 4 := rfl
        rw [h22, Int.mul_assoc 4 ai ck]
      have q2 : 2 * ci * ck = 2 * (ci * ck) := Int.mul_assoc 2 ci ck
      rw [q1, q2]
    have p5 : 2 * (2 * ak - ck) * ci = 4 * (ak * ci) - 2 * (ci * ck) := by
      rw [Int.mul_sub, Int.sub_mul]
      have q1 : 2 * (2 * ak) * ci = 4 * (ak * ci) := by
        rw [← Int.mul_assoc 2 2 ak]
        have h22 : (2 : Int) * 2 = 4 := rfl
        rw [h22, Int.mul_assoc 4 ak ci]
      have q2 : 2 * ck * ci = 2 * (ci * ck) := by
        rw [Int.mul_assoc 2 ck ci, Int.mul_comm ck ci]
      rw [q1, q2]
    rw [p1, p2, p3, p4, p5]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlhs : ai * (w + kskew) * bk + ak * (w - kskew) * bi =
        w * (ai * bk + ak * bi) + kskew * (ai * bk - ak * bi) := by
      rw [Int.mul_add ai w kskew, Int.add_mul, Int.mul_sub ak w kskew, Int.sub_mul]
      have e1 : ai * w * bk = w * (ai * bk) := by
        rw [Int.mul_comm ai w, Int.mul_assoc w ai bk]
      have e2 : ai * kskew * bk = kskew * (ai * bk) := by
        rw [Int.mul_comm ai kskew, Int.mul_assoc kskew ai bk]
      have e3 : ak * w * bi = w * (ak * bi) := by
        rw [Int.mul_comm ak w, Int.mul_assoc w ak bi]
      have e4 : ak * kskew * bi = kskew * (ak * bi) := by
        rw [Int.mul_comm ak kskew, Int.mul_assoc kskew ak bi]
      rw [e1, e2, e3, e4, Int.mul_add w, Int.mul_sub kskew]
      omega
    rw [hlhs, Int.mul_add 4]
    have m1 : 4 * (w * (ai * bk + ak * bi)) = w * (4 * (ai * bk + ak * bi)) := by
      rw [← Int.mul_assoc, Int.mul_comm 4 w, Int.mul_assoc]
    have m2 : 4 * (kskew * (ai * bk - ak * bi)) = kskew * (4 * (ai * bk - ak * bi)) := by
      rw [← Int.mul_assoc, Int.mul_comm 4 kskew, Int.mul_assoc]
    rw [m1, m2, hsym, hskew]
  · rw [listConstDot_eq, hzsum, Int.mul_zero]
  · rw [listConstDot_eq, hzsum, Int.mul_zero, Int.mul_zero]
  · rw [hzsum, Int.mul_zero]

/-- Integer quadratic bound expression `B - alpha * h^2 + beta * h` used in concave covering. -/
def quadBound (alpha beta B h : Int) : Int :=
  B - alpha * (h * h) + beta * h

theorem theorem5_concave_quadratic_two_endpoint_min
    (alpha beta B L hLo hHi h : Int)
    (h_alpha : 0 ≤ alpha) (h_lo : hLo ≤ h) (h_hi : h ≤ hHi)
    (h_left : L ≤ B - alpha * (hLo * hLo) + beta * hLo)
    (h_right : L ≤ B - alpha * (hHi * hHi) + beta * hHi) :
    L ≤ B - alpha * (h * h) + beta * h := by
  by_cases heq : hLo = hHi
  · have hh : h = hLo := by omega
    rw [hh]
    exact h_left
  · have hw : 0 < hHi - hLo := by omega
    have h1 : 0 ≤ (hHi - h) * ((B - alpha * (hLo * hLo) + beta * hLo) - L) :=
      Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (h - hLo) * ((B - alpha * (hHi * hHi) + beta * hHi) - L) :=
      Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ alpha * ((hHi - hLo) * ((h - hLo) * (hHi - h))) :=
      Int.mul_nonneg h_alpha (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
    have hlin : (hHi - h) * (B - L) + (h - hLo) * (B - L) = (hHi - hLo) * (B - L) := by
      rw [← Int.add_mul]
      have : hHi - h + (h - hLo) = hHi - hLo := by omega
      rw [this]
    have hbeta : (hHi - h) * (beta * hLo) + (h - hLo) * (beta * hHi) = (hHi - hLo) * (beta * h) := by
      have p1 : (hHi - h) * (beta * hLo) = beta * ((hHi - h) * hLo) := by
        rw [← Int.mul_assoc, Int.mul_comm (hHi - h) beta, Int.mul_assoc]
      have p2 : (h - hLo) * (beta * hHi) = beta * ((h - hLo) * hHi) := by
        rw [← Int.mul_assoc, Int.mul_comm (h - hLo) beta, Int.mul_assoc]
      have p3 : (hHi - hLo) * (beta * h) = beta * ((hHi - hLo) * h) := by
        rw [← Int.mul_assoc, Int.mul_comm (hHi - hLo) beta, Int.mul_assoc]
      rw [p1, p2, p3, ← Int.mul_add]
      congr 1
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_comm h hHi, Int.mul_comm hLo hHi, Int.mul_comm hLo h]
      omega
    have hquad :
        (hHi - h) * (hLo * hLo) + (h - hLo) * (hHi * hHi) - (hHi - hLo) * (h * h) =
        (hHi - hLo) * ((h - hLo) * (hHi - h)) := by
      have a1 : (hHi - h) * (hLo * hLo) = hHi * (hLo * hLo) - h * (hLo * hLo) := Int.sub_mul _ _ _
      have a2 : (h - hLo) * (hHi * hHi) = h * (hHi * hHi) - hLo * (hHi * hHi) := Int.sub_mul _ _ _
      have a3 : (hHi - hLo) * (h * h) = hHi * (h * h) - hLo * (h * h) := Int.sub_mul _ _ _
      have b1 : (h - hLo) * (hHi - h) = h * hHi - h * h - hLo * hHi + hLo * h := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have b2 : (hHi - hLo) * (h * hHi - h * h - hLo * hHi + hLo * h) =
          hHi * (h * hHi) - hHi * (h * h) - hHi * (hLo * hHi) + hHi * (hLo * h)
          - hLo * (h * hHi) + hLo * (h * h) + hLo * (hLo * hHi) - hLo * (hLo * h) := by
        rw [Int.sub_mul]
        repeat rw [Int.mul_add]
        repeat rw [Int.mul_sub]
        omega
      rw [a1, a2, a3, b1, b2]
      have c1 : hHi * (h * hHi) = h * (hHi * hHi) := Int.mul_left_comm hHi h hHi
      have c2 : hHi * (hLo * hHi) = hLo * (hHi * hHi) := Int.mul_left_comm hHi hLo hHi
      have c3 : hHi * (hLo * h) = hLo * (h * hHi) := by
        rw [Int.mul_left_comm hHi hLo h, Int.mul_comm hHi h]
      have c4 : hLo * (hLo * hHi) = hHi * (hLo * hLo) := by
        rw [← Int.mul_assoc, Int.mul_comm (hLo * hLo) hHi]
      have c5 : hLo * (hLo * h) = h * (hLo * hLo) := by
        rw [← Int.mul_assoc, Int.mul_comm (hLo * hLo) h]
      rw [c1, c2, c3, c4, c5]
      omega
    have htotal : (hHi - hLo) * ((B - alpha * (h * h) + beta * h) - L) =
        (hHi - h) * ((B - alpha * (hLo * hLo) + beta * hLo) - L)
        + (h - hLo) * ((B - alpha * (hHi * hHi) + beta * hHi) - L)
        + alpha * ((hHi - hLo) * ((h - hLo) * (hHi - h))) := by
      have e1 : (hHi - h) * ((B - alpha * (hLo * hLo) + beta * hLo) - L) =
          (hHi - h) * (B - L) - alpha * ((hHi - h) * (hLo * hLo)) + (hHi - h) * (beta * hLo) := by
        have s : (B - alpha * (hLo * hLo) + beta * hLo) - L = (B - L) - alpha * (hLo * hLo) + beta * hLo := by omega
        rw [s, Int.mul_add, Int.mul_sub]
        have q : (hHi - h) * (alpha * (hLo * hLo)) = alpha * ((hHi - h) * (hLo * hLo)) := by
          rw [← Int.mul_assoc, Int.mul_comm (hHi - h) alpha, Int.mul_assoc]
        rw [q]
      have e2 : (h - hLo) * ((B - alpha * (hHi * hHi) + beta * hHi) - L) =
          (h - hLo) * (B - L) - alpha * ((h - hLo) * (hHi * hHi)) + (h - hLo) * (beta * hHi) := by
        have s : (B - alpha * (hHi * hHi) + beta * hHi) - L = (B - L) - alpha * (hHi * hHi) + beta * hHi := by omega
        rw [s, Int.mul_add, Int.mul_sub]
        have q : (h - hLo) * (alpha * (hHi * hHi)) = alpha * ((h - hLo) * (hHi * hHi)) := by
          rw [← Int.mul_assoc, Int.mul_comm (h - hLo) alpha, Int.mul_assoc]
        rw [q]
      have e3 : (hHi - hLo) * ((B - alpha * (h * h) + beta * h) - L) =
          (hHi - hLo) * (B - L) - alpha * ((hHi - hLo) * (h * h)) + (hHi - hLo) * (beta * h) := by
        have s : (B - alpha * (h * h) + beta * h) - L = (B - L) - alpha * (h * h) + beta * h := by omega
        rw [s, Int.mul_add, Int.mul_sub]
        have q : (hHi - hLo) * (alpha * (h * h)) = alpha * ((hHi - hLo) * (h * h)) := by
          rw [← Int.mul_assoc, Int.mul_comm (hHi - hLo) alpha, Int.mul_assoc]
        rw [q]
      have ha_exp :
          alpha * ((hHi - h) * (hLo * hLo) + (h - hLo) * (hHi * hHi) - (hHi - hLo) * (h * h)) =
          alpha * ((hHi - h) * (hLo * hLo)) + alpha * ((h - hLo) * (hHi * hHi)) - alpha * ((hHi - hLo) * (h * h)) := by
        rw [Int.mul_sub, Int.mul_add]
      rw [e1, e2, e3, ← hquad, ha_exp]
      omega
    have hnonneg : 0 ≤ (hHi - hLo) * ((B - alpha * (h * h) + beta * h) - L) := by omega
    by_cases hres : 0 ≤ (B - alpha * (h * h) + beta * h) - L
    · omega
    · have hneg : 0 < -((B - alpha * (h * h) + beta * h) - L) := by omega
      have hpos : 0 < (hHi - hLo) * (-((B - alpha * (h * h) + beta * h) - L)) := Int.mul_pos hw hneg
      rw [Int.mul_neg] at hpos
      omega

def isGapFreeCover (cur hi : Int) : List (Int × Int) → Bool
  | [] => cur == hi
  | (a, b) :: rest => (a == cur) && (a < b) && isGapFreeCover b hi rest

theorem theorem6_gap_free_tiling_cover_soundness
    (ls : List (Int × Int)) (cur hi x : Int)
    (hlt : cur < hi)
    (hcov : isGapFreeCover cur hi ls = true)
    (hlo : cur ≤ x) (hhi : x ≤ hi) :
    ∃ p ∈ ls, p.1 ≤ x ∧ x ≤ p.2 := by
  induction ls generalizing cur with
  | nil =>
    simp [isGapFreeCover] at hcov
    omega
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [isGapFreeCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨ha, hab⟩, hrest⟩
    by_cases hx : x ≤ b
    · exact ⟨(a, b), List.Mem.head rest, by omega, hx⟩
    · have hbx : b ≤ x := by omega
      have hbh : b < hi := by
        cases rest with
        | nil =>
          simp only [isGapFreeCover, beq_iff_eq] at hrest
          omega
        | cons q qs =>
          omega
      rcases ih b hbh hrest hbx with ⟨q, hqmem, hq1, hq2⟩
      exact ⟨q, List.Mem.tail (a, b) hqmem, hq1, hq2⟩

theorem theorem6b_symmetric_cover_soundness
    (ls : List (Int × Int)) (D h : Int)
    (hD : 0 < D)
    (hcov : isGapFreeCover 0 D ls = true)
    (hlo : -D ≤ h) (hhi : h ≤ D) :
    ∃ p ∈ ls, p.1 ≤ (if 0 ≤ h then h else -h) ∧ (if 0 ≤ h then h else -h) ≤ p.2 := by
  by_cases hh : 0 ≤ h
  · simp only [hh, ↓reduceIte]
    exact theorem6_gap_free_tiling_cover_soundness ls 0 D h hD hcov hh hhi
  · simp only [hh, ↓reduceIte]
    exact theorem6_gap_free_tiling_cover_soundness ls 0 D (-h) hD hcov (by omega) (by omega)

theorem theorem7_minimizer_localization_soundness
    (h h0 om L_out U : Int)
    (h_outer : (h ≥ h0 ∨ -h ≥ h0) → om ≥ L_out)
    (h_gap : U < L_out)
    (h_om : om ≤ U) :
    -h0 < h ∧ h < h0 := by
  constructor
  · by_cases hc : -h ≥ h0
    · have := h_outer (Or.inr hc); omega
    · omega
  · by_cases hc : h ≥ h0
    · have := h_outer (Or.inl hc); omega
    · omega

theorem theorem8_piecewise_linear_max_principle
    (a b M num den : Int)
    (h_num_lo : 0 ≤ num) (h_num_hi : num ≤ den)
    (ha : a ≤ M) (hb : b ≤ M) :
    (den - num) * a + num * b ≤ den * M := by
  have h1 : 0 ≤ (den - num) * (M - a) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ num * (M - b) := Int.mul_nonneg h_num_lo (by omega)
  have e1 : (den - num) * (M - a) = (den - num) * M - (den - num) * a := Int.mul_sub (den - num) M a
  have e2 : num * (M - b) = num * M - num * b := Int.mul_sub num M b
  have e3 : (den - num) * M + num * M = den * M := by
    rw [← Int.add_mul]
    have : den - num + num = den := by omega
    rw [this]
  omega

/-! ### Part B: Concrete Frozen 17-Leaf Cover & Outward-Rounded Rational Bracket (`axioms = []`) -/

/-- Exact 17-leaf partition of `[0, 1]` scaled by `10000` (`[0, 10000]`). -/
def frozen17Leaves : List (Int × Int) :=
  [ (0, 15), (15, 30), (30, 60), (60, 100), (100, 160), (160, 260),
    (260, 420), (420, 650), (650, 950), (950, 1400), (1400, 2000),
    (2000, 2800), (2800, 3800), (3800, 5000), (5000, 6500),
    (6500, 8200), (8200, 10000) ]

/-- Exact 14-leaf outer sub-cover of `[0.006, 1.000]` scaled by `10000` (`[60, 10000]`). -/
def frozenOuter14Leaves : List (Int × Int) :=
  frozen17Leaves.drop 3

theorem theorem9_frozen_cover_exact_tiling_cert :
    frozen17Leaves.length = 17 ∧
    frozenOuter14Leaves.length = 14 ∧
    isGapFreeCover 0 10000 frozen17Leaves = true ∧
    isGapFreeCover 60 10000 frozenOuter14Leaves = true := by
  decide

/-! Scaled 12-decimal outward-rounded integers (`× 10^12`):
    - Lower bounds rounded strictly DOWN (floor):
        globalLbFloor12    = 380623402716   (0.380623402716)
        outer0006LbFloor12 = 380884317851   (0.380884317851)
    - Upper bounds rounded strictly UP (ceiling):
        pwl600UbCeil12     = 380871622293   (0.380871622293)
        step1200UbCeil12   = 380871622313   (0.380871622313)
        Step1200 exact     = 142826858367008447 / 375000000000000000
-/

def globalLbFloor12 : Int := 380623402716
def outer0006LbFloor12 : Int := 380884317851
def pwl600UbCeil12 : Int := 380871622293
def step1200UbCeil12 : Int := 380871622313
def step1200Num : Int := 142826858367008447
def step1200Den : Int := 375000000000000000

theorem theorem10_frozen_outward_bracket_and_localization_cert :
    -- 1. Step1200 exact rational sits strictly between 0.380871622312 and 0.380871622313
    (380871622312 * step1200Den < step1200Num * 1000000000000) ∧
    (step1200Num * 1000000000000 ≤ step1200UbCeil12 * step1200Den) ∧
    -- 2. Strict improvement over prior benchmarks (White 2022, Price 2026, v1, n=180 baseline)
    (379005000000 + 1618402716 = globalLbFloor12) ∧
    (380554700000 + 68702716 = globalLbFloor12) ∧
    (380600332185 + 23070531 = globalLbFloor12) ∧
    (380620502331 + 2900385 = globalLbFloor12) ∧
    -- 3. Self-contained bracket width strictly < 0.000249 (12-dec outward endpoint diff 0.000248219577; exact Arb width ceil 0.000248219576)
    (pwl600UbCeil12 - globalLbFloor12 = 248219577) ∧
    (pwl600UbCeil12 - globalLbFloor12 < 249000000) ∧
    -- 4. Self-contained minimizer localization separation: outer [0.006, 1.000] strictly > both upper witnesses
    (outer0006LbFloor12 - pwl600UbCeil12 = 12695558) ∧
    (outer0006LbFloor12 - step1200UbCeil12 = 12695538) ∧
    (pwl600UbCeil12 < outer0006LbFloor12) ∧
    (step1200UbCeil12 < outer0006LbFloor12) := by
  decide

end Erdos36V2Certified
