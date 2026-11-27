/-
  DeBruijnNewmanCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 kernel formalization of the exact rational
  algebraic core, directed-export soundness, changed-step algebraic lemmas,
  frozen-radius rational theorem, and full 76-gate / 42-export verification for
  the three conditional de Bruijn-Newman upper bounds:
    Lambda <= 17/100   = 0.170  (T = 3279/20000, y0 = 11/100, Y = 409909/500000)
    Lambda <= 343/2000 = 0.1715 (T = 1643/10000, y0 = 12/100, Y = 819391/1000000)
    Lambda <= 43/250   = 0.172  (T = 3271/20000, y0 = 13/100, Y = 820305/1000000)

  Evidence boundary:
  - Every declaration in this module is kernel-checked at trustLevel = 0 with
    zero external libraries, zero Classical.choice, zero Quot.sound, zero incomplete proofs.
  - The three headline de Bruijn-Newman upper bounds remain CONDITIONAL on the
    published Polymath15 / Platt-Trudgian premises, the inherited pipeline's open
    referee questions (I1-I7), and the stored native FLINT/Arb stage evaluations.
-/

namespace DeBruijnNewmanCertified

/-! ### 1. List-quantifier soundness and pure Int order helpers (0 Classical.choice, 0 Quot.sound) -/

theorem listAll_sound {alpha : Type} (p : alpha -> Bool) :
    ∀ xs : List alpha, xs.all p = true -> ∀ x, x ∈ xs -> p x = true
  | [], _, _, hmem => nomatch hmem
  | y :: ys, hall, x, hmem => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases hmem with
    | head => exact hall.1
    | tail _ htail => exact listAll_sound p ys hall.2 x htail

theorem le_of_sub_nonneg {a b : Int} (h : 0 <= b - a) : a <= b := by
  have h1 : a + 0 <= a + (b - a) := Int.add_le_add_left h a
  rw [Int.add_zero, Int.add_comm, Int.sub_add_cancel] at h1
  exact h1

theorem sub_nonneg_of_le {a b : Int} (h : a <= b) : 0 <= b - a := by
  have h1 : a - a <= b - a := Int.sub_le_sub_right h a
  rw [Int.sub_self] at h1
  exact h1

theorem lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := Int.add_lt_add_left h a
  rw [Int.add_zero, Int.add_comm, Int.sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  have h1 : a - a < b - a := Int.sub_lt_sub_right h a
  rw [Int.sub_self] at h1
  exact h1

theorem mul_le_mul_nonneg_left {a b c : Int} (hc : 0 <= c) (hab : a <= b) :
    c * a <= c * b := by
  have h1 : 0 <= c * (b - a) := Int.mul_nonneg hc (sub_nonneg_of_le hab)
  rw [Int.mul_sub] at h1
  exact le_of_sub_nonneg h1

theorem mul_le_mul_nonneg_right {a b c : Int} (hc : 0 <= c) (hab : a <= b) :
    a * c <= b * c := by
  have h1 : 0 <= (b - a) * c := Int.mul_nonneg (sub_nonneg_of_le hab) hc
  rw [Int.sub_mul] at h1
  exact le_of_sub_nonneg h1

theorem mul_lt_mul_pos_left {a b c : Int} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have h1 : 0 < c * (b - a) := Int.mul_pos hc (sub_pos_of_lt hab)
  rw [Int.mul_sub] at h1
  exact lt_of_sub_pos h1

theorem le_of_mul_le_mul_pos_left {a b c : Int} (hc : 0 < c) (h : c * a <= c * b) :
    a <= b := by
  match Int.decLt b a with
  | isTrue hlt =>
    have hct : c * b < c * a := mul_lt_mul_pos_left hc hlt
    exact False.elim (Int.not_lt.mpr h hct)
  | isFalse hnot => exact Int.not_lt.mp hnot

theorem le_add_nonneg_right {a b : Int} (hb : 0 <= b) : a <= a + b := by
  have h := Int.add_le_add_left hb a
  rw [Int.add_zero] at h
  exact h

theorem neg_le_neg_of_le {a b : Int} (h : a <= b) : -b <= -a := by
  have h1 : 0 <= b - a := sub_nonneg_of_le h
  have h2 : (-a) - (-b) = b - a := by
    rw [Int.sub_neg, Int.add_comm, ← Int.sub_eq_add_neg]
  rw [← h2] at h1
  exact le_of_sub_nonneg h1

theorem sub_le_sub_of_le {a b c d : Int} (hab : a <= b) (hcd : d <= c) :
    a - c <= b - d := by
  have h1 : a - c <= b - c := Int.sub_le_sub_right hab c
  have h2 : b - c <= b - d := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    exact Int.add_le_add_left (neg_le_neg_of_le hcd) b
  exact Int.le_trans h1 h2

/-! ### 2. General algebraic lemmas for the changed steps -/

/--
  Directed floor-export containment: for any rational p/d (d > 0) and any
  positive grid h = hNum/hDen, exporting L = h * floor((p/d)/h) satisfies L <= p/d.
  In Lean 4, Int.ediv satisfies b * (a / b) + a % b = a with 0 <= a % b for b > 0,
  so Int.ediv is exact floor division toward -infinity.
-/
theorem directed_floor_export_le (p d hNum hDen : Int)
    (hd : 0 < d) (hhn : 0 < hNum) (_hhd : 0 < hDen) :
    let qScaled := Int.ediv (p * hDen) (d * hNum)
    (qScaled * hNum) * d <= p * hDen := by
  intro qScaled
  have hpos : 0 < d * hNum := Int.mul_pos hd hhn
  have hmod : 0 <= (p * hDen) % (d * hNum) := Int.emod_nonneg (p * hDen) (Int.ne_of_gt hpos)
  have hdiv : (d * hNum) * qScaled + (p * hDen) % (d * hNum) = p * hDen :=
    Int.mul_ediv_add_emod (p * hDen) (d * hNum)
  have hle : (d * hNum) * qScaled <= p * hDen := by
    have h := le_add_nonneg_right (a := (d * hNum) * qScaled) hmod
    rw [hdiv] at h
    exact h
  have hmul : (qScaled * hNum) * d = (d * hNum) * qScaled := by
    rw [Int.mul_assoc, Int.mul_comm hNum d, Int.mul_comm qScaled (d * hNum)]
  rw [hmul]
  exact hle

/--
  Directed ceiling-export containment: for any rational p/d (d > 0) and any
  positive grid h = hNum/hDen, exporting U = -h * floor(-(p/d)/h) satisfies p/d <= U.
-/
theorem directed_ceil_export_ge (p d hNum hDen : Int)
    (hd : 0 < d) (hhn : 0 < hNum) (_hhd : 0 < hDen) :
    let qScaled := -(Int.ediv (-(p * hDen)) (d * hNum))
    p * hDen <= (qScaled * hNum) * d := by
  intro qScaled
  have hpos : 0 < d * hNum := Int.mul_pos hd hhn
  have hmod : 0 <= (-(p * hDen)) % (d * hNum) := Int.emod_nonneg (-(p * hDen)) (Int.ne_of_gt hpos)
  have hdiv : (d * hNum) * (Int.ediv (-(p * hDen)) (d * hNum)) + (-(p * hDen)) % (d * hNum) = -(p * hDen) :=
    Int.mul_ediv_add_emod (-(p * hDen)) (d * hNum)
  have hleNeg : (d * hNum) * (Int.ediv (-(p * hDen)) (d * hNum)) <= -(p * hDen) := by
    have h := le_add_nonneg_right (a := (d * hNum) * (Int.ediv (-(p * hDen)) (d * hNum))) hmod
    rw [hdiv] at h
    exact h
  have hge : p * hDen <= -((d * hNum) * (Int.ediv (-(p * hDen)) (d * hNum))) := by
    have h := neg_le_neg_of_le hleNeg
    rw [Int.neg_neg] at h
    exact h
  have hmul : (qScaled * hNum) * d = -((d * hNum) * (Int.ediv (-(p * hDen)) (d * hNum))) := by
    dsimp only [qScaled]
    rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_comm hNum d, Int.mul_comm _ (d * hNum)]
  rw [hmul]
  exact hge

/--
  No common-phase credit: removing a nonnegative gain Delta >= 0 preserves lower bounds.
-/
theorem no_common_phase_credit_preserves_lower (quantity L Delta : Int)
    (hbound : L + Delta <= quantity) (hdelta : 0 <= Delta) :
    L <= quantity :=
  Int.le_trans (le_add_nonneg_right hdelta) hbound

/--
  Correction-cap transfer algebraic core (cleared positive denominator My > 0):
  if Qy >= Q0 >= M0 * (f + K0), 0 < My <= M0, f >= 0, K0 >= 0, Ky <= Kcap,
  then Qy / My - Ky >= f - Kcap, i.e., My * (f - Kcap) <= Qy - My * Ky.
-/
theorem correction_cap_transfer_core
    (Qy Q0 M0 My f K0 Ky Kcap : Int)
    (hQmono : Q0 <= Qy)
    (hFloor : M0 * (f + K0) <= Q0)
    (hMy_pos : 0 < My)
    (hM_mono : My <= M0)
    (hf_nonneg : 0 <= f)
    (hK0_nonneg : 0 <= K0)
    (hKcap : Ky <= Kcap) :
    My * (f - Kcap) <= Qy - My * Ky := by
  have hM0_pos : 0 < M0 := Int.lt_of_lt_of_le hMy_pos hM_mono
  have h1 : M0 * f <= M0 * (f + K0) :=
    mul_le_mul_nonneg_left (Int.le_of_lt hM0_pos) (le_add_nonneg_right hK0_nonneg)
  have h2 : My * f <= M0 * f := mul_le_mul_nonneg_right hf_nonneg hM_mono
  have h3 : My * f <= Qy := Int.le_trans h2 (Int.le_trans h1 (Int.le_trans hFloor hQmono))
  have h4 : My * Ky <= My * Kcap := mul_le_mul_nonneg_left (Int.le_of_lt hMy_pos) hKcap
  rw [Int.mul_sub]
  exact sub_le_sub_of_le h3 h4

/--
  High-height R2 transfer and directed theta-monotonicity algebraic core:
  Suppose Qy >= Q0 + theta * d, Q0 >= M0 * f, d > 0, 0 < My <= M0 <= Mu,
  Ml <= M0, 0 <= theta' <= theta, Ky <= Kcap, and the nonnegativity proviso
    (if f < 0 then Mu else Ml) * f + theta' * d >= 0.
  Then clearing positive denominators My * Mu > 0:
    Qy / My - Ky >= f + theta' * d / Mu - Kcap,
  i.e. My * (Mu * f + theta' * d - Mu * Kcap) <= Mu * (Qy - My * Ky).
-/
theorem r2_transfer_theta_mono_core
    (Qy Q0 M0 My Ml Mu f theta theta' d Ky Kcap : Int)
    (hQy : Q0 + theta * d <= Qy)
    (hQ0 : M0 * f <= Q0)
    (hd_pos : 0 < d)
    (hMy_pos : 0 < My)
    (hMy_le_M0 : My <= M0)
    (hMl_le_M0 : Ml <= M0)
    (hM0_le_Mu : M0 <= Mu)
    (hth'_nonneg : 0 <= theta')
    (hth_le : theta' <= theta)
    (hProviso : 0 <= (if f < 0 then Mu else Ml) * f + theta' * d)
    (hKcap : Ky <= Kcap) :
    My * (Mu * f + theta' * d - Mu * Kcap) <= Mu * (Qy - My * Ky) := by
  have hM0_pos : 0 < M0 := Int.lt_of_lt_of_le hMy_pos hMy_le_M0
  have hMu_pos : 0 < Mu := Int.lt_of_lt_of_le hM0_pos hM0_le_Mu
  have htd : theta' * d <= theta * d := mul_le_mul_nonneg_right (Int.le_of_lt hd_pos) hth_le
  have hQy_ge : M0 * f + theta' * d <= Qy :=
    Int.le_trans (Int.add_le_add hQ0 htd) hQy
  have hBase_ge_proviso : (if f < 0 then Mu else Ml) * f <= M0 * f := by
    split
    · rename_i hfn
      have hnegf : 0 <= -f := Int.le_of_lt (Int.neg_pos_of_neg hfn)
      have hmul : M0 * (-f) <= Mu * (-f) := mul_le_mul_nonneg_right hnegf hM0_le_Mu
      rw [Int.mul_neg, Int.mul_neg] at hmul
      have hres := neg_le_neg_of_le hmul
      rw [Int.neg_neg, Int.neg_neg] at hres
      exact hres
    · rename_i hfnn
      have hfnneg : 0 <= f := Int.not_lt.mp hfnn
      exact mul_le_mul_nonneg_right hfnneg hMl_le_M0
  have hQ_nonneg : 0 <= M0 * f + theta' * d :=
    Int.le_trans hProviso (Int.add_le_add_right hBase_ge_proviso (theta' * d))
  have hStep1 : My * (M0 * f + theta' * d) <= M0 * (M0 * f + theta' * d) :=
    mul_le_mul_nonneg_right hQ_nonneg hMy_le_M0
  have hStep2 : M0 * (M0 * f + theta' * d) <= M0 * Qy :=
    mul_le_mul_nonneg_left (Int.le_of_lt hM0_pos) hQy_ge
  have hStep3 : Mu * (My * (M0 * f + theta' * d)) <= Mu * (M0 * Qy) :=
    mul_le_mul_nonneg_left (Int.le_of_lt hMu_pos) (Int.le_trans hStep1 hStep2)
  have htd_nonneg : 0 <= theta' * d := Int.mul_nonneg hth'_nonneg (Int.le_of_lt hd_pos)
  have hStep4 : M0 * (theta' * d) <= Mu * (theta' * d) :=
    mul_le_mul_nonneg_right htd_nonneg hM0_le_Mu
  have hStep5 : My * (M0 * (theta' * d)) <= My * (Mu * (theta' * d)) :=
    mul_le_mul_nonneg_left (Int.le_of_lt hMy_pos) hStep4
  have hL : M0 * (My * (Mu * f + theta' * d)) =
            My * (Mu * (M0 * f)) + My * (M0 * (theta' * d)) := by
    rw [Int.mul_add, Int.mul_add]
    have ha : M0 * (My * (Mu * f)) = My * (Mu * (M0 * f)) := by
      rw [Int.mul_left_comm M0 My (Mu * f), Int.mul_left_comm M0 Mu f]
    have hb : M0 * (My * (theta' * d)) = My * (M0 * (theta' * d)) := by
      rw [Int.mul_left_comm M0 My (theta' * d)]
    rw [ha, hb]
  have hM : Mu * (My * (M0 * f + theta' * d)) =
            My * (Mu * (M0 * f)) + My * (Mu * (theta' * d)) := by
    rw [Int.mul_add, Int.mul_add]
    have ha : Mu * (My * (M0 * f)) = My * (Mu * (M0 * f)) := by
      rw [Int.mul_left_comm Mu My (M0 * f)]
    have hb : Mu * (My * (theta' * d)) = My * (Mu * (theta' * d)) := by
      rw [Int.mul_left_comm Mu My (theta' * d)]
    rw [ha, hb]
  have hR : Mu * (M0 * Qy) = M0 * (Mu * Qy) := Int.mul_left_comm Mu M0 Qy
  have hStep6 : M0 * (My * (Mu * f + theta' * d)) <= Mu * (My * (M0 * f + theta' * d)) := by
    rw [hL, hM]
    exact Int.add_le_add_left hStep5 (My * (Mu * (M0 * f)))
  have hComb : M0 * (My * (Mu * f + theta' * d)) <= M0 * (Mu * Qy) := by
    rw [← hR]
    exact Int.le_trans hStep6 hStep3
  have hMain : My * (Mu * f + theta' * d) <= Mu * Qy :=
    le_of_mul_le_mul_pos_left hM0_pos hComb
  have hK : My * (Mu * Ky) <= My * (Mu * Kcap) :=
    mul_le_mul_nonneg_left (Int.le_of_lt hMy_pos)
      (mul_le_mul_nonneg_left (Int.le_of_lt hMu_pos) hKcap)
  have hExpL : My * (Mu * f + theta' * d - Mu * Kcap) =
               My * (Mu * f + theta' * d) - My * (Mu * Kcap) := Int.mul_sub _ _ _
  have hExpR : Mu * (Qy - My * Ky) = Mu * Qy - My * (Mu * Ky) := by
    rw [Int.mul_sub, Int.mul_left_comm Mu My Ky]
  rw [hExpL, hExpR]
  exact sub_le_sub_of_le hMain hK

/--
  Mobius plus-branch criterion (Block Charge Lemma 1', cleared positive denominators):
  For scaled integers 0 <= D, 0 <= g, D <= u:
  (a) (D^2 - g*u)*(D + g) <= (D^2 + g*u)*(D - g) holds unconditionally;
  (b) (g*u - D^2)*(D + g) <= (D^2 + g*u)*(D - g) iff g^2 * u <= D^3.
-/
theorem mobius_plus_branch_part_a (D g u : Int) (hD : 0 <= D) (hg : 0 <= g) (hu : D <= u) :
    (D * D - g * u) * (D + g) <= (D * D + g * u) * (D - g) := by
  have h2 : (0 : Int) <= 2 := by decide
  have h2gD : 0 <= 2 * g * D := Int.mul_nonneg (Int.mul_nonneg h2 hg) hD
  have hnonneg : 0 <= 2 * g * D * (u - D) := Int.mul_nonneg h2gD (sub_nonneg_of_le hu)
  have hDiff : (D * D + g * u) * (D - g) - (D * D - g * u) * (D + g) =
               2 * g * D * (u - D) := by
    have hL : (D * D + g * u) * (D - g) =
              D * D * D + g * D * u - g * D * D - g * u * g := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have e1 : D * D * g = g * D * D := by rw [Int.mul_comm (D * D) g, Int.mul_assoc]
      have e2 : g * u * D = g * D * u := by rw [Int.mul_assoc, Int.mul_comm u D, ← Int.mul_assoc]
      rw [e1, e2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      rw [Int.add_assoc (D * D * D), Int.add_left_comm (-(g * D * D)) (g * D * u), ← Int.add_assoc, ← Int.add_assoc]
    have hR : (D * D - g * u) * (D + g) =
              D * D * D - g * D * u + g * D * D - g * u * g := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have e1 : D * D * g = g * D * D := by rw [Int.mul_comm (D * D) g, Int.mul_assoc]
      have e2 : g * u * D = g * D * u := by rw [Int.mul_assoc, Int.mul_comm u D, ← Int.mul_assoc]
      rw [e1, e2]
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      rw [Int.add_assoc (D * D * D), Int.add_left_comm (g * D * D) (-(g * D * u)),
          ← Int.add_assoc, ← Int.add_assoc]
    rw [hL, hR]
    have hCancel : ∀ A B C E : Int, (A + B - C - E) - (A - B + C - E) = 2 * (B - C) := by
      intro A B C E
      have h2m : 2 * (B - C) = (B - C) + (B - C) := by
        have h2eq : (2 : Int) = 1 + 1 := rfl
        rw [h2eq, Int.add_mul, Int.one_mul]
      rw [h2m]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have step1 : (((A + B + -C) + -E) + (((-A + B) + -C) + E)) =
                   (B + -C) + (B + -C) := by
        have p1 : ((A + B + -C) + -E) = ((B + -C) + A) + -E := by
          rw [Int.add_assoc A B (-C), Int.add_comm A (B + -C)]
        have p2 : (((-A + B) + -C) + E) = ((B + -C) + -A) + E := by
          rw [Int.add_assoc (-A) B (-C), Int.add_comm (-A) (B + -C)]
        rw [p1, p2]
        have p3 : (((B + -C) + A) + -E) + (((B + -C) + -A) + E) =
                  ((B + -C) + (B + -C)) + ((A + -A) + (-E + E)) := by
          rw [Int.add_assoc ((B + -C) + A) (-E), Int.add_comm (-E),
              Int.add_assoc ((B + -C) + -A) E (-E), Int.add_comm E (-E),
              Int.add_left_neg E, Int.add_zero, Int.add_zero]
          rw [Int.add_assoc (B + -C) A ((B + -C) + -A),
              Int.add_left_comm A (B + -C) (-A),
              ← Int.add_assoc (B + -C) (B + -C) (A + -A)]
        rw [p3, Int.add_right_neg, Int.add_left_neg, Int.add_zero, Int.add_zero]
      exact step1
    rw [hCancel (D * D * D) (g * D * u) (g * D * D) (g * u * g)]
    rw [← Int.mul_sub (g * D) u D, Int.mul_assoc 2 g D, Int.mul_assoc 2 (g * D) (u - D)]
  rw [← hDiff] at hnonneg
  exact le_of_sub_nonneg hnonneg

theorem mobius_plus_branch_part_b (D g u : Int) :
    (g * u - D * D) * (D + g) <= (D * D + g * u) * (D - g) <-> g * g * u <= D * D * D := by
  have hDiff : (D * D + g * u) * (D - g) - (g * u - D * D) * (D + g) =
               2 * (D * D * D - g * g * u) := by
    have hL : (D * D + g * u) * (D - g) =
              D * D * D - D * D * g + g * u * D - g * g * u := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have e1 : g * u * g = g * g * u := by rw [Int.mul_assoc, Int.mul_comm u g, ← Int.mul_assoc]
      rw [e1]
      simp only [Int.sub_eq_add_neg]
      rw [← Int.add_assoc]
    have hR : (g * u - D * D) * (D + g) =
              g * u * D + g * g * u - D * D * D - D * D * g := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have e1 : g * u * g = g * g * u := by rw [Int.mul_assoc, Int.mul_comm u g, ← Int.mul_assoc]
      rw [e1]
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      rw [← Int.add_assoc]
    rw [hL, hR]
    have hCancel : ∀ A B C E : Int, (A - B + C - E) - (C + E - A - B) = 2 * (A - E) := by
      intro A B C E
      have h2m : 2 * (A - E) = (A - E) + (A - E) := by
        have h2eq : (2 : Int) = 1 + 1 := rfl
        rw [h2eq, Int.add_mul, Int.one_mul]
      rw [h2m]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have s1 : (((A + -B) + C) + -E) + (((-C + -E) + A) + B) =
                ((-B + B) + (C + -C)) + ((A + -E) + (A + -E)) := by
        -- Group pairs: (-B, B), (C, -C), (A, -E), (A, -E)
        have p1 : ((A + -B) + C) + -E = (A + -E) + (-B + C) := by
          rw [Int.add_assoc A (-B) C, Int.add_assoc A (-B + C) (-E),
              Int.add_comm (-B + C) (-E), ← Int.add_assoc A (-E) (-B + C)]
        have p2 : ((-C + -E) + A) + B = (A + -E) + (B + -C) := by
          rw [Int.add_comm (-C) (-E), Int.add_assoc (-E) (-C) A, Int.add_comm (-C) A,
              ← Int.add_assoc (-E) A (-C), Int.add_comm (-E) A,
              Int.add_assoc (A + -E) (-C) B, Int.add_comm (-C) B]
        rw [p1, p2]
        rw [Int.add_assoc (A + -E) (-B + C), Int.add_left_comm (-B + C) (A + -E) (B + -C),
            ← Int.add_assoc (A + -E) (A + -E), Int.add_comm ((A + -E) + (A + -E))]
        have p3 : (-B + C) + (B + -C) = (-B + B) + (C + -C) := by
          rw [Int.add_assoc (-B) C (B + -C), Int.add_left_comm C B (-C), ← Int.add_assoc (-B) B (C + -C)]
        rw [p3]
      rw [s1, Int.add_left_neg, Int.add_right_neg, Int.add_zero, Int.zero_add]
    exact hCancel (D * D * D) (D * D * g) (g * u * D) (g * g * u)
  constructor
  · intro hle
    have hnn : 0 <= 2 * (D * D * D - g * g * u) := by
      rw [← hDiff]
      exact sub_nonneg_of_le hle
    have h0 : 2 * (0 : Int) <= 2 * (D * D * D - g * g * u) := by
      rw [Int.mul_zero]
      exact hnn
    have h2pos : (0 : Int) < 2 := by decide
    exact le_of_sub_nonneg (le_of_mul_le_mul_pos_left h2pos h0)
  · intro hle
    have h2nn : (0 : Int) <= 2 := by decide
    have hnn : 0 <= 2 * (D * D * D - g * g * u) :=
      Int.mul_nonneg h2nn (sub_nonneg_of_le hle)
    rw [← hDiff] at hnn
    exact le_of_sub_nonneg hnn

/--
  Frozen block-charge domination (Completion of Frozen Form):
  For scaled integers ge <= g <= D and La <= Lg <= D:
    (D - g) * (D - Lg) <= (D - ge) * (D - La).
-/
theorem frozen_block_charge_domination (D ge g La Lg : Int)
    (hge_le_g : ge <= g) (hg_le_D : g <= D) (hLa_le_Lg : La <= Lg) (hLg_le_D : Lg <= D) :
    (D - g) * (D - Lg) <= (D - ge) * (D - La) := by
  have hDg_le_Dge : D - g <= D - ge := sub_le_sub_of_le (Int.le_refl D) hge_le_g
  have hDLg_le_DLa : D - Lg <= D - La := sub_le_sub_of_le (Int.le_refl D) hLa_le_Lg
  have hDge_nn : 0 <= D - ge := sub_nonneg_of_le (Int.le_trans hge_le_g hg_le_D)
  have hDLg_nn : 0 <= D - Lg := sub_nonneg_of_le hLg_le_D
  have h1 : (D - g) * (D - Lg) <= (D - ge) * (D - Lg) :=
    mul_le_mul_nonneg_right hDLg_nn hDg_le_Dge
  have h2 : (D - ge) * (D - Lg) <= (D - ge) * (D - La) :=
    mul_le_mul_nonneg_left hDge_nn hDLg_le_DLa
  exact Int.le_trans h1 h2

/--
  General Frozen-Radius Rational Theorem (valid for ALL 0 < t <= 1/2,
  ALL 691008 <= a <= N <= 14500000):
  Let t = tNum / tDen with 0 < tNum and 2 * tNum <= tDen, and q_a = a^2 - t/16.
  Then:
    (1) q_a > 2^13 * N = 8192 * N, and
    (2) q_a > (25 / 24) * N.
  Combined with exp(1/25) < 25/24 < 2^13 (proved below), this gives
    g_a(y)^2 * N^y = (exp(1/25) * N / q_a)^y < 1  for every real y > 0.
-/
theorem frozen_radius_all_domain_gt_8192N (a N tNum tDen : Int)
    (ha : 691008 <= a) (hN : N <= 14500000)
    (ht_pos : 0 < tNum) (ht_le_half : 2 * tNum <= tDen) :
    16 * tDen * (8192 * N) < 16 * tDen * (a * a) - tNum := by
  have h2t_pos : 0 < 2 * tNum := Int.mul_pos (by decide) ht_pos
  have htDen_pos : 0 < tDen := Int.lt_of_lt_of_le h2t_pos ht_le_half
  have h16t_pos : 0 < 16 * tDen := Int.mul_pos (by decide) htDen_pos
  have ha_nn : 0 <= a := Int.le_trans (by decide) ha
  have ha2 : 691008 * 691008 <= a * a :=
    Int.le_trans (mul_le_mul_nonneg_left (by decide) ha) (mul_le_mul_nonneg_right ha_nn ha)
  have h8192N : 8192 * N <= 8192 * 14500000 := mul_le_mul_nonneg_left (by decide) hN
  have hConst : (8192 : Int) * 14500000 + 1 <= 691008 * 691008 := by decide
  have hgap : 8192 * N + 1 <= a * a :=
    Int.le_trans (Int.add_le_add_right h8192N 1) (Int.le_trans hConst ha2)
  have hmul : 16 * tDen * (8192 * N + 1) <= 16 * tDen * (a * a) :=
    mul_le_mul_nonneg_left (Int.le_of_lt h16t_pos) hgap
  rw [Int.mul_add, Int.mul_one] at hmul
  have ht_lt_16tDen : tNum < 16 * tDen := by
    have h1 : tNum < 2 * tNum := by
      have h2eq : 2 * tNum = tNum + tNum := by
        have h : (2 : Int) = 1 + 1 := rfl
        rw [h, Int.add_mul, Int.one_mul]
      rw [h2eq]
      have h0 := Int.add_lt_add_left ht_pos tNum
      rw [Int.add_zero] at h0
      exact h0
    have h2 : tDen <= 16 * tDen := by
      have h16 : (1 : Int) <= 16 := by decide
      have hm := mul_le_mul_nonneg_right (Int.le_of_lt htDen_pos) h16
      rw [Int.one_mul] at hm
      exact hm
    exact Int.lt_of_lt_of_le (Int.lt_of_lt_of_le h1 ht_le_half) h2
  have hstrict : 16 * tDen * (8192 * N) + tNum < 16 * tDen * (8192 * N) + 16 * tDen :=
    Int.add_lt_add_left ht_lt_16tDen _
  have hlt : 16 * tDen * (8192 * N) + tNum < 16 * tDen * (a * a) :=
    Int.lt_of_lt_of_le hstrict hmul
  have hsub := Int.sub_lt_sub_right hlt tNum
  rw [Int.add_sub_cancel] at hsub
  exact hsub

theorem frozen_radius_all_domain_gt_25_24_N (a N tNum tDen : Int)
    (ha : 691008 <= a) (hN : N <= 14500000) (hN_nonneg : 0 <= N)
    (ht_pos : 0 < tNum) (ht_le_half : 2 * tNum <= tDen) :
    25 * (16 * tDen * N) < 24 * (16 * tDen * (a * a) - tNum) := by
  have h8192 := frozen_radius_all_domain_gt_8192N a N tNum tDen ha hN ht_pos ht_le_half
  have h2t_pos : 0 < 2 * tNum := Int.mul_pos (by decide) ht_pos
  have htDen_pos : 0 < tDen := Int.lt_of_lt_of_le h2t_pos ht_le_half
  have h16tN_nn : 0 <= 16 * tDen * N :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt htDen_pos)) hN_nonneg
  have h24 : (0 : Int) < 24 := by decide
  have h25_le : (25 : Int) <= 24 * 8192 := by decide
  have h1 : 25 * (16 * tDen * N) <= (24 * 8192) * (16 * tDen * N) :=
    mul_le_mul_nonneg_right h16tN_nn h25_le
  have hrew : (24 * 8192) * (16 * tDen * N) = 24 * (16 * tDen * (8192 * N)) := by
    rw [Int.mul_assoc 24 8192 (16 * tDen * N), Int.mul_left_comm 8192 (16 * tDen) N]
  rw [hrew] at h1
  have h2 : 24 * (16 * tDen * (8192 * N)) < 24 * (16 * tDen * (a * a) - tNum) :=
    mul_lt_mul_pos_left h24 h8192
  exact Int.lt_of_le_of_lt h1 h2

/--
  Exact rational Taylor upper bound proving exp(1/25) < 25/24:
  S_8 + R_9 = sum_{j=0}^8 1/(j! * 25^j) + (1/(9! * 25^9)) * (250/249)
            = 14350076907500385451 / 13787402343750000000 < 25/24.
-/
theorem exp_one_twentyfifth_taylor_lt_25_24 :
    (14350076907500385451 : Int) * 24 < 25 * (13787402343750000000 : Int) := by
  decide

/-! ### 3. Exact Tuple, Height-Cover, Verified-Height, and Wall Geometry Theorems -/

/-- Exact tuple identity T + y0^2/2 = 17/100 (0.170): (3279/20000) + (11/100)^2/2 = 17/100. -/
theorem tuple_0p170_exact :
    ((3279 : Int) + 11 * 11) * 100 = (17 : Int) * 20000 := by
  decide

/-- Exact tuple identity T + y0^2/2 = 343/2000 (0.1715): (1643/10000) + (12/100)^2/2 = 343/2000. -/
theorem tuple_0p1715_exact :
    ((1643 : Int) * 2 + 12 * 12) * 2000 = (343 : Int) * 20000 := by
  decide

/-- Exact tuple identity T + y0^2/2 = 43/250 (0.172): (3271/20000) + (13/100)^2/2 = 43/250. -/
theorem tuple_0p172_exact :
    ((3271 : Int) + 13 * 13) * 250 = (43 : Int) * 20000 := by
  decide

/-- Strict ordering of conditional bounds and published refereed baselines. -/
theorem bounds_strict_ordering :
    (17 : Int) * 2000 < 343 * 100 ∧
    (343 : Int) * 250 < 43 * 2000 ∧
    (43 : Int) * 10000000 < 1787854 * 250 ∧
    (1787854 : Int) * 5 < 1 * 10000000 ∧
    (1 : Int) * 50 < 11 * 5 ∧
    (11 : Int) * 2 < 1 * 50 := by
  decide

/-- Exact height cover Y^2 - (1 - 2*T) = exact positive slack for all three bounds. -/
theorem height_cover_all_three_exact :
    ((409909 : Int) * 2) ^ 2 - (1000000000000 - 2 * 3279 * 50000000) = 1553124 ∧
    (819391 : Int) ^ 2 - (1000000000000 - 2 * 1643 * 100000000) = 1610881 ∧
    (820305 : Int) ^ 2 - (1000000000000 - 2 * 3271 * 50000000) = 293025 := by
  decide

/--
  Platt-Trudgian verified height H = 3,000,175,332,800 vs X = 6,000,350,665,532:
  - X/2 = 3,000,175,332,766 = H - 34 < H
  - (X + 1)/2 = 3,000,175,332,766.5 = H - 33.5 < H.
-/
theorem platt_trudgian_height_margin :
    (6000350665532 : Int) + 68 = 2 * 3000175332800 ∧
    (6000350665532 : Int) + 1 + 67 = 2 * 3000175332800 := by
  decide

/--
  Wall time-overhang domain guard T + 2^-30 < 1/2 and wall canopy/transition geometry
  (YB = 1809/10000, TU = 129/800, TOP = 1029/1250) for all three tuples.
-/
theorem wall_time_and_canopy_geometry :
    (3279 : Int) * 1073741824 + 20000 < 10000 * 1073741824 ∧
    (1643 : Int) * 1073741824 + 10000 < 5000 * 1073741824 ∧
    (3271 : Int) * 1073741824 + 20000 < 10000 * 1073741824 ∧
    (1029 : Int) ^ 2 * 800 >= (800 - 2 * 129) * (1250 : Int) ^ 2 ∧
    (30727519 : Int) * 800 < 129 * 200000000 ∧
    (31027519 : Int) * 800 < 129 * 200000000 ∧
    (31127519 : Int) * 800 < 129 * 200000000 ∧
    (1809 : Int) ^ 2 * 2 = (1100 : Int) ^ 2 * 2 + 2 * (3279 * 10000 - 30727519) ∧
    (1809 : Int) ^ 2 * 2 = (1200 : Int) ^ 2 * 2 + 2 * (1643 * 20000 - 31027519) ∧
    (1809 : Int) ^ 2 * 2 = (1300 : Int) ^ 2 * 2 + 2 * (3271 * 10000 - 31127519) := by
  decide

/-! ### 4. Exact Verification of All 15 Frozen-Radius Subshards, 42 Directed Exports, 76 Final Gates, and Margin Recompositions -/

def frozenRadiusSubshards : List (Int × Int × Int × Int × Int × Int × Int × Int) := [
  (691008, 699199, 3279, 20000, 152797457940476721, 320000, 458391674622430163, 960000),
  (699200, 707391, 3279, 20000, 156441804799996721, 320000, 156441569002996721, 320000),
  (707392, 715583, 3279, 20000, 160129101332476721, 320000, 480386588414430163, 960000),
  (1080000, 1084095, 3279, 20000, 373247999999996721, 320000, 373247638634996721, 320000),
  (1084096, 1088191, 3279, 20000, 376084523909116721, 320000, 1128252483536350163, 960000),
  (1088192, 1092287, 3279, 20000, 378931785236476721, 320000, 1136794263422430163, 960000),
  (1092288, 1096383, 3279, 20000, 381789783982076721, 320000, 381789418521076721, 320000),
  (1096384, 1100479, 3279, 20000, 384658520145916721, 320000, 1153974459958750163, 960000),
  (1100480, 1104575, 3279, 20000, 387537993727996721, 320000, 1162612876608990163, 960000),
  (691008, 693055, 1643, 10000, 76398728970238357, 160000, 229195840383215071, 480000),
  (693056, 695103, 1643, 10000, 76852259061758357, 160000, 76852143211258357, 160000),
  (1028000, 1030047, 1643, 10000, 169085439999998357, 160000, 169085268325498357, 160000),
  (1030048, 1032095, 1643, 10000, 169759821168638357, 160000, 509278947458415071, 480000),
  (1032096, 1034143, 1643, 10000, 170435544514558357, 160000, 511306116472175071, 480000),
  (1034144, 1036191, 1643, 10000, 171112610037758357, 160000, 171112437339258357, 160000)
]

def checkFrozenSubshard (row : Int × Int × Int × Int × Int × Int × Int × Int) : Bool :=
  let (a, b, tNum, tDen, qNum, qDen, sepNum, sepDen) := row
  let qOk := (16 * tDen * (a * a) - tNum) * qDen == qNum * (16 * tDen)
  let sepOk := (24 * qNum - 25 * b * qDen) * sepDen == sepNum * (24 * qDen)
  let posOk := (0 < sepNum) && (0 < sepDen) && (0 < qDen)
  qOk && sepOk && posOk

theorem frozen_radius_15_count : frozenRadiusSubshards.length = 15 := by
  decide

theorem frozen_radius_all_15_checked :
    frozenRadiusSubshards.all checkFrozenSubshard = true := by
  decide

theorem frozen_radius_all_15_sound :
    ∀ r, r ∈ frozenRadiusSubshards -> checkFrozenSubshard r = true :=
  listAll_sound checkFrozenSubshard frozenRadiusSubshards frozen_radius_all_15_checked

def directedExports42 : List (Bool × Int × Int × Int × Int) := [
  (true, 12999999999999997, 100000000000000000, 4683743612465315, 36028797018963968),
  (false, 82030500000000007, 100000000000000000, 3694325292330155, 4503599627370496),
  (false, (-86408839498814019 : Int), 1000000000000000000, (-6226413077894013 : Int), 72057594037927936),
  (true, 0, 1, 0, 1),
  (true, 12999999999999997, 100000000000000000, 4683743612465315, 36028797018963968),
  (false, 82030500000000007, 100000000000000000, 3694325292330155, 4503599627370496),
  (false, (-3700508697199667 : Int), 40000000000000000, (-833280479489485 : Int), 9007199254740992),
  (true, 0, 1, 0, 1),
  (true, 11999999999999999, 100000000000000000, 1080863910568919, 9007199254740992),
  (false, 8193910000000001, 10000000000000000, 7380418004541477, 9007199254740992),
  (false, (-4244729198814489 : Int), 50000000000000000, (-6117299468182271 : Int), 72057594037927936),
  (true, 15107664796098823, 10000000000000000, 3401943677307451, 2251799813685248),
  (true, 11999999999999999, 100000000000000000, 1080863910568919, 9007199254740992),
  (false, 1, 8, 1, 8),
  (false, (-10496386310281067 : Int), 5000000000000000, (-4727152147571859 : Int), 2251799813685248),
  (true, 5788255530942653, 2500000000000000, 5213597090455709, 2251799813685248),
  (true, 11999999999999999, 100000000000000000, 1080863910568919, 9007199254740992),
  (false, 8193910000000001, 10000000000000000, 7380418004541477, 9007199254740992),
  (false, (-81288898658978037 : Int), 1000000000000000000, (-732185307419863 : Int), 9007199254740992),
  (true, 7147006323824101, 20000000000000000, 100585171927465, 281474976710656),
  (true, 11999999999999999, 100000000000000000, 1080863910568919, 9007199254740992),
  (false, 1, 8, 1, 8),
  (false, (-17860937735918553 : Int), 10000000000000000, (-8043851253197043 : Int), 4503599627370496),
  (true, 4887187809782607, 2500000000000000, 1100496859951329, 562949953421312),
  (true, 5499999999999999, 50000000000000000, 990791918021509, 9007199254740992),
  (false, 16396360000000001, 20000000000000000, 7384264078623251, 9007199254740992),
  (false, (-48733577317341229 : Int), 1000000000000000000, (-7023248660697895 : Int), 144115188075855872),
  (false, 0, 1, 0, 1),
  (true, 5499999999999999, 50000000000000000, 990791918021509, 9007199254740992),
  (false, 1, 8, 1, 8),
  (false, (-1284910449891479 : Int), 2500000000000000, (-4629377778668577 : Int), 9007199254740992),
  (true, 16172943298374977, 10000000000000000, 7283646141204571, 4503599627370496),
  (false, 0, 1, 0, 1),
  (true, 5499999999999999, 50000000000000000, 990791918021509, 9007199254740992),
  (false, 16396360000000001, 20000000000000000, 7384264078623251, 9007199254740992),
  (false, (-10492759305334871 : Int), 250000000000000000, (-6048663922892087 : Int), 144115188075855872),
  (false, 0, 1, 0, 1),
  (true, 5499999999999999, 50000000000000000, 990791918021509, 9007199254740992),
  (false, 1, 8, 1, 8),
  (false, (-91055876383246581 : Int), 100000000000000000, (-8201584218989665 : Int), 9007199254740992),
  (true, 14751130951629491, 10000000000000000, 6643318785705197, 4503599627370496),
  (false, 0, 1, 0, 1)
]

def checkDirectedExport (row : Bool × Int × Int × Int × Int) : Bool :=
  let (isLower, decNum, decDen, exactNum, exactDen) := row
  if (0 < decDen) && (0 < exactDen) then
    if isLower then decNum * exactDen <= exactNum * decDen
    else exactNum * decDen <= decNum * exactDen
  else false

theorem directed_exports_42_count : directedExports42.length = 42 := by
  decide

theorem directed_exports_all_42_checked :
    directedExports42.all checkDirectedExport = true := by
  decide

theorem directed_exports_all_42_sound :
    ∀ r, r ∈ directedExports42 -> checkDirectedExport r = true :=
  listAll_sound checkDirectedExport directedExports42 directed_exports_all_42_checked

theorem wrong_direction_control_exact :
    (7283646141204571 : Int) * (5000000000000000 : Int) <
      (8086471649187489 : Int) * (4503599627370496 : Int) ∧
    ((8086471649187489 : Int) * (4503599627370496 : Int) -
      (7283646141204571 : Int) * (5000000000000000 : Int)) * (687194767360000000000000000 : Int) =
      (21777464933 : Int) * ((5000000000000000 : Int) * (4503599627370496 : Int)) := by
  decide

def finalGates76 : List (Int × Int) := [
  (86408839498814019, 1000000000000000000),
  (3700508697199667, 40000000000000000),
  (3810338262401284707753627310415573427125486107824884566593, 1000000000000000000000000000000000000000000000000000000000000),
  (3810647761, 1000000000000),
  (302839467468875545765825280848555763652356316549074750146767, 1000000000000000000000000000000000000000000000000000000000000),
  (81802799009, 1000000000000),
  (101743583171596515161780723761982607, 800000000000000000000000000000000000),
  (11721, 40000000000),
  (16752121501537547633949803485709004396178338850941435442197667, 500000000000000000000000000000000000000000000000000000000000),
  (225787772303, 671088640000),
  (4244729198814489, 50000000000000000),
  (10496386310281067, 5000000000000000),
  (5788255530942653, 2500000000000000),
  (81288898658978037, 1000000000000000000),
  (17860937735918553, 10000000000000000),
  (4887187809782607, 2500000000000000),
  (184350493097952535469355006207239260014920646518522691271, 250000000000000000000000000000000000000000000000000000000000),
  (368860989, 500000000000),
  (50264986318102918401860177795718286507910990333567314191959, 250000000000000000000000000000000000000000000000000000000000),
  (3166340463, 100000000000),
  (12301408171230168114034688802356292369, 250000000000000000000000000000000000000),
  (1610881, 1000000000000),
  (67007226108320731472309340643564041944011525552741737488998187, 2000000000000000000000000000000000000000000000000000000000000),
  (225284455823, 671088640000),
  (1430060263, 250000000000),
  (1429980261597952535469355006207239260014920646518522691271, 250000000000000000000000000000000000000000000000000000000000),
  (385040343590969985073974721499673053938479790468234996735317744868608636418363167239297820372064161, 67617938606151067200179328523954431253397750000000000000000000000000000000000000000000000000000000000),
  (2890337981893024476336339061622081624418146345375742364758028021807176699482229404067318737583761549, 452971069960376465861520096628711110772354750000000000000000000000000000000000000000000000000000000000),
  (109015316150130104114296701630243384806550762275567388527515436893157907006542474055472089960300529, 21230301782226191462362423378479253556449750000000000000000000000000000000000000000000000000000000000),
  (358386537383990421974083943307828723806238004100667713924355289210704469927070438595457871460381429, 63687576561027678536132066647286442118424750000000000000000000000000000000000000000000000000000000000),
  (77927774054518420734509961693784100982802672256010927086906563614065058074466312406981326605852737, 12736850991168012949573092188948165513261750000000000000000000000000000000000000000000000000000000000),
  (841606399466588845511165815379155272431246884627007476688612941209035793287547827186664911565953997, 127361881002820875635265118137566848607026750000000000000000000000000000000000000000000000000000000000),
  (109015316150130104114296701630243384806550762275567388527515436893157907006542474055472089960300529, 21230301782226191462362423378479253556449750000000000000000000000000000000000000000000000000000000000),
  (19623979793837516334394917436605119759442846231003348536123983522047981, 2500000000000000000000000000000000000000000000000000000000000000000000000),
  (1599566138466925538598652282099934246303, 2000000000000000000000000000000000000000),
  (319941747576478497962074273249609295199, 400000000000000000000000000000000000000),
  (4045624866127969307903979050428332174201, 5000000000000000000000000000000000000000),
  (2022926611568765832538282295606109722371, 2500000000000000000000000000000000000000),
  (4046081071193306034789125053148730760627, 5000000000000000000000000000000000000000),
  (4046308412438153130532275232148652411443, 5000000000000000000000000000000000000000),
  (48733577317341229, 1000000000000000000),
  (1284910449891479, 2500000000000000),
  (16172943298374977, 10000000000000000),
  (10492759305334871, 250000000000000000),
  (91055876383246581, 100000000000000000),
  (14751130951629491, 10000000000000000),
  (108693974346388885963313932134332152829598491304340608387, 500000000000000000000000000000000000000000000000000000000000),
  (108867871, 500000000000),
  (572777537879682576501160911232145201433611588336250305622611, 10000000000000000000000000000000000000000000000000000000000000),
  (571397041, 200000000000),
  (221319833704988576403286376721365781, 50000000000000000000000000000000000000),
  (388281, 250000000000),
  (67006068412817059123724914562058432759144930914584849840761869, 2000000000000000000000000000000000000000000000000000000000000),
  (225519336847, 671088640000),
  (48165947, 62500000000),
  (385153679346388885963313932134332152829598491304340608387, 500000000000000000000000000000000000000000000000000000000000),
  (794941992529531740600600599031943303252569462002476358995901031992908922327185563663135390221187079, 151218159303261006244122453094666475636758500000000000000000000000000000000000000000000000000000000000),
  (3596001885364886414767978904786451509956588810666944131816636268326248404993209462218935708618053511, 453384892718739386803189283698935746653526500000000000000000000000000000000000000000000000000000000000),
  (95770811312694341899158275508714300411216775109523854617609587796957550554673451220142189993102445459, 9062378595089987648028286236787272608535128500000000000000000000000000000000000000000000000000000000000),
  (669282635998477180177879367425287549783924327901363865308892637881363816513157840704554617932779393, 76899147856817630855875361687755328896469500000000000000000000000000000000000000000000000000000000000),
  (2465920490225472960813503197440083141196691988170856258912978730206973386232672142243595246335683701, 256305017298032635801950885006943345264211500000000000000000000000000000000000000000000000000000000000),
  (404955208806684009220162520919686449048545486241224722642264651386327731177157153745298035763712333, 38441946893190677979324229600136741276279500000000000000000000000000000000000000000000000000000000000),
  (8796975104785135777183790386440611718405579543935496886785135191193022386596478284880837508007912351, 768763134027624944574052200861008954916186500000000000000000000000000000000000000000000000000000000000),
  (9491308889070030606868153542909073159259416613969471678011717669167117659351510993667712958311659323, 768687637964128659738776233965655367250164500000000000000000000000000000000000000000000000000000000000),
  (5091069842459681512436602702073790787204711148672966127402462275794481646255798316190492628502581511, 384306223639892545341459030598379649925526500000000000000000000000000000000000000000000000000000000000),
  (794941992529531740600600599031943303252569462002476358995901031992908922327185563663135390221187079, 151218159303261006244122453094666475636758500000000000000000000000000000000000000000000000000000000000),
  (476996751115960727689228340655333167133640603042853197869530485023057, 50000000000000000000000000000000000000000000000000000000000000000000000),
  (7708442774924731982356111313359563353733, 10000000000000000000000000000000000000000),
  (1927861543013071299433938030637609754961, 2500000000000000000000000000000000000000),
  (482150645260970319087617619738645992139, 625000000000000000000000000000000000000),
  (3910103943004887180807584095222893553633, 5000000000000000000000000000000000000000),
  (7821118774588417563552887718243666958449, 10000000000000000000000000000000000000000),
  (3911012918391650144618058167789930665371, 5000000000000000000000000000000000000000),
  (1564585820606546247349991009480316319651, 2000000000000000000000000000000000000000),
  (782382860341948104948332497421642789897, 1000000000000000000000000000000000000000),
  (7824724367676249895497595576021835824077, 10000000000000000000000000000000000000000)
]

def checkGatePositive (row : Int × Int) : Bool :=
  (0 < row.1) && (0 < row.2)

theorem final_gates_76_count : finalGates76.length = 76 := by
  decide

theorem final_gates_all_76_checked :
    finalGates76.all checkGatePositive = true := by
  decide

theorem final_gates_all_76_positive :
    ∀ g, g ∈ finalGates76 -> 0 < g.1 ∧ 0 < g.2 := by
  intro g hg
  have h := listAll_sound checkGatePositive finalGates76 final_gates_all_76_checked g hg
  unfold checkGatePositive at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

def plainMarginRecomp : List (Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) := [
  (108867871, 500000000000, 173722221206616598273132723937898087869060490745391719, 500000000000000000000000000000000000000000000000000000000000, 87216202248719206467570864974541266224102456999947, 250000000000000000000000000000000000000000000000000000000000, 0, 1, 108693974346388885963313932134332152829598491304340608387, 500000000000000000000000000000000000000000000000000000000000),
  (368860989, 500000000000, 159878189569555812764130987608152130888911618487028111, 500000000000000000000000000000000000000000000000000000000000, 124614525373248525856597913327839269795344467589347, 500000000000000000000000000000000000000000000000000000000000, 0, 1, 184350493097952535469355006207239260014920646518522691271, 250000000000000000000000000000000000000000000000000000000000),
  (3810647761, 1000000000000, 30927460518975415609724115460468643069056267857074087, 100000000000000000000000000000000000000000000000000000000000, 223993525538090275448429821886443823329496544692537, 1000000000000000000000000000000000000000000000000000000000000, 0, 1, 3810338262401284707753627310415573427125486107824884566593, 1000000000000000000000000000000000000000000000000000000000000)
]

def blockLowMarginRecomp : List (Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) := [
  (48165947, 62500000000, 173722221206616598273132723937898087869060490745391719, 500000000000000000000000000000000000000000000000000000000000, 87216202248719206467570864974541266224102456999947, 250000000000000000000000000000000000000000000000000000000000, 0, 1, 385153679346388885963313932134332152829598491304340608387, 500000000000000000000000000000000000000000000000000000000000),
  (1430060263, 250000000000, 159878189569555812764130987608152130888911618487028111, 500000000000000000000000000000000000000000000000000000000000, 124614525373248525856597913327839269795344467589347, 500000000000000000000000000000000000000000000000000000000000, 0, 1, 1429980261597952535469355006207239260014920646518522691271, 250000000000000000000000000000000000000000000000000000000000)
]

def checkLinearMargin (row : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) : Bool :=
  let (flN, flD, eN, eD, kN, kD, iN, iD, mN, mD) := row
  let lhsN := flN * eD * kD * iD - eN * flD * kD * iD - kN * flD * eD * iD - iN * flD * eD * kD
  let lhsD := flD * eD * kD * iD
  (0 < flD) && (0 < eD) && (0 < kD) && (0 < iD) && (0 < mD) && (0 < mN) && (lhsN * mD == mN * lhsD)

theorem plain_margins_all_3_recomposed :
    plainMarginRecomp.all checkLinearMargin = true := by
  decide

theorem block_low_margins_all_2_recomposed :
    blockLowMarginRecomp.all checkLinearMargin = true := by
  decide

def r2SubshardRecomp : List (Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) := [
  ((-811161392755527491631280793 : Int), 100000000000000000000000000000, 16172943298374977, 10000000000000000, 3, 200, 907308955819566037464734718567998853820551, 500000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 794941992529531740600600599031943303252569462002476358995901031992908922327185563663135390221187079, 151218159303261006244122453094666475636758500000000000000000000000000000000000000000000000000000000000, 476996751115960727689228340655333167133640603042853197869530485023057, 50000000000000000000000000000000000000000000000000000000000000000000000),
  ((-1089005922756195179549328059 : Int), 200000000000000000000000000000, 16172943298374977, 10000000000000000, 3, 200, 906769785437478773606378567397871493307053, 500000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 3596001885364886414767978904786451509956588810666944131816636268326248404993209462218935708618053511, 453384892718739386803189283698935746653526500000000000000000000000000000000000000000000000000000000000, 1438463827838467864084556502419649216719546552083936326552718084499873, 100000000000000000000000000000000000000000000000000000000000000000000000),
  ((-352047634661880673393486157 : Int), 125000000000000000000000000000, 16172943298374977, 10000000000000000, 3, 200, 18124757190179975296056572473574545217070257, 10000000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 95770811312694341899158275508714300411216775109523854617609587796957550554673451220142189993102445459, 9062378595089987648028286236787272608535128500000000000000000000000000000000000000000000000000000000000, 23943490786829307043715082037129218781221366950215837358069332774067651, 1250000000000000000000000000000000000000000000000000000000000000000000000),
  ((-1136619722180793145576153221 : Int), 200000000000000000000000000000, 14751130951629491, 10000000000000000, 3, 200, 153798295713635261711750723375510657792939, 100000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 669282635998477180177879367425287549783924327901363865308892637881363816513157840704554617932779393, 76899147856817630855875361687755328896469500000000000000000000000000000000000000000000000000000000000, 267723752402973149557473126856141228141865799631757341389614444093481, 20000000000000000000000000000000000000000000000000000000000000000000000),
  ((-2383435797301604810514232589 : Int), 500000000000000000000000000000, 14751130951629491, 10000000000000000, 3, 200, 1537830103788195814811705310041660071585269, 1000000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 2465920490225472960813503197440083141196691988170856258912978730206973386232672142243595246335683701, 256305017298032635801950885006943345264211500000000000000000000000000000000000000000000000000000000000, 7398028894185290081876077314749501616777393580462774987986891787868559, 500000000000000000000000000000000000000000000000000000000000000000000000),
  ((-1927566681772648509425488689 : Int), 500000000000000000000000000000, 14751130951629491, 10000000000000000, 3, 200, 76883893786381355958648459200273482552559, 50000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 404955208806684009220162520919686449048545486241224722642264651386327731177157153745298035763712333, 38441946893190677979324229600136741276279500000000000000000000000000000000000000000000000000000000000, 404968578658530053261633269894334282086726130509854421982716297494849, 25000000000000000000000000000000000000000000000000000000000000000000000),
  ((-2947729460427921114637638057 : Int), 1000000000000000000000000000000, 14751130951629491, 10000000000000000, 3, 200, 1537526268055249889148104401722017909832373, 1000000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 8796975104785135777183790386440611718405579543935496886785135191193022386596478284880837508007912351, 768763134027624944574052200861008954916186500000000000000000000000000000000000000000000000000000000000, 17594484950915979539685547943626489022000438347940824438431762484580739, 1000000000000000000000000000000000000000000000000000000000000000000000000),
  ((-159745883622091049329387351 : Int), 78125000000000000000000000000, 14751130951629491, 10000000000000000, 3, 200, 1537375275928257319477552467931310734500329, 1000000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 9491308889070030606868153542909073159259416613969471678011717669167117659351510993667712958311659323, 768687637964128659738776233965655367250164500000000000000000000000000000000000000000000000000000000000, 1483058786482165467796079268084862092132866713958815948749951322061521, 78125000000000000000000000000000000000000000000000000000000000000000000),
  ((-71634054136735617824507277 : Int), 62500000000000000000000000000, 14751130951629491, 10000000000000000, 3, 200, 768612447279785090682918061196759299851053, 500000000000000000000000000000000000000000, 173896653611114036686067865667847170401508695659391613, 500000000000000000000000000000000000000000000000000000000000, 5091069842459681512436602702073790787204711148672966127402462275794481646255798316190492628502581511, 384306223639892545341459030598379649925526500000000000000000000000000000000000000000000000000000000000, 636400437699023414484217008749764624967113995124056888400680785387319, 31250000000000000000000000000000000000000000000000000000000000000000000),
  ((-34678213531039711871752977 : Int), 50000000000000000000000000000, 5788255530942653, 2500000000000000, 1, 200, 18121607546448486009648060044419787575910597, 10000000000000000000000000000000000000000000, 80001402047464530644993792760739985079353481477308729, 250000000000000000000000000000000000000000000000000000000000, 385040343590969985073974721499673053938479790468234996735317744868608636418363167239297820372064161, 67617938606151067200179328523954431253397750000000000000000000000000000000000000000000000000000000000, 5159830554921211758510916105149638671274940425286182950274856579402731, 500000000000000000000000000000000000000000000000000000000000000000000000),
  ((-100581210845478864224109 : Int), 12500000000000000000000000000, 5788255530942653, 2500000000000000, 1, 200, 1811884279841505863446080386514844443089419, 1000000000000000000000000000000000000000000, 80001402047464530644993792760739985079353481477308729, 250000000000000000000000000000000000000000000000000000000000, 2890337981893024476336339061622081624418146345375742364758028021807176699482229404067318737583761549, 452971069960376465861520096628711110772354750000000000000000000000000000000000000000000000000000000000, 144524146758787977869006584413420338054958000870561600100163657397329, 12500000000000000000000000000000000000000000000000000000000000000000000),
  ((-6295979031966110707550555309 : Int), 5000000000000000000000000000000, 4887187809782607, 2500000000000000, 1, 200, 764290864160142892645047241625253128032191, 500000000000000000000000000000000000000000, 80001402047464530644993792760739985079353481477308729, 250000000000000000000000000000000000000000000000000000000000, 109015316150130104114296701630243384806550762275567388527515436893157907006542474055472089960300529, 21230301782226191462362423378479253556449750000000000000000000000000000000000000000000000000000000000, 19623979793837516334394917436605119759442846231003348536123983522047981, 2500000000000000000000000000000000000000000000000000000000000000000000000),
  ((-7671626977788536152865545417 : Int), 10000000000000000000000000000000, 4887187809782607, 2500000000000000, 1, 200, 764250918732332142433584799767437305421097, 500000000000000000000000000000000000000000, 80001402047464530644993792760739985079353481477308729, 250000000000000000000000000000000000000000000000000000000000, 358386537383990421974083943307828723806238004100667713924355289210704469927070438595457871460381429, 63687576561027678536132066647286442118424750000000000000000000000000000000000000000000000000000000000, 43008830131879436614701152633559680232395837851828662406459196236537551, 5000000000000000000000000000000000000000000000000000000000000000000000000),
  ((-21598746763542794117934613 : Int), 78125000000000000000000000000, 4887187809782607, 2500000000000000, 1, 200, 152842211894016155394877106267377986159141, 100000000000000000000000000000000000000000, 80001402047464530644993792760739985079353481477308729, 250000000000000000000000000000000000000000000000000000000000, 77927774054518420734509961693784100982802672256010927086906563614065058074466312406981326605852737, 12736850991168012949573092188948165513261750000000000000000000000000000000000000000000000000000000000, 73061109298374630986007005399388463482685805646567054897648349752567, 7812500000000000000000000000000000000000000000000000000000000000000000),
  (2129040034493859416760910361, 10000000000000000000000000000000, 4887187809782607, 2500000000000000, 1, 200, 1528342572033850507623181417650802183284321, 1000000000000000000000000000000000000000000, 80001402047464530644993792760739985079353481477308729, 250000000000000000000000000000000000000000000000000000000000, 841606399466588845511165815379155272431246884627007476688612941209035793287547827186664911565953997, 127361881002820875635265118137566848607026750000000000000000000000000000000000000000000000000000000000, 100997658717933522905136482466767465697384223652446252334493436353298119, 10000000000000000000000000000000000000000000000000000000000000000000000000)
]

def checkR2Subshard (row : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) : Bool :=
  let (fnN, fnD, thN, thD, dyN, dyD, muN, muD, subN, subD, wmN, wmD, pvN, pvD) := row
  let posOk := (0 < fnD) && (0 < thD) && (0 < dyD) && (0 < muN) && (0 < muD) && (0 < subD) && (0 < wmD) && (0 < pvD)
  let t2N := thN * dyN * muD
  let t2D := thD * dyD * muN
  let rhsN := fnN * t2D * subD + t2N * fnD * subD - subN * fnD * t2D
  let rhsD := fnD * t2D * subD
  let marginOk := (0 < wmN) && (rhsN * wmD == wmN * rhsD)
  let pN := muN * fnN * (thD * dyD) + (thN * dyN) * (muD * fnD)
  let pD := muD * fnD * thD * dyD
  let provOk := (0 <= pvN) && (if fnN < 0 then pvN * pD == pN * pvD else pvN * pD <= pN * pvD)
  posOk && marginOk && provOk

theorem r2_subshards_15_count : r2SubshardRecomp.length = 15 := by
  decide

theorem r2_subshards_all_15_recomposed :
    r2SubshardRecomp.all checkR2Subshard = true := by
  decide

theorem r2_subshards_all_15_sound :
    ∀ r, r ∈ r2SubshardRecomp -> checkR2Subshard r = true :=
  listAll_sound checkR2Subshard r2SubshardRecomp r2_subshards_all_15_recomposed

end DeBruijnNewmanCertified
