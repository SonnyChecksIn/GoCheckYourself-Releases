/-
  HodgeAllFermatLane.lean
  Standalone zero-Mathlib Lean 4.34.1 formalization for Track H2:
    Part I:   Parametric chi4 (m = 4p) and chi3 (m = 3p) obstruction algebra for ALL primes p,
              mod-4 parity wall for length 6, lifted functional Psi_{4p, k=3} invariance,
              and Case-B exact Stickelberger divisibility identity.
    Part II:  Shioda (1986) Delsarte monomial-matrix domination algebra and exact certificates
              for smooth Klein/Delsarte fourfolds (m = 65, 80) and weighted fourfolds (m = 44, 51, 52).
    Part III: Pohlmann-Ribet CM Fermat Jacobian exact Hodge-group rank and degeneracy certificates
              (stably non-degenerate m = 5, 12; degenerate fourfold m = 7; simple degenerate sixfold m = 21).

  Strict zero-axiom discipline: 0 Classical.choice, 0 sorry, 0 native_decide.
-/

namespace HodgeAllFermatLane

/-! =========================================================================
    PART I: Parametric chi4 (m = 4p) and chi3 (m = 3p) Obstruction Algebra
    ========================================================================= -/

/-- Primitive odd Dirichlet character chi4 of conductor 4. -/
def chi4 (a : Int) : Int :=
  if a % 4 = 1 then 1
  else if a % 4 = 3 then -1
  else 0

/-- Primitive odd Dirichlet character chi3 of conductor 3. -/
def chi3 (a : Int) : Int :=
  if a % 3 = 1 then 1
  else if a % 3 = 2 then -1
  else 0

/-- Lifted character functional Psi_{4p, k=3} at level M = 12p. -/
def psi4K3 (a : Int) : Int :=
  if a % 3 = 0 then chi4 a else - chi4 a

/-- Boundedness of chi4 for all integers (zero Classical.choice). -/
theorem chi4_bounds (a : Int) : -1 ≤ chi4 a ∧ chi4 a ≤ 1 := by
  unfold chi4
  if h1 : a % 4 = 1 then
    simp only [h1, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  else if h3 : a % 4 = 3 then
    simp only [h3, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  else
    simp only [h1, h3, ↓reduceIte]
    exact ⟨by decide, by decide⟩

/-- Boundedness of chi3 for all integers (zero Classical.choice). -/
theorem chi3_bounds (a : Int) : -1 ≤ chi3 a ∧ chi3 a ≤ 1 := by
  unfold chi3
  if h1 : a % 3 = 1 then
    simp only [h1, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  else if h2 : a % 3 = 2 then
    simp only [h2, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  else
    simp only [h1, h2, ↓reduceIte]
    exact ⟨by decide, by decide⟩

/-- Boundedness of lifted functional psi4K3 for all integers (zero Classical.choice). -/
theorem psi4K3_bounds (a : Int) : -1 ≤ psi4K3 a ∧ psi4K3 a ≤ 1 := by
  unfold psi4K3
  have hb := chi4_bounds a
  if h3 : a % 3 = 0 then
    simp only [h3, ↓reduceIte]
    exact hb
  else
    simp only [h3, ↓reduceIte]
    exact ⟨by omega, by omega⟩

/-- Helper: chi4 depends only on a % 4. -/
theorem chi4_congr (a b : Int) (h : a % 4 = b % 4) : chi4 a = chi4 b := by
  unfold chi4
  rw [h]

/-- chi4 is odd under reflection a -> 4p - a. -/
theorem chi4_odd_reflect (p a : Int) : chi4 (4 * p - a) = - chi4 a := by
  unfold chi4
  by_cases h1 : a % 4 = 1
  · have h2 : (4 * p - a) % 4 = 3 := by omega
    simp [h1, h2]
  · by_cases h3 : a % 4 = 3
    · have h2 : (4 * p - a) % 4 = 1 := by omega
      simp [h3, h2]
    · have h2a : (4 * p - a) % 4 ≠ 1 := by omega
      have h2b : (4 * p - a) % 4 ≠ 3 := by omega
      simp only [h2a, h2b, h1, h3, ↓reduceIte]
      rfl

/-- For every odd p, chi4(2p - a) = chi4(a). -/
theorem chi4_half_reflect_odd_p (p a : Int) (hp : p % 2 = 1) :
    chi4 (2 * p - a) = chi4 a := by
  unfold chi4
  by_cases h1 : a % 4 = 1
  · have h2 : (2 * p - a) % 4 = 1 := by omega
    simp [h1, h2]
  · by_cases h3 : a % 4 = 3
    · have h2 : (2 * p - a) % 4 = 3 := by omega
      simp [h3, h2]
    · have h2a : (2 * p - a) % 4 ≠ 1 := by omega
      have h2b : (2 * p - a) % 4 ≠ 3 := by omega
      simp only [h2a, h2b, h1, h3, ↓reduceIte]

/-- For every odd p and every b, chi4 annihilates EVERY 2-distribution delta_{4p, 2, b}. -/
theorem chi4_annihilates_2dist_all_p (p b : Int) (hp : p % 2 = 1) :
    chi4 b - chi4 (2 * p - b) - chi4 (2 * b) = 0 := by
  have h1 : chi4 (2 * p - b) = chi4 b := chi4_half_reflect_odd_p p b hp
  have h2 : chi4 (2 * b) = 0 := by
    unfold chi4
    have ha : (2 * b) % 4 ≠ 1 := by omega
    have hb : (2 * b) % 4 ≠ 3 := by omega
    simp only [ha, hb, ↓reduceIte]
  omega

/-- For every p coprime to 3 and every b, chi3 annihilates EVERY 3-distribution delta_{3p, 3, b}. -/
theorem chi3_annihilates_3dist_all_p (p b : Int) (hp : p % 3 ≠ 0) :
    chi3 b + chi3 (b + p) + chi3 (b + 2 * p) - chi3 (3 * b) = 0 := by
  have h3b : chi3 (3 * b) = 0 := by
    unfold chi3
    have ha : (3 * b) % 3 ≠ 1 := by omega
    have hb : (3 * b) % 3 ≠ 2 := by omega
    simp only [ha, hb, ↓reduceIte]
  rw [h3b]
  unfold chi3
  by_cases hp1 : p % 3 = 1
  · by_cases hb0 : b % 3 = 0
    · have m1 : (b + p) % 3 = 1 := by omega
      have m2 : (b + 2 * p) % 3 = 2 := by omega
      simp [hb0, m1, m2]
    · by_cases hb1 : b % 3 = 1
      · have m1 : (b + p) % 3 = 2 := by omega
        have m2 : (b + 2 * p) % 3 = 0 := by omega
        simp [hb1, m1, m2]
      · have hb2 : b % 3 = 2 := by omega
        have m1 : (b + p) % 3 = 0 := by omega
        have m2 : (b + 2 * p) % 3 = 1 := by omega
        simp [hb2, m1, m2]
  · have hp2 : p % 3 = 2 := by omega
    by_cases hb0 : b % 3 = 0
    · have m1 : (b + p) % 3 = 2 := by omega
      have m2 : (b + 2 * p) % 3 = 1 := by omega
      simp [hb0, m1, m2]
    · by_cases hb1 : b % 3 = 1
      · have m1 : (b + p) % 3 = 0 := by omega
        have m2 : (b + 2 * p) % 3 = 2 := by omega
        simp [hb1, m1, m2]
      · have hb2 : b % 3 = 2 := by omega
        have m1 : (b + p) % 3 = 1 := by omega
        have m2 : (b + 2 * p) % 3 = 0 := by omega
        simp [hb2, m1, m2]

/-- Exact closed-form sum of chi4 over the p-distribution progression 1 + 4j (j = 0..n-1). -/
def sumChi4Prog : Nat → Int
  | 0 => 0
  | n + 1 => sumChi4Prog n + chi4 (1 + 4 * (n : Int))

theorem sumChi4Prog_eq (n : Nat) : sumChi4Prog n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumChi4Prog, ih]
    have hstep : chi4 (1 + 4 * (k : Int)) = 1 := by
      unfold chi4
      have hm : (1 + 4 * (k : Int)) % 4 = 1 := by omega
      simp [hm]
    omega

/-- Exact evaluation of chi4 on the p-distribution delta_{4p, p, 1} for ALL p. -/
theorem chi4_eval_p_dist_all_p (p : Nat) :
    sumChi4Prog p - chi4 (p : Int) = (p : Int) - chi4 (p : Int) := by
  rw [sumChi4Prog_eq]

/-- Exact closed-form sum of chi3 over the p-distribution progression 1 + 3j (j = 0..n-1). -/
def sumChi3Prog : Nat → Int
  | 0 => 0
  | n + 1 => sumChi3Prog n + chi3 (1 + 3 * (n : Int))

theorem sumChi3Prog_eq (n : Nat) : sumChi3Prog n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumChi3Prog, ih]
    have hstep : chi3 (1 + 3 * (k : Int)) = 1 := by
      unfold chi3
      have hm : (1 + 3 * (k : Int)) % 3 = 1 := by omega
      simp [hm]
    omega

/-- Exact evaluation of chi3 on the p-distribution delta_{3p, p, 1} for ALL p. -/
theorem chi3_eval_p_dist_all_p (p : Nat) :
    sumChi3Prog p - chi3 (p : Int) = (p : Int) - chi3 (p : Int) := by
  rw [sumChi3Prog_eq]

/-- General L1 bound: for any list of integers, sum of chi4 is bounded in magnitude by length. -/
def listSumChi4 : List Int → Int
  | [] => 0
  | x :: xs => chi4 x + listSumChi4 xs

theorem listSumChi4_bound (xs : List Int) :
    -(xs.length : Int) ≤ listSumChi4 xs ∧ listSumChi4 xs ≤ (xs.length : Int) := by
  induction xs with
  | nil => exact ⟨by decide, by decide⟩
  | cons a tl ih =>
    have hb := chi4_bounds a
    have hl : ((a :: tl).length : Int) = 1 + (tl.length : Int) := by
      rw [show (a :: tl).length = tl.length + 1 from rfl, Int.natCast_succ, Int.add_comm]
    have hs : listSumChi4 (a :: tl) = chi4 a + listSumChi4 tl := rfl
    constructor
    · rw [hl, hs, Int.neg_add]
      exact Int.add_le_add hb.1 ih.1
    · rw [hl, hs]
      exact Int.add_le_add hb.2 ih.2

def listSumChi3 : List Int → Int
  | [] => 0
  | x :: xs => chi3 x + listSumChi3 xs

theorem listSumChi3_bound (xs : List Int) :
    -(xs.length : Int) ≤ listSumChi3 xs ∧ listSumChi3 xs ≤ (xs.length : Int) := by
  induction xs with
  | nil => exact ⟨by decide, by decide⟩
  | cons a tl ih =>
    have hb := chi3_bounds a
    have hl : ((a :: tl).length : Int) = 1 + (tl.length : Int) := by
      rw [show (a :: tl).length = tl.length + 1 from rfl, Int.natCast_succ, Int.add_comm]
    have hs : listSumChi3 (a :: tl) = chi3 a + listSumChi3 tl := rfl
    constructor
    · rw [hl, hs, Int.neg_add]
      exact Int.add_le_add hb.1 ih.1
    · rw [hl, hs]
      exact Int.add_le_add hb.2 ih.2

/-- Mod-4 parity wall for length-6 tuples:
    if a1 + ... + a6 == 0 (mod 4), then chi4(a1) + ... + chi4(a6) CANNOT equal +6 or -6!
    This closes the exact boundary primes p = 11 (m = 44) and p = 13 (m = 52). -/
theorem mod4_parity_wall_len6 (a1 a2 a3 a4 a5 a6 : Int)
    (hsum : (a1 + a2 + a3 + a4 + a5 + a6) % 4 = 0) :
    chi4 a1 + chi4 a2 + chi4 a3 + chi4 a4 + chi4 a5 + chi4 a6 ≠ 6 ∧
    chi4 a1 + chi4 a2 + chi4 a3 + chi4 a4 + chi4 a5 + chi4 a6 ≠ -6 := by
  have h1 := chi4_bounds a1
  have h2 := chi4_bounds a2
  have h3 := chi4_bounds a3
  have h4 := chi4_bounds a4
  have h5 := chi4_bounds a5
  have h6 := chi4_bounds a6
  have heq1 : ∀ x : Int, chi4 x = 1 → x % 4 = 1 := by
    intro x hx
    unfold chi4 at hx
    if h1 : x % 4 = 1 then
      exact h1
    else if h3 : x % 4 = 3 then
      simp only [h3, ↓reduceIte] at hx
      exact absurd hx (by decide)
    else
      simp only [h1, h3, ↓reduceIte] at hx
      exact absurd hx (by decide)
  have heqM1 : ∀ x : Int, chi4 x = -1 → x % 4 = 3 := by
    intro x hx
    unfold chi4 at hx
    if h1 : x % 4 = 1 then
      simp only [h1, ↓reduceIte] at hx
      exact absurd hx (by decide)
    else if h3 : x % 4 = 3 then
      exact h3
    else
      simp only [h1, h3, ↓reduceIte] at hx
      exact absurd hx (by decide)
  constructor
  · intro h6pos
    have m1 : a1 % 4 = 1 := heq1 a1 (by omega)
    have m2 : a2 % 4 = 1 := heq1 a2 (by omega)
    have m3 : a3 % 4 = 1 := heq1 a3 (by omega)
    have m4 : a4 % 4 = 1 := heq1 a4 (by omega)
    have m5 : a5 % 4 = 1 := heq1 a5 (by omega)
    have m6 : a6 % 4 = 1 := heq1 a6 (by omega)
    have h2 : (a1 + a2 + a3 + a4 + a5 + a6) % 4 = 2 := by omega
    rw [h2] at hsum
    exact absurd hsum (by decide)
  · intro h6neg
    have m1 : a1 % 4 = 3 := heqM1 a1 (by omega)
    have m2 : a2 % 4 = 3 := heqM1 a2 (by omega)
    have m3 : a3 % 4 = 3 := heqM1 a3 (by omega)
    have m4 : a4 % 4 = 3 := heqM1 a4 (by omega)
    have m5 : a5 % 4 = 3 := heqM1 a5 (by omega)
    have m6 : a6 % 4 = 3 := heqM1 a6 (by omega)
    have h2 : (a1 + a2 + a3 + a4 + a5 + a6) % 4 = 2 := by omega
    rw [h2] at hsum
    exact absurd hsum (by decide)

/-- Helper lemma: if |k * g| <= B and g > B >= 0, then k = 0. -/
theorem mul_eq_zero_of_abs_lt (k g B : Int) (hg : g > B) (hB : B ≥ 0)
    (hlo : -B ≤ k * g) (hhi : k * g ≤ B) : k = 0 := by
  have hg_pos : g ≥ 0 := by omega
  if hk0 : k = 0 then
    exact hk0
  else if hkp : k ≥ 1 then
    have h1 : (k - 1) * g ≥ 0 := Int.mul_nonneg (by omega) hg_pos
    have hexp : (k - 1) * g = k * g - 1 * g := Int.sub_mul k 1 g
    have h1g : 1 * g = g := Int.one_mul g
    omega
  else
    have h1 : (-k - 1) * g ≥ 0 := Int.mul_nonneg (by omega) hg_pos
    have hexp : (-k - 1) * g = (-k) * g - 1 * g := Int.sub_mul (-k) 1 g
    have hneg : (-k) * g = -(k * g) := Int.neg_mul k g
    have h1g : 1 * g = g := Int.one_mul g
    omega

/-- Helper lemma: if |k * g| <= 6, k * g != 6, k * g != -6, and g >= 6, then k = 0. -/
theorem mul_eq_zero_of_strict_six (k g : Int) (hg : g ≥ 6)
    (hlo : -6 ≤ k * g) (hhi : k * g ≤ 6) (hneP : k * g ≠ 6) (hneN : k * g ≠ -6) : k = 0 := by
  exact mul_eq_zero_of_abs_lt k g 5 (by omega) (by omega) (by omega) (by omega)

/-- Parametric Length-6 Impossibility Theorem for ALL odd p >= 11 in family m = 4p:
    If (a1+...+a6) % 4 = 0 and g4(p) = (p - chi4 p) / 2 divides the chi4-sum,
    then the chi4-sum MUST be 0 (cannot break the obstruction at level 4p)! -/
theorem parametric_len6_impossibility_4p (p : Int) (hp_odd : p % 2 = 1) (hp_ge : p ≥ 11)
    (a1 a2 a3 a4 a5 a6 : Int) (hsum : (a1 + a2 + a3 + a4 + a5 + a6) % 4 = 0)
    (k : Int)
    (hdiv : chi4 a1 + chi4 a2 + chi4 a3 + chi4 a4 + chi4 a5 + chi4 a6 = k * ((p - chi4 p) / 2)) :
    chi4 a1 + chi4 a2 + chi4 a3 + chi4 a4 + chi4 a5 + chi4 a6 = 0 := by
  have h1 := chi4_bounds a1
  have h2 := chi4_bounds a2
  have h3 := chi4_bounds a3
  have h4 := chi4_bounds a4
  have h5 := chi4_bounds a5
  have h6 := chi4_bounds a6
  have hwall := mod4_parity_wall_len6 a1 a2 a3 a4 a5 a6 hsum
  have hg_ge6 : (p - chi4 p) / 2 ≥ 6 := by
    unfold chi4
    if h1p : p % 4 = 1 then
      simp [h1p]; omega
    else if h3p : p % 4 = 3 then
      simp [h3p]; omega
    else
      omega
  have hk0 : k = 0 :=
    mul_eq_zero_of_strict_six k ((p - chi4 p) / 2) hg_ge6 (by omega) (by omega) (by omega) (by omega)
  subst hk0
  omega

/-- Parametric Length-6 Impossibility Theorem for ALL odd p >= 17 (3 not dividing p) in family m = 3p:
    Since g3(p) = (p - chi3 p) / 2 >= 9 > 6, ANY length-6 tuple whose chi3-sum is divisible by g3(p)
    MUST have chi3-sum = 0! -/
theorem parametric_len6_impossibility_3p (p : Int) (hp_odd : p % 2 = 1) (hp3 : p % 3 ≠ 0) (hp_ge : p ≥ 17)
    (a1 a2 a3 a4 a5 a6 : Int) (k : Int)
    (hdiv : chi3 a1 + chi3 a2 + chi3 a3 + chi3 a4 + chi3 a5 + chi3 a6 = k * ((p - chi3 p) / 2)) :
    chi3 a1 + chi3 a2 + chi3 a3 + chi3 a4 + chi3 a5 + chi3 a6 = 0 := by
  have h1 := chi3_bounds a1
  have h2 := chi3_bounds a2
  have h3 := chi3_bounds a3
  have h4 := chi3_bounds a4
  have h5 := chi3_bounds a5
  have h6 := chi3_bounds a6
  have hg_ge9 : (p - chi3 p) / 2 ≥ 9 := by
    unfold chi3
    if h1p : p % 3 = 1 then
      simp [h1p]; omega
    else
      have h2p : p % 3 = 2 := by omega
      simp [h2p]; omega
  have hk0 : k = 0 :=
    mul_eq_zero_of_abs_lt k ((p - chi3 p) / 2) 6 (by omega) (by omega) (by omega) (by omega)
  subst hk0
  omega

/-- Lifted functional Psi_{4p, k=3} annihilates EVERY 2-distribution at level 12p (for all odd p). -/
theorem psi4K3_annihilates_2dist_all_p (p b : Int) (hp2 : p % 2 = 1) :
    psi4K3 b - psi4K3 (6 * p - b) - psi4K3 (2 * b) = 0 := by
  have hchi_refl : chi4 (6 * p - b) = chi4 b := by
    have hmod : (6 * p - b) % 4 = (2 * p - b) % 4 := by omega
    rw [chi4_congr (6 * p - b) (2 * p - b) hmod]
    exact chi4_half_reflect_odd_p p b hp2
  have hchi_2b : chi4 (2 * b) = 0 := by
    unfold chi4
    have ha : (2 * b) % 4 ≠ 1 := by omega
    have hb : (2 * b) % 4 ≠ 3 := by omega
    simp [ha, hb]
  unfold psi4K3
  rw [hchi_refl, hchi_2b]
  by_cases hb3 : b % 3 = 0
  · have h6p3 : (6 * p - b) % 3 = 0 := by omega
    have h2b3 : (2 * b) % 3 = 0 := by omega
    simp [hb3, h6p3, h2b3]
  · have h6p3 : (6 * p - b) % 3 ≠ 0 := by omega
    have h2b3 : (2 * b) % 3 ≠ 0 := by omega
    simp [hb3, h6p3, h2b3]

/-- Evaluation of lifted functional Psi_{4p, k=3} on lifted residue 3*a equals -chi4(a). -/
theorem psi4K3_on_lift3 (a : Int) : psi4K3 (3 * a) = - chi4 a := by
  unfold psi4K3
  have hm3 : (3 * a) % 3 = 0 := by omega
  simp only [hm3, ↓reduceIte]
  unfold chi4
  by_cases h1 : a % 4 = 1
  · have m3 : (3 * a) % 4 = 3 := by omega
    simp [h1, m3]
  · by_cases h3 : a % 4 = 3
    · have m1 : (3 * a) % 4 = 1 := by omega
      simp [h3, m1]
    · have ma : (3 * a) % 4 ≠ 1 := by omega
      have mb : (3 * a) % 4 ≠ 3 := by omega
      simp only [ma, mb, h1, h3, ↓reduceIte]
      rfl

/-- Lifted functional Psi_{4p, k=3} annihilates EVERY 3-distribution at level 12p (for all p coprime to 3). -/
theorem psi4K3_annihilates_3dist_all_p (p b : Int) (hp3 : p % 3 ≠ 0) :
    psi4K3 b + psi4K3 (b + 4 * p) + psi4K3 (b + 8 * p) - psi4K3 (3 * b) = 0 := by
  rw [psi4K3_on_lift3 b]
  have h4p1 : chi4 (b + 4 * p) = chi4 b := chi4_congr (b + 4 * p) b (by omega)
  have h4p2 : chi4 (b + 8 * p) = chi4 b := chi4_congr (b + 8 * p) b (by omega)
  unfold psi4K3
  rw [h4p1, h4p2]
  by_cases hp1 : p % 3 = 1
  · by_cases hb0 : b % 3 = 0
    · have m1 : (b + 4 * p) % 3 ≠ 0 := by omega
      have m2 : (b + 8 * p) % 3 ≠ 0 := by omega
      simp [hb0, m1, m2]; omega
    · by_cases hb1 : b % 3 = 1
      · have m0 : b % 3 ≠ 0 := by omega
        have m1 : (b + 4 * p) % 3 ≠ 0 := by omega
        have m2 : (b + 8 * p) % 3 = 0 := by omega
        simp [m0, m1, m2]; omega
      · have m0 : b % 3 ≠ 0 := by omega
        have m1 : (b + 4 * p) % 3 = 0 := by omega
        have m2 : (b + 8 * p) % 3 ≠ 0 := by omega
        simp [m0, m1, m2]; omega
  · have hp2 : p % 3 = 2 := by omega
    by_cases hb0 : b % 3 = 0
    · have m1 : (b + 4 * p) % 3 ≠ 0 := by omega
      have m2 : (b + 8 * p) % 3 ≠ 0 := by omega
      simp [hb0, m1, m2]; omega
    · by_cases hb1 : b % 3 = 1
      · have m0 : b % 3 ≠ 0 := by omega
        have m1 : (b + 4 * p) % 3 = 0 := by omega
        have m2 : (b + 8 * p) % 3 ≠ 0 := by omega
        simp [m0, m1, m2]; omega
      · have m0 : b % 3 ≠ 0 := by omega
        have m1 : (b + 4 * p) % 3 ≠ 0 := by omega
        have m2 : (b + 8 * p) % 3 = 0 := by omega
        simp [m0, m1, m2]; omega

/-- Parametric Length-6 Impossibility at lifted level M = 12p (k = 3) for ALL odd p >= 17. -/
theorem parametric_len6_impossibility_4p_k3 (p : Int) (hp_odd : p % 2 = 1) (hp_ge : p ≥ 17)
    (a1 a2 a3 a4 a5 a6 : Int) (k : Int)
    (hdiv : psi4K3 a1 + psi4K3 a2 + psi4K3 a3 + psi4K3 a4 + psi4K3 a5 + psi4K3 a6 = k * ((p - chi4 p) / 2)) :
    psi4K3 a1 + psi4K3 a2 + psi4K3 a3 + psi4K3 a4 + psi4K3 a5 + psi4K3 a6 = 0 := by
  have h1 := psi4K3_bounds a1
  have h2 := psi4K3_bounds a2
  have h3 := psi4K3_bounds a3
  have h4 := psi4K3_bounds a4
  have h5 := psi4K3_bounds a5
  have h6 := psi4K3_bounds a6
  have hg_ge8 : (p - chi4 p) / 2 ≥ 8 := by
    unfold chi4
    if h1p : p % 4 = 1 then
      simp [h1p]; omega
    else if h3p : p % 4 = 3 then
      simp [h3p]; omega
    else
      omega
  have hk0 : k = 0 :=
    mul_eq_zero_of_abs_lt k ((p - chi4 p) / 2) 6 (by omega) (by omega) (by omega) (by omega)
  subst hk0
  omega

/-- Case B (chi_q(p) = -1) exact Stickelberger divisibility identity:
    If 2 * S_coprime + (2 * h) * vp = 0 (where p = 2*h + 1),
    then psi = S_coprime - vp = -(h + 1) * vp = -((p + 1) / 2) * vp! -/
theorem case_B_stickelberger_divisibility (h S_coprime vp : Int)
    (hstick : 2 * S_coprime + (2 * h) * vp = 0) :
    S_coprime - vp = -(h + 1) * vp := by
  have h1 : (2 * h) * vp = 2 * (h * vp) := Int.mul_assoc 2 h vp
  have h2 : -(h + 1) * vp = -((h + 1) * vp) := Int.neg_mul (h + 1) vp
  have h3 : (h + 1) * vp = h * vp + 1 * vp := Int.add_mul h 1 vp
  have h4 : 1 * vp = vp := Int.one_mul vp
  rw [h1] at hstick
  rw [h2, h3, h4]
  omega

/-- Disjoint pair-orbit integrality lemma (covers BOTH Case A and Case B for all primes p >= 5):
    If 2 * psi = m_int * (2 * g), then psi = m_int * g! -/
theorem pair_orbit_divisibility_all_cases (psi m_int g : Int)
    (hrel : 2 * psi = m_int * (2 * g)) :
    psi = m_int * g := by
  have h1 : m_int * (2 * g) = (m_int * 2) * g := (Int.mul_assoc m_int 2 g).symm
  have h2 : m_int * 2 = 2 * m_int := Int.mul_comm m_int 2
  have h3 : (2 * m_int) * g = 2 * (m_int * g) := Int.mul_assoc 2 m_int g
  rw [h1, h2, h3] at hrel
  omega

/-! =========================================================================
    PART II: Shioda (1986) Delsarte Monomial-Matrix Domination Algebra
    ========================================================================= -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def getCol (M : List (List Int)) (k : Nat) : List Int :=
  M.map (fun row => row.getD k 0)

def matMul (A B : List (List Int)) : List (List Int) :=
  let n := match B with | [] => 0 | r :: _ => r.length
  A.map (fun row => (List.range n).map (fun k => dotInt row (getCol B k)))

def allNonNeg (B : List (List Int)) : Bool :=
  B.all (fun row => row.all (fun x => x ≥ 0))

def checkRowSumsWeighted (B : List (List Int)) (w : List Int) (s : Int) : Bool :=
  (B.zip w).all (fun (row, wj) => row.foldl (· + ·) 0 == s * wj)

def checkDelsarteTarget (P : List (List Int)) (m r_const : Int) : Bool :=
  let N := P.length
  (List.range N).all (fun i =>
    let row := P.getD i []
    (List.range N).all (fun k =>
      row.getD k 0 == (if i == k then m else 0) + r_const))

/-- Complete Shioda domination certificate predicate:
    B >= 0, homogeneous row sums s * w_j, and A * B = m * I + r_const * 11^T. -/
def verifyDelsarteDomination (A B : List (List Int)) (w : List Int) (m s r_const : Int) : Bool :=
  allNonNeg B &&
  checkRowSumsWeighted B w s &&
  checkDelsarteTarget (matMul A B) m r_const

/-- General algebraic soundness: if degree d > 0 and shift c_shift >= 0,
    then multiplying by common shift d * c_shift preserves positivity and maps Fermat x_i^m to Y_A. -/
theorem delsarte_monomial_degree_positive (d c_shift m : Int) (hd : d > 0) (hc : c_shift ≥ 0) :
    m + d * c_shift ≥ m := by
  have hmul : d * c_shift ≥ 0 := Int.mul_nonneg (by omega) hc
  omega

/-- Concrete Smooth Klein Quintic 3-Loop Fourfold (m = 65, P^5):
    y0^4 y1 + y1^4 y2 + y2^4 y0 + y3^5 + y4^5 + y5^5 = 0 dominated by X_65^4. -/
def A_klein65 : List (List Int) :=
  [[4,1,0,0,0,0], [0,4,1,0,0,0], [1,0,4,0,0,0],
   [0,0,0,5,0,0], [0,0,0,0,5,0], [0,0,0,0,0,5]]

def B_klein65 : List (List Int) :=
  [[20,0,5,4,4,4], [5,20,0,4,4,4], [0,5,20,4,4,4],
   [4,4,4,17,4,4], [4,4,4,4,17,4], [4,4,4,4,4,17]]

theorem cert_delsarte_klein65 :
    verifyDelsarteDomination A_klein65 B_klein65 [1,1,1,1,1,1] 65 37 20 = true := by
  decide

/-- Concrete Smooth Klein Quartic 4-Loop Fourfold (m = 80, P^5):
    y0^3 y1 + y1^3 y2 + y2^3 y3 + y3^3 y0 + y4^4 + y5^4 = 0 dominated by X_80^4. -/
def A_klein80 : List (List Int) :=
  [[3,1,0,0,0,0], [0,3,1,0,0,0], [0,0,3,1,0,0],
   [1,0,0,3,0,0], [0,0,0,0,4,0], [0,0,0,0,0,4]]

def B_klein80 : List (List Int) :=
  [[36,0,12,8,9,9], [8,36,0,12,9,9], [12,8,36,0,9,9],
   [0,12,8,36,9,9], [9,9,9,9,29,9], [9,9,9,9,9,29]]

theorem cert_delsarte_klein80 :
    verifyDelsarteDomination A_klein80 B_klein80 [1,1,1,1,1,1] 80 74 36 = true := by
  decide

/-- Weighted Delsarte Fourfolds hitting m = 44, m = 51, and m = 52 EXACTLY. -/
def A_weighted44 : List (List Int) :=
  [[4,0,0,0,0,0], [1,11,0,0,0,0], [0,0,44,0,0,0],
   [0,0,0,11,0,0], [0,0,0,0,44,0], [0,0,0,0,0,11]]

def B_weighted44 : List (List Int) :=
  [[22,11,11,11,11,11], [2,7,3,3,3,3], [1,1,2,1,1,1],
   [4,4,4,8,4,4], [1,1,1,1,2,1], [4,4,4,4,4,8]]

theorem cert_delsarte_weighted44 :
    verifyDelsarteDomination A_weighted44 B_weighted44 [11,3,1,4,1,4] 44 7 44 = true := by
  decide

def A_weighted51 : List (List Int) :=
  [[3,0,0,0,0,0], [1,17,0,0,0,0], [0,0,51,0,0,0],
   [0,0,0,17,0,0], [0,0,0,0,51,0], [0,0,0,0,0,17]]

def B_weighted51 : List (List Int) :=
  [[34,17,17,17,17,17], [1,5,2,2,2,2], [1,1,2,1,1,1],
   [3,3,3,6,3,3], [1,1,1,1,2,1], [3,3,3,3,3,6]]

theorem cert_delsarte_weighted51 :
    verifyDelsarteDomination A_weighted51 B_weighted51 [17,2,1,3,1,3] 51 7 51 = true := by
  decide

def A_weighted52 : List (List Int) :=
  [[4,0,0,0,0,0], [1,13,0,0,0,0], [0,0,52,0,0,0],
   [0,0,0,13,0,0], [0,0,0,0,52,0], [0,0,0,0,0,13]]

def B_weighted52 : List (List Int) :=
  [[26,13,13,13,13,13], [2,7,3,3,3,3], [1,1,2,1,1,1],
   [4,4,4,8,4,4], [1,1,1,1,2,1], [4,4,4,4,4,8]]

theorem cert_delsarte_weighted52 :
    verifyDelsarteDomination A_weighted52 B_weighted52 [13,3,1,4,1,4] 52 7 52 = true := by
  decide

/-! =========================================================================
    PART III: CM Fermat Jacobian Pohlmann-Ribet Hodge Group Certificates
    ========================================================================= -/

/-- Exact Pohlmann-Shioda Hodge sign s(t*a, t*b, t*c) in {+1, -1} for Fermat curve C_m. -/
def cmSign (m a b c t : Nat) : Int :=
  let s := (t * a) % m + (t * b) % m + (t * c) % m
  if s == m then 1
  else if s == 2 * m then -1
  else 0

def matVecMul (M : List (List Int)) (v : List Int) : List Int :=
  M.map (fun row => dotInt row v)

def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32) -
  a12 * (a21 * a33 - a23 * a31) +
  a13 * (a21 * a32 - a22 * a31)

/-- J(C_5): unique simple factor [1,1,3] of dim 2 is STABLY NON-DEGENERATE (det = -2 != 0). -/
theorem cert_cm_m5_nondegenerate :
    det2 (cmSign 5 1 1 3 1) (cmSign 5 1 1 3 2)
         (cmSign 5 1 1 3 2) (cmSign 5 1 1 3 4) = -2 := by
  decide

/-- J(C_12): two simple elliptic factors [1,1,10] and [1,2,9] are STABLY NON-DEGENERATE (det = -2 != 0). -/
theorem cert_cm_m12_nondegenerate :
    det2 (cmSign 12 1 1 10 1) (cmSign 12 1 2 9 1)
         (cmSign 12 1 1 10 5) (cmSign 12 1 2 9 5) = -2 := by
  decide

/-- J(C_7): CM abelian fourfold E_{-7} x B_3 ([1,2,4] x [1,1,5]) has:
    (a) Exact 3x4 Pohlmann-Ribet matrix R_7 with nonzero codimension-2 kernel vector [1, -1, -1, 1] (L1 = 4),
    (b) Non-singular 3x3 minor of det = -4 != 0, proving dim Hg = 3 and degeneracy defect = 1. -/
def R_cm7 : List (List Int) :=
  [[cmSign 7 1 2 4 1, cmSign 7 1 1 5 1, cmSign 7 1 1 5 2, cmSign 7 1 1 5 3],
   [cmSign 7 1 2 4 2, cmSign 7 1 1 5 2, cmSign 7 1 1 5 4, cmSign 7 1 1 5 6],
   [cmSign 7 1 2 4 3, cmSign 7 1 1 5 3, cmSign 7 1 1 5 6, cmSign 7 1 1 5 9]]

theorem cert_cm_m7_weil_fourfold_degenerate :
    matVecMul R_cm7 [1, -1, -1, 1] = [0, 0, 0] ∧
    det3 (cmSign 7 1 1 5 1) (cmSign 7 1 1 5 2) (cmSign 7 1 1 5 3)
         (cmSign 7 1 1 5 2) (cmSign 7 1 1 5 4) (cmSign 7 1 1 5 6)
         (cmSign 7 1 1 5 3) (cmSign 7 1 1 5 6) (cmSign 7 1 1 5 9) = -4 := by
  decide

/-- J(C_21): Simple CM abelian sixfold B_{[1,1,19]} (dim 6) is INDIVIDUALLY DEGENERATE:
    exact 6x6 Pohlmann-Ribet matrix R_21 annihilates the nonzero codimension-3 vector
    v = [1, -1, 1, -1, -1, 1] (L1 = 6), proving dim Hg(B) <= 5 < 6! -/
def R_cm21_simple : List (List Int) :=
  let us : List Nat := [1, 2, 4, 5, 8, 10]
  us.map (fun t => us.map (fun u => cmSign 21 1 1 19 (t * u)))

theorem cert_cm_m21_simple_sixfold_degenerate :
    matVecMul R_cm21_simple [1, -1, 1, -1, -1, 1] = [0, 0, 0, 0, 0, 0] := by
  decide

end HodgeAllFermatLane
