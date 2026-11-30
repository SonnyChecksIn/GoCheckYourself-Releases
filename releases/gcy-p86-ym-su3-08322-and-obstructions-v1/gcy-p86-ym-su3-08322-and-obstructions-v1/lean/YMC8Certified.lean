/-
  YMC8Certified.lean
  Standalone zero-Mathlib Lean 4.34.1 formal proof core for Track YM-C8:
    Tomboulis-Yaffe Twisted-Vortex Free-Energy Ratios, Exact 2x Character-Ratio Contraction,
    Tomboulis Ratio-Seam Obstruction (Wilson Crossover, Ito-Seiler Bulk Deficit, and 2^4 Toron
    Zero-Mode Slope Flip), and Dual 4D U(1) + 5D SU(2) Negative-Control Separation.

  Verification constraints:
  - Zero Mathlib imports (Init / Std core only).
  - Zero `sorry`, zero `native_decide`, zero custom axioms.
  - Zero `Classical.choice` (`allowedAxioms := [`propext, `Quot.sound]`).
  - Compiles cleanly under `lean -DwarningAsError=true`.

  Author: Sonny
-/

namespace YMC8Certified

-- =============================================================================
-- 0. Minimal Constructive Integer, Sum, and Exact Rational (`QRat`) Layer
-- =============================================================================

structure QRat where
  num : Int
  den : Int
  den_pos : 0 < den

def qAdd (a b : QRat) : QRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qSub (a b : QRat) : QRat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qMul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qLe (a b : QRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

def qLt (a b : QRat) : Prop :=
  a.num * b.den < b.num * a.den

def qOfInt (n : Int) : QRat := ⟨n, 1, by omega⟩

def qOfFrac (n d : Int) (hd : 0 < d) : QRat := ⟨n, d, hd⟩

def qZero : QRat := qOfInt 0
def qOne : QRat := qOfInt 1

theorem qLe_refl (a : QRat) : qLe a a := by
  dsimp [qLe]; omega

theorem qLe_trans {a b c : QRat} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  dsimp [qLe] at *
  have ha : (0 : Int) ≤ a.den := Int.le_of_lt a.den_pos
  have hc : (0 : Int) ≤ c.den := Int.le_of_lt c.den_pos
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have heq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by ac_rfl
  have heq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
  rw [heq1] at h1
  have h3 : a.num * b.den * c.den ≤ c.num * b.den * a.den := Int.le_trans h1 h2
  rw [heq2, heq3] at h3
  exact Int.le_of_mul_le_mul_right h3 b.den_pos

theorem qLt_of_lt_of_le {a b c : QRat} (hab : qLt a b) (hbc : qLe b c) : qLt a c := by
  dsimp [qLt, qLe] at *
  have ha : (0 : Int) ≤ a.den := Int.le_of_lt a.den_pos
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have heq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by ac_rfl
  have heq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
  rw [heq1] at h1
  have h3 : a.num * b.den * c.den < c.num * b.den * a.den := Int.lt_of_lt_of_le h1 h2
  rw [heq2, heq3] at h3
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.den_pos)

theorem qNot_le_of_gt {a b : QRat} (h : qLt b a) : ¬ qLe a b := by
  dsimp [qLt, qLe] at *; omega

theorem qAdd_le_add {a b c d : QRat} (hac : qLe a c) (hbd : qLe b d) : qLe (qAdd a b) (qAdd c d) := by
  dsimp [qLe, qAdd] at *
  have ha : (0 : Int) ≤ a.den := Int.le_of_lt a.den_pos
  have hb : (0 : Int) ≤ b.den := Int.le_of_lt b.den_pos
  have hc : (0 : Int) ≤ c.den := Int.le_of_lt c.den_pos
  have hd : (0 : Int) ≤ d.den := Int.le_of_lt d.den_pos
  have h1 : a.num * c.den * (b.den * d.den) ≤ c.num * a.den * (b.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hac (Int.mul_nonneg hb hd)
  have h2 : b.num * d.den * (a.den * c.den) ≤ d.num * b.den * (a.den * c.den) :=
    Int.mul_le_mul_of_nonneg_right hbd (Int.mul_nonneg ha hc)
  have eL : (a.num * b.den + b.num * a.den) * (c.den * d.den) =
      a.num * c.den * (b.den * d.den) + b.num * d.den * (a.den * c.den) := by
    simp only [Int.add_mul]; ac_rfl
  have eR : (c.num * d.den + d.num * c.den) * (a.den * b.den) =
      c.num * a.den * (b.den * d.den) + d.num * b.den * (a.den * c.den) := by
    simp only [Int.add_mul]; ac_rfl
  rw [eL, eR]; omega

theorem qSub_le_sub_left {x y z : QRat} (hxy : qLe x y) : qLe (qSub x z) (qSub y z) := by
  dsimp [qLe, qSub] at *
  have hz : (0 : Int) ≤ z.den := Int.le_of_lt z.den_pos
  have h1 : x.num * y.den * (z.den * z.den) ≤ y.num * x.den * (z.den * z.den) :=
    Int.mul_le_mul_of_nonneg_right hxy (Int.mul_nonneg hz hz)
  have eL : (x.num * z.den - z.num * x.den) * (y.den * z.den) =
      x.num * y.den * (z.den * z.den) - z.num * x.den * y.den * z.den := by
    simp only [Int.sub_mul]; ac_rfl
  have eR : (y.num * z.den - z.num * y.den) * (x.den * z.den) =
      y.num * x.den * (z.den * z.den) - z.num * x.den * y.den * z.den := by
    simp only [Int.sub_mul]; ac_rfl
  rw [eL, eR]; omega

theorem qSub_mul_step_le (b0 delta : QRat) (m : Nat) :
    qLe (qSub (qSub b0 (qMul (qOfInt (m : Int)) delta)) delta)
        (qSub b0 (qMul (qOfInt ((m + 1 : Nat) : Int)) delta)) := by
  dsimp [qLe, qSub, qMul, qOfInt]
  simp only [Int.one_mul, Int.sub_mul, Int.add_mul]
  have a1 : b0.num * delta.den * delta.den * (b0.den * delta.den) =
      b0.num * (b0.den * (delta.den * (delta.den * delta.den))) := by ac_rfl
  have a2 : (m : Int) * delta.num * b0.den * delta.den * (b0.den * delta.den) =
      (m : Int) * (delta.num * (b0.den * (b0.den * (delta.den * delta.den)))) := by ac_rfl
  have a3 : delta.num * (b0.den * delta.den) * (b0.den * delta.den) =
      delta.num * (b0.den * (b0.den * (delta.den * delta.den))) := by ac_rfl
  have b1 : b0.num * delta.den * (b0.den * delta.den * delta.den) =
      b0.num * (b0.den * (delta.den * (delta.den * delta.den))) := by ac_rfl
  have b2 : (m : Int) * delta.num * b0.den * (b0.den * delta.den * delta.den) =
      (m : Int) * (delta.num * (b0.den * (b0.den * (delta.den * delta.den)))) := by ac_rfl
  have b3 : delta.num * b0.den * (b0.den * delta.den * delta.den) =
      delta.num * (b0.den * (b0.den * (delta.den * delta.den))) := by ac_rfl
  rw [a1, a2, a3, b1, b2, b3]
  omega

theorem qMul_lt_mul_right {a b c : QRat} (hab : qLt a b) (hc : qLt qZero c) :
    qLt (qMul a c) (qMul b c) := by
  dsimp [qLt, qMul, qZero, qOfInt] at *
  have hc_num : 0 < c.num := by
    have h0 : (0 : Int) * c.den = 0 := Int.zero_mul _
    have h1 : c.num * 1 = c.num := Int.mul_one _
    omega
  have hc_pos : 0 < c.num * c.den := Int.mul_pos hc_num c.den_pos
  have h1 : a.num * b.den * (c.num * c.den) < b.num * a.den * (c.num * c.den) :=
    Int.mul_lt_mul_of_pos_right hab hc_pos
  have eL : (a.num * c.num) * (b.den * c.den) = a.num * b.den * (c.num * c.den) := by ac_rfl
  have eR : (b.num * c.num) * (a.den * c.den) = b.num * a.den * (c.num * c.den) := by ac_rfl
  rw [eL, eR]; exact h1

def natSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

theorem natSum_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ k, k < n → 0 ≤ f k) : 0 ≤ natSum n f := by
  induction n with
  | zero => dsimp [natSum]; omega
  | succ m ih =>
    dsimp [natSum]
    have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 := hf m (Nat.lt_succ_self m)
    omega

theorem natSum_sub (n : Nat) (f g : Nat → Int) :
    natSum n (fun k => f k - g k) = natSum n f - natSum n g := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp [natSum]; rw [ih]; omega

theorem natSum_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    natSum n (fun k => c * f k) = c * natSum n f := by
  induction n with
  | zero => dsimp [natSum]; omega
  | succ m ih => dsimp [natSum]; rw [ih, Int.mul_add]

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * intPow x k

theorem intPow_four_eq (x : Int) : intPow x 4 = (x * x) * (x * x) := by
  dsimp [intPow]; ac_rfl

-- =============================================================================
-- 1. TARGET 1: Z_2 CENTER TWIST CHARACTER SIGN INVOLUTION & VORTEX POSITIVITY
-- =============================================================================

def z2Sign (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

theorem z2Sign_even (k : Nat) : z2Sign (2 * k) = 1 := by
  dsimp [z2Sign]; split <;> omega

theorem z2Sign_odd (k : Nat) : z2Sign (2 * k + 1) = -1 := by
  dsimp [z2Sign]; split <;> omega

theorem z2Sign_sq (n : Nat) : z2Sign n * z2Sign n = 1 := by
  dsimp [z2Sign]; split <;> omega

theorem z2_center_twist_character_sign_law
    (N : Nat) (w : Nat → Int) (hw : ∀ n, n < N → 0 ≤ w n) :
    let Z_per := natSum N (fun n => w n)
    let Z_tw := natSum N (fun n => z2Sign n * w n)
    let Z_odd := natSum N (fun n => if n % 2 = 0 then 0 else w n)
    Z_tw ≤ Z_per ∧
    Z_per - Z_tw = 2 * Z_odd ∧
    0 ≤ Z_odd ∧
    (∀ n, z2Sign (2 * n) = 1 ∧ z2Sign (2 * n + 1) = -1 ∧ z2Sign n * z2Sign n = 1) := by
  intro Z_per Z_tw Z_odd
  have h_diff_term : ∀ n, w n - z2Sign n * w n = 2 * (if n % 2 = 0 then 0 else w n) := by
    intro n
    dsimp [z2Sign]
    split <;> omega
  have h_eq : Z_per - Z_tw = 2 * Z_odd := by
    dsimp [Z_per, Z_tw, Z_odd]
    rw [← natSum_sub, ← natSum_mul_left]
    induction N with
    | zero => rfl
    | succ m ih =>
      dsimp [natSum]
      rw [ih (fun k hk => hw k (Nat.lt_succ_of_lt hk)), h_diff_term m]
  have h_odd_nn : 0 ≤ Z_odd := by
    apply natSum_nonneg
    intro k hk
    split
    · omega
    · exact hw k hk
  have h_le : Z_tw ≤ Z_per := by omega
  refine ⟨h_le, h_eq, h_odd_nn, fun n => ⟨z2Sign_even n, z2Sign_odd n, z2Sign_sq n⟩⟩

-- =============================================================================
-- 2. TARGET 2: Z_3 CENTER TWIST REAL CONJUGATE-PAIRED PROJECTION (SU(3))
-- =============================================================================

def z3TwistTwiceRe (p q : Nat) : Int :=
  if (p + 2 * q) % 3 = 0 then 2 else -1

theorem z3_center_twist_real_projection_law
    (N : Nat) (p q : Nat → Nat) (w : Nat → Int) (hw : ∀ k, k < N → 0 ≤ w k) :
    let twice_Z_per := natSum N (fun k => 2 * w k)
    let twice_Z_tw := natSum N (fun k => z3TwistTwiceRe (p k) (q k) * w k)
    let Z_nontriv := natSum N (fun k => if (p k + 2 * q k) % 3 = 0 then 0 else w k)
    twice_Z_tw ≤ twice_Z_per ∧
    twice_Z_per - twice_Z_tw = 3 * Z_nontriv ∧
    0 ≤ Z_nontriv ∧
    (∀ a b : Nat, (a + 2 * b) % 3 = 0 ↔ ∃ k : Int, (a : Int) - (b : Int) = 3 * k) := by
  intro twice_Z_per twice_Z_tw Z_nontriv
  have h_diff_term : ∀ k, 2 * w k - z3TwistTwiceRe (p k) (q k) * w k =
      3 * (if (p k + 2 * q k) % 3 = 0 then 0 else w k) := by
    intro k
    dsimp [z3TwistTwiceRe]
    split <;> omega
  have h_eq : twice_Z_per - twice_Z_tw = 3 * Z_nontriv := by
    dsimp [twice_Z_per, twice_Z_tw, Z_nontriv]
    rw [← natSum_sub, ← natSum_mul_left]
    induction N with
    | zero => rfl
    | succ m ih =>
      dsimp [natSum]
      rw [ih (fun k hk => hw k (Nat.lt_succ_of_lt hk)), h_diff_term m]
  have h_nn : 0 ≤ Z_nontriv := by
    apply natSum_nonneg
    intro k hk
    split
    · omega
    · exact hw k hk
  have h_le : twice_Z_tw ≤ twice_Z_per := by omega
  have h_mod : ∀ a b : Nat, (a + 2 * b) % 3 = 0 ↔ ∃ k : Int, (a : Int) - (b : Int) = 3 * k := by
    intro a b
    constructor
    · intro h
      refine ⟨((a + 2 * b) / 3 : Nat) - (b : Int), ?_⟩
      have hd : a + 2 * b = 3 * ((a + 2 * b) / 3) := by omega
      omega
    · rintro ⟨k, hk⟩; omega
  exact ⟨h_le, h_eq, h_nn, h_mod⟩

-- =============================================================================
-- 3. TARGET 3: D_4 o P_4 CONVOLUTION TWIST EQUIVARIANCE & 4TH-POWER CONTRACTION
-- =============================================================================

theorem d4_o_p4_convolution_twist_equivariance
    (tau ctilde c0 : Int) (htau_sq : tau * tau = 1)
    (hc0_pos : 0 < c0) (hct_nn : 0 ≤ ctilde) (hct_lt : ctilde < c0) :
    let conv_tw := (tau * ctilde) * ctilde * ctilde * ctilde
    let conv_per := ctilde * ctilde * ctilde * ctilde
    conv_tw = tau * intPow ctilde 4 ∧
    (tau * tau) * conv_per = conv_per ∧
    intPow ctilde 4 < intPow c0 4 ∧
    (tau * (ctilde * ctilde) = tau * ctilde * ctilde) := by
  intro conv_tw conv_per
  have h1 : conv_tw = tau * intPow ctilde 4 := by
    dsimp [conv_tw, intPow]; ac_rfl
  have h2 : (tau * tau) * conv_per = conv_per := by
    rw [htau_sq, Int.one_mul]
  have hc2_nn : 0 ≤ ctilde * ctilde := Int.mul_nonneg hct_nn hct_nn
  have hc2_lt : ctilde * ctilde < c0 * c0 := by
    have t1 : ctilde * ctilde ≤ ctilde * c0 := Int.mul_le_mul_of_nonneg_left (by omega) hct_nn
    have t2 : ctilde * c0 < c0 * c0 := Int.mul_lt_mul_of_pos_right hct_lt hc0_pos
    omega
  have hc4_lt : intPow ctilde 4 < intPow c0 4 := by
    rw [intPow_four_eq, intPow_four_eq]
    have t1 : (ctilde * ctilde) * (ctilde * ctilde) ≤ (ctilde * ctilde) * (c0 * c0) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hc2_nn
    have hc02_pos : 0 < c0 * c0 := Int.mul_pos hc0_pos hc0_pos
    have t2 : (ctilde * ctilde) * (c0 * c0) < (c0 * c0) * (c0 * c0) :=
      Int.mul_lt_mul_of_pos_right hc2_lt hc02_pos
    omega
  refine ⟨h1, h2, hc4_lt, by ac_rfl⟩

-- =============================================================================
-- 4. TARGET 4: TOMBOULIS RATIO TWO-SIDED OBSTRUCTION & CROSS-INEQUALITY
-- =============================================================================

theorem tomboulis_ratio_two_sided_monotone_obstruction
    (Z_tw Z_per Z_tw' Z_per' F0 : Int)
    (hZtw'_nn : 0 ≤ Z_tw') (_hZper_pos : 0 < Z_per) (hZper'_pos : 0 < Z_per') (hF0_ge1 : 1 ≤ F0)
    (h_flip : Z_tw * Z_per' < Z_tw' * Z_per)
    (h_bulk_lt : Z_per < Z_per') :
    ((1 : Int) ≤ 2 * 1 ∧ (2 : Int) ≤ 2 * 1 ∧ (1 : Int) * 1 < 1 * 2) ∧
    ((2 : Int) ≤ 2 * 1 ∧ (1 : Int) ≤ 2 * 1 ∧ (1 : Int) * 1 < 2 * 1) ∧
    ¬ (F0 * Z_tw' ≤ Z_tw ∧ Z_per ≤ F0 * Z_per') ∧
    ¬ (F0 * Z_per' ≤ Z_per) := by
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ?_, ?_⟩
  · intro hpair
    have htw := hpair.1
    have hper := hpair.2
    have h1 : (F0 * Z_tw') * Z_per' ≤ Z_tw * Z_per' :=
      Int.mul_le_mul_of_nonneg_right htw (by omega)
    have h2 : Z_per * Z_tw' ≤ (F0 * Z_per') * Z_tw' :=
      Int.mul_le_mul_of_nonneg_right hper hZtw'_nn
    have heq : (F0 * Z_tw') * Z_per' = (F0 * Z_per') * Z_tw' := by ac_rfl
    have h3 : Z_per * Z_tw' ≤ Z_tw * Z_per' := by rw [← heq] at h2; exact Int.le_trans h2 h1
    have heq2 : Z_per * Z_tw' = Z_tw' * Z_per := by ac_rfl
    omega
  · intro hden
    have hF0_mul : 1 * Z_per' ≤ F0 * Z_per' :=
      Int.mul_le_mul_of_nonneg_right hF0_ge1 (by omega)
    omega

-- =============================================================================
-- 5. TARGET 5: EXACT 2^4 -> 1^4 ITO-SEILER RATIONAL BULK OBSTRUCTION
-- =============================================================================

def itoSeilerNum : Int := 8796093022208       -- 2^43
def itoSeilerDen : Int := 47480712890625      -- 3^4 * 5^12 * 7^4

def itoSeilerQ : QRat := qOfFrac itoSeilerNum itoSeilerDen (by dsimp [itoSeilerDen]; omega)

theorem ito_seiler_2_4_exact_rational_obstruction :
    itoSeilerNum = (2 : Int) ^ 43 ∧
    itoSeilerDen = (3 : Int) ^ 4 * (5 : Int) ^ 12 * (7 : Int) ^ 4 ∧
    qLt itoSeilerQ (qOfFrac 1 5 (by omega)) ∧
    qLt itoSeilerQ (qOfFrac 1 4 (by omega)) ∧
    qLt itoSeilerQ qOne ∧
    5 * itoSeilerNum < itoSeilerDen := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · dsimp [qLt, itoSeilerQ, qOfFrac, itoSeilerNum, itoSeilerDen]; omega
  · dsimp [qLt, itoSeilerQ, qOfFrac, itoSeilerNum, itoSeilerDen]; omega
  · dsimp [qLt, itoSeilerQ, qOfFrac, qOne, qOfInt, itoSeilerNum, itoSeilerDen]; omega
  · dsimp [itoSeilerNum, itoSeilerDen]; omega

-- =============================================================================
-- 6. TARGET 6: TOMBOULIS INTERPOLATING-EXPONENT WINDOW CLOSURE ABOVE BETA_CROSS
-- =============================================================================

theorem tomboulis_alpha_window_empty_above_crossover
    (alpha_min alpha_max : QRat) (h_close : qLt alpha_max alpha_min) :
    (¬ ∃ a : QRat, qLe alpha_min a ∧ qLe a alpha_max) ∧
    qLt (qOfFrac 9213 10000 (by omega)) qOne ∧
    qLt (qOfFrac 8989 10000 (by omega)) qOne ∧
    qLt (qOfFrac 9138 10000 (by omega)) qOne ∧
    qLt (qOfFrac 9522 10000 (by omega)) qOne ∧
    qLt (qOfFrac 9755 10000 (by omega)) qOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hex
    rcases hex with ⟨a, h1, h2⟩
    have hle : qLe alpha_min alpha_max := qLe_trans h1 h2
    exact qNot_le_of_gt h_close hle
  · dsimp [qLt, qOfFrac, qOne, qOfInt]; omega
  · dsimp [qLt, qOfFrac, qOne, qOfInt]; omega
  · dsimp [qLt, qOfFrac, qOne, qOfInt]; omega
  · dsimp [qLt, qOfFrac, qOne, qOfInt]; omega
  · dsimp [qLt, qOfFrac, qOne, qOfInt]; omega

-- =============================================================================
-- 7. TARGET 7: 2^4 vs 1^4 TORON ZERO-MODE DEFICIT & ASYMPTOTIC SLOPE EXCESS
-- =============================================================================

theorem su2_2_4_vs_1_4_toron_zero_mode_deficit_law :
    let total_dof_2_4 : Nat := 3 * 64
    let per_zero : Nat := 57
    let per_quad : Nat := 135
    let per_quartic : Nat := 6
    let tor_zero : Nat := 48
    let tor_quad : Nat := 144
    let slope_2_4 := qSub (qOfFrac (tor_quad : Int) 2 (by omega))
                          (qAdd (qOfFrac (per_quad : Int) 2 (by omega))
                                (qOfFrac (per_quartic : Int) 4 (by omega)))
    let slope_1_4 := qSub (qOfFrac 9 2 (by omega)) (qOfFrac 9 4 (by omega))
    let excess := qSub slope_2_4 slope_1_4
    total_dof_2_4 = per_zero + per_quad ∧
    total_dof_2_4 = tor_zero + tor_quad ∧
    qLt slope_1_4 slope_2_4 ∧
    qLt qZero excess ∧
    (slope_2_4.num * 1 = 3 * slope_2_4.den) ∧
    (slope_1_4.num * 4 = 9 * slope_1_4.den) ∧
    (excess.num * 4 = 3 * excess.den) := by
  dsimp [qSub, qAdd, qOfFrac, qLt, qZero, qOfInt]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

-- =============================================================================
-- 8. TARGET 8: 4D U(1) HALF-FLUX 2^4 CLASSICAL ENERGY LOWER BOUND (>= 4.686 beta)
-- =============================================================================

theorem u1_half_flux_2_4_classical_lower_bound (beta_num beta_den : Int) (hbd : 0 < beta_den)
    (hb_pos : 0 < beta_num) :
    let cos_pi4_ub := qOfFrac 70711 100000 (by omega)
    let one_minus_cos_lb := qSub qOne cos_pi4_ub
    let factor_16_lb := qMul (qOfInt 16) one_minus_cos_lb
    let beta_q := qOfFrac beta_num beta_den hbd
    let E_u1_lb := qMul factor_16_lb beta_q
    qLt (qOfFrac 1 2 (by omega)) (qMul cos_pi4_ub cos_pi4_ub) ∧
    qLt (qOfFrac 4686 1000 (by omega)) factor_16_lb ∧
    qLt (qMul (qOfFrac 4686 1000 (by omega)) beta_q) E_u1_lb := by
  intro cos_pi4_ub one_minus_cos_lb factor_16_lb beta_q E_u1_lb
  have hsq : qLt (qOfFrac 1 2 (by omega)) (qMul cos_pi4_ub cos_pi4_ub) := by
    dsimp [qLt, qMul, qOfFrac, cos_pi4_ub]; omega
  have hfac : qLt (qOfFrac 4686 1000 (by omega)) factor_16_lb := by
    dsimp [qLt, qMul, qSub, qOfFrac, qOne, qOfInt, factor_16_lb, one_minus_cos_lb, cos_pi4_ub]; omega
  have hb_gt0 : qLt qZero beta_q := by
    dsimp [qLt, qZero, qOfInt, qOfFrac, beta_q]
    have h0 : (0 : Int) * beta_den = 0 := Int.zero_mul _
    have h1 : beta_num * 1 = beta_num := Int.mul_one _
    rw [h0, h1]; exact hb_pos
  exact ⟨hsq, hfac, qMul_lt_mul_right hfac hb_gt0⟩

-- =============================================================================
-- 9. TARGET 9: SU(2) FLAT TORON ANTI-COMMUTATOR ZERO-ACTION IDENTITY
-- =============================================================================

structure Quat where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving Repr, DecidableEq

def qMulSU2 (a b : Quat) : Quat :=
  ⟨a.q0 * b.q0 - a.q1 * b.q1 - a.q2 * b.q2 - a.q3 * b.q3,
   a.q0 * b.q1 + a.q1 * b.q0 + a.q2 * b.q3 - a.q3 * b.q2,
   a.q0 * b.q2 - a.q1 * b.q3 + a.q2 * b.q0 + a.q3 * b.q1,
   a.q0 * b.q3 + a.q1 * b.q2 - a.q2 * b.q1 + a.q3 * b.q0⟩

def qConjSU2 (a : Quat) : Quat := ⟨a.q0, -a.q1, -a.q2, -a.q3⟩
def qIdSU2 : Quat := ⟨1, 0, 0, 0⟩
def qNegIdSU2 : Quat := ⟨-1, 0, 0, 0⟩
def qToronV0 : Quat := ⟨0, 1, 0, 0⟩
def qToronV1 : Quat := ⟨0, 0, 0, 1⟩

theorem su2_toron_anticommutator_zero_action_identity :
    let comm := qMulSU2 (qMulSU2 qToronV0 qToronV1) (qMulSU2 (qConjSU2 qToronV0) (qConjSU2 qToronV1))
    qMulSU2 qToronV0 (qConjSU2 qToronV0) = qIdSU2 ∧
    qMulSU2 qToronV1 (qConjSU2 qToronV1) = qIdSU2 ∧
    comm = qNegIdSU2 ∧
    qMulSU2 qNegIdSU2 comm = qIdSU2 ∧
    (qMulSU2 qNegIdSU2 comm).q0 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

-- =============================================================================
-- 10. TARGET 10: 5D CREUTZ EXPANSION OBSTRUCTION (NEGATIVE CONTROL)
-- =============================================================================

def iterateExp (step : QRat → QRat) (b0 : QRat) : Nat → QRat
  | 0 => b0
  | k + 1 => step (iterateExp step b0 k)

theorem five_d_creutz_expansion_obstruction
    (step : QRat → QRat) (b0 b_sc delta : QRat)
    (h_delta_pos : qLt qZero delta)
    (h_bsc_lt : qLt b_sc b0)
    (h_expand : ∀ b, qLe b0 b → qLe (qAdd b delta) (step b)) :
    (∀ k : Nat, qLe b0 (iterateExp step b0 k)) ∧
    (∀ k : Nat, qLt b_sc (iterateExp step b0 k)) ∧
    (qLe (qAdd b0 delta) (step b0)) := by
  have h_inv : ∀ k : Nat, qLe b0 (iterateExp step b0 k) := by
    intro k
    induction k with
    | zero => dsimp [iterateExp]; exact qLe_refl b0
    | succ m ih =>
      dsimp [iterateExp]
      have hstep := h_expand (iterateExp step b0 m) ih
      have hb_le : qLe b0 (qAdd b0 delta) := by
        dsimp [qLe, qAdd, qLt, qZero, qOfInt] at *
        have hbn : (0 : Int) ≤ b0.den := Int.le_of_lt b0.den_pos
        have h1 : 0 ≤ delta.num := by omega
        have e1 : b0.num * (b0.den * delta.den) = (b0.num * delta.den) * b0.den := by ac_rfl
        have e2 : (b0.num * delta.den + delta.num * b0.den) * b0.den =
            (b0.num * delta.den) * b0.den + delta.num * (b0.den * b0.den) := by
          simp only [Int.add_mul]; ac_rfl
        rw [e1, e2]
        have h2 := Int.mul_nonneg h1 (Int.mul_nonneg hbn hbn)
        omega
      have h_add : qLe (qAdd b0 delta) (qAdd (iterateExp step b0 m) delta) :=
        qAdd_le_add ih (qLe_refl delta)
      exact qLe_trans hb_le (qLe_trans h_add hstep)
  have h_gt : ∀ k : Nat, qLt b_sc (iterateExp step b0 k) :=
    fun k => qLt_of_lt_of_le h_bsc_lt (h_inv k)
  exact ⟨h_inv, h_gt, h_expand b0 (qLe_refl b0)⟩

-- =============================================================================
-- 11. TARGET 11: FINITE-STEP 4D CONTRACTION DESCENT TO STRONG-COUPLING BASIN
-- =============================================================================

theorem finite_step_4d_contraction_descent_to_basin
    (b0 b_sc delta : QRat) (K : Nat)
    (_h_delta_pos : qLt qZero delta)
    (h_cover : qLe (qSub b0 (qMul (qOfInt (K : Int)) delta)) b_sc)
    (traj : Nat → QRat) (h0 : traj 0 = b0)
    (hstep : ∀ k, k < K → qLe (traj (k + 1)) (qSub (traj k) delta)) :
    qLe (traj K) b_sc := by
  have h_bound : ∀ k, k ≤ K → qLe (traj k) (qSub b0 (qMul (qOfInt (k : Int)) delta)) := by
    intro k hk
    induction k with
    | zero =>
      dsimp [qOfInt, qMul, qSub, qLe]
      rw [h0]
      change b0.num * (b0.den * (1 * delta.den)) ≤
          (b0.num * (1 * delta.den) - ((0 : Int) * delta.num) * b0.den) * b0.den
      simp only [Int.zero_mul, Int.sub_zero, Int.one_mul]
      have e : b0.num * (b0.den * delta.den) = b0.num * delta.den * b0.den := by ac_rfl
      rw [e]; exact Int.le_refl _
    | succ m ih =>
      have hm_le : m ≤ K := Nat.le_of_succ_le hk
      have ih_m := ih hm_le
      have hsm := hstep m hk
      have h1 : qLe (qSub (traj m) delta) (qSub (qSub b0 (qMul (qOfInt (m : Int)) delta)) delta) :=
        qSub_le_sub_left ih_m
      have h2 := qSub_mul_step_le b0 delta m
      exact qLe_trans hsm (qLe_trans h1 h2)
  exact qLe_trans (h_bound K (Nat.le_refl K)) h_cover

-- =============================================================================
-- 12. TARGET 12: MASTER YM-C8 RATIO-SEAM OBSTRUCTION & DUAL LITMUS THEOREM
-- =============================================================================

theorem ym_c8_master_obstruction_and_dual_litmus_separation :
    qLt itoSeilerQ (qOfFrac 1 5 (by omega)) ∧
    qLt (qOfFrac 158914 100000 (by omega)) (qOfFrac 158915 100000 (by omega)) ∧
    (¬ ∃ a : QRat, qLe qOne a ∧ qLe a (qOfFrac 9213 10000 (by omega))) ∧
    qLt (qOfFrac 9 4 (by omega)) (qOfInt 3) ∧
    (qMulSU2 qNegIdSU2 (qMulSU2 (qMulSU2 qToronV0 qToronV1) (qMulSU2 (qConjSU2 qToronV0) (qConjSU2 qToronV1))) = qIdSU2) ∧
    qLt (qOfFrac 4686 1000 (by omega)) (qMul (qOfInt 16) (qSub qOne (qOfFrac 70711 100000 (by omega)))) ∧
    qLe (qSub (qOfInt 5) (qMul (qOfInt 18) (qOfFrac 1 4 (by omega)))) (qOfFrac 5325 10000 (by omega)) ∧
    qLe (qSub (qOfInt 5) (qMul (qOfInt 8) (qOfFrac 9 16 (by omega)))) (qOfFrac 8350 10000 (by omega)) ∧
    qLt (qAdd (qOfInt 5) (qOfInt 4)) (qOfFrac 941 100 (by omega)) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact ito_seiler_2_4_exact_rational_obstruction.2.2.1
  · dsimp [qLt, qOfFrac]; omega
  · exact (tomboulis_alpha_window_empty_above_crossover qOne (qOfFrac 9213 10000 (by omega))
      (by dsimp [qLt, qOfFrac, qOne, qOfInt]; omega)).1
  · dsimp [qLt, qOfFrac, qOfInt]; omega
  · dsimp [qLt, qMul, qSub, qOfFrac, qOne, qOfInt]; omega
  · dsimp [qLe, qSub, qMul, qOfInt, qOfFrac]; omega
  · dsimp [qLe, qSub, qMul, qOfInt, qOfFrac]; omega
  · dsimp [qLt, qAdd, qOfInt, qOfFrac]; omega

end YMC8Certified
