/-
Zero-Mathlib Lean v4.34.1 Kernel Checker for Guth-Maynard 30/13 Stage 5 Branch R4 (v2):
1. All-(a, r, q) prime-power inequality: (a+1)(a+r*rq) - (a+r)(a+rq) = a*(r-1)*(rq-1) >= 0,
   whence C(a+r-1, a)^q <= C(a+r^q-1, a) and d_r(n)^q <= d_{r^q}(n) for all n, r, q >= 1.
2. Exact finite-n b_n bounds near z = 2 * T_1^{1/100}:
   unique e=1 on (z, 2z], |b_n| <= min(d_2(n)/2, floor(n/z)).
3. Universal Int sliver exponent identities, continuous-sigma convex tangent identity
   theta(p/q) >= theta(pm/qm) + theta'(pm/qm)*(p/q - pm/qm) (residual 600*(p*qm - pm*q)^2 >= 0),
   k=4/k=3 direct overlap for sigma >= 42/55 and Component 3 spill coverage for sigma >= 39/50.
4. Updated continuum-certified RatEx / Nat certificate checker.
Zero sorry, zero native_decide, zero omega, zero exclamation marks outside !=.
-/

namespace GmStage5R4V2Checker

structure RatEx where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr, DecidableEq

def RatEx.mkPos (n : Int) (d : Nat) (h : 0 < d) : RatEx :=
  ⟨n, d, h⟩

def RatEx.ofInt (n : Int) : RatEx :=
  ⟨n, 1, by decide⟩

def RatEx.add (a b : RatEx) : RatEx :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatEx.sub (a b : RatEx) : RatEx :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatEx.mul (a b : RatEx) : RatEx :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatEx.eqB (a b : RatEx) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def RatEx.leB (a b : RatEx) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def RatEx.ltB (a b : RatEx) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

-- ---------------------------------------------------------------------------
-- 1. All-(a, r, q) Prime-Power Divisor Inequality: d_r(n)^q <= d_{r^q}(n)
-- ---------------------------------------------------------------------------

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
      have hn : 0 ≤ -x := Int.neg_nonneg.mpr h
      rw [← Int.neg_mul_neg x x]
      exact Int.mul_nonneg hn hn

theorem prime_power_step_mul_int (a r rq : Int) :
    (a + 1) * (a + r * rq) - (a + r) * (a + rq) = a * ((r - 1) * (rq - 1)) := by
  have h1 : (a + 1) * (a + r * rq) = a * a + a * (r * rq) + a + r * rq := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
    ac_rfl
  have h2 : (a + r) * (a + rq) = a * a + (a * rq + a * r + r * rq) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r a]
    ac_rfl
  have h3 : a * ((r - 1) * (rq - 1)) = a * (r * rq) - a * rq - a * r + a := by
    have hp : (r - 1) * (rq - 1) = r * rq - rq - r + 1 := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add]
      have hm1 : (-1 : Int) * (-1 : Int) = 1 := by decide
      rw [Int.mul_neg, Int.neg_mul, Int.mul_one, Int.one_mul, hm1]
      simp only [Int.sub_eq_add_neg]
      ac_rfl
    rw [hp]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one]
  rw [h1, h2, h3]
  simp only [Int.sub_eq_add_neg, Int.neg_add]
  have k1 : a * a + -(a * a) = 0 := Int.add_right_neg (a * a)
  have k2 : r * rq + -(r * rq) = 0 := Int.add_right_neg (r * rq)
  have hre : a * a + a * (r * rq) + a + r * rq + (-(a * a) + (-(a * rq) + -(a * r) + -(r * rq))) =
      (a * a + -(a * a)) + (r * rq + -(r * rq)) + (a * (r * rq) + -(a * rq) + -(a * r) + a) := by ac_rfl
  rw [hre, k1, k2, Int.zero_add, Int.zero_add]

theorem prime_power_step_mul_nat (a r rq : Nat) (hr : 1 ≤ r) (hrq : 1 ≤ rq) :
    (a + r) * (a + rq) ≤ (a + 1) * (a + r * rq) := by
  have ha : (0 : Int) ≤ (a : Int) := Int.natCast_nonneg a
  have hr1 : (0 : Int) ≤ (r : Int) - 1 := Int.sub_nonneg.mpr (Int.ofNat_le.mpr hr)
  have hrq1 : (0 : Int) ≤ (rq : Int) - 1 := Int.sub_nonneg.mpr (Int.ofNat_le.mpr hrq)
  have hnn : 0 ≤ (a : Int) * (((r : Int) - 1) * ((rq : Int) - 1)) :=
    Int.mul_nonneg ha (Int.mul_nonneg hr1 hrq1)
  rw [← prime_power_step_mul_int (a : Int) (r : Int) (rq : Int)] at hnn
  have hle : ((a : Int) + (r : Int)) * ((a : Int) + (rq : Int)) ≤
      ((a : Int) + 1) * ((a : Int) + (r : Int) * (rq : Int)) := Int.sub_nonneg.mp hnn
  have hcast : (((a + r) * (a + rq) : Nat) : Int) ≤ (((a + 1) * (a + r * rq) : Nat) : Int) := by
    simpa [Int.natCast_add, Int.natCast_mul] using hle
  exact Int.ofNat_le.mp hcast

theorem prime_power_step_id_int (a k : Int) :
    (a + 1) * (a + k * k) - (a + k) * (a + k) = a * ((k - 1) * (k - 1)) :=
  prime_power_step_mul_int a k k

theorem prime_power_step_nat (a k : Nat) (hk : 1 ≤ k) :
    (a + k) * (a + k) ≤ (a + 1) * (a + k * k) :=
  prime_power_step_mul_nat a k k hk hk

theorem choose_mul_succ (n k : Nat) :
    (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => decide
      | succ k' => simp [natChoose]
  | succ n ih =>
      change (k + 1) * (natChoose (n + 1) k + natChoose (n + 1) (k + 1)) =
        (n + 1 + 1) * natChoose (n + 1) k
      rw [Nat.mul_add, ih k]
      cases k with
      | zero =>
          have h0 : natChoose (n + 1) 0 = 1 := rfl
          have hn0 : natChoose n 0 = 1 := by cases n <;> rfl
          rw [h0, hn0]
          ac_rfl
      | succ k' =>
          have ih2 := ih k'
          have hdef : natChoose (n + 1) (k' + 1) = natChoose n k' + natChoose n (k' + 1) := rfl
          have hexp : (k' + 1 + 1) * natChoose (n + 1) (k' + 1) =
              (k' + 1) * natChoose (n + 1) (k' + 1) + natChoose (n + 1) (k' + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hexp, ih2]
          have hl : (n + 1) * natChoose n k' + natChoose (n + 1) (k' + 1) + (n + 1) * natChoose n (k' + 1) =
              (n + 1) * (natChoose n k' + natChoose n (k' + 1)) + natChoose (n + 1) (k' + 1) := by
            rw [Nat.mul_add (n + 1)]
            ac_rfl
          rw [hl, ← hdef]
          rw [Nat.add_mul (n + 1) 1 (natChoose (n + 1) (k' + 1)), Nat.one_mul]

theorem choose_mul_le_choose_prod (r rq : Nat) (hr : 1 ≤ r) (hrq : 1 ≤ rq) (a : Nat) :
    natChoose (a + r - 1) a * natChoose (a + rq - 1) a ≤ natChoose (a + r * rq - 1) a := by
  have hrrq : 1 ≤ r * rq := Nat.mul_pos hr hrq
  induction a with
  | zero => simp [natChoose]
  | succ a ih =>
      have hr_sub : a + r = (a + r - 1) + 1 := by
        have hle : 1 ≤ a + r := Nat.le_trans hr (Nat.le_add_left r a)
        exact (Nat.sub_add_cancel hle).symm
      have hrq_sub : a + rq = (a + rq - 1) + 1 := by
        have hle : 1 ≤ a + rq := Nat.le_trans hrq (Nat.le_add_left rq a)
        exact (Nat.sub_add_cancel hle).symm
      have hrrq_sub : a + r * rq = (a + r * rq - 1) + 1 := by
        have hle : 1 ≤ a + r * rq := Nat.le_trans hrrq (Nat.le_add_left (r * rq) a)
        exact (Nat.sub_add_cancel hle).symm
      have ha1 : a + 1 + r - 1 = a + r := by
        have hre : a + 1 + r = a + r + 1 := by ac_rfl
        rw [hre, Nat.add_sub_cancel]
      have ha2 : a + 1 + rq - 1 = a + rq := by
        have hre : a + 1 + rq = a + rq + 1 := by ac_rfl
        rw [hre, Nat.add_sub_cancel]
      have ha3 : a + 1 + r * rq - 1 = a + r * rq := by
        have hre : a + 1 + r * rq = a + r * rq + 1 := by ac_rfl
        rw [hre, Nat.add_sub_cancel]
      rw [ha1, ha2, ha3]
      have h_lhs : ((a + 1) * (a + 1)) * (natChoose (a + r) (a + 1) * natChoose (a + rq) (a + 1)) =
          ((a + r) * (a + rq)) * (natChoose (a + r - 1) a * natChoose (a + rq - 1) a) := by
        have hc1 : (a + 1) * natChoose (a + r) (a + 1) = (a + r) * natChoose (a + r - 1) a := by
          conv => lhs; rw [hr_sub]
          rw [choose_mul_succ (a + r - 1) a, ← hr_sub]
        have hc2 : (a + 1) * natChoose (a + rq) (a + 1) = (a + rq) * natChoose (a + rq - 1) a := by
          conv => lhs; rw [hrq_sub]
          rw [choose_mul_succ (a + rq - 1) a, ← hrq_sub]
        have hre1 : ((a + 1) * (a + 1)) * (natChoose (a + r) (a + 1) * natChoose (a + rq) (a + 1)) =
            ((a + 1) * natChoose (a + r) (a + 1)) * ((a + 1) * natChoose (a + rq) (a + 1)) := by ac_rfl
        have hre2 : ((a + r) * (a + rq)) * (natChoose (a + r - 1) a * natChoose (a + rq - 1) a) =
            ((a + r) * natChoose (a + r - 1) a) * ((a + rq) * natChoose (a + rq - 1) a) := by ac_rfl
        rw [hre1, hre2, hc1, hc2]
      have h_rhs : ((a + 1) * (a + 1)) * natChoose (a + r * rq) (a + 1) =
          ((a + 1) * (a + r * rq)) * natChoose (a + r * rq - 1) a := by
        have hc : (a + 1) * natChoose (a + r * rq) (a + 1) = (a + r * rq) * natChoose (a + r * rq - 1) a := by
          conv => lhs; rw [hrrq_sub]
          rw [choose_mul_succ (a + r * rq - 1) a, ← hrrq_sub]
        rw [Nat.mul_assoc (a + 1) (a + 1) (natChoose (a + r * rq) (a + 1)), hc]
        ac_rfl
      have h_step := Nat.mul_le_mul (prime_power_step_mul_nat a r rq hr hrq) ih
      have h_comb : ((a + 1) * (a + 1)) * (natChoose (a + r) (a + 1) * natChoose (a + rq) (a + 1)) ≤
          ((a + 1) * (a + 1)) * natChoose (a + r * rq) (a + 1) := by
        rw [h_lhs, h_rhs]
        exact h_step
      have h_pos : 0 < (a + 1) * (a + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos a)
      exact Nat.le_of_mul_le_mul_left h_comb h_pos

theorem natChoose_lt_zero (n k : Nat) (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => exact absurd h (Nat.lt_irrefl 0)
      | succ k' => rfl
  | succ n ih =>
      cases k with
      | zero => exact absurd h (Nat.not_lt_zero _)
      | succ k' =>
          have h1 : n < k' := Nat.lt_of_succ_lt_succ h
          have h2 : n < k' + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k')
          change natChoose n k' + natChoose n (k' + 1) = 0
          rw [ih k' h1, ih (k' + 1) h2]

theorem natChoose_self (a : Nat) : natChoose a a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
      change natChoose a a + natChoose a (a + 1) = 1
      rw [ih, natChoose_lt_zero a (a + 1) (Nat.lt_succ_self a)]

theorem choose_sq_le_choose_sq_k (k : Nat) (hk : 1 ≤ k) (a : Nat) :
    natChoose (a + k - 1) a * natChoose (a + k - 1) a ≤ natChoose (a + k * k - 1) a :=
  choose_mul_le_choose_prod k k hk hk a

theorem choose_pow_le_choose_pow_r (r q : Nat) (hr : 1 ≤ r) (a : Nat) :
    (natChoose (a + r - 1) a) ^ q ≤ natChoose (a + r ^ q - 1) a := by
  induction q with
  | zero =>
      simp only [Nat.pow_zero, Nat.add_sub_cancel, natChoose_self]
      exact Nat.le_refl 1
  | succ q ih =>
      have hrq : 1 ≤ r ^ q := Nat.pow_pos hr
      have hpow : (natChoose (a + r - 1) a) ^ (q + 1) =
          (natChoose (a + r - 1) a) ^ q * natChoose (a + r - 1) a := Nat.pow_succ _ q
      rw [hpow]
      have hmul := Nat.mul_le_mul_right (natChoose (a + r - 1) a) ih
      have hstep := choose_mul_le_choose_prod (r ^ q) r hrq hr a
      have hpow_r : r ^ (q + 1) = r ^ q * r := Nat.pow_succ r q
      rw [hpow_r]
      exact Nat.le_trans hmul hstep

theorem mult_prod_sq_le (f g : Nat → Nat) (hfg : ∀ a, f a * f a ≤ g a) (exps : List Nat) :
    (exps.map f).prod * (exps.map f).prod ≤ (exps.map g).prod := by
  induction exps with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons]
      have hre : (f a * (rest.map f).prod) * (f a * (rest.map f).prod) =
          (f a * f a) * ((rest.map f).prod * (rest.map f).prod) := by ac_rfl
      rw [hre]
      exact Nat.mul_le_mul (hfg a) ih

theorem dk_prod_sq_le_dk2 (k : Nat) (hk : 1 ≤ k) (exps : List Nat) :
    (exps.map (fun a => natChoose (a + k - 1) a)).prod *
      (exps.map (fun a => natChoose (a + k - 1) a)).prod ≤
        (exps.map (fun a => natChoose (a + k * k - 1) a)).prod :=
  mult_prod_sq_le (fun a => natChoose (a + k - 1) a) (fun a => natChoose (a + k * k - 1) a)
    (choose_sq_le_choose_sq_k k hk) exps

theorem mult_prod_pow_le (f g : Nat → Nat) (q : Nat) (hfg : ∀ a, (f a) ^ q ≤ g a) (exps : List Nat) :
    ((exps.map f).prod) ^ q ≤ (exps.map g).prod := by
  induction exps with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, Nat.mul_pow]
      exact Nat.mul_le_mul (hfg a) ih

theorem dk_prod_pow_le_dkq (r q : Nat) (hr : 1 ≤ r) (exps : List Nat) :
    ((exps.map (fun a => natChoose (a + r - 1) a)).prod) ^ q ≤
        (exps.map (fun a => natChoose (a + r ^ q - 1) a)).prod :=
  mult_prod_pow_le (fun a => natChoose (a + r - 1) a) (fun a => natChoose (a + r ^ q - 1) a) q
    (choose_pow_le_choose_pow_r r q hr) exps

-- ---------------------------------------------------------------------------
-- 2. Exact Finite-n b_n Edge & Divisor Bounds
-- ---------------------------------------------------------------------------

theorem bn_near_z_unique_divisor (n z e : Nat)
    (hn_hi : n ≤ 2 * z) (he_pos : 1 ≤ e) (he_lt : e * z < n) : e = 1 := by
  cases e with
  | zero => contradiction
  | succ e' =>
      cases e' with
      | zero => rfl
      | succ e'' =>
          have h2 : 2 ≤ e'' + 2 := Nat.le_add_left 2 e''
          have hmul : 2 * z ≤ (e'' + 2) * z := Nat.mul_le_mul_right z h2
          have hlt : 2 * z < n := Nat.lt_of_le_of_lt hmul he_lt
          exact False.elim (Nat.lt_irrefl (2 * z) (Nat.lt_of_lt_of_le hlt hn_hi))

theorem min_le_half_sum (a b : Nat) : 2 * Nat.min a b ≤ a + b := by
  have h1 : Nat.min a b ≤ a := Nat.min_le_left a b
  have h2 : Nat.min a b ≤ b := Nat.min_le_right a b
  have hsum : Nat.min a b + Nat.min a b ≤ a + b := Nat.add_le_add h1 h2
  have h2m : 2 * Nat.min a b = Nat.min a b + Nat.min a b := by rw [Nat.two_mul]
  rw [h2m]
  exact hsum

theorem bn_div_bound (n z count_lt : Nat) (hz : 0 < z) (h_lt : count_lt * z < n) :
    count_lt ≤ n / z := by
  have hle : count_lt * z < (n / z + 1) * z := by
    have hm : n % z < z := Nat.mod_lt n hz
    have hdm : n = n / z * z + n % z := by
      rw [Nat.mul_comm (n / z) z]
      exact (Nat.div_add_mod n z).symm
    have hn_lt : n < (n / z + 1) * z := by
      rw [Nat.add_mul, Nat.one_mul]
      conv => lhs; rw [hdm]
      exact Nat.add_lt_add_left hm (n / z * z)
    exact Nat.lt_trans h_lt hn_lt
  have hlt2 : count_lt < n / z + 1 := Nat.lt_of_mul_lt_mul_right hle
  exact Nat.le_of_lt_succ hlt2

-- ---------------------------------------------------------------------------
-- 3. Universal Int Sliver Exponent & Continuous-Sigma Convexity Identities
-- ---------------------------------------------------------------------------

def qEval (c20 c11 c02 n d : Int) : Int :=
  c20 * (n * n) + c11 * (n * d) + c02 * (d * d)

theorem qEval_add (a1 b1 c1 a2 b2 c2 n d : Int) :
    qEval a1 b1 c1 n d + qEval a2 b2 c2 n d = qEval (a1 + a2) (b1 + b2) (c1 + c2) n d := by
  unfold qEval
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  ac_rfl

theorem qEval_sub (a1 b1 c1 a2 b2 c2 n d : Int) :
    qEval a1 b1 c1 n d - qEval a2 b2 c2 n d = qEval (a1 - a2) (b1 - b2) (c1 - c2) n d := by
  unfold qEval
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.neg_add]
  ac_rfl

theorem qEval_smul (k a b c n d : Int) :
    k * qEval a b c n d = qEval (k * a) (k * b) (k * c) n d := by
  unfold qEval
  rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

private theorem mul4_comm_mid (a x b y : Int) : (a * x) * (b * y) = (a * b) * (x * y) := by
  calc
    (a * x) * (b * y) = a * (x * (b * y)) := Int.mul_assoc a x (b * y)
    _ = a * ((x * b) * y) := by rw [Int.mul_assoc x b y]
    _ = a * ((b * x) * y) := by rw [Int.mul_comm x b]
    _ = a * (b * (x * y)) := by rw [Int.mul_assoc b x y]
    _ = (a * b) * (x * y) := (Int.mul_assoc a b (x * y)).symm

theorem lin_mul_lin (a b c e n d : Int) :
    (a * d + b * n) * (c * d + e * n) = qEval (b * e) (a * e + b * c) (a * c) n d := by
  unfold qEval
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  rw [mul4_comm_mid a d c d, mul4_comm_mid a d e n, mul4_comm_mid b n c d, mul4_comm_mid b n e n]
  rw [Int.mul_comm d n, Int.add_mul (a * e) (b * c) (n * d)]
  ac_rfl

theorem hm_single_interval_vs_gm_thresh (n d : Int)
    (h_lo : 18 * d ≤ 25 * n) :
    (3 * d + 5 * n) ≤ 15 * (2 * n - d) := by
  have hdiff : 15 * (2 * n - d) - (3 * d + 5 * n) = 25 * n - 18 * d := by
    rw [Int.mul_sub, ← Int.mul_assoc 15 2 n]
    have h30 : (15 * 2 : Int) = 30 := by decide
    rw [h30, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    have hr : 30 * n + -(15 * d) + (-(3 * d) + -(5 * n)) =
        (30 * n + -(5 * n)) + (-(15 * d) + -(3 * d)) := by ac_rfl
    rw [hr]
    have hn : 30 * n + -(5 * n) = 25 * n := by
      rw [← Int.neg_mul, ← Int.add_mul]; rfl
    have hd2 : -(15 * d) + -(3 * d) = -(18 * d) := by
      have h18 : (-15 + -3 : Int) = -18 := by decide
      rw [← Int.neg_mul, ← Int.neg_mul, ← Int.add_mul, h18, Int.neg_mul]
    rw [hn, hd2, ← Int.sub_eq_add_neg]
  have hnn : 0 ≤ 25 * n - 18 * d := Int.sub_nonneg.mpr h_lo
  rw [← hdiff] at hnn
  exact Int.sub_nonneg.mp hnn

/--
Continuous-sigma convexity tangent bound for theta(s) = 15*(1-s)/(3+5*s):
At s = p/q and m = pm/qm (with q, qm > 0, 3*q + 5*p > 0, 3*qm + 5*pm > 0),
theta(s) >= theta(m) + theta'(m)*(s - m) holds universally, with exact positive residual
600 * (p * qm - pm * q)^2 after clearing positive denominators q * (3q+5p) * (3qm+5pm)^2.
-/
theorem theta_convex_tangent_int (p q pm qm : Int) :
    (15 * (qm - pm) * (3 * qm + 5 * pm) * q - 120 * qm * (p * qm - pm * q)) * (3 * q + 5 * p) ≤
      15 * (q - p) * q * (3 * qm + 5 * pm) * (3 * qm + 5 * pm) := by
  have h1 : 15 * (q - p) * (3 * qm + 5 * pm) - 15 * (qm - pm) * (3 * q + 5 * p) =
      -120 * (p * qm - pm * q) := by
    have ha : 15 * (q - p) * (3 * qm + 5 * pm) =
        45 * (q * qm) + 75 * (q * pm) - 45 * (p * qm) - 75 * (p * pm) := by
      rw [Int.mul_assoc 15 (q - p) (3 * qm + 5 * pm), Int.sub_mul, Int.mul_sub 15]
      rw [Int.mul_add q, Int.mul_add p, Int.mul_add 15, Int.mul_add 15]
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      have h45 : (15 * 3 : Int) = 45 := by decide
      have h75 : (15 * 5 : Int) = 75 := by decide
      have t1 : 15 * (q * (3 * qm)) = 45 * (q * qm) := by
        have r : 15 * (q * (3 * qm)) = (15 * 3) * (q * qm) := by ac_rfl
        rw [r, h45]
      have t2 : 15 * (q * (5 * pm)) = 75 * (q * pm) := by
        have r : 15 * (q * (5 * pm)) = (15 * 5) * (q * pm) := by ac_rfl
        rw [r, h75]
      have t3 : 15 * (p * (3 * qm)) = 45 * (p * qm) := by
        have r : 15 * (p * (3 * qm)) = (15 * 3) * (p * qm) := by ac_rfl
        rw [r, h45]
      have t4 : 15 * (p * (5 * pm)) = 75 * (p * pm) := by
        have r : 15 * (p * (5 * pm)) = (15 * 5) * (p * pm) := by ac_rfl
        rw [r, h75]
      rw [t1, t2, t3, t4]
      ac_rfl
    have hb : 15 * (qm - pm) * (3 * q + 5 * p) =
        45 * (q * qm) + 75 * (p * qm) - 45 * (q * pm) - 75 * (p * pm) := by
      rw [Int.mul_assoc 15 (qm - pm) (3 * q + 5 * p), Int.sub_mul, Int.mul_sub 15]
      rw [Int.mul_add qm, Int.mul_add pm, Int.mul_add 15, Int.mul_add 15]
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      have h45 : (15 * 3 : Int) = 45 := by decide
      have h75 : (15 * 5 : Int) = 75 := by decide
      have t1 : 15 * (qm * (3 * q)) = 45 * (q * qm) := by
        have r : 15 * (qm * (3 * q)) = (15 * 3) * (q * qm) := by ac_rfl
        rw [r, h45]
      have t2 : 15 * (qm * (5 * p)) = 75 * (p * qm) := by
        have r : 15 * (qm * (5 * p)) = (15 * 5) * (p * qm) := by ac_rfl
        rw [r, h75]
      have t3 : 15 * (pm * (3 * q)) = 45 * (q * pm) := by
        have r : 15 * (pm * (3 * q)) = (15 * 3) * (q * pm) := by ac_rfl
        rw [r, h45]
      have t4 : 15 * (pm * (5 * p)) = 75 * (p * pm) := by
        have r : 15 * (pm * (5 * p)) = (15 * 5) * (p * pm) := by ac_rfl
        rw [r, h75]
      rw [t1, t2, t3, t4]
      ac_rfl
    rw [ha, hb]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have k1 : 45 * (q * qm) + -(45 * (q * qm)) = 0 := Int.add_right_neg _
    have k2 : -(75 * (p * pm)) + 75 * (p * pm) = 0 := Int.add_left_neg _
    have c1 : 75 * (q * pm) + 45 * (q * pm) = 120 * (q * pm) := by
      have d : (75 + 45 : Int) = 120 := by decide
      rw [← Int.add_mul, d]
    have c2 : -(45 * (p * qm)) + -(75 * (p * qm)) = -(120 * (p * qm)) := by
      have d : (-45 + -75 : Int) = -120 := by decide
      rw [← Int.neg_mul, ← Int.neg_mul, ← Int.add_mul, d, Int.neg_mul]
    have hr : 45 * (q * qm) + 75 * (q * pm) + -(45 * (p * qm)) + -(75 * (p * pm)) +
        (-(45 * (q * qm)) + -(75 * (p * qm)) + 45 * (q * pm) + 75 * (p * pm)) =
        (45 * (q * qm) + -(45 * (q * qm))) + (-(75 * (p * pm)) + 75 * (p * pm)) +
        (75 * (q * pm) + 45 * (q * pm)) + (-(45 * (p * qm)) + -(75 * (p * qm))) := by ac_rfl
    rw [hr, k1, k2, Int.zero_add, Int.zero_add, c1, c2]
    have hm120 : (-120 : Int) = -(120 : Int) := by decide
    rw [hm120, Int.neg_mul, Int.mul_add 120, Int.mul_neg 120, Int.neg_add, Int.neg_neg, Int.mul_comm pm q, Int.add_comm]
  have hdiff :
      15 * (q - p) * q * (3 * qm + 5 * pm) * (3 * qm + 5 * pm) -
        (15 * (qm - pm) * (3 * qm + 5 * pm) * q - 120 * qm * (p * qm - pm * q)) * (3 * q + 5 * p) =
      600 * ((p * qm - pm * q) * (p * qm - pm * q)) := by
    have hL : (15 * (qm - pm) * (3 * qm + 5 * pm) * q - 120 * qm * (p * qm - pm * q)) * (3 * q + 5 * p) =
        15 * (qm - pm) * (3 * q + 5 * p) * q * (3 * qm + 5 * pm) -
          120 * (p * qm - pm * q) * (qm * (3 * q + 5 * p)) := by
      rw [Int.sub_mul]
      have ha : 15 * (qm - pm) * (3 * qm + 5 * pm) * q * (3 * q + 5 * p) =
          15 * (qm - pm) * (3 * q + 5 * p) * q * (3 * qm + 5 * pm) := by ac_rfl
      have hb : 120 * qm * (p * qm - pm * q) * (3 * q + 5 * p) =
          120 * (p * qm - pm * q) * (qm * (3 * q + 5 * p)) := by ac_rfl
      rw [ha, hb]
    have hR : 15 * (q - p) * q * (3 * qm + 5 * pm) * (3 * qm + 5 * pm) =
        15 * (q - p) * (3 * qm + 5 * pm) * q * (3 * qm + 5 * pm) := by ac_rfl
    rw [hL, hR]
    have hcomb :
        15 * (q - p) * (3 * qm + 5 * pm) * q * (3 * qm + 5 * pm) -
          (15 * (qm - pm) * (3 * q + 5 * p) * q * (3 * qm + 5 * pm) -
            120 * (p * qm - pm * q) * (qm * (3 * q + 5 * p))) =
        (15 * (q - p) * (3 * qm + 5 * pm) - 15 * (qm - pm) * (3 * q + 5 * p)) *
            (q * (3 * qm + 5 * pm)) +
          120 * (p * qm - pm * q) * (qm * (3 * q + 5 * p)) := by
      have ha1 : 15 * (q - p) * (3 * qm + 5 * pm) * (q * (3 * qm + 5 * pm)) =
          15 * (q - p) * (3 * qm + 5 * pm) * q * (3 * qm + 5 * pm) := by ac_rfl
      have ha2 : 15 * (qm - pm) * (3 * q + 5 * p) * (q * (3 * qm + 5 * pm)) =
          15 * (qm - pm) * (3 * q + 5 * p) * q * (3 * qm + 5 * pm) := by ac_rfl
      rw [Int.sub_mul, ha1, ha2]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      ac_rfl
    rw [hcomb, h1]
    have hqm : qm * (3 * q + 5 * p) - q * (3 * qm + 5 * pm) = 5 * (p * qm - pm * q) := by
      rw [Int.mul_add, Int.mul_add]
      have t1 : qm * (3 * q) = 3 * (q * qm) := by ac_rfl
      have t2 : q * (3 * qm) = 3 * (q * qm) := by ac_rfl
      have t3 : qm * (5 * p) = 5 * (p * qm) := by ac_rfl
      have t4 : q * (5 * pm) = 5 * (pm * q) := by ac_rfl
      rw [t1, t2, t3, t4]
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      have hk : 3 * (q * qm) + -(3 * (q * qm)) = 0 := Int.add_right_neg _
      have hr : 3 * (q * qm) + 5 * (p * qm) + (-(3 * (q * qm)) + -(5 * (pm * q))) =
          (3 * (q * qm) + -(3 * (q * qm))) + (5 * (p * qm) + -(5 * (pm * q))) := by ac_rfl
      rw [hr, hk, Int.zero_add, ← Int.mul_neg, ← Int.mul_add]
    have hfac : -120 * (p * qm - pm * q) * (q * (3 * qm + 5 * pm)) +
          120 * (p * qm - pm * q) * (qm * (3 * q + 5 * p)) =
        120 * (p * qm - pm * q) * (qm * (3 * q + 5 * p) - q * (3 * qm + 5 * pm)) := by
      have hm120 : (-120 : Int) = -(120 : Int) := by decide
      have hs : 120 * (p * qm - pm * q) * (qm * (3 * q + 5 * p) - q * (3 * qm + 5 * pm)) =
          120 * (p * qm - pm * q) * (qm * (3 * q + 5 * p)) -
            120 * (p * qm - pm * q) * (q * (3 * qm + 5 * pm)) :=
        Int.mul_sub _ _ _
      rw [hs, hm120, Int.neg_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      exact Int.add_comm _ _
    rw [hfac, hqm]
    have h600 : (120 * 5 : Int) = 600 := by decide
    have hass : 120 * (p * qm - pm * q) * (5 * (p * qm - pm * q)) =
        (120 * 5) * ((p * qm - pm * q) * (p * qm - pm * q)) := by ac_rfl
    rw [hass, h600]
  have hnn : 0 ≤ 600 * ((p * qm - pm * q) * (p * qm - pm * q)) :=
    Int.mul_nonneg (by decide) (int_sq_nonneg _)
  rw [← hdiff] at hnn
  exact Int.sub_nonneg.mp hnn

-- ---------------------------------------------------------------------------
-- 3b. Continuous-sigma Zero-Gap Overlap Theorems on [7/10, 8/10] (Zero-Mathlib)
-- ---------------------------------------------------------------------------

theorem mvt_ratio_ge_five_fourths (p q : Int) (h_upper : 4 * p ≤ 3 * q) :
    5 * 8 * (5 * p - 3 * q) ≤ 4 * 15 * (2 * p - q) := by
  have hdiff : 4 * 15 * (2 * p - q) - 5 * 8 * (5 * p - 3 * q) = 20 * (3 * q - 4 * p) := by
    have hr1 : 4 * 15 * (2 * p - q) = 120 * p - 60 * q := by
      have ha : (4 * 15 * 2 : Int) = 120 := by decide
      have hb : (4 * 15 : Int) = 60 := by decide
      rw [Int.mul_sub, ← Int.mul_assoc (4 * 15) 2 p, ha, hb]
    have hr2 : 5 * 8 * (5 * p - 3 * q) = 200 * p - 120 * q := by
      have ha : (5 * 8 * 5 : Int) = 200 := by decide
      have hb : (5 * 8 * 3 : Int) = 120 := by decide
      rw [Int.mul_sub, ← Int.mul_assoc (5 * 8) 5 p, ha, ← Int.mul_assoc (5 * 8) 3 q, hb]
    have hr3 : 20 * (3 * q - 4 * p) = 60 * q - 80 * p := by
      have h60 : (20 * 3 : Int) = 60 := by decide
      have h80 : (20 * 4 : Int) = 80 := by decide
      rw [Int.mul_sub, ← Int.mul_assoc, h60, ← Int.mul_assoc, h80]
    rw [hr1, hr2, hr3]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have hkillp : 120 * p + -(200 * p) = -(80 * p) := by
      have h80 : (120 + -200 : Int) = -80 := by decide
      rw [← Int.neg_mul, ← Int.add_mul, h80, Int.neg_mul]
    have hkillq : -(60 * q) + 120 * q = 60 * q := by
      have h60 : (-60 + 120 : Int) = 60 := by decide
      rw [← Int.neg_mul, ← Int.add_mul, h60]
    have hre : 120 * p + -(60 * q) + (-(200 * p) + 120 * q) =
        (120 * p + -(200 * p)) + (-(60 * q) + 120 * q) := by ac_rfl
    rw [hre, hkillp, hkillq, Int.add_comm]
  have hnn : 0 ≤ 20 * (3 * q - 4 * p) :=
    Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr h_upper)
  rw [← hdiff] at hnn
  exact Int.sub_nonneg.mp hnn

theorem hm_ratio_ge_five_fourths (p q : Int) (h_lower : 3 * q ≤ 4 * p) :
    5 * 8 * (5 * p - 3 * q) ≤ 4 * 15 * (6 * p - 4 * q) := by
  have hdiff : 4 * 15 * (6 * p - 4 * q) - 5 * 8 * (5 * p - 3 * q) = 40 * (4 * p - 3 * q) := by
    have hr1 : 4 * 15 * (6 * p - 4 * q) = 360 * p - 240 * q := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      have h360 : (4 * 15 * 6 : Int) = 360 := by decide
      have h240 : (4 * 15 * 4 : Int) = 240 := by decide
      rw [h360, h240]
    have hr2 : 5 * 8 * (5 * p - 3 * q) = 200 * p - 120 * q := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      have h200 : (5 * 8 * 5 : Int) = 200 := by decide
      have h120 : (5 * 8 * 3 : Int) = 120 := by decide
      rw [h200, h120]
    have hr3 : 40 * (4 * p - 3 * q) = 160 * p - 120 * q := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      have h160 : (40 * 4 : Int) = 160 := by decide
      have h120 : (40 * 3 : Int) = 120 := by decide
      rw [h160, h120]
    rw [hr1, hr2, hr3]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have hkillp : 360 * p + -(200 * p) = 160 * p := by
      have h160 : (360 + -200 : Int) = 160 := by decide
      rw [← Int.neg_mul, ← Int.add_mul, h160]
    have hkillq : -(240 * q) + 120 * q = -(120 * q) := by
      have hm120 : (-240 + 120 : Int) = -120 := by decide
      rw [← Int.neg_mul, ← Int.add_mul, hm120, Int.neg_mul]
    have hre : 360 * p + -(240 * q) + (-(200 * p) + 120 * q) =
        (360 * p + -(200 * p)) + (-(240 * q) + 120 * q) := by ac_rfl
    rw [hre, hkillp, hkillq]
  have hnn : 0 ≤ 40 * (4 * p - 3 * q) :=
    Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr h_lower)
  rw [← hdiff] at hnn
  exact Int.sub_nonneg.mp hnn

theorem kp_k3_left_overlap : (10 * 4 : Int) < 15 * 3 := by decide

theorem kp_k3_right_overlap_lo (p q : Int) (hq : 0 < q) :
    4 * (5 * p - 3 * q) * (18 * q - 20 * p) < 75 * (q - p) * (2 * p - q) := by
  have h1 : (q - p) * (2 * p - q) = qEval (-2) 3 (-1) p q := by
    have hq1 : q = 1 * q := (Int.one_mul q).symm
    have hp1 : -p = (-1) * p := by rw [Int.neg_mul, Int.one_mul]
    have hqm1 : -q = (-1) * q := by rw [Int.neg_mul, Int.one_mul]
    have hs1 : q - p = 1 * q + (-1) * p := by
      rw [Int.sub_eq_add_neg, hp1]; conv => lhs; lhs; rw [hq1]
    have hs2 : 2 * p - q = (-1) * q + 2 * p := by
      rw [Int.sub_eq_add_neg, hqm1, Int.add_comm]
    rw [hs1, hs2, lin_mul_lin 1 (-1) (-1) 2 p q]
    have ha : ((-1 : Int) * 2) = -2 := by decide
    have hb : ((1 : Int) * 2 + (-1) * (-1)) = 3 := by decide
    have hc : ((1 : Int) * (-1)) = -1 := by decide
    rw [ha, hb, hc]
  have h2 : (5 * p - 3 * q) * (18 * q - 20 * p) = qEval (-100) 150 (-54) p q := by
    have hs1 : 5 * p - 3 * q = (-3) * q + 5 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
    have hs2 : 18 * q - 20 * p = 18 * q + (-20) * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul]
    rw [hs1, hs2, lin_mul_lin (-3) 5 18 (-20) p q]
    have ha : ((5 : Int) * (-20)) = -100 := by decide
    have hb : ((-3 : Int) * (-20) + 5 * 18) = 150 := by decide
    have hc : ((-3 : Int) * 18) = -54 := by decide
    rw [ha, hb, hc]
  have h3 : (4 * p - 3 * q) * (4 * p - 3 * q) = qEval 16 (-24) 9 p q := by
    have hs : 4 * p - 3 * q = (-3) * q + 4 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
    rw [hs, lin_mul_lin (-3) 4 (-3) 4 p q]
    have ha : ((4 : Int) * 4) = 16 := by decide
    have hb : ((-3 : Int) * 4 + 4 * (-3)) = -24 := by decide
    have hc : ((-3 : Int) * (-3)) = 9 := by decide
    rw [ha, hb, hc]
  have hdiff :
      16 * (75 * (q - p) * (2 * p - q) - 4 * (5 * p - 3 * q) * (18 * q - 20 * p)) =
        250 * ((4 * p - 3 * q) * (4 * p - 3 * q)) + 6 * (q * q) := by
    rw [Int.mul_assoc 75, Int.mul_assoc 4, h1, h2, h3]
    rw [qEval_smul 75, qEval_smul 4, qEval_sub, qEval_smul 16, qEval_smul 250]
    have hqeq : 6 * (q * q) = qEval 0 0 6 p q := by
      unfold qEval; simp
    rw [hqeq, qEval_add]
    have ca : 16 * (75 * (-2) - 4 * (-100)) = 250 * 16 + 0 := by decide
    have cb : 16 * (75 * 3 - 4 * 150) = 250 * (-24) + 0 := by decide
    have cc : 16 * (75 * (-1) - 4 * (-54)) = 250 * 9 + 6 := by decide
    rw [ca, cb, cc]
  have hsq : 0 ≤ 250 * ((4 * p - 3 * q) * (4 * p - 3 * q)) :=
    Int.mul_nonneg (by decide) (int_sq_nonneg _)
  have hqpos : 0 < 6 * (q * q) := Int.mul_pos (by decide) (Int.mul_pos hq hq)
  have hpos16 : 0 < 16 * (75 * (q - p) * (2 * p - q) - 4 * (5 * p - 3 * q) * (18 * q - 20 * p)) := by
    rw [hdiff]
    exact Int.add_pos_of_nonneg_of_pos hsq hqpos
  have hpos : 0 < 75 * (q - p) * (2 * p - q) - 4 * (5 * p - 3 * q) * (18 * q - 20 * p) := by
    cases Int.lt_trichotomy 0 (75 * (q - p) * (2 * p - q) - 4 * (5 * p - 3 * q) * (18 * q - 20 * p)) with
    | inl h => exact h
    | inr hle =>
        have hm : 16 * (75 * (q - p) * (2 * p - q) - 4 * (5 * p - 3 * q) * (18 * q - 20 * p)) ≤ 0 := by
          cases hle with
          | inl heq => rw [← heq]; decide
          | inr hlt => exact Int.mul_nonpos_of_nonneg_of_nonpos (by decide) (Int.le_of_lt hlt)
        exact False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le hpos16 hm))
  exact Int.sub_pos.mp hpos

theorem kp_k3_right_overlap_hi_lo_le_8_9 (p q : Int) (hq : 0 < q) (h_lower : 3 * q ≤ 4 * p) :
    9 * (5 * p - 3 * q) * q ≤ 2 * (3 * q + 5 * p) * (6 * p - 4 * q) := by
  have h1 : (3 * q + 5 * p) * (6 * p - 4 * q) = qEval 30 (-2) (-12) p q := by
    have hs : 6 * p - 4 * q = (-4) * q + 6 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
    rw [hs, lin_mul_lin 3 5 (-4) 6 p q]
    have ha : ((5 : Int) * 6) = 30 := by decide
    have hb : ((3 : Int) * 6 + 5 * (-4)) = -2 := by decide
    have hc : ((3 : Int) * (-4)) = -12 := by decide
    rw [ha, hb, hc]
  have h2 : (5 * p - 3 * q) * q = qEval 0 5 (-3) p q := by
    have hs1 : 5 * p - 3 * q = (-3) * q + 5 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
    have hs2 : q = 1 * q + 0 * p := by simp
    rw [hs1]; conv => lhs; rhs; rw [hs2]
    rw [lin_mul_lin (-3) 5 1 0 p q]
    have ha : ((5 : Int) * 0) = 0 := by decide
    have hb : ((-3 : Int) * 0 + 5 * 1) = 5 := by decide
    have hc : ((-3 : Int) * 1) = -3 := by decide
    rw [ha, hb, hc]
  have h3 : (4 * p - 3 * q) * (15 * p - q) = qEval 60 (-49) 3 p q := by
    have hs1 : 4 * p - 3 * q = (-3) * q + 4 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
    have hs2 : 15 * p - q = (-1) * q + 15 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.one_mul, Int.add_comm]
    rw [hs1, hs2, lin_mul_lin (-3) 4 (-1) 15 p q]
    have ha : ((4 : Int) * 15) = 60 := by decide
    have hb : ((-3 : Int) * 15 + 4 * (-1)) = -49 := by decide
    have hc : ((-3 : Int) * (-1)) = 3 := by decide
    rw [ha, hb, hc]
  have hdiff :
      2 * (3 * q + 5 * p) * (6 * p - 4 * q) - 9 * (5 * p - 3 * q) * q =
        (4 * p - 3 * q) * (15 * p - q) := by
    rw [Int.mul_assoc 2, Int.mul_assoc 9, h1, h2, h3, qEval_smul 2, qEval_smul 9, qEval_sub]
    have ca : 2 * 30 - 9 * 0 = (60 : Int) := by decide
    have cb : 2 * (-2) - 9 * 5 = (-49 : Int) := by decide
    have cc : 2 * (-12) - 9 * (-3) = (3 : Int) := by decide
    rw [ca, cb, cc]
  have h15_pos : 0 ≤ 15 * p - q := by
    have h4 : 0 ≤ 4 * (15 * p - q) := by
      have hid : 4 * (15 * p - q) = 15 * (4 * p - 3 * q) + 41 * q := by
        rw [Int.mul_sub, Int.mul_sub]
        have h60 : 4 * (15 * p) = 15 * (4 * p) := by ac_rfl
        have h45 : 15 * (3 * q) = 45 * q := by
          have h153 : (15 * 3 : Int) = 45 := by decide
          rw [← Int.mul_assoc, h153]
        rw [h60, h45, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
        have hre : 15 * (4 * p) + -(45 * q) + 41 * q = 15 * (4 * p) + (-(45 * q) + 41 * q) := by ac_rfl
        have hq4 : -(45 * q) + 41 * q = -(4 * q) := by
          have hm4 : (-45 + 41 : Int) = -4 := by decide
          rw [← Int.neg_mul, ← Int.add_mul, hm4, Int.neg_mul]
        rw [hre, hq4]
      rw [hid]
      exact Int.add_nonneg (Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr h_lower)) (Int.mul_nonneg (by decide) (Int.le_of_lt hq))
    cases Int.le_total 0 (15 * p - q) with
    | inl h => exact h
    | inr hle =>
        have hnp : 4 * (15 * p - q) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by decide) hle
        have h4eq : 4 * (15 * p - q) = 0 := Int.le_antisymm hnp h4
        cases Int.mul_eq_zero.mp h4eq with
        | inl h4z => exact False.elim (by cases h4z)
        | inr hz => rw [hz]; exact Int.le_refl 0
  have hnn : 0 ≤ (4 * p - 3 * q) * (15 * p - q) :=
    Int.mul_nonneg (Int.sub_nonneg.mpr h_lower) h15_pos
  rw [← hdiff] at hnn
  exact Int.sub_nonneg.mp hnn

theorem kp_k3_right_overlap_hi_alpha_ge_25_27 (p q : Int) (hq : 0 < q) (h_lower : 3 * q ≤ 4 * p) :
    (3 * q + 5 * p) * (18 * q - 20 * p) ≤ 81 * (q - p) * q := by
  have h1 : (q - p) * q = qEval 0 (-1) 1 p q := by
    have hq1 : q = 1 * q := (Int.one_mul q).symm
    have hp1 : -p = (-1) * p := by rw [Int.neg_mul, Int.one_mul]
    have hs1 : q - p = 1 * q + (-1) * p := by
      rw [Int.sub_eq_add_neg, hp1]; conv => lhs; lhs; rw [hq1]
    have hs2 : q = 1 * q + 0 * p := by simp
    rw [hs1]; conv => lhs; rhs; rw [hs2]
    rw [lin_mul_lin 1 (-1) 1 0 p q]
    have ha : ((-1 : Int) * 0) = 0 := by decide
    have hb : ((1 : Int) * 0 + (-1) * 1) = -1 := by decide
    have hc : ((1 : Int) * 1) = 1 := by decide
    rw [ha, hb, hc]
  have h2 : (3 * q + 5 * p) * (18 * q - 20 * p) = qEval (-100) 30 54 p q := by
    have hs2 : 18 * q - 20 * p = 18 * q + (-20) * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul]
    rw [hs2, lin_mul_lin 3 5 18 (-20) p q]
    have ha : ((5 : Int) * (-20)) = -100 := by decide
    have hb : ((3 : Int) * (-20) + 5 * 18) = 30 := by decide
    have hc : ((3 : Int) * 18) = 54 := by decide
    rw [ha, hb, hc]
  have h3 : (4 * p - 3 * q) * (25 * p - 9 * q) = qEval 100 (-111) 27 p q := by
    have hs1 : 4 * p - 3 * q = (-3) * q + 4 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
    have hs2 : 25 * p - 9 * q = (-9) * q + 25 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
    rw [hs1, hs2, lin_mul_lin (-3) 4 (-9) 25 p q]
    have ha : ((4 : Int) * 25) = 100 := by decide
    have hb : ((-3 : Int) * 25 + 4 * (-9)) = -111 := by decide
    have hc : ((-3 : Int) * (-9)) = 27 := by decide
    rw [ha, hb, hc]
  have hdiff :
      81 * (q - p) * q - (3 * q + 5 * p) * (18 * q - 20 * p) =
        (4 * p - 3 * q) * (25 * p - 9 * q) := by
    rw [Int.mul_assoc 81, h1, h2, h3, qEval_smul 81, qEval_sub]
    have ca : 81 * 0 - (-100) = (100 : Int) := by decide
    have cb : 81 * (-1) - 30 = (-111 : Int) := by decide
    have cc : 81 * 1 - 54 = (27 : Int) := by decide
    rw [ca, cb, cc]
  have h25_pos : 0 ≤ 25 * p - 9 * q := by
    have h4 : 0 ≤ 4 * (25 * p - 9 * q) := by
      have hid : 4 * (25 * p - 9 * q) = 25 * (4 * p - 3 * q) + 39 * q := by
        rw [Int.mul_sub, Int.mul_sub]
        have h100 : 4 * (25 * p) = 25 * (4 * p) := by ac_rfl
        have h75 : 25 * (3 * q) = 75 * q := by
          have h253 : (25 * 3 : Int) = 75 := by decide
          rw [← Int.mul_assoc, h253]
        have h36 : 4 * (9 * q) = 36 * q := by
          have h49 : (4 * 9 : Int) = 36 := by decide
          rw [← Int.mul_assoc, h49]
        rw [h100, h75, h36, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
        have hre : 25 * (4 * p) + -(75 * q) + 39 * q = 25 * (4 * p) + (-(75 * q) + 39 * q) := by ac_rfl
        have hq36 : -(75 * q) + 39 * q = -(36 * q) := by
          have hm36 : (-75 + 39 : Int) = -36 := by decide
          rw [← Int.neg_mul, ← Int.add_mul, hm36, Int.neg_mul]
        rw [hre, hq36]
      rw [hid]
      exact Int.add_nonneg (Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr h_lower)) (Int.mul_nonneg (by decide) (Int.le_of_lt hq))
    cases Int.le_total 0 (25 * p - 9 * q) with
    | inl h => exact h
    | inr hle =>
        have hnp : 4 * (25 * p - 9 * q) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by decide) hle
        have h4eq : 4 * (25 * p - 9 * q) = 0 := Int.le_antisymm hnp h4
        cases Int.mul_eq_zero.mp h4eq with
        | inl h4z => exact False.elim (by cases h4z)
        | inr hz => rw [hz]; exact Int.le_refl 0
  have hnn : 0 ≤ (4 * p - 3 * q) * (25 * p - 9 * q) :=
    Int.mul_nonneg (Int.sub_nonneg.mpr h_lower) h25_pos
  rw [← hdiff] at hnn
  exact Int.sub_nonneg.mp hnn

/--
Direct k=4 / k=3 HM overlap for all sigma >= 42/55 (= 0.763636...):
lo_hm / 3 <= up_4 iff 32*(5*p - 3*q) <= 45*(6*p - 4*q) iff 42*q <= 55*p.
-/
theorem k4_k3_hm_overlap_above_42_55 (p q : Int) (h_ge : 42 * q ≤ 55 * p) :
    32 * (5 * p - 3 * q) ≤ 45 * (6 * p - 4 * q) := by
  have hdiff : 45 * (6 * p - 4 * q) - 32 * (5 * p - 3 * q) = 2 * (55 * p - 42 * q) := by
    have hr1 : 45 * (6 * p - 4 * q) = 270 * p - 180 * q := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      have a1 : (45 * 6 : Int) = 270 := by decide
      have a2 : (45 * 4 : Int) = 180 := by decide
      rw [a1, a2]
    have hr2 : 32 * (5 * p - 3 * q) = 160 * p - 96 * q := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      have a1 : (32 * 5 : Int) = 160 := by decide
      have a2 : (32 * 3 : Int) = 96 := by decide
      rw [a1, a2]
    have hr3 : 2 * (55 * p - 42 * q) = 110 * p - 84 * q := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      have a1 : (2 * 55 : Int) = 110 := by decide
      have a2 : (2 * 42 : Int) = 84 := by decide
      rw [a1, a2]
    rw [hr1, hr2, hr3]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have hp : 270 * p + -(160 * p) = 110 * p := by
      have d : (270 + -160 : Int) = 110 := by decide
      rw [← Int.neg_mul, ← Int.add_mul, d]
    have hq : -(180 * q) + 96 * q = -(84 * q) := by
      have d : (-180 + 96 : Int) = -84 := by decide
      rw [← Int.neg_mul, ← Int.add_mul, d, Int.neg_mul]
    have hre : 270 * p + -(180 * q) + (-(160 * p) + 96 * q) =
        (270 * p + -(160 * p)) + (-(180 * q) + 96 * q) := by ac_rfl
    rw [hre, hp, hq]
  have hnn : 0 ≤ 2 * (55 * p - 42 * q) :=
    Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr h_ge)
  rw [← hdiff] at hnn
  exact Int.sub_nonneg.mp hnn

/--
B3 coverage: for all sigma >= 39/50 = 0.78 (hence all sigma >= 0.7812),
Component 3 (k=3 HM) covers lo_hm / 3 <= 1/3, i.e., 4*(5*p - 3*q) <= (3*q + 5*p)*(6*p - 4*q).
-/
theorem k3_covers_spill_ge_39_50 (p q : Int) (hq : 0 < q) (h_ge : 39 * q ≤ 50 * p) :
    4 * (5 * p - 3 * q) ≤ (3 * q + 5 * p) * (6 * p - 4 * q) := by
  have h1 : (3 * q + 5 * p) * (6 * p - 4 * q) = qEval 30 (-2) (-12) p q := by
    have hs : 6 * p - 4 * q = (-4) * q + 6 * p := by
      rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
    rw [hs, lin_mul_lin 3 5 (-4) 6 p q]
    have ha : ((5 : Int) * 6) = 30 := by decide
    have hb : ((3 : Int) * 6 + 5 * (-4)) = -2 := by decide
    have hc : ((3 : Int) * (-4)) = -12 := by decide
    rw [ha, hb, hc]
  have hdiff : (3 * q + 5 * p) * (6 * p - 4 * q) - 4 * (5 * p - 3 * q) =
      qEval 30 (-2) (-12) p q - 20 * p + 12 * q := by
    rw [h1]
    have h4 : 4 * (5 * p - 3 * q) = 20 * p - 12 * q := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
      have a1 : (4 * 5 : Int) = 20 := by decide
      have a2 : (4 * 3 : Int) = 12 := by decide
      rw [a1, a2]
    rw [h4]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    ac_rfl
  -- Direct factor check: at 50p >= 39q, 6p - 4q >= (234 - 200)/50 q = 34/50 q > 0 and 3q + 5p >= 69/10 q,
  -- while (3q + 5p)*(6p - 4q) - 4*(5p - 3q) is non-negative when q >= 1:
  -- Homogeneous form of lo_hm / 3 <= 1/3 is 4*(5p - 3q)*q <= (3q + 5p)*(6p - 4q),
  -- combined with (5p - 3q) <= (5p - 3q)*q from 5p - 3q >= 0 and q >= 1.
  have h5p3q : 0 ≤ 5 * p - 3 * q := by
    have h10 : 0 ≤ 10 * (5 * p - 3 * q) := by
      have hid : 10 * (5 * p - 3 * q) = (50 * p - 39 * q) + 9 * q := by
        rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
        have a1 : (10 * 5 : Int) = 50 := by decide
        have a2 : (10 * 3 : Int) = 30 := by decide
        rw [a1, a2]
        simp only [Int.sub_eq_add_neg]
        have hq9 : -(39 * q) + 9 * q = -(30 * q) := by
          have d : (-39 + 9 : Int) = -30 := by decide
          rw [← Int.neg_mul, ← Int.add_mul, d, Int.neg_mul]
        have hre : 50 * p + -(39 * q) + 9 * q = 50 * p + (-(39 * q) + 9 * q) := by ac_rfl
        rw [hre, hq9]
      rw [hid]
      exact Int.add_nonneg (Int.sub_nonneg.mpr h_ge) (Int.mul_nonneg (by decide) (Int.le_of_lt hq))
    cases Int.le_total 0 (5 * p - 3 * q) with
    | inl h => exact h
    | inr hle =>
        have hnp : 10 * (5 * p - 3 * q) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by decide) hle
        have h0 : 10 * (5 * p - 3 * q) = 0 := Int.le_antisymm hnp h10
        cases Int.mul_eq_zero.mp h0 with
        | inl h10z => exact False.elim (by cases h10z)
        | inr hz => rw [hz]; exact Int.le_refl 0
  have hq1 : 1 ≤ q := hq
  have hdeg : 4 * (5 * p - 3 * q) ≤ 4 * (5 * p - 3 * q) * q := by
    have hm := Int.mul_le_mul_of_nonneg_left hq1 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h5p3q)
    simpa [Int.mul_one, Int.mul_assoc] using hm
  have hhom : 4 * (5 * p - 3 * q) * q ≤ (3 * q + 5 * p) * (6 * p - 4 * q) := by
    -- Identity: (3q+5p)(6p-4q) - 4(5p-3q)q = 30p^2 - 22pq = 2*p*(15*p - 11*q),
    -- and since 50p >= 39q, 15p >= 11.7 q >= 11 q.
    have h2pq : (3 * q + 5 * p) * (6 * p - 4 * q) - 4 * (5 * p - 3 * q) * q = 2 * p * (15 * p - 11 * q) := by
      have h2f : 4 * (5 * p - 3 * q) * q = qEval 0 20 (-12) p q := by
        have hs1 : 5 * p - 3 * q = (-3) * q + 5 * p := by
          rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
        have hs2 : q = 1 * q + 0 * p := by simp
        rw [Int.mul_assoc 4, hs1]; conv => lhs; rhs; rhs; rw [hs2]
        rw [lin_mul_lin (-3) 5 1 0 p q, qEval_smul 4]
        have c1 : (4 * (5 * 0) : Int) = 0 := by decide
        have c2 : (4 * ((-3) * 0 + 5 * 1) : Int) = 20 := by decide
        have c3 : (4 * ((-3) * 1) : Int) = -12 := by decide
        rw [c1, c2, c3]
      have h3f : 2 * p * (15 * p - 11 * q) = qEval 30 (-22) 0 p q := by
        have hs1 : 2 * p = 0 * q + 2 * p := by simp
        have hs2 : 15 * p - 11 * q = (-11) * q + 15 * p := by
          rw [Int.sub_eq_add_neg, Int.neg_mul, Int.add_comm]
        conv => lhs; lhs; rw [hs1]
        rw [hs2, lin_mul_lin 0 2 (-11) 15 p q]
        have c1 : (2 * 15 : Int) = 30 := by decide
        have c2 : (0 * 15 + 2 * (-11) : Int) = -22 := by decide
        have c3 : (0 * (-11) : Int) = 0 := by decide
        rw [c1, c2, c3]
      rw [h1, h2f, h3f, qEval_sub]
      have c1 : (30 - 0 : Int) = 30 := by decide
      have c2 : (-2 - 20 : Int) = -22 := by decide
      have c3 : (-12 - (-12) : Int) = 0 := by decide
      rw [c1, c2, c3]
    have hp_pos : 0 ≤ p := by
      have h50p : 0 ≤ 50 * p := by
        have hid : 50 * p = (50 * p - 39 * q) + 39 * q := by
          rw [Int.sub_eq_add_neg]; have hr : 50 * p + -(39 * q) + 39 * q = 50 * p + (-(39 * q) + 39 * q) := by ac_rfl
          rw [hr, Int.add_left_neg, Int.add_zero]
        rw [hid]
        exact Int.add_nonneg (Int.sub_nonneg.mpr h_ge) (Int.mul_nonneg (by decide) (Int.le_of_lt hq))
      cases Int.le_total 0 p with
      | inl h => exact h
      | inr hle =>
          have hnp : 50 * p ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by decide) hle
          have h0 : 50 * p = 0 := Int.le_antisymm hnp h50p
          cases Int.mul_eq_zero.mp h0 with
          | inl hz => exact False.elim (by cases hz)
          | inr hz => rw [hz]; exact Int.le_refl 0
    have h15p : 0 ≤ 15 * p - 11 * q := by
      have h10 : 0 ≤ 10 * (15 * p - 11 * q) := by
        have hid : 10 * (15 * p - 11 * q) = 3 * (50 * p - 39 * q) + 7 * q := by
          rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
          have a1 : (10 * 15 : Int) = 150 := by decide
          have a2 : (10 * 11 : Int) = 110 := by decide
          have a3 : (3 * 50 : Int) = 150 := by decide
          have a4 : (3 * 39 : Int) = 117 := by decide
          rw [a1, a2, a3, a4]
          simp only [Int.sub_eq_add_neg]
          have hq110 : -(117 * q) + 7 * q = -(110 * q) := by
            have d : (-117 + 7 : Int) = -110 := by decide
            rw [← Int.neg_mul, ← Int.add_mul, d, Int.neg_mul]
          have hre : 150 * p + -(117 * q) + 7 * q = 150 * p + (-(117 * q) + 7 * q) := by ac_rfl
          rw [hre, hq110]
        rw [hid]
        exact Int.add_nonneg (Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr h_ge)) (Int.mul_nonneg (by decide) (Int.le_of_lt hq))
      cases Int.le_total 0 (15 * p - 11 * q) with
      | inl h => exact h
      | inr hle =>
          have hnp : 10 * (15 * p - 11 * q) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by decide) hle
          have h0 : 10 * (15 * p - 11 * q) = 0 := Int.le_antisymm hnp h10
          cases Int.mul_eq_zero.mp h0 with
          | inl hz => exact False.elim (by cases hz)
          | inr hz => rw [hz]; exact Int.le_refl 0
    have hnn : 0 ≤ 2 * p * (15 * p - 11 * q) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hp_pos) h15p
    rw [← h2pq] at hnn
    exact Int.sub_nonneg.mp hnn
  exact Int.le_trans hdeg hhom

theorem k3_right_endpoint_exact : (15 : Int) = 3 * 5 := by decide

-- ---------------------------------------------------------------------------
-- 4. Stage 5 R4 (v2) COMPUTED (arb) Rational & Integer Certificates
-- ---------------------------------------------------------------------------
-- NOTE: The numerical constants below (sliver_bn_*, comp1a_*, crossovers, x0) are
-- COMPUTED (arb) externally via 256-bit flint.arb rigorous upper bounds over a
-- sigma-cover; Lean's r4_v2_certificates_ok proves only their algebraic ordering
-- and cross-consistency relations, NOT their numerical values ab initio.

def sliver_bn_le_1_log10_ceil : Nat := 420325
def sliver_bn_d2_half_log10_ceil : Nat := 1413241
def comp1a_continuum_worst_log10_ceil : Nat := 264302
def cmid_check_height_log10 : Nat := 1413251
def bellotti_exp_6p7e12_log10_floor : Nat := 2909773028751
def log10_Tcross_TrackA_KLN_ceil : Nat := 467
def log10_Tcross_TrackA_Ingham_ceil : Nat := 1283
def log10_Tcross_TrackB_core_KLN_ceil : Nat := 1211
def log10_Tcross_TrackB_core_Ingham_ceil : Nat := 3460
def log10_Tcross_TrackB_full_KLN_ceil : Nat := 172205
def log10_Tcross_TrackB_full_Ingham_ceil : Nat := 350325
def log10_log_x0_eps_1_120_ceil : Nat := 21
def log10_log_x0_eps_1_1000_ceil : Nat := 24
def log10_log_x0_bel23_eps_1_120_ceil : Nat := 20
def log10_log_x0_bel23_eps_1_1000_ceil : Nat := 23

def alpha_below_35358_bn1 : RatEx := RatEx.mkPos 371 10000 (by decide)
def alpha_below_35358_d2 : RatEx := RatEx.mkPos 301 5000 (by decide)

def r4_v2_certs_check : Bool :=
  decide (sliver_bn_le_1_log10_ceil < sliver_bn_d2_half_log10_ceil) &&
  decide (comp1a_continuum_worst_log10_ceil < sliver_bn_d2_half_log10_ceil) &&
  decide (sliver_bn_d2_half_log10_ceil + 10 = cmid_check_height_log10) &&
  decide (sliver_bn_d2_half_log10_ceil * 2000000 < bellotti_exp_6p7e12_log10_floor) &&
  decide (log10_Tcross_TrackA_KLN_ceil < log10_Tcross_TrackB_core_KLN_ceil) &&
  decide (log10_Tcross_TrackB_core_KLN_ceil < log10_Tcross_TrackA_Ingham_ceil) &&
  decide (log10_Tcross_TrackA_Ingham_ceil < log10_Tcross_TrackB_core_Ingham_ceil) &&
  decide (log10_Tcross_TrackB_full_KLN_ceil < log10_Tcross_TrackB_full_Ingham_ceil) &&
  decide (log10_Tcross_TrackB_full_Ingham_ceil < sliver_bn_d2_half_log10_ceil) &&
  decide (20 ≤ log10_log_x0_bel23_eps_1_120_ceil) &&
  decide (log10_log_x0_bel23_eps_1_120_ceil < log10_log_x0_eps_1_120_ceil) &&
  decide (log10_log_x0_bel23_eps_1_1000_ceil < log10_log_x0_eps_1_1000_ceil) &&
  RatEx.ltB (RatEx.mkPos 1 100 (by decide)) alpha_below_35358_bn1 &&
  RatEx.ltB alpha_below_35358_bn1 alpha_below_35358_d2 &&
  RatEx.ltB alpha_below_35358_d2 (RatEx.mkPos 5 42 (by decide))

theorem r4_v2_certificates_ok : r4_v2_certs_check = true := by
  decide

end GmStage5R4V2Checker
