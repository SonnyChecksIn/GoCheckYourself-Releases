/-
  FlatLittlewoodSOS.lean
  Standalone zero-Mathlib Lean 4.34.1 formalization (trustLevel = 0, zero Classical.choice, zero Quot.sound, no sorryAx, zero warnings).

  Exact Zero-Float Fejer-Riesz Sum-of-Squares Bounds for High-Degree Flat Littlewood Polynomials:
    Exhibits three explicit skew-symmetric odd-length Littlewood polynomials with coefficients in {-1, +1}
    and exact integer Fejer-Riesz spectral factors H(z) at scale D = 10^8, proving algebraically over EVERY
    linearly ordered commutative ring R (in particular R = Real, with c = cos(theta), s = sin(theta) for every
    real angle theta) with ZERO floating-point arithmetic and ZERO grid discretization error:

    1. Primary Witness (N = 81 = 9^2, degree 80, exact integer sqrt(81) = 9):
         sup_{|z|=1} |g81(z)| / 9  <=  1.266863005495...  <  1.266864  <  1.280727  <  1.340925.
    2. Compact Prime Witness (N = 73, degree 72):
         sup_{|z|=1} |g73(z)| / sqrt(73)  <=  1.274102625585...  <  1.274103  <  1.280727  <  1.340925.
    3. Degree-Over-100 Witness (N = 105, degree 104):
         sup_{|z|=1} |g105(z)| / sqrt(105)  <=  1.279818335415...  <  1.279819  <  1.280727  <  1.340925.
-/

set_option maxRecDepth 40000

namespace FlatLittlewoodSOS

/-! ### Part 1: Minimal Linearly Ordered Commutative Ring Interface (Zero Mathlib) -/

class OrdCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  ofInt : Int → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_total : ∀ a b : R, le a b ∨ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n : Int, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ m : Int, ofInt (-m) = neg (ofInt m)
  ofInt_mul : ∀ m n : Int, ofInt (m * n) = mul (ofInt m) (ofInt n)
  ofInt_le : ∀ m n : Int, m ≤ n → le (ofInt m) (ofInt n)

section RingLemmas
variable {R : Type} [OrdCommRing R]

local notation "𝟘" => OrdCommRing.zero (R := R)
local notation "𝟙" => OrdCommRing.one (R := R)
local infixl:65 " ⊞ " => OrdCommRing.add
local prefix:75 "⊖" => OrdCommRing.neg
local infixl:70 " ⊠ " => OrdCommRing.mul
local infix:50 " ≼ " => OrdCommRing.le
local notation "ι" => OrdCommRing.ofInt (R := R)

def sub (a b : R) : R := a ⊞ (⊖b)
local infixl:65 " ⊟ " => sub

theorem add_zero (a : R) : a ⊞ 𝟘 = a := by
  rw [OrdCommRing.add_comm, OrdCommRing.zero_add]

theorem neg_add (a : R) : (⊖a) ⊞ a = 𝟘 := by
  rw [OrdCommRing.add_comm, OrdCommRing.add_neg]

theorem mul_one (a : R) : a ⊠ 𝟙 = a := by
  rw [OrdCommRing.mul_comm, OrdCommRing.one_mul]

theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [OrdCommRing.mul_comm, OrdCommRing.left_distrib, OrdCommRing.mul_comm c a, OrdCommRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 : (⊖c) ⊞ (c ⊞ a) = (⊖c) ⊞ (c ⊞ b) := congrArg (fun x => (⊖c) ⊞ x) h
  rw [← OrdCommRing.add_assoc, ← OrdCommRing.add_assoc, neg_add, OrdCommRing.zero_add, OrdCommRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← OrdCommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 𝟘 ⊠ a = 𝟘 := by
  rw [OrdCommRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a ⊞ b = 𝟘) : b = ⊖a := by
  have h1 : a ⊞ b = a ⊞ (⊖a) := by rw [h, OrdCommRing.add_neg]
  exact add_left_cancel h1

theorem neg_neg (a : R) : ⊖(⊖a) = a := by
  exact (neg_eq_of_add_eq_zero (neg_add a)).symm

theorem neg_zero : ⊖(𝟘 : R) = 𝟘 := by
  exact (neg_eq_of_add_eq_zero (add_zero (𝟘 : R))).symm

theorem mul_neg (a b : R) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  apply neg_eq_of_add_eq_zero
  rw [← OrdCommRing.left_distrib, OrdCommRing.add_neg, mul_zero]

theorem neg_mul (a b : R) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  rw [OrdCommRing.mul_comm, mul_neg, OrdCommRing.mul_comm]

theorem neg_mul_neg (a b : R) : (⊖a) ⊠ (⊖b) = a ⊠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_add_dist (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := by
        rw [OrdCommRing.add_assoc, ← OrdCommRing.add_assoc b (⊖a) (⊖b),
            OrdCommRing.add_comm b (⊖a), OrdCommRing.add_assoc (⊖a) b (⊖b), ← OrdCommRing.add_assoc]
    _ = 𝟘 ⊞ 𝟘 := by rw [OrdCommRing.add_neg, OrdCommRing.add_neg]
    _ = 𝟘 := add_zero 𝟘

theorem add_le_add_right (a b c : R) (h : a ≼ b) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [OrdCommRing.add_comm a c, OrdCommRing.add_comm b c]
  exact OrdCommRing.add_le_add_left a b c h

theorem add_le_add (a b c d : R) (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  OrdCommRing.le_trans _ (b ⊞ c) _ (add_le_add_right a b c h1) (OrdCommRing.add_le_add_left c d b h2)

theorem sub_nonneg_of_le {a b : R} (h : a ≼ b) : 𝟘 ≼ (b ⊟ a) := by
  have h1 := add_le_add_right a b (⊖a) h
  rw [OrdCommRing.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : 𝟘 ≼ (b ⊟ a)) : a ≼ b := by
  have h1 := add_le_add_right 𝟘 (b ⊟ a) a h
  rw [OrdCommRing.zero_add, sub, OrdCommRing.add_assoc, neg_add, add_zero] at h1
  exact h1

theorem neg_le_neg {a b : R} (h : a ≼ b) : (⊖b) ≼ (⊖a) := by
  have h1 := sub_nonneg_of_le h
  apply le_of_sub_nonneg
  rw [sub, neg_neg, OrdCommRing.add_comm]
  exact h1

theorem nonneg_of_nonpos_neg {a : R} (h : a ≼ 𝟘) : 𝟘 ≼ (⊖a) := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

theorem sq_nonneg (a : R) : 𝟘 ≼ (a ⊠ a) := by
  cases OrdCommRing.le_total 𝟘 a with
  | inl h => exact OrdCommRing.mul_nonneg a a h h
  | inr h =>
    have hn : 𝟘 ≼ (⊖a) := nonneg_of_nonpos_neg h
    have hsq := OrdCommRing.mul_nonneg (⊖a) (⊖a) hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem le_add_of_nonneg_right {a b : R} (h : 𝟘 ≼ b) : a ≼ (a ⊞ b) := by
  have h1 := OrdCommRing.add_le_add_left 𝟘 b a h
  rw [add_zero] at h1
  exact h1

theorem le_add_of_nonneg_left {a b : R} (h : 𝟘 ≼ a) : b ≼ (a ⊞ b) := by
  rw [OrdCommRing.add_comm]
  exact le_add_of_nonneg_right h

theorem abs_le_one_of_sq_le_one {x : R} (h : (x ⊠ x) ≼ 𝟙) : ((⊖𝟙) ≼ x) ∧ (x ≼ 𝟙) := by
  have h01 : (𝟘 : R) ≼ 𝟙 := by
    have := sq_nonneg (𝟙 : R)
    rw [OrdCommRing.one_mul] at this
    exact this
  have hle1 : x ≼ 𝟙 := by
    cases OrdCommRing.le_total x 𝟙 with
    | inl hx => exact hx
    | inr hx =>
      have hpos1 : 𝟘 ≼ (x ⊟ 𝟙) := sub_nonneg_of_le hx
      have hpos2 : 𝟘 ≼ x := OrdCommRing.le_trans 𝟘 𝟙 x h01 hx
      have hmul : 𝟘 ≼ (x ⊠ (x ⊟ 𝟙)) := OrdCommRing.mul_nonneg x (x ⊟ 𝟙) hpos2 hpos1
      have hdiff : x ⊠ (x ⊟ 𝟙) = (x ⊠ x) ⊟ x := by
        rw [sub, OrdCommRing.left_distrib, mul_neg _ 𝟙, mul_one, sub]
      rw [hdiff] at hmul
      have hx_le_x2 : x ≼ (x ⊠ x) := le_of_sub_nonneg hmul
      exact OrdCommRing.le_trans x (x ⊠ x) 𝟙 hx_le_x2 h
  have hge_m1 : (⊖𝟙) ≼ x := by
    have hneg : ((⊖x) ⊠ (⊖x)) ≼ 𝟙 := by rw [neg_mul_neg]; exact h
    cases OrdCommRing.le_total (⊖x) 𝟙 with
    | inl hx =>
      have := neg_le_neg hx
      rw [neg_neg] at this
      exact this
    | inr hx =>
      have hpos1 : 𝟘 ≼ ((⊖x) ⊟ 𝟙) := sub_nonneg_of_le hx
      have hpos2 : 𝟘 ≼ (⊖x) := OrdCommRing.le_trans 𝟘 𝟙 (⊖x) h01 hx
      have hmul : 𝟘 ≼ ((⊖x) ⊠ ((⊖x) ⊟ 𝟙)) := OrdCommRing.mul_nonneg (⊖x) ((⊖x) ⊟ 𝟙) hpos2 hpos1
      have hdiff : (⊖x) ⊠ ((⊖x) ⊟ 𝟙) = ((⊖x) ⊠ (⊖x)) ⊟ (⊖x) := by
        rw [sub, OrdCommRing.left_distrib, mul_neg _ 𝟙, mul_one, sub]
      rw [hdiff] at hmul
      have h1 : (⊖x) ≼ 𝟙 := OrdCommRing.le_trans (⊖x) ((⊖x) ⊠ (⊖x)) 𝟙 (le_of_sub_nonneg hmul) hneg
      have h2 := neg_le_neg h1
      rw [neg_neg] at h2
      exact h2
  exact ⟨hge_m1, hle1⟩

/-! ### Part 2: Unit-Circle Powers, Exact Autocorrelation & Parseval Identity -/

/-- Recursive unit-circle powers (c_k, s_k) = (cos(k*theta), sin(k*theta)). -/
def unitPow (c s : R) : Nat → R × R
  | 0 => (𝟙, 𝟘)
  | k + 1 =>
    let p := unitPow c s k
    ((p.1 ⊠ c) ⊟ (p.2 ⊠ s), (p.2 ⊠ c) ⊞ (p.1 ⊠ s))

def uCos (c s : R) (k : Nat) : R := (unitPow c s k).1
def uSin (c s : R) (k : Nat) : R := (unitPow c s k).2

/-- Algebraic Brahmagupta-Fibonacci dot identity for one rotation step. -/
theorem rot_dot_step (a1 b1 a2 b2 c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙) :
    (((a1 ⊠ c) ⊟ (b1 ⊠ s)) ⊠ ((a2 ⊠ c) ⊟ (b2 ⊠ s))) ⊞
    (((b1 ⊠ c) ⊞ (a1 ⊠ s)) ⊠ ((b2 ⊠ c) ⊞ (a2 ⊠ s))) =
    (a1 ⊠ a2) ⊞ (b1 ⊠ b2) := by
  have expand1 :
      ((a1 ⊠ c) ⊟ (b1 ⊠ s)) ⊠ ((a2 ⊠ c) ⊟ (b2 ⊠ s)) =
      (((a1 ⊠ a2) ⊠ (c ⊠ c)) ⊞ ((b1 ⊠ b2) ⊠ (s ⊠ s))) ⊞
      ((⊖((a1 ⊠ b2) ⊠ (c ⊠ s))) ⊞ (⊖((b1 ⊠ a2) ⊠ (c ⊠ s)))) := by
    simp only [sub]
    rw [right_distrib, OrdCommRing.left_distrib, OrdCommRing.left_distrib]
    rw [mul_neg, neg_mul, neg_mul_neg]
    have t1 : (a1 ⊠ c) ⊠ (a2 ⊠ c) = (a1 ⊠ a2) ⊠ (c ⊠ c) := by
      rw [OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc c a2 c, OrdCommRing.mul_comm c a2,
          OrdCommRing.mul_assoc a2 c c, ← OrdCommRing.mul_assoc]
    have t2 : (a1 ⊠ c) ⊠ (b2 ⊠ s) = (a1 ⊠ b2) ⊠ (c ⊠ s) := by
      rw [OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc c b2 s, OrdCommRing.mul_comm c b2,
          OrdCommRing.mul_assoc b2 c s, ← OrdCommRing.mul_assoc]
    have t3 : (b1 ⊠ s) ⊠ (a2 ⊠ c) = (b1 ⊠ a2) ⊠ (c ⊠ s) := by
      rw [OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc s a2 c, OrdCommRing.mul_comm s a2,
          OrdCommRing.mul_assoc a2 s c, OrdCommRing.mul_comm s c, ← OrdCommRing.mul_assoc]
    have t4 : (b1 ⊠ s) ⊠ (b2 ⊠ s) = (b1 ⊠ b2) ⊠ (s ⊠ s) := by
      rw [OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc s b2 s, OrdCommRing.mul_comm s b2,
          OrdCommRing.mul_assoc b2 s s, ← OrdCommRing.mul_assoc]
    rw [t1, t2, t3, t4]
    -- Rearrange (A + (-B)) + ((-C) + D) = (A + D) + ((-B) + (-C))
    rw [OrdCommRing.add_assoc, ← OrdCommRing.add_assoc (⊖((a1 ⊠ b2) ⊠ (c ⊠ s))),
        OrdCommRing.add_comm ((⊖((a1 ⊠ b2) ⊠ (c ⊠ s))) ⊞ (⊖((b1 ⊠ a2) ⊠ (c ⊠ s)))) ((b1 ⊠ b2) ⊠ (s ⊠ s)),
        ← OrdCommRing.add_assoc]
  have expand2 :
      ((b1 ⊠ c) ⊞ (a1 ⊠ s)) ⊠ ((b2 ⊠ c) ⊞ (a2 ⊠ s)) =
      (((a1 ⊠ a2) ⊠ (s ⊠ s)) ⊞ ((b1 ⊠ b2) ⊠ (c ⊠ c))) ⊞
      (((a1 ⊠ b2) ⊠ (c ⊠ s)) ⊞ ((b1 ⊠ a2) ⊠ (c ⊠ s))) := by
    rw [right_distrib, OrdCommRing.left_distrib, OrdCommRing.left_distrib]
    have t1 : (b1 ⊠ c) ⊠ (b2 ⊠ c) = (b1 ⊠ b2) ⊠ (c ⊠ c) := by
      rw [OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc c b2 c, OrdCommRing.mul_comm c b2,
          OrdCommRing.mul_assoc b2 c c, ← OrdCommRing.mul_assoc]
    have t2 : (b1 ⊠ c) ⊠ (a2 ⊠ s) = (b1 ⊠ a2) ⊠ (c ⊠ s) := by
      rw [OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc c a2 s, OrdCommRing.mul_comm c a2,
          OrdCommRing.mul_assoc a2 c s, ← OrdCommRing.mul_assoc]
    have t3 : (a1 ⊠ s) ⊠ (b2 ⊠ c) = (a1 ⊠ b2) ⊠ (c ⊠ s) := by
      rw [OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc s b2 c, OrdCommRing.mul_comm s b2,
          OrdCommRing.mul_assoc b2 s c, OrdCommRing.mul_comm s c, ← OrdCommRing.mul_assoc]
    have t4 : (a1 ⊠ s) ⊠ (a2 ⊠ s) = (a1 ⊠ a2) ⊠ (s ⊠ s) := by
      rw [OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc s a2 s, OrdCommRing.mul_comm s a2,
          OrdCommRing.mul_assoc a2 s s, ← OrdCommRing.mul_assoc]
    rw [t1, t2, t3, t4]
    rw [OrdCommRing.add_assoc, ← OrdCommRing.add_assoc ((b1 ⊠ a2) ⊠ (c ⊠ s)),
        OrdCommRing.add_comm (((b1 ⊠ a2) ⊠ (c ⊠ s)) ⊞ ((a1 ⊠ b2) ⊠ (c ⊠ s))) ((a1 ⊠ a2) ⊠ (s ⊠ s)),
        ← OrdCommRing.add_assoc,
        OrdCommRing.add_comm ((b1 ⊠ b2) ⊠ (c ⊠ c)) ((a1 ⊠ a2) ⊠ (s ⊠ s)),
        OrdCommRing.add_comm ((b1 ⊠ a2) ⊠ (c ⊠ s)) ((a1 ⊠ b2) ⊠ (c ⊠ s))]
  rw [expand1, expand2]
  -- Cancel the opposite cross-term pairs and factor (c^2 + s^2) = 1
  let P1 := ((a1 ⊠ a2) ⊠ (c ⊠ c)) ⊞ ((b1 ⊠ b2) ⊠ (s ⊠ s))
  let P2 := ((a1 ⊠ a2) ⊠ (s ⊠ s)) ⊞ ((b1 ⊠ b2) ⊠ (c ⊠ c))
  let X := (a1 ⊠ b2) ⊠ (c ⊠ s)
  let Y := (b1 ⊠ a2) ⊠ (c ⊠ s)
  have hcancel : (P1 ⊞ ((⊖X) ⊞ (⊖Y))) ⊞ (P2 ⊞ (X ⊞ Y)) = P1 ⊞ P2 := by
    rw [← neg_add_dist X Y]
    rw [OrdCommRing.add_assoc P1 (⊖(X ⊞ Y)),
        ← OrdCommRing.add_assoc (⊖(X ⊞ Y)) P2 (X ⊞ Y),
        OrdCommRing.add_comm (⊖(X ⊞ Y)) P2,
        OrdCommRing.add_assoc P2 (⊖(X ⊞ Y)) (X ⊞ Y),
        neg_add, add_zero, ← OrdCommRing.add_assoc]
  rw [hcancel]
  have hmerge : P1 ⊞ P2 = ((a1 ⊠ a2) ⊠ ((c ⊠ c) ⊞ (s ⊠ s))) ⊞ ((b1 ⊠ b2) ⊠ ((s ⊠ s) ⊞ (c ⊠ c))) := by
    simp only [P1, P2]
    rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib]
    rw [OrdCommRing.add_assoc, ← OrdCommRing.add_assoc ((b1 ⊠ b2) ⊠ (s ⊠ s)),
        OrdCommRing.add_comm ((b1 ⊠ b2) ⊠ (s ⊠ s)) ((a1 ⊠ a2) ⊠ (s ⊠ s)),
        OrdCommRing.add_assoc ((a1 ⊠ a2) ⊠ (s ⊠ s)), ← OrdCommRing.add_assoc]
  rw [hmerge, hcs, OrdCommRing.add_comm (s ⊠ s) (c ⊠ c), hcs, mul_one, mul_one]

theorem unitPow_dot_eq (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙) :
    ∀ (j k : Nat),
      (uCos c s j ⊠ uCos c s (j + k)) ⊞ (uSin c s j ⊠ uSin c s (j + k)) = uCos c s k
  | 0, k => by
    simp only [uCos, uSin, unitPow, Nat.zero_add, OrdCommRing.one_mul, zero_mul, add_zero]
  | j + 1, k => by
    have hstep : j + 1 + k = (j + k) + 1 := Nat.succ_add j k
    rw [hstep]
    simp only [uCos, uSin, unitPow]
    rw [rot_dot_step _ _ _ _ c s hcs]
    exact unitPow_dot_eq c s hcs j k

theorem unitPow_norm_one (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙) (k : Nat) :
    (uCos c s k ⊠ uCos c s k) ⊞ (uSin c s k ⊠ uSin c s k) = 𝟙 := by
  have h := unitPow_dot_eq c s hcs k 0
  rw [Nat.add_zero] at h
  simpa [uCos, unitPow] using h

theorem uCos_abs_le_one (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙) (k : Nat) :
    ((⊖𝟙) ≼ uCos c s k) ∧ (uCos c s k ≼ 𝟙) := by
  have hnorm := unitPow_norm_one c s hcs k
  have hs2 : 𝟘 ≼ (uSin c s k ⊠ uSin c s k) := sq_nonneg (uSin c s k)
  have hle : (uCos c s k ⊠ uCos c s k) ≼ 𝟙 := by
    have := le_add_of_nonneg_right (a := uCos c s k ⊠ uCos c s k) hs2
    rw [hnorm] at this
    exact this
  exact abs_le_one_of_sq_le_one hle

/-- Real and imaginary parts of sum_{j} a_j * z^{shift + j}. -/
def polyRe (c s : R) : Nat → List Int → R
  | _, [] => 𝟘
  | sh, a :: as => (ι a ⊠ uCos c s sh) ⊞ polyRe c s (sh + 1) as

def polyIm (c s : R) : Nat → List Int → R
  | _, [] => 𝟘
  | sh, a :: as => (ι a ⊠ uSin c s sh) ⊞ polyIm c s (sh + 1) as

/-- Weighted cosine tail sum: sum_{j} r_j * uCos(sh + j). -/
def cosSum (c s : R) : Nat → List Int → R
  | _, [] => 𝟘
  | sh, r :: rs => (ι r ⊠ uCos c s sh) ⊞ cosSum c s (sh + 1) rs

/-- Full cosine polynomial r_0 + 2 * sum_{k >= 1} r_k * cos(k*theta). -/
def cosPoly (c s : R) : List Int → R
  | [] => 𝟘
  | r0 :: rs => ι r0 ⊞ (ι 2 ⊠ cosSum c s 1 rs)

theorem poly_cross_dot (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙) :
    ∀ (sh k : Nat) (as : List Int),
      (uCos c s sh ⊠ polyRe c s (sh + k) as) ⊞ (uSin c s sh ⊠ polyIm c s (sh + k) as) =
      cosSum c s k as
  | _, _, [] => by
    simp only [polyRe, polyIm, cosSum, mul_zero, add_zero]
  | sh, k, a :: as => by
    simp only [polyRe, polyIm, cosSum]
    rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib]
    have hrear :
        ((uCos c s sh ⊠ (ι a ⊠ uCos c s (sh + k))) ⊞ (uCos c s sh ⊠ polyRe c s (sh + k + 1) as)) ⊞
        ((uSin c s sh ⊠ (ι a ⊠ uSin c s (sh + k))) ⊞ (uSin c s sh ⊠ polyIm c s (sh + k + 1) as)) =
        ((uCos c s sh ⊠ (ι a ⊠ uCos c s (sh + k))) ⊞ (uSin c s sh ⊠ (ι a ⊠ uSin c s (sh + k)))) ⊞
        ((uCos c s sh ⊠ polyRe c s (sh + k + 1) as) ⊞ (uSin c s sh ⊠ polyIm c s (sh + k + 1) as)) := by
      rw [OrdCommRing.add_assoc, ← OrdCommRing.add_assoc (uCos c s sh ⊠ polyRe c s (sh + k + 1) as),
          OrdCommRing.add_comm (uCos c s sh ⊠ polyRe c s (sh + k + 1) as) (uSin c s sh ⊠ (ι a ⊠ uSin c s (sh + k))),
          OrdCommRing.add_assoc (uSin c s sh ⊠ (ι a ⊠ uSin c s (sh + k))), ← OrdCommRing.add_assoc]
    rw [hrear]
    have hhead :
        (uCos c s sh ⊠ (ι a ⊠ uCos c s (sh + k))) ⊞ (uSin c s sh ⊠ (ι a ⊠ uSin c s (sh + k))) =
        ι a ⊠ uCos c s k := by
      have hc1 : uCos c s sh ⊠ (ι a ⊠ uCos c s (sh + k)) = ι a ⊠ (uCos c s sh ⊠ uCos c s (sh + k)) := by
        rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (uCos c s sh) (ι a), OrdCommRing.mul_assoc]
      have hs1 : uSin c s sh ⊠ (ι a ⊠ uSin c s (sh + k)) = ι a ⊠ (uSin c s sh ⊠ uSin c s (sh + k)) := by
        rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (uSin c s sh) (ι a), OrdCommRing.mul_assoc]
      rw [hc1, hs1, ← OrdCommRing.left_distrib, unitPow_dot_eq c s hcs sh k]
    have hidx : sh + k + 1 = sh + (k + 1) := Nat.add_assoc sh k 1
    rw [hhead, hidx, poly_cross_dot c s hcs sh (k + 1) as]

/-! ### Part 3: Exact Integer Autocorrelation & Residual Operations -/

def zipAddInt : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAddInt xs ys

def scaleInt (m : Int) : List Int → List Int
  | [] => []
  | x :: xs => (m * x) :: scaleInt m xs

/-- Exact integer autocorrelation list: r_k = sum_{j} a_j * a_{j+k}. -/
def autocorrList : List Int → List Int
  | [] => []
  | a :: as =>
    match autocorrList as with
    | [] => [a * a]
    | r0 :: rs => (a * a + r0) :: zipAddInt (scaleInt a as) rs

/-- Textbook mathematical autocorrelation sum at lag k. -/
def autocorrSum : List Int → Nat → Int
  | [], _ => 0
  | a :: as, 0 => a * a + autocorrSum as 0
  | a :: as, k + 1 => a * as.getD k 0 + autocorrSum as (k + 1)

theorem getD_zipAddInt : ∀ (xs ys : List Int) (k : Nat),
    (zipAddInt xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0
  | [], ys, k => by simp [zipAddInt]
  | x :: xs, [], k => by simp [zipAddInt]
  | x :: xs, y :: ys, 0 => by simp [zipAddInt]
  | x :: xs, y :: ys, k + 1 => by
    simp only [zipAddInt, List.getD_cons_succ]
    exact getD_zipAddInt xs ys k

theorem getD_scaleInt (m : Int) : ∀ (xs : List Int) (k : Nat),
    (scaleInt m xs).getD k 0 = m * xs.getD k 0
  | [], _ => by simp [scaleInt]
  | x :: xs, 0 => by simp [scaleInt]
  | x :: xs, k + 1 => by
    simp only [scaleInt, List.getD_cons_succ]
    exact getD_scaleInt m xs k

/-- Exact equivalence between `autocorrList` and the textbook autocorrelation sum `autocorrSum`. -/
theorem autocorrList_getD_eq_sum : ∀ (xs : List Int) (k : Nat),
    (autocorrList xs).getD k 0 = autocorrSum xs k
  | [], _ => by simp [autocorrList, autocorrSum]
  | a :: as, k => by
    have ih := autocorrList_getD_eq_sum as
    cases hrec : autocorrList as with
    | nil =>
      cases k with
      | zero =>
        have h0 := ih 0
        rw [hrec] at h0
        simp only [List.getD_nil] at h0
        simp [autocorrList, hrec, autocorrSum, ← h0]
      | succ k' =>
        have h_as_nil : as = [] := by
          cases as with
          | nil => rfl
          | cons b bs =>
            cases hb : autocorrList bs <;> simp [autocorrList, hb] at hrec
        subst h_as_nil
        simp [autocorrList, autocorrSum]
    | cons r0 rs =>
      cases k with
      | zero =>
        have h0 := ih 0
        rw [hrec] at h0
        simp only [List.getD_cons_zero] at h0
        simp [autocorrList, hrec, autocorrSum, h0]
      | succ k' =>
        have hk := ih (k' + 1)
        rw [hrec] at hk
        simp only [List.getD_cons_succ] at hk
        simp only [autocorrList, hrec, List.getD_cons_succ, autocorrSum, getD_zipAddInt, getD_scaleInt, hk]

theorem cosSum_zipAddInt (c s : R) : ∀ (sh : Nat) (xs ys : List Int),
    cosSum c s sh (zipAddInt xs ys) = cosSum c s sh xs ⊞ cosSum c s sh ys
  | _, [], ys => by simp only [zipAddInt, cosSum, OrdCommRing.zero_add]
  | _, x :: xs, [] => by simp only [zipAddInt, cosSum, add_zero]
  | sh, x :: xs, y :: ys => by
    simp only [zipAddInt, cosSum]
    rw [OrdCommRing.ofInt_add, right_distrib, cosSum_zipAddInt c s (sh + 1) xs ys]
    rw [OrdCommRing.add_assoc, ← OrdCommRing.add_assoc (ι y ⊠ uCos c s sh),
        OrdCommRing.add_comm (ι y ⊠ uCos c s sh) (cosSum c s (sh + 1) xs),
        OrdCommRing.add_assoc (cosSum c s (sh + 1) xs), ← OrdCommRing.add_assoc]

theorem cosSum_scaleInt (c s : R) (m : Int) : ∀ (sh : Nat) (xs : List Int),
    cosSum c s sh (scaleInt m xs) = ι m ⊠ cosSum c s sh xs
  | _, [] => by simp only [scaleInt, cosSum, mul_zero]
  | sh, x :: xs => by
    simp only [scaleInt, cosSum]
    rw [OrdCommRing.ofInt_mul, OrdCommRing.mul_assoc, cosSum_scaleInt c s m (sh + 1) xs, ← OrdCommRing.left_distrib]

theorem cosPoly_zipAddInt (c s : R) : ∀ (xs ys : List Int),
    cosPoly c s (zipAddInt xs ys) = cosPoly c s xs ⊞ cosPoly c s ys
  | [], ys => by simp only [zipAddInt, cosPoly, OrdCommRing.zero_add]
  | x :: xs, [] => by simp only [zipAddInt, cosPoly, add_zero]
  | x :: xs, y :: ys => by
    simp only [zipAddInt, cosPoly]
    rw [OrdCommRing.ofInt_add, cosSum_zipAddInt, OrdCommRing.left_distrib]
    rw [OrdCommRing.add_assoc, ← OrdCommRing.add_assoc (ι y),
        OrdCommRing.add_comm (ι y) (ι 2 ⊠ cosSum c s 1 xs),
        OrdCommRing.add_assoc (ι 2 ⊠ cosSum c s 1 xs), ← OrdCommRing.add_assoc]

theorem cosPoly_scaleInt (c s : R) (m : Int) : ∀ (xs : List Int),
    cosPoly c s (scaleInt m xs) = ι m ⊠ cosPoly c s xs
  | [] => by simp only [scaleInt, cosPoly, mul_zero]
  | x :: xs => by
    simp only [scaleInt, cosPoly]
    rw [OrdCommRing.ofInt_mul, cosSum_scaleInt, OrdCommRing.left_distrib]
    rw [← OrdCommRing.mul_assoc (ι 2) (ι m), OrdCommRing.mul_comm (ι 2) (ι m), OrdCommRing.mul_assoc]

/-- Exact algebraic Parseval-autocorrelation identity on the unit circle. -/
theorem polyNormSq_eq_autocorr (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙) :
    ∀ (sh : Nat) (a : List Int),
      (polyRe c s sh a ⊠ polyRe c s sh a) ⊞ (polyIm c s sh a ⊠ polyIm c s sh a) =
      cosPoly c s (autocorrList a)
  | _, [] => by
    simp only [polyRe, polyIm, autocorrList, cosPoly, mul_zero, add_zero]
  | sh, a :: as => by
    simp only [polyRe, polyIm]
    let Ar := ι a ⊠ uCos c s sh
    let Br := polyRe c s (sh + 1) as
    let Ai := ι a ⊠ uSin c s sh
    let Bi := polyIm c s (sh + 1) as
    have hsq :
        ((Ar ⊞ Br) ⊠ (Ar ⊞ Br)) ⊞ ((Ai ⊞ Bi) ⊠ (Ai ⊞ Bi)) =
        ((Ar ⊠ Ar) ⊞ (Ai ⊠ Ai)) ⊞
        ((ι 2 ⊠ ((Ar ⊠ Br) ⊞ (Ai ⊠ Bi))) ⊞ ((Br ⊠ Br) ⊞ (Bi ⊠ Bi))) := by
      have h2 : ∀ x : R, x ⊞ x = ι 2 ⊠ x := by
        intro x
        have h11 : (2 : Int) = 1 + 1 := rfl
        rw [h11, OrdCommRing.ofInt_add, OrdCommRing.ofInt_one, right_distrib, OrdCommRing.one_mul]
      have sq_exp : ∀ u v : R, (u ⊞ v) ⊠ (u ⊞ v) = (u ⊠ u) ⊞ ((ι 2 ⊠ (u ⊠ v)) ⊞ (v ⊠ v)) := by
        intro u v
        rw [right_distrib, OrdCommRing.left_distrib, OrdCommRing.left_distrib]
        rw [OrdCommRing.mul_comm v u, OrdCommRing.add_assoc, ← OrdCommRing.add_assoc (u ⊠ v) (u ⊠ v), h2]
      rw [sq_exp Ar Br, sq_exp Ai Bi]
      rw [OrdCommRing.left_distrib]
      -- Rearrange (U1 + (M1 + V1)) + (U2 + (M2 + V2)) = (U1 + U2) + ((M1 + M2) + (V1 + V2))
      have swap4 : ∀ x1 y1 x2 y2 : R, (x1 ⊞ y1) ⊞ (x2 ⊞ y2) = (x1 ⊞ x2) ⊞ (y1 ⊞ y2) := by
        intro x1 y1 x2 y2
        rw [OrdCommRing.add_assoc, ← OrdCommRing.add_assoc y1 x2 y2, OrdCommRing.add_comm y1 x2,
            OrdCommRing.add_assoc x2 y1 y2, ← OrdCommRing.add_assoc]
      rw [swap4 (Ar ⊠ Ar) _ (Ai ⊠ Ai) _, swap4 (ι 2 ⊠ (Ar ⊠ Br)) (Br ⊠ Br) (ι 2 ⊠ (Ai ⊠ Bi)) (Bi ⊠ Bi)]
    rw [hsq]
    have hhead : (Ar ⊠ Ar) ⊞ (Ai ⊠ Ai) = ι (a * a) := by
      simp only [Ar, Ai]
      have hr : (ι a ⊠ uCos c s sh) ⊠ (ι a ⊠ uCos c s sh) = ι (a * a) ⊠ (uCos c s sh ⊠ uCos c s sh) := by
        rw [OrdCommRing.ofInt_mul, OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc (uCos c s sh) (ι a),
            OrdCommRing.mul_comm (uCos c s sh) (ι a), OrdCommRing.mul_assoc (ι a), ← OrdCommRing.mul_assoc]
      have hi : (ι a ⊠ uSin c s sh) ⊠ (ι a ⊠ uSin c s sh) = ι (a * a) ⊠ (uSin c s sh ⊠ uSin c s sh) := by
        rw [OrdCommRing.ofInt_mul, OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc (uSin c s sh) (ι a),
            OrdCommRing.mul_comm (uSin c s sh) (ι a), OrdCommRing.mul_assoc (ι a), ← OrdCommRing.mul_assoc]
      rw [hr, hi, ← OrdCommRing.left_distrib, unitPow_norm_one c s hcs sh, mul_one]
    have hcross : (Ar ⊠ Br) ⊞ (Ai ⊠ Bi) = ι a ⊠ cosSum c s 1 as := by
      simp only [Ar, Ai, Br, Bi]
      rw [OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, ← OrdCommRing.left_distrib]
      rw [poly_cross_dot c s hcs sh 1 as]
    have ih := polyNormSq_eq_autocorr c s hcs (sh + 1) as
    rw [hhead, hcross, ih]
    cases hrec : autocorrList as with
    | nil =>
      have h_as_nil : as = [] := by
        cases as with
        | nil => rfl
        | cons b bs =>
          cases hb : autocorrList bs <;> simp [autocorrList, hb] at hrec
      subst h_as_nil
      simp only [autocorrList, cosPoly, cosSum, mul_zero, add_zero]
    | cons r0 rs =>
      simp only [autocorrList, hrec, cosPoly]
      rw [OrdCommRing.ofInt_add, cosSum_zipAddInt, cosSum_scaleInt, OrdCommRing.left_distrib]
      rw [← OrdCommRing.add_assoc (ι 2 ⊠ (ι a ⊠ cosSum c s 1 as)) (ι r0),
          OrdCommRing.add_comm (ι 2 ⊠ (ι a ⊠ cosSum c s 1 as)) (ι r0),
          OrdCommRing.add_assoc (ι r0),
          ← OrdCommRing.add_assoc (ι (a * a)) (ι r0)]

/-! ### Part 4: Diagonal Dominance & Exact Fejer-Riesz SOS Bound Theorem -/

def sumAbsInt : List Int → Int
  | [] => 0
  | x :: xs => Int.ofNat x.natAbs + sumAbsInt xs

theorem int_mul_unitCos_ge_neg_abs (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙) (d : Int) (k : Nat) :
    (⊖(ι (Int.ofNat d.natAbs))) ≼ (ι d ⊠ uCos c s k) := by
  have ⟨hlo, hhi⟩ := uCos_abs_le_one c s hcs k
  cases h : decide ((0 : Int) ≤ d) with
  | true =>
    have hd_nonneg : (0 : Int) ≤ d := of_decide_eq_true h
    have habs : Int.ofNat d.natAbs = d := Int.natAbs_of_nonneg hd_nonneg
    rw [habs]
    have h0d : (𝟘 : R) ≼ ι d := by
      rw [← OrdCommRing.ofInt_zero]
      exact OrdCommRing.ofInt_le 0 d hd_nonneg
    have h1 : 𝟘 ≼ (uCos c s k ⊟ (⊖𝟙)) := sub_nonneg_of_le hlo
    have h2 : 𝟘 ≼ (ι d ⊠ (uCos c s k ⊟ (⊖𝟙))) := OrdCommRing.mul_nonneg _ _ h0d h1
    apply le_of_sub_nonneg
    have heq : (ι d ⊠ uCos c s k) ⊟ (⊖(ι d)) = ι d ⊠ (uCos c s k ⊟ (⊖𝟙)) := by
      simp only [sub]
      rw [OrdCommRing.left_distrib, neg_neg, neg_neg, mul_one]
    rw [heq]
    exact h2
  | false =>
    have hd_lt : d < 0 := Int.not_le.mp (of_decide_eq_false h)
    have hd_le : d ≤ 0 := Int.le_of_lt hd_lt
    have habs : Int.ofNat d.natAbs = -d := by
      have hn : 0 ≤ -d := Int.neg_nonneg_of_nonpos hd_le
      have h1 : (-d).natAbs = d.natAbs := Int.natAbs_neg d
      rw [← h1]
      exact Int.natAbs_of_nonneg hn
    rw [habs, OrdCommRing.ofInt_neg, neg_neg]
    have h0nd : (𝟘 : R) ≼ ι (-d) := by
      rw [← OrdCommRing.ofInt_zero]
      exact OrdCommRing.ofInt_le 0 (-d) (Int.neg_nonneg_of_nonpos hd_le)
    have h1 : 𝟘 ≼ (𝟙 ⊟ uCos c s k) := sub_nonneg_of_le hhi
    have h2 : 𝟘 ≼ (ι (-d) ⊠ (𝟙 ⊟ uCos c s k)) := OrdCommRing.mul_nonneg _ _ h0nd h1
    apply le_of_sub_nonneg
    have heq : (ι d ⊠ uCos c s k) ⊟ ι d = ι (-d) ⊠ (𝟙 ⊟ uCos c s k) := by
      simp only [sub]
      rw [OrdCommRing.ofInt_neg, OrdCommRing.left_distrib, mul_one, mul_neg, neg_mul, neg_neg, OrdCommRing.add_comm]
    rw [heq]
    exact h2

theorem cosSum_ge_neg_sumAbs (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙) :
    ∀ (sh : Nat) (rs : List Int),
      (⊖(ι (sumAbsInt rs))) ≼ cosSum c s sh rs
  | _, [] => by
    simp only [sumAbsInt, cosSum, OrdCommRing.ofInt_zero, neg_zero]
    exact OrdCommRing.le_refl 𝟘
  | sh, r :: rs => by
    simp only [sumAbsInt, cosSum]
    rw [OrdCommRing.ofInt_add, neg_add_dist]
    exact add_le_add _ _ _ _
      (int_mul_unitCos_ge_neg_abs c s hcs r sh)
      (cosSum_ge_neg_sumAbs c s hcs (sh + 1) rs)

theorem cosPoly_nonneg_of_diag_dom (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙)
    (r0 : Int) (rs : List Int) (hdom : 2 * sumAbsInt rs ≤ r0) :
    𝟘 ≼ cosPoly c s (r0 :: rs) := by
  simp only [cosPoly]
  have htail := cosSum_ge_neg_sumAbs c s hcs 1 rs
  have h2_nonneg : (𝟘 : R) ≼ ι 2 := by
    rw [← OrdCommRing.ofInt_zero]
    exact OrdCommRing.ofInt_le 0 2 (by decide)
  have hsub : 𝟘 ≼ (cosSum c s 1 rs ⊟ (⊖(ι (sumAbsInt rs)))) := sub_nonneg_of_le htail
  have hmul : 𝟘 ≼ (ι 2 ⊠ (cosSum c s 1 rs ⊟ (⊖(ι (sumAbsInt rs))))) :=
    OrdCommRing.mul_nonneg _ _ h2_nonneg hsub
  have htail2 : (⊖(ι (2 * sumAbsInt rs))) ≼ (ι 2 ⊠ cosSum c s 1 rs) := by
    apply le_of_sub_nonneg
    have heq : (ι 2 ⊠ cosSum c s 1 rs) ⊟ (⊖(ι (2 * sumAbsInt rs))) =
        ι 2 ⊠ (cosSum c s 1 rs ⊟ (⊖(ι (sumAbsInt rs)))) := by
      simp only [sub]
      rw [OrdCommRing.ofInt_mul, OrdCommRing.left_distrib, neg_neg, neg_neg]
    rw [heq]
    exact hmul
  have hdomR : ι (2 * sumAbsInt rs) ≼ ι r0 := OrdCommRing.ofInt_le _ _ hdom
  have hsum := add_le_add _ _ _ _ hdomR htail2
  rw [OrdCommRing.add_neg] at hsum
  exact hsum

/-- Residual cosine polynomial coefficients for K - D^2 * |g|^2 - |H|^2. -/
def residualList (K D : Int) (g H : List Int) : List Int :=
  zipAddInt [K] (zipAddInt (scaleInt (-(D * D)) (autocorrList g)) (scaleInt (-1) (autocorrList H)))

/-- General Exact Fejer-Riesz Sum-of-Squares Theorem:
    For ANY linearly ordered commutative ring R and ANY unit-circle point (c, s) with c^2 + s^2 = 1,
    if the exact integer residual K - D^2 * |g|^2 - |H|^2 is diagonally dominant (2 * sum|delta_k| <= delta_0),
    then D^2 * (polyRe g^2 + polyIm g^2) <= K. -/
theorem fejer_riesz_sos_bound (c s : R) (hcs : (c ⊠ c) ⊞ (s ⊠ s) = 𝟙)
    (K D : Int) (g H : List Int)
    (r0 : Int) (rs : List Int)
    (hres : residualList K D g H = r0 :: rs)
    (hdom : 2 * sumAbsInt rs ≤ r0) :
    (ι (D * D) ⊠ ((polyRe c s 0 g ⊠ polyRe c s 0 g) ⊞ (polyIm c s 0 g ⊠ polyIm c s 0 g))) ≼ ι K := by
  have hg := polyNormSq_eq_autocorr c s hcs 0 g
  have hH := polyNormSq_eq_autocorr c s hcs 0 H
  have hcos_res : cosPoly c s (residualList K D g H) =
      ι K ⊟ ((ι (D * D) ⊠ cosPoly c s (autocorrList g)) ⊞ cosPoly c s (autocorrList H)) := by
    unfold residualList
    rw [cosPoly_zipAddInt, cosPoly_zipAddInt, cosPoly_scaleInt, cosPoly_scaleInt]
    have hK : cosPoly c s [K] = ι K := by
      simp only [cosPoly, cosSum, mul_zero, add_zero]
    rw [hK, OrdCommRing.ofInt_neg, OrdCommRing.ofInt_neg, OrdCommRing.ofInt_one]
    rw [neg_mul, neg_mul, OrdCommRing.one_mul, ← neg_add_dist]
    rfl
  have hnonneg_res : 𝟘 ≼ cosPoly c s (residualList K D g H) := by
    rw [hres]
    exact cosPoly_nonneg_of_diag_dom c s hcs r0 rs hdom
  rw [hcos_res] at hnonneg_res
  have hle_sum : (ι (D * D) ⊠ cosPoly c s (autocorrList g)) ⊞ cosPoly c s (autocorrList H) ≼ ι K :=
    le_of_sub_nonneg hnonneg_res
  have hH_nonneg : 𝟘 ≼ cosPoly c s (autocorrList H) := by
    rw [← hH]
    have h1 := sq_nonneg (polyRe c s 0 H)
    have h2 := sq_nonneg (polyIm c s 0 H)
    have h3 := add_le_add _ _ _ _ h1 h2
    rw [add_zero] at h3
    exact h3
  have hdrop : (ι (D * D) ⊠ cosPoly c s (autocorrList g)) ≼
      (ι (D * D) ⊠ cosPoly c s (autocorrList g)) ⊞ cosPoly c s (autocorrList H) :=
    le_add_of_nonneg_right hH_nonneg
  rw [hg]
  exact OrdCommRing.le_trans _ _ _ hdrop hle_sum

end RingLemmas

/-- Consistency witness: Int itself instantiates `OrdCommRing`. -/
instance : OrdCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  le := Int.le
  ofInt := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  le_total := Int.le_total
  add_le_add_left := fun _ _ c h => Int.add_le_add_left h c
  mul_nonneg := @Int.mul_nonneg
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_neg := fun _ => rfl
  ofInt_mul := fun _ _ => rfl
  ofInt_le := fun _ _ h => h

/-! ### Part 5: Concrete High-Degree Witnesses, Skew-Symmetry, and Certified Bounds -/

def isLittlewood : List Int → Bool
  | [] => true
  | x :: xs => decide (x = 1 ∨ x = -1) && isLittlewood xs

theorem isLittlewood_implies_pm_one :
    ∀ (xs : List Int), isLittlewood xs = true → ∀ x, x ∈ xs → x = 1 ∨ x = -1
  | [], _, _, h => nomatch h
  | a :: as, h, x, hx => by
    have ⟨h1, h2⟩ : decide (a = 1 ∨ a = -1) = true ∧ isLittlewood as = true := by
      cases hc : decide (a = 1 ∨ a = -1) <;> cases hr : isLittlewood as <;>
        simp [isLittlewood, hc, hr] at h ⊢
    cases hx with
    | head => exact of_decide_eq_true h1
    | tail _ hmem => exact isLittlewood_implies_pm_one as h2 x hmem

def checkSkewFrom (xs : List Int) (n k : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let sign : Int := if (k - j) % 2 == 0 then 1 else -1
    (xs.getD (n - 1 - j) 0 == sign * xs.getD j 0) && checkSkewFrom xs n k j

/-- Exact odd-length skew-symmetry predicate: N = 2k + 1 and c_{N-1-j} = (-1)^(k-j) * c_j for 0 <= j < k. -/
def isSkewSymmetric (xs : List Int) : Bool :=
  let n := xs.length
  (n % 2 == 1) && checkSkewFrom xs n ((n - 1) / 2) ((n - 1) / 2)

/-! ### Witness 81: N = 81 (degree 80), scale D = 100000000 -/

def g81 : List Int := [
  1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1,
  1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1,
  1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1,
  1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1,
  1, 1, 1, -1, -1, -1, 1, 1, 1
]

def H81 : List Int := [
  585749778, 0, -108781715, 0, 37666526, 0,
  99773453, 0, 35383058, 0, -13146236, 0,
  -81213609, 0, 46205044, 0, 111293241, 0,
  75847461, 0, -6266583, 0, 123410089, 0,
  17044302, 0, -93227046, 0, 137977628, 0,
  78938499, 0, 5599747, 0, 3202646, 0,
  -89091179, 0, 20997902, 0, -1477587, 0,
  -22872650, 0, -15778620, 0, -102937508, 0,
  65450798, 0, 43152722, 0, -12424227, 0,
  8413293, 0, 19999177, 0, 50884641, 0,
  -89646399, 0, -77966006, 0, -14186490, 0,
  -17871598, 0, -17650123, 0, -14481415, 0,
  -14393213, 0, -16527269, 0, -19733654, 0,
  -20242665, 0, -17072136
]

def D81 : Int := 100000000
def K81 : Int := 1300002918501915262

theorem g81_length : g81.length = 81 := by decide

theorem g81_is_littlewood : isLittlewood g81 = true := by decide

theorem g81_coeffs_pm_one : ∀ x, x ∈ g81 → x = 1 ∨ x = -1 :=
  isLittlewood_implies_pm_one g81 g81_is_littlewood

theorem g81_is_skew_symmetric : isSkewSymmetric g81 = true := by decide

def res81_head : Int := (residualList K81 D81 g81 H81).headD 0
def res81_tail : List Int := (residualList K81 D81 g81 H81).tail

theorem res81_eq : residualList K81 D81 g81 H81 = res81_head :: res81_tail := by
  decide

theorem res81_diag_dom : 2 * sumAbsInt res81_tail ≤ res81_head := by
  decide

/-- Exact Zero-Float Fejer-Riesz SOS Bound for N = 81 (degree 80):
    For EVERY linearly ordered commutative ring R and EVERY unit-circle point c^2 + s^2 = 1:
      D81^2 * |g81(c + i*s)|^2 <= K81. -/
theorem flat_littlewood_n81_sos_bound {R : Type} [OrdCommRing R] (c s : R)
    (hcs : OrdCommRing.add (OrdCommRing.mul c c) (OrdCommRing.mul s s) = OrdCommRing.one) :
    OrdCommRing.le
      (OrdCommRing.mul (OrdCommRing.ofInt (D81 * D81))
        (OrdCommRing.add
          (OrdCommRing.mul (polyRe c s 0 g81) (polyRe c s 0 g81))
          (OrdCommRing.mul (polyIm c s 0 g81) (polyIm c s 0 g81))))
      (OrdCommRing.ofInt K81) :=
  fejer_riesz_sos_bound c s hcs K81 D81 g81 H81 res81_head res81_tail res81_eq res81_diag_dom

/-- Certified strict Parseval ratio strictly below 1.266864 (exact /sqrt(81)):
    K81 / (81 * D81^2) < (1266864 / 1000000)^2. -/
theorem flat_littlewood_n81_lt_1_266864 :
    K81 * (1000000 * 1000000) < 81 * (D81 * D81) * (1266864 * 1266864) := by
  decide

/-- Certified strict Parseval ratio strictly below the 1.280727 numerical mark:
    K81 / (81 * D81^2) < (1280727 / 1000000)^2. -/
theorem flat_littlewood_n81_lt_1_280727 :
    K81 * (1000000 * 1000000) < 81 * (D81 * D81) * (1280727 * 1280727) := by
  decide

/-- Certified strict Parseval ratio strictly below Georgiev et al. (2025) Problem 6.28 (1.340925):
    K81 / (81 * D81^2) < (1340925 / 1000000)^2. -/
theorem flat_littlewood_n81_lt_1_340925 :
    K81 * (1000000 * 1000000) < 81 * (D81 * D81) * (1340925 * 1340925) := by
  decide

/-! ### Witness 73: N = 73 (degree 72), scale D = 100000000 -/

def g73 : List Int := [
  1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1,
  -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1,
  -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1,
  -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1,
  1
]

def H73 : List Int := [
  578541595, 0, -89492435, 0, 138283871, 0,
  -14119141, 0, 127033405, 0, -123446673, 0,
  -72557449, 0, 150785238, 0, -17646417, 0,
  -19710226, 0, 44622010, 0, -15744444, 0,
  36471277, 0, 4676409, 0, -10507817, 0,
  -32314392, 0, -16481935, 0, -64225074, 0,
  -7862861, 0, -10066530, 0, -40990525, 0,
  -31831753, 0, 68407182, 0, 13007066, 0,
  20403716, 0, -24621918, 0, -19171069, 0,
  -1518049, 0, 59474235, 0, -33850130, 0,
  -70542265, 0, 27186355, 0, -4958857, 0,
  38819568, 0, -5545800, 0, 49180798, 0,
  -17284842
]

def D73 : Int := 100000000
def K73 : Int := 1185036375381648330

theorem g73_length : g73.length = 73 := by decide

theorem g73_is_littlewood : isLittlewood g73 = true := by decide

theorem g73_coeffs_pm_one : ∀ x, x ∈ g73 → x = 1 ∨ x = -1 :=
  isLittlewood_implies_pm_one g73 g73_is_littlewood

theorem g73_is_skew_symmetric : isSkewSymmetric g73 = true := by decide

def res73_head : Int := (residualList K73 D73 g73 H73).headD 0
def res73_tail : List Int := (residualList K73 D73 g73 H73).tail

theorem res73_eq : residualList K73 D73 g73 H73 = res73_head :: res73_tail := by
  decide

theorem res73_diag_dom : 2 * sumAbsInt res73_tail ≤ res73_head := by
  decide

/-- Exact Zero-Float Fejer-Riesz SOS Bound for N = 73 (degree 72):
    For EVERY linearly ordered commutative ring R and EVERY unit-circle point c^2 + s^2 = 1:
      D73^2 * |g73(c + i*s)|^2 <= K73. -/
theorem flat_littlewood_n73_sos_bound {R : Type} [OrdCommRing R] (c s : R)
    (hcs : OrdCommRing.add (OrdCommRing.mul c c) (OrdCommRing.mul s s) = OrdCommRing.one) :
    OrdCommRing.le
      (OrdCommRing.mul (OrdCommRing.ofInt (D73 * D73))
        (OrdCommRing.add
          (OrdCommRing.mul (polyRe c s 0 g73) (polyRe c s 0 g73))
          (OrdCommRing.mul (polyIm c s 0 g73) (polyIm c s 0 g73))))
      (OrdCommRing.ofInt K73) :=
  fejer_riesz_sos_bound c s hcs K73 D73 g73 H73 res73_head res73_tail res73_eq res73_diag_dom

/-- Certified strict Parseval ratio strictly below 1.274103 (exact /sqrt(73)):
    K73 / (73 * D73^2) < (1274103 / 1000000)^2. -/
theorem flat_littlewood_n73_lt_1_274103 :
    K73 * (1000000 * 1000000) < 73 * (D73 * D73) * (1274103 * 1274103) := by
  decide

/-- Certified strict Parseval ratio strictly below the 1.280727 numerical mark:
    K73 / (73 * D73^2) < (1280727 / 1000000)^2. -/
theorem flat_littlewood_n73_lt_1_280727 :
    K73 * (1000000 * 1000000) < 73 * (D73 * D73) * (1280727 * 1280727) := by
  decide

/-- Certified strict Parseval ratio strictly below Georgiev et al. (2025) Problem 6.28 (1.340925):
    K73 / (73 * D73^2) < (1340925 / 1000000)^2. -/
theorem flat_littlewood_n73_lt_1_340925 :
    K73 * (1000000 * 1000000) < 73 * (D73 * D73) * (1340925 * 1340925) := by
  decide

/-! ### Witness 105: N = 105 (degree 104), scale D = 100000000 -/

def g105 : List Int := [
  -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1,
  1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1,
  -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1,
  1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1,
  1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1
]

def H105 : List Int := [
  723137413, 0, -71583499, 0, -24429371, 0,
  -36611706, 0, -28101545, 0, 66443299, 0,
  -35619209, 0, 134343476, 0, -3325521, 0,
  47383239, 0, 42343095, 0, -5821510, 0,
  11423831, 0, -41736763, 0, -43029718, 0,
  -45466077, 0, -4107947, 0, -113526057, 0,
  -39737256, 0, -5618953, 0, -65707389, 0,
  80847680, 0, 41709320, 0, -41096275, 0,
  38032528, 0, 7146825, 0, 20368191, 0,
  -58589864, 0, -78655514, 0, 38253639, 0,
  107922776, 0, 87785798, 0, -12968011, 0,
  5303574, 0, 30510524, 0, 3713784, 0,
  58088567, 0, 24232667, 0, 3911488, 0,
  26981192, 0, -21345643, 0, 50596503, 0,
  -89302113, 0, -102960702, 0, 92871293, 0,
  -12271371, 0, -10469957, 0, 36026228, 0,
  -67152006, 0, 38708292, 0, -15800208, 0,
  -15197527, 0, -13828626
]

def D105 : Int := 100000000
def K105 : Int := 1719831720250092021

theorem g105_length : g105.length = 105 := by decide

theorem g105_is_littlewood : isLittlewood g105 = true := by decide

theorem g105_coeffs_pm_one : ∀ x, x ∈ g105 → x = 1 ∨ x = -1 :=
  isLittlewood_implies_pm_one g105 g105_is_littlewood

theorem g105_is_skew_symmetric : isSkewSymmetric g105 = true := by decide

def res105_head : Int := (residualList K105 D105 g105 H105).headD 0
def res105_tail : List Int := (residualList K105 D105 g105 H105).tail

theorem res105_eq : residualList K105 D105 g105 H105 = res105_head :: res105_tail := by
  decide

theorem res105_diag_dom : 2 * sumAbsInt res105_tail ≤ res105_head := by
  decide

/-- Exact Zero-Float Fejer-Riesz SOS Bound for N = 105 (degree 104):
    For EVERY linearly ordered commutative ring R and EVERY unit-circle point c^2 + s^2 = 1:
      D105^2 * |g105(c + i*s)|^2 <= K105. -/
theorem flat_littlewood_n105_sos_bound {R : Type} [OrdCommRing R] (c s : R)
    (hcs : OrdCommRing.add (OrdCommRing.mul c c) (OrdCommRing.mul s s) = OrdCommRing.one) :
    OrdCommRing.le
      (OrdCommRing.mul (OrdCommRing.ofInt (D105 * D105))
        (OrdCommRing.add
          (OrdCommRing.mul (polyRe c s 0 g105) (polyRe c s 0 g105))
          (OrdCommRing.mul (polyIm c s 0 g105) (polyIm c s 0 g105))))
      (OrdCommRing.ofInt K105) :=
  fejer_riesz_sos_bound c s hcs K105 D105 g105 H105 res105_head res105_tail res105_eq res105_diag_dom

/-- Certified strict Parseval ratio strictly below 1.279819 (exact /sqrt(105)):
    K105 / (105 * D105^2) < (1279819 / 1000000)^2. -/
theorem flat_littlewood_n105_lt_1_279819 :
    K105 * (1000000 * 1000000) < 105 * (D105 * D105) * (1279819 * 1279819) := by
  decide

/-- Certified strict Parseval ratio strictly below the 1.280727 numerical mark:
    K105 / (105 * D105^2) < (1280727 / 1000000)^2. -/
theorem flat_littlewood_n105_lt_1_280727 :
    K105 * (1000000 * 1000000) < 105 * (D105 * D105) * (1280727 * 1280727) := by
  decide

/-- Certified strict Parseval ratio strictly below Georgiev et al. (2025) Problem 6.28 (1.340925):
    K105 / (105 * D105^2) < (1340925 / 1000000)^2. -/
theorem flat_littlewood_n105_lt_1_340925 :
    K105 * (1000000 * 1000000) < 105 * (D105 * D105) * (1340925 * 1340925) := by
  decide

end FlatLittlewoodSOS
