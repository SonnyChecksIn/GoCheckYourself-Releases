/-
  FlatLittlewoodFejerRiesz.lean
  Standalone zero-Mathlib Lean 4.34.1 formalization (trustLevel = 0, complete kernel proof, zero warnings).

  Theorem 1 (Flat Littlewood Polynomials, Degree 70, N = 71):
    Exhibits an explicit degree-70 Littlewood polynomial g(z) = sum_{k=0}^{70} c_k z^k
    with c_k in {-1, +1} and an exact integer Fejer-Riesz spectral factor H(z) with scale D = 10000000,
    proving algebraically over EVERY linearly ordered commutative ring R (in particular R = Real,
    with c = cos(theta), s = sin(theta) for every real angle theta) that:
      c^2 + s^2 = 1  ->  D^2 * |g(c + i*s)|^2 <= K_bound = 11728234114364398.

  Instantiating R = Real with (c, s) = (cos(theta), sin(theta)) on paper yields,
  with ZERO floating-point arithmetic and ZERO grid discretization error:
    sup_{|z|=1} |g(z)| / sqrt(71) <= sqrt(11728234114364398 / (71 * 10^14)) < 1.285249.
  Context note: 1.340925 in Georgiev et al. (2025, arXiv:2511.02864, Problem 6.28) is for the
  distinct 70-coefficient (degree-69) problem, not directly comparable as an improvement here.
-/

set_option maxRecDepth 20000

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

/-! ### Part 5: Theorem 1 Concrete Degree-70 (N = 71) Littlewood Witness & Certificate -/

def g71 : List Int := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1,
  1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1,
  -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1,
  1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1
]

def H71 : List Int := [
  58354425, 0, -12561657, 0, 9745004, 0,
  1537400, 0, 4897448, 0, 3884477, 0,
  -339522, 0, 805740, 0, 7203375, 0,
  -9363362, 0, -5981821, 0, -3618773, 0,
  -2628999, 0, -5185102, 0, 9308676, 0,
  3864510, 0, -8348372, 0, 265594, 0,
  5238532, 0, -640531, 0, 17831717, 0,
  2243422, 0, -4140405, 0, -4465527, 0,
  -2813108, 0, 1787217, 0, -6018577, 0,
  -7054246, 0, -5394659, 0, 1426435, 0,
  1426004, 0, 1572957, 0, 1724529, 0,
  1875791, 0, 2082559, 0, 1713666
]

def D71 : Int := 10000000
def K71 : Int := 11728234114364398

def isLittlewood : List Int → Bool
  | [] => true
  | x :: xs => (x == 1 || x == -1) && isLittlewood xs

theorem g71_length : g71.length = 71 := by decide

theorem g71_is_littlewood : isLittlewood g71 = true := by decide

def res71_head : Int := (residualList K71 D71 g71 H71).headD 0
def res71_tail : List Int := (residualList K71 D71 g71 H71).tail

theorem res71_eq : residualList K71 D71 g71 H71 = res71_head :: res71_tail := by
  decide

theorem res71_diag_dom : 2 * sumAbsInt res71_tail ≤ res71_head := by
  decide

/-- Theorem 1 (Exact Zero-Float Flat Littlewood Bound, N = 71, degree 70):
    For EVERY linearly ordered commutative ring R (including the real numbers with
    c = cos(theta), s = sin(theta)) and EVERY unit-circle point c^2 + s^2 = 1:
      (10^7)^2 * |g71(c + i*s)|^2 <= 11728234114364398. -/
theorem flat_littlewood_n71_sos_bound {R : Type} [OrdCommRing R] (c s : R)
    (hcs : OrdCommRing.add (OrdCommRing.mul c c) (OrdCommRing.mul s s) = OrdCommRing.one) :
    OrdCommRing.le
      (OrdCommRing.mul (OrdCommRing.ofInt (D71 * D71))
        (OrdCommRing.add
          (OrdCommRing.mul (polyRe c s 0 g71) (polyRe c s 0 g71))
          (OrdCommRing.mul (polyIm c s 0 g71) (polyIm c s 0 g71))))
      (OrdCommRing.ofInt K71) :=
  fejer_riesz_sos_bound c s hcs K71 D71 g71 H71 res71_head res71_tail res71_eq res71_diag_dom

/-- Certified Parseval ratio strictly below 1.285249 (both /sqrt(71) and /sqrt(N) since N = 71):
    K71 / (71 * D71^2) < (1285249 / 1000000)^2. -/
theorem flat_littlewood_n71_lt_1_285249 :
    K71 * (1000000 * 1000000) < 71 * (D71 * D71) * (1285249 * 1285249) := by
  decide

/-- Certified Parseval ratio strictly below 1.3016:
    K71 / (71 * D71^2) < (13016 / 10000)^2. -/
theorem flat_littlewood_n71_lt_1_3016 :
    K71 * (10000 * 10000) < 71 * (D71 * D71) * (13016 * 13016) := by
  decide

/-- Purely numerical upper-threshold inequality: K71 / (71 * D71^2) < (1340925 / 1000000)^2.
    Note: 1.340925 is the published value for the distinct 70-coefficient (degree-69) problem in
    Georgiev et al. (2025, arXiv:2511.02864, Problem 6.28) and is not a same-instance comparison. -/
theorem flat_littlewood_n71_lt_1_340925 :
    K71 * (1000000 * 1000000) < 71 * (D71 * D71) * (1340925 * 1340925) := by
  decide

end FlatLittlewoodSOS
