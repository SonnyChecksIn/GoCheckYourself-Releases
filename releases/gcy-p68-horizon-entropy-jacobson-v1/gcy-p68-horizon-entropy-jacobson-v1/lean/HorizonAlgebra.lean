/-
  HorizonAlgebra.lean
  Standalone zero-Mathlib Lean 4.34.1 formalization for:
    "Direction-Dependent Horizon Entropy and Jacobson's Thermodynamic Derivation"

  Zero external dependencies (Lean core only), 0 sorry, 0 admit, 0 native_decide,
  0 Classical.choice (only propext and Quot.sound permitted at kernel replay).
-/

namespace HorizonEntropy

/-! ## Section 1: Abstract Characteristic-Zero and Ordered Fields (Zero Mathlib) -/

def natCastAux {F : Type} (z o : F) (addF : F → F → F) : Nat → F
  | 0 => z
  | n + 1 => addF (natCastAux z o addF n) o

class CommFieldCharZero (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero
  ofNat_ne_zero : ∀ n : Nat, n ≠ 0 → natCastAux zero one add n ≠ zero

namespace CommFieldCharZero

variable {F : Type} [CommFieldCharZero F]

instance instAssocAdd : Std.Associative (add (F := F)) := ⟨add_assoc⟩
instance instCommAdd : Std.Commutative (add (F := F)) := ⟨add_comm⟩
instance instAssocMul : Std.Associative (mul (F := F)) := ⟨mul_assoc⟩
instance instCommMul : Std.Commutative (mul (F := F)) := ⟨mul_comm⟩

def sub (a b : F) : F := add a (neg b)
def div (a b : F) : F := mul a (inv b)

def ofNat (n : Nat) : F := natCastAux zero one add n

def ofInt : Int → F
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : F) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : add b a = add c a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : F} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : neg (zero : F) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : F) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : F) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  calc add (add a b) (add (neg a) (neg b))
    _ = add (add a (neg a)) (add b (neg b)) := by ac_rfl
    _ = zero := by rw [add_right_neg, add_right_neg, zero_add]

theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : sub a a = zero :=
  add_right_neg a

theorem eq_of_sub_eq_zero {a b : F} (h : sub a b = zero) : a = b := by
  have h1 : add (sub a b) b = add zero b := congrArg (fun t => add t b) h
  unfold sub at h1
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : F} (h : a = b) : sub a b = zero := by
  rw [h, sub_self]

theorem inv_mul_cancel {a : F} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem mul_left_cancel_of_ne_zero {a b c : F} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  have h1 := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel ha, one_mul, one_mul] at h1
  exact h1

theorem eq_zero_of_mul_eq_zero_left {a b : F} (ha : a ≠ zero) (h : mul a b = zero) : b = zero := by
  apply mul_left_cancel_of_ne_zero ha
  rw [h, mul_zero]

theorem mul_ne_zero {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  exact hb (eq_zero_of_mul_eq_zero_left ha h)

theorem inv_ne_zero {a : F} (ha : a ≠ zero) : inv a ≠ zero := by
  intro hi
  have h := mul_inv_cancel a ha
  rw [hi, mul_zero] at h
  exact one_ne_zero h.symm

theorem inv_mul_eq_mul_inv {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) :
    inv (mul a b) = mul (inv a) (inv b) := by
  apply mul_left_cancel_of_ne_zero (mul_ne_zero ha hb)
  rw [mul_inv_cancel _ (mul_ne_zero ha hb)]
  calc one
    _ = mul one one := (mul_one one).symm
    _ = mul (mul a (inv a)) (mul b (inv b)) := by rw [mul_inv_cancel a ha, mul_inv_cancel b hb]
    _ = mul (mul a b) (mul (inv a) (inv b)) := by ac_rfl

theorem mul_inv_mul_cancel {a b : F} (hb : b ≠ zero) : mul (mul a (inv b)) b = a := by
  rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : F} (hb : b ≠ zero) : mul (div a b) b = a :=
  mul_inv_mul_cancel hb

theorem mul_div_cancel {a b : F} (hb : b ≠ zero) : div (mul a b) b = a := by
  unfold div
  rw [mul_assoc, mul_inv_cancel b hb, mul_one]

theorem div_self {a : F} (ha : a ≠ zero) : div a a = one :=
  mul_inv_cancel a ha

theorem ofNat_ne_zero_of_ne_zero {n : Nat} (hn : n ≠ 0) : (ofNat n : F) ≠ zero :=
  CommFieldCharZero.ofNat_ne_zero n hn

theorem ofNat_add (a b : Nat) : (ofNat (a + b) : F) = add (ofNat a) (ofNat b) := by
  induction b with
  | zero =>
    change ofNat a = add (ofNat a) zero
    rw [add_zero]
  | succ k ih =>
    change add (ofNat (a + k)) one = add (ofNat a) (add (ofNat k) one)
    rw [ih, add_assoc]

theorem ofNat_mul (a b : Nat) : (ofNat (a * b) : F) = mul (ofNat a) (ofNat b) := by
  induction b with
  | zero =>
    change zero = mul (ofNat a) zero
    rw [mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change add (mul (ofNat a) (ofNat k)) (ofNat a) = mul (ofNat a) (add (ofNat k) one)
    rw [left_distrib, mul_one]

theorem ofInt_zero : (ofInt 0 : F) = zero := rfl

theorem ofInt_one : (ofInt 1 : F) = one := by
  change add zero one = one
  rw [zero_add]

theorem ofInt_ofNat (n : Nat) : (ofInt (Int.ofNat n) : F) = ofNat n := rfl

theorem ofInt_neg_ofNat (n : Nat) : (ofInt (-(Int.ofNat n)) : F) = neg (ofNat n) := by
  cases n with
  | zero =>
    change zero = neg zero
    exact neg_zero.symm
  | succ k => rfl

theorem ofInt_neg (x : Int) : (ofInt (-x) : F) = neg (ofInt x) := by
  cases x with
  | ofNat n => exact ofInt_neg_ofNat n
  | negSucc n =>
    change ofNat (n + 1) = neg (neg (ofNat (n + 1)))
    exact (neg_neg _).symm

theorem ofInt_subNatNat (a b : Nat) :
    (ofInt (Int.subNatNat a b) : F) = sub (ofNat a) (ofNat b) := by
  unfold Int.subNatNat
  cases h : b - a with
  | zero =>
    have hle : b ≤ a := Nat.le_of_sub_eq_zero h
    have heq : a = b + (a - b) := (Nat.add_sub_of_le hle).symm
    change ofNat (a - b) = sub (ofNat a) (ofNat b)
    unfold sub
    apply add_right_cancel (a := ofNat b)
    rw [add_assoc, add_left_neg, add_zero, add_comm, ← ofNat_add, ← heq]
  | succ k =>
    have hgt : a < b := Nat.lt_of_sub_eq_succ h
    have heq : b = a + (k + 1) := by
      have h2 := Nat.add_sub_of_le (Nat.le_of_lt hgt)
      rw [h] at h2
      exact h2.symm
    change neg (ofNat (k + 1)) = sub (ofNat a) (ofNat b)
    unfold sub
    apply add_right_cancel (a := ofNat b)
    rw [add_assoc, add_left_neg, add_zero, heq, ofNat_add a (k + 1), add_comm (ofNat a) (ofNat (k + 1)),
        ← add_assoc, add_left_neg, zero_add]

theorem ofInt_add (x y : Int) : (ofInt (x + y) : F) = add (ofInt x) (ofInt y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNat_add a b
    | negSucc b =>
      change (ofInt (Int.subNatNat a (b + 1)) : F) = add (ofNat a) (neg (ofNat (b + 1)))
      exact ofInt_subNatNat a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b =>
      change (ofInt (Int.subNatNat b (a + 1)) : F) = add (neg (ofNat (a + 1))) (ofNat b)
      rw [add_comm]
      exact ofInt_subNatNat b (a + 1)
    | negSucc b =>
      change (neg (ofNat (a + b + 1 + 1)) : F) = add (neg (ofNat (a + 1))) (neg (ofNat (b + 1)))
      have hnat : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [hnat, ofNat_add, neg_add]

theorem ofInt_sub (x y : Int) : (ofInt (x - y) : F) = sub (ofInt x) (ofInt y) := by
  change ofInt (x + -y) = add (ofInt x) (neg (ofInt y))
  rw [ofInt_add, ofInt_neg]

theorem ofInt_mul (x y : Int) : (ofInt (x * y) : F) = mul (ofInt x) (ofInt y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNat_mul a b
    | negSucc b =>
      change ofInt (Int.negOfNat (a * (b + 1))) = mul (ofNat a) (neg (ofNat (b + 1)))
      rw [mul_neg, ← ofNat_mul]
      cases h : a * (b + 1) with
      | zero =>
        change zero = neg zero
        exact neg_zero.symm
      | succ k => rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      change ofInt (Int.negOfNat ((a + 1) * b)) = mul (neg (ofNat (a + 1))) (ofNat b)
      rw [neg_mul, ← ofNat_mul]
      cases h : (a + 1) * b with
      | zero =>
        change zero = neg zero
        exact neg_zero.symm
      | succ k => rfl
    | negSucc b =>
      change ofNat ((a + 1) * (b + 1)) = mul (neg (ofNat (a + 1))) (neg (ofNat (b + 1)))
      rw [neg_mul_neg, ofNat_mul]

end CommFieldCharZero

class OrderedFieldCharZero (F : Type) extends CommFieldCharZero F where
  pos : F → Prop
  pos_one : pos one
  pos_add : ∀ a b : F, pos a → pos b → pos (add a b)
  pos_mul : ∀ a b : F, pos a → pos b → pos (mul a b)
  pos_ne_zero : ∀ a : F, pos a → a ≠ zero
  pos_inv : ∀ a : F, pos a → pos (inv a)
  trichotomy : ∀ a : F, a = zero ∨ pos a ∨ pos (neg a)

namespace OrderedFieldCharZero

open CommFieldCharZero

variable {F : Type} [OrderedFieldCharZero F]

def lt (a b : F) : Prop := pos (sub b a)

theorem pos_one_add_eps_sq {eps : F} (he : pos eps) (z : F) :
    pos (add one (mul eps (mul z z))) := by
  rcases trichotomy z with rfl | hp | hn
  · rw [mul_zero, mul_zero, add_zero]
    exact pos_one
  · exact pos_add one _ pos_one (pos_mul eps _ he (pos_mul z z hp hp))
  · have hzz : pos (mul z z) := by
      rw [← neg_mul_neg]
      exact pos_mul (neg z) (neg z) hn hn
    exact pos_add one _ pos_one (pos_mul eps _ he hzz)

theorem pos_ofNat_succ (n : Nat) : pos (ofNat (n + 1) : F) := by
  induction n with
  | zero =>
    change pos (add zero one)
    rw [zero_add]
    exact pos_one
  | succ k ih =>
    change pos (add (ofNat (k + 1)) one)
    exact pos_add _ _ ih pos_one

end OrderedFieldCharZero

/-! ## Section 2: Concrete Rational Model `Q` (Non-Vacuity of `OrderedFieldCharZero`) -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def rawQEquiv (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem rawQEquiv_refl (a : RawQ) : rawQEquiv a a := rfl
theorem rawQEquiv_symm {a b : RawQ} (h : rawQEquiv a b) : rawQEquiv b a := h.symm

theorem rawQEquiv_trans {a b c : RawQ} (hab : rawQEquiv a b) (hbc : rawQEquiv b c) :
    rawQEquiv a c := by
  unfold rawQEquiv at *
  have h1 : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) :=
    congrArg (fun t => t * (c.den : Int)) hab
  have h2 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
      _ = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
      _ = b.num * (a.den : Int) * (c.den : Int) := h1
      _ = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
      _ = c.num * (b.den : Int) * (a.den : Int) := congrArg (fun t => t * (a.den : Int)) hbc
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have hbne : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  exact Int.eq_of_mul_eq_mul_right hbne h2

def rawQSetoid : Setoid RawQ where
  r := rawQEquiv
  iseqv := ⟨rawQEquiv_refl, rawQEquiv_symm, rawQEquiv_trans⟩

def Q : Type := Quotient rawQSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk rawQSetoid ⟨n, d, hd⟩
def qZero : Q := mk 0 1 (by decide)
def qOne : Q := mk 1 1 (by decide)

def qAddRaw (a b : RawQ) : RawQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNegRaw (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩

def qMulRaw (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvRaw (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩

def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk rawQSetoid (qAddRaw a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    show rawQEquiv (qAddRaw a1 b1) (qAddRaw a2 b2)
    change rawQEquiv a1 a2 at ha
    change rawQEquiv b1 b2 at hb
    unfold rawQEquiv qAddRaw at *
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by ac_rfl
    have h2 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by ac_rfl
    have h3 : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by ac_rfl
    have h4 : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by ac_rfl
    rw [h1, h2, h3, h4, ha, hb])

def qNeg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk rawQSetoid (qNegRaw a)) (by
    intro a b hab
    apply Quotient.sound
    show rawQEquiv (qNegRaw a) (qNegRaw b)
    change rawQEquiv a b at hab
    unfold rawQEquiv qNegRaw at *
    rw [Int.neg_mul, Int.neg_mul, hab])

def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk rawQSetoid (qMulRaw a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    show rawQEquiv (qMulRaw a1 b1) (qMulRaw a2 b2)
    change rawQEquiv a1 a2 at ha
    change rawQEquiv b1 b2 at hb
    unfold rawQEquiv qMulRaw at *
    simp only [Int.natCast_mul]
    calc (a1.num * b1.num) * (↑a2.den * ↑b2.den)
      _ = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by ac_rfl
      _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
      _ = (a2.num * b2.num) * (↑a1.den * ↑b1.den) := by ac_rfl)

def qInv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk rawQSetoid (qInvRaw a)) (by
    intro a b hab
    apply Quotient.sound
    show rawQEquiv (qInvRaw a) (qInvRaw b)
    change rawQEquiv a b at hab
    unfold rawQEquiv at hab
    unfold rawQEquiv qInvRaw
    have ha_pos : (a.den : Int) > 0 := by have := a.den_pos; omega
    have hb_pos : (b.den : Int) > 0 := by have := b.den_pos; omega
    by_cases h1 : a.num > 0
    · have hb1 : b.num > 0 := by
        have hprod : b.num * (a.den : Int) > 0 := by rw [← hab]; exact Int.mul_pos h1 hb_pos
        exact Int.pos_of_mul_pos_left hprod (by omega)
      simp only [h1, hb1, ↓reduceDIte]
      have haa : (a.num.natAbs : Int) = a.num := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt h1)
      have hba : (b.num.natAbs : Int) = b.num := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hb1)
      rw [haa, hba, Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
      exact hab.symm
    · by_cases h2 : a.num < 0
      · have hb1 : ¬(b.num > 0) := by
          intro hp
          have hprod1 : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h2 hb_pos
          have hprod2 : b.num * (a.den : Int) > 0 := Int.mul_pos hp ha_pos
          omega
        have hb2 : b.num < 0 := by
          have hprod1 : b.num * (a.den : Int) < 0 := by rw [← hab]; exact Int.mul_neg_of_neg_of_pos h2 hb_pos
          by_cases hlt : b.num < 0
          · exact hlt
          · have hnn : 0 ≤ b.num := by omega
            have hprod2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hnn (by omega)
            omega
        simp only [h1, h2, hb1, hb2, ↓reduceDIte]
        have haa : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h2)
        have hba : (b.num.natAbs : Int) = -b.num := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hb2)
        rw [haa, hba, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
        exact hab.symm
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          rw [ha0, Int.zero_mul] at hab
          cases Int.mul_eq_zero.mp hab.symm with
          | inl h => exact h
          | inr h => omega
        have hb1 : ¬(b.num > 0) := by omega
        have hb2 : ¬(b.num < 0) := by omega
        simp only [h1, h2, hb1, hb2, ↓reduceDIte])

def qPos : Q → Prop :=
  Quotient.lift (fun a => a.num > 0) (by
    intro a b hab
    apply propext
    change rawQEquiv a b at hab
    unfold rawQEquiv at hab
    have ha_pos : (a.den : Int) > 0 := by have := a.den_pos; omega
    have hb_pos : (b.den : Int) > 0 := by have := b.den_pos; omega
    constructor
    · intro h
      have hp : b.num * (a.den : Int) > 0 := by rw [← hab]; exact Int.mul_pos h hb_pos
      exact Int.pos_of_mul_pos_left hp (by omega)
    · intro h
      have hp : a.num * (b.den : Int) > 0 := by rw [hab]; exact Int.mul_pos h ha_pos
      exact Int.pos_of_mul_pos_left hp (by omega))

theorem q_ofNat_rec (n : Nat) :
    natCastAux qZero qOne qAdd n = mk (n : Int) 1 (by decide) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change qAdd (natCastAux qZero qOne qAdd k) qOne = mk ((k + 1 : Nat) : Int) 1 (by decide)
    rw [ih]
    apply Quotient.sound
    show rawQEquiv (qAddRaw ⟨(k : Int), 1, by decide⟩ ⟨1, 1, by decide⟩) ⟨((k + 1 : Nat) : Int), 1, by decide⟩
    change ((k : Int) * 1 + 1 * 1) * 1 = ((k + 1 : Nat) : Int) * 1
    omega

instance : CommFieldCharZero Q where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    show rawQEquiv (qAddRaw (qAddRaw a b) c) (qAddRaw a (qAddRaw b c))
    unfold rawQEquiv qAddRaw
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
              a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    have h2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
              b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    have h3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) =
              c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc])
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    show rawQEquiv (qAddRaw a b) (qAddRaw b a)
    unfold rawQEquiv qAddRaw
    simp only [Int.natCast_mul]
    rw [Int.add_comm (a.num * ↑b.den), Int.mul_comm (a.den : Int) (b.den : Int)])
  zero_add := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    show rawQEquiv (qAddRaw ⟨0, 1, by decide⟩ a) a
    unfold rawQEquiv qAddRaw
    change (0 * (a.den : Int) + a.num * 1) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    rw [Int.natCast_mul, Int.zero_mul, Int.zero_add, Int.mul_one]
    change a.num * (a.den : Int) = a.num * (1 * (a.den : Int))
    rw [Int.one_mul])
  add_left_neg := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    show rawQEquiv (qAddRaw (qNegRaw a) a) ⟨0, 1, by decide⟩
    unfold rawQEquiv qAddRaw qNegRaw
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    show rawQEquiv (qMulRaw (qMulRaw a b) c) (qMulRaw a (qMulRaw b c))
    unfold rawQEquiv qMulRaw
    simp only [Int.natCast_mul]
    ac_rfl)
  mul_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    show rawQEquiv (qMulRaw a b) (qMulRaw b a)
    unfold rawQEquiv qMulRaw
    simp only [Int.natCast_mul]
    ac_rfl)
  one_mul := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    show rawQEquiv (qMulRaw ⟨1, 1, by decide⟩ a) a
    unfold rawQEquiv qMulRaw
    change 1 * a.num * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    rw [Int.natCast_mul, Int.one_mul]
    change a.num * (a.den : Int) = a.num * (1 * (a.den : Int))
    rw [Int.one_mul])
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    show rawQEquiv (qMulRaw a (qAddRaw b c)) (qAddRaw (qMulRaw a b) (qMulRaw a c))
    unfold rawQEquiv qMulRaw qAddRaw
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have h1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
    have h2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
    rw [h1, h2])
  mul_inv_cancel := fun x hx => Quotient.inductionOn x (fun a ha => by
    have hane : a.num ≠ 0 := by
      intro h0
      apply ha
      apply Quotient.sound
      show rawQEquiv a ⟨0, 1, by decide⟩
      unfold rawQEquiv
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quotient.sound
    show rawQEquiv (qMulRaw a (qInvRaw a)) ⟨1, 1, by decide⟩
    unfold rawQEquiv qMulRaw qInvRaw
    by_cases h1 : a.num > 0
    · simp only [h1, ↓reduceDIte]
      have haa : (a.num.natAbs : Int) = a.num := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt h1)
      change a.num * (a.den : Int) * 1 = 1 * ((a.den * a.num.natAbs : Nat) : Int)
      rw [Int.natCast_mul, Int.mul_one, Int.one_mul, haa, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have haa : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h2)
      change a.num * (-(a.den : Int)) * 1 = 1 * ((a.den * a.num.natAbs : Nat) : Int)
      rw [Int.natCast_mul, Int.mul_one, Int.one_mul, haa, Int.mul_neg, Int.mul_neg, Int.mul_comm]) hx
  one_ne_zero := by
    intro h
    have he : (1 : Int) * 1 = 0 * 1 := Quotient.exact h
    omega
  ofNat_ne_zero := fun n hn => by
    rw [q_ofNat_rec n]
    intro h
    have he : (n : Int) * 1 = 0 * 1 := Quotient.exact h
    omega

instance : OrderedFieldCharZero Q where
  pos := qPos
  pos_one := by show (1 : Int) > 0; decide
  pos_add := fun x y => Quotient.inductionOn₂ x y (fun a b ha hb => by
    show a.num * (b.den : Int) + b.num * (a.den : Int) > 0
    have h1 : a.num * (b.den : Int) > 0 := Int.mul_pos ha (by have := b.den_pos; omega)
    have h2 : b.num * (a.den : Int) > 0 := Int.mul_pos hb (by have := a.den_pos; omega)
    omega)
  pos_mul := fun x y => Quotient.inductionOn₂ x y (fun a b ha hb => by
    show a.num * b.num > 0
    exact Int.mul_pos ha hb)
  pos_ne_zero := fun x => Quotient.inductionOn x (fun a ha h0 => by
    have he : a.num * 1 = 0 * (a.den : Int) := Quotient.exact h0
    have ha' : a.num > 0 := ha
    omega)
  pos_inv := fun x => Quotient.inductionOn x (fun a ha => by
    have ha' : a.num > 0 := ha
    change (qInvRaw a).num > 0
    unfold qInvRaw
    simp only [ha', ↓reduceDIte]
    have := a.den_pos; omega)
  trichotomy := fun x => Quotient.inductionOn x (fun a => by
    by_cases h1 : a.num > 0
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : a.num < 0
      · exact Or.inr (Or.inr (by show -a.num > 0; omega))
      · left
        apply Quotient.sound
        show rawQEquiv a ⟨0, 1, by decide⟩
        unfold rawQEquiv
        have h0 : a.num = 0 := by omega
        rw [h0, Int.zero_mul, Int.zero_mul])

end Q

/-- Non-vacuity witness: concrete rationals `Q` instantiate `OrderedFieldCharZero`. -/
theorem q_ordered_field_nonvacuous : Nonempty (OrderedFieldCharZero Q) :=
  ⟨inferInstance⟩

/-! ## Section 3: Theorem 1 Algebraic Core -/

section Theorem1

open CommFieldCharZero

/-- Theorem 1a: Only the product `w = tau * eta` enters the Clausius curvature-stress equation. -/
theorem clausius_product_only {F : Type} [CommFieldCharZero F]
    (twoPi hbar Rkk Tkk tau1 eta1 tau2 eta2 : F)
    (hprod : mul tau1 eta1 = mul tau2 eta2)
    (heq : Rkk = mul (div twoPi (mul hbar (mul tau1 eta1))) Tkk) :
    Rkk = mul (div twoPi (mul hbar (mul tau2 eta2))) Tkk := by
  rw [← hprod]
  exact heq

/-- Theorem 1b: Direction-dependent rescaling of the approximate boost Killing vector cancels from `dQ = T dS`. -/
theorem boost_rescaling_cancels {F : Type} [CommFieldCharZero F]
    (a dQ T dS : F) (ha : a ≠ zero) :
    mul a dQ = mul (mul a T) dS ↔ dQ = mul T dS := by
  constructor
  · intro h
    rw [mul_assoc] at h
    exact mul_left_cancel_of_ne_zero ha h
  · intro h
    rw [mul_assoc, h]

/-- Null-cone quadratic form `k^T X k` for symmetric `4x4` tensor `X` and `k = (1, x, y, z)`. -/
def nullQuad {F : Type} [CommFieldCharZero F]
    (x00 x01 x02 x03 x11 x22 x33 x12 x13 x23 x y z : F) : F :=
  let t2 := add one one
  add (add (add (add x00 (mul t2 (mul x01 x))) (mul t2 (mul x02 y))) (mul t2 (mul x03 z)))
    (add (add (add (mul x11 (mul x x)) (mul x22 (mul y y))) (mul x33 (mul z z)))
      (add (add (mul t2 (mul x12 (mul x y))) (mul t2 (mul x13 (mul x z))))
        (mul t2 (mul x23 (mul y z)))))

/-- Theorem 1c: Null-projection kernel on `S^2` is strictly scalar multiples of the Minkowski metric `diag(-1, 1, 1, 1)`. -/
theorem null_kernel_metric {F : Type} [CommFieldCharZero F]
    (x00 x01 x02 x03 x11 x22 x33 x12 x13 x23 : F)
    (hnull : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      nullQuad x00 x01 x02 x03 x11 x22 x33 x12 x13 x23 x y z = zero) :
    x01 = zero ∧ x02 = zero ∧ x03 = zero ∧
    x12 = zero ∧ x13 = zero ∧ x23 = zero ∧
    x11 = x22 ∧ x22 = x33 ∧ x00 = neg x11 := by
  have h2ne : (add (one : F) one) ≠ zero := by
    have h := ofNat_ne_zero_of_ne_zero (F := F) (n := 2) (by decide)
    change add (add zero one) one ≠ zero at h
    rw [zero_add] at h
    exact h
  have h4ne : mul (add (one : F) one) (add (one : F) one) ≠ zero := mul_ne_zero h2ne h2ne
  have axis_elim : ∀ u v w : F,
      add (add u (mul (add one one) v)) w = zero →
      add (add u (neg (mul (add one one) v))) w = zero →
      v = zero ∧ add u w = zero := by
    intro u v w hp hm
    have hsub : sub (add (add u (mul (add one one) v)) w)
                    (add (add u (neg (mul (add one one) v))) w) = zero := by
      rw [hp, hm, sub_self]
    unfold sub at hsub
    rw [neg_add, neg_add, neg_neg] at hsub
    have h4v : mul (mul (add one one) (add one one)) v = zero := by
      have hre : add (add (add u (mul (add one one) v)) w)
                     (add (add (neg u) (mul (add one one) v)) (neg w)) =
                 mul (mul (add one one) (add one one)) v := by
        calc add (add (add u (mul (add one one) v)) w)
                 (add (add (neg u) (mul (add one one) v)) (neg w))
          _ = add (add (add u (neg u)) (add w (neg w)))
                  (add (mul (add one one) v) (mul (add one one) v)) := by ac_rfl
          _ = add (mul (add one one) v) (mul (add one one) v) := by
              rw [add_right_neg, add_right_neg, zero_add, zero_add]
          _ = mul (add one one) (mul (add one one) v) := by
              symm; rw [right_distrib, one_mul]
          _ = mul (mul (add one one) (add one one)) v := (mul_assoc _ _ _).symm
      rw [← hre]
      exact hsub
    have hv : v = zero := eq_zero_of_mul_eq_zero_left h4ne h4v
    refine ⟨hv, ?_⟩
    rw [hv, mul_zero, add_zero] at hp
    exact hp
  have e_px := hnull one zero zero (by rw [mul_one, mul_zero, add_zero, add_zero])
  have e_mx := hnull (neg one) zero zero (by rw [neg_mul_neg, mul_one, mul_zero, add_zero, add_zero])
  have e_py := hnull zero one zero (by rw [mul_one, mul_zero, zero_add, add_zero])
  have e_my := hnull zero (neg one) zero (by rw [neg_mul_neg, mul_one, mul_zero, zero_add, add_zero])
  have e_pz := hnull zero zero one (by rw [mul_one, mul_zero, zero_add, zero_add])
  have e_mz := hnull zero zero (neg one) (by rw [neg_mul_neg, mul_one, mul_zero, zero_add, zero_add])
  dsimp only [nullQuad] at e_px e_mx e_py e_my e_pz e_mz
  have spx : add (add x00 (mul (add one one) x01)) x11 = zero := by
    simpa only [mul_one, mul_zero, zero_mul, add_zero, zero_add] using e_px
  have smx : add (add x00 (neg (mul (add one one) x01))) x11 = zero := by
    simpa only [mul_neg, neg_mul, neg_neg, mul_one, mul_zero, zero_mul, add_zero, zero_add] using e_mx
  have spy : add (add x00 (mul (add one one) x02)) x22 = zero := by
    simpa only [mul_one, mul_zero, zero_mul, add_zero, zero_add] using e_py
  have smy : add (add x00 (neg (mul (add one one) x02))) x22 = zero := by
    simpa only [mul_neg, neg_mul, neg_neg, neg_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add] using e_my
  have spz : add (add x00 (mul (add one one) x03)) x33 = zero := by
    simpa only [mul_one, mul_zero, zero_mul, add_zero, zero_add] using e_pz
  have smz : add (add x00 (neg (mul (add one one) x03))) x33 = zero := by
    simpa only [mul_neg, neg_mul, neg_neg, neg_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add] using e_mz
  have ⟨hx01, h011⟩ := axis_elim x00 x01 x11 spx smx
  have ⟨hx02, h022⟩ := axis_elim x00 x02 x22 spy smy
  have ⟨hx03, h033⟩ := axis_elim x00 x03 x33 spz smz
  have hx11_22 : x11 = x22 := add_left_cancel (a := x00) (h011.trans h022.symm)
  have hx22_33 : x22 = x33 := add_left_cancel (a := x00) (h022.trans h033.symm)
  have hx00 : x00 = neg x11 := by
    have h011' : add x11 x00 = zero := by rw [add_comm]; exact h011
    exact (neg_eq_of_add_eq_zero h011').symm
  -- Use rational Pythagorean triple (3/5, 4/5, 0) to extract x12, x13, x23 = 0
  have h5ne : (ofNat 5 : F) ≠ zero := ofNat_ne_zero_of_ne_zero (by decide)
  have h3ne : (ofNat 3 : F) ≠ zero := ofNat_ne_zero_of_ne_zero (by decide)
  have h4n : (ofNat 4 : F) ≠ zero := ofNat_ne_zero_of_ne_zero (by decide)
  let c3 : F := div (ofNat 3) (ofNat 5)
  let c4 : F := div (ofNat 4) (ofNat 5)
  have hc34 : add (mul c3 c3) (mul c4 c4) = one := by
    change add (mul (mul (ofNat 3) (inv (ofNat 5))) (mul (ofNat 3) (inv (ofNat 5))))
               (mul (mul (ofNat 4) (inv (ofNat 5))) (mul (ofNat 4) (inv (ofNat 5)))) = one
    have hsq : add (mul (ofNat 3 : F) (ofNat 3)) (mul (ofNat 4) (ofNat 4)) =
               mul (ofNat 5) (ofNat 5) := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul]
    calc add (mul (mul (ofNat 3) (inv (ofNat 5))) (mul (ofNat 3) (inv (ofNat 5))))
             (mul (mul (ofNat 4) (inv (ofNat 5))) (mul (ofNat 4) (inv (ofNat 5))))
      _ = add (mul (mul (ofNat 3) (ofNat 3)) (mul (inv (ofNat 5)) (inv (ofNat 5))))
              (mul (mul (ofNat 4) (ofNat 4)) (mul (inv (ofNat 5)) (inv (ofNat 5)))) := by
          have t1 : mul (mul (ofNat 3 : F) (inv (ofNat 5))) (mul (ofNat 3) (inv (ofNat 5))) =
                    mul (mul (ofNat 3) (ofNat 3)) (mul (inv (ofNat 5)) (inv (ofNat 5))) := by ac_rfl
          have t2 : mul (mul (ofNat 4 : F) (inv (ofNat 5))) (mul (ofNat 4) (inv (ofNat 5))) =
                    mul (mul (ofNat 4) (ofNat 4)) (mul (inv (ofNat 5)) (inv (ofNat 5))) := by ac_rfl
          rw [t1, t2]
      _ = mul (add (mul (ofNat 3) (ofNat 3)) (mul (ofNat 4) (ofNat 4)))
              (mul (inv (ofNat 5)) (inv (ofNat 5))) := (right_distrib _ _ _).symm
      _ = mul (mul (ofNat 5) (ofNat 5)) (mul (inv (ofNat 5)) (inv (ofNat 5))) := by rw [hsq]
      _ = mul (mul (ofNat 5) (inv (ofNat 5))) (mul (ofNat 5) (inv (ofNat 5))) := by ac_rfl
      _ = one := by rw [mul_inv_cancel _ h5ne, mul_one]
  have hc3ne : c3 ≠ zero := mul_ne_zero h3ne (inv_ne_zero h5ne)
  have hc4ne : c4 ≠ zero := mul_ne_zero h4n (inv_ne_zero h5ne)
  have h2c3c4 : mul (add one one) (mul c3 c4) ≠ zero := mul_ne_zero h2ne (mul_ne_zero hc3ne hc4ne)
  have hx12 : x12 = zero := by
    have e12 := hnull c3 c4 zero (by rw [mul_zero, add_zero]; exact hc34)
    unfold nullQuad at e12
    rw [hx01, hx02, hx03, ← hx11_22, ← hx22_33, ← hx11_22, hx00] at e12
    simp only [zero_mul, mul_zero, add_zero] at e12
    rw [← left_distrib, hc34, mul_one, ← add_assoc, add_left_neg, zero_add] at e12
    have e12' : mul (mul (add one one) (mul c3 c4)) x12 = zero := by
      calc mul (mul (add one one) (mul c3 c4)) x12
        _ = mul (add one one) (mul x12 (mul c3 c4)) := by ac_rfl
        _ = zero := e12
    exact eq_zero_of_mul_eq_zero_left h2c3c4 e12'
  have hx13 : x13 = zero := by
    have e13 := hnull c3 zero c4 (by rw [mul_zero, add_zero]; exact hc34)
    unfold nullQuad at e13
    rw [hx01, hx02, hx03, ← hx11_22, ← hx22_33, ← hx11_22, hx00] at e13
    simp only [zero_mul, mul_zero, add_zero, zero_add] at e13
    rw [← left_distrib, hc34, mul_one, ← add_assoc, add_left_neg, zero_add] at e13
    have e13' : mul (mul (add one one) (mul c3 c4)) x13 = zero := by
      calc mul (mul (add one one) (mul c3 c4)) x13
        _ = mul (add one one) (mul x13 (mul c3 c4)) := by ac_rfl
        _ = zero := e13
    exact eq_zero_of_mul_eq_zero_left h2c3c4 e13'
  have hx23 : x23 = zero := by
    have e23 := hnull zero c3 c4 (by rw [mul_zero, zero_add]; exact hc34)
    unfold nullQuad at e23
    rw [hx01, hx02, hx03, ← hx11_22, ← hx22_33, ← hx11_22, hx00] at e23
    simp only [zero_mul, mul_zero, add_zero, zero_add] at e23
    rw [← left_distrib, hc34, mul_one, ← add_assoc, add_left_neg, zero_add] at e23
    have e23' : mul (mul (add one one) (mul c3 c4)) x23 = zero := by
      calc mul (mul (add one one) (mul c3 c4)) x23
        _ = mul (add one one) (mul x23 (mul c3 c4)) := by ac_rfl
        _ = zero := e23
    exact eq_zero_of_mul_eq_zero_left h2c3c4 e23'
  exact ⟨hx01, hx02, hx03, hx12, hx13, hx23, hx11_22, hx22_33, hx00⟩

/-- Theorem 1d: Single-state resting-dust anisotropic-entropy counterexample (`tau = 1`, `eta_norm(n) = 1 / (1 + eps z^2)`). -/
theorem resting_dust_anisotropic_counterexample {F : Type} [OrderedFieldCharZero F]
    (q0 rho eps : F) (he : OrderedFieldCharZero.pos eps) :
    ∀ x y z : F,
      let factor := add one (mul eps (mul z z))
      let etaNorm := inv factor
      let Rkk := nullQuad (mul q0 rho) zero zero zero zero zero (mul eps (mul q0 rho)) zero zero zero x y z
      let Tkk := nullQuad rho zero zero zero zero zero zero zero zero zero x y z
      OrderedFieldCharZero.pos factor ∧ Rkk = mul (div q0 etaNorm) Tkk := by
  intro x y z
  dsimp only
  have hpos : OrderedFieldCharZero.pos (add one (mul eps (mul z z))) :=
    OrderedFieldCharZero.pos_one_add_eps_sq he z
  have hne : add one (mul eps (mul z z)) ≠ zero := OrderedFieldCharZero.pos_ne_zero _ hpos
  refine ⟨hpos, ?_⟩
  unfold nullQuad
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  have hinv_inv : inv (inv (add one (mul eps (mul z z)))) = add one (mul eps (mul z z)) := by
    apply mul_left_cancel_of_ne_zero (inv_ne_zero hne)
    rw [mul_inv_cancel _ (inv_ne_zero hne), inv_mul_cancel hne]
  unfold div
  rw [hinv_inv, left_distrib, mul_one, right_distrib]
  have t2 : mul (mul q0 (mul eps (mul z z))) rho = mul (mul eps (mul q0 rho)) (mul z z) := by ac_rfl
  rw [t2]

end Theorem1

/-! ## Section 4: Theorem 2 (Core Lemma — 52 Rational Sphere Points Port of `CoreLemma.lean`) -/

section Theorem2

open CommFieldCharZero

/-- Quadratic polynomial `a + b.n + n^T C n` on `F^3`. -/
def hq {F : Type} [CommFieldCharZero F]
    (a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z : F) : F :=
  add (add (add (add (add (add (add (add (add a (mul b1 x)) (mul b2 y)) (mul b3 z))
    (mul c11 (mul x x))) (mul c22 (mul y y))) (mul c33 (mul z z)))
    (mul c12 (mul x y))) (mul c13 (mul x z))) (mul c23 (mul y z))

/-- General degree-`<= 2` polynomial on `F^3` (representing `H_2` on `S^2`). -/
def quad {F : Type} [CommFieldCharZero F]
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 x y z : F) : F :=
  add (add (add (add (add (add (add (add (add r0 (mul r1 x)) (mul r2 y)) (mul r3 z))
    (mul r4 (mul x x))) (mul r5 (mul y y))) (mul r6 (mul z z)))
    (mul r7 (mul x y))) (mul r8 (mul x z))) (mul r9 (mul y z))

def evalDot {F : Type} [CommFieldCharZero F] : List Int → List F → F
  | [], _ => zero
  | _, [] => zero
  | c :: cs, v :: vs => add (mul (ofInt c) v) (evalDot cs vs)

theorem evalDot_replicate_zero {F : Type} [CommFieldCharZero F] (n : Nat) (vs : List F) :
    evalDot (List.replicate n 0) vs = zero := by
  induction n generalizing vs with
  | zero => rfl
  | succ k ih =>
    cases vs with
    | nil => rfl
    | cons v vs' =>
      change add (mul (ofInt 0) v) (evalDot (List.replicate k 0) vs') = zero
      rw [ofInt_zero, zero_mul, zero_add, ih]

theorem evalDot_zipWith_add {F : Type} [CommFieldCharZero F]
    (cs ds : List Int) (vs : List F) (hlen : cs.length = ds.length) :
    evalDot (List.zipWith (· + ·) cs ds) vs = add (evalDot cs vs) (evalDot ds vs) := by
  induction cs generalizing ds vs with
  | nil =>
    cases ds with
    | nil =>
      change zero = add zero zero
      rw [zero_add]
    | cons _ _ => cases hlen
  | cons c cs' ih =>
    cases ds with
    | nil => cases hlen
    | cons d ds' =>
      cases vs with
      | nil =>
        change zero = add zero zero
        rw [zero_add]
      | cons v vs' =>
        have hlen' : cs'.length = ds'.length := Nat.succ.inj hlen
        change add (mul (ofInt (c + d)) v) (evalDot (List.zipWith (· + ·) cs' ds') vs') =
               add (add (mul (ofInt c) v) (evalDot cs' vs'))
                   (add (mul (ofInt d) v) (evalDot ds' vs'))
        rw [ofInt_add, right_distrib, ih ds' vs' hlen']
        ac_rfl

theorem evalDot_map_scale {F : Type} [CommFieldCharZero F]
    (w : Int) (cs : List Int) (vs : List F) :
    evalDot (cs.map (w * ·)) vs = mul (ofInt w) (evalDot cs vs) := by
  induction cs generalizing vs with
  | nil =>
    change zero = mul (ofInt w) zero
    rw [mul_zero]
  | cons c cs' ih =>
    cases vs with
    | nil =>
      change zero = mul (ofInt w) zero
      rw [mul_zero]
    | cons v vs' =>
      change add (mul (ofInt (w * c)) v) (evalDot (cs'.map (w * ·)) vs') =
             mul (ofInt w) (add (mul (ofInt c) v) (evalDot cs' vs'))
      rw [ofInt_mul, mul_assoc, ih vs', left_distrib]

def vecAdd (a b : List Int) : List Int := List.zipWith (· + ·) a b
def vecScale (w : Int) (a : List Int) : List Int := a.map (w * ·)

def rowAt (rows : List (List Int)) (idx : Nat) : List Int :=
  match rows[idx]? with
  | some r => r
  | none => List.replicate 70 0

def combineSparseAux (rows : List (List Int)) (acc : List Int) : List (Nat × Int) → List Int
  | [] => acc
  | (idx, w) :: rest => combineSparseAux rows (vecAdd acc (vecScale w (rowAt rows idx))) rest

def combineSparse (rows : List (List Int)) (ws : List (Nat × Int)) : List Int :=
  combineSparseAux rows (List.replicate 70 0) ws

theorem length_zipWith_add (a b : List Int) (h : a.length = b.length) :
    (vecAdd a b).length = a.length := by
  unfold vecAdd
  rw [List.length_zipWith, h, Nat.min_self]

theorem rowAt_props {F : Type} [CommFieldCharZero F]
    (rows : List (List Int)) (vs : List F)
    (hlen : ∀ r, r ∈ rows → r.length = 70)
    (hzero : ∀ r, r ∈ rows → evalDot r vs = zero)
    (idx : Nat) :
    (rowAt rows idx).length = 70 ∧ evalDot (rowAt rows idx) vs = zero := by
  unfold rowAt
  cases h : rows[idx]? with
  | none =>
    exact ⟨List.length_replicate, evalDot_replicate_zero 70 vs⟩
  | some r =>
    have hmem : r ∈ rows := List.mem_of_getElem? h
    exact ⟨hlen r hmem, hzero r hmem⟩

theorem combineSparseAux_sound {F : Type} [CommFieldCharZero F]
    (rows : List (List Int)) (vs : List F)
    (hlen : ∀ r, r ∈ rows → r.length = 70)
    (hzero : ∀ r, r ∈ rows → evalDot r vs = zero)
    (ws : List (Nat × Int)) (acc : List Int)
    (hacc_len : acc.length = 70) (hacc_z : evalDot acc vs = zero) :
    evalDot (combineSparseAux rows acc ws) vs = zero := by
  induction ws generalizing acc with
  | nil => exact hacc_z
  | cons p rest ih =>
    rcases p with ⟨idx, w⟩
    have ⟨hrlen, hrzero⟩ := rowAt_props rows vs hlen hzero idx
    have hslen : (vecScale w (rowAt rows idx)).length = 70 := by
      unfold vecScale
      rw [List.length_map, hrlen]
    have hnext_len : (vecAdd acc (vecScale w (rowAt rows idx))).length = 70 := by
      rw [length_zipWith_add acc _ (hacc_len.trans hslen.symm), hacc_len]
    have hnext_z : evalDot (vecAdd acc (vecScale w (rowAt rows idx))) vs = zero := by
      have hlen_eq : acc.length = ((rowAt rows idx).map (w * ·)).length := by
        rw [hacc_len, List.length_map, hrlen]
      unfold vecAdd vecScale
      rw [evalDot_zipWith_add acc _ vs hlen_eq, hacc_z, zero_add,
          evalDot_map_scale, hrzero, mul_zero]
    exact ih _ hnext_len hnext_z

theorem combineSparse_sound {F : Type} [CommFieldCharZero F]
    (rows : List (List Int)) (vs : List F)
    (hlen : ∀ r, r ∈ rows → r.length = 70)
    (hzero : ∀ r, r ∈ rows → evalDot r vs = zero)
    (ws : List (Nat × Int)) :
    evalDot (combineSparse rows ws) vs = zero :=
  combineSparseAux_sound rows vs hlen hzero ws (List.replicate 70 0)
    List.length_replicate (evalDot_replicate_zero 70 vs)

def pairProd (pi : Nat) (p q s : Int) : Int :=
  match pi with
  | 0 => p * p
  | 1 => q * q
  | 2 => s * s
  | 3 => p * q
  | 4 => p * s
  | _ => q * s

def monoHom (p q s : Int) (d : Nat) : List Int :=
  let di : Int := (d : Int)
  let d2 : Int := di * di
  [d2, p * di, q * di, s * di, p * p, q * q, s * s, p * q, p * s, q * s]

def makeRow (pi : Nat) (p q s : Int) (d : Nat) : List Int :=
  let di : Int := (d : Int)
  let d2 : Int := di * di
  let m := monoHom p q s d
  let f := pairProd pi p q s
  let head := m.map (fun c => c * f)
  let qblk := m.map (fun c => -(c * d2))
  let z10 := List.replicate 10 (0 : Int)
  match pi with
  | 0 => head ++ qblk ++ z10 ++ z10 ++ z10 ++ z10 ++ z10
  | 1 => head ++ z10 ++ qblk ++ z10 ++ z10 ++ z10 ++ z10
  | 2 => head ++ z10 ++ z10 ++ qblk ++ z10 ++ z10 ++ z10
  | 3 => head ++ z10 ++ z10 ++ z10 ++ qblk ++ z10 ++ z10
  | 4 => head ++ z10 ++ z10 ++ z10 ++ z10 ++ qblk ++ z10
  | _ => head ++ z10 ++ z10 ++ z10 ++ z10 ++ z10 ++ qblk

theorem makeRow_length (pi : Nat) (p q s : Int) (d : Nat) :
    (makeRow pi p q s d).length = 70 := by
  unfold makeRow monoHom
  cases pi with
  | zero => rfl
  | succ k1 =>
    cases k1 with
    | zero => rfl
    | succ k2 =>
      cases k2 with
      | zero => rfl
      | succ k3 =>
        cases k3 with
        | zero => rfl
        | succ k4 =>
          cases k4 with
          | zero => rfl
          | succ _ => rfl

/-- Homogeneous degree-2 polynomial `a d^2 + b1 p d + ... + c23 q s` on cleared coordinates. -/
def hqHom {F : Type} [CommFieldCharZero F]
    (a b1 b2 b3 c11 c22 c33 c12 c13 c23 p q s d : F) : F :=
  add (add (add (add (add (add (add (add (add (mul a (mul d d)) (mul b1 (mul p d)))
    (mul b2 (mul q d))) (mul b3 (mul s d))) (mul c11 (mul p p)))
    (mul c22 (mul q q))) (mul c33 (mul s s))) (mul c12 (mul p q)))
    (mul c13 (mul p s))) (mul c23 (mul q s))

theorem hq_mul_d2 {F : Type} [CommFieldCharZero F]
    (a b1 b2 b3 c11 c22 c33 c12 c13 c23 p q s d : F) (hd : d ≠ zero) :
    mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 (div p d) (div q d) (div s d)) (mul d d) =
    hqHom a b1 b2 b3 c11 c22 c33 c12 c13 c23 p q s d := by
  unfold hq hqHom div
  have lin : ∀ u v : F, mul (mul u (mul v (inv d))) (mul d d) = mul u (mul v d) := by
    intro u v
    calc mul (mul u (mul v (inv d))) (mul d d)
      _ = mul (mul u (mul v d)) (mul (inv d) d) := by ac_rfl
      _ = mul u (mul v d) := by rw [inv_mul_cancel hd, mul_one]
  have sq : ∀ u v w : F, mul (mul u (mul (mul v (inv d)) (mul w (inv d)))) (mul d d) = mul u (mul v w) := by
    intro u v w
    calc mul (mul u (mul (mul v (inv d)) (mul w (inv d)))) (mul d d)
      _ = mul (mul u (mul v w)) (mul (mul (inv d) d) (mul (inv d) d)) := by ac_rfl
      _ = mul u (mul v w) := by rw [inv_mul_cancel hd, mul_one, mul_one]
  simp only [right_distrib, lin, sq]

theorem quad_mul_d2 {F : Type} [CommFieldCharZero F]
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 p q s d : F) (hd : d ≠ zero) :
    mul (quad r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 (div p d) (div q d) (div s d)) (mul d d) =
    hqHom r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 p q s d :=
  hq_mul_d2 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 p q s d hd

theorem evalDot_monoHom {F : Type} [CommFieldCharZero F]
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : F) (p q s : Int) (d : Nat) :
    evalDot (monoHom p q s d) [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =
    hqHom v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (ofInt p) (ofInt q) (ofInt s) (ofNat d) := by
  dsimp only [monoHom, evalDot, hqHom]
  have hd_cast : (ofInt (d : Int) : F) = ofNat d := rfl
  simp only [ofInt_mul, hd_cast, add_zero]
  ac_rfl

theorem evalDot_append {F : Type} [CommFieldCharZero F]
    (cs1 cs2 : List Int) (vs1 vs2 : List F) (hlen : cs1.length = vs1.length) :
    evalDot (cs1 ++ cs2) (vs1 ++ vs2) = add (evalDot cs1 vs1) (evalDot cs2 vs2) := by
  induction cs1 generalizing vs1 with
  | nil =>
    cases vs1 with
    | nil =>
      change evalDot cs2 vs2 = add zero (evalDot cs2 vs2)
      rw [zero_add]
    | cons _ _ => cases hlen
  | cons c cs1' ih =>
    cases vs1 with
    | nil => cases hlen
    | cons v vs1' =>
      change add (mul (ofInt c) v) (evalDot (cs1' ++ cs2) (vs1' ++ vs2)) =
             add (add (mul (ofInt c) v) (evalDot cs1' vs1')) (evalDot cs2 vs2)
      rw [ih vs1' (Nat.succ.inj hlen), add_assoc]

theorem evalDot_map_mul_right {F : Type} [CommFieldCharZero F]
    (cs : List Int) (k : Int) (vs : List F) :
    evalDot (cs.map (fun c => c * k)) vs = mul (evalDot cs vs) (ofInt k) := by
  have heq : cs.map (fun c => c * k) = cs.map (k * ·) := by
    induction cs with
    | nil => rfl
    | cons c cs' ih =>
      simp only [List.map_cons, Int.mul_comm c k, ih]
  rw [heq, evalDot_map_scale, mul_comm]

theorem evalDot_map_neg_mul_right {F : Type} [CommFieldCharZero F]
    (cs : List Int) (k : Int) (vs : List F) :
    evalDot (cs.map (fun c => -(c * k))) vs = neg (mul (evalDot cs vs) (ofInt k)) := by
  have heq : cs.map (fun c => -(c * k)) = cs.map ((-k) * ·) := by
    induction cs with
    | nil => rfl
    | cons c cs' ih =>
      simp only [List.map_cons, ih]
      congr 1
      rw [Int.neg_mul, Int.mul_comm]
  rw [heq, evalDot_map_scale, ofInt_neg, neg_mul, mul_comm]

theorem sphere_hyp_to_evalDot {F : Type} [CommFieldCharZero F]
    (a b1 b2 b3 c11 c22 c33 c12 c13 c23 : F)
    (r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9
     r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9
     r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9
     r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9
     r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9
     r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9 : F)
    (H00 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul x x) =
      quad r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9 x y z)
    (H11 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul y y) =
      quad r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9 x y z)
    (H22 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul z z) =
      quad r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9 x y z)
    (H01 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul x y) =
      quad r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9 x y z)
    (H02 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul x z) =
      quad r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9 x y z)
    (H12 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul y z) =
      quad r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9 x y z)
    (pi : Nat) (p q s : Int) (d : Nat)
    (hpi : pi < 6) (hd_pos : 0 < d) (hsph : p * p + q * q + s * s = (d : Int) * (d : Int)) :
    let vH : List F := [a, b1, b2, b3, c11, c22, c33, c12, c13, c23]
    let v00 : List F := [r00_0, r00_1, r00_2, r00_3, r00_4, r00_5, r00_6, r00_7, r00_8, r00_9]
    let v11 : List F := [r11_0, r11_1, r11_2, r11_3, r11_4, r11_5, r11_6, r11_7, r11_8, r11_9]
    let v22 : List F := [r22_0, r22_1, r22_2, r22_3, r22_4, r22_5, r22_6, r22_7, r22_8, r22_9]
    let v01 : List F := [r01_0, r01_1, r01_2, r01_3, r01_4, r01_5, r01_6, r01_7, r01_8, r01_9]
    let v02 : List F := [r02_0, r02_1, r02_2, r02_3, r02_4, r02_5, r02_6, r02_7, r02_8, r02_9]
    let v12 : List F := [r12_0, r12_1, r12_2, r12_3, r12_4, r12_5, r12_6, r12_7, r12_8, r12_9]
    evalDot (makeRow pi p q s d) (vH ++ v00 ++ v11 ++ v22 ++ v01 ++ v02 ++ v12) = zero := by
  intro vH v00 v11 v22 v01 v02 v12
  have hd : (ofNat d : F) ≠ zero := ofNat_ne_zero_of_ne_zero (Nat.ne_of_gt hd_pos)
  have hd_cast : (ofInt (d : Int) : F) = ofNat d := rfl
  let pF : F := ofInt p
  let qF : F := ofInt q
  let sF : F := ofInt s
  let dF : F := ofNat d
  let x : F := div pF dF
  let y : F := div qF dF
  let z : F := div sF dF
  have hunit : add (add (mul x x) (mul y y)) (mul z z) = one := by
    have hsum : add (add (mul pF pF) (mul qF qF)) (mul sF sF) = mul dF dF := by
      show add (add (mul (ofInt p) (ofInt p)) (mul (ofInt q) (ofInt q))) (mul (ofInt s) (ofInt s)) =
           mul (ofNat d) (ofNat d)
      rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul, ← ofInt_add, ← ofInt_add, hsph, ofInt_mul, hd_cast]
    have t1 : mul x x = mul (mul pF pF) (mul (inv dF) (inv dF)) := by unfold x div; ac_rfl
    have t2 : mul y y = mul (mul qF qF) (mul (inv dF) (inv dF)) := by unfold y div; ac_rfl
    have t3 : mul z z = mul (mul sF sF) (mul (inv dF) (inv dF)) := by unfold z div; ac_rfl
    rw [t1, t2, t3, ← right_distrib, ← right_distrib, hsum]
    calc mul (mul dF dF) (mul (inv dF) (inv dF))
      _ = mul (mul dF (inv dF)) (mul dF (inv dF)) := by ac_rfl
      _ = one := by rw [mul_inv_cancel _ hd, mul_one]
  have clear_pair : ∀ (uInt vInt : Int) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : F),
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul (div (ofInt uInt) dF) (div (ofInt vInt) dF)) =
      quad q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 x y z →
      add (mul (hqHom a b1 b2 b3 c11 c22 c33 c12 c13 c23 pF qF sF dF) (ofInt (uInt * vInt)))
          (neg (mul (hqHom q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 pF qF sF dF) (ofInt ((d : Int) * (d : Int))))) = zero := by
    intro uInt vInt q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 heq
    have hm := congrArg (fun t => mul t (mul (mul dF dF) (mul dF dF))) heq
    have hlhs : mul (mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z)
                         (mul (div (ofInt uInt) dF) (div (ofInt vInt) dF)))
                    (mul (mul dF dF) (mul dF dF)) =
                mul (hqHom a b1 b2 b3 c11 c22 c33 c12 c13 c23 pF qF sF dF) (ofInt (uInt * vInt)) := by
      have hpair : mul (mul (div (ofInt uInt) dF) (div (ofInt vInt) dF)) (mul dF dF) = ofInt (uInt * vInt) := by
        unfold div
        rw [ofInt_mul]
        calc mul (mul (mul (ofInt uInt) (inv dF)) (mul (ofInt vInt) (inv dF))) (mul dF dF)
          _ = mul (mul (ofInt uInt) (ofInt vInt)) (mul (mul (inv dF) dF) (mul (inv dF) dF)) := by ac_rfl
          _ = mul (ofInt uInt) (ofInt vInt) := by rw [inv_mul_cancel hd, mul_one, mul_one]
      calc mul (mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z)
                    (mul (div (ofInt uInt) dF) (div (ofInt vInt) dF)))
               (mul (mul dF dF) (mul dF dF))
        _ = mul (mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul dF dF))
                (mul (mul (div (ofInt uInt) dF) (div (ofInt vInt) dF)) (mul dF dF)) := by ac_rfl
        _ = mul (hqHom a b1 b2 b3 c11 c22 c33 c12 c13 c23 pF qF sF dF) (ofInt (uInt * vInt)) := by
            rw [hq_mul_d2 a b1 b2 b3 c11 c22 c33 c12 c13 c23 pF qF sF dF hd, hpair]
    have hrhs : mul (quad q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 x y z) (mul (mul dF dF) (mul dF dF)) =
                mul (hqHom q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 pF qF sF dF) (ofInt ((d : Int) * (d : Int))) := by
      rw [← mul_assoc, quad_mul_d2 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 pF qF sF dF hd, ofInt_mul, hd_cast]
    rw [hlhs, hrhs] at hm
    rw [hm, add_right_neg]
  -- Helper for splitting 70-element evalDot into 7 blocks of 10
  have split7 : ∀ (b0 b1_ b2_ b3_ b4_ b5_ b6_ : List Int),
      b0.length = 10 → b1_.length = 10 → b2_.length = 10 → b3_.length = 10 → b4_.length = 10 → b5_.length = 10 →
      evalDot (b0 ++ b1_ ++ b2_ ++ b3_ ++ b4_ ++ b5_ ++ b6_) (vH ++ v00 ++ v11 ++ v22 ++ v01 ++ v02 ++ v12) =
      add (add (add (add (add (add (evalDot b0 vH) (evalDot b1_ v00)) (evalDot b2_ v11))
        (evalDot b3_ v22)) (evalDot b4_ v01)) (evalDot b5_ v02)) (evalDot b6_ v12) := by
    intro b0 b1_ b2_ b3_ b4_ b5_ b6_ h0 h1 h2 h3 h4 h5
    have lvH : vH.length = 10 := rfl
    have lv00 : v00.length = 10 := rfl
    have lv11 : v11.length = 10 := rfl
    have lv22 : v22.length = 10 := rfl
    have lv01 : v01.length = 10 := rfl
    have lv02 : v02.length = 10 := rfl
    rw [evalDot_append _ b6_ _ v12 (by simp [h0, h1, h2, h3, h4, h5, lvH, lv00, lv11, lv22, lv01, lv02])]
    rw [evalDot_append _ b5_ _ v02 (by simp [h0, h1, h2, h3, h4, lvH, lv00, lv11, lv22, lv01])]
    rw [evalDot_append _ b4_ _ v01 (by simp [h0, h1, h2, h3, lvH, lv00, lv11, lv22])]
    rw [evalDot_append _ b3_ _ v22 (by simp [h0, h1, h2, lvH, lv00, lv11])]
    rw [evalDot_append _ b2_ _ v11 (by simp [h0, h1, lvH, lv00])]
    rw [evalDot_append _ b1_ _ v00 (by simp [h0, lvH])]
  have hm_len : (monoHom p q s d).length = 10 := rfl
  have hz_len : (List.replicate 10 (0 : Int)).length = 10 := rfl
  have hmap_len : ∀ g : Int → Int, ((monoHom p q s d).map g).length = 10 := by
    intro g; rw [List.length_map, hm_len]
  let z10 : List Int := List.replicate 10 (0 : Int)
  let qblk : List Int := (monoHom p q s d).map (fun c => -(c * ((d : Int) * (d : Int))))
  match pi, hpi with
  | 0, _ =>
    have hrow : makeRow 0 p q s d = (monoHom p q s d).map (fun c => c * (p * p)) ++ qblk ++ z10 ++ z10 ++ z10 ++ z10 ++ z10 := rfl
    rw [hrow, split7 _ _ _ _ _ _ _ (hmap_len _) (hmap_len _) hz_len hz_len hz_len hz_len]
    dsimp only [z10, qblk, vH, v00]
    simp only [evalDot_replicate_zero, add_zero, evalDot_map_mul_right, evalDot_map_neg_mul_right, evalDot_monoHom]
    exact clear_pair p p r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9 (H00 x y z hunit)
  | 1, _ =>
    have hrow : makeRow 1 p q s d = (monoHom p q s d).map (fun c => c * (q * q)) ++ z10 ++ qblk ++ z10 ++ z10 ++ z10 ++ z10 := rfl
    rw [hrow, split7 _ _ _ _ _ _ _ (hmap_len _) hz_len (hmap_len _) hz_len hz_len hz_len]
    dsimp only [z10, qblk, vH, v11]
    simp only [evalDot_replicate_zero, add_zero, evalDot_map_mul_right, evalDot_map_neg_mul_right, evalDot_monoHom]
    exact clear_pair q q r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9 (H11 x y z hunit)
  | 2, _ =>
    have hrow : makeRow 2 p q s d = (monoHom p q s d).map (fun c => c * (s * s)) ++ z10 ++ z10 ++ qblk ++ z10 ++ z10 ++ z10 := rfl
    rw [hrow, split7 _ _ _ _ _ _ _ (hmap_len _) hz_len hz_len (hmap_len _) hz_len hz_len]
    dsimp only [z10, qblk, vH, v22]
    simp only [evalDot_replicate_zero, add_zero, evalDot_map_mul_right, evalDot_map_neg_mul_right, evalDot_monoHom]
    exact clear_pair s s r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9 (H22 x y z hunit)
  | 3, _ =>
    have hrow : makeRow 3 p q s d = (monoHom p q s d).map (fun c => c * (p * q)) ++ z10 ++ z10 ++ z10 ++ qblk ++ z10 ++ z10 := rfl
    rw [hrow, split7 _ _ _ _ _ _ _ (hmap_len _) hz_len hz_len hz_len (hmap_len _) hz_len]
    dsimp only [z10, qblk, vH, v01]
    simp only [evalDot_replicate_zero, add_zero, evalDot_map_mul_right, evalDot_map_neg_mul_right, evalDot_monoHom]
    exact clear_pair p q r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9 (H01 x y z hunit)
  | 4, _ =>
    have hrow : makeRow 4 p q s d = (monoHom p q s d).map (fun c => c * (p * s)) ++ z10 ++ z10 ++ z10 ++ z10 ++ qblk ++ z10 := rfl
    rw [hrow, split7 _ _ _ _ _ _ _ (hmap_len _) hz_len hz_len hz_len hz_len (hmap_len _)]
    dsimp only [z10, qblk, vH, v02]
    simp only [evalDot_replicate_zero, add_zero, evalDot_map_mul_right, evalDot_map_neg_mul_right, evalDot_monoHom]
    exact clear_pair p s r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9 (H02 x y z hunit)
  | 5, _ =>
    have hrow : makeRow 5 p q s d = (monoHom p q s d).map (fun c => c * (q * s)) ++ z10 ++ z10 ++ z10 ++ z10 ++ z10 ++ qblk := rfl
    rw [hrow, split7 _ _ _ _ _ _ _ (hmap_len _) hz_len hz_len hz_len hz_len hz_len]
    dsimp only [z10, qblk, vH, v12]
    simp only [evalDot_replicate_zero, add_zero, evalDot_map_mul_right, evalDot_map_neg_mul_right, evalDot_monoHom]
    exact clear_pair q s r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9 (H12 x y z hunit)

/-- Exact 52 rational sphere points from `CoreLemma.lean`, with denominators in `{1, 3, 7, 9}`. -/
def spherePoints52 : List (Nat × Int × Int × Int × Nat) :=
  [
  (3, (-1 : Int), 4, (-8 : Int), 9),
  (3, 4, (-7 : Int), 4, 9),
  (4, 6, (-3 : Int), (-2 : Int), 7),
  (0, 4, 4, (-7 : Int), 9),
  (2, (-1 : Int), (-4 : Int), (-8 : Int), 9),
  (0, (-6 : Int), (-3 : Int), 2, 7),
  (3, (-3 : Int), 2, 6, 7),
  (3, (-1 : Int), (-4 : Int), 8, 9),
  (1, (-1 : Int), 0, 0, 1),
  (0, 4, (-4 : Int), 7, 9),
  (0, 1, (-2 : Int), 2, 3),
  (2, 1, (-4 : Int), (-8 : Int), 9),
  (4, (-4 : Int), 7, (-4 : Int), 9),
  (4, 4, 7, 4, 9),
  (2, (-6 : Int), (-3 : Int), 2, 7),
  (2, 6, 3, 2, 7),
  (0, (-2 : Int), 3, (-6 : Int), 7),
  (1, 2, (-2 : Int), 1, 3),
  (1, (-6 : Int), (-3 : Int), (-2 : Int), 7),
  (0, 2, 3, (-6 : Int), 7),
  (3, 2, 3, (-6 : Int), 7),
  (0, 0, (-1 : Int), 0, 1),
  (4, 1, (-4 : Int), (-8 : Int), 9),
  (3, 4, 7, (-4 : Int), 9),
  (5, (-1 : Int), 0, 0, 1),
  (2, 2, (-1 : Int), (-2 : Int), 3),
  (2, (-2 : Int), (-3 : Int), (-6 : Int), 7),
  (4, 2, 3, (-6 : Int), 7),
  (0, 1, 0, 0, 1),
  (4, (-2 : Int), 3, (-6 : Int), 7),
  (2, 4, 7, (-4 : Int), 9),
  (5, 2, (-1 : Int), (-2 : Int), 3),
  (1, 4, (-4 : Int), (-7 : Int), 9),
  (4, (-4 : Int), 4, (-7 : Int), 9),
  (5, 1, 2, (-2 : Int), 3),
  (0, (-2 : Int), 3, 6, 7),
  (3, (-6 : Int), 3, 2, 7),
  (2, 2, 1, (-2 : Int), 3),
  (0, (-2 : Int), 2, (-1 : Int), 3),
  (5, 2, 1, (-2 : Int), 3),
  (0, 2, 1, (-2 : Int), 3),
  (2, 2, (-3 : Int), 6, 7),
  (4, (-1 : Int), 2, 2, 3),
  (1, (-2 : Int), (-3 : Int), (-6 : Int), 7),
  (2, 1, 2, 2, 3),
  (0, (-4 : Int), 4, 7, 9),
  (4, 4, (-7 : Int), (-4 : Int), 9),
  (4, 2, 1, (-2 : Int), 3),
  (4, (-1 : Int), (-2 : Int), 2, 3),
  (0, (-2 : Int), 2, 1, 3),
  (1, 2, 3, (-6 : Int), 7),
  (0, (-2 : Int), (-3 : Int), (-6 : Int), 7)
  ]

def rows52 : List (List Int) :=
  spherePoints52.map (fun (pi, p, q, s, d) => makeRow pi p q s d)

def checkPointValid (pt : Nat × Int × Int × Int × Nat) : Bool :=
  let (pi, p, q, s, d) := pt
  (pi < 6) && (0 < d) && (p * p + q * q + s * s == (d : Int) * (d : Int))

def targetUnit (idx : Nat) (D : Nat) : List Int :=
  (List.range 70).map (fun i => if i == idx then (D : Int) else 0)

def targetDiff (iPos iNeg : Nat) (D : Nat) : List Int :=
  (List.range 70).map (fun i => if i == iPos then (D : Int) else if i == iNeg then -(D : Int) else 0)

def certDen_b1 : Nat := 1635589985818713055712306684666957047680
def certWeights_b1 : List (Nat × Int) :=
  [(2, 455486870939580436754290617259538256), (3, 609854474103218616568194818017491792), (4, (-706535383650275170481342861224549760 : Int)), (5, (-190461581805690580127829836009400945 : Int)), (9, (-320740120744176318911767192222761942 : Int)), (10, 13360416373132407624296917350559627200), (11, 445597028715733200196335004020093360), (12, 398845514776981306715170859301247630), (13, (-6814427186073531317662867674350790 : Int)), (14, (-5876704942484131979050852530819810 : Int)), (15, 38784731565316794858228384848438820), (16, 37232123661000352608061743389647413), (19, (-870826220994250609558989416886441582 : Int)), (21, 315195506963541186160934744163369817560), (22, 323156848887000089725457574618058160), (25, (-5466277041076804361079605828237110620 : Int)), (26, 888536275238919448925743624996780890), (27, (-1205025230379126432043748894151656160 : Int)), (28, 1409719408596124659419154441091758986976), (29, 2442615788784426932187211688201890800), (30, 947602708423528922975254943827040), (33, (-1058230572823672789793352687827462880 : Int)), (35, (-1294838991730446536116073471977943127 : Int)), (37, (-301245099130645296850314862546886145 : Int)), (38, 23154250476539838470142226397242332204), (40, (-37679203006839003570517448281599885333 : Int)), (41, 4016128641133775903228226359803185), (42, (-7326782210762732057750564514554552400 : Int)), (44, (-605702159568672843440088775509489360 : Int)), (45, 978615867131241427277352835312247334), (46, (-340002461048847904660155673689226800 : Int)), (47, 6872258742293766594851679814641356040), (48, 5595017001172615385691296295259943424), (49, (-52379105689701591538452686603880521868 : Int)), (51, (-57389336877418580446823540975691762 : Int))]

def certDen_b2 : Nat := 3271179971637426111424613369333914095360
def certWeights_b2 : List (Nat × Int) :=
  [(2, 2098901259461351182778339199363807552), (3, 7674678136200621736769994755615842896), (4, (-1288694468066618810136478001547947520 : Int)), (5, (-1855622010076941039143406791591526075 : Int)), (9, 864339082230334978829240570344388670), (10, (-25788144528631882667897525264845059840 : Int)), (11, 812752537496589705303699875285814720), (12, (-957877800511489196616186374668859810 : Int)), (13, 425194790623204811817296896227245610), (14, (-10718892960055516714305603095790120 : Int)), (15, 70741919188031398718299393476338640), (16, 35742644446883051232362309552249319), (19, (-21284501732265363055082584230844770426 : Int)), (21, (-495592165497892904402683776054424273080 : Int)), (22, 184501944011673754797719288450377520), (25, (-9970287613000993806282175546272072240 : Int)), (26, 1620657378348227534629344172564646280), (27, 20910334085129962737535152572316339120), (28, (-5365547585187439103144225562606328096032 : Int)), (29, (-35787054447032345319794625067432908960 : Int)), (30, 1728392372879103556602595172446080), (33, 9838310772451566420098011910983145760), (35, (-11124289832217582038656264903675876701 : Int)), (37, (-549459944633151704754403795249299540 : Int)), (38, 138127781321616314973463400391344385156), (40, (-28815504433808219209411179136793562279 : Int)), (41, 7325270443121689320471558854425620), (42, (-16634333656923888885851241199521180720 : Int)), (44, (-1104778388167069563310445378990406720 : Int)), (45, 5644557158528203665570426030522939282), (46, (-342382224154168096868715858742679280 : Int)), (47, (-339187621344852477294927862331973264360 : Int)), (48, (-6385792741456617339165745099552647072 : Int)), (49, (-208912516766956473254949391992015319524 : Int)), (51, 2141693587541775184754904676519000314)]

def certDen_b3 : Nat := 408897496454678263928076671166739261920
def certWeights_b3 : List (Nat × Int) :=
  [(2, 238851732753487671327218394346595760), (3, (-1024325292914642603370466243801823964 : Int)), (4, 109003723407608488283276011052554880), (5, 49027458659039680908420872379635355), (9, 529397656133102741752676996303974380), (10, (-51634389208035182200937977874805591360 : Int)), (11, (-68746359196391312659905941763001680 : Int)), (12, 132222756866863890444903927285728040), (13, 8990036882915530394156854385688120), (14, 906653417397344792662937269668030), (15, (-5983677887641045370397769394085660 : Int)), (16, (-408105943776013865671423525466086191 : Int)), (19, 2452194130792816849790923314680334312), (21, 1498172331613140355619232981847652681520), (22, 133562366291454849894335749384392000), (25, 843332923506957704544561227976009060), (26, (-137082677846055447528266966318576070 : Int)), (27, 96244456132379292373368864336082320), (28, (-329859747407339302023976270005027745152 : Int)), (29, (-13523535878301228193715616328115280 : Int)), (30, (-146195400711066414850958260783520 : Int)), (33, (-150042260881376870907400695055405440 : Int)), (35, (-480762008528288723550510205048345761 : Int)), (37, 46475857010705951251147915153917135), (38, 12439361330485028003183193037720806336), (40, 24128711827761739377386022049596738621), (41, (-619605168683543173614077947370655 : Int)), (42, (-3370796788275438389702569592058972960 : Int)), (44, 93447252886198804022362853826949680), (45, 232564775239049675805758049230702832), (46, (-144604251814621528810038978569715840 : Int)), (47, (-6600518043856290166467881353044327120 : Int)), (48, 2048845756782865831631046563670684000), (49, (-13730320370396216067467758511115560352 : Int)), (51, (-410530355011180698065399542270228656 : Int))]

def certDen_c12 : Nat := 77885237419938716938681270698426526080
def certWeights_c12 : List (Nat × Int) :=
  [(2, 31834420237021012961885327946441960), (3, (-293718292358443017060599907446313072 : Int)), (4, 416708739428130811609014140818841600), (5, 24933939971679823852688418385880265), (9, 59990154294363775373048054094121974), (10, (-6919589110827619699022857735802330880 : Int)), (11, (-262809450773331373926598101262617600 : Int)), (12, 27577436802396211036181676221092070), (13, (-427555511236274455444271878136190 : Int)), (14, 3466032084510272879657846521449600), (15, (-22874914652033226337220522300371200 : Int)), (16, 44556580869279295936658670271659987), (19, 522012143622981151236125254138846398), (21, 262498921102248791913828013646411222760), (22, 22446564685452290353042457389538800), (25, 3223965094831752427413107050266259200), (26, (-524051363539707131949465649846262400 : Int)), (27, (-81397194502534668778924146256480440 : Int)), (28, (-76880679841464612620586405287152015776 : Int)), (29, 165698091582561000585989101740031560), (30, (-558888258456010227184629439846400 : Int)), (33, (-72390944437199781232614945938903520 : Int)), (35, 135114657688147104586705359768883647), (37, 177671873797858894587270999894043200), (38, (-218400990186146619036651302880341676 : Int)), (40, 9765924624828451634734825050604966893), (41, (-2368679534182330134896511308289600 : Int)), (42, (-510248675348686902751259592292462080 : Int)), (44, 357238135871894630868612711613977600), (45, (-54906510648670038050748646885923174 : Int)), (46, (-23632482816825901229740063652626320 : Int)), (47, 440744563951359186306723595242715440), (48, 387609386494599406972090498132663920), (49, 284435211451214551778697589111863372), (51, (-113451249521089476518061554285702718 : Int))]

def certDen_c13 : Nat := 155770474839877433877362541396853052160
def certWeights_c13 : List (Nat × Int) :=
  [(2, (-14146201762887203922354194596903920 : Int)), (3, 187387609647319065996966772924129968), (4, 384435570095796196332248515918992640), (5, (-20661643663271506698850896395551515 : Int)), (9, (-68405430443835638857777104987435186 : Int)), (10, 5891477632274794736937080511266611200), (11, (-242455440635254084989119593711163040 : Int)), (12, (-683801909495718120265535225881130 : Int)), (13, (-1699699411385437936425510044505390 : Int)), (14, 3197595572887753687331716349753340), (15, (-21103303154177672606834462979015480 : Int)), (16, (-100040457753709065250347675267733113 : Int)), (19, (-224534169985888360177997410651298922 : Int)), (21, (-169543657646430755539223196977858387640 : Int)), (22, (-4575181147905004499676065981386000 : Int)), (25, 2974276135656500200770496731387700680), (26, (-483464745611875690206565279510376460 : Int)), (27, (-73351383689650031587259481454835040 : Int)), (28, 178117517297143797317458953599727858144), (29, 121062485638455103563667103334170160), (30, (-515603600141050061231078623562560 : Int)), (33, (-28730697591081001054607374668052320 : Int)), (35, (-120992658860925460370407578780365133 : Int)), (37, 163911580513536195908550635449848030), (38, 2745607530817687763413806489619547364), (40, (-9338995507964853160024168552032146967 : Int)), (41, (-2185230548193673785398722404670590 : Int)), (42, 155852401518401359953756983685243120), (44, 329570833125176877393791046724307040), (45, 81034683929133897745345729284760866), (46, 5434313020622547781340122192590480), (47, 1338987826935053266960332526436369640), (48, (-39109740822650798044351466797324800 : Int)), (49, (-3995444457796022109067319151702542148 : Int)), (51, 74559309419281482844257521585948682)]

def certDen_c23 : Nat := 19471309354984679234670317674606631520
def certWeights_c23 : List (Nat × Int) :=
  [(2, (-20159894000492968748336517127098150 : Int)), (3, 160844701082608117295162580688388412), (4, 25662984771978055660200880861170560), (5, (-8400294073723588957111619117818800 : Int)), (9, (-49317213621691078140901972978144056 : Int)), (10, 5115182173688845674453314795563572240), (11, (-16185105554502366977888778645602160 : Int)), (12, (-14664888307614180222624438405761995 : Int)), (13, (-186391240563880499689770958877385 : Int)), (14, 213455395070530687067106845369610), (15, (-1408750359258237098709850280274420 : Int)), (16, 76726973459082726712495073391912288), (19, (-364477037672448737046020748944851434 : Int)), (21, (-158532620684337270356437639165282870860 : Int)), (22, (-12908611246223112720383250941778200 : Int)), (25, 198547712840386717255207049285390220), (26, (-32273674367161485862064778588837090 : Int)), (27, 25051388274971397287539989616667790), (28, 47044516236607517475530503096554759936), (29, (-57832315668914666893092600046639110 : Int)), (30, (-34419102622318770035957482550240 : Int)), (33, 31110704877336816676573587844786320), (35, (-5441940422082280199919627231008142 : Int)), (37, 10941912564494333341146210638620245), (38, (-2487583880986677645204752363624315412 : Int)), (40, (-4319276135910357040440188091943694508 : Int)), (41, (-145874998683345661812453402460485 : Int)), (42, 305978374316541086384633755792012980), (44, 22000490926664178894260016680678160), (45, (-8494867487512195731384959485659396 : Int)), (46, 13739974315919317431255038955937920), (47, 92194089423433289191532361213845010), (48, (-213255803454122383430953624470329580 : Int)), (49, 2262975257422718025284379511210499364), (51, 47204957705774847021546903625854048)]

def certDen_c11_c22 : Nat := 467311424519632301632087624190559156480
def certWeights_c11_c22 : List (Nat × Int) :=
  [(2, (-247664047343312685393442426682757024 : Int)), (3, 262448929910412847602323034576817008), (4, (-1149262209241249862509210804085674240 : Int)), (5, (-113420574478375159792086827861042565 : Int)), (9, 154683047143798423412869162030192002), (10, (-13275313359424195264007621586458697600 : Int)), (11, 724815540033400767080502206214020640), (12, (-433288617166462633929030813632416150 : Int)), (13, 39050596865471278697992672038194670), (14, (-9559146026579408285604636149492940 : Int)), (15, 63087889601928585132097301028766680), (16, 636417315199642536946022646955310937), (19, (-1498384659760626974269022655920191494 : Int)), (21, 511142735411900269617860523894522624120), (22, (-276702803326877026901681847056403440 : Int)), (25, (-8891537174113054507186163197449539880 : Int)), (26, 1445307887336512897678215777484648860), (27, 2703740898052105209667217765508879600), (28, (-505375962250423318320147037207113742176 : Int)), (29, (-4969739574236558445970333916248107840 : Int)), (30, 1541386330206609797009628106768960), (33, 1714468538312182652688468460653487200), (35, (-716790636234784126229910307497070563 : Int)), (37, (-490010289875805423624330718869196230 : Int)), (38, (-1499656490459519240363277861650937924 : Int)), (40, 14581140342356057247215354097059828103), (41, 6532701661536473050053159091625190), (42, 5309696376389801749351513480410579120), (44, (-985245209449628519775008114142524640 : Int)), (45, 351418936408388193054978248425144686), (46, 279649758999141004188715087222079280), (47, (-32444806260758974617445830571018048920 : Int)), (48, (-5532337098926926880115414609203085216 : Int)), (49, (-8624662012538659191117343685523159516 : Int)), (51, (-112874132466056361099816585198438618 : Int))]

def certDen_c22_c33 : Nat := 66758774931376043090298232027222736640
def certWeights_c22_c33 : List (Nat × Int) :=
  [(2, 64557211670070390884074925307959424), (3, (-132082855337246035978719946238753616 : Int)), (4, 107868946121418339491129496911321600), (5, 20969071280241543620630411295746925), (9, (-16721000286972490860854031389765394 : Int)), (10, 1103670473558052570536622176728469760), (11, (-68030678993132413088235147012897600 : Int)), (12, 57826558960093808813356586448745070), (13, (-1177688252166383029980099601065510 : Int)), (14, 897214751704596821979351768204600), (15, (-5921385137058734951195951085481200 : Int)), (16, (-164457343281519601010172283565614689 : Int)), (19, 419721572838496166628266224736549190), (21, (-43806049135164089941241488608975768120 : Int)), (22, 46407121915996419976428043865694640), (25, 834553452344184274922552715830269200), (26, (-135655586144168067581433803369357400 : Int)), (27, (-183070101881147853408035548094868240 : Int)), (28, 37491970352072258402971834910697979872), (29, 368025754829263546009851336424989600), (30, (-144673441507415895454991403766400 : Int)), (33, (-156813188271582835137059328432100320 : Int)), (35, 164059708038614170960993863187087851), (37, 45992022649426792852137235447940700), (38, 2529057956036320231543041085055375748), (40, 931480155591550374073683037731768369), (41, (-613154803046042180152833021107100 : Int)), (42, (-1046389253418455274018342058461994800 : Int)), (44, 92474425383457521688383355522257600), (45, (-64810729581043846361100655393555902 : Int)), (46, (-48757450742443327331224279314918000 : Int)), (47, 1146100585818371002592824808294612760), (48, 807920852997572092100919978225494496), (49, (-435057936381788933849100688319685540 : Int)), (51, 6761622428492329746659138136002106)]

/-- Theorem 2a: All 52 cleared rational sphere points satisfy `p^2 + q^2 + s^2 = d^2` with `d > 0` and `pi < 6`. -/
theorem sphere_points_52_on_unit_sphere :
    spherePoints52.length = 52 ∧ spherePoints52.all checkPointValid = true := by
  decide

/-- Theorem 2b: All 8 cleared-integer linear-combination certificates verify identically in `Int^70`. -/
theorem core_cert_52_valid :
    (combineSparse rows52 certWeights_b1 == targetUnit 1 certDen_b1) = true ∧
    (combineSparse rows52 certWeights_b2 == targetUnit 2 certDen_b2) = true ∧
    (combineSparse rows52 certWeights_b3 == targetUnit 3 certDen_b3) = true ∧
    (combineSparse rows52 certWeights_c12 == targetUnit 7 certDen_c12) = true ∧
    (combineSparse rows52 certWeights_c13 == targetUnit 8 certDen_c13) = true ∧
    (combineSparse rows52 certWeights_c23 == targetUnit 9 certDen_c23) = true ∧
    (combineSparse rows52 certWeights_c11_c22 == targetDiff 4 5 certDen_c11_c22) = true ∧
    (combineSparse rows52 certWeights_c22_c33 == targetDiff 5 6 certDen_c22_c33) = true := by
  decide

theorem evalDot_targetUnit_head10 {F : Type} [CommFieldCharZero F]
    (a b1 b2 b3 c11 c22 c33 c12 c13 c23 : F) (tail : List F) (D : Nat) :
    let vs := [a, b1, b2, b3, c11, c22, c33, c12, c13, c23] ++ tail
    evalDot (targetUnit 1 D) vs = mul (ofNat D) b1 ∧
    evalDot (targetUnit 2 D) vs = mul (ofNat D) b2 ∧
    evalDot (targetUnit 3 D) vs = mul (ofNat D) b3 ∧
    evalDot (targetUnit 7 D) vs = mul (ofNat D) c12 ∧
    evalDot (targetUnit 8 D) vs = mul (ofNat D) c13 ∧
    evalDot (targetUnit 9 D) vs = mul (ofNat D) c23 ∧
    evalDot (targetDiff 4 5 D) vs = mul (ofNat D) (sub c11 c22) ∧
    evalDot (targetDiff 5 6 D) vs = mul (ofNat D) (sub c22 c33) := by
  intro vs
  have hzero60 : ∀ ts : List F, evalDot (List.replicate 60 (0 : Int)) ts = zero :=
    evalDot_replicate_zero 60
  have h0 : (ofInt 0 : F) = zero := ofInt_zero
  have hof : (ofInt (D : Int) : F) = ofNat D := rfl
  have hneg : (ofInt (-(D : Int)) : F) = neg (ofNat D) := ofInt_neg_ofNat D
  have hu1 : targetUnit 1 D = [0, (D : Int), 0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 60 0 := rfl
  have hu2 : targetUnit 2 D = [0, 0, (D : Int), 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 60 0 := rfl
  have hu3 : targetUnit 3 D = [0, 0, 0, (D : Int), 0, 0, 0, 0, 0, 0] ++ List.replicate 60 0 := rfl
  have hu7 : targetUnit 7 D = [0, 0, 0, 0, 0, 0, 0, (D : Int), 0, 0] ++ List.replicate 60 0 := rfl
  have hu8 : targetUnit 8 D = [0, 0, 0, 0, 0, 0, 0, 0, (D : Int), 0] ++ List.replicate 60 0 := rfl
  have hu9 : targetUnit 9 D = [0, 0, 0, 0, 0, 0, 0, 0, 0, (D : Int)] ++ List.replicate 60 0 := rfl
  have hd45 : targetDiff 4 5 D = [0, 0, 0, 0, (D : Int), -(D : Int), 0, 0, 0, 0] ++ List.replicate 60 0 := rfl
  have hd56 : targetDiff 5 6 D = [0, 0, 0, 0, 0, (D : Int), -(D : Int), 0, 0, 0] ++ List.replicate 60 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu1, evalDot_append (F := F) _ _ _ _ rfl, hzero60, add_zero]
    simp only [evalDot, h0, zero_mul, zero_add, add_zero, hof]
  · rw [hu2, evalDot_append (F := F) _ _ _ _ rfl, hzero60, add_zero]
    simp only [evalDot, h0, zero_mul, zero_add, add_zero, hof]
  · rw [hu3, evalDot_append (F := F) _ _ _ _ rfl, hzero60, add_zero]
    simp only [evalDot, h0, zero_mul, zero_add, add_zero, hof]
  · rw [hu7, evalDot_append (F := F) _ _ _ _ rfl, hzero60, add_zero]
    simp only [evalDot, h0, zero_mul, zero_add, add_zero, hof]
  · rw [hu8, evalDot_append (F := F) _ _ _ _ rfl, hzero60, add_zero]
    simp only [evalDot, h0, zero_mul, zero_add, add_zero, hof]
  · rw [hu9, evalDot_append (F := F) _ _ _ _ rfl, hzero60, add_zero]
    simp only [evalDot, h0, zero_mul, zero_add, add_zero, hof]
  · rw [hd45, evalDot_append (F := F) _ _ _ _ rfl, hzero60, add_zero]
    simp only [evalDot, h0, zero_mul, zero_add, add_zero, hof, hneg, neg_mul]
    unfold sub
    rw [left_distrib, mul_neg]
  · rw [hd56, evalDot_append (F := F) _ _ _ _ rfl, hzero60, add_zero]
    simp only [evalDot, h0, zero_mul, zero_add, add_zero, hof, hneg, neg_mul]
    unfold sub
    rw [left_distrib, mul_neg]

/-- Theorem 2c (Core Lemma): Zero-Mathlib port of `CoreLemma.lean` over ANY `CommFieldCharZero F`.
    If `h(n) * x_i x_j` agrees with a degree-`<= 2` polynomial on `S^2` for all six `x_i x_j`,
    then `b = 0` and `C = c I_3` (`h` is constant on `S^2`). -/
theorem core_lemma {F : Type} [CommFieldCharZero F]
    (a b1 b2 b3 c11 c22 c33 c12 c13 c23 : F)
    (r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9
     r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9
     r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9
     r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9
     r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9
     r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9 : F)
    (H00 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul x x) =
      quad r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9 x y z)
    (H11 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul y y) =
      quad r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9 x y z)
    (H22 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul z z) =
      quad r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9 x y z)
    (H01 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul x y) =
      quad r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9 x y z)
    (H02 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul x z) =
      quad r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9 x y z)
    (H12 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z) (mul y z) =
      quad r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9 x y z) :
    b1 = zero ∧ b2 = zero ∧ b3 = zero ∧
    c12 = zero ∧ c13 = zero ∧ c23 = zero ∧
    c11 = c22 ∧ c22 = c33 := by
  let vH : List F := [a, b1, b2, b3, c11, c22, c33, c12, c13, c23]
  let v00 : List F := [r00_0, r00_1, r00_2, r00_3, r00_4, r00_5, r00_6, r00_7, r00_8, r00_9]
  let v11 : List F := [r11_0, r11_1, r11_2, r11_3, r11_4, r11_5, r11_6, r11_7, r11_8, r11_9]
  let v22 : List F := [r22_0, r22_1, r22_2, r22_3, r22_4, r22_5, r22_6, r22_7, r22_8, r22_9]
  let v01 : List F := [r01_0, r01_1, r01_2, r01_3, r01_4, r01_5, r01_6, r01_7, r01_8, r01_9]
  let v02 : List F := [r02_0, r02_1, r02_2, r02_3, r02_4, r02_5, r02_6, r02_7, r02_8, r02_9]
  let v12 : List F := [r12_0, r12_1, r12_2, r12_3, r12_4, r12_5, r12_6, r12_7, r12_8, r12_9]
  let vs : List F := vH ++ v00 ++ v11 ++ v22 ++ v01 ++ v02 ++ v12
  have hpts_all := sphere_points_52_on_unit_sphere.2
  have hlen : ∀ r, r ∈ rows52 → r.length = 70 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨⟨pi, p, q, s, d⟩, _, rfl⟩
    exact makeRow_length pi p q s d
  have hzero : ∀ r, r ∈ rows52 → evalDot r vs = zero := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨⟨pi, p, q, s, d⟩, hmem, rfl⟩
    have hval := List.all_eq_true.mp hpts_all (pi, p, q, s, d) hmem
    unfold checkPointValid at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    exact sphere_hyp_to_evalDot a b1 b2 b3 c11 c22 c33 c12 c13 c23
      r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9
      r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9
      r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9
      r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9
      r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9
      r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9
      H00 H11 H22 H01 H02 H12 pi p q s d hval.1.1 hval.1.2 hval.2
  have ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := core_cert_52_valid
  have hvs_eq : vs = [a, b1, b2, b3, c11, c22, c33, c12, c13, c23] ++ (v00 ++ v11 ++ v22 ++ v01 ++ v02 ++ v12) := by
    simp only [vs, vH, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hz := combineSparse_sound rows52 vs hlen hzero certWeights_b1
    rw [beq_iff_eq.mp hc1, hvs_eq, (evalDot_targetUnit_head10 a b1 b2 b3 c11 c22 c33 c12 c13 c23 _ certDen_b1).1] at hz
    exact eq_zero_of_mul_eq_zero_left (ofNat_ne_zero_of_ne_zero (by decide)) hz
  · have hz := combineSparse_sound rows52 vs hlen hzero certWeights_b2
    rw [beq_iff_eq.mp hc2, hvs_eq, (evalDot_targetUnit_head10 a b1 b2 b3 c11 c22 c33 c12 c13 c23 _ certDen_b2).2.1] at hz
    exact eq_zero_of_mul_eq_zero_left (ofNat_ne_zero_of_ne_zero (by decide)) hz
  · have hz := combineSparse_sound rows52 vs hlen hzero certWeights_b3
    rw [beq_iff_eq.mp hc3, hvs_eq, (evalDot_targetUnit_head10 a b1 b2 b3 c11 c22 c33 c12 c13 c23 _ certDen_b3).2.2.1] at hz
    exact eq_zero_of_mul_eq_zero_left (ofNat_ne_zero_of_ne_zero (by decide)) hz
  · have hz := combineSparse_sound rows52 vs hlen hzero certWeights_c12
    rw [beq_iff_eq.mp hc4, hvs_eq, (evalDot_targetUnit_head10 a b1 b2 b3 c11 c22 c33 c12 c13 c23 _ certDen_c12).2.2.2.1] at hz
    exact eq_zero_of_mul_eq_zero_left (ofNat_ne_zero_of_ne_zero (by decide)) hz
  · have hz := combineSparse_sound rows52 vs hlen hzero certWeights_c13
    rw [beq_iff_eq.mp hc5, hvs_eq, (evalDot_targetUnit_head10 a b1 b2 b3 c11 c22 c33 c12 c13 c23 _ certDen_c13).2.2.2.2.1] at hz
    exact eq_zero_of_mul_eq_zero_left (ofNat_ne_zero_of_ne_zero (by decide)) hz
  · have hz := combineSparse_sound rows52 vs hlen hzero certWeights_c23
    rw [beq_iff_eq.mp hc6, hvs_eq, (evalDot_targetUnit_head10 a b1 b2 b3 c11 c22 c33 c12 c13 c23 _ certDen_c23).2.2.2.2.2.1] at hz
    exact eq_zero_of_mul_eq_zero_left (ofNat_ne_zero_of_ne_zero (by decide)) hz
  · have hz := combineSparse_sound rows52 vs hlen hzero certWeights_c11_c22
    rw [beq_iff_eq.mp hc7, hvs_eq, (evalDot_targetUnit_head10 a b1 b2 b3 c11 c22 c33 c12 c13 c23 _ certDen_c11_c22).2.2.2.2.2.2.1] at hz
    exact eq_of_sub_eq_zero (eq_zero_of_mul_eq_zero_left (ofNat_ne_zero_of_ne_zero (by decide)) hz)
  · have hz := combineSparse_sound rows52 vs hlen hzero certWeights_c22_c33
    rw [beq_iff_eq.mp hc8, hvs_eq, (evalDot_targetUnit_head10 a b1 b2 b3 c11 c22 c33 c12 c13 c23 _ certDen_c22_c33).2.2.2.2.2.2.2] at hz
    exact eq_of_sub_eq_zero (eq_zero_of_mul_eq_zero_left (ofNat_ne_zero_of_ne_zero (by decide)) hz)

/-- Theorem 2d: Under the conclusion of `core_lemma`, `h` is identically equal to `a + c11` on `S^2`. -/
theorem core_lemma_const_on_sphere {F : Type} [CommFieldCharZero F]
    (a b1 b2 b3 c11 c22 c33 c12 c13 c23 : F)
    (hsol : b1 = zero ∧ b2 = zero ∧ b3 = zero ∧
            c12 = zero ∧ c13 = zero ∧ c23 = zero ∧
            c11 = c22 ∧ c22 = c33) :
    ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      hq a b1 b2 b3 c11 c22 c33 c12 c13 c23 x y z = add a c11 := by
  intro x y z hsph
  rcases hsol with ⟨hb1, hb2, hb3, hc12, hc13, hc23, h12, h23⟩
  unfold hq
  rw [hb1, hb2, hb3, hc12, hc13, hc23, ← h23, ← h12]
  simp only [zero_mul, add_zero]
  rw [add_assoc a, add_assoc a, ← left_distrib, ← left_distrib, hsph, mul_one]

/-- Theorem 2e: Non-vacuity witness: constant `h = 1` satisfies all six sphere hypotheses `H00..H12`. -/
theorem core_lemma_nonvacuous {F : Type} [CommFieldCharZero F] :
    (∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq one zero zero zero zero zero zero zero zero zero x y z) (mul x x) =
      quad zero zero zero zero one zero zero zero zero zero x y z) ∧
    (∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq one zero zero zero zero zero zero zero zero zero x y z) (mul y y) =
      quad zero zero zero zero zero one zero zero zero zero x y z) ∧
    (∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq one zero zero zero zero zero zero zero zero zero x y z) (mul z z) =
      quad zero zero zero zero zero zero one zero zero zero x y z) ∧
    (∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq one zero zero zero zero zero zero zero zero zero x y z) (mul x y) =
      quad zero zero zero zero zero zero zero one zero zero x y z) ∧
    (∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq one zero zero zero zero zero zero zero zero zero x y z) (mul x z) =
      quad zero zero zero zero zero zero zero zero one zero x y z) ∧
    (∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq one zero zero zero zero zero zero zero zero zero x y z) (mul y z) =
      quad zero zero zero zero zero zero zero zero zero one x y z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro x y z _; unfold hq quad; simp only [zero_mul, add_zero, zero_add, one_mul])

/-- Theorem 2f: Planted dipole rejection: `h = n_z` (`b3 = 1`) cannot satisfy `H00..H12`. -/
theorem core_lemma_rejects_dipole_nz {F : Type} [CommFieldCharZero F]
    (r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9
     r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9
     r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9
     r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9
     r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9
     r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9 : F)
    (H00 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq zero zero zero one zero zero zero zero zero zero x y z) (mul x x) =
      quad r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9 x y z)
    (H11 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq zero zero zero one zero zero zero zero zero zero x y z) (mul y y) =
      quad r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9 x y z)
    (H22 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq zero zero zero one zero zero zero zero zero zero x y z) (mul z z) =
      quad r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9 x y z)
    (H01 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq zero zero zero one zero zero zero zero zero zero x y z) (mul x y) =
      quad r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9 x y z)
    (H02 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq zero zero zero one zero zero zero zero zero zero x y z) (mul x z) =
      quad r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9 x y z)
    (H12 : ∀ x y z : F, add (add (mul x x) (mul y y)) (mul z z) = one →
      mul (hq zero zero zero one zero zero zero zero zero zero x y z) (mul y z) =
      quad r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9 x y z) :
    False := by
  have h := core_lemma zero zero zero one zero zero zero zero zero zero
    r00_0 r00_1 r00_2 r00_3 r00_4 r00_5 r00_6 r00_7 r00_8 r00_9
    r11_0 r11_1 r11_2 r11_3 r11_4 r11_5 r11_6 r11_7 r11_8 r11_9
    r22_0 r22_1 r22_2 r22_3 r22_4 r22_5 r22_6 r22_7 r22_8 r22_9
    r01_0 r01_1 r01_2 r01_3 r01_4 r01_5 r01_6 r01_7 r01_8 r01_9
    r02_0 r02_1 r02_2 r02_3 r02_4 r02_5 r02_6 r02_7 r02_8 r02_9
    r12_0 r12_1 r12_2 r12_3 r12_4 r12_5 r12_6 r12_7 r12_8 r12_9
    H00 H11 H22 H01 H02 H12
  exact one_ne_zero h.2.2.1

end Theorem2

/-! ## Section 5: Theorems 3, 6, 7, 8, Species Ratio Lemma & Wilson Doubler Mass -/

section Theorems3678

open CommFieldCharZero
open OrderedFieldCharZero

/-- Theorem 3a: Frozen-frame reciprocal compensation (`eta = eta_star * (1 + eps z^2)`, `tau = (1 + eps z^2)^(-1)`)
    is strictly positive for `eps > 0`, satisfies `tau * eta = eta_star`, and cancels `eps` and `z` from the coupling. -/
theorem frozen_frame_reciprocal_compensation {F : Type} [OrderedFieldCharZero F]
    (twoPi hbar etaStar eps z : F)
    (he : OrderedFieldCharZero.pos eps) :
    let f := add one (mul eps (mul z z))
    let eta := mul etaStar f
    let tau := inv f
    OrderedFieldCharZero.pos tau ∧
    mul tau eta = etaStar ∧
    div twoPi (mul hbar (mul tau eta)) = div twoPi (mul hbar etaStar) := by
  dsimp only
  have hfpos : OrderedFieldCharZero.pos (add one (mul eps (mul z z))) := pos_one_add_eps_sq he z
  have hfne : add one (mul eps (mul z z)) ≠ zero := OrderedFieldCharZero.pos_ne_zero _ hfpos
  have hprod : mul (inv (add one (mul eps (mul z z)))) (mul etaStar (add one (mul eps (mul z z)))) = etaStar := by
    calc mul (inv (add one (mul eps (mul z z)))) (mul etaStar (add one (mul eps (mul z z))))
      _ = mul etaStar (mul (inv (add one (mul eps (mul z z)))) (add one (mul eps (mul z z)))) := by ac_rfl
      _ = etaStar := by rw [inv_mul_cancel hfne, mul_one]
  refine ⟨OrderedFieldCharZero.pos_inv _ hfpos, hprod, ?_⟩
  rw [hprod]

/-- Theorem 3b: Constant product `w = C` matches Einstein coupling `8 pi G_*` with `G_* = 1 / (4 hbar C)`. -/
theorem frozen_frame_einstein_coupling {F : Type} [CommFieldCharZero F]
    (twoPi hbar C : F) (hh : hbar ≠ zero) (hC : C ≠ zero) :
    let four : F := ofNat 4
    let Gstar : F := inv (mul four (mul hbar C))
    div twoPi (mul hbar C) = mul (mul four twoPi) Gstar := by
  dsimp only
  have h4ne : (ofNat 4 : F) ≠ zero := ofNat_ne_zero_of_ne_zero (by decide)
  have hhC : mul hbar C ≠ zero := mul_ne_zero hh hC
  unfold div
  rw [inv_mul_eq_mul_inv h4ne hhC]
  calc mul twoPi (inv (mul hbar C))
    _ = mul (mul (ofNat 4) (inv (ofNat 4))) (mul twoPi (inv (mul hbar C))) := by
        rw [mul_inv_cancel _ h4ne, one_mul]
    _ = mul (mul (ofNat 4) twoPi) (mul (inv (ofNat 4)) (inv (mul hbar C))) := by ac_rfl

/-- Theorem 6a: Flat-vacuum second-derivative entropy transport obstruction:
    with `R_kk = 0`, `eta1 = 0`, `eta2 = 2 eta0 a` (`eta0, a, eps > 0`), `Delta S / dA = -(eta0 a eps^2) < 0`. -/
theorem entropy_transport_flat_vacuum_nonzero {F : Type} [OrderedFieldCharZero F]
    (eta0 a eps : F)
    (h0 : OrderedFieldCharZero.pos eta0)
    (ha : OrderedFieldCharZero.pos a)
    (he : OrderedFieldCharZero.pos eps) :
    let t2 : F := ofNat 2
    let half : F := inv t2
    let eta1 : F := zero
    let eta2 : F := mul t2 (mul eta0 a)
    let Rkk : F := zero
    let dS : F := add (mul eps eta1) (mul half (mul (mul eps eps) (sub (mul eta0 Rkk) eta2)))
    dS = neg (mul eta0 (mul a (mul eps eps))) ∧ lt dS zero := by
  dsimp only
  have h2ne : (ofNat 2 : F) ≠ zero := ofNat_ne_zero_of_ne_zero (by decide)
  have hdS : add (mul eps zero)
                 (mul (inv (ofNat 2)) (mul (mul eps eps) (sub (mul eta0 zero) (mul (ofNat 2) (mul eta0 a))))) =
             neg (mul eta0 (mul a (mul eps eps))) := by
    unfold sub
    rw [mul_zero, mul_zero, zero_add, zero_add, mul_neg, mul_neg]
    congr 1
    calc mul (inv (ofNat 2)) (mul (mul eps eps) (mul (ofNat 2) (mul eta0 a)))
      _ = mul (mul (inv (ofNat 2)) (ofNat 2)) (mul eta0 (mul a (mul eps eps))) := by ac_rfl
      _ = mul eta0 (mul a (mul eps eps)) := by rw [inv_mul_cancel h2ne, one_mul]
  refine ⟨hdS, ?_⟩
  rw [hdS]
  unfold lt sub
  rw [zero_add, neg_neg]
  exact OrderedFieldCharZero.pos_mul eta0 _ h0 (OrderedFieldCharZero.pos_mul a _ ha (OrderedFieldCharZero.pos_mul eps eps he he))

/-- Theorem 6b: Entropy-stationary cut (`theta = -eta1 / eta0`) yields the exact `3/2` coefficient identity. -/
theorem entropy_stationary_second_deriv {F : Type} [CommFieldCharZero F]
    (eta0 eta1 eta2 Rkk sigma2 : F) (h0 : eta0 ≠ zero) :
    let t2 : F := ofNat 2
    let t3 : F := ofNat 3
    let theta : F := neg (div eta1 eta0)
    let thetaPrime : F := sub (sub (neg (div (mul theta theta) t2)) sigma2) Rkk
    let secondS : F := add (add eta2 (mul t2 (mul eta1 theta)))
                           (mul eta0 (add thetaPrime (mul theta theta)))
    secondS = sub (sub eta2 (mul (div t3 t2) (div (mul eta1 eta1) eta0)))
                  (mul eta0 (add Rkk sigma2)) := by
  dsimp only
  have h2ne : (ofNat 2 : F) ≠ zero := ofNat_ne_zero_of_ne_zero (by decide)
  have h3_eq : (ofNat 3 : F) = add (ofNat 2) one := rfl
  have h4_eq : (ofNat 4 : F) = add (ofNat 3) one := rfl
  have h2_eq : (ofNat 2 : F) = add one one := by
    change add (add zero one) one = add one one
    rw [zero_add]
  -- Simplify each piece in terms of `q := eta1^2 / eta0`
  let q : F := div (mul eta1 eta1) eta0
  have hth_sq : mul eta0 (mul (neg (div eta1 eta0)) (neg (div eta1 eta0))) = q := by
    rw [neg_mul_neg]
    unfold q div
    calc mul eta0 (mul (mul eta1 (inv eta0)) (mul eta1 (inv eta0)))
      _ = mul (mul eta0 (inv eta0)) (mul (mul eta1 eta1) (inv eta0)) := by ac_rfl
      _ = mul (mul eta1 eta1) (inv eta0) := by rw [mul_inv_cancel _ h0, one_mul]
  have hth_lin : mul (ofNat 2) (mul eta1 (neg (div eta1 eta0))) = neg (mul (ofNat 2) q) := by
    unfold q div
    rw [mul_neg, mul_neg]
    congr 1
    ac_rfl
  have hhalf_sq : mul eta0 (neg (div (mul (neg (div eta1 eta0)) (neg (div eta1 eta0))) (ofNat 2))) =
                  neg (div q (ofNat 2)) := by
    rw [mul_neg]
    congr 1
    unfold div
    calc mul eta0 (mul (mul (neg (mul eta1 (inv eta0))) (neg (mul eta1 (inv eta0)))) (inv (ofNat 2)))
      _ = mul (mul eta0 (mul (neg (div eta1 eta0)) (neg (div eta1 eta0)))) (inv (ofNat 2)) := by
          unfold div; ac_rfl
      _ = mul q (inv (ofNat 2)) := by rw [hth_sq]
  have hcomb : add (neg (mul (ofNat 2) q)) (add (neg (div q (ofNat 2))) q) =
               neg (mul (div (ofNat 3) (ofNat 2)) q) := by
    -- Verify after multiplying both sides by `ofNat 2 ≠ 0`
    apply mul_left_cancel_of_ne_zero h2ne
    rw [left_distrib, left_distrib, mul_neg, mul_neg, mul_neg]
    have hl1 : mul (ofNat 2) (div q (ofNat 2)) = q := by
      unfold div; rw [mul_comm, mul_inv_mul_cancel h2ne]
    have hr1 : mul (ofNat 2) (mul (div (ofNat 3) (ofNat 2)) q) = mul (ofNat 3) q := by
      unfold div
      calc mul (ofNat 2) (mul (mul (ofNat 3) (inv (ofNat 2))) q)
        _ = mul (mul (ofNat 2) (inv (ofNat 2))) (mul (ofNat 3) q) := by ac_rfl
        _ = mul (ofNat 3) q := by rw [mul_inv_cancel _ h2ne, one_mul]
    rw [hl1, hr1]
    have h4 : mul (ofNat 2) (mul (ofNat 2) q) = mul (ofNat 4) q := by
      rw [← mul_assoc, ← ofNat_mul]
    rw [h4, h4_eq, h3_eq, h2_eq]
    have hq_exp : mul (add (add (add one one) one) one) q = add (add (add q q) q) q := by
      simp only [right_distrib, one_mul]
    have hq3 : mul (add (add one one) one) q = add (add q q) q := by
      simp only [right_distrib, one_mul]
    have hq2 : mul (add one one) q = add q q := by
      simp only [right_distrib, one_mul]
    rw [hq_exp, hq3, hq2]
    simp only [neg_add]
    calc add (add (add (add (neg q) (neg q)) (neg q)) (neg q)) (add (neg q) (add q q))
      _ = add (add (add (neg q) (neg q)) (neg q)) (add (add (neg q) q) (add (neg q) q)) := by ac_rfl
      _ = add (add (neg q) (neg q)) (neg q) := by rw [add_left_neg, add_zero, add_zero]
  -- Assemble all terms
  unfold sub
  rw [hth_lin, left_distrib, left_distrib, left_distrib, hhalf_sq, hth_sq]
  rw [mul_neg, mul_neg, left_distrib, neg_add]
  calc add (add eta2 (neg (mul (ofNat 2) q)))
           (add (add (add (neg (div q (ofNat 2))) (neg (mul eta0 sigma2))) (neg (mul eta0 Rkk))) q)
    _ = add (add eta2 (add (neg (mul (ofNat 2) q)) (add (neg (div q (ofNat 2))) q)))
            (add (neg (mul eta0 Rkk)) (neg (mul eta0 sigma2))) := by ac_rfl
    _ = add (add eta2 (neg (mul (div (ofNat 3) (ofNat 2)) q)))
            (add (neg (mul eta0 Rkk)) (neg (mul eta0 sigma2))) := by rw [hcomb]

/-- Theorem 7a: Restored-state two-channel Clausius second-law cycle obstruction:
    moving heat `Q > 0` from `T_cold` to `T_hot` (`0 < T_cold < T_hot`) gives `Delta S_gen = Q/T_hot - Q/T_cold < 0`. -/
theorem second_law_cycle_obstruction {F : Type} [OrderedFieldCharZero F]
    (Qheat Tcold Thot : F)
    (hQ : OrderedFieldCharZero.pos Qheat)
    (hTc : OrderedFieldCharZero.pos Tcold)
    (hTh_gt : lt Tcold Thot) :
    lt (sub (div Qheat Thot) (div Qheat Tcold)) zero := by
  have hdiff : OrderedFieldCharZero.pos (sub Thot Tcold) := hTh_gt
  have hTh : OrderedFieldCharZero.pos Thot := by
    have heq : Thot = add Tcold (sub Thot Tcold) := by
      unfold sub
      calc Thot
        _ = add zero Thot := (zero_add Thot).symm
        _ = add (add Tcold (neg Tcold)) Thot := by rw [add_right_neg]
        _ = add Tcold (add Thot (neg Tcold)) := by ac_rfl
    rw [heq]
    exact OrderedFieldCharZero.pos_add Tcold _ hTc hdiff
  have hTc_ne : Tcold ≠ zero := OrderedFieldCharZero.pos_ne_zero _ hTc
  have hTh_ne : Thot ≠ zero := OrderedFieldCharZero.pos_ne_zero _ hTh
  have hpos_rhs : OrderedFieldCharZero.pos (mul Qheat (mul (sub Thot Tcold) (mul (inv Tcold) (inv Thot)))) :=
    OrderedFieldCharZero.pos_mul Qheat _ hQ
      (OrderedFieldCharZero.pos_mul _ _ hdiff
        (OrderedFieldCharZero.pos_mul _ _ (OrderedFieldCharZero.pos_inv _ hTc) (OrderedFieldCharZero.pos_inv _ hTh)))
  have hident : sub zero (sub (div Qheat Thot) (div Qheat Tcold)) =
                mul Qheat (mul (sub Thot Tcold) (mul (inv Tcold) (inv Thot))) := by
    unfold sub div
    rw [zero_add, neg_add, neg_neg, right_distrib, left_distrib]
    have t1 : mul Qheat (mul Thot (mul (inv Tcold) (inv Thot))) = mul Qheat (inv Tcold) := by
      calc mul Qheat (mul Thot (mul (inv Tcold) (inv Thot)))
        _ = mul (mul Qheat (inv Tcold)) (mul Thot (inv Thot)) := by ac_rfl
        _ = mul Qheat (inv Tcold) := by rw [mul_inv_cancel _ hTh_ne, mul_one]
    have t2 : mul Qheat (mul (neg Tcold) (mul (inv Tcold) (inv Thot))) = neg (mul Qheat (inv Thot)) := by
      rw [neg_mul, mul_neg]
      congr 1
      calc mul Qheat (mul Tcold (mul (inv Tcold) (inv Thot)))
        _ = mul (mul Qheat (inv Thot)) (mul Tcold (inv Tcold)) := by ac_rfl
        _ = mul Qheat (inv Thot) := by rw [mul_inv_cancel _ hTc_ne, mul_one]
    rw [t1, t2, add_comm]
  unfold lt
  rw [hident]
  exact hpos_rhs

/-- Theorem 7b: Reciprocal compensation invariance of the cycle obstruction:
    for any restored state-function horizon/frame/apparatus entropy (`S_final = S_initial`),
    `Delta S_gen = (S_final - S_initial) + Q/T_hot - Q/T_cold < 0`. -/
theorem second_law_cycle_compensation_invariance {F : Type} [OrderedFieldCharZero F]
    (Sinit Sfinal Qheat Tcold Thot : F)
    (hrestored : Sfinal = Sinit)
    (hQ : OrderedFieldCharZero.pos Qheat)
    (hTc : OrderedFieldCharZero.pos Tcold)
    (hTh_gt : lt Tcold Thot) :
    lt (add (sub Sfinal Sinit) (sub (div Qheat Thot) (div Qheat Tcold))) zero := by
  rw [hrestored, sub_self, zero_add]
  exact second_law_cycle_obstruction Qheat Tcold Thot hQ hTc hTh_gt

/-- Theorem 8: Conical-defect replica derivative normalization:
    for `I_E(1) = I_reg` and `I_E'(1) = I_reg + A/(4 G_ren)`,
    `S = (1 * I_E'(1) - I_E(1)) / hbar = A / (4 hbar G_ren)` (regular term cancels). -/
theorem conical_replica_normalization {F : Type} [CommFieldCharZero F]
    (Ireg A Gren hbar : F) (hG : Gren ≠ zero) (hh : hbar ≠ zero) :
    let four : F := ofNat 4
    let IE1 : F := Ireg
    let dIE1 : F := add Ireg (div A (mul four Gren))
    div (sub (mul one dIE1) IE1) hbar = div A (mul four (mul hbar Gren)) := by
  dsimp only
  have h4ne : (ofNat 4 : F) ≠ zero := ofNat_ne_zero_of_ne_zero (by decide)
  rw [one_mul]
  unfold sub
  have hcancel : add (add Ireg (div A (mul (ofNat 4) Gren))) (neg Ireg) = div A (mul (ofNat 4) Gren) := by
    calc add (add Ireg (div A (mul (ofNat 4) Gren))) (neg Ireg)
      _ = add (add Ireg (neg Ireg)) (div A (mul (ofNat 4) Gren)) := by ac_rfl
      _ = div A (mul (ofNat 4) Gren) := by rw [add_right_neg, zero_add]
  rw [hcancel]
  unfold div
  rw [inv_mul_eq_mul_inv h4ne hG, inv_mul_eq_mul_inv h4ne (mul_ne_zero hh hG), inv_mul_eq_mul_inv hh hG]
  ac_rfl

/-- Species-Compensation Ratio Lemma (necessity & sufficiency):
    a single nonzero `tau(n)` compensating two species separately forces equal normalized profiles
    `eta1(n)/eta1(n0) = eta2(n)/eta2(n0)`; unequal normalized ratios exclude any common `tau`. -/
theorem species_compensation_ratio_iff {F : Type} [CommFieldCharZero F]
    (eta1_n eta1_n0 eta2_n eta2_n0 : F)
    (h10 : eta1_n0 ≠ zero) (h20 : eta2_n0 ≠ zero) (h1n : eta1_n ≠ zero) :
    (∃ tau_n tau_n0 : F, tau_n ≠ zero ∧ tau_n0 ≠ zero ∧
      mul tau_n eta1_n = mul tau_n0 eta1_n0 ∧
      mul tau_n eta2_n = mul tau_n0 eta2_n0) ↔
    div eta1_n eta1_n0 = div eta2_n eta2_n0 := by
  constructor
  · rintro ⟨tau_n, tau_n0, htn, _ht0, heq1, heq2⟩
    have hr1 : div eta1_n eta1_n0 = div tau_n0 tau_n := by
      apply mul_left_cancel_of_ne_zero htn
      apply mul_left_cancel_of_ne_zero h10
      calc mul eta1_n0 (mul tau_n (div eta1_n eta1_n0))
        _ = mul tau_n (mul (div eta1_n eta1_n0) eta1_n0) := by ac_rfl
        _ = mul tau_n eta1_n := by rw [div_mul_cancel h10]
        _ = mul tau_n0 eta1_n0 := heq1
        _ = mul eta1_n0 (mul (div tau_n0 tau_n) tau_n) := by rw [div_mul_cancel htn, mul_comm]
        _ = mul eta1_n0 (mul tau_n (div tau_n0 tau_n)) := by ac_rfl
    have hr2 : div eta2_n eta2_n0 = div tau_n0 tau_n := by
      apply mul_left_cancel_of_ne_zero htn
      apply mul_left_cancel_of_ne_zero h20
      calc mul eta2_n0 (mul tau_n (div eta2_n eta2_n0))
        _ = mul tau_n (mul (div eta2_n eta2_n0) eta2_n0) := by ac_rfl
        _ = mul tau_n eta2_n := by rw [div_mul_cancel h20]
        _ = mul tau_n0 eta2_n0 := heq2
        _ = mul eta2_n0 (mul (div tau_n0 tau_n) tau_n) := by rw [div_mul_cancel htn, mul_comm]
        _ = mul eta2_n0 (mul tau_n (div tau_n0 tau_n)) := by ac_rfl
    exact hr1.trans hr2.symm
  · intro hratio
    let R : F := div eta1_n eta1_n0
    have hRne : R ≠ zero := mul_ne_zero h1n (inv_ne_zero h10)
    refine ⟨inv R, one, inv_ne_zero hRne, one_ne_zero, ?_, ?_⟩
    · rw [one_mul]
      calc mul (inv R) eta1_n
        _ = mul (inv R) (mul R eta1_n0) := by rw [div_mul_cancel h10]
        _ = mul (mul (inv R) R) eta1_n0 := (mul_assoc _ _ _).symm
        _ = eta1_n0 := by rw [inv_mul_cancel hRne, one_mul]
    · rw [one_mul]
      calc mul (inv R) eta2_n
        _ = mul (inv R) (mul (div eta2_n eta2_n0) eta2_n0) := by rw [div_mul_cancel h20]
        _ = mul (inv R) (mul R eta2_n0) := by rw [← hratio]
        _ = mul (mul (inv R) R) eta2_n0 := (mul_assoc _ _ _).symm
        _ = eta2_n0 := by rw [inv_mul_cancel hRne, one_mul]

/-- Wilson-Dirac Corner Doubler Mass Lemma:
    for `r > 0` and any Brillouin-zone corner with `j >= 1` coordinates equal to `pi`,
    the Wilson mass `2 * r * j` is strictly positive, leaving only `j = 0` massless. -/
theorem wilson_doubler_corner_mass {F : Type} [OrderedFieldCharZero F]
    (r : F) (hr : OrderedFieldCharZero.pos r) (j : Nat) (hj : 0 < j) :
    OrderedFieldCharZero.pos (mul (ofNat 2) (mul r (ofNat j))) := by
  cases j with
  | zero => exact absurd hj (by decide)
  | succ k =>
    exact OrderedFieldCharZero.pos_mul _ _ (pos_ofNat_succ 1)
      (OrderedFieldCharZero.pos_mul r _ hr (pos_ofNat_succ k))

end Theorems3678

end HorizonEntropy
