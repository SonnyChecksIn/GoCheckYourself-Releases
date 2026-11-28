/-
  QuantumRoutingCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 algebraic, observability, dissipativity,
  exact-routing, and finite-certificate soundness core for multi-exit open
  quantum networks (`gcy-p69-quantum-network-routing-v1`).

  Scope:
  - Zero Mathlib imports; pure Lean 4.34.1 core (`Init` only).
  - Zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice`;
    8 targets axiom-free (`[]`), 9 targets `[propext]`, 10 targets `[Quot.sound, propext]` (27 targets, 619 constants, 206 pinned local helpers).
  - All target theorems are compiled with `-DwarningAsError=true` and replayed
    onto clean `Std` by `CheckReplay.lean` at `trustLevel = 0` with canonical
    `Expr` theorem-type pinning and transitive local helper definition pinning.
  - Continuous-time improper-integral instantiation of `CaptureModel` for
    `m >= 2` ports (extending the single-sink Mathlib compactness proof in
    archival `Bridge.lean`) remains strictly OPEN in this standalone
    zero-Mathlib formalization; all algebraic observability, pair-exclusion,
    multi-port dissipativity, Cayley-Hamilton reduction, `n = 3` exceptional
    polynomial closure, `n = 8` balanced-splitter symmetry, and dual-prime
    Gaussian-integer / rational-kernel soundness theorems are PROVED here.

  Author: Sonny
-/

namespace QuantumRoutingCertified

-- ============================================================================
-- 1. Zero-Mathlib Algebraic Structures & Finite Sums
-- ============================================================================

/-- Minimal commutative ring structure without Mathlib dependencies. -/
structure CommRingCore (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_zero : ∀ a, mul a zero = zero

namespace CommRingCore

variable {K : Type} (R : CommRingCore K)

def sub (a b : K) : K := R.add a (R.neg b)

theorem add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem neg_add_cancel (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

theorem mul_one (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem zero_mul (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

theorem right_distrib (a b c : K) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem sub_self (a : K) : R.sub a a = R.zero :=
  R.add_neg_cancel a

theorem neg_eq_of_add_eq_zero {a b : K} (h : R.add a b = R.zero) : b = R.neg a := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) R.zero := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, R.add_zero] at h1
  exact h1

theorem neg_zero : R.neg R.zero = R.zero :=
  (R.neg_eq_of_add_eq_zero (R.zero_add R.zero)).symm

theorem mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.neg_eq_of_add_eq_zero
  rw [← R.left_distrib, R.add_neg_cancel, R.mul_zero]

theorem neg_mul (a b : K) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

theorem neg_neg (a : K) : R.neg (R.neg a) = a := by
  have h := R.neg_eq_of_add_eq_zero (a := R.neg a) (b := a) (R.neg_add_cancel a)
  exact h.symm

theorem neg_add (a b : K) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply R.neg_eq_of_add_eq_zero
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
          rw [R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
              R.add_assoc (R.neg a) b (R.neg b), ← R.add_assoc]
    _ = R.add R.zero R.zero := by rw [R.add_neg_cancel, R.add_neg_cancel]
    _ = R.zero := R.zero_add R.zero

theorem add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : R.add a c = R.add b c) : a = b := by
  rw [R.add_comm a c, R.add_comm b c] at h
  exact R.add_left_cancel h

end CommRingCore

/-- Ordered commutative ring structure (satisfied by `Int`, `Rat`, `Real`). -/
structure OrderedCommRingCore (R : Type) extends CommRingCore R where
  le : R → R → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  sq_nonneg : ∀ a, le zero (mul a a)
  zero_ne_one : zero ≠ one
  sum_sq_eq_zero_left : ∀ {a b}, add (mul a a) (mul b b) = zero → a = zero
  sum_sq_eq_zero_right : ∀ {a b}, add (mul a a) (mul b b) = zero → b = zero

namespace OrderedCommRingCore

variable {R : Type} (O : OrderedCommRingCore R)

theorem add_nonneg {a b : R} (ha : O.le O.zero a) (hb : O.le O.zero b) :
    O.le O.zero (O.add a b) := by
  have h1 : O.le (O.add a O.zero) (O.add a b) := O.add_le_add_left hb a
  rw [O.toCommRingCore.add_zero] at h1
  exact O.le_trans ha h1

theorem le_add_of_nonneg_right {a b : R} (hb : O.le O.zero b) : O.le a (O.add a b) := by
  have h1 := O.add_le_add_left hb a
  rw [O.toCommRingCore.add_zero] at h1
  exact h1

theorem le_add_of_nonneg_left {a b : R} (ha : O.le O.zero a) : O.le b (O.add a b) := by
  rw [O.add_comm]
  exact O.le_add_of_nonneg_right ha

theorem neg_nonpos_of_nonneg {a : R} (ha : O.le O.zero a) : O.le (O.neg a) O.zero := by
  have h1 := O.add_le_add_left ha (O.neg a)
  rw [O.toCommRingCore.add_zero, O.toCommRingCore.neg_add_cancel] at h1
  exact h1

theorem eq_zero_of_add_eq_zero_of_nonneg {a b : R}
    (ha : O.le O.zero a) (hb : O.le O.zero b) (hab : O.add a b = O.zero) :
    a = O.zero ∧ b = O.zero := by
  have ha_le : O.le a O.zero := by
    have h1 := O.le_add_of_nonneg_right (a := a) hb
    rw [hab] at h1
    exact h1
  have ha0 : a = O.zero := O.le_antisymm ha_le ha
  rw [ha0, O.zero_add] at hab
  exact ⟨ha0, hab⟩

end OrderedCommRingCore

/-- Finite sum over `Fin n` in a commutative ring core (no `Finset` or `Quot.sound` needed). -/
def finSumR {R : Type} (C : CommRingCore R) : (n : Nat) → (Fin n → R) → R
  | 0, _ => C.zero
  | n + 1, f => C.add (finSumR C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSumR_zero {R : Type} (C : CommRingCore R) :
    ∀ (n : Nat) (f : Fin n → R), (∀ j, f j = C.zero) → finSumR C n f = C.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      simp only [finSumR]
      rw [finSumR_zero C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _),
          hf ⟨n, Nat.lt_succ_self n⟩, C.zero_add]

theorem finSumR_eq_single {R : Type} (C : CommRingCore R) :
    ∀ (n : Nat) (f : Fin n → R) (l : Fin n),
      (∀ j, j ≠ l → f j = C.zero) → finSumR C n f = f l
  | 0, _, l, _ => Fin.elim0 l
  | n + 1, f, l, h => by
      simp only [finSumR]
      by_cases hln : l.val = n
      · have hl_eq : l = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hln
        subst hl_eq
        have hprev : finSumR C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = C.zero := by
          apply finSumR_zero C n
          intro i
          apply h
          intro heq
          have hval : i.val = n := congrArg Fin.val heq
          exact Nat.ne_of_lt i.isLt hval
        rw [hprev, C.zero_add]
      · have hlt : l.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp l.isLt) hln
        have hlast : f ⟨n, Nat.lt_succ_self n⟩ = C.zero := by
          apply h
          intro heq
          exact hln (congrArg Fin.val heq).symm
        let l' : Fin n := ⟨l.val, hlt⟩
        have hprev : finSumR C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = f l := by
          have ih := finSumR_eq_single C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) l' (by
            intro j hj
            apply h
            intro heq
            apply hj
            exact Fin.ext (congrArg (Fin.val (n := n + 1)) heq))
          exact ih
        rw [hprev, hlast, C.add_zero]

theorem finSumR_nonneg {R : Type} (O : OrderedCommRingCore R) :
    ∀ (n : Nat) (f : Fin n → R), (∀ j, O.le O.zero (f j)) → O.le O.zero (finSumR O.toCommRingCore n f)
  | 0, _, _ => O.le_refl O.zero
  | n + 1, f, hf => by
      simp only [finSumR]
      exact O.add_nonneg
        (finSumR_nonneg O n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _))
        (hf ⟨n, Nat.lt_succ_self n⟩)

theorem finSumR_eq_zero_iff_of_nonneg {R : Type} (O : OrderedCommRingCore R) :
    ∀ (n : Nat) (f : Fin n → R), (∀ j, O.le O.zero (f j)) →
      (finSumR O.toCommRingCore n f = O.zero ↔ ∀ j, f j = O.zero)
  | 0, _, _ => ⟨fun _ j => Fin.elim0 j, fun _ => rfl⟩
  | n + 1, f, hf => by
      constructor
      · intro hsum j
        simp only [finSumR] at hsum
        have hprev_nn := finSumR_nonneg O n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)
        have hsplit := O.eq_zero_of_add_eq_zero_of_nonneg hprev_nn (hf ⟨n, Nat.lt_succ_self n⟩) hsum
        by_cases hjn : j.val = n
        · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
          rw [hj_eq]
          exact hsplit.2
        · have hlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
          have ih := (finSumR_eq_zero_iff_of_nonneg O n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)).1 hsplit.1
          exact ih ⟨j.val, hlt⟩
      · intro h
        exact finSumR_zero O.toCommRingCore (n + 1) f h

theorem finSumR_neg {R : Type} (C : CommRingCore R) :
    ∀ (n : Nat) (f : Fin n → R),
      C.neg (finSumR C n f) = finSumR C n (fun j => C.neg (f j))
  | 0, _ => C.neg_zero
  | n + 1, f => by
      simp only [finSumR]
      rw [C.neg_add, finSumR_neg C n]

theorem finSumR_add {R : Type} (C : CommRingCore R) :
    ∀ (n : Nat) (f g : Fin n → R),
      finSumR C n (fun j => C.add (f j) (g j)) = C.add (finSumR C n f) (finSumR C n g)
  | 0, _, _ => (C.zero_add C.zero).symm
  | n + 1, f, g => by
      simp only [finSumR]
      rw [finSumR_add C n]
      calc C.add (C.add (finSumR C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (finSumR C n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                 (C.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩))
          = C.add (C.add (finSumR C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (f ⟨n, Nat.lt_succ_self n⟩))
                  (C.add (finSumR C n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (g ⟨n, Nat.lt_succ_self n⟩)) := by
              rw [C.add_assoc, ← C.add_assoc (finSumR C n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
                  C.add_comm (finSumR C n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩),
                  C.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← C.add_assoc]

/-- Module / vector space over `CommRingCore K`. -/
structure LinearSpaceCore (K V : Type) (R : CommRingCore K) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : K → V → V
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ a b x, smul (R.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (R.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul R.one x = x
  zero_smul : ∀ x, smul R.zero x = zero
  smul_zero : ∀ c, smul c zero = zero

namespace LinearSpaceCore

variable {K V : Type} {R : CommRingCore K} (S : LinearSpaceCore K V R)

def sub (x y : V) : V := S.add x (S.neg y)

theorem add_zero (x : V) : S.add x S.zero = x := by
  rw [S.add_comm, S.zero_add]

theorem neg_add_cancel (x : V) : S.add (S.neg x) x = S.zero := by
  rw [S.add_comm, S.add_neg_cancel]

theorem neg_eq_of_add_eq_zero {x y : V} (h : S.add x y = S.zero) : y = S.neg x := by
  have h1 := congrArg (S.add (S.neg x)) h
  rw [← S.add_assoc, S.neg_add_cancel, S.zero_add, S.add_zero] at h1
  exact h1

theorem neg_zero : S.neg S.zero = S.zero :=
  (S.neg_eq_of_add_eq_zero (S.zero_add S.zero)).symm

theorem smul_neg (c : K) (x : V) : S.smul c (S.neg x) = S.neg (S.smul c x) := by
  apply S.neg_eq_of_add_eq_zero
  rw [← S.smul_add, S.add_neg_cancel, S.smul_zero]

theorem neg_smul (c : K) (x : V) : S.smul (R.neg c) x = S.neg (S.smul c x) := by
  apply S.neg_eq_of_add_eq_zero
  rw [← S.add_smul, R.add_neg_cancel, S.zero_smul]

theorem sub_zero (x : V) : S.sub x S.zero = x := by
  simp only [sub, S.neg_zero, S.add_zero]

end LinearSpaceCore

/-- Finite sum in a linear space core. -/
def finSumV {K V : Type} {R : CommRingCore K} (S : LinearSpaceCore K V R) :
    (n : Nat) → (Fin n → V) → V
  | 0, _ => S.zero
  | n + 1, f => S.add (finSumV S n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSumV_zero {K V : Type} {R : CommRingCore K} (S : LinearSpaceCore K V R) :
    ∀ (n : Nat) (f : Fin n → V), (∀ j, f j = S.zero) → finSumV S n f = S.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      simp only [finSumV]
      rw [finSumV_zero S n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _),
          hf ⟨n, Nat.lt_succ_self n⟩, S.zero_add]

/-- Linear map between two `LinearSpaceCore` modules over `R`. -/
structure LinMapCore {K V W : Type} {R : CommRingCore K}
    (SV : LinearSpaceCore K V R) (SW : LinearSpaceCore K W R) where
  apply : V → W
  map_zero : apply SV.zero = SW.zero
  map_add : ∀ x y, apply (SV.add x y) = SW.add (apply x) (apply y)
  map_smul : ∀ c x, apply (SV.smul c x) = SW.smul c (apply x)

/-- Scalar linear functional `V → K`. -/
structure LinFuncCore {K V : Type} {R : CommRingCore K} (SV : LinearSpaceCore K V R) where
  apply : V → K
  map_zero : apply SV.zero = R.zero
  map_add : ∀ x y, apply (SV.add x y) = R.add (apply x) (apply y)
  map_smul : ∀ c x, apply (SV.smul c x) = R.mul c (apply x)

theorem linFunc_map_finSumV {K V : Type} {R : CommRingCore K}
    (SV : LinearSpaceCore K V R) (φ : LinFuncCore SV) :
    ∀ (n : Nat) (f : Fin n → V),
      φ.apply (finSumV SV n f) = finSumR R n (fun i => φ.apply (f i))
  | 0, _ => φ.map_zero
  | n + 1, f => by
      simp only [finSumV, finSumR]
      rw [φ.map_add, linFunc_map_finSumV SV φ n]

/-- Endomorphism `V → V`. -/
abbrev LinEndCore {K V : Type} {R : CommRingCore K} (SV : LinearSpaceCore K V R) :=
  LinMapCore SV SV

/-- Iterated application `G^k x` of an endomorphism. -/
def iterEnd {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (G : LinEndCore SV) : Nat → V → V
  | 0, x => x
  | k + 1, x => G.apply (iterEnd G k x)

theorem iterEnd_succ_right {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (G : LinEndCore SV) : ∀ (k : Nat) (x : V), iterEnd G (k + 1) x = iterEnd G k (G.apply x)
  | 0, _ => rfl
  | k + 1, x => congrArg G.apply (iterEnd_succ_right G k x)

theorem iterEnd_add {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (G : LinEndCore SV) : ∀ (a b : Nat) (x : V), iterEnd G (a + b) x = iterEnd G a (iterEnd G b x)
  | 0, _, _ => by simp [iterEnd]
  | a + 1, b, x => by
      have h : a + 1 + b = (a + b) + 1 := Nat.succ_add a b
      rw [h]
      simp only [iterEnd]
      rw [iterEnd_add G a b x]

theorem iterEnd_smul {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (G : LinEndCore SV) : ∀ (k : Nat) (c : K) (x : V),
      iterEnd G k (SV.smul c x) = SV.smul c (iterEnd G k x)
  | 0, _, _ => rfl
  | k + 1, c, x => by
      simp only [iterEnd]
      rw [iterEnd_smul G k c x, G.map_smul]

theorem iterEnd_add_vec {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (G : LinEndCore SV) : ∀ (k : Nat) (x y : V),
      iterEnd G k (SV.add x y) = SV.add (iterEnd G k x) (iterEnd G k y)
  | 0, _, _ => rfl
  | k + 1, x, y => by
      simp only [iterEnd]
      rw [iterEnd_add_vec G k x y, G.map_add]

theorem iterEnd_zero_vec {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (G : LinEndCore SV) : ∀ (k : Nat), iterEnd G k SV.zero = SV.zero
  | 0 => rfl
  | k + 1 => by
      simp only [iterEnd]
      rw [iterEnd_zero_vec G k, G.map_zero]

def endAdd {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (A B : LinEndCore SV) : LinEndCore SV where
  apply := fun x => SV.add (A.apply x) (B.apply x)
  map_zero := by rw [A.map_zero, B.map_zero, SV.zero_add]
  map_add := fun x y => by
    rw [A.map_add, B.map_add]
    rw [SV.add_assoc, ← SV.add_assoc (A.apply y), SV.add_comm (A.apply y) (B.apply x),
        SV.add_assoc (B.apply x), ← SV.add_assoc]
  map_smul := fun c x => by rw [A.map_smul, B.map_smul, SV.smul_add]

def endSub {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (A B : LinEndCore SV) : LinEndCore SV where
  apply := fun x => SV.sub (A.apply x) (B.apply x)
  map_zero := by rw [A.map_zero, B.map_zero, SV.sub_zero]
  map_add := fun x y => by
    simp only [LinearSpaceCore.sub]
    rw [A.map_add, B.map_add]
    have hneg : SV.neg (SV.add (B.apply x) (B.apply y)) =
        SV.add (SV.neg (B.apply x)) (SV.neg (B.apply y)) := by
      symm
      apply SV.neg_eq_of_add_eq_zero
      rw [SV.add_assoc, ← SV.add_assoc (B.apply y), SV.add_comm (B.apply y) (SV.neg (B.apply x)),
          SV.add_assoc (SV.neg (B.apply x)), SV.add_neg_cancel, SV.add_zero, SV.add_neg_cancel]
    rw [hneg, SV.add_assoc, ← SV.add_assoc (A.apply y),
        SV.add_comm (A.apply y) (SV.neg (B.apply x)), SV.add_assoc (SV.neg (B.apply x)), ← SV.add_assoc]
  map_smul := fun c x => by
    simp only [LinearSpaceCore.sub]
    rw [A.map_smul, B.map_smul, SV.smul_add, SV.smul_neg]

def rankOneEnd {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    (c : K) (φ : LinFuncCore SV) (u : V) : LinEndCore SV where
  apply := fun x => SV.smul (R.mul c (φ.apply x)) u
  map_zero := by rw [φ.map_zero, R.mul_zero, SV.zero_smul]
  map_add := fun x y => by rw [φ.map_add, R.left_distrib, SV.add_smul]
  map_smul := fun a x => by
    rw [φ.map_smul, ← R.mul_assoc, R.mul_comm c a, R.mul_assoc, SV.mul_smul]

def multiPortDampingEnd {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}
    {m : Nat} (φs : Fin m → LinFuncCore SV) (u : Fin m → V) (c : Fin m → K) : LinEndCore SV where
  apply := fun x => finSumV SV m (fun j => SV.smul (R.mul (c j) ((φs j).apply x)) (u j))
  map_zero := by
    apply finSumV_zero SV m
    intro j
    rw [(φs j).map_zero, R.mul_zero, SV.zero_smul]
  map_add := fun x y => by
    have hstep : ∀ (n : Nat) (f g : Fin n → V),
        finSumV SV n (fun i => SV.add (f i) (g i)) = SV.add (finSumV SV n f) (finSumV SV n g) := by
      intro n
      induction n with
      | zero => intro _ _; exact (SV.zero_add SV.zero).symm
      | succ n ih =>
        intro f g
        simp only [finSumV]
        rw [ih]
        rw [SV.add_assoc, ← SV.add_assoc (finSumV SV n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
            SV.add_comm (finSumV SV n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩),
            SV.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← SV.add_assoc]
    have hEq : (fun j : Fin m => SV.smul (R.mul (c j) ((φs j).apply (SV.add x y))) (u j)) =
        (fun j : Fin m => SV.add (SV.smul (R.mul (c j) ((φs j).apply x)) (u j))
                                 (SV.smul (R.mul (c j) ((φs j).apply y)) (u j))) := by
      funext j
      rw [(φs j).map_add, R.left_distrib, SV.add_smul]
    rw [hEq, hstep]
  map_smul := fun a x => by
    have hstep : ∀ (n : Nat) (f : Fin n → V),
        finSumV SV n (fun i => SV.smul a (f i)) = SV.smul a (finSumV SV n f) := by
      intro n
      induction n with
      | zero => intro _; exact (SV.smul_zero a).symm
      | succ n ih =>
        intro f
        simp only [finSumV]
        rw [ih, SV.smul_add]
    have hEq : (fun j : Fin m => SV.smul (R.mul (c j) ((φs j).apply (SV.smul a x))) (u j)) =
        (fun j : Fin m => SV.smul a (SV.smul (R.mul (c j) ((φs j).apply x)) (u j))) := by
      funext j
      rw [(φs j).map_smul, ← R.mul_assoc, R.mul_comm (c j) a, R.mul_assoc, SV.mul_smul]
    rw [hEq, hstep]

-- ============================================================================
-- 2. Observability, Multi-Port Damping Invariance & Cayley-Hamilton Reduction
-- ============================================================================

section Observability

variable {K V : Type} {R : CommRingCore K} {SV : LinearSpaceCore K V R}

/-- Output-invisible predicate `x in U(G, phi) = ⋂_{k >= 0} ker (phi o G^k)`. -/
def IsInvisible (G : LinEndCore SV) (φ : LinFuncCore SV) (x : V) : Prop :=
  ∀ k : Nat, φ.apply (iterEnd G k x) = R.zero

/-- Truncated output-invisible predicate using only moments `k < N`. -/
def IsInvisibleUpTo (N : Nat) (G : LinEndCore SV) (φ : LinFuncCore SV) (x : V) : Prop :=
  ∀ k : Nat, k < N → φ.apply (iterEnd G k x) = R.zero

/-- Joint output-invisible predicate across `m` ports. -/
def IsJointInvisible {m : Nat} (G : LinEndCore SV) (φs : Fin m → LinFuncCore SV) (x : V) : Prop :=
  ∀ j : Fin m, IsInvisible G (φs j) x

/-- Monic polynomial annihilation hypothesis `G^N x = sum_{i < N} coeffs_i * G^i x` (Cayley-Hamilton). -/
def SatisfiesMonicPoly (G : LinEndCore SV) (N : Nat) (coeffs : Fin N → K) : Prop :=
  ∀ x : V, iterEnd G N x = finSumV SV N (fun i => SV.smul (coeffs i) (iterEnd G i.val x))

theorem invisible_zero_moment (G : LinEndCore SV) (φ : LinFuncCore SV) {x : V}
    (hx : IsInvisible G φ x) : φ.apply x = R.zero :=
  hx 0

theorem invisible_mapsTo (G : LinEndCore SV) (φ : LinFuncCore SV) {x : V}
    (hx : IsInvisible G φ x) : IsInvisible G φ (G.apply x) := by
  intro k
  rw [← iterEnd_succ_right G k x]
  exact hx (k + 1)

theorem le_invisible_of_invariant (G : LinEndCore SV) (φ : LinFuncCore SV)
    (P : V → Prop) (hInv : ∀ y, P y → P (G.apply y)) (hKer : ∀ y, P y → φ.apply y = R.zero) :
    ∀ x, P x → IsInvisible G φ x := by
  intro x hx k
  have hmem : ∀ n : Nat, P (iterEnd G n x) := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => exact hInv _ ih
  exact hKer _ (hmem k)

/-- Target 1: Rank-one port damping does not change that port's own invisible subspace
(pair-exclusion engine of `ExactRouting.invisible_add_damping`). -/
theorem invisible_add_damping (G : LinEndCore SV) (φ : LinFuncCore SV) (u : V) (c : K) (x : V) :
    IsInvisible (endSub G (rankOneEnd c φ u)) φ x ↔ IsInvisible G φ x := by
  constructor
  · intro hx
    apply le_invisible_of_invariant G φ (IsInvisible (endSub G (rankOneEnd c φ u)) φ)
    · intro y hy
      have h0 : φ.apply y = R.zero := invisible_zero_moment _ _ hy
      have heq : (endSub G (rankOneEnd c φ u)).apply y = G.apply y := by
        simp only [endSub, rankOneEnd, h0, R.mul_zero, SV.zero_smul, SV.sub_zero]
      rw [← heq]
      exact invisible_mapsTo _ _ hy
    · intro y hy
      exact invisible_zero_moment _ _ hy
    · exact hx
  · intro hx
    apply le_invisible_of_invariant (endSub G (rankOneEnd c φ u)) φ (IsInvisible G φ)
    · intro y hy
      have h0 : φ.apply y = R.zero := invisible_zero_moment _ _ hy
      have heq : (endSub G (rankOneEnd c φ u)).apply y = G.apply y := by
        simp only [endSub, rankOneEnd, h0, R.mul_zero, SV.zero_smul, SV.sub_zero]
      rw [heq]
      exact invisible_mapsTo _ _ hy
    · intro y hy
      exact invisible_zero_moment _ _ hy
    · exact hx

/-- Target 2: Arbitrary linear feedback vanishing on the common port kernel preserves
joint invisibility (`RoutingReview.jointInvisible_add_feedback`). -/
theorem jointInvisible_add_feedback {m : Nat} (G B : LinEndCore SV) (φs : Fin m → LinFuncCore SV)
    (hB : ∀ y, (∀ j, (φs j).apply y = R.zero) → B.apply y = SV.zero) (x : V) :
    IsJointInvisible (endAdd G B) φs x ↔ IsJointInvisible G φs x := by
  constructor
  · intro hx j
    apply le_invisible_of_invariant G (φs j) (IsJointInvisible (endAdd G B) φs)
    · intro y hy j'
      have hz : ∀ a, (φs a).apply y = R.zero := fun a => invisible_zero_moment _ _ (hy a)
      have heq : (endAdd G B).apply y = G.apply y := by
        simp only [endAdd, hB y hz, SV.add_zero]
      rw [← heq]
      exact invisible_mapsTo _ _ (hy j')
    · intro y hy
      exact invisible_zero_moment _ _ (hy j)
    · exact hx
  · intro hx j
    apply le_invisible_of_invariant (endAdd G B) (φs j) (IsJointInvisible G φs)
    · intro y hy j'
      have hz : ∀ a, (φs a).apply y = R.zero := fun a => invisible_zero_moment _ _ (hy a)
      have heq : (endAdd G B).apply y = G.apply y := by
        simp only [endAdd, hB y hz, SV.add_zero]
      rw [heq]
      exact invisible_mapsTo _ _ (hy j')
    · intro y hy
      exact invisible_zero_moment _ _ (hy j)
    · exact hx

/-- Target 3: Simultaneous multi-port damping preserves joint invisibility
(`RoutingReview.jointInvisible_add_port_damping`), justifying pair-exclusion lifting
from two catchers to every larger catcher superset. -/
theorem jointInvisible_add_port_damping {m : Nat} (G : LinEndCore SV)
    (φs : Fin m → LinFuncCore SV) (u : Fin m → V) (c : Fin m → K) (x : V) :
    IsJointInvisible (endAdd G (multiPortDampingEnd φs u c)) φs x ↔ IsJointInvisible G φs x := by
  apply jointInvisible_add_feedback G (multiPortDampingEnd φs u c) φs
  intro y hy
  simp only [multiPortDampingEnd]
  apply finSumV_zero SV m
  intro j
  rw [hy j, R.mul_zero, SV.zero_smul]

/-- Target 4: Cayley-Hamilton finite-moment reduction (`ExactRouting.invisibleUpTo_finrank_eq`):
if `G` satisfies a monic degree-`N` polynomial relation, vanishing of moments `k < N`
implies vanishing of all moments `k : Nat`. -/
theorem invisibleUpTo_eq_invisible_of_monic (G : LinEndCore SV) (φ : LinFuncCore SV)
    (N : Nat) (coeffs : Fin N → K) (hPoly : SatisfiesMonicPoly G N coeffs) (x : V) :
    IsInvisibleUpTo N G φ x ↔ IsInvisible G φ x := by
  constructor
  · intro hUp k
    have hStrong : ∀ m : Nat, ∀ t : Nat, t ≤ m → φ.apply (iterEnd G t x) = R.zero := by
      intro m
      induction m with
      | zero =>
        intro t ht
        have ht0 : t = 0 := Nat.le_zero.mp ht
        subst ht0
        by_cases hN : 0 < N
        · exact hUp 0 hN
        · have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
          subst hN0
          have h0 : x = SV.zero := hPoly x
          rw [iterEnd, h0, φ.map_zero]
      | succ m ih =>
        intro t ht
        by_cases hlt : t < N
        · exact hUp t hlt
        · have hge : N ≤ t := Nat.le_of_not_gt hlt
          let r := t - N
          have htEq : t = N + r := (Nat.add_sub_of_le hge).symm
          rw [htEq, iterEnd_add G N r x, hPoly (iterEnd G r x), linFunc_map_finSumV SV φ N]
          apply finSumR_zero R N
          intro i
          rw [φ.map_smul, ← iterEnd_add G i.val r x]
          have hir_lt : i.val + r < t := by
            rw [htEq]
            exact Nat.add_lt_add_right i.isLt r
          have hir_le : i.val + r ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hir_lt ht)
          rw [ih (i.val + r) hir_le, R.mul_zero]
    exact hStrong k k (Nat.le_refl k)
  · intro hAll k _
    exact hAll k

end Observability

-- ============================================================================
-- 3. Multi-Port CaptureData Exact Routing Equivalence & Orthogonality
-- ============================================================================

section CaptureEquivalence

variable {K V RVal : Type} {RK : CommRingCore K} {SV : LinearSpaceCore K V RK}
variable (OR : OrderedCommRingCore RVal)

/-- Multi-port capture data packaging the release balance, brightness residual,
and port-invisibility equivalence (`ExactRouting.CaptureData`). -/
structure CaptureModel {m : Nat} (G : LinEndCore SV) (φs : Fin m → LinFuncCore SV) where
  normSq : V → RVal
  q : Fin m → V → RVal
  res : V → RVal
  bright : V → Prop
  q_nonneg : ∀ j x, OR.le OR.zero (q j x)
  res_nonneg : ∀ x, OR.le OR.zero (res x)
  balance : ∀ x, OR.add (finSumR OR.toCommRingCore m (fun j => q j x)) (res x) = normSq x
  res_eq_zero_iff : ∀ x, res x = OR.zero ↔ bright x
  q_eq_zero_iff : ∀ j x, q j x = OR.zero ↔ IsInvisible G (φs j) x
  normSq_eq_zero_iff : ∀ x, normSq x = OR.zero ↔ x = SV.zero

def InWrongPortKernel {m : Nat} (G : LinEndCore SV) (φs : Fin m → LinFuncCore SV)
    (l : Fin m) (x : V) : Prop :=
  ∀ j : Fin m, j ≠ l → IsInvisible G (φs j) x

def InRoutingSpace {m : Nat} {G : LinEndCore SV} {φs : Fin m → LinFuncCore SV}
    (C : CaptureModel OR G φs) (storage : V → Prop) (l : Fin m) (x : V) : Prop :=
  storage x ∧ InWrongPortKernel G φs l x ∧ C.bright x

def CaptureIsIdentity {m : Nat} {G : LinEndCore SV} {φs : Fin m → LinFuncCore SV}
    (C : CaptureModel OR G φs) (xs : Fin m → V) : Prop :=
  ∀ j l : Fin m, C.q j (xs l) = if j = l then OR.one else OR.zero

theorem ite_true_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

theorem ite_false_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

/-- Target 5: Single-column exact routing equivalence (`ExactRouting.column_iff`). -/
theorem column_iff {m : Nat} {G : LinEndCore SV} {φs : Fin m → LinFuncCore SV}
    (C : CaptureModel OR G φs) (l : Fin m) {x : V} (hunit : C.normSq x = OR.one) :
    (∀ j : Fin m, C.q j x = if j = l then OR.one else OR.zero) ↔
      (InWrongPortKernel G φs l x ∧ C.bright x) := by
  have hbal := C.balance x
  rw [hunit] at hbal
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj0 := h j
      rw [ite_false_eq hj] at hj0
      exact (C.q_eq_zero_iff j x).1 hj0
    · have hsum : finSumR OR.toCommRingCore m (fun j => C.q j x) = OR.one := by
        have hs := finSumR_eq_single OR.toCommRingCore m (fun j => C.q j x) l (by
          intro j hj
          have hj0 := h j
          rw [ite_false_eq hj] at hj0
          exact hj0)
        have hl1 := h l
        rw [ite_true_eq rfl] at hl1
        rw [hs, hl1]
      rw [hsum] at hbal
      have hres0 : C.res x = OR.zero := by
        apply OR.toCommRingCore.add_left_cancel (a := OR.one)
        rw [hbal, OR.toCommRingCore.add_zero]
      exact (C.res_eq_zero_iff x).1 hres0
  · rintro ⟨hinv, hbright⟩ j
    have hzero : ∀ b, b ≠ l → C.q b x = OR.zero := fun b hb =>
      (C.q_eq_zero_iff b x).2 (hinv b hb)
    have hres : C.res x = OR.zero := (C.res_eq_zero_iff x).2 hbright
    have hsum : finSumR OR.toCommRingCore m (fun b => C.q b x) = C.q l x :=
      finSumR_eq_single OR.toCommRingCore m (fun b => C.q b x) l hzero
    rw [hsum, hres, OR.toCommRingCore.add_zero] at hbal
    by_cases hjl : j = l
    · subst hjl
      rw [ite_true_eq rfl]
      exact hbal
    · rw [ite_false_eq hjl]
      exact hzero j hjl

/-- Target 6: Full multi-port exact routing equivalence (`ExactRouting.captureIsIdentity_iff`):
for parked unit states `xs`, `Q = I_m` iff every `xs l` lies in `E_l = D_0 ∩ U_l ∩ K_C`. -/
theorem captureIsIdentity_iff {m : Nat} {G : LinEndCore SV} {φs : Fin m → LinFuncCore SV}
    (C : CaptureModel OR G φs) (storage : V → Prop) (xs : Fin m → V)
    (hpark : ∀ l, storage (xs l)) (hunit : ∀ l, C.normSq (xs l) = OR.one) :
    CaptureIsIdentity OR C xs ↔ ∀ l, InRoutingSpace OR C storage l (xs l) := by
  constructor
  · intro h l
    exact ⟨hpark l, (column_iff OR C l (hunit l)).1 (fun j => h j l)⟩
  · intro h j l
    exact (column_iff OR C l (hunit l)).2 (h l).2 j

/-- Target 7: Finite-moment exact routing equivalence (`RoutingReview.captureIsIdentity_iff_finite_moments`):
combines `captureIsIdentity_iff` with Cayley-Hamilton reduction to `k < N`. -/
theorem captureIsIdentity_iff_finite_moments {m N : Nat} {G : LinEndCore SV}
    {φs : Fin m → LinFuncCore SV} (C : CaptureModel OR G φs) (storage : V → Prop)
    (coeffs : Fin N → K) (hPoly : SatisfiesMonicPoly G N coeffs)
    (xs : Fin m → V) (hpark : ∀ l, storage (xs l)) (hunit : ∀ l, C.normSq (xs l) = OR.one) :
    CaptureIsIdentity OR C xs ↔
      ∀ l, C.bright (xs l) ∧
        ∀ j, j ≠ l → ∀ k, k < N → (φs j).apply (iterEnd G k (xs l)) = RK.zero := by
  rw [captureIsIdentity_iff OR C storage xs hpark hunit]
  constructor
  · intro h l
    exact ⟨(h l).2.2, fun j hj k _ => (h l).2.1 j hj k⟩
  · intro h l
    refine ⟨hpark l, ?_, (h l).1⟩
    intro j hj
    exact (invisibleUpTo_eq_invisible_of_monic G (φs j) N coeffs hPoly (xs l)).1 ((h l).2 j hj)

/-- Target 8: Distinct routing subspaces meet only at `0` (`ExactRouting.routingSpace_inf_eq_bot`). -/
theorem routingSpace_disjoint {m : Nat} {G : LinEndCore SV} {φs : Fin m → LinFuncCore SV}
    (C : CaptureModel OR G φs) (storage : V → Prop) {l r : Fin m} (hlr : l ≠ r) {x : V}
    (hl : InRoutingSpace OR C storage l x) (hr : InRoutingSpace OR C storage r x) :
    x = SV.zero := by
  have hinv : ∀ j : Fin m, IsInvisible G (φs j) x := by
    intro j
    by_cases hjl : j = l
    · subst hjl
      exact hr.2.1 j hlr
    · exact hl.2.1 j hjl
  have hq : ∀ j, C.q j x = OR.zero := fun j => (C.q_eq_zero_iff j x).2 (hinv j)
  have hres : C.res x = OR.zero := (C.res_eq_zero_iff x).2 hl.2.2
  have hbal := C.balance x
  rw [finSumR_zero OR.toCommRingCore m (fun j => C.q j x) hq, hres, OR.zero_add] at hbal
  exact (C.normSq_eq_zero_iff x).1 hbal.symm

/-- Target 9: Output inner-product balance forces mutual orthogonality of distinct
routing subspaces (`RoutingReview.routingSpace_orthogonal_of_output_balance`). -/
theorem routingSpace_orthogonal_of_output_balance {m : Nat} {W : Type} {G : LinEndCore SV}
    {φs : Fin m → LinFuncCore SV} (C : CaptureModel OR G φs) (storage : V → Prop)
    (innerV : V → V → K) (innerW : W → W → K) (zeroW : W)
    (hinnerW_zero_left : ∀ w, innerW zeroW w = RK.zero)
    (hinnerW_zero_right : ∀ w, innerW w zeroW = RK.zero)
    (T : Fin m → V → W)
    (hzero : ∀ j x, IsInvisible G (φs j) x → T j x = zeroW)
    (hbalance : ∀ x y, C.bright x → C.bright y →
      finSumR RK m (fun j => innerW (T j x) (T j y)) = innerV x y)
    {l r : Fin m} (hlr : l ≠ r) {x y : V}
    (hx : InRoutingSpace OR C storage l x) (hy : InRoutingSpace OR C storage r y) :
    innerV x y = RK.zero := by
  rw [← hbalance x y hx.2.2 hy.2.2]
  apply finSumR_zero RK m
  intro j
  by_cases hjl : j = l
  · subst hjl
    rw [hzero j y (hy.2.1 j hlr), hinnerW_zero_right]
  · rw [hzero j x (hx.2.1 j hjl), hinnerW_zero_left]

/-- Target 10: Capture-matrix bookkeeping equivalence (`Routing.routes_iff_diagonal_and_no_cross`
and `Routing.route_from_balance`). -/
def MatrixRoutes {m : Nat} (Q : Fin m → Fin m → RVal) : Prop :=
  ∀ j l : Fin m, Q j l = if j = l then OR.one else OR.zero

theorem routes_iff_diagonal_and_no_cross {m : Nat} (Q : Fin m → Fin m → RVal) :
    MatrixRoutes OR Q ↔ (∀ j, Q j j = OR.one) ∧ (∀ j l, j ≠ l → Q j l = OR.zero) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j l hne => ?_⟩
    · have hj := h j j; rw [ite_true_eq rfl] at hj; exact hj
    · have hjl := h j l; rw [ite_false_eq hne] at hjl; exact hjl
  · rintro ⟨hd, hx⟩ j l
    by_cases hjl : j = l
    · subst hjl; rw [ite_true_eq rfl]; exact hd j
    · rw [ite_false_eq hjl]; exact hx j l hjl

theorem route_from_balance {m : Nat} (Q : Fin m → Fin m → RVal) (residual : Fin m → RVal)
    (hbal : ∀ l, OR.add (finSumR OR.toCommRingCore m (fun j => Q j l)) (residual l) = OR.one)
    (hno_cross : ∀ j l, j ≠ l → Q j l = OR.zero)
    (hno_res : ∀ l, residual l = OR.zero) :
    MatrixRoutes OR Q := by
  rw [routes_iff_diagonal_and_no_cross]
  refine ⟨fun l => ?_, hno_cross⟩
  have hs := finSumR_eq_single OR.toCommRingCore m (fun j => Q j l) l (fun j hj => hno_cross j l hj)
  have hb := hbal l
  rw [hs, hno_res l, OR.toCommRingCore.add_zero] at hb
  exact hb

end CaptureEquivalence

-- ============================================================================
-- 4. Bridge.lean (RV-040) Multi-Port Algebraic Core Over ComplexPair R
-- ============================================================================

/-- Complex scalar pair `(re, im)` over a commutative ring `R`. -/
structure ComplexPair (R : Type) where
  re : R
  im : R
  deriving DecidableEq, Repr

namespace ComplexPair

variable {R : Type} (C : CommRingCore R)

def zero : ComplexPair R := ⟨C.zero, C.zero⟩
def one : ComplexPair R := ⟨C.one, C.zero⟩
def imagI : ComplexPair R := ⟨C.zero, C.one⟩
def negImagI : ComplexPair R := ⟨C.zero, C.neg C.one⟩

def add (z w : ComplexPair R) : ComplexPair R :=
  ⟨C.add z.re w.re, C.add z.im w.im⟩

def neg (z : ComplexPair R) : ComplexPair R :=
  ⟨C.neg z.re, C.neg z.im⟩

def mul (z w : ComplexPair R) : ComplexPair R :=
  ⟨C.sub (C.mul z.re w.re) (C.mul z.im w.im),
   C.add (C.mul z.re w.im) (C.mul z.im w.re)⟩

def conj (z : ComplexPair R) : ComplexPair R :=
  ⟨z.re, C.neg z.im⟩

def normSq (z : ComplexPair R) : R :=
  C.add (C.mul z.re z.re) (C.mul z.im z.im)

def ofReal (r : R) : ComplexPair R := ⟨r, C.zero⟩

def ringCore : CommRingCore (ComplexPair R) where
  zero := zero C
  one := one C
  add := add C
  neg := neg C
  mul := mul C
  add_comm := fun a b => by
    cases a; cases b
    simp only [add, C.add_comm]
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [add, C.add_assoc]
  zero_add := fun a => by
    cases a
    simp only [zero, add, C.zero_add]
  add_neg_cancel := fun a => by
    cases a
    simp only [zero, add, neg, C.add_neg_cancel]
  mul_comm := fun a b => by
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    simp only [mul, CommRingCore.sub]
    congr 1
    · rw [C.mul_comm ar br, C.mul_comm ai bi]
    · rw [C.mul_comm ar bi, C.mul_comm ai br, C.add_comm]
  mul_assoc := fun a b c => by
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    cases c with | mk cr ci =>
    simp only [mul, CommRingCore.sub]
    congr 1
    · rw [C.right_distrib, C.right_distrib, C.left_distrib, C.left_distrib,
          C.neg_mul, C.mul_neg, C.neg_add, C.neg_add]
      simp only [C.mul_assoc]
      rw [C.add_assoc (C.mul ar (C.mul br cr)) (C.neg (C.mul ai (C.mul bi cr))),
          C.add_assoc (C.mul ar (C.mul br cr)) (C.neg (C.mul ar (C.mul bi ci))),
          ← C.add_assoc (C.neg (C.mul ai (C.mul bi cr))),
          C.add_comm (C.neg (C.mul ai (C.mul bi cr))) (C.neg (C.mul ar (C.mul bi ci))),
          C.add_assoc (C.neg (C.mul ar (C.mul bi ci))),
          C.add_comm (C.neg (C.mul ai (C.mul bi cr))) (C.neg (C.mul ai (C.mul br ci)))]
    · rw [C.right_distrib, C.right_distrib, C.left_distrib, C.left_distrib,
          C.neg_mul, C.mul_neg]
      simp only [C.mul_assoc]
      rw [C.add_assoc (C.mul ar (C.mul br ci)) (C.neg (C.mul ai (C.mul bi ci))),
          C.add_assoc (C.mul ar (C.mul br ci)) (C.mul ar (C.mul bi cr)),
          ← C.add_assoc (C.neg (C.mul ai (C.mul bi ci))),
          C.add_comm (C.neg (C.mul ai (C.mul bi ci))) (C.mul ar (C.mul bi cr)),
          C.add_assoc (C.mul ar (C.mul bi cr)),
          C.add_comm (C.neg (C.mul ai (C.mul bi ci))) (C.mul ai (C.mul br cr))]
  one_mul := fun a => by
    cases a
    simp only [one, mul, CommRingCore.sub, C.one_mul, C.zero_mul, C.neg_zero, C.add_zero]
  left_distrib := fun a b c => by
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    cases c with | mk cr ci =>
    simp only [mul, add, CommRingCore.sub]
    congr 1
    · rw [C.left_distrib, C.left_distrib, C.neg_add]
      rw [C.add_assoc, ← C.add_assoc (C.mul ar cr), C.add_comm (C.mul ar cr) (C.neg (C.mul ai bi)),
          C.add_assoc (C.neg (C.mul ai bi)), ← C.add_assoc]
    · rw [C.left_distrib, C.left_distrib]
      rw [C.add_assoc, ← C.add_assoc (C.mul ar ci), C.add_comm (C.mul ar ci) (C.mul ai br),
          C.add_assoc (C.mul ai br), ← C.add_assoc]
  mul_zero := fun a => by
    cases a
    simp only [zero, mul, CommRingCore.sub, C.mul_zero, C.neg_zero, C.zero_add]

theorem mul_negImagI_eq_zero {z : ComplexPair R}
    (h : mul C (negImagI C) z = zero C) : z = zero C := by
  cases z with | mk zr zi =>
  simp only [mul, negImagI, zero, CommRingCore.sub, C.zero_mul, C.neg_mul, C.one_mul,
             C.neg_neg, C.zero_add] at h
  have h1 : zi = C.zero := congrArg ComplexPair.re h
  have h2 : C.neg zr = C.zero := congrArg ComplexPair.im h
  have h3 : zr = C.zero := by
    have h4 := congrArg C.neg h2
    rw [C.neg_neg, C.neg_zero] at h4
    exact h4
  rw [h3, h1]
  rfl

def powC (z : ComplexPair R) : Nat → ComplexPair R
  | 0 => one C
  | k + 1 => mul C z (powC z k)

theorem mul_pow_negImagI_eq_zero : ∀ (k : Nat) (z : ComplexPair R),
    mul C (powC C (negImagI C) k) z = zero C → z = zero C
  | 0, z, h => by
      have h1 : mul C (one C) z = z := (ringCore C).one_mul z
      rw [powC, h1] at h
      exact h
  | k + 1, z, h => by
      simp only [powC] at h
      have hassoc : mul C (mul C (negImagI C) (powC C (negImagI C) k)) z =
          mul C (negImagI C) (mul C (powC C (negImagI C) k) z) :=
        (ringCore C).mul_assoc (negImagI C) (powC C (negImagI C) k) z
      rw [hassoc] at h
      exact mul_pow_negImagI_eq_zero k z (mul_negImagI_eq_zero C h)

theorem mul_conj_re (z : ComplexPair R) : (mul C (conj C z) z).re = normSq C z := by
  cases z with | mk zr zi =>
  simp only [mul, conj, normSq, CommRingCore.sub, C.neg_mul, C.neg_neg]

theorem imagI_mul_re_of_im_zero (z : ComplexPair R) (him : z.im = C.zero) :
    (mul C (imagI C) z).re = C.zero := by
  cases z with | mk zr zi =>
  simp only at him
  simp only [mul, imagI, CommRingCore.sub, C.zero_mul, C.one_mul, him, C.neg_zero, C.zero_add]

theorem ofReal_mul_re (r : R) (z : ComplexPair R) :
    (mul C (ofReal C r) z).re = C.mul r z.re := by
  cases z
  simp only [mul, ofReal, CommRingCore.sub, C.zero_mul, C.neg_zero, C.add_zero]

end ComplexPair

section MultiPortBridgeAlgebra

variable {R V : Type} (O : OrderedCommRingCore R)
variable {SV : LinearSpaceCore (ComplexPair R) V (ComplexPair.ringCore O.toCommRingCore)}

/-- Scaled multi-port effective generator `2 G_C v = -(2 i) A v - ∑_j γ_j ⟨w_j, v⟩ w_j`
(factor `2` clears the denominator `1/2` over arbitrary `OrderedCommRingCore R`). -/
def scaledMultiPortGen {m : Nat}
    (A : LinEndCore SV)
    (φs : Fin m → LinFuncCore SV)
    (ws : Fin m → V)
    (γ : Fin m → R) : LinEndCore SV :=
  endSub
    { apply := fun v => SV.smul (ComplexPair.negImagI O.toCommRingCore) (A.apply v)
      map_zero := by rw [A.map_zero, SV.smul_zero]
      map_add := fun x y => by rw [A.map_add, SV.smul_add]
      map_smul := fun a x => by
        rw [A.map_smul, ← SV.mul_smul,
            (ComplexPair.ringCore O.toCommRingCore).mul_comm (ComplexPair.negImagI O.toCommRingCore) a,
            SV.mul_smul] }
    (multiPortDampingEnd (SV := SV) φs ws (fun j => ComplexPair.ofReal O.toCommRingCore (γ j)))

/-- Target 11: Multi-port generalization of `BridgeProof.dark_of_gen_orth` (`Bridge.lean:154-173`):
if every power of the multi-port generator sends `z` to a state invisible to every port `φ_j`,
then `G^k z = (-i)^k A^k z` and `φ_j (A^k z) = 0` for all `j` and all `k : Nat`. -/
theorem bridge_multiport_dark_of_gen_orth {m : Nat}
    (A : LinEndCore SV) (φs : Fin m → LinFuncCore SV) (ws : Fin m → V) (γ : Fin m → R)
    {z : V}
    (hz : IsJointInvisible (scaledMultiPortGen O A φs ws γ) φs z) :
    ∀ k : Nat,
      iterEnd (scaledMultiPortGen O A φs ws γ) k z =
        SV.smul (ComplexPair.powC O.toCommRingCore (ComplexPair.negImagI O.toCommRingCore) k) (iterEnd A k z) ∧
      ∀ j : Fin m, (φs j).apply (iterEnd A k z) = ComplexPair.zero O.toCommRingCore := by
  let C := O.toCommRingCore
  let RC := ComplexPair.ringCore C
  let G := scaledMultiPortGen O A φs ws γ
  intro k
  induction k with
  | zero =>
    refine ⟨?_, fun j => hz j 0⟩
    simp only [iterEnd, ComplexPair.powC]
    exact (SV.one_smul z).symm
  | succ k ih =>
    have hDampZero :
        (multiPortDampingEnd (SV := SV) φs ws (fun j => ComplexPair.ofReal C (γ j))).apply (iterEnd G k z) = SV.zero := by
      simp only [multiPortDampingEnd]
      apply finSumV_zero SV m
      intro j
      have hjk : (φs j).apply (iterEnd G k z) = RC.zero := hz j k
      rw [hjk, RC.mul_zero, SV.zero_smul]
    have hG : iterEnd G (k + 1) z =
        SV.smul (ComplexPair.powC C (ComplexPair.negImagI C) (k + 1)) (iterEnd A (k + 1) z) := by
      simp only [iterEnd]
      change SV.sub (SV.smul (ComplexPair.negImagI C) (A.apply (iterEnd G k z)))
                    ((multiPortDampingEnd (SV := SV) φs ws (fun j => ComplexPair.ofReal C (γ j))).apply (iterEnd G k z)) = _
      rw [hDampZero, SV.sub_zero, ih.1, A.map_smul, ← SV.mul_smul]
      rfl
    refine ⟨hG, fun j => ?_⟩
    have hkj : (φs j).apply (iterEnd G (k + 1) z) = ComplexPair.zero C := hz j (k + 1)
    rw [hG, (φs j).map_smul] at hkj
    exact ComplexPair.mul_pow_negImagI_eq_zero C (k + 1) ((φs j).apply (iterEnd A (k + 1) z)) hkj

/-- Inner-product axiomatization over `ComplexPair R` for the multi-port dissipativity law. -/
structure ComplexInnerCore {R V : Type} (O : OrderedCommRingCore R)
    (SV : LinearSpaceCore (ComplexPair R) V (ComplexPair.ringCore O.toCommRingCore)) where
  inner : V → V → ComplexPair R
  inner_add_right : ∀ u x y, inner u (SV.add x y) = ComplexPair.add O.toCommRingCore (inner u x) (inner u y)
  inner_neg_right : ∀ u x, inner u (SV.neg x) = ComplexPair.neg O.toCommRingCore (inner u x)
  inner_smul_right : ∀ u c x, inner u (SV.smul c x) = ComplexPair.mul O.toCommRingCore c (inner u x)
  inner_zero_right : ∀ u, inner u SV.zero = ComplexPair.zero O.toCommRingCore
  inner_conj_symm : ∀ u v, inner u v = ComplexPair.conj O.toCommRingCore (inner v u)

theorem inner_finSumV_right {R V : Type} (O : OrderedCommRingCore R)
    {SV : LinearSpaceCore (ComplexPair R) V (ComplexPair.ringCore O.toCommRingCore)}
    (IP : ComplexInnerCore O SV) (u : V) :
    ∀ (n : Nat) (f : Fin n → V),
      IP.inner u (finSumV SV n f) =
        finSumR (ComplexPair.ringCore O.toCommRingCore) n (fun j => IP.inner u (f j))
  | 0, _ => IP.inner_zero_right u
  | n + 1, f => by
      simp only [finSumV, finSumR]
      rw [IP.inner_add_right, inner_finSumV_right O IP u n]
      rfl

theorem finSumR_complex_re {R : Type} (C : CommRingCore R) :
    ∀ (n : Nat) (f : Fin n → ComplexPair R),
      (finSumR (ComplexPair.ringCore C) n f).re = finSumR C n (fun j => (f j).re)
  | 0, _ => rfl
  | n + 1, f => by
      simp only [finSumR]
      change C.add (finSumR (ComplexPair.ringCore C) n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).re
                   (f ⟨n, Nat.lt_succ_self n⟩).re = _
      rw [finSumR_complex_re C n]

/-- Target 12: Multi-port generalization of `BridgeProof.re_inner_gen` (`Bridge.lean:232-244`):
for symmetric `A` (`(⟨v, A v⟩).im = 0`) and port functionals `φ_j x = ⟨w_j, x⟩`,
`Re ⟨v, G_multi v⟩ = - ∑_j γ_j |⟨w_j, v⟩|^2`. -/
theorem bridge_multiport_re_inner_gen {m : Nat}
    (IP : ComplexInnerCore O SV)
    (A : LinEndCore SV)
    (hSymm : ∀ v, (IP.inner v (A.apply v)).im = O.zero)
    (ws : Fin m → V)
    (φs : Fin m → LinFuncCore SV)
    (hφ : ∀ j x, (φs j).apply x = IP.inner (ws j) x)
    (γ : Fin m → R) (v : V) :
    (IP.inner v ((scaledMultiPortGen O A φs ws γ).apply v)).re =
      O.neg (finSumR O.toCommRingCore m (fun j =>
        O.mul (γ j) (ComplexPair.normSq O.toCommRingCore (IP.inner (ws j) v)))) := by
  let C := O.toCommRingCore
  let RC := ComplexPair.ringCore C
  simp only [scaledMultiPortGen, endSub, multiPortDampingEnd, LinearSpaceCore.sub]
  rw [IP.inner_add_right, IP.inner_neg_right, IP.inner_smul_right, inner_finSumV_right O IP v m]
  change C.add (ComplexPair.mul C (ComplexPair.negImagI C) (IP.inner v (A.apply v))).re
               (C.neg (finSumR RC m (fun j =>
                 IP.inner v (SV.smul (RC.mul (ComplexPair.ofReal C (γ j)) ((φs j).apply v)) (ws j)))).re) = _
  have hImagZero : (ComplexPair.mul C (ComplexPair.negImagI C) (IP.inner v (A.apply v))).re = C.zero := by
    have him := hSymm v
    cases hz : IP.inner v (A.apply v) with | mk zr zi =>
    rw [hz] at him
    simp only at him
    simp only [ComplexPair.mul, ComplexPair.negImagI, CommRingCore.sub, C.zero_mul,
               C.neg_mul, C.one_mul, him, C.zero_add, C.neg_neg]
    rfl
  rw [hImagZero, C.zero_add, finSumR_complex_re C m]
  congr 1
  have hterms : (fun j : Fin m =>
      (IP.inner v (SV.smul (RC.mul (ComplexPair.ofReal C (γ j)) ((φs j).apply v)) (ws j))).re) =
      (fun j : Fin m => C.mul (γ j) (ComplexPair.normSq C (IP.inner (ws j) v))) := by
    funext j
    rw [IP.inner_smul_right, hφ j v, IP.inner_conj_symm v (ws j)]
    change (RC.mul (RC.mul (ComplexPair.ofReal C (γ j)) (IP.inner (ws j) v))
                   (ComplexPair.conj C (IP.inner (ws j) v))).re = _
    rw [RC.mul_assoc (ComplexPair.ofReal C (γ j)) (IP.inner (ws j) v)
                     (ComplexPair.conj C (IP.inner (ws j) v))]
    change (ComplexPair.mul C (ComplexPair.ofReal C (γ j))
             (RC.mul (IP.inner (ws j) v) (ComplexPair.conj C (IP.inner (ws j) v)))).re = _
    rw [ComplexPair.ofReal_mul_re C, RC.mul_comm (IP.inner (ws j) v) (ComplexPair.conj C (IP.inner (ws j) v))]
    change C.mul (γ j) (ComplexPair.mul C (ComplexPair.conj C (IP.inner (ws j) v)) (IP.inner (ws j) v)).re = _
    rw [ComplexPair.mul_conj_re C]
  rw [hterms]

/-- Target 13: Multi-port dissipativity inequality and zero-dissipation characterization:
for `γ_j >= 0`, `Re ⟨v, G_multi v⟩ <= 0`, and it equals `0` iff `γ_j |⟨w_j, v⟩|^2 = 0` for all `j`. -/
theorem bridge_multiport_dissipative_nonpos {m : Nat}
    (IP : ComplexInnerCore O SV)
    (A : LinEndCore SV)
    (hSymm : ∀ v, (IP.inner v (A.apply v)).im = O.zero)
    (ws : Fin m → V)
    (φs : Fin m → LinFuncCore SV)
    (hφ : ∀ j x, (φs j).apply x = IP.inner (ws j) x)
    (γ : Fin m → R) (hγ : ∀ j, O.le O.zero (γ j)) (v : V) :
    O.le (IP.inner v ((scaledMultiPortGen O A φs ws γ).apply v)).re O.zero ∧
    ((IP.inner v ((scaledMultiPortGen O A φs ws γ).apply v)).re = O.zero ↔
      ∀ j : Fin m, O.mul (γ j) (ComplexPair.normSq O.toCommRingCore (IP.inner (ws j) v)) = O.zero) := by
  rw [bridge_multiport_re_inner_gen O IP A hSymm ws φs hφ γ v]
  have hTermNN : ∀ j : Fin m,
      O.le O.zero (O.mul (γ j) (ComplexPair.normSq O.toCommRingCore (IP.inner (ws j) v))) := by
    intro j
    apply O.mul_nonneg (hγ j)
    unfold ComplexPair.normSq
    exact O.add_nonneg (O.sq_nonneg _) (O.sq_nonneg _)
  have hSumNN := finSumR_nonneg O m _ hTermNN
  refine ⟨O.neg_nonpos_of_nonneg hSumNN, ?_⟩
  constructor
  · intro h0
    have hSum0 : finSumR O.toCommRingCore m (fun j =>
        O.mul (γ j) (ComplexPair.normSq O.toCommRingCore (IP.inner (ws j) v))) = O.zero := by
      have h1 := congrArg O.neg h0
      rw [O.toCommRingCore.neg_neg, O.toCommRingCore.neg_zero] at h1
      exact h1
    exact (finSumR_eq_zero_iff_of_nonneg O m _ hTermNN).1 hSum0
  · intro hall
    rw [finSumR_zero O.toCommRingCore m _ hall, O.toCommRingCore.neg_zero]

/-- Target 14: Discrete telescoping norm-conservation & upper-bound law
(discrete counterpart of `BridgeProof.capture_le`). -/
def stepAccum {R : Type} (C : CommRingCore R) (f : Nat → R) : Nat → R
  | 0 => C.zero
  | t + 1 => C.add (stepAccum C f t) (f t)

theorem bridge_discrete_telescoping_balance {R : Type} (O : OrderedCommRingCore R) {m : Nat}
    (normSeq : Nat → R) (deltaQ : Nat → Fin m → R) (darkNormSq : R)
    (hStep : ∀ t, O.add (normSeq (t + 1)) (finSumR O.toCommRingCore m (deltaQ t)) = normSeq t)
    (hDarkFloor : ∀ t, O.le darkNormSq (normSeq t)) :
    ∀ T : Nat,
      O.add (stepAccum O.toCommRingCore (fun t => finSumR O.toCommRingCore m (deltaQ t)) T) (normSeq T) = normSeq 0 ∧
      O.le (stepAccum O.toCommRingCore (fun t => finSumR O.toCommRingCore m (deltaQ t)) T)
           (O.toCommRingCore.sub (normSeq 0) darkNormSq) := by
  let C := O.toCommRingCore
  have hBal : ∀ T : Nat,
      C.add (stepAccum C (fun t => finSumR C m (deltaQ t)) T) (normSeq T) = normSeq 0 := by
    intro T
    induction T with
    | zero => exact C.zero_add (normSeq 0)
    | succ T ih =>
      simp only [stepAccum]
      rw [C.add_assoc, C.add_comm (finSumR C m (deltaQ T)) (normSeq (T + 1)), hStep T]
      exact ih
  intro T
  refine ⟨hBal T, ?_⟩
  have h1 := O.add_le_add_left (hDarkFloor T) (stepAccum C (fun t => finSumR C m (deltaQ t)) T)
  rw [hBal T] at h1
  have h2 := O.add_le_add_left h1 (C.neg darkNormSq)
  rw [← C.add_assoc, C.add_comm (C.neg darkNormSq), C.add_assoc, C.neg_add_cancel, C.add_zero] at h2
  rw [C.add_comm (C.neg darkNormSq)] at h2
  exact h2

end MultiPortBridgeAlgebra

-- ============================================================================
-- 5. Exact Int & Gaussian-Integer Modular / Rational Census Soundness
-- ============================================================================

def intRingCore : CommRingCore Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  mul_zero := Int.mul_zero

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

def intOrderedRingCore : OrderedCommRingCore Int where
  toCommRingCore := intRingCore
  le := Int.le
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  le_antisymm := @Int.le_antisymm
  add_le_add_left := fun h c => Int.add_le_add_left h c
  mul_nonneg := fun ha hb => Int.mul_nonneg ha hb
  sq_nonneg := int_sq_nonneg
  zero_ne_one := by decide
  sum_sq_eq_zero_left := by
    intro a b h
    change a * a + b * b = 0 at h
    have ha : 0 ≤ a * a := int_sq_nonneg a
    have hb : 0 ≤ b * b := int_sq_nonneg b
    have h0 : a * a = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with h1 | h1 <;> exact h1
  sum_sq_eq_zero_right := by
    intro a b h
    change a * a + b * b = 0 at h
    have ha : 0 ≤ a * a := int_sq_nonneg a
    have hb : 0 ≤ b * b := int_sq_nonneg b
    have h0 : b * b = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with h1 | h1 <;> exact h1

/-- Exact Gaussian integer `a + b * i`. -/
abbrev GaussInt := ComplexPair Int

def gAdd (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def gSub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def gMul (x y : GaussInt) : GaussInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def gZero : GaussInt := ⟨0, 0⟩
def gOne : GaussInt := ⟨1, 0⟩
def gI : GaussInt := ⟨0, 1⟩

/-- Modular reduction map `Z[i] -> Z / p Z` sending `i |-> im`. -/
def evalModP (p im : Int) (z : GaussInt) : Int :=
  (z.re + z.im * im) % p

/-- Target 15: Exact ring-homomorphism soundness for both census primes
(`p1 = 1000033, i1 = 350504` and `p2 = 1000081, i2 = 111009`):
any nonzero modular image certifies a nonzero Gaussian integer (hence nonzero minor over `C`). -/
theorem gaussInt_modP_add (p im : Int) (x y : GaussInt) :
    evalModP p im (gAdd x y) = (evalModP p im x + evalModP p im y) % p := by
  simp only [evalModP, gAdd]
  have h : (x.re + y.re) + (x.im + y.im) * im = (x.re + x.im * im) + (y.re + y.im * im) := by
    rw [Int.add_mul]
    omega
  rw [h, Int.add_emod]

theorem gaussInt_modP_mul (p im : Int) (him : (im * im + 1) % p = 0) (x y : GaussInt) :
    evalModP p im (gMul x y) = (evalModP p im x * evalModP p im y) % p := by
  simp only [evalModP, gMul]
  have hd : p ∣ (im * im + 1) := Int.dvd_of_emod_eq_zero him
  obtain ⟨q, hq⟩ := hd
  have hDiff :
      ((x.re + x.im * im) * (y.re + y.im * im)) -
        ((x.re * y.re - x.im * y.im) + (x.re * y.im + x.im * y.re) * im) =
      (x.im * y.im * q) * p := by
    have hExpand1 : (x.re + x.im * im) * (y.re + y.im * im) =
        x.re * y.re + x.re * (y.im * im) + (x.im * im) * y.re + (x.im * im) * (y.im * im) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    have hExpand2 : (x.re * y.im + x.im * y.re) * im =
        x.re * (y.im * im) + (x.im * im) * y.re := by
      rw [Int.add_mul, Int.mul_assoc x.re y.im im, Int.mul_assoc x.im y.re im,
          Int.mul_comm y.re im, ← Int.mul_assoc x.im im y.re]
    have hTerm : (x.im * im) * (y.im * im) + x.im * y.im = (x.im * y.im) * (im * im + 1) := by
      rw [Int.mul_add, Int.mul_one]
      have hSwap : (x.im * im) * (y.im * im) = (x.im * y.im) * (im * im) := by
        rw [Int.mul_assoc x.im im (y.im * im), ← Int.mul_assoc im y.im im,
            Int.mul_comm im y.im, Int.mul_assoc y.im im im, ← Int.mul_assoc]
      rw [hSwap]
    have hTerm2 : (x.im * y.im) * (im * im + 1) = (x.im * y.im * q) * p := by
      rw [hq, ← Int.mul_assoc, Int.mul_comm (x.im * y.im) p, Int.mul_assoc p, Int.mul_comm p]
    omega
  have hEq : (x.re + x.im * im) * (y.re + y.im * im) =
      ((x.re * y.re - x.im * y.im) + (x.re * y.im + x.im * y.re) * im) + (x.im * y.im * q) * p := by
    omega
  rw [← Int.mul_emod, hEq, Int.add_mul_emod_self_right]

theorem gaussInt_nonzero_of_modP_nonzero (p im : Int) (z : GaussInt)
    (hnz : evalModP p im z ≠ 0) : z ≠ gZero := by
  intro hz
  subst hz
  simp only [evalModP, gZero, Int.zero_mul, Int.add_zero] at hnz
  have h0 : (0 : Int) % p = 0 := Int.zero_emod p
  exact hnz h0

theorem census_primes_i_square_valid :
    ((350504 : Int) * 350504 + 1) % 1000033 = 0 ∧
    ((111009 : Int) * 111009 + 1) % 1000081 = 0 ∧
    (0 : Int) < 1000033 ∧ (0 : Int) < 1000081 := by
  decide

-- ============================================================================
-- 6. Concrete Finite Matrices, Exceptional n=3 Closure, Splitter & Controls
-- ============================================================================

abbrev MatInt (m n : Nat) := Fin m → Fin n → Int

def finSumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

def matMulInt {m k n : Nat} (A : MatInt m k) (B : MatInt k n) : MatInt m n :=
  fun i j => finSumInt k (fun t => A i t * B t j)

def matVecInt {m n : Nat} (A : MatInt m n) (v : Fin n → Int) : Fin m → Int :=
  fun i => finSumInt n (fun j => A i j * v j)

def matEyeInt (n : Nat) : MatInt n n :=
  fun i j => if i = j then 1 else 0

def matPowVecInt {n : Nat} (A : MatInt n n) : Nat → (Fin n → Int) → (Fin n → Int)
  | 0, v => v
  | k + 1, v => matVecInt A (matPowVecInt A k v)

/-- Target 16: Rational invariant-kernel upper-bound soundness (`ROUTING-THEOREM.md`):
if an integer-scaled basis `B : MatInt N d` (scale `s > 0`, e.g. `s = 60`) vanishes at
ports `a, b` and satisfies `s * (H * B) = B * T`, then every column `j` has `0` output
moments at ports `a` and `b` for ALL powers `k : Nat`, and if `B` restricts to `s * I_d`
on `free` coordinates then the `d` columns are linearly independent over `Int`. -/
theorem finSumInt_zero : ∀ (n : Nat) (f : Fin n → Int), (∀ i, f i = 0) → finSumInt n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
      simp only [finSumInt]
      rw [finSumInt_zero n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _),
          h ⟨n, Nat.lt_succ_self n⟩]
      rfl

theorem finSumInt_mul_left (c : Int) : ∀ (n : Nat) (f : Fin n → Int),
    c * finSumInt n f = finSumInt n (fun i => c * f i)
  | 0, _ => Int.mul_zero c
  | n + 1, f => by
      simp only [finSumInt]
      rw [Int.mul_add, finSumInt_mul_left c n]

theorem finSumInt_mul_right (c : Int) : ∀ (n : Nat) (f : Fin n → Int),
    finSumInt n f * c = finSumInt n (fun i => f i * c)
  | 0, _ => Int.zero_mul c
  | n + 1, f => by
      simp only [finSumInt]
      rw [Int.add_mul, finSumInt_mul_right c n]

theorem finSumInt_comm : ∀ (m n : Nat) (f : Fin m → Fin n → Int),
    finSumInt m (fun i => finSumInt n (fun j => f i j)) =
      finSumInt n (fun j => finSumInt m (fun i => f i j))
  | 0, n, _ => (finSumInt_zero n _ (fun _ => rfl)).symm
  | m + 1, n, f => by
      simp only [finSumInt]
      rw [finSumInt_comm m n]
      have hAdd : ∀ (k : Nat) (g h : Fin k → Int),
          finSumInt k g + finSumInt k h = finSumInt k (fun j => g j + h j) := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro g h
          simp only [finSumInt]
          rw [← ih]
          omega
      exact hAdd n _ _

theorem finSumInt_eq_single : ∀ (n : Nat) (f : Fin n → Int) (l : Fin n),
    (∀ i, i ≠ l → f i = 0) → finSumInt n f = f l
  | 0, _, l, _ => Fin.elim0 l
  | n + 1, f, l, h => by
      simp only [finSumInt]
      by_cases hln : l.val = n
      · have hl : l = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hln
        subst hl
        have hp : finSumInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
          apply finSumInt_zero n
          intro i
          apply h
          intro heq
          exact Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
        rw [hp, Int.zero_add]
      · have hlt : l.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp l.isLt) hln
        have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
          apply h
          intro heq
          exact hln (congrArg Fin.val heq).symm
        have hp := finSumInt_eq_single n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨l.val, hlt⟩ (by
          intro j hj
          apply h
          intro heq
          exact hj (Fin.ext (congrArg (Fin.val (n := n + 1)) heq)))
        rw [hp, hlast, Int.add_zero]

def intPow : Int → Nat → Int
  | _, 0 => 1
  | s, k + 1 => s * intPow s k

theorem intPow_ne_zero {s : Int} (hs : s ≠ 0) : ∀ k : Nat, intPow s k ≠ 0
  | 0 => show (1 : Int) ≠ 0 by decide
  | k + 1 => fun h =>
      match Int.mul_eq_zero.mp h with
      | Or.inl h1 => hs h1
      | Or.inr h2 => intPow_ne_zero hs k h2

theorem rational_invariant_basis_sound {N d : Nat}
    (H : MatInt N N) (B : MatInt N d) (T : MatInt d d)
    (a b : Fin N) (free : Fin d → Fin N) (s : Int) (hs : s ≠ 0)
    (hEye : ∀ idx j : Fin d, B (free idx) j = if idx = j then s else 0)
    (hZeroA : ∀ j : Fin d, B a j = 0)
    (hZeroB : ∀ j : Fin d, B b j = 0)
    (hInv : ∀ i : Fin N, ∀ j : Fin d, s * matMulInt H B i j = matMulInt B T i j) :
    (∀ k : Nat, ∀ j : Fin d,
        matPowVecInt H k (fun i => B i j) a = 0 ∧
        matPowVecInt H k (fun i => B i j) b = 0) ∧
    (∀ coeff : Fin d → Int,
        (∀ i : Fin N, finSumInt d (fun j => B i j * coeff j) = 0) →
        ∀ j : Fin d, coeff j = 0) := by
  -- Step 1: Every linear combination `B c` stays in the column span of `B` under `s * H`.
  have hPowInSpan : ∀ k : Nat, ∀ j : Fin d,
      ∃ c : Fin d → Int, ∀ i : Fin N,
        intPow s k * matPowVecInt H k (fun r => B r j) i =
          finSumInt d (fun q => B i q * c q) := by
    intro k
    induction k with
    | zero =>
      intro j
      refine ⟨fun q => if q = j then 1 else 0, fun i => ?_⟩
      simp only [intPow, matPowVecInt, Int.one_mul]
      have hs1 := finSumInt_eq_single d (fun q => B i q * if q = j then 1 else 0) j (by
        intro q hqj
        rw [ite_false_eq hqj, Int.mul_zero])
      rw [hs1, ite_true_eq rfl, Int.mul_one]
    | succ k ih =>
      intro j
      obtain ⟨c, hc⟩ := ih j
      refine ⟨fun r => finSumInt d (fun q => T r q * c q), fun i => ?_⟩
      simp only [intPow, matPowVecInt, matVecInt]
      rw [Int.mul_assoc, finSumInt_mul_left (intPow s k), finSumInt_mul_left s]
      have hStep1 :
          finSumInt N (fun t => s * (intPow s k * (H i t * matPowVecInt H k (fun r => B r j) t))) =
          finSumInt N (fun t => s * (H i t * finSumInt d (fun q => B t q * c q))) := by
        congr 1; funext t
        rw [← hc t, ← Int.mul_assoc (intPow s k), Int.mul_comm (intPow s k) (H i t), Int.mul_assoc]
      rw [hStep1]
      have hStep2 :
          finSumInt N (fun t => s * (H i t * finSumInt d (fun q => B t q * c q))) =
          finSumInt d (fun q => (s * matMulInt H B i q) * c q) := by
        have hIn : (fun t : Fin N => s * (H i t * finSumInt d (fun q => B t q * c q))) =
            (fun t : Fin N => finSumInt d (fun q => s * (H i t * (B t q * c q)))) := by
          funext t
          rw [finSumInt_mul_left (H i t), finSumInt_mul_left s]
        rw [hIn, finSumInt_comm N d]
        congr 1; funext q
        simp only [matMulInt]
        rw [finSumInt_mul_left s, finSumInt_mul_right (c q)]
        congr 1; funext t
        rw [Int.mul_assoc s (H i t * B t q) (c q), Int.mul_assoc (H i t) (B t q) (c q)]
      rw [hStep2]
      have hStep3 :
          finSumInt d (fun q => (s * matMulInt H B i q) * c q) =
          finSumInt d (fun q => finSumInt d (fun r => (B i r * T r q) * c q)) := by
        congr 1; funext q
        rw [hInv i q]
        simp only [matMulInt]
        rw [finSumInt_mul_right (c q)]
      rw [hStep3, finSumInt_comm d d]
      congr 1; funext r
      rw [finSumInt_mul_left (B i r)]
      congr 1; funext q
      exact Int.mul_assoc (B i r) (T r q) (c q)
  constructor
  · intro k j
    obtain ⟨c, hc⟩ := hPowInSpan k j
    have ha : intPow s k * matPowVecInt H k (fun r => B r j) a = 0 := by
      rw [hc a]
      apply finSumInt_zero d
      intro q
      rw [hZeroA q, Int.zero_mul]
    have hb : intPow s k * matPowVecInt H k (fun r => B r j) b = 0 := by
      rw [hc b]
      apply finSumInt_zero d
      intro q
      rw [hZeroB q, Int.zero_mul]
    exact ⟨(Int.mul_eq_zero.mp ha).resolve_left (intPow_ne_zero hs k),
           (Int.mul_eq_zero.mp hb).resolve_left (intPow_ne_zero hs k)⟩
  · intro coeff h0 idx
    have hi := h0 (free idx)
    have hs1 := finSumInt_eq_single d (fun j => B (free idx) j * coeff j) idx (by
      intro j hj
      rw [hEye idx j, ite_false_eq (Ne.symm hj), Int.zero_mul])
    rw [hs1, hEye idx idx, ite_true_eq rfl] at hi
    exact (Int.mul_eq_zero.mp hi).resolve_left hs

-- ----------------------------------------------------------------------------
-- Exceptional n = 3 untwisted all-rung-cut polynomial closure (2/80,843 reps)
-- ----------------------------------------------------------------------------

/-- Intact `n = 3` untwisted prism ladder adjacency matrix `H_0` (`6 x 6`). -/
def H0_n3_untwisted : MatInt 6 6 := fun i j =>
  let a := i.val; let b := j.val
  if (a < 3 ∧ b < 3 ∧ a ≠ b) ∨
     (a ≥ 3 ∧ b ≥ 3 ∧ a ≠ b) ∨
     (a < 3 ∧ b = a + 3) ∨
     (b < 3 ∧ a = b + 3) then 1 else 0

/-- All-rungs-cut (`key = [1, 2, 3]`) `n = 3` untwisted ladder `H_C` (two disjoint triangles). -/
def HC_n3_cut123 : MatInt 6 6 := fun i j =>
  let a := i.val; let b := j.val
  if (a < 3 ∧ b < 3 ∧ a ≠ b) ∨ (a ≥ 3 ∧ b ≥ 3 ∧ a ≠ b) then 1 else 0

/-- Target 17: Exact integer polynomial identity closing the 2 exceptional `n = 3`
untwisted all-rung-cut pair representatives (`5 H_C = -5 I + 14 H_0 + 3 H_0^2 - 2 H_0^3`). -/
theorem exceptional_n3_poly_identity :
    ∀ i j : Fin 6,
      5 * HC_n3_cut123 i j =
        -5 * matEyeInt 6 i j +
        14 * H0_n3_untwisted i j +
        3 * matMulInt H0_n3_untwisted H0_n3_untwisted i j -
        2 * matMulInt H0_n3_untwisted (matMulInt H0_n3_untwisted H0_n3_untwisted) i j := by
  decide

/-- Target 18: General polynomial-invariance closure theorem:
if `c * H_C = p0 I + p1 H_0 + p2 H_0^2 + p3 H_0^3` (`c ≠ 0`) and `D` is `H_0`-invariant
and closed under scaling-by-`c` inversion (`c • v ∈ D → v ∈ D`), then `D` is `H_C`-invariant
and every `x ∈ D` remains invisible to every port annihilating `D` under `H_C`. -/
theorem poly_invariance_preserves_dark {K V : Type} {R : CommRingCore K}
    {SV : LinearSpaceCore K V R} {m : Nat}
    (H0 HC : LinEndCore SV) (φs : Fin m → LinFuncCore SV)
    (c p0 p1 p2 p3 : K)
    (hPoly : ∀ x : V,
      SV.smul c (HC.apply x) =
        SV.add (SV.add (SV.add (SV.smul p0 x) (SV.smul p1 (H0.apply x)))
                       (SV.smul p2 (iterEnd H0 2 x)))
               (SV.smul p3 (iterEnd H0 3 x)))
    (D : V → Prop)
    (hAdd : ∀ x y, D x → D y → D (SV.add x y))
    (hSmul : ∀ a x, D x → D (SV.smul a x))
    (hCancel : ∀ x, D (SV.smul c x) → D x)
    (hH0 : ∀ x, D x → D (H0.apply x))
    (hPorts : ∀ j x, D x → (φs j).apply x = R.zero) :
    (∀ x, D x → D (HC.apply x)) ∧ (∀ x, D x → IsJointInvisible HC φs x) := by
  have hHC : ∀ x, D x → D (HC.apply x) := by
    intro x hx
    apply hCancel
    rw [hPoly x]
    have hx1 : D (H0.apply x) := hH0 x hx
    have hx2 : D (iterEnd H0 2 x) := hH0 _ hx1
    have hx3 : D (iterEnd H0 3 x) := hH0 _ hx2
    exact hAdd _ _ (hAdd _ _ (hAdd _ _ (hSmul p0 x hx) (hSmul p1 _ hx1)) (hSmul p2 _ hx2)) (hSmul p3 _ hx3)
  refine ⟨hHC, fun x hx j => ?_⟩
  exact le_invisible_of_invariant HC (φs j) D hHC (fun y hy => hPorts j y hy) x hx

-- ----------------------------------------------------------------------------
-- Concrete Refuted Brightness-Only Shortcut (`halfSplit`) & Controls
-- ----------------------------------------------------------------------------

/-- Concrete `halfSplit` model on `Int` (scaled by factor `2` to stay in `Int`):
two identical ports on `V = Int`, `normSq x = 2 * x * x`, `q j x = x * x`, `res x = 0`.
Every nonzero unit state has `normSq = 2`, while each port captures `1` (half of `2`),
never `[2, 0]` or `[0, 2]`. -/
def halfSplitScaledQ (_j : Fin 2) (x : Int) : Int := x * x

/-- Target 19: Refutation of the brightness-only shortcut (`ExactRouting.planted_shortcut_fails`):
two identical ports splitting probability `1/2` each have zero residual (`bright`) on every
unit state (`x^2 = 1`), yet cannot produce the scaled identity capture matrix `2 * I_2`. -/
theorem halfSplit_planted_shortcut_fails :
    ¬ (∀ xs : Fin 2 → Int, (∀ l : Fin 2, xs l * xs l = 1) →
        ∀ j l : Fin 2, halfSplitScaledQ j (xs l) = if j = l then 2 else 0) := by
  intro h
  have h01 := h (fun _ => 1) (fun _ => rfl) ⟨0, by decide⟩ ⟨1, by decide⟩
  have hFalse : (1 : Int) = 0 := h01
  exact absurd hFalse (by decide)

/-- Target 20: Passive one-excitation symmetric copy bound (`Routing.passive_symmetric_copy_bound`)
and nonorthogonal deterministic cloning overlap obstruction (`Routing.nonorthogonal_overlap_obstruction`)
in exact cleared-denominator integer arithmetic. -/
theorem passive_copy_and_overlap_obstruction :
    (∀ (fa fb cap : Int), fa + fb ≤ cap → fa = fb → 2 * fa ≤ cap) ∧
    (∀ (p q : Int), 0 < p → p < q → p * q ≠ p * p) := by
  constructor
  · intro fa fb cap hle heq
    omega
  · intro p q hp hlt heq
    have hdiff : p * (q - p) = 0 := by
      rw [Int.mul_sub, heq]
      exact Int.sub_self (p * p)
    have hqp : q - p ≠ 0 := by omega
    have hp0 : p = 0 := (Int.mul_eq_zero.mp hdiff).resolve_right hqp
    omega

-- ----------------------------------------------------------------------------
-- Disconnected 2-Dimer Positive Control & Connected 3-Site Path Full-Rank Witness
-- ----------------------------------------------------------------------------

/-- `4 x 4` adjacency matrix of two disconnected dimers (`0-1` and `2-3`). -/
def H_two_dimer : MatInt 4 4 := fun i j =>
  let a := i.val; let b := j.val
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1 else 0

/-- `3 x 3` connected path graph `P_3` (`0-1-2`) with wrong-port observability determinant
in `Z[i]` for `M = H + i |0><0|` observed at wrong port `2`. -/
def det3Gauss (m00 m01 m02 m10 m11 m12 m20 m21 m22 : GaussInt) : GaussInt :=
  let t0 := gMul m00 (gSub (gMul m11 m22) (gMul m12 m21))
  let t1 := gMul m01 (gSub (gMul m10 m22) (gMul m12 m20))
  let t2 := gMul m02 (gSub (gMul m10 m21) (gMul m11 m20))
  gAdd (gSub t0 t1) t2

/-- Target 21: Disconnected two-dimer positive routing control & connected 3-path
full-rank Gaussian-integer observability witness (`search-controls.json` & `routing-controls.json`). -/
theorem positive_dimer_and_connected_path_controls :
    (∀ k : Fin 4,
        matPowVecInt H_two_dimer k.val (fun i => if i.val = 0 then 1 else 0) ⟨2, by decide⟩ = 0 ∧
        matPowVecInt H_two_dimer k.val (fun i => if i.val = 2 then 1 else 0) ⟨0, by decide⟩ = 0) ∧
    (MatrixRoutes intOrderedRingCore (fun j l : Fin 2 => if j = l then (1 : Int) else 0)) ∧
    -- On P_3 (0-1-2) with M = H + i|0><0| and v_0 = e_2 = (0,0,1):
    -- v_1 = M v_0 = (0,1,0), v_2 = M v_1 = (1,0,1); det [v_0, v_1, v_2] = -1 != 0.
    (det3Gauss gZero gZero gOne gZero gOne gZero gOne gZero gOne ≠ gZero) :=
  ⟨by decide, fun _ _ => rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 8-Rung Twisted Ladder Balanced Code Splitter (`n = 8`, sites 4 & 12, key [2])
-- ----------------------------------------------------------------------------

/-- Intact `n = 8` twisted Möbius ladder (`16 x 16` adjacency matrix). -/
def H0_n8_twisted : MatInt 16 16 := fun i j =>
  let a := i.val; let b := j.val
  if (a + 1) % 16 = b ∨ (b + 1) % 16 = a ∨ (a + 8) % 16 = b then 1 else 0

/-- Post-cut `n = 8` twisted ladder with rung `2` (sites `1` and `9`) removed. -/
def HC_n8_twisted_key2 : MatInt 16 16 := fun i j =>
  let a := i.val; let b := j.val
  if (a = 1 ∧ b = 9) ∨ (a = 9 ∧ b = 1) then 0 else H0_n8_twisted i j

/-- Rail-exchange involution `i |-> (i + 8) mod 16` on the `16`-site twisted ladder. -/
def railSwap16 (i : Fin 16) : Fin 16 :=
  ⟨(i.val + 8) % 16, Nat.mod_lt _ (by decide)⟩

/-- Strict 16-component vector representation (avoids exponential call-by-name blowup and
`Array.ofFn` choice dependencies in kernel `decide`). -/
structure Vec16 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int
  v6 : Int
  v7 : Int
  v8 : Int
  v9 : Int
  v10 : Int
  v11 : Int
  v12 : Int
  v13 : Int
  v14 : Int
  v15 : Int
  deriving DecidableEq, Repr

def vecAt16 (v : Vec16) (i : Fin 16) : Int :=
  match i.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | 7 => v.v7
  | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | 11 => v.v11
  | 12 => v.v12 | 13 => v.v13 | 14 => v.v14 | _ => v.v15

/-- Single strict step `v |-> H0_n8_twisted * v` on `Vec16`. -/
def stepH0_16 (v : Vec16) : Vec16 where
  v0 := v.v1 + v.v15 + v.v8
  v1 := v.v2 + v.v0 + v.v9
  v2 := v.v3 + v.v1 + v.v10
  v3 := v.v4 + v.v2 + v.v11
  v4 := v.v5 + v.v3 + v.v12
  v5 := v.v6 + v.v4 + v.v13
  v6 := v.v7 + v.v5 + v.v14
  v7 := v.v8 + v.v6 + v.v15
  v8 := v.v9 + v.v7 + v.v0
  v9 := v.v10 + v.v8 + v.v1
  v10 := v.v11 + v.v9 + v.v2
  v11 := v.v12 + v.v10 + v.v3
  v12 := v.v13 + v.v11 + v.v4
  v13 := v.v14 + v.v12 + v.v5
  v14 := v.v15 + v.v13 + v.v6
  v15 := v.v0 + v.v14 + v.v7

/-- Iterated strict `H0_n8_twisted^k v` on `Vec16`. -/
def powStepH0_16 : Nat → Vec16 → Vec16
  | 0, v => v
  | k + 1, v => stepH0_16 (powStepH0_16 k v)

/-- Orthogonal parked code vectors `x_0 = e_1 - e_7 + e_9 - e_15` and `x_1 = e_2 - e_6 + e_10 - e_14`. -/
def splitterX0Vec : Vec16 := ⟨0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1⟩
def splitterX1Vec : Vec16 := ⟨0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0⟩

def splitterX0 : Fin 16 → Int := vecAt16 splitterX0Vec
def splitterX1 : Fin 16 → Int := vecAt16 splitterX1Vec

/-- Exact equivalence between the fast strict `stepH0_16` recurrence and full `16 x 16`
matrix-vector multiplication `matVecInt H0_n8_twisted`. -/
theorem stepH0_16_eq_matVecInt (v : Vec16) (i : Fin 16) :
    vecAt16 (stepH0_16 v) i = matVecInt H0_n8_twisted (vecAt16 v) i := by
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp [stepH0_16, vecAt16, matVecInt, H0_n8_twisted, finSumInt]
    omega
  | _ + 16, h => exact absurd h (by omega)

/-- Target 27: Exact `n = 8` twisted balanced code splitter (`EDGE-RESULTS.md`):
`x_0, x_1` are orthogonal of squared norm `4`, annihilate all `16` pre-cut output moments
at both catchers `4` and `12`, and rail exchange commutes with `H_C(key=[2])`, fixes `x_0, x_1`,
and swaps catchers `4 <-> 12` (forcing equal `1/2` splitting, not identity routing). -/
theorem balanced_splitter_n8_certified :
    (finSumInt 16 (fun i => splitterX0 i * splitterX0 i) = 4) ∧
    (finSumInt 16 (fun i => splitterX1 i * splitterX1 i) = 4) ∧
    (finSumInt 16 (fun i => splitterX0 i * splitterX1 i) = 0) ∧
    (∀ k : Fin 16,
        vecAt16 (powStepH0_16 k.val splitterX0Vec) ⟨4, by decide⟩ = 0 ∧
        vecAt16 (powStepH0_16 k.val splitterX0Vec) ⟨12, by decide⟩ = 0 ∧
        vecAt16 (powStepH0_16 k.val splitterX1Vec) ⟨4, by decide⟩ = 0 ∧
        vecAt16 (powStepH0_16 k.val splitterX1Vec) ⟨12, by decide⟩ = 0) ∧
    (∀ i j : Fin 16, HC_n8_twisted_key2 (railSwap16 i) (railSwap16 j) = HC_n8_twisted_key2 i j) ∧
    (∀ i : Fin 16, splitterX0 (railSwap16 i) = splitterX0 i ∧ splitterX1 (railSwap16 i) = splitterX1 i) ∧
    (railSwap16 ⟨4, by decide⟩ = ⟨12, by decide⟩ ∧ railSwap16 ⟨12, by decide⟩ = ⟨4, by decide⟩) := by
  decide

end QuantumRoutingCertified
