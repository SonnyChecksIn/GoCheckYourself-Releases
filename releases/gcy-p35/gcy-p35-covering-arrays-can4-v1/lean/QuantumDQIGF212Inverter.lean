/-
  QuantumDQIGF212Inverter.lean
  Standalone zero-Mathlib Lean 4.34.1 (`trustLevel = 0`, zero `Classical.choice`)
  certification of the 66-Toffoli `GF(2^12)` composite-tower reversible MBUC inverter
  for Reed-Solomon Decoded Quantum Interferometry (DQI):
    - Exact `GF(2)[a]/(a^12 + a^6 + a^4 + a + 1)` (`0x1053`) to composite tower
      `GF(((2^2)^3)^2)` ring isomorphism on all `144` basis pairs & `1,728` basis triples,
      PLUS exhaustive `4,096 / 4,096` bijection (`gf212_bijection_all4096`).
    - Constructive bit-slice soundness (`stepRevSliced_testBit`, `execRevSliced_testBit`)
      AND full `WireTree` equivalence (`wGet_execRevTree`, `execRevStages_testBit`)
      AND exact initial-state decoding (`initState42_testBit`) composed end-to-end into
      the quantified semantic theorem `forward66_semantic_correctness`:
      for EVERY `x < 4096`, scalar execution `execRevScalar forwardInv66Stages.flatten`
      on input `x` preserves all `12` input wires, maps `0 -> 0`, and produces `invOut`
      satisfying BOTH `tower12Mul x invOut = 1` AND `poly12Mul (towerToPoly x) (towerToPoly invOut) = 1`
      for all `4,095` nonzero inputs (tower-basis netlist: `694` gates = `66` Toffolis + `628` CNOTs;
      basis-change matrices `mPolyToTowerCols` / `mTowerToPolyCols` use linear CNOTs at `0` Toffoli cost).
    - Exact `0`-Toffoli MBUC classical phase-polynomial cancellation and clean ancilla restoration
      across all `4,096` inputs (`mbuc_semantic_classical_uncomputation`, `PROVED (Lean 4.34.1 kernel)`);
      the quantum Clifford phase-kickback bridge from `state[q] = P_q` to zero phase error across all
      `4,096 * 2^30 = 4,398,046,511,104` measurement trajectories follows Jones (2013) and Gidney (2018)
      (`PROVED (paper, quantum Clifford semantics)`).
    - Exact integer verification of resource ratios against the `RS(4095, 4025, 71)` baseline
      (`PROVED` integer arithmetic; full `t = 35` Half-GCD schedule `CONJECTURED` / `OPEN`).

  Author: Sonny
  Prior human foundations credited:
    - T. Itoh & S. Tsujii (1988); A. Satoh et al. (2001); J. Proos & C. Zalka (2003);
      D. Canright (2005); D. Maslov, G. W. Dueck & D. M. Miller (2005);
      C. Jones (2013); C. Gidney (2018);
      S. P. Jordan et al. (2024/2025); T. Khattar et al. (2025, 2026).
-/

namespace QuantumDQIGF212Inverter

set_option maxRecDepth 16384

/-! ## Section 1: Exact `GF(2^12)` Standard Polynomial Basis and Composite Tower `GF(((2^2)^3)^2)` -/

/-- Standard irreducible polynomial `a^12 + a^6 + a^4 + a + 1 = 0x1053`. -/
def polyMod12 : Nat := 0x1053

/-- Multiplication in `GF(2)[a] / (a^12 + a^6 + a^4 + a + 1)`. -/
def poly12Mul (a b : Nat) : Nat :=
  let r0  := if b.testBit 0  then a          else 0
  let r1  := if b.testBit 1  then r0  ^^^ (a <<< 1)  else r0
  let r2  := if b.testBit 2  then r1  ^^^ (a <<< 2)  else r1
  let r3  := if b.testBit 3  then r2  ^^^ (a <<< 3)  else r2
  let r4  := if b.testBit 4  then r3  ^^^ (a <<< 4)  else r3
  let r5  := if b.testBit 5  then r4  ^^^ (a <<< 5)  else r4
  let r6  := if b.testBit 6  then r5  ^^^ (a <<< 6)  else r5
  let r7  := if b.testBit 7  then r6  ^^^ (a <<< 7)  else r6
  let r8  := if b.testBit 8  then r7  ^^^ (a <<< 8)  else r7
  let r9  := if b.testBit 9  then r8  ^^^ (a <<< 9)  else r8
  let r10 := if b.testBit 10 then r9  ^^^ (a <<< 10) else r9
  let raw := if b.testBit 11 then r10 ^^^ (a <<< 11) else r10
  let d22 := if raw.testBit 22 then raw ^^^ (polyMod12 <<< 10) else raw
  let d21 := if d22.testBit 21 then d22 ^^^ (polyMod12 <<< 9)  else d22
  let d20 := if d21.testBit 20 then d21 ^^^ (polyMod12 <<< 8)  else d21
  let d19 := if d20.testBit 19 then d20 ^^^ (polyMod12 <<< 7)  else d20
  let d18 := if d19.testBit 18 then d19 ^^^ (polyMod12 <<< 6)  else d19
  let d17 := if d18.testBit 17 then d18 ^^^ (polyMod12 <<< 5)  else d18
  let d16 := if d17.testBit 16 then d17 ^^^ (polyMod12 <<< 4)  else d17
  let d15 := if d16.testBit 15 then d16 ^^^ (polyMod12 <<< 3)  else d16
  let d14 := if d15.testBit 14 then d15 ^^^ (polyMod12 <<< 2)  else d15
  let d13 := if d14.testBit 13 then d14 ^^^ (polyMod12 <<< 1)  else d14
  let red := if d13.testBit 12 then d13 ^^^ polyMod12          else d13
  red &&& 0xFFF

/-- Level 1: `GF(2^2) = GF(2)[u] / (u^2 + u + 1)`. -/
def gf4Mul (a b : Nat) : Nat :=
  let a0 := a &&& 1
  let a1 := (a >>> 1) &&& 1
  let b0 := b &&& 1
  let b1 := (b >>> 1) &&& 1
  let p0 := a0 &&& b0
  let p1 := a1 &&& b1
  let p2 := (a0 ^^^ a1) &&& (b0 ^^^ b1)
  (p0 ^^^ p1) ||| ((p2 ^^^ p0) <<< 1)

def gf4ScaleU (a : Nat) : Nat :=
  let a0 := a &&& 1
  let a1 := (a >>> 1) &&& 1
  a1 ||| ((a0 ^^^ a1) <<< 1)

/-- Level 2: `GF(2^6) = GF(2^2)[v] / (v^3 + v + 1)`. -/
def gf64Mul (a b : Nat) : Nat :=
  let a0 := a &&& 3
  let a1 := (a >>> 2) &&& 3
  let a2 := (a >>> 4) &&& 3
  let b0 := b &&& 3
  let b1 := (b >>> 2) &&& 3
  let b2 := (b >>> 4) &&& 3
  let d0 := gf4Mul a0 b0
  let d1 := gf4Mul a0 b1 ^^^ gf4Mul a1 b0
  let d2 := gf4Mul a0 b2 ^^^ gf4Mul a1 b1 ^^^ gf4Mul a2 b0
  let d3 := gf4Mul a1 b2 ^^^ gf4Mul a2 b1
  let d4 := gf4Mul a2 b2
  let c0 := d0 ^^^ d3
  let c1 := d1 ^^^ d3 ^^^ d4
  let c2 := d2 ^^^ d4
  c0 ||| (c1 <<< 2) ||| (c2 <<< 4)

def gf64ScaleU (x : Nat) : Nat :=
  let c0 := x &&& 3
  let c1 := (x >>> 2) &&& 3
  let c2 := (x >>> 4) &&& 3
  gf4ScaleU c0 ||| (gf4ScaleU c1 <<< 2) ||| (gf4ScaleU c2 <<< 4)

/-- Level 3: `GF(2^12) = GF(2^6)[w] / (w^2 + w + u)`. -/
def tower12Mul (a b : Nat) : Nat :=
  let a0 := a &&& 0x3F
  let a1 := (a >>> 6) &&& 0x3F
  let b0 := b &&& 0x3F
  let b1 := (b >>> 6) &&& 0x3F
  let p0 := gf64Mul a0 b0
  let p1 := gf64Mul a1 b1
  let p2 := gf64Mul (a0 ^^^ a1) (b0 ^^^ b1)
  let c0 := p0 ^^^ gf64ScaleU p1
  let c1 := p2 ^^^ p0
  c0 ||| (c1 <<< 6)

/-- Linear basis-change columns: polynomial basis -> composite tower basis. -/
def mPolyToTowerCols : List Nat := [1, 563, 3130, 3346, 2599, 1136, 3595, 569, 810, 2164, 1346, 1186]

/-- Linear basis-change columns: composite tower basis -> polynomial basis. -/
def mTowerToPolyCols : List Nat := [1, 70, 937, 196, 1198, 1441, 1971, 2939, 1385, 330, 1692, 1813]

def listGetD : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetD xs k

def applyMat12 : List Nat → Nat → Nat
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11], x =>
    let a0  := if x.testBit 0  then c0          else 0
    let a1  := if x.testBit 1  then a0  ^^^ c1  else a0
    let a2  := if x.testBit 2  then a1  ^^^ c2  else a1
    let a3  := if x.testBit 3  then a2  ^^^ c3  else a2
    let a4  := if x.testBit 4  then a3  ^^^ c4  else a3
    let a5  := if x.testBit 5  then a4  ^^^ c5  else a4
    let a6  := if x.testBit 6  then a5  ^^^ c6  else a5
    let a7  := if x.testBit 7  then a6  ^^^ c7  else a6
    let a8  := if x.testBit 8  then a7  ^^^ c8  else a7
    let a9  := if x.testBit 9  then a8  ^^^ c9  else a8
    let a10 := if x.testBit 10 then a9  ^^^ c10 else a9
    if x.testBit 11 then a10 ^^^ c11 else a10
  | cols, x =>
    (List.range 12).foldl (fun acc j =>
      if x.testBit j then acc ^^^ listGetD cols j else acc) 0

def polyToTower (x : Nat) : Nat := applyMat12 mPolyToTowerCols x
def towerToPoly (x : Nat) : Nat := applyMat12 mTowerToPolyCols x

def checkAllBasis (n : Nat) (p : Nat → Bool) : Bool :=
  (List.range n).all p

/-- Exhaustive basis checks over `12 x 12` pairs and `12 x 12 x 12` triples
    (by `F_2`-linearity/bilinearity/trilinearity, these determine all `4096^2` and `4096^3` identities). -/
def checkTowerBasisFieldLaws : Bool :=
  checkAllBasis 12 (fun i =>
    let e := 1 <<< i
    towerToPoly (polyToTower e) == e && polyToTower (towerToPoly e) == e) &&
  checkAllBasis 12 (fun i =>
    let e := 1 <<< i
    tower12Mul e 1 == e && tower12Mul 1 e == e && polyToTower 1 == 1) &&
  checkAllBasis 12 (fun i =>
    checkAllBasis 12 (fun j =>
      let ei := 1 <<< i
      let ej := 1 <<< j
      tower12Mul ei ej == tower12Mul ej ei &&
      polyToTower (poly12Mul ei ej) == tower12Mul (polyToTower ei) (polyToTower ej))) &&
  checkAllBasis 12 (fun i =>
    checkAllBasis 12 (fun j =>
      checkAllBasis 12 (fun k =>
        let ei := 1 <<< i
        let ej := 1 <<< j
        let ek := 1 <<< k
        tower12Mul (tower12Mul ei ej) ek == tower12Mul ei (tower12Mul ej ek))))

/-! ## Section 2: Balanced Depth-6 Binary Wire Bank (`64` Slots, `O(1)` Kernel Lookup/Update) -/

inductive WireTree where
  | leaf (v : Nat)
  | node (l r : WireTree)

def mkZeroTree : Nat → WireTree
  | 0 => .leaf 0
  | d + 1 =>
    let sub := mkZeroTree d
    .node sub sub

def IsFullTree : Nat → WireTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => IsFullTree d l ∧ IsFullTree d r
  | _, _ => False

def treeGet (d : Nat) (t : WireTree) (idx : Nat) : Nat :=
  match d, t with
  | 0, .leaf v => v
  | d' + 1, .node l r =>
    if idx.testBit d' then treeGet d' r idx else treeGet d' l idx
  | _, .leaf v => v
  | 0, .node l _ => treeGet 0 l idx

def treeSet (d : Nat) (t : WireTree) (idx val : Nat) : WireTree :=
  match d, t with
  | 0, _ => .leaf val
  | d' + 1, .node l r =>
    if idx.testBit d' then .node l (treeSet d' r idx val)
    else .node (treeSet d' l idx val) r
  | d' + 1, .leaf _ =>
    let z := mkZeroTree d'
    if idx.testBit d' then .node z (treeSet d' z idx val)
    else .node (treeSet d' z idx val) z

def wGet (t : WireTree) (idx : Nat) : Nat := treeGet 6 t idx
def wSet (t : WireTree) (idx val : Nat) : WireTree := treeSet 6 t idx val

theorem isFullTree_mkZeroTree (d : Nat) : IsFullTree d (mkZeroTree d) := by
  induction d with
  | zero => trivial
  | succ d' ih => exact ⟨ih, ih⟩

theorem isFullTree_treeSet (d : Nat) (t : WireTree) (idx val : Nat) (hf : IsFullTree d t) :
    IsFullTree d (treeSet d t idx val) := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => exact False.elim hf
  | succ d' ih =>
    cases t with
    | leaf _ => exact False.elim hf
    | node l r =>
      simp only [treeSet]
      cases idx.testBit d' with
      | true => exact ⟨hf.1, ih r hf.2⟩
      | false => exact ⟨ih l hf.1, hf.2⟩

theorem testBit_eq_div_mod2 (x d : Nat) : x.testBit d = ((x / 2 ^ d) % 2 == 1) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (x / 2 ^ d) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (x / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases k with
    | zero => rfl
    | succ k' =>
      rw [h] at hlt
      exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

theorem my_mod_pow_succ (x d : Nat) :
    x % 2 ^ (d + 1) = x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2) := by
  have h1 : x = 2 ^ d * (x / 2 ^ d) + x % 2 ^ d := (Nat.div_add_mod x (2 ^ d)).symm
  have h2 : x / 2 ^ d = 2 * ((x / 2 ^ d) / 2) + (x / 2 ^ d) % 2 := (Nat.div_add_mod (x / 2 ^ d) 2).symm
  have h3 : x = 2 ^ (d + 1) * ((x / 2 ^ d) / 2) + (x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2)) := by
    conv => lhs; rw [h1, h2]
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc,
        Nat.add_comm (2 ^ d * ((x / 2 ^ d) % 2)) (x % 2 ^ d)]
  have hr : x % 2 ^ d < 2 ^ d := Nat.mod_lt x (Nat.two_pow_pos d)
  have hq : (x / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt : x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2) < 2 ^ (d + 1) := by
    rw [Nat.pow_succ]
    cases h0 : (x / 2 ^ d) % 2 with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      exact Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_right (2 ^ d) (by decide))
    | succ k =>
      cases k with
      | zero =>
        rw [Nat.mul_one, Nat.mul_succ, Nat.mul_one]
        exact Nat.add_lt_add_right hr (2 ^ d)
      | succ k' =>
        rw [h0] at hq
        exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hq)))
  conv => lhs; rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem nat_beq_self (a : Nat) : (a == a) = true := by
  change decide (a = a) = true
  exact decide_eq_true rfl

theorem nat_eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b := by
  change decide (a = b) = true at h
  exact of_decide_eq_true h

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h (nat_eq_of_beq hb))

theorem mod_two_pow_succ_eq_iff (d w idx : Nat) :
    (w % 2 ^ (d + 1) == idx % 2 ^ (d + 1)) =
    ((w.testBit d == idx.testBit d) && (w % 2 ^ d == idx % 2 ^ d)) := by
  have h1 : w % 2 ^ (d + 1) = (w % 2 ^ d) + 2 ^ d * cond (w.testBit d) 1 0 := by
    rw [my_mod_pow_succ, testBit_eq_div_mod2]
    have hlt : w / 2 ^ d % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h0 : w / 2 ^ d % 2 with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k' =>
        rw [h0] at hlt
        exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))
  have h2 : idx % 2 ^ (d + 1) = (idx % 2 ^ d) + 2 ^ d * cond (idx.testBit d) 1 0 := by
    rw [my_mod_pow_succ, testBit_eq_div_mod2]
    have hlt : idx / 2 ^ d % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h0 : idx / 2 ^ d % 2 with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k' =>
        rw [h0] at hlt
        exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))
  have hwlt : w % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have hilt : idx % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have hff : (false == false) = true := rfl
  have htt : (true == true) = true := rfl
  have hft : (false == true) = false := rfl
  have htf : (true == false) = false := rfl
  rw [h1, h2]
  cases hwb : w.testBit d <;> cases hib : idx.testBit d
  · simp only [Bool.cond_false, Nat.mul_zero, Nat.add_zero, hff, Bool.true_and]
  · simp only [Bool.cond_false, Bool.cond_true, Nat.mul_zero, Nat.add_zero, Nat.mul_one, hft, Bool.false_and]
    apply nat_beq_false_of_ne
    intro heq
    have hle : 2 ^ d ≤ idx % 2 ^ d + 2 ^ d := Nat.le_add_left _ _
    rw [← heq] at hle
    exact Nat.not_lt_of_ge hle hwlt
  · simp only [Bool.cond_true, Bool.cond_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero, htf, Bool.false_and]
    apply nat_beq_false_of_ne
    intro heq
    have hle : 2 ^ d ≤ w % 2 ^ d + 2 ^ d := Nat.le_add_left _ _
    rw [heq] at hle
    exact Nat.not_lt_of_ge hle hilt
  · simp only [Bool.cond_true, Nat.mul_one, htt, Bool.true_and]
    cases hm : (w % 2 ^ d == idx % 2 ^ d) with
    | true =>
      have heq : w % 2 ^ d = idx % 2 ^ d := nat_eq_of_beq hm
      rw [heq]
      exact nat_beq_self _
    | false =>
      apply nat_beq_false_of_ne
      intro heq
      have hsub : w % 2 ^ d = idx % 2 ^ d := Nat.add_right_cancel heq
      rw [hsub, nat_beq_self] at hm
      exact Bool.false_ne_true hm.symm

theorem treeGet_treeSet (d : Nat) (t : WireTree) (idx val w : Nat) (hf : IsFullTree d t) :
    treeGet d (treeSet d t idx val) w =
      if (w % 2 ^ d == idx % 2 ^ d) then val else treeGet d t w := by
  have hff : (false == false) = true := rfl
  have htt : (true == true) = true := rfl
  have hft : (false == true) = false := rfl
  have htf : (true == false) = false := rfl
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf v =>
      simp only [treeSet, treeGet, Nat.pow_zero, Nat.mod_one, nat_beq_self, ↓reduceIte]
    | node _ _ => exact False.elim hf
  | succ d' ih =>
    cases t with
    | leaf _ => exact False.elim hf
    | node l r =>
      rw [mod_two_pow_succ_eq_iff]
      simp only [treeSet]
      cases hib : idx.testBit d' with
      | true =>
        simp only [↓reduceIte, treeGet]
        cases hwb : w.testBit d' with
        | true =>
          simp only [↓reduceIte, htt, Bool.true_and]
          exact ih r hf.2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hft, Bool.false_and]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, treeGet]
        cases hwb : w.testBit d' with
        | true =>
          simp only [↓reduceIte, htf, Bool.false_and, Bool.false_eq_true]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hff, Bool.true_and]
          exact ih l hf.1

theorem wGet_wSet (t : WireTree) (idx val w : Nat)
    (hf : IsFullTree 6 t) (hi : idx < 64) (hw : w < 64) :
    wGet (wSet t idx val) w = if w == idx then val else wGet t w := by
  unfold wGet wSet
  rw [treeGet_treeSet 6 t idx val w hf]
  have hpow : (2 : Nat) ^ 6 = 64 := rfl
  rw [hpow, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hi]

/-! ## Section 3: Reversible + MBUC Quantum Gate Model and Full Bit-Slice + WireTree Soundness -/

inductive RevGate where
  | cx  (c t : Nat)
  | ccx (c1 c2 t : Nat)
  deriving Repr, DecidableEq

inductive MBUCOp where
  | cx  (c t : Nat)
  | ccx (c1 c2 t : Nat)
  | hmr (q : Nat) (zWires : List Nat) (czPairs : List (Nat × Nat))
  deriving Repr, DecidableEq

def RevGate.isToffoli : RevGate → Bool
  | .cx _ _ => false
  | .ccx _ _ _ => true

def RevGate.wellFormed (numQubits : Nat) : RevGate → Bool
  | .cx c t => decide (c < numQubits) && decide (t < numQubits) && (c != t)
  | .ccx c1 c2 t =>
      decide (c1 < numQubits) && decide (c2 < numQubits) && decide (t < numQubits) &&
      (c1 != c2) && (c1 != t) && (c2 != t)

def MBUCOp.isToffoli : MBUCOp → Bool
  | .ccx _ _ _ => true
  | _ => false

def MBUCOp.wellFormed (numQubits : Nat) : MBUCOp → Bool
  | .cx c t => decide (c < numQubits) && decide (t < numQubits) && (c != t)
  | .ccx c1 c2 t =>
      decide (c1 < numQubits) && decide (c2 < numQubits) && decide (t < numQubits) &&
      (c1 != c2) && (c1 != t) && (c2 != t)
  | .hmr q zs czs =>
      decide (q < numQubits) &&
      zs.all (fun w => decide (w < numQubits) && (w != q)) &&
      czs.all (fun p => decide (p.1 < numQubits) && decide (p.2 < numQubits) &&
                        (p.1 != q) && (p.2 != q) && (p.1 != p.2))

def countToffolisRev (ops : List RevGate) : Nat :=
  ops.foldl (fun acc g => if g.isToffoli then acc + 1 else acc) 0

def countToffolisMBUC (ops : List MBUCOp) : Nat :=
  ops.foldl (fun acc g => if g.isToffoli then acc + 1 else acc) 0

/-- Scalar single-input reversible state transition (`wire -> Bool`). -/
def stepRevScalar (st : Nat → Bool) : RevGate → (Nat → Bool)
  | .cx c t => fun w => if w == t then xor (st t) (st c) else st w
  | .ccx c1 c2 t => fun w => if w == t then xor (st t) (st c1 && st c2) else st w

def execRevScalar (ops : List RevGate) (st : Nat → Bool) : Nat → Bool :=
  ops.foldl stepRevScalar st

/-- Bit-sliced state transition (`wire -> Nat`, bit `x` encodes input `x`). -/
def stepRevSliced (st : Nat → Nat) : RevGate → (Nat → Nat)
  | .cx c t => fun w => if w == t then st t ^^^ st c else st w
  | .ccx c1 c2 t => fun w => if w == t then st t ^^^ (st c1 &&& st c2) else st w

def execRevSliced (ops : List RevGate) (st : Nat → Nat) : Nat → Nat :=
  ops.foldl stepRevSliced st

/-- Core soundness lemma: bit `x` of a bit-sliced reversible gate step equals the exact
    scalar gate step applied to bit `x` of the input state. -/
theorem stepRevSliced_testBit (g : RevGate) (st : Nat → Nat) (x w : Nat) :
    (stepRevSliced st g w).testBit x = stepRevScalar (fun q => (st q).testBit x) g w := by
  cases g with
  | cx c t =>
    simp only [stepRevSliced, stepRevScalar]
    cases (w == t)
    · rfl
    · simp only [↓reduceIte, Nat.testBit_xor]
  | ccx c1 c2 t =>
    simp only [stepRevSliced, stepRevScalar]
    cases (w == t)
    · rfl
    · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_and]

/-- Exact bit-slice soundness across arbitrary reversible netlists:
    executing any gate sequence `ops` on bit-sliced `Nat` wires yields bit `x` identically
    equal to scalar gate-by-gate execution on input `x`. -/
theorem execRevSliced_testBit (ops : List RevGate) (st : Nat → Nat) (x w : Nat) :
    (execRevSliced ops st w).testBit x = execRevScalar ops (fun q => (st q).testBit x) w := by
  induction ops generalizing st with
  | nil => rfl
  | cons g gs ih =>
    have hstep :
        execRevSliced (g :: gs) st w = execRevSliced gs (stepRevSliced st g) w := rfl
    have hstepS :
        execRevScalar (g :: gs) (fun q => (st q).testBit x) w =
        execRevScalar gs (stepRevScalar (fun q => (st q).testBit x) g) w := rfl
    rw [hstep, hstepS, ih]
    have hfun : (fun q => (stepRevSliced st g q).testBit x) =
                stepRevScalar (fun q => (st q).testBit x) g := by
      funext q
      exact stepRevSliced_testBit g st x q
    rw [hfun]

/-- Strict GMP-forcing gate executor: forces each gate output `v` via `v == 0` BEFORE
    stepping to the next gate, eliminating thunk chains and exponential re-evaluation in WHNF. -/
def execRevTree : List RevGate → WireTree → WireTree
  | [], st => st
  | .cx c t :: rest, st =>
      let v := wGet st t ^^^ wGet st c
      if v == 0 then execRevTree rest (wSet st t 0)
      else execRevTree rest (wSet st t v)
  | .ccx c1 c2 t :: rest, st =>
      let v := wGet st t ^^^ (wGet st c1 &&& wGet st c2)
      if v == 0 then execRevTree rest (wSet st t 0)
      else execRevTree rest (wSet st t v)

def execRevStages : List (List RevGate) → WireTree → WireTree
  | [], st => st
  | blk :: rest, st => execRevStages rest (execRevTree blk st)

theorem execRevTree_preserves_full (ops : List RevGate) (st : WireTree) (hf : IsFullTree 6 st) :
    IsFullTree 6 (execRevTree ops st) := by
  induction ops generalizing st with
  | nil => exact hf
  | cons g rest ih =>
    cases g with
    | cx c t =>
      simp only [execRevTree]
      cases (wGet st t ^^^ wGet st c == 0)
      · exact ih _ (isFullTree_treeSet 6 st t _ hf)
      · exact ih _ (isFullTree_treeSet 6 st t 0 hf)
    | ccx c1 c2 t =>
      simp only [execRevTree]
      cases (wGet st t ^^^ (wGet st c1 &&& wGet st c2) == 0)
      · exact ih _ (isFullTree_treeSet 6 st t _ hf)
      · exact ih _ (isFullTree_treeSet 6 st t 0 hf)

theorem execRevStages_preserves_full (stages : List (List RevGate)) (st : WireTree) (hf : IsFullTree 6 st) :
    IsFullTree 6 (execRevStages stages st) := by
  induction stages generalizing st with
  | nil => exact hf
  | cons blk rest ih =>
    exact ih _ (execRevTree_preserves_full blk st hf)

theorem execRevSliced_congr (ops : List RevGate) (f g : Nat → Nat)
    (hwf : ops.all (RevGate.wellFormed 64) = true)
    (hfg : ∀ q, q < 64 → f q = g q) :
    ∀ w, w < 64 → execRevSliced ops f w = execRevSliced ops g w := by
  induction ops generalizing f g with
  | nil => exact hfg
  | cons op rest ih =>
    have hsplit := (Bool.and_eq_true _ _).mp hwf
    apply ih (stepRevSliced f op) (stepRevSliced g op) hsplit.2
    intro q hq
    cases op with
    | cx c t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hc : c < 64 := of_decide_eq_true hw2.1
      have ht : t < 64 := of_decide_eq_true hw2.2
      simp only [stepRevSliced]
      cases (q == t)
      · exact hfg q hq
      · simp only [↓reduceIte, hfg t ht, hfg c hc]
    | ccx c1 c2 t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hw3 := (Bool.and_eq_true _ _).mp hw2.1
      have hw4 := (Bool.and_eq_true _ _).mp hw3.1
      have hw5 := (Bool.and_eq_true _ _).mp hw4.1
      have hc1 : c1 < 64 := of_decide_eq_true hw5.1
      have hc2 : c2 < 64 := of_decide_eq_true hw5.2
      have ht : t < 64 := of_decide_eq_true hw4.2
      simp only [stepRevSliced]
      cases (q == t)
      · exact hfg q hq
      · simp only [↓reduceIte, hfg t ht, hfg c1 hc1, hfg c2 hc2]

theorem execRevTree_if_zero (rest : List RevGate) (st : WireTree) (t v : Nat) :
    (if (v == 0) = true then execRevTree rest (wSet st t 0) else execRevTree rest (wSet st t v)) =
    execRevTree rest (wSet st t v) := by
  cases hv : (v == 0) with
  | true =>
    have hz : v = 0 := nat_eq_of_beq hv
    rw [hz]
    rfl
  | false => rfl

/-- Exact equivalence between fast `WireTree` execution `execRevTree` and functional `execRevSliced`
    on all 64 wire slots (`0 Classical.choice`). -/
theorem wGet_execRevTree (ops : List RevGate) (st : WireTree)
    (hf : IsFullTree 6 st)
    (hwf : ops.all (RevGate.wellFormed 64) = true) :
    ∀ w, w < 64 → wGet (execRevTree ops st) w = execRevSliced ops (wGet st) w := by
  induction ops generalizing st with
  | nil =>
    intro w _
    rfl
  | cons op rest ih =>
    intro w hw
    have hsplit := (Bool.and_eq_true _ _).mp hwf
    cases op with
    | cx c t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have ht : t < 64 := of_decide_eq_true hw2.2
      simp only [execRevTree]
      rw [execRevTree_if_zero]
      have hst' : IsFullTree 6 (wSet st t (wGet st t ^^^ wGet st c)) :=
        isFullTree_treeSet 6 st t _ hf
      rw [ih _ hst' hsplit.2 w hw]
      exact execRevSliced_congr rest _ _ hsplit.2 (fun q hq => wGet_wSet st t _ q hf ht hq) w hw
    | ccx c1 c2 t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hw3 := (Bool.and_eq_true _ _).mp hw2.1
      have hw4 := (Bool.and_eq_true _ _).mp hw3.1
      have ht : t < 64 := of_decide_eq_true hw4.2
      simp only [execRevTree]
      rw [execRevTree_if_zero]
      have hst' : IsFullTree 6 (wSet st t (wGet st t ^^^ (wGet st c1 &&& wGet st c2))) :=
        isFullTree_treeSet 6 st t _ hf
      rw [ih _ hst' hsplit.2 w hw]
      exact execRevSliced_congr rest _ _ hsplit.2 (fun q hq => wGet_wSet st t _ q hf ht hq) w hw

theorem execRevSliced_append (a b : List RevGate) (st : Nat → Nat) :
    execRevSliced (a ++ b) st = execRevSliced b (execRevSliced a st) := by
  unfold execRevSliced
  exact List.foldl_append

theorem all_wellFormed_append (a b : List RevGate) (n : Nat) :
    (a ++ b).all (RevGate.wellFormed n) = (a.all (RevGate.wellFormed n) && b.all (RevGate.wellFormed n)) :=
  List.all_append

theorem all_wellFormed_flatten (stages : List (List RevGate)) (n : Nat)
    (h : stages.all (fun blk => blk.all (RevGate.wellFormed n)) = true) :
    stages.flatten.all (RevGate.wellFormed n) = true := by
  induction stages with
  | nil => rfl
  | cons b bs ihb =>
    have hs := (Bool.and_eq_true _ _).mp h
    simp only [List.flatten_cons, all_wellFormed_append, hs.1, Bool.true_and]
    exact ihb hs.2

theorem wGet_execRevStages (stages : List (List RevGate)) (st : WireTree)
    (hf : IsFullTree 6 st)
    (hwf : stages.all (fun blk => blk.all (RevGate.wellFormed 64)) = true) :
    ∀ w, w < 64 → wGet (execRevStages stages st) w = execRevSliced stages.flatten (wGet st) w := by
  induction stages generalizing st with
  | nil =>
    intro w _
    rfl
  | cons blk rest ih =>
    intro w hw
    have hsplit := (Bool.and_eq_true _ _).mp hwf
    have hmidFull := execRevTree_preserves_full blk st hf
    simp only [execRevStages, List.flatten_cons]
    rw [ih _ hmidFull hsplit.2 w hw, execRevSliced_append]
    exact execRevSliced_congr rest.flatten _ _ (all_wellFormed_flatten rest 64 hsplit.2)
      (wGet_execRevTree blk st hf hsplit.1) w hw

/-- **End-to-End `WireTree`-to-Scalar Soundness (`PROVED`, `0 Classical.choice`):**
    Executing staged reversible netlists on the depth-6 `WireTree` matches exact
    scalar gate-by-gate reversible semantics on every input bit `x` and every wire `w < 64`. -/
theorem execRevStages_testBit (stages : List (List RevGate)) (st : WireTree)
    (hf : IsFullTree 6 st)
    (hwf : stages.all (fun blk => blk.all (RevGate.wellFormed 64)) = true)
    (x w : Nat) (hw : w < 64) :
    (wGet (execRevStages stages st) w).testBit x =
      execRevScalar stages.flatten (fun q => (wGet st q).testBit x) w := by
  rw [wGet_execRevStages stages st hf hwf w hw]
  exact execRevSliced_testBit stages.flatten (wGet st) x w

/-- Bit-sliced MBUC execution returning `(finalState, allPhaseChecksExact)`:
    For each `HMR q zWires czPairs`, checks that `state[q]` equals the exact XOR of all
    conditioned `Z` wires and `CZ` wire products across ALL `4,096` inputs, then resets `state[q] := 0`.
    Whenever `state[q] = phasePoly` on input `x`, for BOTH X-basis measurement outcomes `m ∈ {0, 1}`,
    the net kicked-back phase `m * (state[q] ^^^ phasePoly)` is identically `0` (`(-1)^0 = +1`). -/
def xorWiresStrict (st : WireTree) : List Nat → Nat → Nat
  | [], acc => acc
  | w :: ws, acc =>
      let v := acc ^^^ wGet st w
      if v == 0 then xorWiresStrict st ws 0 else xorWiresStrict st ws v

def xorCZPairsStrict (st : WireTree) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (a, b) :: ps, acc =>
      let v := acc ^^^ (wGet st a &&& wGet st b)
      if v == 0 then xorCZPairsStrict st ps 0 else xorCZPairsStrict st ps v

def execMBUCTreeAux : List MBUCOp → WireTree → Bool → WireTree × Bool
  | [], st, ok => (st, ok)
  | .cx c t :: rest, st, ok =>
      let v := wGet st t ^^^ wGet st c
      if v == 0 then execMBUCTreeAux rest (wSet st t 0) ok
      else execMBUCTreeAux rest (wSet st t v) ok
  | .ccx c1 c2 t :: rest, st, ok =>
      let v := wGet st t ^^^ (wGet st c1 &&& wGet st c2)
      if v == 0 then execMBUCTreeAux rest (wSet st t 0) ok
      else execMBUCTreeAux rest (wSet st t v) ok
  | .hmr q zs czs :: rest, st, ok =>
      let zPoly := xorWiresStrict st zs 0
      let czPoly := xorCZPairsStrict st czs zPoly
      if wGet st q == czPoly then
        execMBUCTreeAux rest (wSet st q 0) ok
      else
        execMBUCTreeAux rest (wSet st q 0) false

def execMBUCTree (ops : List MBUCOp) (st : WireTree) : WireTree × Bool :=
  execMBUCTreeAux ops st true

/-- Exact bit-level `F_2`-bilinear evaluation of `tower12Mul` on `4,096`-bit wire trees. -/
def tower12MulBitSliced (st : WireTree) (xOff yOff : Nat) : WireTree :=
  (List.range 12).foldl (fun acc i =>
    let xi := wGet st (xOff + i)
    (List.range 12).foldl (fun acc2 j =>
      let prodMask := xi &&& wGet st (yOff + j)
      let coeff := tower12Mul (1 <<< i) (1 <<< j)
      (List.range 12).foldl (fun acc3 k =>
        if coeff.testBit k then
          wSet acc3 k (wGet acc3 k ^^^ prodMask)
        else acc3) acc2) acc) (mkZeroTree 6)

/-! ## Section 4: Closed-Form Exact `4,096`-Input Bit-Sliced Initial State (`42` Qubits) -/

/-- Closed-form `4,096`-bit truth-table `Nat` for input wire `i ∈ 0..11`:
    bit `x` is `1` iff `(x >>> i) &&& 1 == 1` for `x ∈ 0..4095`.
    Computed in `O(1)` GMP arithmetic via exact geometric-series division (zero recursion). -/
def inputWireMask4096 (bitPos : Nat) : Nat :=
  let half := 1 <<< bitPos
  let period := half <<< 1
  (((1 <<< 4096) - 1) / ((1 <<< period) - 1)) * ((1 <<< half) - 1) <<< half

/-- `4,096`-bit mask of all `4,095` nonzero inputs (`0xFFF...FFFE`, bit 0 is 0, bits 1..4095 are 1). -/
def nonzeroMask4096 : Nat := ((1 <<< 4096) - 1) - 1

def initState42 : WireTree :=
  (List.range 12).foldl (fun st i => wSet st i (inputWireMask4096 i)) (mkZeroTree 6)

/-! ## Section 5: The Exact 6-Stage `66`-Toffoli Forward Netlist and `0`-Toffoli MBUC Reverse Netlist -/

def stage1Norm15T : List RevGate := [
  .cx 0 12,
  .cx 1 12,
  .cx 7 12,
  .cx 1 13,
  .cx 6 13,
  .cx 4 14,
  .cx 5 14,
  .cx 11 14,
  .cx 5 15,
  .cx 10 15,
  .cx 2 16,
  .cx 3 16,
  .cx 4 16,
  .cx 5 16,
  .cx 9 16,
  .cx 11 16,
  .cx 3 17,
  .cx 5 17,
  .cx 8 17,
  .cx 10 17,
  .cx 14 15,
  .ccx 0 6 14,
  .cx 14 15,
  .ccx 1 7 14,
  .cx 1 0,
  .cx 7 6,
  .ccx 0 6 15,
  .cx 7 6,
  .cx 1 0,
  .cx 2 0,
  .cx 4 0,
  .cx 8 6,
  .cx 10 6,
  .cx 12 13,
  .cx 12 16,
  .cx 12 17,
  .ccx 0 6 12,
  .cx 12 17,
  .cx 12 16,
  .cx 12 13,
  .cx 10 6,
  .cx 8 6,
  .cx 4 0,
  .cx 2 0,
  .cx 3 1,
  .cx 5 1,
  .cx 9 7,
  .cx 11 7,
  .cx 12 16,
  .ccx 1 7 12,
  .cx 12 16,
  .cx 11 7,
  .cx 9 7,
  .cx 5 1,
  .cx 3 1,
  .cx 1 0,
  .cx 2 0,
  .cx 3 0,
  .cx 4 0,
  .cx 5 0,
  .cx 7 6,
  .cx 8 6,
  .cx 9 6,
  .cx 10 6,
  .cx 11 6,
  .cx 13 17,
  .ccx 0 6 13,
  .cx 13 17,
  .cx 11 6,
  .cx 10 6,
  .cx 9 6,
  .cx 8 6,
  .cx 7 6,
  .cx 5 0,
  .cx 4 0,
  .cx 3 0,
  .cx 2 0,
  .cx 1 0,
  .cx 3 0,
  .cx 4 0,
  .cx 5 0,
  .cx 9 6,
  .cx 10 6,
  .cx 11 6,
  .cx 12 13,
  .cx 12 14,
  .cx 12 16,
  .ccx 0 6 12,
  .cx 12 16,
  .cx 12 14,
  .cx 12 13,
  .cx 11 6,
  .cx 10 6,
  .cx 9 6,
  .cx 5 0,
  .cx 4 0,
  .cx 3 0,
  .cx 2 1,
  .cx 3 1,
  .cx 4 1,
  .cx 8 7,
  .cx 9 7,
  .cx 10 7,
  .cx 12 15,
  .cx 12 17,
  .ccx 1 7 12,
  .cx 12 17,
  .cx 12 15,
  .cx 10 7,
  .cx 9 7,
  .cx 8 7,
  .cx 4 1,
  .cx 3 1,
  .cx 2 1,
  .cx 1 0,
  .cx 2 0,
  .cx 5 0,
  .cx 7 6,
  .cx 8 6,
  .cx 11 6,
  .cx 13 14,
  .cx 13 15,
  .cx 13 16,
  .cx 13 17,
  .ccx 0 6 13,
  .cx 13 17,
  .cx 13 16,
  .cx 13 15,
  .cx 13 14,
  .cx 11 6,
  .cx 8 6,
  .cx 7 6,
  .cx 5 0,
  .cx 2 0,
  .cx 1 0,
  .cx 2 0,
  .cx 3 0,
  .cx 5 0,
  .cx 8 6,
  .cx 9 6,
  .cx 11 6,
  .cx 12 13,
  .cx 12 15,
  .cx 12 17,
  .ccx 0 6 12,
  .cx 12 17,
  .cx 12 15,
  .cx 12 13,
  .cx 11 6,
  .cx 9 6,
  .cx 8 6,
  .cx 5 0,
  .cx 3 0,
  .cx 2 0,
  .cx 2 1,
  .cx 4 1,
  .cx 5 1,
  .cx 8 7,
  .cx 10 7,
  .cx 11 7,
  .cx 12 14,
  .cx 12 15,
  .cx 12 16,
  .cx 12 17,
  .ccx 1 7 12,
  .cx 12 17,
  .cx 12 16,
  .cx 12 15,
  .cx 12 14,
  .cx 11 7,
  .cx 10 7,
  .cx 8 7,
  .cx 5 1,
  .cx 4 1,
  .cx 2 1,
  .cx 1 0,
  .cx 3 0,
  .cx 4 0,
  .cx 7 6,
  .cx 9 6,
  .cx 10 6,
  .cx 13 14,
  .cx 13 16,
  .ccx 0 6 13,
  .cx 13 16,
  .cx 13 14,
  .cx 10 6,
  .cx 9 6,
  .cx 7 6,
  .cx 4 0,
  .cx 3 0,
  .cx 1 0,
  .cx 16 17,
  .ccx 4 10 16,
  .cx 16 17,
  .ccx 5 11 16,
  .cx 5 4,
  .cx 11 10,
  .ccx 4 10 17
]

def stage2M3_6T : List RevGate := [
  .cx 11 10,
  .cx 5 4,
  .cx 15 16,
  .cx 16 15,
  .cx 15 16,
  .cx 14 15,
  .cx 15 14,
  .cx 14 15,
  .cx 13 15,
  .cx 15 13,
  .cx 13 15,
  .cx 12 18,
  .cx 15 18,
  .cx 14 19,
  .cx 17 19,
  .cx 13 20,
  .cx 14 20,
  .cx 16 20,
  .cx 17 20,
  .cx 18 19,
  .cx 18 20,
  .ccx 12 15 18,
  .cx 18 20,
  .cx 18 19,
  .cx 18 20,
  .ccx 13 16 18,
  .cx 18 20,
  .ccx 14 17 18,
  .cx 13 12,
  .cx 16 15,
  .ccx 12 15 19,
  .cx 16 15,
  .cx 13 12,
  .cx 14 12,
  .cx 17 15,
  .ccx 12 15 20,
  .cx 17 15,
  .cx 14 12,
  .cx 14 13,
  .cx 17 16,
  .cx 18 19,
  .ccx 13 16 18
]

def stage3M3Inv3T : List RevGate := [
  .cx 18 19,
  .cx 17 16,
  .cx 14 13,
  .cx 18 21,
  .cx 19 21,
  .cx 20 21,
  .cx 20 22,
  .cx 19 23,
  .cx 20 23,
  .ccx 18 19 22,
  .ccx 18 20 23,
  .ccx 19 20 21
]

def stage4NInv12T : List RevGate := [
  .cx 15 12,
  .cx 16 13,
  .cx 17 14,
  .cx 24 25,
  .cx 24 26,
  .ccx 12 21 24,
  .cx 24 26,
  .cx 24 25,
  .cx 24 26,
  .ccx 13 22 24,
  .cx 24 26,
  .ccx 14 23 24,
  .cx 13 12,
  .cx 22 21,
  .ccx 12 21 25,
  .cx 22 21,
  .cx 13 12,
  .cx 14 12,
  .cx 23 21,
  .ccx 12 21 26,
  .cx 23 21,
  .cx 14 12,
  .cx 14 13,
  .cx 23 22,
  .cx 24 25,
  .ccx 13 22 24,
  .cx 24 25,
  .cx 23 22,
  .cx 14 13,
  .cx 27 28,
  .cx 27 29,
  .ccx 15 21 27,
  .cx 27 29,
  .cx 27 28,
  .cx 27 29,
  .ccx 16 22 27,
  .cx 27 29,
  .ccx 17 23 27,
  .cx 16 15,
  .cx 22 21,
  .ccx 15 21 28,
  .cx 22 21,
  .cx 16 15,
  .cx 17 15,
  .cx 23 21,
  .ccx 15 21 29,
  .cx 23 21,
  .cx 17 15,
  .cx 17 16,
  .cx 23 22,
  .cx 27 28,
  .ccx 16 22 27
]

def stage5aSpInvLo15T : List RevGate := [
  .cx 27 28,
  .cx 23 22,
  .cx 17 16,
  .cx 15 12,
  .cx 16 13,
  .cx 17 14,
  .cx 27 28,
  .cx 28 27,
  .cx 27 28,
  .cx 26 28,
  .cx 28 26,
  .cx 26 28,
  .cx 25 26,
  .cx 26 25,
  .cx 25 26,
  .cx 6 0,
  .cx 7 1,
  .cx 8 2,
  .cx 9 3,
  .cx 10 4,
  .cx 11 5,
  .cx 32 33,
  .ccx 0 24 32,
  .cx 32 33,
  .ccx 1 25 32,
  .cx 1 0,
  .cx 25 24,
  .ccx 0 24 33,
  .cx 25 24,
  .cx 1 0,
  .cx 2 0,
  .cx 4 0,
  .cx 26 24,
  .cx 28 24,
  .cx 30 31,
  .cx 30 34,
  .cx 30 35,
  .ccx 0 24 30,
  .cx 30 35,
  .cx 30 34,
  .cx 30 31,
  .cx 28 24,
  .cx 26 24,
  .cx 4 0,
  .cx 2 0,
  .cx 3 1,
  .cx 5 1,
  .cx 27 25,
  .cx 29 25,
  .cx 30 34,
  .ccx 1 25 30,
  .cx 30 34,
  .cx 29 25,
  .cx 27 25,
  .cx 5 1,
  .cx 3 1,
  .cx 1 0,
  .cx 2 0,
  .cx 3 0,
  .cx 4 0,
  .cx 5 0,
  .cx 25 24,
  .cx 26 24,
  .cx 27 24,
  .cx 28 24,
  .cx 29 24,
  .cx 31 35,
  .ccx 0 24 31,
  .cx 31 35,
  .cx 29 24,
  .cx 28 24,
  .cx 27 24,
  .cx 26 24,
  .cx 25 24,
  .cx 5 0,
  .cx 4 0,
  .cx 3 0,
  .cx 2 0,
  .cx 1 0,
  .cx 3 0,
  .cx 4 0,
  .cx 5 0,
  .cx 27 24,
  .cx 28 24,
  .cx 29 24,
  .cx 30 31,
  .cx 30 32,
  .cx 30 34,
  .ccx 0 24 30,
  .cx 30 34,
  .cx 30 32,
  .cx 30 31,
  .cx 29 24,
  .cx 28 24,
  .cx 27 24,
  .cx 5 0,
  .cx 4 0,
  .cx 3 0,
  .cx 2 1,
  .cx 3 1,
  .cx 4 1,
  .cx 26 25,
  .cx 27 25,
  .cx 28 25,
  .cx 30 33,
  .cx 30 35,
  .ccx 1 25 30,
  .cx 30 35,
  .cx 30 33,
  .cx 28 25,
  .cx 27 25,
  .cx 26 25,
  .cx 4 1,
  .cx 3 1,
  .cx 2 1,
  .cx 1 0,
  .cx 2 0,
  .cx 5 0,
  .cx 25 24,
  .cx 26 24,
  .cx 29 24,
  .cx 31 32,
  .cx 31 33,
  .cx 31 34,
  .cx 31 35,
  .ccx 0 24 31,
  .cx 31 35,
  .cx 31 34,
  .cx 31 33,
  .cx 31 32,
  .cx 29 24,
  .cx 26 24,
  .cx 25 24,
  .cx 5 0,
  .cx 2 0,
  .cx 1 0,
  .cx 2 0,
  .cx 3 0,
  .cx 5 0,
  .cx 26 24,
  .cx 27 24,
  .cx 29 24,
  .cx 30 31,
  .cx 30 33,
  .cx 30 35,
  .ccx 0 24 30,
  .cx 30 35,
  .cx 30 33,
  .cx 30 31,
  .cx 29 24,
  .cx 27 24,
  .cx 26 24,
  .cx 5 0,
  .cx 3 0,
  .cx 2 0,
  .cx 2 1,
  .cx 4 1,
  .cx 5 1,
  .cx 26 25,
  .cx 28 25,
  .cx 29 25,
  .cx 30 32,
  .cx 30 33,
  .cx 30 34,
  .cx 30 35,
  .ccx 1 25 30,
  .cx 30 35,
  .cx 30 34,
  .cx 30 33,
  .cx 30 32,
  .cx 29 25,
  .cx 28 25,
  .cx 26 25,
  .cx 5 1,
  .cx 4 1,
  .cx 2 1,
  .cx 1 0,
  .cx 3 0,
  .cx 4 0,
  .cx 25 24,
  .cx 27 24,
  .cx 28 24,
  .cx 31 32,
  .cx 31 34,
  .ccx 0 24 31,
  .cx 31 34,
  .cx 31 32,
  .cx 28 24,
  .cx 27 24,
  .cx 25 24,
  .cx 4 0,
  .cx 3 0,
  .cx 1 0,
  .cx 34 35,
  .ccx 4 28 34,
  .cx 34 35,
  .ccx 5 29 34,
  .cx 5 4,
  .cx 29 28,
  .ccx 4 28 35
]

def stage5bSpInvHi15T : List RevGate := [
  .cx 29 28,
  .cx 5 4,
  .cx 38 39,
  .ccx 6 24 38,
  .cx 38 39,
  .ccx 7 25 38,
  .cx 7 6,
  .cx 25 24,
  .ccx 6 24 39,
  .cx 25 24,
  .cx 7 6,
  .cx 8 6,
  .cx 10 6,
  .cx 26 24,
  .cx 28 24,
  .cx 36 37,
  .cx 36 40,
  .cx 36 41,
  .ccx 6 24 36,
  .cx 36 41,
  .cx 36 40,
  .cx 36 37,
  .cx 28 24,
  .cx 26 24,
  .cx 10 6,
  .cx 8 6,
  .cx 9 7,
  .cx 11 7,
  .cx 27 25,
  .cx 29 25,
  .cx 36 40,
  .ccx 7 25 36,
  .cx 36 40,
  .cx 29 25,
  .cx 27 25,
  .cx 11 7,
  .cx 9 7,
  .cx 7 6,
  .cx 8 6,
  .cx 9 6,
  .cx 10 6,
  .cx 11 6,
  .cx 25 24,
  .cx 26 24,
  .cx 27 24,
  .cx 28 24,
  .cx 29 24,
  .cx 37 41,
  .ccx 6 24 37,
  .cx 37 41,
  .cx 29 24,
  .cx 28 24,
  .cx 27 24,
  .cx 26 24,
  .cx 25 24,
  .cx 11 6,
  .cx 10 6,
  .cx 9 6,
  .cx 8 6,
  .cx 7 6,
  .cx 9 6,
  .cx 10 6,
  .cx 11 6,
  .cx 27 24,
  .cx 28 24,
  .cx 29 24,
  .cx 36 37,
  .cx 36 38,
  .cx 36 40,
  .ccx 6 24 36,
  .cx 36 40,
  .cx 36 38,
  .cx 36 37,
  .cx 29 24,
  .cx 28 24,
  .cx 27 24,
  .cx 11 6,
  .cx 10 6,
  .cx 9 6,
  .cx 8 7,
  .cx 9 7,
  .cx 10 7,
  .cx 26 25,
  .cx 27 25,
  .cx 28 25,
  .cx 36 39,
  .cx 36 41,
  .ccx 7 25 36,
  .cx 36 41,
  .cx 36 39,
  .cx 28 25,
  .cx 27 25,
  .cx 26 25,
  .cx 10 7,
  .cx 9 7,
  .cx 8 7,
  .cx 7 6,
  .cx 8 6,
  .cx 11 6,
  .cx 25 24,
  .cx 26 24,
  .cx 29 24,
  .cx 37 38,
  .cx 37 39,
  .cx 37 40,
  .cx 37 41,
  .ccx 6 24 37,
  .cx 37 41,
  .cx 37 40,
  .cx 37 39,
  .cx 37 38,
  .cx 29 24,
  .cx 26 24,
  .cx 25 24,
  .cx 11 6,
  .cx 8 6,
  .cx 7 6,
  .cx 8 6,
  .cx 9 6,
  .cx 11 6,
  .cx 26 24,
  .cx 27 24,
  .cx 29 24,
  .cx 36 37,
  .cx 36 39,
  .cx 36 41,
  .ccx 6 24 36,
  .cx 36 41,
  .cx 36 39,
  .cx 36 37,
  .cx 29 24,
  .cx 27 24,
  .cx 26 24,
  .cx 11 6,
  .cx 9 6,
  .cx 8 6,
  .cx 8 7,
  .cx 10 7,
  .cx 11 7,
  .cx 26 25,
  .cx 28 25,
  .cx 29 25,
  .cx 36 38,
  .cx 36 39,
  .cx 36 40,
  .cx 36 41,
  .ccx 7 25 36,
  .cx 36 41,
  .cx 36 40,
  .cx 36 39,
  .cx 36 38,
  .cx 29 25,
  .cx 28 25,
  .cx 26 25,
  .cx 11 7,
  .cx 10 7,
  .cx 8 7,
  .cx 7 6,
  .cx 9 6,
  .cx 10 6,
  .cx 25 24,
  .cx 27 24,
  .cx 28 24,
  .cx 37 38,
  .cx 37 40,
  .ccx 6 24 37,
  .cx 37 40,
  .cx 37 38,
  .cx 28 24,
  .cx 27 24,
  .cx 25 24,
  .cx 10 6,
  .cx 9 6,
  .cx 7 6,
  .cx 40 41,
  .ccx 10 28 40,
  .cx 40 41,
  .ccx 11 29 40,
  .cx 11 10,
  .cx 29 28,
  .ccx 10 28 41,
  .cx 29 28,
  .cx 11 10,
  .cx 6 0,
  .cx 7 1,
  .cx 8 2,
  .cx 9 3,
  .cx 10 4,
  .cx 11 5
]

def forwardInv66Stages : List (List RevGate) := [
  stage1Norm15T,
  stage2M3_6T,
  stage3M3Inv3T,
  stage4NInv12T,
  stage5aSpInvLo15T,
  stage5bSpInvHi15T
]

def reverseMBUC0TNetlist : List MBUCOp := [
  .cx 6 0,
  .cx 7 1,
  .cx 8 2,
  .cx 9 3,
  .cx 10 4,
  .cx 11 5,
  .hmr 36 [] [(6, 24), (7, 25), (8, 28), (9, 29), (10, 26), (11, 27)],
  .hmr 37 [] [(6, 25), (7, 24), (7, 25), (8, 29), (9, 28), (9, 29), (10, 27), (11, 26), (11, 27)],
  .hmr 38 [] [(6, 26), (7, 27), (8, 24), (8, 28), (9, 25), (9, 29), (10, 26), (10, 28), (11, 27), (11, 29)],
  .hmr 39 [] [(6, 27), (7, 26), (7, 27), (8, 25), (8, 29), (9, 24), (9, 25), (9, 28), (9, 29), (10, 27), (10, 29), (11, 26), (11, 27), (11, 28), (11, 29)],
  .hmr 40 [] [(6, 28), (7, 29), (8, 26), (9, 27), (10, 24), (10, 28), (11, 25), (11, 29)],
  .hmr 41 [] [(6, 29), (7, 28), (7, 29), (8, 27), (9, 26), (9, 27), (10, 25), (10, 29), (11, 24), (11, 25), (11, 28), (11, 29)],
  .hmr 30 [] [(0, 24), (1, 25), (2, 28), (3, 29), (4, 26), (5, 27)],
  .hmr 31 [] [(0, 25), (1, 24), (1, 25), (2, 29), (3, 28), (3, 29), (4, 27), (5, 26), (5, 27)],
  .hmr 32 [] [(0, 26), (1, 27), (2, 24), (2, 28), (3, 25), (3, 29), (4, 26), (4, 28), (5, 27), (5, 29)],
  .hmr 33 [] [(0, 27), (1, 26), (1, 27), (2, 25), (2, 29), (3, 24), (3, 25), (3, 28), (3, 29), (4, 27), (4, 29), (5, 26), (5, 27), (5, 28), (5, 29)],
  .hmr 34 [] [(0, 28), (1, 29), (2, 26), (3, 27), (4, 24), (4, 28), (5, 25), (5, 29)],
  .hmr 35 [] [(0, 29), (1, 28), (1, 29), (2, 27), (3, 26), (3, 27), (4, 25), (4, 29), (5, 24), (5, 25), (5, 28), (5, 29)],
  .cx 6 0,
  .cx 7 1,
  .cx 8 2,
  .cx 9 3,
  .cx 10 4,
  .cx 11 5,
  .cx 27 28,
  .cx 28 27,
  .cx 27 28,
  .cx 26 27,
  .cx 27 26,
  .cx 26 27,
  .cx 25 27,
  .cx 27 25,
  .cx 25 27,
  .cx 15 12,
  .cx 16 13,
  .cx 17 14,
  .hmr 27 [] [(15, 21), (16, 23), (17, 22)],
  .hmr 28 [] [(15, 22), (16, 21), (16, 23), (17, 22), (17, 23)],
  .hmr 29 [] [(15, 23), (16, 22), (17, 21), (17, 23)],
  .hmr 24 [] [(12, 21), (13, 23), (14, 22)],
  .hmr 25 [] [(12, 22), (13, 21), (13, 23), (14, 22), (14, 23)],
  .hmr 26 [] [(12, 23), (13, 22), (14, 21), (14, 23)],
  .cx 15 12,
  .cx 16 13,
  .cx 17 14,
  .hmr 21 [18, 19, 20] [(19, 20)],
  .hmr 22 [20] [(18, 19)],
  .hmr 23 [19, 20] [(18, 20)],
  .cx 12 18,
  .cx 15 18,
  .cx 14 19,
  .cx 17 19,
  .cx 13 20,
  .cx 14 20,
  .cx 16 20,
  .cx 17 20,
  .hmr 18 [] [(12, 15), (13, 17), (14, 16)],
  .hmr 19 [] [(12, 16), (13, 15), (13, 17), (14, 16), (14, 17)],
  .hmr 20 [] [(12, 17), (13, 16), (14, 15), (14, 17)],
  .cx 15 16,
  .cx 16 15,
  .cx 15 16,
  .cx 14 16,
  .cx 16 14,
  .cx 14 16,
  .cx 13 14,
  .cx 14 13,
  .cx 13 14,
  .cx 0 12,
  .cx 1 12,
  .cx 7 12,
  .cx 1 13,
  .cx 6 13,
  .cx 4 14,
  .cx 5 14,
  .cx 11 14,
  .cx 5 15,
  .cx 10 15,
  .cx 2 16,
  .cx 3 16,
  .cx 4 16,
  .cx 5 16,
  .cx 9 16,
  .cx 11 16,
  .cx 3 17,
  .cx 5 17,
  .cx 8 17,
  .cx 10 17,
  .hmr 12 [] [(0, 6), (1, 7), (2, 10), (3, 11), (4, 8), (5, 9)],
  .hmr 13 [] [(0, 7), (1, 6), (1, 7), (2, 11), (3, 10), (3, 11), (4, 9), (5, 8), (5, 9)],
  .hmr 14 [] [(0, 8), (1, 9), (2, 6), (2, 10), (3, 7), (3, 11), (4, 8), (4, 10), (5, 9), (5, 11)],
  .hmr 15 [] [(0, 9), (1, 8), (1, 9), (2, 7), (2, 11), (3, 6), (3, 7), (3, 10), (3, 11), (4, 9), (4, 11), (5, 8), (5, 9), (5, 10), (5, 11)],
  .hmr 16 [] [(0, 10), (1, 11), (2, 8), (3, 9), (4, 6), (4, 10), (5, 7), (5, 11)],
  .hmr 17 [] [(0, 11), (1, 10), (1, 11), (2, 9), (3, 8), (3, 9), (4, 7), (4, 11), (5, 6), (5, 7), (5, 10), (5, 11)]
]

def totalForwardToffolis : Nat :=
  forwardInv66Stages.foldl (fun acc blk => acc + countToffolisRev blk) 0

def totalForwardGates : Nat :=
  forwardInv66Stages.foldl (fun acc blk => acc + blk.length) 0

def allForwardStagesWellFormed : Bool :=
  forwardInv66Stages.all (fun blk => blk.all (RevGate.wellFormed 42))

/-! ## Section 6: Constructive Range, Scalar-Congruence, and End-to-End Semantic Bridges -/

theorem all_list_sound {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true → ∀ a, a ∈ xs → p a = true
  | [], _, _, hmem => False.elim (List.not_mem_nil hmem)
  | y :: ys, hall, a, hmem => by
    have hs := (Bool.and_eq_true _ _).mp hall
    cases hmem with
    | head => exact hs.1
    | tail _ hm => exact all_list_sound p ys hs.2 a hm

theorem mem_range_of_lt {x n : Nat} (h : x < n) : x ∈ List.range n :=
  List.mem_range.mpr h

theorem all_range_sound (n : Nat) (p : Nat → Bool)
    (h : (List.range n).all p = true) :
    ∀ x : Nat, x < n → p x = true :=
  fun x hx => all_list_sound p (List.range n) h x (mem_range_of_lt hx)

theorem isFullTree_initState42 : IsFullTree 6 initState42 := by
  unfold initState42
  have step : ∀ (xs : List Nat) (st : WireTree),
      IsFullTree 6 st →
      IsFullTree 6 (xs.foldl (fun s i => wSet s i (inputWireMask4096 i)) st) := by
    intro xs
    induction xs with
    | nil => intro st hf; exact hf
    | cons y ys ih =>
      intro st hf
      exact ih _ (isFullTree_treeSet 6 st y _ hf)
  exact step (List.range 12) (mkZeroTree 6) (isFullTree_mkZeroTree 6)

theorem wGet_mkZeroTree (d w : Nat) : treeGet d (mkZeroTree d) w = 0 := by
  induction d with
  | zero => rfl
  | succ d' ih =>
    simp only [mkZeroTree, treeGet]
    cases w.testBit d' <;> exact ih

theorem wGet_initState42_high (q : Nat) (hq12 : 12 ≤ q) (hq64 : q < 64) :
    wGet initState42 q = 0 := by
  unfold initState42
  have step : ∀ (xs : List Nat) (st : WireTree),
      IsFullTree 6 st →
      (∀ i, i ∈ xs → i < 12) →
      wGet st q = 0 →
      wGet (xs.foldl (fun s i => wSet s i (inputWireMask4096 i)) st) q = 0 := by
    intro xs
    induction xs with
    | nil => intro st _ _ hz; exact hz
    | cons y ys ih =>
      intro st hf hlt hz
      have hy12 : y < 12 := hlt y (List.mem_cons_self ..)
      have hy64 : y < 64 := Nat.lt_trans hy12 (by decide)
      have hne : q ≠ y := Nat.ne_of_gt (Nat.lt_of_lt_of_le hy12 hq12)
      have hst' : IsFullTree 6 (wSet st y (inputWireMask4096 y)) :=
        isFullTree_treeSet 6 st y _ hf
      have hz' : wGet (wSet st y (inputWireMask4096 y)) q = 0 := by
        rw [wGet_wSet st y _ q hf hy64 hq64, nat_beq_false_of_ne hne]
        exact hz
      exact ih _ hst' (fun i hi => hlt i (List.mem_cons_of_mem y hi)) hz'
  exact step (List.range 12) (mkZeroTree 6) (isFullTree_mkZeroTree 6)
    (fun i hi => List.mem_range.mp hi) (wGet_mkZeroTree 6 q)

/-- Depth-`d` binary-tree range checker `∀ x ∈ [base, base + 2^d), p x = true`
    (max recursion depth = `d` = 12 for 4,096 inputs, avoiding deep WHNF stacks). -/
def checkPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, base => p base
  | d + 1, base => checkPow2 p d base && checkPow2 p d (base + (1 <<< d))

theorem checkPow2_sound (p : Nat → Bool) :
    ∀ d base : Nat, checkPow2 p d base = true →
      ∀ x : Nat, base ≤ x → x < base + 2 ^ d → p x = true
  | 0, base, h, x, hge, hlt => by
    have heq : x = base := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge
    rw [heq]
    exact h
  | d + 1, base, h, x, hge, hlt => by
    have hs := (Bool.and_eq_true _ _).mp h
    have hshift : (1 <<< d) = 2 ^ d := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases hcmp : decide (x < base + 2 ^ d) with
    | true =>
      exact checkPow2_sound p d base hs.1 x hge (of_decide_eq_true hcmp)
    | false =>
      have hge2 : base + 2 ^ d ≤ x := Nat.le_of_not_lt (of_decide_eq_false hcmp)
      have hlt2 : x < (base + 2 ^ d) + 2 ^ d := by
        rw [Nat.add_assoc, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
        exact hlt
      rw [hshift] at hs
      exact checkPow2_sound p d (base + 2 ^ d) hs.2 x hge2 hlt2

theorem checkBelow4096_sound (p : Nat → Bool) (h : checkPow2 p 12 0 = true) :
    ∀ x : Nat, x < 4096 → p x = true := by
  intro x hx
  exact checkPow2_sound p 12 0 h x (Nat.zero_le x) (by simpa using hx)

def checkInitState42LowBits : Bool :=
  (List.range 12).all (fun q =>
    let wq := wGet initState42 q
    checkPow2 (fun x => wq.testBit x == x.testBit q) 12 0)

theorem initState42_low_ok : checkInitState42LowBits = true := rfl

theorem bool_eq_of_beq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a with
  | false =>
    cases b with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true h)
  | true =>
    cases b with
    | false => exact False.elim (Bool.false_ne_true h)
    | true => rfl

/-- Canonical scalar initial state for input `x ∈ 0..4095` on 42 qubits (clean ancillas `12..41 = false`). -/
def scalarInit42 (x : Nat) : Nat → Bool :=
  fun q => if q < 12 then x.testBit q else false

/-- Constructive decoding of `initState42`: bit `x` of wire `q < 64` in `initState42` equals
    `scalarInit42 x q` for EVERY `x < 4096` and EVERY `q < 64` (`0 Classical.choice`). -/
theorem initState42_testBit (x q : Nat) (hx : x < 4096) (hq : q < 64) :
    (wGet initState42 q).testBit x = scalarInit42 x q := by
  unfold scalarInit42
  cases hlt : decide (q < 12) with
  | true =>
    have hq12 : q < 12 := of_decide_eq_true hlt
    simp only [hq12, ↓reduceIte]
    have hqOk := all_range_sound 12 _ initState42_low_ok q hq12
    have hxOk := checkBelow4096_sound _ hqOk x hx
    exact bool_eq_of_beq hxOk
  | false =>
    have hnot : ¬ (q < 12) := of_decide_eq_false hlt
    have hge : 12 ≤ q := Nat.le_of_not_lt hnot
    simp only [hnot, ↓reduceIte]
    rw [wGet_initState42_high q hge hq]
    exact Nat.zero_testBit x

theorem execRevScalar_congr (ops : List RevGate) (f g : Nat → Bool)
    (hwf : ops.all (RevGate.wellFormed 64) = true)
    (hfg : ∀ q, q < 64 → f q = g q) :
    ∀ w, w < 64 → execRevScalar ops f w = execRevScalar ops g w := by
  induction ops generalizing f g with
  | nil => exact hfg
  | cons op rest ih =>
    have hsplit := (Bool.and_eq_true _ _).mp hwf
    apply ih (stepRevScalar f op) (stepRevScalar g op) hsplit.2
    intro q hq
    cases op with
    | cx c t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hc : c < 64 := of_decide_eq_true hw2.1
      have ht : t < 64 := of_decide_eq_true hw2.2
      simp only [stepRevScalar]
      cases (q == t)
      · exact hfg q hq
      · simp only [↓reduceIte, hfg t ht, hfg c hc]
    | ccx c1 c2 t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hw3 := (Bool.and_eq_true _ _).mp hw2.1
      have hw4 := (Bool.and_eq_true _ _).mp hw3.1
      have hw5 := (Bool.and_eq_true _ _).mp hw4.1
      have hc1 : c1 < 64 := of_decide_eq_true hw5.1
      have hc2 : c2 < 64 := of_decide_eq_true hw5.2
      have ht : t < 64 := of_decide_eq_true hw4.2
      simp only [stepRevScalar]
      cases (q == t)
      · exact hfg q hq
      · simp only [↓reduceIte, hfg t ht, hfg c1 hc1, hfg c2 hc2]

/-- Assemble a 12-bit `Nat` from 12 consecutive scalar wires `off..off+11` (zero list allocation). -/
def bits12Scalar (st : Nat → Bool) (off : Nat) : Nat :=
  (if st (off + 0)  then 1    else 0) |||
  (if st (off + 1)  then 2    else 0) |||
  (if st (off + 2)  then 4    else 0) |||
  (if st (off + 3)  then 8    else 0) |||
  (if st (off + 4)  then 16   else 0) |||
  (if st (off + 5)  then 32   else 0) |||
  (if st (off + 6)  then 64   else 0) |||
  (if st (off + 7)  then 128  else 0) |||
  (if st (off + 8)  then 256  else 0) |||
  (if st (off + 9)  then 512  else 0) |||
  (if st (off + 10) then 1024 else 0) |||
  (if st (off + 11) then 2048 else 0)

theorem bits12Scalar_congr (f g : Nat → Bool) (off : Nat)
    (h : ∀ b, b < 12 → f (off + b) = g (off + b)) :
    bits12Scalar f off = bits12Scalar g off := by
  unfold bits12Scalar
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
      h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide)]

/-- Fast pre-extracted 12-wire bit reader (avoids WireTree walks inside 4,096-input loops). -/
def bits12Words (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 x : Nat) : Nat :=
  (if w0.testBit x  then 1    else 0) |||
  (if w1.testBit x  then 2    else 0) |||
  (if w2.testBit x  then 4    else 0) |||
  (if w3.testBit x  then 8    else 0) |||
  (if w4.testBit x  then 16   else 0) |||
  (if w5.testBit x  then 32   else 0) |||
  (if w6.testBit x  then 64   else 0) |||
  (if w7.testBit x  then 128  else 0) |||
  (if w8.testBit x  then 256  else 0) |||
  (if w9.testBit x  then 512  else 0) |||
  (if w10.testBit x then 1024 else 0) |||
  (if w11.testBit x then 2048 else 0)

theorem bits12Words_eq_bits12Scalar (st : WireTree) (x : Nat) :
    bits12Words (wGet st 30) (wGet st 31) (wGet st 32) (wGet st 33)
                (wGet st 34) (wGet st 35) (wGet st 36) (wGet st 37)
                (wGet st 38) (wGet st 39) (wGet st 40) (wGet st 41) x =
      bits12Scalar (fun w => (wGet st w).testBit x) 30 := rfl

/-- Scalar single-input classical MBUC step and phase-polynomial verification predicate:
    at each `HMR q zs czs`, checks `st q == xor(z_wires) xor xor(cz_pairs)` and resets wire `q` to `false`. -/
def evalMBUCPolyScalar (st : Nat → Bool) (zs : List Nat) (czs : List (Nat × Nat)) : Bool :=
  let zVal := zs.foldl (fun acc w => xor acc (st w)) false
  czs.foldl (fun acc p => xor acc (st p.1 && st p.2)) zVal

def execMBUCScalarAux : List MBUCOp → (Nat → Bool) → Bool → (Nat → Bool) × Bool
  | [], st, ok => (st, ok)
  | .cx c t :: rest, st, ok =>
      execMBUCScalarAux rest (fun w => if w == t then xor (st t) (st c) else st w) ok
  | .ccx c1 c2 t :: rest, st, ok =>
      execMBUCScalarAux rest (fun w => if w == t then xor (st t) (st c1 && st c2) else st w) ok
  | .hmr q zs czs :: rest, st, ok =>
      let poly := evalMBUCPolyScalar st zs czs
      execMBUCScalarAux rest (fun w => if w == q then false else st w) (ok && (st q == poly))

def execMBUCScalar (ops : List MBUCOp) (st : Nat → Bool) : (Nat → Bool) × Bool :=
  execMBUCScalarAux ops st true

theorem xorWiresStrict_testBit (st : WireTree) (zs : List Nat) (acc x : Nat) :
    (xorWiresStrict st zs acc).testBit x =
      zs.foldl (fun a w => xor a ((wGet st w).testBit x)) (acc.testBit x) := by
  induction zs generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [xorWiresStrict, List.foldl_cons]
    cases hv : (acc ^^^ wGet st w == 0) with
    | true =>
      simp only [↓reduceIte]
      have hz : acc ^^^ wGet st w = 0 := nat_eq_of_beq hv
      rw [ih 0, ← hz, Nat.testBit_xor]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ^^^ wGet st w), Nat.testBit_xor]

theorem xorCZPairsStrict_testBit (st : WireTree) (czs : List (Nat × Nat)) (acc x : Nat) :
    (xorCZPairsStrict st czs acc).testBit x =
      czs.foldl (fun a p => xor a ((wGet st p.1).testBit x && (wGet st p.2).testBit x)) (acc.testBit x) := by
  induction czs generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [xorCZPairsStrict, List.foldl_cons]
    cases hv : (acc ^^^ (wGet st p.1 &&& wGet st p.2) == 0) with
    | true =>
      simp only [↓reduceIte]
      have hz : acc ^^^ (wGet st p.1 &&& wGet st p.2) = 0 := nat_eq_of_beq hv
      rw [ih 0, ← hz, Nat.testBit_xor, Nat.testBit_and]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ^^^ (wGet st p.1 &&& wGet st p.2)), Nat.testBit_xor, Nat.testBit_and]

theorem execMBUCTreeAux_false_sticky (ops : List MBUCOp) (st : WireTree) :
    (execMBUCTreeAux ops st false).2 = false := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | cx c t =>
      simp only [execMBUCTreeAux]
      cases (wGet st t ^^^ wGet st c == 0) <;> exact ih _
    | ccx c1 c2 t =>
      simp only [execMBUCTreeAux]
      cases (wGet st t ^^^ (wGet st c1 &&& wGet st c2) == 0) <;> exact ih _
    | hmr q zs czs =>
      simp only [execMBUCTreeAux]
      cases (wGet st q == xorCZPairsStrict st czs (xorWiresStrict st zs 0)) <;> exact ih _

theorem execMBUCScalarAux_congr (ops : List MBUCOp) (f g : Nat → Bool) (ok : Bool)
    (hwf : ops.all (MBUCOp.wellFormed 64) = true)
    (hfg : ∀ q, q < 64 → f q = g q) :
    (∀ w, w < 64 → (execMBUCScalarAux ops f ok).1 w = (execMBUCScalarAux ops g ok).1 w) ∧
    (execMBUCScalarAux ops f ok).2 = (execMBUCScalarAux ops g ok).2 := by
  induction ops generalizing f g ok with
  | nil => exact ⟨hfg, rfl⟩
  | cons op rest ih =>
    have hsplit := (Bool.and_eq_true _ _).mp hwf
    cases op with
    | cx c t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hc : c < 64 := of_decide_eq_true hw2.1
      have ht : t < 64 := of_decide_eq_true hw2.2
      apply ih _ _ ok hsplit.2
      intro q hq
      cases (q == t)
      · exact hfg q hq
      · simp only [↓reduceIte, hfg t ht, hfg c hc]
    | ccx c1 c2 t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hw3 := (Bool.and_eq_true _ _).mp hw2.1
      have hw4 := (Bool.and_eq_true _ _).mp hw3.1
      have hw5 := (Bool.and_eq_true _ _).mp hw4.1
      have hc1 : c1 < 64 := of_decide_eq_true hw5.1
      have hc2 : c2 < 64 := of_decide_eq_true hw5.2
      have ht : t < 64 := of_decide_eq_true hw4.2
      apply ih _ _ ok hsplit.2
      intro q hq
      cases (q == t)
      · exact hfg q hq
      · simp only [↓reduceIte, hfg t ht, hfg c1 hc1, hfg c2 hc2]
    | hmr q zs czs =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hq64 : q < 64 := of_decide_eq_true hw2.1
      have hzs : ∀ w, w ∈ zs → w < 64 := fun w hw => by
        have h1 := all_list_sound _ zs hw2.2 w hw
        exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h1).1
      have hczs : ∀ p, p ∈ czs → p.1 < 64 ∧ p.2 < 64 := fun p hp => by
        have h1 := all_list_sound _ czs hw1.2 p hp
        have h2 := ((Bool.and_eq_true _ _).mp h1).1
        have h3 := ((Bool.and_eq_true _ _).mp h2).1
        have h4 := ((Bool.and_eq_true _ _).mp h3).1
        have h5 := (Bool.and_eq_true _ _).mp h4
        exact ⟨of_decide_eq_true h5.1, of_decide_eq_true h5.2⟩
      have hzEq : ∀ (xs : List Nat) (acc : Bool), (∀ w, w ∈ xs → w < 64) →
          xs.foldl (fun a w => xor a (f w)) acc = xs.foldl (fun a w => xor a (g w)) acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons u us ihu =>
          intro acc hu
          have hu64 := hu u (List.mem_cons_self ..)
          simp only [List.foldl_cons, hfg u hu64]
          exact ihu _ (fun w hw => hu w (List.mem_cons_of_mem u hw))
      have hczEq : ∀ (ps : List (Nat × Nat)) (acc : Bool), (∀ p, p ∈ ps → p.1 < 64 ∧ p.2 < 64) →
          ps.foldl (fun a p => xor a (f p.1 && f p.2)) acc = ps.foldl (fun a p => xor a (g p.1 && g p.2)) acc := by
        intro ps
        induction ps with
        | nil => intro acc _; rfl
        | cons pr prs ihp =>
          intro acc hpr
          have hpr64 := hpr pr (List.mem_cons_self ..)
          simp only [List.foldl_cons, hfg pr.1 hpr64.1, hfg pr.2 hpr64.2]
          exact ihp _ (fun p hp => hpr p (List.mem_cons_of_mem pr hp))
      have hpoly : evalMBUCPolyScalar f zs czs = evalMBUCPolyScalar g zs czs := by
        unfold evalMBUCPolyScalar
        rw [hzEq zs false hzs]
        exact hczEq czs _ hczs
      simp only [execMBUCScalarAux, hfg q hq64, hpoly]
      apply ih _ _ (ok && (g q == evalMBUCPolyScalar g zs czs)) hsplit.2
      intro w hw
      cases (w == q)
      · exact hfg w hw
      · rfl

/-- Constructive bit-slice MBUC soundness (`0 Classical.choice`):
    if bit-sliced `execMBUCTree ops st` succeeds (`snd = true`) on a full depth-6 `WireTree`
    with well-formed `< 64` ops, then for EVERY input `x`, scalar MBUC execution succeeds
    (every `HMR` phase polynomial cancels identically) and its final wire bits match `wGet`. -/
theorem execMBUCTree_sound (ops : List MBUCOp) (st : WireTree)
    (hf : IsFullTree 6 st)
    (hwf : ops.all (MBUCOp.wellFormed 64) = true)
    (hok : (execMBUCTree ops st).2 = true) (x : Nat) :
    (execMBUCScalar ops (fun q => (wGet st q).testBit x)).2 = true ∧
    (∀ w, w < 64 →
      (execMBUCScalar ops (fun q => (wGet st q).testBit x)).1 w =
        (wGet (execMBUCTree ops st).1 w).testBit x) := by
  unfold execMBUCTree execMBUCScalar at *
  induction ops generalizing st with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons op rest ih =>
    have hsplit := (Bool.and_eq_true _ _).mp hwf
    cases op with
    | cx c t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have ht : t < 64 := of_decide_eq_true hw2.2
      have htreeEq :
          execMBUCTreeAux (.cx c t :: rest) st true =
          execMBUCTreeAux rest (wSet st t (wGet st t ^^^ wGet st c)) true := by
        simp only [execMBUCTreeAux]
        cases hv : (wGet st t ^^^ wGet st c == 0) with
        | true => simp only [↓reduceIte]; rw [nat_eq_of_beq hv]
        | false => rfl
      rw [htreeEq] at hok ⊢
      have hf' := isFullTree_treeSet 6 st t (wGet st t ^^^ wGet st c) hf
      have ⟨hph, hst⟩ := ih _ hf' hsplit.2 hok
      have hcg := execMBUCScalarAux_congr rest
        (fun w => if w == t then xor ((wGet st t).testBit x) ((wGet st c).testBit x) else (wGet st w).testBit x)
        (fun w => (wGet (wSet st t (wGet st t ^^^ wGet st c)) w).testBit x)
        true hsplit.2 (fun q hq => by
          rw [wGet_wSet st t _ q hf ht hq]
          cases (q == t)
          · rfl
          · simp only [↓reduceIte, Nat.testBit_xor])
      exact ⟨by simp only [execMBUCScalarAux]; rw [hcg.2]; exact hph,
             fun w hw => by simp only [execMBUCScalarAux]; rw [hcg.1 w hw]; exact hst w hw⟩
    | ccx c1 c2 t =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hw3 := (Bool.and_eq_true _ _).mp hw2.1
      have hw4 := (Bool.and_eq_true _ _).mp hw3.1
      have ht : t < 64 := of_decide_eq_true hw4.2
      have htreeEq :
          execMBUCTreeAux (.ccx c1 c2 t :: rest) st true =
          execMBUCTreeAux rest (wSet st t (wGet st t ^^^ (wGet st c1 &&& wGet st c2))) true := by
        simp only [execMBUCTreeAux]
        cases hv : (wGet st t ^^^ (wGet st c1 &&& wGet st c2) == 0) with
        | true => simp only [↓reduceIte]; rw [nat_eq_of_beq hv]
        | false => rfl
      rw [htreeEq] at hok ⊢
      have hf' := isFullTree_treeSet 6 st t (wGet st t ^^^ (wGet st c1 &&& wGet st c2)) hf
      have ⟨hph, hst⟩ := ih _ hf' hsplit.2 hok
      have hcg := execMBUCScalarAux_congr rest
        (fun w => if w == t then xor ((wGet st t).testBit x) ((wGet st c1).testBit x && (wGet st c2).testBit x) else (wGet st w).testBit x)
        (fun w => (wGet (wSet st t (wGet st t ^^^ (wGet st c1 &&& wGet st c2))) w).testBit x)
        true hsplit.2 (fun q hq => by
          rw [wGet_wSet st t _ q hf ht hq]
          cases (q == t)
          · rfl
          · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_and])
      exact ⟨by simp only [execMBUCScalarAux]; rw [hcg.2]; exact hph,
             fun w hw => by simp only [execMBUCScalarAux]; rw [hcg.1 w hw]; exact hst w hw⟩
    | hmr q zs czs =>
      have hw1 := (Bool.and_eq_true _ _).mp hsplit.1
      have hw2 := (Bool.and_eq_true _ _).mp hw1.1
      have hq64 : q < 64 := of_decide_eq_true hw2.1
      simp only [execMBUCTreeAux] at hok ⊢
      cases hmatch : (wGet st q == xorCZPairsStrict st czs (xorWiresStrict st zs 0)) with
      | false =>
        rw [hmatch] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        rw [execMBUCTreeAux_false_sticky] at hok
        exact False.elim (Bool.false_ne_true hok)
      | true =>
        rw [hmatch] at hok
        simp only [↓reduceIte] at hok ⊢
        have hqEq : wGet st q = xorCZPairsStrict st czs (xorWiresStrict st zs 0) := nat_eq_of_beq hmatch
        have hbitEq : (wGet st q).testBit x = evalMBUCPolyScalar (fun w => (wGet st w).testBit x) zs czs := by
          rw [hqEq, xorCZPairsStrict_testBit, xorWiresStrict_testBit, Nat.zero_testBit]
          rfl
        have hbeqTrue : ((wGet st q).testBit x == evalMBUCPolyScalar (fun w => (wGet st w).testBit x) zs czs) = true := by
          rw [hbitEq]
          cases evalMBUCPolyScalar (fun w => (wGet st w).testBit x) zs czs <;> rfl
        have hf' := isFullTree_treeSet 6 st q 0 hf
        have ⟨hph, hst⟩ := ih _ hf' hsplit.2 hok
        have hcg := execMBUCScalarAux_congr rest
          (fun w => if w == q then false else (wGet st w).testBit x)
          (fun w => (wGet (wSet st q 0) w).testBit x)
          true hsplit.2 (fun u hu => by
            rw [wGet_wSet st q 0 u hf hq64 hu]
            cases (u == q)
            · rfl
            · simp only [↓reduceIte, Nat.zero_testBit])
        simp only [execMBUCScalarAux, hbeqTrue, Bool.true_and]
        exact ⟨by rw [hcg.2]; exact hph, fun w hw => by rw [hcg.1 w hw]; exact hst w hw⟩

/-! ## Section 7: Exhaustive `4,096`-Input Certificates and Quantified Semantic Theorems (`0 Classical.choice`) -/

def checkBijectionAll4096 : Bool :=
  checkPow2 (fun x =>
    towerToPoly (polyToTower x) == x && polyToTower (towerToPoly x) == x) 12 0

/-- Exhaustive scalar postconditions evaluated directly on the kernel-reduced `WireTree` `st1`
    (with all 12 output words pre-extracted once, checked via depth-12 `checkPow2`):
      - input wires `0..11` equal `initState42` (checked in O(1) GMP equality),
      - for every `x ∈ 0..4095`: `0 -> 0`, `tower12Mul x y = 1`, AND
        `poly12Mul (towerToPoly x) (towerToPoly y) = 1`. -/
def verifyForward66ScalarAll4096 : Bool :=
  let st0 := initState42
  let st1 := execRevStages forwardInv66Stages st0
  let inEq := (List.range 12).all (fun b => wGet st1 b == wGet st0 b)
  let o0  := wGet st1 30
  let o1  := wGet st1 31
  let o2  := wGet st1 32
  let o3  := wGet st1 33
  let o4  := wGet st1 34
  let o5  := wGet st1 35
  let o6  := wGet st1 36
  let o7  := wGet st1 37
  let o8  := wGet st1 38
  let o9  := wGet st1 39
  let o10 := wGet st1 40
  let o11 := wGet st1 41
  let invAll := checkPow2 (fun x =>
    let y := bits12Words o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 x
    if x == 0 then y == 0
    else tower12Mul x y == 1 && poly12Mul (towerToPoly x) (towerToPoly y) == 1) 12 0
  inEq && invAll

def verifyForward66All4096 : Bool :=
  let st0 := initState42
  let st1 := execRevStages forwardInv66Stages st0
  let inputsPreserved :=
    (List.range 12).all (fun i => wGet st1 i == wGet st0 i)
  let zeroMapsToZero :=
    (List.range 12).all (fun i => !(wGet st1 (30 + i)).testBit 0)
  let prodTree := tower12MulBitSliced st1 0 30
  let prodBit0Exact := (wGet prodTree 0 == nonzeroMask4096)
  let prodHighBitsZero :=
    (List.range 11).all (fun k => wGet prodTree (k + 1) == 0)
  inputsPreserved && zeroMapsToZero && prodBit0Exact && prodHighBitsZero

def verifyRoundtripMBUCAll4096 : Bool :=
  let st0 := initState42
  let stMid := execRevStages forwardInv66Stages st0
  let (stEnd, allPhasesCancel) := execMBUCTree reverseMBUC0TNetlist stMid
  let inputsIntact :=
    (List.range 12).all (fun i => wGet stEnd i == wGet st0 i)
  let allAncillasClean :=
    (List.range 30).all (fun k => wGet stEnd (12 + k) == 0)
  allPhasesCancel && inputsIntact && allAncillasClean

set_option maxHeartbeats 1600000 in
theorem verifyForward66ScalarAll4096_ok : verifyForward66ScalarAll4096 = true := rfl

theorem verifyRoundtripMBUCAll4096_ok : verifyRoundtripMBUCAll4096 = true := rfl

theorem forwardStages_wf64 :
    forwardInv66Stages.all (fun blk => blk.all (RevGate.wellFormed 64)) = true := by decide

theorem reverseMBUC_wf64 :
    reverseMBUC0TNetlist.all (MBUCOp.wellFormed 64) = true := by decide

/-- **Composite Tower Isomorphism & Field Laws (`PROVED (Lean 4.34.1 kernel)`, `0 Classical.choice`):**
    The composite tower `GF(((2^2)^3)^2)` satisfies exact field multiplication laws
    (identity `1`, commutativity on all `144` basis pairs, associativity on all `1,728` basis triples)
    and is ring-isomorphic to `GF(2)[a] / (a^12 + a^6 + a^4 + a + 1)` (`0x1053`)
    via `mPolyToTowerCols` / `mTowerToPolyCols`. -/
theorem gf212_tower_isomorphism_and_field_laws :
    checkTowerBasisFieldLaws = true := rfl

set_option maxHeartbeats 800000 in
/-- **Exhaustive `4,096`-Element Basis Bijection (`PROVED (Lean 4.34.1 kernel)`, `0 Classical.choice`):**
    `polyToTower` and `towerToPoly` are mutual inverses on every `x < 4096`. -/
theorem gf212_bijection_all4096 :
    ∀ x : Nat, x < 4096 →
      towerToPoly (polyToTower x) = x ∧ polyToTower (towerToPoly x) = x := by
  have hAll : checkBijectionAll4096 = true := rfl
  intro x hx
  have h1 := checkBelow4096_sound _ hAll x hx
  have hs := (Bool.and_eq_true _ _).mp h1
  exact ⟨nat_eq_of_beq hs.1, nat_eq_of_beq hs.2⟩

/-- **Exact `66`-Toffoli Budget and Well-Formedness (`PROVED (Lean 4.34.1 kernel)`, `0 Classical.choice`):**
    The compiled 6-stage forward `GF(2^12)` tower-basis inverter netlist (`694` reversible gates
    on `42` wires) has stage Toffoli counts `15 + 6 + 3 + 12 + 15 + 15 = 66`, exact gate-level
    well-formedness on `42` wires, exact reverse MBUC Toffoli count `= 0`, and outward-rounded
    reduction `totalForwardToffolis * 47727 < 315 * 10000` (`> 4.7727x` vs the `CITED` `315`-Toffoli
    baseline). Linear basis-change CNOTs (`0` Toffolis) are accounted separately in the manuscript. -/
theorem forward_66_toffoli_budget_and_wellformedness :
    countToffolisRev stage1Norm15T = 15 ∧
    countToffolisRev stage2M3_6T = 6 ∧
    countToffolisRev stage3M3Inv3T = 3 ∧
    countToffolisRev stage4NInv12T = 12 ∧
    countToffolisRev stage5aSpInvLo15T = 15 ∧
    countToffolisRev stage5bSpInvHi15T = 15 ∧
    totalForwardToffolis = 66 ∧
    totalForwardGates = 694 ∧
    countToffolisMBUC reverseMBUC0TNetlist = 0 ∧
    allForwardStagesWellFormed = true ∧
    forwardInv66Stages.all (fun blk => blk.all (RevGate.wellFormed 64)) = true ∧
    reverseMBUC0TNetlist.all (MBUCOp.wellFormed 42) = true ∧
    totalForwardToffolis * 47727 < 315 * 10000 := by
  have hTot : totalForwardToffolis = 66 := rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hTot, rfl, rfl, rfl, forwardStages_wf64, rfl, ?_⟩
  rw [hTot]
  decide

/-- **End-to-End Semantic `4,096`-Input Inverter Correctness (`PROVED (Lean 4.34.1 kernel)`, `0 Classical.choice`):**
    Composes `execRevStages_testBit`, `initState42_testBit`, `execRevScalar_congr`, and
    `verifyForward66ScalarAll4096_ok` to prove directly on gate-by-gate scalar semantics
    `execRevScalar forwardInv66Stages.flatten (scalarInit42 x)` that for EVERY `x < 4096`:
      1. all `12` input wires `0..11` are preserved identically (`finalSt b = x.testBit b`),
      2. `x = 0 -> invOut = 0`,
      3. `x ≠ 0 -> tower12Mul x invOut = 1` (exact inverse in `GF(((2^2)^3)^2)`), AND
      4. `x ≠ 0 -> poly12Mul (towerToPoly x) (towerToPoly invOut) = 1` (exact inverse in `0x1053` basis). -/
theorem forward66_semantic_correctness :
    ∀ x : Nat, x < 4096 →
      let finalSt := execRevScalar forwardInv66Stages.flatten (scalarInit42 x)
      let invOut := bits12Scalar finalSt 30
      (∀ b : Nat, b < 12 → finalSt b = x.testBit b) ∧
      (x = 0 → invOut = 0) ∧
      (x ≠ 0 → tower12Mul x invOut = 1) ∧
      (x ≠ 0 → poly12Mul (towerToPoly x) (towerToPoly invOut) = 1) := by
  intro x hx
  have hAll := verifyForward66ScalarAll4096_ok
  unfold verifyForward66ScalarAll4096 at hAll
  dsimp only at hAll
  have hSplit := (Bool.and_eq_true _ _).mp hAll
  have hInEq := hSplit.1
  have hInvAll := hSplit.2
  have hRow := checkBelow4096_sound _ hInvAll x hx
  have hWireEq : ∀ w, w < 64 →
      (wGet (execRevStages forwardInv66Stages initState42) w).testBit x =
        execRevScalar forwardInv66Stages.flatten (scalarInit42 x) w := by
    intro w hw
    rw [execRevStages_testBit forwardInv66Stages initState42 isFullTree_initState42 forwardStages_wf64 x w hw]
    exact execRevScalar_congr forwardInv66Stages.flatten
      (fun q => (wGet initState42 q).testBit x) (scalarInit42 x)
      (all_wellFormed_flatten forwardInv66Stages 64 forwardStages_wf64)
      (fun q hq => initState42_testBit x q hx hq) w hw
  have hBitsEq :
      bits12Words
        (wGet (execRevStages forwardInv66Stages initState42) 30)
        (wGet (execRevStages forwardInv66Stages initState42) 31)
        (wGet (execRevStages forwardInv66Stages initState42) 32)
        (wGet (execRevStages forwardInv66Stages initState42) 33)
        (wGet (execRevStages forwardInv66Stages initState42) 34)
        (wGet (execRevStages forwardInv66Stages initState42) 35)
        (wGet (execRevStages forwardInv66Stages initState42) 36)
        (wGet (execRevStages forwardInv66Stages initState42) 37)
        (wGet (execRevStages forwardInv66Stages initState42) 38)
        (wGet (execRevStages forwardInv66Stages initState42) 39)
        (wGet (execRevStages forwardInv66Stages initState42) 40)
        (wGet (execRevStages forwardInv66Stages initState42) 41) x =
      bits12Scalar (execRevScalar forwardInv66Stages.flatten (scalarInit42 x)) 30 := by
    rw [bits12Words_eq_bits12Scalar]
    exact bits12Scalar_congr _ _ 30 (fun b hb => hWireEq (30 + b) (Nat.lt_trans (Nat.add_lt_add_left hb 30) (by decide)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have hb64 : b < 64 := Nat.lt_trans hb (by decide)
    have hEqW := nat_eq_of_beq (all_range_sound 12 _ hInEq b hb)
    rw [← hWireEq b hb64, hEqW, initState42_testBit x b hx hb64]
    unfold scalarInit42
    simp only [hb, ↓reduceIte]
  · intro hx0
    rw [← hBitsEq]
    subst hx0
    exact nat_eq_of_beq hRow
  · intro hxne
    rw [← hBitsEq]
    have hbx : (x == 0) = false := nat_beq_false_of_ne hxne
    simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hRow
    exact nat_eq_of_beq ((Bool.and_eq_true _ _).mp hRow).1
  · intro hxne
    rw [← hBitsEq]
    have hbx : (x == 0) = false := nat_beq_false_of_ne hxne
    simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hRow
    exact nat_eq_of_beq ((Bool.and_eq_true _ _).mp hRow).2

/-- **End-to-End Classical MBUC Phase-Polynomial & Clean Ancilla Theorem
    (`PROVED (Lean 4.34.1 kernel)` for classical gate & phase-polynomial semantics;
    quantum Clifford phase-kickback bridge to all `4,096 * 2^30` trajectories is
    `PROVED (paper, quantum Clifford semantics, Jones 2013 / Gidney 2018)`):**
    For EVERY `x < 4096`, running `reverseMBUC0TNetlist` after `forwardInv66Stages` on `scalarInit42 x`:
      1. satisfies `state[q] = evalMBUCPolyScalar` at all `30` `HMR` gates (`snd = true`),
      2. preserves all `12` input wires `0..11` bit-for-bit, and
      3. restores all `30` ancilla wires `12..41` identically to `false` (`0` dirty ancillas). -/
theorem mbuc_semantic_classical_uncomputation :
    ∀ x : Nat, x < 4096 →
      let midSt := execRevScalar forwardInv66Stages.flatten (scalarInit42 x)
      let res := execMBUCScalar reverseMBUC0TNetlist midSt
      res.2 = true ∧
      (∀ b : Nat, b < 12 → res.1 b = x.testBit b) ∧
      (∀ k : Nat, k < 30 → res.1 (12 + k) = false) := by
  intro x hx
  have hAll := verifyRoundtripMBUCAll4096_ok
  unfold verifyRoundtripMBUCAll4096 at hAll
  dsimp only at hAll
  have hs1 := (Bool.and_eq_true _ _).mp hAll
  have hs2 := (Bool.and_eq_true _ _).mp hs1.1
  have hPhaseTree := hs2.1
  have hInputsTree := hs2.2
  have hAncTree := hs1.2
  have hMidFull : IsFullTree 6 (execRevStages forwardInv66Stages initState42) :=
    execRevStages_preserves_full forwardInv66Stages initState42 isFullTree_initState42
  have ⟨hScPhase, hScWires⟩ :=
    execMBUCTree_sound reverseMBUC0TNetlist
      (execRevStages forwardInv66Stages initState42) hMidFull reverseMBUC_wf64 hPhaseTree x
  unfold execMBUCScalar at hScPhase hScWires
  have hMidEq : ∀ q, q < 64 →
      execRevScalar forwardInv66Stages.flatten (scalarInit42 x) q =
        (wGet (execRevStages forwardInv66Stages initState42) q).testBit x := by
    intro q hq
    rw [execRevStages_testBit forwardInv66Stages initState42 isFullTree_initState42 forwardStages_wf64 x q hq]
    exact execRevScalar_congr forwardInv66Stages.flatten
      (scalarInit42 x) (fun u => (wGet initState42 u).testBit x)
      (all_wellFormed_flatten forwardInv66Stages 64 forwardStages_wf64)
      (fun u hu => (initState42_testBit x u hx hu).symm) q hq
  have hCg := execMBUCScalarAux_congr reverseMBUC0TNetlist
    (execRevScalar forwardInv66Stages.flatten (scalarInit42 x))
    (fun q => (wGet (execRevStages forwardInv66Stages initState42) q).testBit x)
    true reverseMBUC_wf64 hMidEq
  refine ⟨?_, ?_, ?_⟩
  · change (execMBUCScalarAux reverseMBUC0TNetlist _ true).2 = true
    rw [hCg.2]
    exact hScPhase
  · intro b hb
    have hb64 : b < 64 := Nat.lt_trans hb (by decide)
    change (execMBUCScalarAux reverseMBUC0TNetlist _ true).1 b = x.testBit b
    rw [hCg.1 b hb64, hScWires b hb64]
    have hEqEnd := nat_eq_of_beq (all_range_sound 12 _ hInputsTree b hb)
    rw [hEqEnd, initState42_testBit x b hx hb64]
    unfold scalarInit42
    simp only [hb, ↓reduceIte]
  · intro k hk
    have hk64 : 12 + k < 64 := Nat.lt_trans (Nat.add_lt_add_left hk 12) (by decide)
    change (execMBUCScalarAux reverseMBUC0TNetlist _ true).1 (12 + k) = false
    rw [hCg.1 (12 + k) hk64, hScWires (12 + k) hk64]
    have hZero := nat_eq_of_beq (all_range_sound 30 _ hAncTree k hk)
    rw [hZero]
    exact Nat.zero_testBit x

/-- **Exact Integer Resource Ratios (`PROVED` exact integer arithmetic; baseline `CITED`;
    `80`-Toffoli Chien-Forney `COMPUTED`; full `t = 35` Half-GCD schedule `CONJECTURED` / `OPEN`):**
      - Inverter Toffolis (derived from `totalForwardToffolis`): `315 / 66 > 4.7727`,
      - Streaming Chien-Forney: `351 / 80 = 4.3875` (`80 * 4095 = 327,600`),
      - Architectural projection ratio arithmetic (`Q=1893, T=5725461` vs `Q=1356, T=531612`):
        `(1893^2 * 5725461) / (1356^2 * 531612) > 20.989` (strictly rounded down from `20.989279...`;
        stronger public Benchmark II compilations exist outside this archive, e.g. `Q = 890, T = 367,993`). -/
theorem rs4095_architectural_score_ratios :
    315 * 10000 > totalForwardToffolis * 47727 ∧
    351 * 10000 = 80 * 43875 ∧
    80 * 4095 = 327600 ∧
    (1893 * 1893 * 5725461) * 1000 > (1356 * 1356 * 531612) * 20989 := by
  have hTot : totalForwardToffolis = 66 := rfl
  rw [hTot]
  decide

end QuantumDQIGF212Inverter
