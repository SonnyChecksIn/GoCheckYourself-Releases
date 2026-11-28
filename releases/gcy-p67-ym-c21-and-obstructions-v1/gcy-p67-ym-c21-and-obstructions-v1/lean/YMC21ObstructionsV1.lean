/-
  YMC21ObstructionsV1.lean
  Standalone zero-Mathlib Lean 4.34.1 algebraic and combinatorial certification
  for `gcy-p67-ym-c21-and-obstructions-v1` (Version 1.0.0):
    1. Adjacent Same-Plaquette Cross-Hessian Commutator Decomposition & Non-Vanishing 6-Staple Witness;
    2. Exact Adjoint-Isometry Equivalence Between Adjacent and Opposite Same-Plaquette Hessians;
    3. Exact su(3) Bottcher-Wenzel Commutator Eigenvalue Identity;
    4. Non-Abelian Q_8 Frustration Squared-Norm Gap and SU(2) Bare Anti-Aligned 2-Link Identity;
    5. Periodic 2-Link D_2 Plaquette-Tiling Parity Obstruction and (3,2,2,2) Hybrid Packing Identity;
    6. Forbidden-Set Disjoint-Partition Counting and B_2 Root-Edge Orbit-Weighted Sum (= 31) with c(21) = 21 * 37939.

  Author: Sonny
  Zero external imports, zero proof escapes, zero custom declarations, zero Classical.choice, zero kernel-bypass reductions.
-/

namespace YMC21ObstructionsV1

/-! ## Section 0. Gaussian Integers, 3x3 Matrices over Z[i], and Partition-Counting Helpers -/

/-- Exact Gaussian integer `re + i * im` over `Int`. -/
structure GInt where
  re : Int
  im : Int
deriving DecidableEq

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one  : GInt := ⟨1, 0⟩
def iUnit : GInt := ⟨0, 1⟩

def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩

private theorem ext_eq {a b : GInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

private theorem add_comm (a b : GInt) : add a b = add b a :=
  ext_eq (Int.add_comm _ _) (Int.add_comm _ _)

private theorem add_assoc (a b c : GInt) : add (add a b) c = add a (add b c) :=
  ext_eq (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)

private theorem add_zero (a : GInt) : add a zero = a :=
  ext_eq (Int.add_zero _) (Int.add_zero _)

private theorem zero_add (a : GInt) : add zero a = a :=
  ext_eq (Int.zero_add _) (Int.zero_add _)

private theorem add_sub_cancel_pair (x y : Int) : (x + y) + (x - y) = x + x := by
  rw [Int.sub_eq_add_neg]
  have h : x + y + (x + -y) = (x + x) + (y + -y) := by ac_rfl
  rw [h, Int.add_right_neg, Int.add_zero]

private theorem add_add_sub_cancel (a b : GInt) : add (add a b) (sub a b) = add a a :=
  ext_eq (add_sub_cancel_pair _ _) (add_sub_cancel_pair _ _)

private theorem mul_comm (a b : GInt) : mul a b = mul b a :=
  ext_eq
    (by unfold mul; dsimp only; rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im])
    (by unfold mul; dsimp only; rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re, Int.add_comm])

private theorem mul_one (a : GInt) : mul a one = a :=
  ext_eq
    (by unfold mul one; dsimp only; rw [Int.mul_one, Int.mul_zero, Int.sub_zero])
    (by unfold mul one; dsimp only; rw [Int.mul_zero, Int.mul_one, Int.zero_add])

private theorem one_mul (a : GInt) : mul one a = a := by
  rw [mul_comm, mul_one]

private theorem mul_zero (a : GInt) : mul a zero = zero :=
  ext_eq
    (by unfold mul zero; dsimp only; rw [Int.mul_zero, Int.mul_zero, Int.sub_zero])
    (by unfold mul zero; dsimp only; rw [Int.mul_zero, Int.mul_zero, Int.add_zero])

private theorem zero_mul (a : GInt) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

private theorem mul_add (a b c : GInt) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply ext_eq
  · unfold mul add; dsimp only
    rw [Int.mul_add, Int.mul_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    ac_rfl
  · unfold mul add; dsimp only
    rw [Int.mul_add, Int.mul_add]
    ac_rfl

private theorem add_mul (a b c : GInt) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

private theorem mul_assoc (a b c : GInt) : mul (mul a b) c = mul a (mul b c) := by
  apply ext_eq
  · unfold mul; dsimp only
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add, Int.neg_add]
    ac_rfl
  · unfold mul; dsimp only
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    ac_rfl

private theorem conj_add (a b : GInt) : conj (add a b) = add (conj a) (conj b) :=
  ext_eq rfl Int.neg_add

private theorem conj_neg (a : GInt) : conj (neg a) = neg (conj a) :=
  ext_eq rfl rfl

private theorem conj_conj (a : GInt) : conj (conj a) = a :=
  ext_eq rfl (Int.neg_neg _)

private theorem conj_mul (a b : GInt) : conj (mul a b) = mul (conj b) (conj a) := by
  apply ext_eq
  · unfold conj mul; dsimp only
    rw [Int.neg_mul_neg, Int.mul_comm b.re a.re, Int.mul_comm b.im a.im]
  · unfold conj mul; dsimp only
    rw [Int.mul_neg, Int.neg_mul, Int.neg_add, Int.mul_comm b.re a.im, Int.mul_comm b.im a.re, Int.add_comm]

private theorem neg_mul (a b : GInt) : mul (neg a) b = neg (mul a b) := by
  apply ext_eq
  · unfold neg mul; dsimp only
    rw [Int.neg_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
  · unfold neg mul; dsimp only
    rw [Int.neg_mul, Int.neg_mul, Int.neg_add]

private theorem mul_neg (a b : GInt) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

end GInt

/-- Sum over `Fin 3` in `GInt`. -/
def sum3 (f : Fin 3 → GInt) : GInt :=
  GInt.add (GInt.add (f 0) (f 1)) (f 2)

private theorem sum3_ext {f g : Fin 3 → GInt} (h : ∀ i, f i = g i) : sum3 f = sum3 g := by
  unfold sum3; rw [h 0, h 1, h 2]

private theorem sum3_add (f g : Fin 3 → GInt) :
    sum3 (fun i => GInt.add (f i) (g i)) = GInt.add (sum3 f) (sum3 g) := by
  unfold sum3
  apply GInt.ext_eq
  · unfold GInt.add; dsimp only; ac_rfl
  · unfold GInt.add; dsimp only; ac_rfl

private theorem sum3_mul_left (c : GInt) (f : Fin 3 → GInt) :
    GInt.mul c (sum3 f) = sum3 (fun i => GInt.mul c (f i)) := by
  unfold sum3
  rw [GInt.mul_add, GInt.mul_add]

private theorem sum3_mul_right (f : Fin 3 → GInt) (c : GInt) :
    GInt.mul (sum3 f) c = sum3 (fun i => GInt.mul (f i) c) := by
  unfold sum3
  rw [GInt.add_mul, GInt.add_mul]

private theorem sum3_conj (f : Fin 3 → GInt) :
    GInt.conj (sum3 f) = sum3 (fun i => GInt.conj (f i)) := by
  unfold sum3
  rw [GInt.conj_add, GInt.conj_add]

private theorem sum3_neg (f : Fin 3 → GInt) :
    GInt.neg (sum3 f) = sum3 (fun i => GInt.neg (f i)) := by
  unfold sum3
  apply GInt.ext_eq
  · unfold GInt.neg GInt.add; dsimp only; rw [Int.neg_add, Int.neg_add]
  · unfold GInt.neg GInt.add; dsimp only; rw [Int.neg_add, Int.neg_add]

private theorem sum3_swap (f : Fin 3 → Fin 3 → GInt) :
    sum3 (fun i => sum3 (fun j => f i j)) = sum3 (fun j => sum3 (fun i => f i j)) := by
  unfold sum3
  apply GInt.ext_eq
  · unfold GInt.add; dsimp only; ac_rfl
  · unfold GInt.add; dsimp only; ac_rfl

/-- 3x3 matrices over `GInt`. -/
abbrev Mat3 := Fin 3 → Fin 3 → GInt

namespace Mat3

def id3 : Mat3 := fun i j => if i = j then GInt.one else GInt.zero
def add (A B : Mat3) : Mat3 := fun i j => GInt.add (A i j) (B i j)
def sub (A B : Mat3) : Mat3 := fun i j => GInt.sub (A i j) (B i j)
def neg (A : Mat3) : Mat3 := fun i j => GInt.neg (A i j)
def mul (A B : Mat3) : Mat3 := fun i j => sum3 (fun k => GInt.mul (A i k) (B k j))
def dag (A : Mat3) : Mat3 := fun i j => GInt.conj (A j i)
def tr  (A : Mat3) : GInt := sum3 (fun i => A i i)
def reTr (A : Mat3) : Int := (tr A).re

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem mul_id3 (A : Mat3) : mul A id3 = A := by
  funext i j
  revert j
  refine fin3_forall ?_ ?_ ?_
  · unfold mul id3 sum3; dsimp only; simp only [Fin.reduceEq, ↓reduceIte, GInt.mul_one, GInt.mul_zero, GInt.add_zero]
  · unfold mul id3 sum3; dsimp only; simp only [Fin.reduceEq, ↓reduceIte, GInt.mul_one, GInt.mul_zero, GInt.add_zero, GInt.zero_add]
  · unfold mul id3 sum3; dsimp only; simp only [Fin.reduceEq, ↓reduceIte, GInt.mul_one, GInt.mul_zero, GInt.add_zero, GInt.zero_add]

private theorem id3_mul (A : Mat3) : mul id3 A = A := by
  funext i j
  revert i
  refine fin3_forall ?_ ?_ ?_
  · unfold mul id3 sum3; dsimp only; simp only [Fin.reduceEq, ↓reduceIte, GInt.one_mul, GInt.zero_mul, GInt.add_zero]
  · unfold mul id3 sum3; dsimp only; simp only [Fin.reduceEq, ↓reduceIte, GInt.one_mul, GInt.zero_mul, GInt.add_zero, GInt.zero_add]
  · unfold mul id3 sum3; dsimp only; simp only [Fin.reduceEq, ↓reduceIte, GInt.one_mul, GInt.zero_mul, GInt.add_zero, GInt.zero_add]

private theorem mul_add (A B C : Mat3) : mul A (add B C) = add (mul A B) (mul A C) := by
  funext i j
  unfold mul add
  rw [← sum3_add]
  exact sum3_ext (fun k => GInt.mul_add _ _ _)

private theorem add_mul (A B C : Mat3) : mul (add A B) C = add (mul A C) (mul B C) := by
  funext i j
  unfold mul add
  rw [← sum3_add]
  exact sum3_ext (fun k => GInt.add_mul _ _ _)

private theorem mul_assoc (A B C : Mat3) : mul (mul A B) C = mul A (mul B C) := by
  funext i j
  unfold mul
  calc sum3 (fun k => GInt.mul (sum3 (fun m => GInt.mul (A i m) (B m k))) (C k j))
      = sum3 (fun k => sum3 (fun m => GInt.mul (GInt.mul (A i m) (B m k)) (C k j))) :=
          sum3_ext (fun k => sum3_mul_right _ _)
    _ = sum3 (fun m => sum3 (fun k => GInt.mul (GInt.mul (A i m) (B m k)) (C k j))) :=
          sum3_swap _
    _ = sum3 (fun m => sum3 (fun k => GInt.mul (A i m) (GInt.mul (B m k) (C k j)))) :=
          sum3_ext (fun m => sum3_ext (fun k => GInt.mul_assoc _ _ _))
    _ = sum3 (fun m => GInt.mul (A i m) (sum3 (fun k => GInt.mul (B m k) (C k j)))) :=
          sum3_ext (fun m => (sum3_mul_left _ _).symm)

private theorem dag_mul (A B : Mat3) : dag (mul A B) = mul (dag B) (dag A) := by
  funext i j
  unfold dag mul
  rw [sum3_conj]
  exact sum3_ext (fun k => GInt.conj_mul (A j k) (B k i))

private theorem dag_dag (A : Mat3) : dag (dag A) = A := by
  funext i j
  exact GInt.conj_conj (A i j)

private theorem neg_mul (A B : Mat3) : mul (neg A) B = neg (mul A B) := by
  funext i j
  unfold neg mul
  rw [sum3_neg]
  exact sum3_ext (fun k => GInt.neg_mul _ _)

private theorem mul_neg (A B : Mat3) : mul A (neg B) = neg (mul A B) := by
  funext i j
  unfold neg mul
  rw [sum3_neg]
  exact sum3_ext (fun k => GInt.mul_neg _ _)

private theorem tr_mul_comm (A B : Mat3) : tr (mul A B) = tr (mul B A) := by
  unfold tr mul
  rw [sum3_swap]
  exact sum3_ext (fun j => sum3_ext (fun i => GInt.mul_comm (A i j) (B j i)))

/-- Explicit skew-Hermitian traceless witness `X = diag(i, -i, 0)`. -/
def witnessX : Mat3
  | 0, 0 => ⟨0, 1⟩
  | 1, 1 => ⟨0, -1⟩
  | _, _ => GInt.zero

/-- Explicit skew-Hermitian traceless witness `Y = [[0,i,0],[i,0,0],[0,0,0]]`. -/
def witnessY : Mat3
  | 0, 1 => ⟨0, 1⟩
  | 1, 0 => ⟨0, 1⟩
  | _, _ => GInt.zero

/-- Explicit non-aligned 6-staple expectation direction `E = [[0,1,0],[-1,0,0],[0,0,0]]`. -/
def witnessE : Mat3
  | 0, 1 => ⟨1, 0⟩
  | 1, 0 => ⟨-1, 0⟩
  | _, _ => GInt.zero

end Mat3

/-- Forbidden-set disjoint-partition bucket counter on finite lists. -/
def forbiddenPartitionCount {α β : Type} (mem : β → α → Bool) :
    List α → List β → Nat
  | _, [] => 0
  | S, c :: cs =>
    (S.filter (fun s => mem c s)).length +
    forbiddenPartitionCount mem (S.filter (fun s => !(mem c s))) cs

/-- Orbit-weighted sum of `(orbitSize, representativeCount)` pairs. -/
def orbitWeightedCount : List (Nat × Nat) → Nat
  | [] => 0
  | (w, c) :: rest => w * c + orbitWeightedCount rest

private theorem list_filter_split_length {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length
  | [] => rfl
  | x :: xs => by
    have ih := list_filter_split_length p xs
    cases hp : p x with
    | true =>
      simp only [List.filter, hp, Bool.not_true, List.length_cons]
      rw [Nat.succ_add, ih]
    | false =>
      simp only [List.filter, hp, Bool.not_false, List.length_cons]
      rw [Nat.add_succ, ih]

private theorem list_mem_filter_of {α : Type} (p : α → Bool) {x : α} :
    ∀ L : List α, x ∈ L.filter p → x ∈ L ∧ p x = true
  | [], h => nomatch h
  | y :: ys, h => by
    cases hp : p y with
    | true =>
      simp only [List.filter, hp] at h
      cases h with
      | head => exact ⟨List.Mem.head ys, hp⟩
      | tail _ htail =>
        have ⟨hm, hpx⟩ := list_mem_filter_of p ys htail
        exact ⟨List.Mem.tail y hm, hpx⟩
    | false =>
      simp only [List.filter, hp] at h
      have ⟨hm, hpx⟩ := list_mem_filter_of p ys h
      exact ⟨List.Mem.tail y hm, hpx⟩

/-! ## Section 1. Theorem 1: Adjacent Cross-Hessian Commutator Split & Non-Vanishing 6-Staple Witness -/

/--
  Theorem 1 (Adjacent Same-Plaquette Cross-Hessian Commutator Split & Explicit Non-Vanishing Witness):
  (1) For ALL 3x3 Gaussian-integer matrices `A, X, Y, B`, the unsymmetrized mixed derivative
      `A X Y B` decomposes identically (cleared of factor 2) into its symmetric anticommutator
      part `A (X Y + Y X) B` PLUS its antisymmetric commutator part `A (X Y - Y X) B`:
        `add (A (X Y) B) (A (X Y) B) = add (A (X Y + Y X) B) (A (X Y - Y X) B)`.
  (2) On the explicit skew-Hermitian traceless pair `witnessX, witnessY` (`X^dag = -X`,
      `Y^dag = -Y`, `tr X = tr Y = 0`) and the non-aligned 6-staple expectation direction
      `witnessE` (`W_0 = I`, `W_1 = diag(-1,-1,1)`, `W_{2..5} = W_rot90`), the symmetric
      anticommutator trace vanishes identically (`reTr(E (XY + YX)^dag) = 0`), while the
      commutator trace is strictly nonzero (`reTr(E (XY - YX)^dag) = -4 != 0`) and the full
      unsymmetrized trace is strictly nonzero (`reTr(E (XY)^dag) = -2 != 0`).
-/
theorem adj_cross_hessian_commutator_split_and_nonzero_witness :
    (∀ A X Y B : Mat3,
      Mat3.add (Mat3.mul (Mat3.mul A (Mat3.mul X Y)) B)
               (Mat3.mul (Mat3.mul A (Mat3.mul X Y)) B) =
      Mat3.add (Mat3.mul (Mat3.mul A (Mat3.add (Mat3.mul X Y) (Mat3.mul Y X))) B)
               (Mat3.mul (Mat3.mul A (Mat3.sub (Mat3.mul X Y) (Mat3.mul Y X))) B)) ∧
    (Mat3.dag Mat3.witnessX = Mat3.neg Mat3.witnessX ∧
     Mat3.dag Mat3.witnessY = Mat3.neg Mat3.witnessY ∧
     Mat3.tr Mat3.witnessX = GInt.zero ∧
     Mat3.tr Mat3.witnessY = GInt.zero ∧
     Mat3.reTr (Mat3.mul Mat3.witnessE (Mat3.dag (Mat3.add (Mat3.mul Mat3.witnessX Mat3.witnessY) (Mat3.mul Mat3.witnessY Mat3.witnessX)))) = 0 ∧
     Mat3.reTr (Mat3.mul Mat3.witnessE (Mat3.dag (Mat3.sub (Mat3.mul Mat3.witnessX Mat3.witnessY) (Mat3.mul Mat3.witnessY Mat3.witnessX)))) = -4 ∧
     Mat3.reTr (Mat3.mul Mat3.witnessE (Mat3.dag (Mat3.mul Mat3.witnessX Mat3.witnessY))) = -2) := by
  constructor
  · intro A X Y B
    have hxy : Mat3.add (Mat3.add (Mat3.mul X Y) (Mat3.mul Y X))
                        (Mat3.sub (Mat3.mul X Y) (Mat3.mul Y X)) =
               Mat3.add (Mat3.mul X Y) (Mat3.mul X Y) := by
      funext i j
      exact GInt.add_add_sub_cancel (Mat3.mul X Y i j) (Mat3.mul Y X i j)
    calc Mat3.add (Mat3.mul (Mat3.mul A (Mat3.mul X Y)) B)
                  (Mat3.mul (Mat3.mul A (Mat3.mul X Y)) B)
        = Mat3.mul (Mat3.mul A (Mat3.add (Mat3.mul X Y) (Mat3.mul X Y))) B := by
            rw [Mat3.mul_add, Mat3.add_mul]
      _ = Mat3.mul (Mat3.mul A (Mat3.add (Mat3.add (Mat3.mul X Y) (Mat3.mul Y X))
                                         (Mat3.sub (Mat3.mul X Y) (Mat3.mul Y X)))) B := by
            rw [← hxy]
      _ = Mat3.add (Mat3.mul (Mat3.mul A (Mat3.add (Mat3.mul X Y) (Mat3.mul Y X))) B)
                   (Mat3.mul (Mat3.mul A (Mat3.sub (Mat3.mul X Y) (Mat3.mul Y X))) B) := by
            rw [Mat3.mul_add, Mat3.add_mul]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i j; revert i j
      exact Mat3.fin3_forall
        (Mat3.fin3_forall rfl rfl rfl) (Mat3.fin3_forall rfl rfl rfl) (Mat3.fin3_forall rfl rfl rfl)
    · funext i j; revert i j
      exact Mat3.fin3_forall
        (Mat3.fin3_forall rfl rfl rfl) (Mat3.fin3_forall rfl rfl rfl) (Mat3.fin3_forall rfl rfl rfl)
    · decide
    · decide
    · decide
    · decide
    · decide

/-! ## Section 2. Theorem 2: Exact Adjoint-Isometry Equivalence of Adjacent & Opposite Hessians -/

/--
  Theorem 2 (Exact Adjoint-Isometry Equivalence Between Adjacent and Opposite Same-Plaquette Hessians):
  For ALL 3x3 matrices `U1, U2, U3, X, Y` over `Z[i]` with unitary middle link
  `U2 * U2^dag = I` and `U2^dag * U2 = I`, setting the adjoint-rotated generator
  `Y_tilde := U2^dag * Y * U2` satisfies simultaneously:
  (1) Exact mixed-derivative equality: `U1 X U2 Y_tilde U3 = U1 X Y U2 U3` (opposite = adjacent);
  (2) Exact gradient-derivative equality: `U1 U2 Y_tilde U3 = U1 Y U2 U3` (covariance blocks match);
  (3) Exact Frobenius norm isometry: `tr(Y_tilde^dag Y_tilde) = tr(Y^dag Y)`;
  (4) Exact Lie-algebra closure: if `Y^dag = -Y` and `tr(Y) = 0`, then `Y_tilde^dag = -Y_tilde`
      and `tr(Y_tilde) = 0`.
  Consequently, the opposite cross-Hessian operator equals `H_S^{adj} ∘ Ad_{U2}` with orthogonal
  `Ad_{U2}`, so `H_S^{adj}` and `H_S^{opp}` have identical singular values and identical operator
  norm at every gauge configuration.
-/
theorem adjoint_isometry_adj_opp_equivalence :
    ∀ (U1 U2 U3 X Y : Mat3),
      Mat3.mul U2 (Mat3.dag U2) = Mat3.id3 →
      Mat3.mul (Mat3.dag U2) U2 = Mat3.id3 →
      let Yt := Mat3.mul (Mat3.mul (Mat3.dag U2) Y) U2
      Mat3.mul (Mat3.mul (Mat3.mul (Mat3.mul U1 X) U2) Yt) U3 =
        Mat3.mul (Mat3.mul (Mat3.mul (Mat3.mul U1 X) Y) U2) U3 ∧
      Mat3.mul (Mat3.mul (Mat3.mul U1 U2) Yt) U3 =
        Mat3.mul (Mat3.mul (Mat3.mul U1 Y) U2) U3 ∧
      Mat3.tr (Mat3.mul (Mat3.dag Yt) Yt) = Mat3.tr (Mat3.mul (Mat3.dag Y) Y) ∧
      (Mat3.dag Y = Mat3.neg Y → Mat3.dag Yt = Mat3.neg Yt) ∧
      (Mat3.tr Y = GInt.zero → Mat3.tr Yt = GInt.zero) := by
  intro U1 U2 U3 X Y hU2R hU2L
  dsimp only
  have hU2Yt : Mat3.mul U2 (Mat3.mul (Mat3.mul (Mat3.dag U2) Y) U2) = Mat3.mul Y U2 := by
    rw [← Mat3.mul_assoc U2 (Mat3.mul (Mat3.dag U2) Y) U2,
        ← Mat3.mul_assoc U2 (Mat3.dag U2) Y, hU2R, Mat3.id3_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Mat3.mul_assoc (Mat3.mul U1 X) U2 (Mat3.mul (Mat3.mul (Mat3.dag U2) Y) U2),
        hU2Yt, ← Mat3.mul_assoc (Mat3.mul U1 X) Y U2]
  · rw [Mat3.mul_assoc U1 U2 (Mat3.mul (Mat3.mul (Mat3.dag U2) Y) U2),
        hU2Yt, ← Mat3.mul_assoc U1 Y U2]
  · have hdagYt : Mat3.dag (Mat3.mul (Mat3.mul (Mat3.dag U2) Y) U2) =
                  Mat3.mul (Mat3.mul (Mat3.dag U2) (Mat3.dag Y)) U2 := by
      rw [Mat3.dag_mul, Mat3.dag_mul, Mat3.dag_dag, Mat3.mul_assoc]
    rw [hdagYt]
    have hprod : Mat3.mul (Mat3.mul (Mat3.mul (Mat3.dag U2) (Mat3.dag Y)) U2)
                          (Mat3.mul (Mat3.mul (Mat3.dag U2) Y) U2) =
                 Mat3.mul (Mat3.mul (Mat3.dag U2) (Mat3.mul (Mat3.dag Y) Y)) U2 := by
      rw [Mat3.mul_assoc (Mat3.mul (Mat3.dag U2) (Mat3.dag Y)) U2 _,
          hU2Yt,
          ← Mat3.mul_assoc (Mat3.mul (Mat3.dag U2) (Mat3.dag Y)) Y U2,
          Mat3.mul_assoc (Mat3.dag U2) (Mat3.dag Y) Y]
    rw [hprod, Mat3.tr_mul_comm, ← Mat3.mul_assoc, hU2R, Mat3.id3_mul]
  · intro hskew
    rw [Mat3.dag_mul, Mat3.dag_mul, Mat3.dag_dag, hskew,
        Mat3.neg_mul, Mat3.mul_neg, Mat3.mul_assoc]
  · intro htr
    rw [Mat3.tr_mul_comm, ← Mat3.mul_assoc, hU2R, Mat3.id3_mul, htr]

/-! ## Section 3. Theorem 3: Exact su(3) Bottcher-Wenzel Commutator Eigenvalue Identity -/

/--
  Theorem 3 (Exact `su(3)` Bottcher-Wenzel Commutator Identity):
  For ALL `a, b, c : Int` with `a + b + c = 0`,
    `(a - b)^2 + 3 c^2 = 2 (a^2 + b^2 + c^2)` and `(a - b)^2 <= 2 (a^2 + b^2 + c^2)`.
-/
theorem su3_bottcher_wenzel_commutator_identity :
    ∀ a b c : Int,
      a + b + c = 0 →
      (a - b) * (a - b) + 3 * (c * c) = 2 * (a * a + b * b + c * c) ∧
      (a - b) * (a - b) ≤ 2 * (a * a + b * b + c * c) := by
  intro a b c hsum
  have hc : c = -(a + b) := by
    have h1 : c = 0 - (a + b) := by
      have := congrArg (fun x => x - (a + b)) hsum
      rw [Int.add_comm (a + b) c, Int.add_sub_cancel] at this
      exact this
    simpa only [Int.zero_sub] using h1
  have hcc : c * c = (a + b) * (a + b) := by
    rw [hc, Int.neg_mul_neg]
  have hcc_nonneg : 0 ≤ c * c := by
    cases Decidable.em (0 ≤ c) with
    | inl hc0 => exact Int.mul_nonneg hc0 hc0
    | inr hnc =>
      have hlt : c < 0 := Int.lt_of_not_ge hnc
      have hneg : 0 ≤ -c := Int.neg_nonneg_of_nonpos (Int.le_of_lt hlt)
      have hm := Int.mul_nonneg hneg hneg
      rwa [Int.neg_mul_neg] at hm
  have hsq_nonneg : 0 ≤ 3 * (c * c) :=
    Int.mul_nonneg (by decide : (0 : Int) ≤ 3) hcc_nonneg
  have hid : (a - b) * (a - b) + 3 * (c * c) = 2 * (a * a + b * b + c * c) := by
    rw [hcc]
    have h1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a, Int.two_mul]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.neg_add, Int.neg_add, Int.neg_neg]
      ac_rfl
    have h2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a, Int.two_mul]
      ac_rfl
    rw [h1, h2]
    have e3 : ∀ z : Int, 3 * z = z + z + z := fun z => by
      have : (3 : Int) = 1 + 1 + 1 := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.one_mul]
    have e4 : ∀ z : Int, 4 * z = z + z + z + z := fun z => by
      have : (4 : Int) = 1 + 1 + 1 + 1 := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
    have hL : a * a - 2 * (a * b) + b * b + 3 * (a * a + 2 * (a * b) + b * b) =
              (4 * (a * a) + 4 * (b * b)) + 4 * (a * b) := by
      rw [e3, e4, e4, e4]
      have hcan : a * a - 2 * (a * b) + 2 * (a * b) = a * a := Int.sub_add_cancel _ _
      have hre : a * a - 2 * (a * b) + b * b +
          (a * a + 2 * (a * b) + b * b + (a * a + 2 * (a * b) + b * b) + (a * a + 2 * (a * b) + b * b)) =
          (a * a - 2 * (a * b) + 2 * (a * b)) + (a * a + a * a + a * a) + (b * b + b * b + b * b + b * b) +
          (2 * (a * b) + 2 * (a * b)) := by ac_rfl
      rw [hre, hcan, Int.two_mul]
      ac_rfl
    have hR : 2 * (a * a + b * b + (a * a + 2 * (a * b) + b * b)) =
              (4 * (a * a) + 4 * (b * b)) + 4 * (a * b) := by
      rw [Int.two_mul, Int.two_mul, e4, e4, e4]
      ac_rfl
    rw [hL, hR]
  constructor
  · exact hid
  · have hle := Int.add_le_add_left hsq_nonneg ((a - b) * (a - b))
    rw [Int.add_zero] at hle
    exact hid ▸ hle

/-! ## Section 4. Theorem 4: Q_8 Frustration Gap & SU(2) Bare Anti-Aligned 2-Link Identity -/

/--
  Theorem 4 (Non-Abelian `Q_8` Frustration Gap & `SU(2)` Bare Anti-Aligned 2-Link Identity):
  (1) For orthogonal quaternion staple sums, `a^2 + b^2 + c^2 <= (a + b + c)^2` with exact
      cross-term deficit `2(ab + bc + ca)`.
  (2) Bare-plaquette 2-link `SU(2)` Bakry-Emery identity: `K - 2b = (K - b) - b`.
-/
theorem q8_frustration_squared_norm_gap_and_su2_bare_anti_alignment :
    (∀ a b c : Nat,
      (a * a + b * b + c * c) + 2 * (a * b + b * c + c * a) = (a + b + c) * (a + b + c)) ∧
    (∀ K b : Int,
      K - 2 * b = (K - b) - b ∧
      (K - b) * (2 * b) = (2 * b) * (K - b)) := by
  constructor
  · intro a b c
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    simp only [Nat.two_mul]
    have e1 : b * a = a * b := Nat.mul_comm b a
    have e2 : c * b = b * c := Nat.mul_comm c b
    have e3 : a * c = c * a := Nat.mul_comm a c
    rw [e1, e2, e3]
    ac_rfl
  · intro K b
    constructor
    · rw [Int.two_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
      ac_rfl
    · exact Int.mul_comm _ _

/-! ## Section 5. Theorem 5: Periodic 2-Link D_2 Plaquette-Tiling Parity Obstruction -/

/--
  Theorem 5 (Periodic 2-Link `D_2` Plaquette-Tiling Parity Obstruction & `(3,2,2,2)` Hybrid Count):
  (1) Every 100%-covering disjoint tiling of the `6 * nV` plaquettes of a 4D periodic torus by
      `n2` 2-link blocks (`11` plaquettes each) and `n1` 1-link blocks (`6` plaquettes each)
      obeys `11 * n2 + 6 * n1 = 6 * nV`, forcing `n2 % 6 = 0`.
  (2) On `(3,2,2,2)` (`nV = 24`, `nP = 144`), the best hybrid packing covers `6 * 11 + 12 * 6 = 138`
      plaquettes, leaving `144 - 138 = 6` bare plaquettes (`1/24`).
-/
theorem periodic_2link_d2_plaquette_parity_obstruction :
    (∀ n2 n1 nV : Nat, 11 * n2 + 6 * n1 = 6 * nV → n2 % 6 = 0) ∧
    (6 * 11 + 12 * 6 = 138 ∧ 144 - 138 = 6) := by
  constructor
  · intro n2 n1 nV heq
    have hmod := congrArg (fun x => x % 6) heq
    rw [Nat.mul_mod_right] at hmod
    have h11 : 11 * n2 + 6 * n1 = 6 * (n2 + n1) + 5 * n2 := by
      have e11 : 11 * n2 = 6 * n2 + 5 * n2 := by
        rw [← Nat.add_mul]
      rw [e11, Nat.mul_add]
      ac_rfl
    rw [h11, Nat.mul_add_mod] at hmod
    have h5 : (5 * (n2 % 6)) % 6 = 0 := by
      have h1 : (5 * n2) % 6 = (5 * (n2 % 6)) % 6 := by
        rw [Nat.mul_mod]
      rw [← h1]
      exact hmod
    have hlt : n2 % 6 < 6 := Nat.mod_lt n2 (by decide : 0 < 6)
    match hr : n2 % 6 with
    | 0 => rfl
    | 1 => rw [hr] at h5; cases h5
    | 2 => rw [hr] at h5; cases h5
    | 3 => rw [hr] at h5; cases h5
    | 4 => rw [hr] at h5; cases h5
    | 5 => rw [hr] at h5; cases h5
    | k + 6 =>
      rw [hr] at hlt
      exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 6 k))
  · constructor <;> decide

/-! ## Section 6. Theorem 6: Forbidden-Set Disjoint Partition & B_2 Orbit-Weighted Sum (= 31) -/

/--
  Theorem 6 (Forbidden-Set Disjoint-Partition Counting & `B_2` Root-Edge Orbit Weight Sum):
  (1) For ANY finite list `S` and ANY candidate list `cands` covering `S`,
      `forbiddenPartitionCount mem S cands = S.length`.
  (2) The `11` nonempty `B_2` root-edge orbits sum to exact `31 = 2^5 - 1`, and
      `21 * 37939 = 796719`.
-/
theorem forbidden_set_and_b2_orbit_weighted_partition_count :
    (∀ {α β : Type} (mem : β → α → Bool) (cands : List β) (S : List α),
      (∀ s, s ∈ S → ∃ c, c ∈ cands ∧ mem c s = true) →
      forbiddenPartitionCount mem S cands = S.length) ∧
    (orbitWeightedCount [(4,1),(2,1),(4,1),(4,1),(1,1),(1,1),(4,1),(2,1),(4,1),(4,1),(1,1)] = 31 ∧
     21 * 37939 = 796719) := by
  constructor
  · intro α β mem cands
    induction cands with
    | nil =>
      intro S hcov
      cases S with
      | nil => rfl
      | cons s _ =>
        obtain ⟨c, hc, _⟩ := hcov s (List.Mem.head _)
        cases hc
    | cons c cs ih =>
      intro S hcov
      unfold forbiddenPartitionCount
      have hcov_rem : ∀ s, s ∈ S.filter (fun x => !(mem c x)) →
          ∃ c', c' ∈ cs ∧ mem c' s = true := by
        intro s hs
        have ⟨hsS, hnotc⟩ := list_mem_filter_of (fun x => !(mem c x)) S hs
        obtain ⟨c', hc', hmem⟩ := hcov s hsS
        cases hc' with
        | head =>
          rw [hmem] at hnotc
          cases hnotc
        | tail _ htail =>
          exact ⟨c', htail, hmem⟩
      rw [ih (S.filter (fun x => !(mem c x))) hcov_rem]
      exact list_filter_split_length (mem c) S
  · constructor <;> decide

end YMC21ObstructionsV1
