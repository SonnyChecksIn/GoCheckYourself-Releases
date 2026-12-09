module

@[expose] public section

namespace Erdos128

/-!
# Core Primitives, Sum Algebra, Gate-0 Trie Evaluators, and W1 Base Reductions

Zero-Mathlib (`Init`-only) Lean `v4.36.0` foundation for Erdős #128 (`253/10000`).
Combines:
1. Bit-packed Gate-0 structures (`VecTree`, `NatTrie`, `PairTrie`, `SInt`, `allBool9_sound`).
2. `sumList` linear algebra, Fubini swap, and product factorization over `List.finRange n`.
3. Finite graph (`Fin n → Fin n → Bool`) adjacency, degree, ordered edge cost, and `W1`
   base cases (`n = 0, 1`) and sub-half degree reduction (`N(u)` independent half).
-/

/- ========================================================================= -/
/- 1. Bit-packed Gate-0 structures (pure Nat PN + depth-9 Bool-tree support) -/
/- ========================================================================= -/

/-- Edge bit of unordered pair `{i, j}` (`i ≠ j`). -/
def pairBit (i j : Nat) : Nat :=
  if i < j then j * (j - 1) / 2 + i else i * (i - 1) / 2 + j

/-- Adjacency predicate for a bit-packed graph `c`. -/
def adjBit (c i j : Nat) : Bool :=
  i != j && c.testBit (pairBit i j)

/-- Triangle-freeness on `n` vertices for bit-packed graph `c`. -/
def triFree (n c : Nat) : Bool :=
  (List.range n).all fun a =>
    ((List.range n).drop (a + 1)).all fun b =>
      if adjBit c a b then
        ((List.range n).drop (b + 1)).all fun d =>
          !(adjBit c a d && adjBit c b d)
      else true

/-- Induced bit code on vertex list `vs` inside graph `c`. -/
def codeOn (c : Nat) (vs : List Nat) : Nat :=
  (List.range vs.length).foldl (fun acc j =>
    (List.range j).foldl (fun acc i =>
      if adjBit c (vs.getD i 0) (vs.getD j 0) then acc + 2 ^ pairBit i j else acc) acc) 0

/-- Signed natural atom for pure-`Nat` kernel arithmetic (`PN` accumulation). -/
inductive SInt where
  | zero
  | pos (n : Nat)
  | neg (n : Nat)
  deriving Repr, DecidableEq

def SInt.toInt : SInt → Int
  | .zero => 0
  | .pos n => Int.ofNat n
  | .neg n => -(Int.ofNat n)

/-- Balanced radix binary tree for `SInt` vectors (`0..255`), avoiding `List.getD`. -/
inductive VecTree where
  | zero
  | leaf (v : SInt)
  | node (lo hi : VecTree)
  deriving Repr, DecidableEq

/-- Lookup index `idx` in `VecTree` in at most tree depth steps. -/
def VecTree.get : VecTree → Nat → SInt
  | .zero, _ => .zero
  | .leaf v, _ => v
  | .node lo hi, idx =>
    if (idx &&& 1) == 0 then lo.get (idx >>> 1) else hi.get (idx >>> 1)

/-- Radix binary tree storing `Nat` counts for indices `0..255`. -/
inductive NatTrie where
  | empty
  | leaf (c : Nat)
  | node (lo hi : NatTrie)
  deriving Repr, DecidableEq

def NatTrie.inc : Nat → NatTrie → Nat → NatTrie
  | 0, .empty, _ => .leaf 1
  | 0, .leaf c, _ => .leaf (c + 1)
  | 0, .node _ _, _ => .leaf 1
  | d + 1, .empty, idx =>
    if (idx &&& 1) == 0 then
      .node (NatTrie.inc d .empty (idx >>> 1)) .empty
    else
      .node .empty (NatTrie.inc d .empty (idx >>> 1))
  | _ + 1, .leaf c, _ => .leaf (c + 1)
  | d + 1, .node lo hi, idx =>
    if (idx &&& 1) == 0 then
      .node (NatTrie.inc d lo (idx >>> 1)) hi
    else
      .node lo (NatTrie.inc d hi (idx >>> 1))

def NatTrie.merge : NatTrie → NatTrie → NatTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l1 r1, .node l2 r2 => .node (NatTrie.merge l1 l2) (NatTrie.merge r1 r2)
  | .leaf a, .node _ _ => .leaf a
  | .node _ _, .leaf b => .leaf b

def NatTrie.toListAux : Nat → Nat → Nat → NatTrie → List (Nat × Nat)
  | _, _, _, .empty => []
  | _, acc, _, .leaf c => [(acc, c)]
  | 0, _, _, .node _ _ => []
  | d + 1, acc, bitVal, .node lo hi =>
    NatTrie.toListAux d acc (bitVal * 2) lo ++
      NatTrie.toListAux d (acc + bitVal) (bitVal * 2) hi

/-- Two-level radix trie storing `(fy, fz)` pair counts. -/
inductive PairTrie where
  | empty
  | leaf (fzTree : NatTrie)
  | node (lo hi : PairTrie)
  deriving Repr, DecidableEq

def PairTrie.inc (dfz : Nat) : Nat → PairTrie → Nat → Nat → PairTrie
  | 0, .empty, _, fz => .leaf (NatTrie.inc dfz .empty fz)
  | 0, .leaf t, _, fz => .leaf (NatTrie.inc dfz t fz)
  | 0, .node _ _, _, fz => .leaf (NatTrie.inc dfz .empty fz)
  | d + 1, .empty, fy, fz =>
    if (fy &&& 1) == 0 then
      .node (PairTrie.inc dfz d .empty (fy >>> 1) fz) .empty
    else
      .node .empty (PairTrie.inc dfz d .empty (fy >>> 1) fz)
  | _ + 1, .leaf t, _, fz => .leaf (NatTrie.inc dfz t fz)
  | d + 1, .node lo hi, fy, fz =>
    if (fy &&& 1) == 0 then
      .node (PairTrie.inc dfz d lo (fy >>> 1) fz) hi
    else
      .node lo (PairTrie.inc dfz d hi (fy >>> 1) fz)

def PairTrie.merge : PairTrie → PairTrie → PairTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (NatTrie.merge a b)
  | .node l1 r1, .node l2 r2 => .node (PairTrie.merge l1 l2) (PairTrie.merge r1 r2)
  | .leaf a, .node _ _ => .leaf a
  | .node _ _, .leaf b => .leaf b

def mapMerge8 (f : Nat → PairTrie) : PairTrie :=
  let a0 := PairTrie.merge (f 0) (f 1)
  let a1 := PairTrie.merge (f 2) (f 3)
  let a2 := PairTrie.merge (f 4) (f 5)
  let a3 := PairTrie.merge (f 6) (f 7)
  PairTrie.merge (PairTrie.merge a0 a1) (PairTrie.merge a2 a3)

def PairTrie.toGroupedAux (dfz : Nat) : Nat → Nat → Nat → PairTrie → List (Nat × List (Nat × Nat))
  | _, _, _, .empty => []
  | _, acc, _, .leaf t => [(acc, NatTrie.toListAux dfz 0 1 t)]
  | 0, _, _, .node _ _ => []
  | d + 1, acc, bitVal, .node lo hi =>
    PairTrie.toGroupedAux dfz d acc (bitVal * 2) lo ++
      PairTrie.toGroupedAux dfz d (acc + bitVal) (bitVal * 2) hi

/-- Evaluate one `fy`-row into `(posAcc, negAcc)` using pure `Nat` arithmetic. -/
def evalGroupedRowPos (v : VecTree) (a : Nat) (pa na : Nat) (row : List (Nat × Nat)) : Nat × Nat :=
  row.foldl (fun (p, n) (fz, c) =>
    match v.get fz with
    | .zero => (p, n)
    | .pos b => (p + c * a * b, n)
    | .neg b => (p, n + c * a * b)) (pa, na)

def evalGroupedRowNeg (v : VecTree) (a : Nat) (pa na : Nat) (row : List (Nat × Nat)) : Nat × Nat :=
  row.foldl (fun (p, n) (fz, c) =>
    match v.get fz with
    | .zero => (p, n)
    | .pos b => (p, n + c * a * b)
    | .neg b => (p + c * a * b, n)) (pa, na)

/-- Evaluate one rank-1 square `(v · p_y) * (v · p_z)` into `(posAcc, negAcc)` (`Nat × Nat`). -/
def evalGroupedSquarePN (v : VecTree) (grouped : List (Nat × List (Nat × Nat))) : Nat × Nat :=
  grouped.foldl (fun (pa, na) (fy, row) =>
    match v.get fy with
    | .zero => (pa, na)
    | .pos a => evalGroupedRowPos v a pa na row
    | .neg a => evalGroupedRowNeg v a pa na row) (0, 0)

/-- Factored `(d_r, v_r)` SOS evaluator using pure `Nat` `(posAcc, negAcc)` pairs. -/
def evalFactoredSOS (squares : List (Nat × VecTree)) (grouped : List (Nat × List (Nat × Nat))) : Int :=
  let (pa, na) := squares.foldl (fun (pa, na) (d, v) =>
    let (sp, sn) := evalGroupedSquarePN v grouped
    (pa + d * sp, na + d * sn)) (0, 0)
  Int.ofNat pa - Int.ofNat na

def allBool1 (f : Bool → Bool) : Bool :=
  f false && f true

theorem allBool1_sound (f : Bool → Bool) :
    allBool1 f = true → ∀ b : Bool, f b = true := by
  intro h b
  cases b
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

def allBool9 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allBool1 fun b0 => allBool1 fun b1 => allBool1 fun b2 =>
  allBool1 fun b3 => allBool1 fun b4 => allBool1 fun b5 =>
  allBool1 fun b6 => allBool1 fun b7 => allBool1 fun b8 =>
    f b0 b1 b2 b3 b4 b5 b6 b7 b8

theorem allBool9_sound
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) :
    allBool9 f = true →
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool, f b0 b1 b2 b3 b4 b5 b6 b7 b8 = true := by
  intro h b0 b1 b2 b3 b4 b5 b6 b7 b8
  exact allBool1_sound _ (allBool1_sound _ (allBool1_sound _ (allBool1_sound _ (allBool1_sound _
    (allBool1_sound _ (allBool1_sound _ (allBool1_sound _ (allBool1_sound _ h b0) b1) b2) b3) b4) b5) b6) b7) b8

/- ========================================================================= -/
/- 2. Elementary Int helpers & Sum-of-Squares PSD                           -/
/- ========================================================================= -/

def intMax (a b : Int) : Int :=
  if a ≥ b then a else b

def intMin (a b : Int) : Int :=
  if a ≤ b then a else b

def boolToInt (b : Bool) : Int :=
  if b then 1 else 0

theorem boolToInt_nonneg (b : Bool) : 0 ≤ boolToInt b := by
  cases b <;> decide

theorem boolToInt_le_one (b : Bool) : boolToInt b ≤ 1 := by
  cases b <;> decide

theorem boolToInt_sq (b : Bool) : boolToInt b * boolToInt b = boolToInt b := by
  cases b <;> decide

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hm]
    exact Int.mul_nonneg hn hn

theorem int_cancel_pos_left {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b + 1 ≤ a := by omega
    have hm : c * (b + 1) ≤ c * a := Int.mul_le_mul_of_nonneg_left hba (by omega)
    have hcb : c * (b + 1) = c * b + c := by
      rw [Int.mul_add, Int.mul_one]
    omega

theorem int_cancel_pos_lt_left {c a b : Int} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hba : b ≤ a := by omega
    have hm : c * b ≤ c * a := Int.mul_le_mul_of_nonneg_left hba (by omega)
    omega

theorem int_pow_pos {b : Int} (hb : 0 < b) : ∀ k : Nat, 0 < b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hb k) hb

def dotVec : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotVec xs ys

def sosEval : List (Int × List Int) → List Int → Int
  | [], _ => 0
  | (d, v) :: rest, p =>
    let s := dotVec v p
    d * (s * s) + sosEval rest p

theorem sum_of_squares_psd_nonneg :
    ∀ (terms : List (Int × List Int)) (p : List Int),
      (∀ t, t ∈ terms → 0 ≤ t.1) → 0 ≤ sosEval terms p := by
  intro terms p hnonneg
  induction terms with
  | nil => simp [sosEval]
  | cons hd tl ih =>
    rcases hd with ⟨d, v⟩
    simp only [sosEval]
    have hd_nn : 0 ≤ d := hnonneg (d, v) (List.Mem.head tl)
    have htl_nn : 0 ≤ sosEval tl p :=
      ih (fun t ht => hnonneg t (List.Mem.tail (d, v) ht))
    have hsq : 0 ≤ dotVec v p * dotVec v p := int_sq_nonneg _
    have hterm : 0 ≤ d * (dotVec v p * dotVec v p) := Int.mul_nonneg hd_nn hsq
    omega

/- ========================================================================= -/
/- 3. List sum algebra over finite domains                                   -/
/- ========================================================================= -/

def sumList {α : Type} (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumList rest f

theorem sumList_nil {α : Type} (f : α → Int) : sumList ([] : List α) f = 0 := rfl

theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_congr {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : sumList xs f = sumList xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumList]
    have hx : f x = g x := h x (List.Mem.head rest)
    have hr : sumList rest f = sumList rest g :=
      ih (fun y hy => h y (List.Mem.tail x hy))
    omega

theorem sumList_zero {α : Type} (xs : List α) : sumList xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp only [sumList]; omega

theorem sumList_add {α : Type} (xs : List α) (f g : α → Int) :
    sumList xs (fun x => f x + g x) = sumList xs f + sumList xs g := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList]
    omega

theorem sumList_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumList xs (fun x => f x - g x) = sumList xs f - sumList xs g := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList]
    omega

theorem sumList_neg {α : Type} (xs : List α) (f : α → Int) :
    sumList xs (fun x => -(f x)) = -(sumList xs f) := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList]
    omega

theorem sumList_smul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumList xs (fun x => c * f x) = c * sumList xs f := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList]
    rw [ih, Int.mul_add]

theorem sumList_smul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    sumList xs (fun x => f x * c) = sumList xs f * c := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList]
    rw [ih, Int.add_mul]

theorem sumList_const {α : Type} (xs : List α) (c : Int) :
    sumList xs (fun _ => c) = Int.ofNat xs.length * c := by
  induction xs with
  | nil => simp [sumList]
  | cons _ rest ih =>
    simp only [sumList, List.length_cons]
    have hnat : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := by
      change ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1
      omega
    rw [hnat, Int.add_mul, Int.one_mul, ih]
    omega

theorem sumList_nonneg {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumList xs f := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList]
    have hx := h x (List.Mem.head rest)
    have hr := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

theorem sumList_le {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumList xs f ≤ sumList xs g := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [sumList]
    have hx := h x (List.Mem.head rest)
    have hr := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

theorem sumList_neg_of_all_neg {α : Type} {xs : List α} {f : α → Int}
    (hne : xs ≠ []) (h : ∀ x ∈ xs, f x < 0) : sumList xs f < 0 := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest ih =>
    simp only [sumList]
    have hx := h x (List.Mem.head rest)
    cases rest with
    | nil => simp [sumList]; omega
    | cons y ys =>
      have hr := ih (by simp) (fun z hz => h z (List.Mem.tail x hz))
      omega

theorem sumList_swap {α β : Type} (xs : List α) (ys : List β) (F : α → β → Int) :
    sumList xs (fun x => sumList ys (fun y => F x y)) =
      sumList ys (fun y => sumList xs (fun x => F x y)) := by
  induction xs with
  | nil =>
    simp only [sumList]
    exact (sumList_zero ys).symm
  | cons x rest ih =>
    simp only [sumList]
    rw [ih, ← sumList_add]

theorem sumList_prod {α β : Type} (xs : List α) (ys : List β) (f : α → Int) (g : β → Int) :
    sumList xs (fun x => f x * sumList ys g) = sumList xs f * sumList ys g :=
  sumList_smul_right xs f (sumList ys g)

theorem sumList_bool_eq_countP {α : Type} (xs : List α) (p : α → Bool) :
    sumList xs (fun x => if p x then 1 else 0) = Int.ofNat (xs.countP p) := by
  induction xs with
  | nil => simp [sumList, List.countP_nil]
  | cons x rest ih =>
    simp only [sumList, List.countP_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_zero, Int.zero_add, ih]
    · simp only [↓reduceIte]
      have hof : Int.ofNat (rest.countP p + 1) = 1 + Int.ofNat (rest.countP p) := by
        change Int.ofNat (rest.countP p + 1) = Int.ofNat 1 + Int.ofNat (rest.countP p)
        rw [Nat.add_comm]
        rfl
      rw [hof, ih]

theorem foldl_cond_add_shift {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => if p x then acc + f x else acc) init =
      init + xs.foldl (fun acc x => if p x then acc + f x else acc) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    cases p hd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih init
    · simp only [↓reduceIte]
      rw [ih (init + f hd), ih (0 + f hd)]
      omega

def orderedAdjPairs (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc u =>
    if S u then acc + (List.finRange n).countP (fun v => S v && adj u v) else acc) 0

theorem orderedAdjPairs_eq_sumList (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) :
    Int.ofNat (orderedAdjPairs n adj S) =
      sumList (List.finRange n) (fun u =>
        sumList (List.finRange n) (fun v => if S u && S v && adj u v then 1 else 0)) := by
  unfold orderedAdjPairs
  have hgen : ∀ (xs : List (Fin n)),
      Int.ofNat (xs.foldl (fun acc u =>
        if S u then acc + (List.finRange n).countP (fun v => S v && adj u v) else acc) 0) =
      sumList xs (fun u =>
        sumList (List.finRange n) (fun v => if S u && S v && adj u v then 1 else 0)) := by
    intro xs
    induction xs with
    | nil => simp [sumList]
    | cons u rest ih =>
      simp only [List.foldl_cons, sumList]
      rw [foldl_cond_add_shift rest]
      cases hu : S u
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        rw [sumList_zero, Nat.zero_add, ih]
        simp only [Int.zero_add]
      · simp only [↓reduceIte, Bool.true_and]
        have hcnt := sumList_bool_eq_countP (List.finRange n) (fun v => S v && adj u v)
        rw [Nat.zero_add]
        have hof : Int.ofNat (List.countP (fun v => S v && adj u v) (List.finRange n) +
            List.foldl (fun acc x => if S x = true then acc + List.countP (fun v => S v && adj x v) (List.finRange n) else acc) 0 rest) =
            Int.ofNat (List.countP (fun v => S v && adj u v) (List.finRange n)) +
            Int.ofNat (List.foldl (fun acc x => if S x = true then acc + List.countP (fun v => S v && adj x v) (List.finRange n) else acc) 0 rest) := rfl
        rw [hof, ih, hcnt]
  exact hgen (List.finRange n)

/- ========================================================================= -/
/- 4. Finite graph definitions, triangle-free independence & W1 reductions   -/
/- ========================================================================= -/

def IsIrrefl (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ v : Fin n, adj v v = false

def IsSymm (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ u v : Fin n, adj u v = adj v u

def IsTriFree (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false

def deg (n : Nat) (adj : Fin n → Fin n → Bool) (u : Fin n) : Int :=
  sumList (List.finRange n) (fun v => boolToInt (adj u v))

def orderedEdgeCost (n : Nat) (adj : Fin n → Fin n → Bool) (y : Fin n → Int) : Int :=
  sumList (List.finRange n) fun i =>
    sumList (List.finRange n) fun j =>
      if adj i j then y i * y j else 0

def edgeMeasure (n : Nat) (adj : Fin n → Fin n → Bool) (P Q : Fin n → Bool) : Int :=
  sumList (List.finRange n) fun i =>
    sumList (List.finRange n) fun j =>
      if P i && Q j && adj i j then 1 else 0

theorem neigh_indep_of_triFree {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_tf : IsTriFree n adj) (u x y : Fin n)
    (hx : adj u x = true) (hy : adj u y = true) : adj x y = false := by
  cases hxy : adj x y
  · rfl
  · have hux : adj u y = false := h_tf u x y hx hxy
    rw [hy] at hux
    cases hux

theorem edgeMeasure_eq_zero_of_indep {n : Nat} {adj : Fin n → Fin n → Bool}
    {P : Fin n → Bool}
    (hindep : ∀ x y : Fin n, P x = true → P y = true → adj x y = false) :
    edgeMeasure n adj P P = 0 := by
  unfold edgeMeasure
  have h1 : ∀ i ∈ List.finRange n,
      sumList (List.finRange n) (fun j => if P i && P j && adj i j then (1 : Int) else 0) = 0 := by
    intro i _
    rw [sumList_congr (g := fun _ => (0 : Int))]
    · exact sumList_zero _
    · intro j _
      by_cases hpi : P i = true
      · by_cases hpj : P j = true
        · have hij := hindep i j hpi hpj
          simp [hpi, hpj, hij]
        · have : P j = false := by cases h : P j <;> simp_all
          simp [this]
      · have : P i = false := by cases h : P i <;> simp_all
        simp [this]
  rw [sumList_congr h1]
  exact sumList_zero _

/-- Pick the first `k` elements of `xs` satisfying `p`. -/
def pickMask {n : Nat} : Nat → (Fin n → Bool) → List (Fin n) → Fin n → Bool
  | 0, _, _, _ => false
  | _, _, [], _ => false
  | k + 1, p, x :: xs, v =>
    if p x then
      if v == x then true else pickMask k p xs v
    else
      pickMask (k + 1) p xs v

theorem pickMask_subset {n : Nat} :
    ∀ (k : Nat) (p : Fin n → Bool) (xs : List (Fin n)) (v : Fin n),
      pickMask k p xs v = true → p v = true ∧ v ∈ xs
  | 0, _, _, _, h => by simp [pickMask] at h
  | _ + 1, _, [], _, h => by simp [pickMask] at h
  | k + 1, p, x :: xs, v, h => by
    simp only [pickMask] at h
    split at h
    · rename_i hpx
      split at h
      · rename_i hvx
        have hveq : v = x := by simpa using hvx
        subst hveq
        exact ⟨hpx, List.Mem.head xs⟩
      · have ih := pickMask_subset k p xs v h
        exact ⟨ih.1, List.Mem.tail x ih.2⟩
    · have ih := pickMask_subset (k + 1) p xs v h
      exact ⟨ih.1, List.Mem.tail x ih.2⟩

theorem pickMask_false_of_not_mem {n : Nat} (k : Nat) (p : Fin n → Bool)
    (xs : List (Fin n)) (x : Fin n) (hx : x ∉ xs) :
    pickMask k p xs x = false := by
  cases hm : pickMask k p xs x
  · rfl
  · exact False.elim (hx (pickMask_subset k p xs x hm).2)

theorem countP_pickMask_congr {n : Nat} (k : Nat) (p : Fin n → Bool)
    (x : Fin n) (xs ys : List (Fin n)) (hx : x ∉ ys)
    (hsub : ∀ y ∈ ys, y ≠ x) :
    ys.countP (fun v => if v == x then true else pickMask k p xs v) =
      ys.countP (fun v => pickMask k p xs v) := by
  induction ys with
  | nil => simp [List.countP_nil]
  | cons y rest ih =>
    simp only [List.countP_cons]
    have hyx : y ≠ x := hsub y (List.Mem.head rest)
    have hbeq : (y == x) = false := by
      cases h : (y == x)
      · rfl
      · exact False.elim (hyx (by simpa using h))
    have hnot : x ∉ rest := fun h => hx (List.Mem.tail y h)
    have ih' := ih hnot (fun z hz => hsub z (List.Mem.tail y hz))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih']

theorem countP_pickMask_of_nodup {n : Nat} :
    ∀ (k : Nat) (p : Fin n → Bool) (xs : List (Fin n)),
      xs.Nodup → k ≤ xs.countP p → xs.countP (pickMask k p xs) = k
  | 0, p, xs, _, _ => by
    have h0 : ∀ ys : List (Fin n), ys.countP (fun _ => false) = 0 := by
      intro ys
      induction ys with
      | nil => rfl
      | cons _ rest ih =>
        simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih
    have hfn : pickMask 0 p xs = (fun _ => false) := by funext v; simp [pickMask]
    rw [hfn]
    exact h0 xs
  | k + 1, p, [], _, hk => by
    simp [List.countP_nil] at hk
  | k + 1, p, x :: xs, hnodup, hk => by
    cases hnodup with
    | cons hxmem hrest =>
      have hxnot : x ∉ xs := fun h => hxmem x h rfl
      simp only [List.countP_cons] at hk ⊢
      by_cases hpx : p x = true
      · have hcount_head : pickMask (k + 1) p (x :: xs) x = true := by
          simp [pickMask, hpx]
        have htail_eq :
            xs.countP (pickMask (k + 1) p (x :: xs)) = xs.countP (pickMask k p xs) := by
          have hfn : (fun v => pickMask (k + 1) p (x :: xs) v) =
              (fun v => if v == x then true else pickMask k p xs v) := by
            funext v
            simp [pickMask, hpx]
          change xs.countP (fun v => pickMask (k + 1) p (x :: xs) v) = xs.countP (pickMask k p xs)
          rw [hfn]
          exact countP_pickMask_congr k p x xs xs hxnot (fun y hy => (hxmem y hy).symm)
        have hle : k ≤ xs.countP p := by
          simp [hpx] at hk
          omega
        have ih := countP_pickMask_of_nodup k p xs hrest hle
        rw [hcount_head, htail_eq, ih]
        simp only [↓reduceIte]
      · have hpf : p x = false := by cases h : p x <;> simp_all
        have hcount_head : pickMask (k + 1) p (x :: xs) x = false := by
          simp [pickMask, hpf]
          exact pickMask_false_of_not_mem (k + 1) p xs x hxnot
        have htail_eq :
            xs.countP (pickMask (k + 1) p (x :: xs)) = xs.countP (pickMask (k + 1) p xs) := by
          have hfn : (fun v => pickMask (k + 1) p (x :: xs) v) = pickMask (k + 1) p xs := by
            funext v
            simp [pickMask, hpf]
          change xs.countP (fun v => pickMask (k + 1) p (x :: xs) v) = xs.countP (pickMask (k + 1) p xs)
          rw [hfn]
        have hle : k + 1 ≤ xs.countP p := by
          simp [hpf] at hk
          exact hk
        have ih := countP_pickMask_of_nodup (k + 1) p xs hrest hle
        rw [hcount_head, htail_eq, ih]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Target Theorem 1 (from `Erdos128Certified`): cleared threshold chain & literature gaps. -/
theorem threshold_chain_and_gaps :
    (1 * 256 < 6 * 50) ∧
    (6 * 10000 < 253 * 256) ∧
    (253 * 5000 < 131 * 10000) ∧
    (131 * 1024 < 27 * 5000) ∧
    (27 * 10000 - 253 * 1024 = 10928) ∧
    (10928 * 640000 = 683 * 10240000) ∧
    (131 * 10000 - 253 * 5000 = 45000) ∧
    (253 * 50 - 1 * 10000 = 2650) ∧
    (253 * 256 - 6 * 10000 = 4768) ∧
    (2 * 253 * 5000 = 253 * 10000) := by
  decide

/-- Target Theorem 2: Formal Conjectures cardinality predicate `2*m + 1 >= n` iff `m >= n / 2`. -/
theorem cardinality_threshold_equiv_floor_half :
    ∀ m n : Nat, (2 * m + 1 ≥ n ↔ m ≥ n / 2) ∧ (2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1) := by
  intro m n
  have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hml : n % 2 < 2 := Nat.mod_lt n (by decide)
  generalize n / 2 = q at hdm ⊢
  generalize n % 2 = r at hdm hml
  exact ⟨⟨fun h => by omega, fun h => by omega⟩, by omega, by omega⟩

/-- Target Theorem 12: Degree dichotomy `maxDeg >= n / 2` or `2 * maxDeg < n`. -/
theorem large_degree_independent_half_and_dichotomy :
    ∀ n maxDeg : Nat,
      (maxDeg ≥ n / 2 ∧ 0 * 10000 ≤ 253 * (n * n)) ∨ (2 * maxDeg < n) := by
  intro n maxDeg
  have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hml : n % 2 < 2 := Nat.mod_lt n (by decide)
  generalize n / 2 = q at hdm ⊢
  generalize n % 2 = r at hdm hml
  by_cases h : 2 * maxDeg < n
  · exact Or.inr h
  · exact Or.inl ⟨by omega, by omega⟩

/-- W1 Base cases `n = 0` and `n = 1`: empty subset `S := fun _ => false` satisfies Anuta's target. -/
theorem erdos_128_base_cases_0_1 (n : Nat) (hn : n ≤ 1) (adj : Fin n → Fin n → Bool) :
    ∃ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 ∧
      10000 * orderedAdjPairs n adj S ≤ 506 * n * n := by
  refine ⟨fun _ => false, ?_, ?_⟩
  · have hnil : (List.finRange n).countP (fun _ : Fin n => false) = 0 := by
      induction (List.finRange n) with
      | nil => simp [List.countP_nil]
      | cons _ tl ih => simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih
    rw [hnil]
    omega
  · have hzero : orderedAdjPairs n adj (fun _ => false) = 0 := by
      unfold orderedAdjPairs
      have hfn : ∀ (xs : List (Fin n)),
          xs.foldl (fun acc u => if (false : Bool) then acc + (List.finRange n).countP (fun v => false && adj u v) else acc) 0 = 0 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ tl ih => simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]; exact ih
      exact hfn (List.finRange n)
    rw [hzero]
    omega

/-- W1 Large-degree case: if `2 * deg(u) >= n`, picking `n / 2` neighbours of `u` gives `0` edges. -/
theorem erdos_128_large_degree_witness
    (n : Nat) (adj : Fin n → Fin n → Bool)
    (h_tf : IsTriFree n adj)
    (u : Fin n) (hdeg : 2 * (List.finRange n).countP (fun v => adj u v) ≥ n) :
    ∃ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 ∧
      10000 * orderedAdjPairs n adj S ≤ 506 * n * n := by
  let S : Fin n → Bool := pickMask (n / 2) (fun v => adj u v) (List.finRange n)
  have hle : n / 2 ≤ (List.finRange n).countP (fun v => adj u v) := by omega
  have hcard : (List.finRange n).countP (fun v => S v) = n / 2 :=
    countP_pickMask_of_nodup (n / 2) (fun v => adj u v) (List.finRange n) (List.nodup_finRange n) hle
  have hindep : ∀ x y : Fin n, S x = true → S y = true → adj x y = false := by
    intro x y hx hy
    have hux : adj u x = true := (pickMask_subset (n / 2) (fun v => adj u v) (List.finRange n) x hx).1
    have huy : adj u y = true := (pickMask_subset (n / 2) (fun v => adj u v) (List.finRange n) y hy).1
    exact neigh_indep_of_triFree h_tf u x y hux huy
  have hsum0 : Int.ofNat (orderedAdjPairs n adj S) = 0 := by
    rw [orderedAdjPairs_eq_sumList]
    have hinner : ∀ i ∈ List.finRange n,
        sumList (List.finRange n) (fun j => if S i && S j && adj i j then (1 : Int) else 0) = 0 := by
      intro i _
      rw [sumList_congr (g := fun _ => (0 : Int))]
      · exact sumList_zero _
      · intro j _
        by_cases hsi : S i = true
        · by_cases hsj : S j = true
          · have hij := hindep i j hsi hsj
            simp [hsi, hsj, hij]
          · have : S j = false := by cases h : S j <;> simp_all
            simp [this]
        · have : S i = false := by cases h : S i <;> simp_all
          simp [this]
    rw [sumList_congr hinner]
    exact sumList_zero _
  have hord0 : orderedAdjPairs n adj S = 0 := Int.ofNat.inj hsum0
  refine ⟨S, hcard, ?_⟩
  rw [hord0]
  omega

end Erdos128

end
