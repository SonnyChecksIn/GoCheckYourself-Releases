module

public import Erdos128.HostIso
public import Erdos128.CensusCore

@[expose] public section

namespace Erdos128

/-!
# Kernel-Fast Evaluator Core (`FastEvalCore`) for `Erdos128` Phase 3

Provides:
1. Balanced radix `TrieMap` and `NatBST` lookup structures.
2. `FastCertData` and `FastCertData.toCertData8`.
3. Permutation-invariant `sigKey`, `inducedCodeLen` bit-extraction lemmas, and `swapAdjUpper`.
4. `sumS8` -> `sumPermStep` (`(8 - t)!` unused-slot factorization) and
   `sumPermStep` -> `subsetsWithRem` (`a!` unordered-subset factorization).
5. `PairTrie` + `evalFactoredSOS` exact equivalence to `evalSquaresOnCodes`.
6. Edge-pruned `fastRoleGapSum` for all `13` `HalfName` specs (`d = 0..4`).
-/

/- ========================================================================= -/
/- 1. Balanced Radix `TrieMap`, `NatBST` & `factNat`                         -/
/- ========================================================================= -/

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

inductive TrieMap (α : Type) where
  | empty
  | leaf (val : α)
  | node (lo hi : TrieMap α)
  deriving Repr

def TrieMap.get? {α : Type} : TrieMap α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node lo hi, idx =>
    if (idx &&& 1) == 0 then lo.get? (idx >>> 1) else hi.get? (idx >>> 1)

def TrieMap.modify {α : Type} (default : α) (f : α → α) : Nat → TrieMap α → Nat → TrieMap α
  | 0, .empty, _ => .leaf (f default)
  | 0, .leaf v, _ => .leaf (f v)
  | 0, .node _ _, _ => .leaf (f default)
  | d + 1, .empty, idx =>
    if (idx &&& 1) == 0 then
      .node (TrieMap.modify default f d .empty (idx >>> 1)) .empty
    else
      .node .empty (TrieMap.modify default f d .empty (idx >>> 1))
  | _ + 1, .leaf v, _ => .leaf (f v)
  | d + 1, .node lo hi, idx =>
    if (idx &&& 1) == 0 then
      .node (TrieMap.modify default f d lo (idx >>> 1)) hi
    else
      .node lo (TrieMap.modify default f d hi (idx >>> 1))

def TrieMap.toListAux {α : Type} : Nat → Nat → Nat → TrieMap α → List (Nat × α)
  | _, _, _, .empty => []
  | _, acc, _, .leaf v => [(acc, v)]
  | 0, _, _, .node _ _ => []
  | d + 1, acc, bitVal, .node lo hi =>
    TrieMap.toListAux d acc (bitVal * 2) lo ++
      TrieMap.toListAux d (acc + bitVal) (bitVal * 2) hi

inductive NatBST (α : Type) where
  | empty
  | node (key : Nat) (val : α) (lo hi : NatBST α)
  deriving Repr

def NatBST.find? {α : Type} : NatBST α → Nat → Option α
  | .empty, _ => none
  | .node k v lo hi, x =>
    if x == k then some v
    else if x < k then lo.find? x
    else hi.find? x

/- ========================================================================= -/
/- 2. `FastCertData` & Conversion to `CertData8`                             -/
/- ========================================================================= -/

structure FastBlock where
  k : Nat
  a : Nat
  typeCode : Nat
  weight : Nat
  fam : Nat → Nat
  squaresPN : List (Nat × VecTree)

structure FastCons where
  name : HalfName
  a : Nat
  typeCode : Nat
  weight : Nat
  lam : Nat → Nat

structure FastLoc where
  name : HalfName
  a : Nat
  typeCode : Nat
  weight : Nat
  fam : Nat → Nat
  squaresPN : List (Nat × VecTree)

structure FastCertData where
  blocks : List FastBlock
  cons : List FastCons
  locs : List FastLoc

def FastBlock.toBlockTerm8 (b : FastBlock) : BlockTerm8 :=
  { perm := []
    k := b.k
    a := b.a
    typeCode := b.typeCode
    weight := b.weight
    squares := b.squaresPN.map (fun (d, vt) => (d, fun cy => (vt.get (b.fam cy)).toInt)) }

def FastCons.toConsTerm8 (c : FastCons) : ConsTerm8 :=
  { perm := []
    name := c.name
    a := c.a
    typeCode := c.typeCode
    weight := c.weight
    lam := c.lam }

def FastLoc.toLocTerm8 (l : FastLoc) : LocTerm8 :=
  { perm := []
    name := l.name
    a := l.a
    typeCode := l.typeCode
    weight := l.weight
    squares := l.squaresPN.map (fun (d, vt) => (d, fun cy => (vt.get (l.fam cy)).toInt)) }

def FastCertData.toCertData8 (fc : FastCertData) : CertData8 :=
  { blocks := fc.blocks.map FastBlock.toBlockTerm8
    cons := fc.cons.map FastCons.toConsTerm8
    locs := fc.locs.map FastLoc.toLocTerm8 }

/- ========================================================================= -/
/- 3. Permutation-Invariant `sigKey`, `inducedCodeLen` & `swapAdjUpper`      -/
/- ========================================================================= -/

def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

def sortNatList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)

theorem insertSortedNat_perm_swap (a b : Nat) (xs : List Nat) :
    insertSortedNat a (insertSortedNat b xs) = insertSortedNat b (insertSortedNat a xs) := by
  induction xs with
  | nil =>
    simp only [insertSortedNat]
    by_cases hab : a ≤ b
    · by_cases hba : b ≤ a
      · have heq : a = b := by omega
        subst heq; rfl
      · simp [hab, hba]
    · have hba : b ≤ a := by omega
      simp [hab, hba]
  | cons y ys ih =>
    simp only [insertSortedNat]
    by_cases hay : a ≤ y <;> by_cases hby : b ≤ y
    · by_cases hab : a ≤ b
      · by_cases hba : b ≤ a
        · have heq : a = b := by omega
          subst heq; simp [insertSortedNat, hay]
        · simp [insertSortedNat, hay, hby, hab, hba]
      · have hba : b ≤ a := by omega
        simp [insertSortedNat, hay, hby, hab, hba]
    · have hba : ¬ b ≤ a := by omega
      simp [insertSortedNat, hay, hby, hba]
    · have hab : ¬ a ≤ b := by omega
      simp [insertSortedNat, hay, hby, hab]
    · simp only [hay, ↓reduceIte, hby, insertSortedNat, ih]

theorem sortNatList_eq_of_perm {xs ys : List Nat} (h : xs.Perm ys) :
    sortNatList xs = sortNatList ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sortNatList, ih]
  | swap x y l =>
    simp only [sortNatList]
    exact insertSortedNat_perm_swap y x (sortNatList l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def sumNatRange (m : Nat) (f : Nat → Nat) : Nat :=
  (List.range m).foldl (fun acc i => acc + f i) 0

def sumNatRangeFrom (lo hi : Nat) (f : Nat → Nat) : Nat :=
  (List.range (hi - lo)).foldl (fun acc d => acc + f (lo + d)) 0

def sigKey (k m code : Nat) : Nat :=
  let rMask (v : Nat) : Nat :=
    sumNatRange k (fun r => if adjBit code v r then 1 <<< r else 0)
  let degV (v : Nat) : Nat :=
    sumNatRange m (fun w => if adjBit code v w then 1 else 0)
  let vKey (v : Nat) : Nat :=
    let rm := rMask v
    let dg := degV v
    let s1 := sumNatRangeFrom k m (fun w => if adjBit code v w then degV w else 0)
    let s3 := sumNatRangeFrom k m (fun w => if adjBit code v w then rMask w else 0)
    (((rm * 8 + dg) * 32 + s1) * 16 + s3)
  let keys := (List.range (m - k)).map (fun d => vKey (k + d))
  (sortNatList keys).foldl (fun acc x => acc * 16384 + x) 0

theorem pairBit_of_lt {i j : Nat} (hij : i < j) :
    pairBit i j = j * (j - 1) / 2 + i := by
  unfold pairBit; simp [hij]

theorem mul_pred_even (j : Nat) : j * (j - 1) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have hq : j = 2 * (j / 2) := by omega
    rw [hq, Nat.mul_assoc]; omega
  · have hq : j - 1 = 2 * ((j - 1) / 2) := by omega
    rw [hq, Nat.mul_left_comm]; omega

theorem pairBit_lt_of_lt {i j : Nat} (hij : i < j) :
    pairBit i j < (j + 1) * j / 2 ∧ j * (j - 1) / 2 ≤ pairBit i j := by
  rw [pairBit_of_lt hij]
  have h1 : j * (j - 1) + 2 * i < (j + 1) * j := by
    cases j with
    | zero => omega
    | succ j' =>
      have hsub : j' + 1 - 1 = j' := by omega
      rw [hsub]
      simp [Nat.add_mul, Nat.mul_add]
      omega
  have he1 : j * (j - 1) % 2 = 0 := mul_pred_even j
  have he2 : (j + 1) * j % 2 = 0 := by
    have he := mul_pred_even (j + 1)
    simpa using he
  omega

theorem addPairsLt_lt {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (verts : List (Fin n))
    (j : Nat) : ∀ (k acc : Nat), k ≤ j → acc < 2 ^ (j * (j - 1) / 2) →
      addPairsLt z0 adj verts j k acc < 2 ^ (j * (j - 1) / 2 + k)
  | 0, acc, _, hacc => hacc
  | k + 1, acc, hkj, hacc => by
    have ih := addPairsLt_lt z0 adj verts j k acc (by omega) hacc
    simp only [addPairsLt]
    rw [pairBit_of_lt (by omega)]
    have hpow : 2 ^ (j * (j - 1) / 2 + (k + 1)) = 2 ^ (j * (j - 1) / 2 + k) + 2 ^ (j * (j - 1) / 2 + k) := by
      rw [← Nat.add_assoc, Nat.pow_succ]; omega
    split <;> omega

theorem inducedCodeLen_lt {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (verts : List (Fin n)) :
    ∀ (m : Nat), inducedCodeLen z0 adj verts m < 2 ^ (m * (m - 1) / 2)
  | 0 => by simp [inducedCodeLen]
  | m + 1 => by
    have ih := inducedCodeLen_lt z0 adj verts m
    simp only [inducedCodeLen]
    have h := addPairsLt_lt z0 adj verts m m (inducedCodeLen z0 adj verts m) (Nat.le_refl m) ih
    have heq : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      have h2 : m * (m - 1) + 2 * m = (m + 1) * m := by
        cases m with
        | zero => rfl
        | succ m' =>
          have hsub : m' + 1 - 1 = m' := by omega
          rw [hsub]
          simp [Nat.add_mul, Nat.mul_add]
          omega
      have hdiv : (m * (m - 1) + 2 * m) / 2 = m * (m - 1) / 2 + m :=
        Nat.add_mul_div_left _ m (by decide)
      rw [← hdiv, h2]
    rwa [heq] at h

theorem testBit_lt_two_pow {a b : Nat} (ha : a < 2 ^ b) : a.testBit b = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ha]
  decide

theorem addPairsLt_testBit_below {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (verts : List (Fin n)) (j b : Nat) (hb : b < j * (j - 1) / 2) :
    ∀ (k acc : Nat), k ≤ j → acc < 2 ^ (j * (j - 1) / 2) →
      (addPairsLt z0 adj verts j k acc).testBit b = acc.testBit b
  | 0, _, _, _ => rfl
  | k + 1, acc, hkj, hacc => by
    have ih := addPairsLt_testBit_below z0 adj verts j b hb k acc (by omega) hacc
    have hlt := addPairsLt_lt z0 adj verts j k acc (by omega) hacc
    simp only [addPairsLt]
    rw [pairBit_of_lt (by omega)]
    split
    · rw [testBit_add_two_pow_lt _ _ b hlt (by omega), ih]
    · exact ih

theorem addPairsLt_testBit_in {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (verts : List (Fin n)) (j i : Nat) :
    ∀ (k acc : Nat), k ≤ j → i < k → acc < 2 ^ (j * (j - 1) / 2) →
      (addPairsLt z0 adj verts j k acc).testBit (j * (j - 1) / 2 + i) =
        adj (nthDef z0 verts i) (nthDef z0 verts j)
  | 0, _, _, hi, _ => by omega
  | k + 1, acc, hkj, hi, hacc => by
    have hlt := addPairsLt_lt z0 adj verts j k acc (by omega) hacc
    simp only [addPairsLt]
    rw [pairBit_of_lt (by omega)]
    by_cases hik : i < k
    · have ih := addPairsLt_testBit_in z0 adj verts j i k acc (by omega) hik hacc
      split
      · rw [testBit_add_two_pow_lt _ _ _ hlt (by omega), ih]
      · exact ih
    · have hieq : i = k := by omega
      subst hieq
      split
      · rename_i htrue
        rw [testBit_add_two_pow_eq _ _ hlt, htrue]
      · rename_i hfalse
        have hfalse' : adj (nthDef z0 verts i) (nthDef z0 verts j) = false := Bool.eq_false_iff.mpr hfalse
        rw [hfalse', testBit_lt_two_pow hlt]

theorem inducedCodeLen_testBit {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (verts : List (Fin n)) :
    ∀ (m i j : Nat), i < j → j < m →
      (inducedCodeLen z0 adj verts m).testBit (pairBit i j) =
        adj (nthDef z0 verts i) (nthDef z0 verts j)
  | 0, _, _, _, hjm => by omega
  | m + 1, i, j, hij, hjm => by
    simp only [inducedCodeLen]
    have hlt := inducedCodeLen_lt z0 adj verts m
    by_cases hj : j < m
    · have ih := inducedCodeLen_testBit z0 adj verts m i j hij hj
      have hpb := pairBit_lt_of_lt hij
      have hle : (j + 1) * j / 2 ≤ m * (m - 1) / 2 := by
        have : (j + 1) * j ≤ m * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [addPairsLt_testBit_below z0 adj verts m (pairBit i j) (by omega) m _ (Nat.le_refl m) hlt, ih]
    · have hjeq : j = m := by omega
      subst hjeq
      rw [pairBit_of_lt hij]
      exact addPairsLt_testBit_in z0 adj verts j i j _ (Nat.le_refl j) hij hlt

theorem adjBit_inducedCodeLen (z0 : Fin 8) (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsymm : IsSymm 8 g8) (verts : List (Fin 8)) (m u v : Nat)
    (hu : u < m) (hv : v < m) :
    adjBit (inducedCodeLen z0 g8 verts m) u v =
      g8 (nthDef z0 verts u) (nthDef z0 verts v) := by
  unfold adjBit
  by_cases huv : u = v
  · subst huv; simp [hirr _]
  · have hne : (u != v) = true := bne_iff_ne.mpr huv
    simp only [hne, Bool.true_and]
    by_cases hlt : u < v
    · exact inducedCodeLen_testBit z0 g8 verts m u v hlt hv
    · have hgt : v < u := by omega
      rw [pairBit_comm u v, inducedCodeLen_testBit z0 g8 verts m v u hgt hu]
      exact hsymm _ _

theorem inducedCodeLen_mod_prefix {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (verts : List (Fin n)) (k m : Nat) (hkm : k ≤ m) :
    inducedCodeLen z0 adj verts m % 2 ^ (k * (k - 1) / 2) = inducedCodeLen z0 adj verts k := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact Nat.mod_eq_of_lt (inducedCodeLen_lt z0 adj verts 0)
  | succ m' ih =>
    by_cases hk : k = m' + 1
    · subst hk
      exact Nat.mod_eq_of_lt (inducedCodeLen_lt z0 adj verts (m' + 1))
    · have hkm' : k ≤ m' := by omega
      have hstep : ∀ (t acc : Nat), t ≤ m' → acc < 2 ^ (m' * (m' - 1) / 2) →
          addPairsLt z0 adj verts m' t acc % 2 ^ (k * (k - 1) / 2) = acc % 2 ^ (k * (k - 1) / 2) := by
        intro t acc ht hacc
        induction t with
        | zero => rfl
        | succ t' iht =>
          simp only [addPairsLt]
          rw [pairBit_of_lt (by omega)]
          split
          · have hmul : 2 ^ (k * (k - 1) / 2) ∣ 2 ^ (m' * (m' - 1) / 2 + t') := by
              apply Nat.pow_dvd_pow 2
              have : k * (k - 1) ≤ m' * (m' - 1) := Nat.mul_le_mul hkm' (by omega)
              omega
            rcases hmul with ⟨q, hq⟩
            rw [hq, Nat.add_mul_mod_self_left]
            exact iht (by omega)
          · exact iht (by omega)
      simp only [inducedCodeLen]
      rw [hstep m' (inducedCodeLen z0 adj verts m') (Nat.le_refl m') (inducedCodeLen_lt z0 adj verts m')]
      exact ih hkm'

theorem inducedCodeLen_take {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (m : Nat) (p1 p2 : List (Fin n)) (hm : m ≤ p1.length) :
    inducedCodeLen z0 adj (p1 ++ p2) m = inducedCodeLen z0 adj p1 m := by
  have hnth : ∀ (k : Nat) (p : List (Fin n)) (i : Nat), k ≤ p.length → i < k →
      nthDef z0 (p ++ p2) i = nthDef z0 p i := by
    intro k p
    induction p generalizing k with
    | nil => intro i hk hi; simp at hk; omega
    | cons x xs ih =>
      intro i hk hi
      cases i with
      | zero => rfl
      | succ i' => exact ih (k - 1) i' (by simp at hk; omega) (by omega)
  have hadd : ∀ j, j < m → ∀ t acc, t ≤ j →
      addPairsLt z0 adj (p1 ++ p2) j t acc = addPairsLt z0 adj p1 j t acc := by
    intro j hj t acc ht
    induction t with
    | zero => rfl
    | succ t' iht =>
      simp only [addPairsLt, iht (by omega)]
      rw [hnth m p1 t' hm (by omega), hnth m p1 j hm hj]
  have hgen : ∀ (k : Nat), k ≤ m → inducedCodeLen z0 adj (p1 ++ p2) k = inducedCodeLen z0 adj p1 k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k' ih =>
      simp only [inducedCodeLen]
      rw [ih (by omega), hadd k' hk k' _ (Nat.le_refl k')]
  exact hgen m (Nat.le_refl m)

theorem nthDef_append_left {α : Type} (d : α) (xs ys : List α) (i : Nat) (hi : i < xs.length) :
    nthDef d (xs ++ ys) i = nthDef d xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by simp at hi; omega)

theorem nthDef_append_right {α : Type} (d : α) (xs ys : List α) (i : Nat) :
    nthDef d (xs ++ ys) (xs.length + i) = nthDef d ys i := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have heq : (x :: rest).length + i = (rest.length + i) + 1 := by simp; omega
    rw [heq]
    exact ih

theorem foldl_add_shift {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

theorem foldl_add_nat_shift (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 :=
  foldl_add_shift xs id init

theorem foldl_add_congr {α : Type} (xs : List α) (f g : α → Nat) (init : Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    xs.foldl (fun acc x => acc + f x) init = xs.foldl (fun acc x => acc + g x) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [h x (List.Mem.head rest)]
    exact ih _ (fun z hz => h z (List.Mem.tail x hz))

theorem foldl_nat_perm {xs ys : List Nat} (h : xs.Perm ys) :
    xs.foldl (· + ·) 0 = ys.foldl (· + ·) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat_shift _ x, foldl_add_nat_shift _ x, ih]
  | swap x y l =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat_shift l (y + x), foldl_add_nat_shift l (x + y)]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_map_range_nthDef {α β : Type} (d : α) (xs : List α) (f : α → β) :
    (List.range xs.length).map (fun i => f (nthDef d xs i)) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1

theorem sumNatRange_nthDef (z0 : Fin 8) {m : Nat} (xs : List (Fin 8)) (hx : xs.length = m) (f : Fin 8 → Nat) :
    sumNatRange m (fun i => f (nthDef z0 xs i)) =
      (xs.map f).foldl (· + ·) 0 := by
  unfold sumNatRange
  subst hx
  have h1 : ∀ (zs : List (Fin 8)) (init : Nat),
      (List.range zs.length).foldl (fun acc i => acc + f (nthDef z0 zs i)) init =
        (zs.map f).foldl (· + ·) init := by
    intro zs
    induction zs with
    | nil => intro init; rfl
    | cons z rest ih =>
      intro init
      simp only [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.map_cons]
      have hm : ∀ (rs : List Nat) (acc0 : Nat),
          (rs.map (· + 1)).foldl (fun acc i => acc + f (nthDef z0 (z :: rest) i)) acc0 =
            rs.foldl (fun acc i => acc + f (nthDef z0 rest i)) acc0 := by
        intro rs
        induction rs with
        | nil => intro acc0; rfl
        | cons y ys ihy =>
          intro acc0; simp only [List.map_cons, List.foldl_cons]; exact ihy _
      have hmap_eq : (List.range rest.length).map Nat.succ = (List.range rest.length).map (· + 1) := rfl
      rw [hmap_eq, hm (List.range rest.length) (init + f (nthDef z0 (z :: rest) 0))]
      exact ih (init + f z)
  exact h1 xs 0

theorem sumNatRangeFrom_nthDef (z0 : Fin 8) {k a : Nat} (roots y : List (Fin 8))
    (hr : roots.length = k) (hy : y.length = a) (f : Fin 8 → Nat) :
    sumNatRangeFrom k (k + a) (fun w => f (nthDef z0 (roots ++ y) w)) =
      (y.map f).foldl (· + ·) 0 := by
  unfold sumNatRangeFrom
  have hsub : k + a - k = a := by omega
  rw [hsub]
  have hc : (List.range a).foldl (fun acc d => acc + f (nthDef z0 (roots ++ y) (k + d))) 0 =
      (List.range y.length).foldl (fun acc d => acc + f (nthDef z0 y d)) 0 := by
    rw [hy]
    apply foldl_add_congr
    intro d _
    rw [← hr, nthDef_append_right]
  rw [hc]
  exact sumNatRange_nthDef z0 y (rfl) f

theorem sigKey_perm_invariant (k a : Nat) (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsymm : IsSymm 8 g8) (roots y1 y2 : List (Fin 8))
    (hr : roots.length = k) (hy1 : y1.length = a) (hperm : y1.Perm y2) :
    sigKey k (k + a) (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y1) (k + a)) =
      sigKey k (k + a) (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y2) (k + a)) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  have hy2 : y2.length = a := hperm.length_eq ▸ hy1
  let m := k + a
  let rMaskG := fun v : Fin 8 =>
    sumNatRange k (fun r => if g8 v (nthDef z8 roots r) then 1 <<< r else 0)
  let degG := fun (y : List (Fin 8)) (v : Fin 8) =>
    ((roots.map (fun u => if g8 v u then 1 else 0)).foldl (· + ·) 0) +
    ((y.map (fun w => if g8 v w then 1 else 0)).foldl (· + ·) 0)
  have hdegG_perm : ∀ v, degG y1 v = degG y2 v := by
    intro v; dsimp only [degG]; congr 1
    exact foldl_nat_perm (hperm.map _)
  let vKeyG := fun (y : List (Fin 8)) (v : Fin 8) =>
    let rm := rMaskG v
    let dg := degG y v
    let s1 := (y.map (fun w => if g8 v w then degG y w else 0)).foldl (· + ·) 0
    let s3 := (y.map (fun w => if g8 v w then rMaskG w else 0)).foldl (· + ·) 0
    (((rm * 8 + dg) * 32 + s1) * 16 + s3)
  have hvKeyG_perm : ∀ v, vKeyG y1 v = vKeyG y2 v := by
    intro v
    dsimp only [vKeyG]
    have h1 : (y1.map (fun w => if g8 v w then degG y1 w else 0)) =
        (y1.map (fun w => if g8 v w then degG y2 w else 0)) := by
      congr 1; funext w; rw [hdegG_perm w]
    have hs1 : (y1.map (fun w => if g8 v w then degG y1 w else 0)).foldl (· + ·) 0 =
        (y2.map (fun w => if g8 v w then degG y2 w else 0)).foldl (· + ·) 0 := by
      rw [h1]; exact foldl_nat_perm (hperm.map _)
    have hs3 : (y1.map (fun w => if g8 v w then rMaskG w else 0)).foldl (· + ·) 0 =
        (y2.map (fun w => if g8 v w then rMaskG w else 0)).foldl (· + ·) 0 :=
      foldl_nat_perm (hperm.map _)
    rw [hdegG_perm v, hs1, hs3]
  have hsig_eq : ∀ (y : List (Fin 8)), y.length = a →
      sigKey k m (inducedCodeLen z8 g8 (roots ++ y) m) =
        (sortNatList (y.map (vKeyG y))).foldl (fun acc x => acc * 16384 + x) 0 := by
    intro y hy
    let c := inducedCodeLen z8 g8 (roots ++ y) m
    have hadj : ∀ u v, u < m → v < m →
        adjBit c u v = g8 (nthDef z8 (roots ++ y) u) (nthDef z8 (roots ++ y) v) :=
      fun u v hu hv => adjBit_inducedCodeLen z8 g8 hirr hsymm (roots ++ y) m u v hu hv
    have hrm_eq : ∀ i, i < a →
        sumNatRange k (fun r => if adjBit c (k + i) r then 1 <<< r else 0) =
          rMaskG (nthDef z8 y i) := by
      intro i hi
      unfold sumNatRange
      apply foldl_add_congr
      intro r hr_mem
      have hrk : r < k := List.mem_range.mp hr_mem
      rw [hadj (k + i) r (by omega) (by omega), ← hr, nthDef_append_right,
          nthDef_append_left z8 roots y r (by rw [hr]; exact hrk)]
    have hdeg_eq : ∀ u, u < m →
        sumNatRange m (fun w => if adjBit c u w then 1 else 0) =
          degG y (nthDef z8 (roots ++ y) u) := by
      intro u hu
      have h1 : sumNatRange m (fun w => if adjBit c u w then 1 else 0) =
          sumNatRange m (fun w => if g8 (nthDef z8 (roots ++ y) u) (nthDef z8 (roots ++ y) w) then 1 else 0) := by
        unfold sumNatRange
        apply foldl_add_congr
        intro w hw_mem
        rw [hadj u w hu (List.mem_range.mp hw_mem)]
      have hlen_ry : (roots ++ y).length = m := by simp [hr, hy, m]
      rw [h1, sumNatRange_nthDef z8 (roots ++ y) hlen_ry (fun w => if g8 (nthDef z8 (roots ++ y) u) w then 1 else 0)]
      rw [List.map_append]
      have hfold : ∀ (l1 l2 : List Nat) (init : Nat),
          (l1 ++ l2).foldl (· + ·) init = l1.foldl (· + ·) init + l2.foldl (· + ·) 0 := by
        intro l1 l2 init
        induction l1 generalizing init with
        | nil => simp; exact foldl_add_nat_shift l2 init
        | cons z zs ihz =>
          simp only [List.cons_append, List.foldl_cons]
          exact ihz (init + z)
      exact hfold _ _ 0
    have hkeys : (List.range (m - k)).map (fun i =>
        let rm := sumNatRange k (fun r => if adjBit c (k + i) r then 1 <<< r else 0)
        let dg := sumNatRange m (fun w => if adjBit c (k + i) w then 1 else 0)
        let s1 := sumNatRangeFrom k m (fun w => if adjBit c (k + i) w then
            sumNatRange m (fun w' => if adjBit c w w' then 1 else 0) else 0)
        let s3 := sumNatRangeFrom k m (fun w => if adjBit c (k + i) w then
            sumNatRange k (fun r => if adjBit c w r then 1 <<< r else 0) else 0)
        (((rm * 8 + dg) * 32 + s1) * 16 + s3)) = y.map (vKeyG y) := by
      have hmk : m - k = a := by omega
      rw [hmk, ← hy, ← list_map_range_nthDef z8 y (vKeyG y), hy]
      apply List.map_congr_left
      intro i hi_mem
      have hi : i < a := List.mem_range.mp hi_mem
      have hrm := hrm_eq i hi
      have hdg := hdeg_eq (k + i) (by omega)
      rw [← hr] at hdg
      rw [nthDef_append_right] at hdg
      rw [hr] at hdg
      have hs1 : sumNatRangeFrom k m (fun w => if adjBit c (k + i) w then
            sumNatRange m (fun w' => if adjBit c w w' then 1 else 0) else 0) =
          (y.map (fun w => if g8 (nthDef z8 y i) w then degG y w else 0)).foldl (· + ·) 0 := by
        have h1 : sumNatRangeFrom k m (fun w => if adjBit c (k + i) w then
              sumNatRange m (fun w' => if adjBit c w w' then 1 else 0) else 0) =
            sumNatRangeFrom k (k + a) (fun w =>
              if g8 (nthDef z8 y i) (nthDef z8 (roots ++ y) w) then
                degG y (nthDef z8 (roots ++ y) w) else 0) := by
          unfold sumNatRangeFrom
          have hm1 : m - k = k + a - k := by omega
          rw [hm1]
          apply foldl_add_congr
          intro d hd_mem
          have hd : d < k + a - k := List.mem_range.mp hd_mem
          have hkd : k + d < m := by omega
          dsimp only
          rw [hadj (k + i) (k + d) (by omega) hkd, hdeg_eq (k + d) hkd, ← hr, nthDef_append_right]
        rw [h1]
        exact sumNatRangeFrom_nthDef z8 roots y hr hy (fun w => if g8 (nthDef z8 y i) w then degG y w else 0)
      have hs3 : sumNatRangeFrom k m (fun w => if adjBit c (k + i) w then
            sumNatRange k (fun r => if adjBit c w r then 1 <<< r else 0) else 0) =
          (y.map (fun w => if g8 (nthDef z8 y i) w then rMaskG w else 0)).foldl (· + ·) 0 := by
        have h1 : sumNatRangeFrom k m (fun w => if adjBit c (k + i) w then
              sumNatRange k (fun r => if adjBit c w r then 1 <<< r else 0) else 0) =
            sumNatRangeFrom k (k + a) (fun w =>
              if g8 (nthDef z8 y i) (nthDef z8 (roots ++ y) w) then
                rMaskG (nthDef z8 (roots ++ y) w) else 0) := by
          unfold sumNatRangeFrom
          have hm1 : m - k = k + a - k := by omega
          rw [hm1]
          apply foldl_add_congr
          intro d hd_mem
          have hd : d < k + a - k := List.mem_range.mp hd_mem
          have hkd : k + d < m := by omega
          dsimp only
          have hrm_w : sumNatRange k (fun r => if adjBit c (k + d) r then 1 <<< r else 0) =
              rMaskG (nthDef z8 (roots ++ y) (k + d)) := by
            rw [← hr, nthDef_append_right, hr]
            exact hrm_eq d (by omega)
          rw [hadj (k + i) (k + d) (by omega) hkd, hrm_w, ← hr, nthDef_append_right]
        rw [h1]
        exact sumNatRangeFrom_nthDef z8 roots y hr hy (fun w => if g8 (nthDef z8 y i) w then rMaskG w else 0)
      dsimp only
      rw [hrm, hdg, hs1, hs3]
    unfold sigKey
    dsimp only
    rw [hkeys]
  rw [hsig_eq y1 hy1, hsig_eq y2 hy2]
  have hmap_perm : (y1.map (vKeyG y1)).Perm (y2.map (vKeyG y2)) := by
    have h1 : y1.map (vKeyG y1) = y1.map (vKeyG y2) := by
      congr 1; funext v; exact hvKeyG_perm v
    rw [h1]
    exact hperm.map _
  rw [sortNatList_eq_of_perm hmap_perm]

def swapListAt {α : Type} : Nat → List α → List α
  | 0, x :: y :: rest => y :: x :: rest
  | s + 1, x :: rest => x :: swapListAt s rest
  | _, xs => xs

theorem length_swapListAt {α : Type} :
    ∀ (s : Nat) (xs : List α), (swapListAt s xs).length = xs.length
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | s + 1, _ :: rest => by simp [swapListAt, length_swapListAt s rest]

theorem perm_invariant_of_swapListAt {α β : Type} {l1 l2 : List α} (h : l1.Perm l2)
    (n : Nat) (hn : l1.length = n) (f : List α → β)
    (hswap : ∀ (m : Nat) (l : List α) (s : Nat),
      l.length = m → s + 1 < m → f (swapListAt s l) = f l) :
    f l1 = f l2 := by
  induction h generalizing n f with
  | nil => rfl
  | @cons x l1' _ _ ih =>
    have hn' : l1'.length = n - 1 := by simp at hn; omega
    exact ih (n - 1) hn' (fun l => f (x :: l)) (fun m l s hl hs =>
      hswap (m + 1) (x :: l) (s + 1) (by simp [hl]) (by omega))
  | swap x y l =>
    exact (hswap n (y :: x :: l) 0 hn (by simp at hn; omega)).symm
  | @trans l1' _ _ h1 _ ih1 ih2 =>
    have hlen2 : _ = n := h1.length_eq ▸ hn
    exact (ih1 n hn f hswap).trans (ih2 n hlen2 f hswap)

def swapAdjCode (m p code : Nat) : Nat :=
  let sw (x : Nat) := if x == p then p + 1 else if x == p + 1 then p else x
  (List.range m).foldl (fun acc j =>
    (List.range j).foldl (fun acc i =>
      if adjBit code (sw i) (sw j) then acc + 2 ^ pairBit i j else acc) acc) 0

def swapAdjUpper (k m tc s upper : Nat) : Nat :=
  let shift := k * (k - 1) / 2
  (swapAdjCode m (k + s) (tc + (upper <<< shift))) >>> shift

theorem inducedCodeLen_eq_foldl (z0 : Fin 8) (g8 : Fin 8 → Fin 8 → Bool) (verts : List (Fin 8)) :
    ∀ m, inducedCodeLen z0 g8 verts m =
      (List.range m).foldl (fun acc j =>
        (List.range j).foldl (fun acc i =>
          if g8 (nthDef z0 verts i) (nthDef z0 verts j) then
            acc + 2 ^ pairBit i j
          else acc) acc) 0
  | 0 => rfl
  | m + 1 => by
    have ih := inducedCodeLen_eq_foldl z0 g8 verts m
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    simp only [inducedCodeLen]
    clear ih
    have hadd : ∀ (t acc : Nat),
        addPairsLt z0 g8 verts m t acc =
          (List.range t).foldl (fun acc i =>
            if g8 (nthDef z0 verts i) (nthDef z0 verts m) then
              acc + 2 ^ pairBit i m
            else acc) acc := by
      intro t
      induction t with
      | zero => intro acc; rfl
      | succ t' iht =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← iht acc]
        rfl
    exact hadd m _

theorem nthDef_swapListAt {α : Type} (d : α) :
    ∀ (s : Nat) (xs : List α) (i : Nat), s + 1 < xs.length →
      nthDef d (swapListAt s xs) i =
        nthDef d xs (if i == s then s + 1 else if i == s + 1 then s else i)
  | 0, x :: y :: rest, 0, _ => rfl
  | 0, x :: y :: rest, 1, _ => rfl
  | 0, x :: y :: rest, i + 2, _ => rfl
  | s + 1, x :: rest, 0, _ => rfl
  | s + 1, x :: rest, i + 1, hs => by
    simp only [swapListAt, nthDef]
    have hs' : s + 1 < rest.length := by simp at hs; omega
    have hih := nthDef_swapListAt d s rest i hs'
    rw [hih]
    by_cases his : i = s
    · subst his; simp [nthDef]
    · by_cases his1 : i = s + 1
      · subst his1
        have h1 : (s + 1 + 1 == s + 1) = false := beq_false_of_ne (by omega)
        have h2 : (s + 1 == s) = false := beq_false_of_ne (by omega)
        simp [h1, h2, nthDef]
      · have h1 : (i + 1 == s + 1) = false := beq_false_of_ne (by omega)
        have h2 : (i + 1 == s + 1 + 1) = false := beq_false_of_ne (by omega)
        have h3 : (i == s) = false := beq_false_of_ne (by omega)
        have h4 : (i == s + 1) = false := beq_false_of_ne (by omega)
        simp [h1, h2, h3, h4, nthDef]

theorem swapListAt_append_right {α : Type} :
    ∀ (roots y : List α) (s : Nat),
      roots ++ swapListAt s y = swapListAt (roots.length + s) (roots ++ y)
  | [], y, s => by simp
  | x :: xs, y, s => by
    simp only [List.cons_append, List.length_cons]
    have heq : xs.length + 1 + s = (xs.length + s) + 1 := by omega
    rw [heq]
    simp only [swapListAt, swapListAt_append_right xs y s]

theorem inducedCodeLen_swapAdjUpper (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsymm : IsSymm 8 g8)
    (k a tc s : Nat) (roots y : List (Fin 8))
    (hr : roots.length = k) (hy : y.length = a) (hs : s + 1 < a)
    (htc : inducedCodeLen ⟨0, by decide⟩ g8 roots k = tc) :
    (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ swapListAt s y) (k + a)) >>> (k * (k - 1) / 2) =
      swapAdjUpper k (k + a) tc s ((inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (k + a)) >>> (k * (k - 1) / 2)) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let m := k + a
  let shift := k * (k - 1) / 2
  let c := inducedCodeLen z8 g8 (roots ++ y) m
  have hmod : c % 2 ^ shift = tc := by
    rw [inducedCodeLen_mod_prefix z8 g8 (roots ++ y) k m (by omega)]
    rw [inducedCodeLen_take z8 g8 k roots y (by omega), htc]
  have hc_eq : tc + ((c >>> shift) <<< shift) = c := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, ← hmod, Nat.mul_comm]
    have hdm := Nat.div_add_mod c (2 ^ shift)
    omega
  unfold swapAdjUpper
  dsimp only [shift]
  rw [hc_eq]
  congr 1
  rw [inducedCodeLen_eq_foldl z8 g8 (roots ++ swapListAt s y) m]
  unfold swapAdjCode
  have hlen : (roots ++ y).length = m := by simp [hr, hy, m]
  have hgen : ∀ (js' : List Nat) (acc' : Nat), (∀ j ∈ js', j < m) →
      js'.foldl (fun acc j =>
        (List.range j).foldl (fun acc i =>
          if g8 (nthDef z8 (roots ++ swapListAt s y) i) (nthDef z8 (roots ++ swapListAt s y) j) then
            acc + 2 ^ pairBit i j else acc) acc) acc' =
      js'.foldl (fun acc j =>
        (List.range j).foldl (fun acc i =>
          if adjBit c (if i == k + s then k + s + 1 else if i == k + s + 1 then k + s else i)
                       (if j == k + s then k + s + 1 else if j == k + s + 1 then k + s else j) then
            acc + 2 ^ pairBit i j else acc) acc) acc' := by
    have hinner : ∀ j, j < m → ∀ (is : List Nat) (acc : Nat),
        (∀ i ∈ is, i < j) →
        is.foldl (fun acc i =>
          if g8 (nthDef z8 (roots ++ swapListAt s y) i) (nthDef z8 (roots ++ swapListAt s y) j) then
            acc + 2 ^ pairBit i j else acc) acc =
        is.foldl (fun acc i =>
          if adjBit c (if i == k + s then k + s + 1 else if i == k + s + 1 then k + s else i)
                       (if j == k + s then k + s + 1 else if j == k + s + 1 then k + s else j) then
            acc + 2 ^ pairBit i j else acc) acc := by
      intro j hj is acc his
      induction is generalizing acc with
      | nil => rfl
      | cons i rest ih =>
        have hi : i < j := his i (List.Mem.head rest)
        simp only [List.foldl_cons]
        have hsw_i : nthDef z8 (roots ++ swapListAt s y) i =
            nthDef z8 (roots ++ y) (if i == k + s then k + s + 1 else if i == k + s + 1 then k + s else i) := by
          rw [swapListAt_append_right, hr]
          exact nthDef_swapListAt z8 (k + s) (roots ++ y) i (by rw [hlen]; omega)
        have hsw_j : nthDef z8 (roots ++ swapListAt s y) j =
            nthDef z8 (roots ++ y) (if j == k + s then k + s + 1 else if j == k + s + 1 then k + s else j) := by
          rw [swapListAt_append_right, hr]
          exact nthDef_swapListAt z8 (k + s) (roots ++ y) j (by rw [hlen]; omega)
        have hsw_lt : ∀ x, x < m →
            (if x == k + s then k + s + 1 else if x == k + s + 1 then k + s else x) < m := by
          intro x hx; split <;> (try split) <;> omega
        have hadj := adjBit_inducedCodeLen z8 g8 hirr hsymm (roots ++ y) m
          (if i == k + s then k + s + 1 else if i == k + s + 1 then k + s else i)
          (if j == k + s then k + s + 1 else if j == k + s + 1 then k + s else j)
          (hsw_lt i (by omega)) (hsw_lt j hj)
        have hstep : (if g8 (nthDef z8 (roots ++ swapListAt s y) i) (nthDef z8 (roots ++ swapListAt s y) j) then
              acc + 2 ^ pairBit i j else acc) =
            (if adjBit c (if i == k + s then k + s + 1 else if i == k + s + 1 then k + s else i)
                         (if j == k + s then k + s + 1 else if j == k + s + 1 then k + s else j) then
              acc + 2 ^ pairBit i j else acc) := by
          rw [hsw_i, hsw_j, ← hadj]
        rw [hstep]
        exact ih _ (fun z hz => his z (List.Mem.tail i hz))
    intro js' acc' hjs'
    induction js' generalizing acc' with
    | nil => rfl
    | cons j rest ihj =>
      have hj : j < m := hjs' j (List.Mem.head rest)
      simp only [List.foldl_cons]
      rw [hinner j hj (List.range j) acc' (fun i hi => List.mem_range.mp hi)]
      exact ihj _ (fun z hz => hjs' z (List.Mem.tail j hz))
  exact hgen (List.range m) 0 (fun j hj => List.mem_range.mp hj)

theorem famTree_perm_inv (k a tc ebits : Nat) (tree : NatTree)
    (hebits : ebits = (k + a) * (k + a - 1) / 2 - k * (k - 1) / 2)
    (hchk : ((List.range (a - 1)).all fun s =>
      allRangeAux ebits 0 (1 <<< ebits) fun upper =>
        tree.getD 0 (swapAdjUpper k (k + a) tc s upper) == tree.getD 0 upper) = true) :
    ∀ (g8 : Fin 8 → Fin 8 → Bool) (roots y1 y2 : List (Fin 8)),
      IsIrrefl 8 g8 → IsSymm 8 g8 →
      roots.length = k → y1.length = a → y1.Perm y2 →
      inducedCodeLen ⟨0, by decide⟩ g8 roots k = tc →
      tree.getD 0 (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y1) (k + a) >>> (k * (k - 1) / 2)) =
        tree.getD 0 (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y2) (k + a) >>> (k * (k - 1) / 2)) := by
  intro g8 roots y1 y2 hirr hsymm hr hy1 hperm htc
  have hswap : ∀ (m : Nat) (l : List (Fin 8)) (s : Nat),
      l.length = m → s + 1 < m →
      (fun y : List (Fin 8) =>
        if y.length == a then
          tree.getD 0 (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (k + a) >>> (k * (k - 1) / 2))
        else 0) (swapListAt s l) =
      (fun y : List (Fin 8) =>
        if y.length == a then
          tree.getD 0 (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (k + a) >>> (k * (k - 1) / 2))
        else 0) l := by
    intro m l s hl hs
    have hsw_len : (swapListAt s l).length = l.length := length_swapListAt s l
    by_cases hla : m = a
    · have hl_a : l.length = a := by omega
      have hsw_a : (swapListAt s l).length = a := by omega
      simp only [hl_a, hsw_a, beq_self_eq_true, ↓reduceIte]
      rw [inducedCodeLen_swapAdjUpper g8 hirr hsymm k a tc s roots l hr hl_a (by omega) htc]
      have hup_lt : inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ l) (k + a) >>> (k * (k - 1) / 2) < 1 <<< ebits := by
        have hlt := inducedCodeLen_lt ⟨0, by decide⟩ g8 (roots ++ l) (k + a)
        rw [Nat.shiftLeft_eq, hebits, Nat.shiftRight_eq_div_pow]
        have hle : k * (k - 1) / 2 ≤ (k + a) * (k + a - 1) / 2 := by
          have : k * (k - 1) ≤ (k + a) * (k + a - 1) := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hpow_eq : 2 ^ (k * (k - 1) / 2) * (1 * 2 ^ ((k + a) * (k + a - 1) / 2 - k * (k - 1) / 2)) =
            2 ^ ((k + a) * (k + a - 1) / 2) := by
          rw [Nat.one_mul, ← Nat.pow_add]; congr 1; omega
        exact Nat.div_lt_of_lt_mul (by rw [hpow_eq]; exact hlt)
      have hs_lt : s < a - 1 := by omega
      have h1 := List.all_eq_true.mp hchk s (List.mem_range.mpr hs_lt)
      have hle2 : 1 <<< ebits ≤ 2 ^ ebits := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.le_refl _
      have h2 := allRangeAux_sound ebits 0 (1 <<< ebits) _ hle2 h1 _ (Nat.zero_le _) (by simpa using hup_lt)
      exact of_decide_eq_true (by simpa using h2)
    · have hne : (l.length == a) = false := beq_false_of_ne (by omega)
      have hne2 : ((swapListAt s l).length == a) = false := beq_false_of_ne (by omega)
      simp [hne, hne2]
  have hp := perm_invariant_of_swapListAt hperm a hy1 (fun y : List (Fin 8) =>
      if y.length == a then
        tree.getD 0 (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (k + a) >>> (k * (k - 1) / 2))
      else 0) hswap
  have hy2 : y2.length = a := hperm.length_eq ▸ hy1
  simpa [hy1, hy2] using hp

/- ========================================================================= -/
/- 4. `sumPermStep` (`(8 - t)!`) & `subsetsWithRem` (`a!`) Factorization     -/
/- ========================================================================= -/

def sumPermStep (rem : List (Fin 8)) : Nat → List (Fin 8) → (List (Fin 8) → List (Fin 8) → Int) → Int
  | 0, acc, F => F acc.reverse rem
  | k + 1, acc, F =>
    sumList rem (fun y => sumPermStep (rem.erase y) k (y :: acc) F)

def subsetsWithRem : Nat → List (Fin 8) → List (List (Fin 8) × List (Fin 8))
  | 0, xs => [([], xs)]
  | _ + 1, [] => []
  | a + 1, x :: xs =>
    ((subsetsWithRem a xs).map (fun (ys, rem) => (x :: ys, rem))) ++
    ((subsetsWithRem (a + 1) xs).map (fun (ys, rem) => (ys, x :: rem)))

theorem sumPermStep_congr (rem : List (Fin 8)) :
    ∀ (k : Nat) (acc : List (Fin 8)) (F G : List (Fin 8) → List (Fin 8) → Int),
      (∀ p r, p.length = acc.length + k → F p r = G p r) →
      sumPermStep rem k acc F = sumPermStep rem k acc G
  | 0, acc, F, G, h => h acc.reverse rem (by simp)
  | k + 1, acc, F, G, h => by
    simp only [sumPermStep]
    apply sumList_congr; intro y _
    exact sumPermStep_congr (rem.erase y) k (y :: acc) F G (fun p r hp => h p r (by simp at hp ⊢; omega))

theorem sumPermStep_acc_shift (rem : List (Fin 8)) :
    ∀ (k : Nat) (acc : List (Fin 8)) (F : List (Fin 8) → List (Fin 8) → Int),
      sumPermStep rem k acc F = sumPermStep rem k [] (fun p r => F (acc.reverse ++ p) r)
  | 0, acc, F => by simp [sumPermStep]
  | k + 1, acc, F => by
    simp only [sumPermStep]
    apply sumList_congr; intro y _
    rw [sumPermStep_acc_shift (rem.erase y) k (y :: acc) F]
    rw [sumPermStep_acc_shift (rem.erase y) k [y] (fun p r => F (acc.reverse ++ p) r)]
    apply sumPermStep_congr
    intro p r _
    simp

theorem sumPermStep_add (rem : List (Fin 8)) :
    ∀ (t1 t2 : Nat) (F : List (Fin 8) → List (Fin 8) → Int),
      sumPermStep rem (t1 + t2) [] F =
        sumPermStep rem t1 [] (fun p1 r1 => sumPermStep r1 t2 [] (fun p2 r2 => F (p1 ++ p2) r2))
  | 0, t2, F => by simp [sumPermStep]
  | t1 + 1, t2, F => by
    rw [Nat.add_right_comm t1 1 t2]
    simp only [sumPermStep]
    apply sumList_congr; intro y _
    rw [sumPermStep_acc_shift (rem.erase y) (t1 + t2) [y] F]
    rw [sumPermStep_acc_shift (rem.erase y) t1 [y] (fun p1 r1 => sumPermStep r1 t2 [] (fun p2 r2 => F (p1 ++ p2) r2))]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [sumPermStep_add (rem.erase y) t1 t2 (fun p r => F ([y] ++ p) r)]
    apply sumPermStep_congr
    intro p1 r1 _
    apply sumPermStep_congr
    intro p2 r2 _
    simp

private theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
private theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem sumList_append_priv {α : Type} (xs ys : List α) (f : α → Int) :
    sumList (xs ++ ys) f = sumList xs f + sumList ys f := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp [sumList, ih]; omega

private theorem sumList_map_priv {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumList (xs.map g) f = sumList xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sumList, ih]

private theorem list_foldl_congr {α β : Type} (xs : List α) (init : β) (f g : β → α → β)
    (h : ∀ acc x, x ∈ xs → f acc x = g acc x) :
    xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [h init x (List.Mem.head rest)]
    exact ih (g init x) (fun acc y hy => h acc y (List.Mem.tail x hy))

theorem sumPermStep_smul (rem : List (Fin 8)) :
    ∀ (k : Nat) (acc : List (Fin 8)) (c : Int) (F : List (Fin 8) → List (Fin 8) → Int),
      sumPermStep rem k acc (fun p r => c * F p r) = c * sumPermStep rem k acc F
  | 0, acc, c, F => rfl
  | k + 1, acc, c, F => by
    simp only [sumPermStep]
    have h1 : ∀ y ∈ rem, sumPermStep (rem.erase y) k (y :: acc) (fun p r => c * F p r) =
        c * sumPermStep (rem.erase y) k (y :: acc) F :=
      fun y _ => sumPermStep_smul (rem.erase y) k (y :: acc) c F
    rw [sumList_congr h1, sumList_smul_left]

theorem partialBij_step {m : Nat} {rem : List (Fin 8)} {π : Fin 8 → Fin 8} {y : Fin 8}
    (hm8 : m + 1 ≤ 8) (_hlen : rem.length = m + 1)
    (hpb : PartialBij (8 - (m + 1)) rem π) (hy : y ∈ rem) :
    PartialBij (8 - m) (rem.erase y) (fun i => if i.val == 7 - m then y else π i) := by
  let k := 7 - m
  have hk_eq : 8 - (m + 1) = k := by omega
  have hk_next : 8 - m = k + 1 := by omega
  rw [hk_eq] at hpb
  rw [hk_next]
  let rem' := rem.erase y
  let π' : Fin 8 → Fin 8 := fun i => if i.val == k then y else π i
  have hnod' : rem'.Nodup := nodup_erase rem y hpb.1
  have hlen' : rem'.length = 8 - (k + 1) := by
    rw [List.length_erase_of_mem hy, hpb.2.1]; omega
  have hnotin' : ∀ i : Fin 8, i.val < k + 1 → π' i ∉ rem' := by
    intro i hi hmem
    rw [mem_erase_iff_ne hpb.1] at hmem
    by_cases hik : i.val = k
    · have hpi : π' i = y := by simp [π', hik]
      rw [hpi] at hmem; exact hmem.2 rfl
    · have hpi : π' i = π i := by
        dsimp only [π']; split
        · rename_i hbeq; exfalso; exact hik (beq_iff_eq.mp hbeq)
        · rfl
      rw [hpi] at hmem; exact hpb.2.2.1 i (by omega) hmem.1
  have hinj' : ∀ i j : Fin 8, i.val < k + 1 → j.val < k + 1 → π' i = π' j → i = j := by
    intro i j hi hj heq
    by_cases hik : i.val = k <;> by_cases hjk : j.val = k
    · exact Fin.ext (by omega)
    · have hpi : π' i = y := by simp [π', hik]
      have hpj : π' j = π j := by
        dsimp only [π']; split
        · rename_i hbeq; exfalso; exact hjk (beq_iff_eq.mp hbeq)
        · rfl
      rw [hpi, hpj] at heq; exact False.elim (hpb.2.2.1 j (by omega) (heq ▸ hy))
    · have hpi : π' i = π i := by
        dsimp only [π']; split
        · rename_i hbeq; exfalso; exact hik (beq_iff_eq.mp hbeq)
        · rfl
      have hpj : π' j = y := by simp [π', hjk]
      rw [hpi, hpj] at heq; exact False.elim (hpb.2.2.1 i (by omega) (heq.symm ▸ hy))
    · have hpi : π' i = π i := by
        dsimp only [π']; split
        · rename_i hbeq; exfalso; exact hik (beq_iff_eq.mp hbeq)
        · rfl
      have hpj : π' j = π j := by
        dsimp only [π']; split
        · rename_i hbeq; exfalso; exact hjk (beq_iff_eq.mp hbeq)
        · rfl
      rw [hpi, hpj] at heq; exact hpb.2.2.2.1 i j (by omega) (by omega) heq
  have hsurj' : ∀ z : Fin 8, z ∉ rem' → ∃ i : Fin 8, i.val < k + 1 ∧ π' i = z := by
    intro z hz
    by_cases hzy : z = y
    · subst hzy
      have hk8 : k < 8 := by dsimp [k]; omega
      refine ⟨⟨k, hk8⟩, by dsimp [k] at hk_next ⊢; omega, ?_⟩
      simp [π']
    · have hzrem : z ∉ rem := fun hzm => hz ((mem_erase_iff_ne hpb.1).mpr ⟨hzm, hzy⟩)
      obtain ⟨i, hik, hiq⟩ := hpb.2.2.2.2 z hzrem
      have hpi : π' i = z := by
        dsimp only [π']; split
        · rename_i hbeq; exfalso; have h1 : i.val = k := beq_iff_eq.mp hbeq; omega
        · exact hiq
      exact ⟨i, by omega, hpi⟩
  exact ⟨hnod', hlen', hnotin', hinj', hsurj'⟩

theorem sumS8Aux_const_of_slice :
    ∀ (m : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) (f : (Fin 8 → Fin 8) → Int) (c : Int),
      m ≤ 8 → rem.Nodup → rem.length = m → PartialBij (8 - m) rem π →
      (∀ p, IsPerm8 p → (∀ i : Fin 8, i.val < 8 - m → p i = π i) → f p = c) →
      sumS8Aux m rem π f = Int.ofNat (factNat m) * c
  | 0, rem, π, f, c, _, _, hlen, hpb, hindep => by
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    have hperm : IsPerm8 π := by
      refine ⟨fun a b h => hpb.2.2.2.1 a b (by omega) (by omega) h, fun b => ?_⟩
      obtain ⟨a, _, ha⟩ := hpb.2.2.2.2 b (by simp)
      exact ⟨a, ha⟩
    have hfp := hindep π hperm (fun _ _ => rfl)
    simp [sumS8Aux, factNat, hfp]
  | m + 1, rem, π, f, c, hm8, hnod, hlen, hpb, hindep => by
    simp only [sumS8Aux]
    have hconst : ∀ y ∈ rem,
        sumS8Aux m (rem.erase y) (fun i => if i.val == 7 - m then y else π i) f =
          Int.ofNat (factNat m) * c := by
      intro y hy
      apply sumS8Aux_const_of_slice m (rem.erase y) _ f c (by omega) (nodup_erase rem y hnod)
        (by rw [List.length_erase_of_mem hy, hlen]; omega) (partialBij_step hm8 hlen hpb hy)
      intro p hp hagree
      apply hindep p hp
      intro i hi
      have hne : (i.val == 7 - m) = false := beq_false_of_ne (by omega)
      have hpi := hagree i (by omega)
      simpa [hne] using hpi
    rw [sumList_congr hconst, sumList_const, hlen]
    have hfact : Int.ofNat (factNat (m + 1)) = Int.ofNat (m + 1) * Int.ofNat (factNat m) :=
      int_ofNat_mul (m + 1) (factNat m)
    rw [hfact, Int.mul_assoc]

theorem sliceVec8_step_eq (d : Fin 8) (π : Fin 8 → Fin 8) (t : Nat) (y : Fin 8)
    (ht : t < 8) :
    sliceVec8 d (fun i => if i.val == t then y else π i) 0 (t + 1) =
      sliceVec8 d π 0 t ++ [y] := by
  have hgen : ∀ (start len : Nat), start + len ≤ t →
      sliceVec8 d (fun i => if i.val == t then y else π i) start len = sliceVec8 d π start len := by
    intro start len hle
    induction len generalizing start with
    | zero => rfl
    | succ len' ih =>
      have hs : start < 8 := by omega
      have hb : (start == t) = false := beq_false_of_ne (by omega)
      simp only [sliceVec8, hs, ↓reduceDIte, hb, Bool.false_eq_true]
      congr 1
      exact ih (start + 1) (by omega)
  have hstep : ∀ (start len : Nat) (hs : start < 8),
      sliceVec8 d (fun i => if i.val == t then y else π i) start (len + 1) =
        (if start == t then y else π ⟨start, hs⟩) ::
          sliceVec8 d (fun i => if i.val == t then y else π i) (start + 1) len := by
    intro start len hs
    simp [sliceVec8, hs]
  have hsplit : ∀ (len start : Nat), start + len < 8 →
      sliceVec8 d (fun i => if i.val == t then y else π i) start (len + 1) =
        sliceVec8 d (fun i => if i.val == t then y else π i) start len ++
          [if h : start + len < 8 then (if start + len == t then y else π ⟨start + len, h⟩) else d] := by
    intro len
    induction len with
    | zero =>
      intro start hle
      have hs : start < 8 := by omega
      simp [sliceVec8, hs]
    | succ len' ih =>
      intro start hle
      have hs : start < 8 := by omega
      rw [hstep start (len' + 1) hs, hstep start len' hs, ih (start + 1) (by omega), List.cons_append]
      congr 2
      have heq : start + 1 + len' = start + (len' + 1) := by omega
      simp [heq]
  have heq_lt : (if h : 0 + t < 8 then (if 0 + t == t then y else π ⟨0 + t, h⟩) else d) = y := by
    simp [ht]
  rw [hsplit t 0 (by omega), heq_lt, hgen 0 t (by omega)]

theorem sumS8_eq_fact_mul_sumPermStep (t : Nat) (ht : t ≤ 8)
    (f : (Fin 8 → Fin 8) → Int) (F : List (Fin 8) → Int)
    (hf : ∀ π, IsPerm8 π → f π = F (sliceVec8 ⟨0, by decide⟩ π 0 t)) :
    sumS8 f = Int.ofNat (factNat (8 - t)) * sumPermStep (List.finRange 8) t [] (fun p _ => F p) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  have hgen : ∀ (k : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) (acc : List (Fin 8)),
      k ≤ t → rem.Nodup → rem.length = 8 - (t - k) → PartialBij (t - k) rem π →
      acc.reverse = sliceVec8 z8 π 0 (t - k) →
      sumS8Aux (8 - (t - k)) rem π f =
        Int.ofNat (factNat (8 - t)) * sumPermStep rem k acc (fun p _ => F p) := by
    intro k
    induction k with
    | zero =>
      intro rem π acc _ hnod hlen hpb hacc
      have hsub : t - 0 = t := Nat.sub_zero t
      rw [hsub] at hlen hpb hacc ⊢
      simp only [sumPermStep, hacc]
      have hpb' : PartialBij (8 - (8 - t)) rem π := by
        have heq : 8 - (8 - t) = t := by omega
        rwa [heq]
      apply sumS8Aux_const_of_slice (8 - t) rem π f (F (sliceVec8 z8 π 0 t)) (by omega) hnod hlen hpb'
      intro p hp hagree
      rw [hf p hp]
      congr 1
      have hslice_eq : ∀ (start len : Nat), start + len ≤ t →
          sliceVec8 z8 p start len = sliceVec8 z8 π start len := by
        intro start len hle
        induction len generalizing start with
        | zero => rfl
        | succ len' ih =>
          have hs : start < 8 := by omega
          simp only [sliceVec8, hs, ↓reduceDIte]
          have hlt : start < 8 - (8 - t) := by omega
          rw [hagree ⟨start, hs⟩ hlt, ih (start + 1) (by omega)]
      exact hslice_eq 0 t (by omega)
    | succ k' ih =>
      intro rem π acc hk hnod hlen hpb hacc
      have hm_eq : 8 - (t - (k' + 1)) = (8 - (t - k')) + 1 := by omega
      have h7m : 7 - (8 - (t - k')) = t - (k' + 1) := by omega
      rw [hm_eq]
      simp only [sumS8Aux, sumPermStep, h7m]
      have hstep : ∀ y ∈ rem,
          sumS8Aux (8 - (t - k')) (rem.erase y) (fun i => if i.val == t - (k' + 1) then y else π i) f =
            Int.ofNat (factNat (8 - t)) * sumPermStep (rem.erase y) k' (y :: acc) (fun p _ => F p) := by
        intro y hy
        have hm8 : (8 - (t - k')) + 1 ≤ 8 := by omega
        have hlen' : rem.length = (8 - (t - k')) + 1 := by omega
        have hpb0 : PartialBij (8 - ((8 - (t - k')) + 1)) rem π := by
          have heq : 8 - ((8 - (t - k')) + 1) = t - (k' + 1) := by omega
          rw [heq]; exact hpb
        have hpb' := partialBij_step hm8 hlen' hpb0 hy
        have heq1 : 8 - (8 - (t - k')) = t - k' := by omega
        have heq2 : 7 - (8 - (t - k')) = t - (k' + 1) := by omega
        rw [heq1, heq2] at hpb'
        apply ih (rem.erase y) _ (y :: acc) (by omega) (nodup_erase rem y hnod)
          (by rw [List.length_erase_of_mem hy, hlen]; omega) hpb'
        simp only [List.reverse_cons, hacc]
        have heq3 : t - k' = (t - (k' + 1)) + 1 := by omega
        rw [heq3]
        exact (sliceVec8_step_eq z8 π (t - (k' + 1)) y (by omega)).symm
      rw [sumList_congr hstep, ← sumList_smul_left]
  have hpb0 : PartialBij 0 (List.finRange 8) (fun i => i) := by
    refine ⟨List.nodup_finRange 8, by simp, fun i hi => by omega, fun i j hi => by omega, ?_⟩
    intro y hy; exact False.elim (hy (List.mem_finRange y))
  have hlen0 : (List.finRange 8).length = 8 - (t - t) := by simp
  have hpb_t : PartialBij (t - t) (List.finRange 8) (fun i => i) := by simpa using hpb0
  have hacc0 : ([] : List (Fin 8)).reverse = sliceVec8 z8 (fun i => i) 0 (t - t) := by simp [sliceVec8]
  have h := hgen t (List.finRange 8) (fun i => i) [] (Nat.le_refl t) (List.nodup_finRange 8) hlen0 hpb_t hacc0
  simpa [sumS8] using h

theorem sumPermStep_x_cons_split :
    ∀ (k : Nat) (x : Fin 8) (xs : List (Fin 8)) (acc : List (Fin 8))
      (G : List (Fin 8) → List (Fin 8) → Int),
      (x :: xs).Nodup →
      (∀ y1 y2 r1 r2, y1.Perm y2 → r1.Perm r2 → G y1 r1 = G y2 r2) →
      sumPermStep (x :: xs) k acc G =
        (match k with
        | 0 => G acc.reverse (x :: xs)
        | k' + 1 =>
          Int.ofNat (k' + 1) * sumPermStep xs k' (x :: acc) G +
          sumPermStep xs (k' + 1) acc (fun p r => G p (x :: r)))
  | 0, x, xs, acc, G, _, _ => rfl
  | k' + 1, x, xs, acc, G, hnod, hperm => by
    have hx_notin : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    simp only [sumPermStep, sumList, List.erase_cons_head]
    have htail : ∀ y ∈ xs,
        sumPermStep ((x :: xs).erase y) k' (y :: acc) G =
          sumPermStep (x :: xs.erase y) k' (y :: acc) G := by
      intro y hy
      have hne : x ≠ y := fun h => hx_notin (h ▸ hy)
      have hb : (x == y) = false := beq_false_of_ne hne
      simp [hb]
    rw [sumList_congr htail]
    cases k' with
    | zero =>
      have h1 : Int.ofNat (0 + 1) = 1 := rfl
      simp only [sumPermStep, List.reverse_cons, h1, Int.one_mul]
    | succ k'' =>
      have hsplit_y : ∀ y ∈ xs,
          sumPermStep (x :: xs.erase y) (k'' + 1) (y :: acc) G =
            Int.ofNat (k'' + 1) * sumPermStep (xs.erase y) k'' (x :: y :: acc) G +
            sumPermStep (xs.erase y) (k'' + 1) (y :: acc) (fun p r => G p (x :: r)) := by
        intro y _
        have hnod_y : (x :: xs.erase y).Nodup := List.nodup_cons.mpr ⟨fun h => hx_notin (List.mem_of_mem_erase h), nodup_erase xs y hxs_nod⟩
        exact sumPermStep_x_cons_split (k'' + 1) x (xs.erase y) (y :: acc) G hnod_y hperm
      rw [sumList_congr hsplit_y, sumList_add]
      have hswap_xy : ∀ y ∈ xs,
          sumPermStep (xs.erase y) k'' (x :: y :: acc) G =
            sumPermStep (xs.erase y) k'' (y :: x :: acc) G := by
        intro y _
        rw [sumPermStep_acc_shift (xs.erase y) k'' (x :: y :: acc) G]
        rw [sumPermStep_acc_shift (xs.erase y) k'' (y :: x :: acc) G]
        apply sumPermStep_congr
        intro p r _
        apply hperm _ _ _ _ _ (List.Perm.refl r)
        simp only [List.reverse_cons, List.append_assoc]
        exact List.Perm.append_left acc.reverse (List.Perm.append_right p (List.Perm.swap x y []))
      have hsmul1 : sumList xs (fun y => Int.ofNat (k'' + 1) * sumPermStep (xs.erase y) k'' (x :: y :: acc) G) =
          sumList xs (fun y => Int.ofNat (k'' + 1) * sumPermStep (xs.erase y) k'' (y :: x :: acc) G) :=
        sumList_congr (fun y hy => by rw [hswap_xy y hy])
      have hsmul : sumList xs (fun y => Int.ofNat (k'' + 1) * sumPermStep (xs.erase y) k'' (x :: y :: acc) G) =
          Int.ofNat (k'' + 1) * sumPermStep xs (k'' + 1) (x :: acc) G := by
        rw [hsmul1, sumList_smul_left]
        rfl
      have hrec2 : sumList xs (fun y => sumPermStep (xs.erase y) (k'' + 1) (y :: acc) (fun p r => G p (x :: r))) =
          sumPermStep xs (k'' + 2) acc (fun p r => G p (x :: r)) := rfl
      rw [hsmul, hrec2]
      have hnat : Int.ofNat (k'' + 1 + 1) = (1 : Int) + Int.ofNat (k'' + 1) := by
        simp [Int.ofNat_eq_natCast]; omega
      rw [hnat, Int.add_mul, Int.one_mul]
      omega

theorem sumPermStep_x_cons_succ (k' : Nat) (x : Fin 8) (xs : List (Fin 8)) (acc : List (Fin 8))
    (G : List (Fin 8) → List (Fin 8) → Int) (hnod : (x :: xs).Nodup)
    (hperm : ∀ y1 y2 r1 r2, y1.Perm y2 → r1.Perm r2 → G y1 r1 = G y2 r2) :
    sumPermStep (x :: xs) (k' + 1) acc G =
      Int.ofNat (k' + 1) * sumPermStep xs k' (x :: acc) G +
      sumPermStep xs (k' + 1) acc (fun p r => G p (x :: r)) :=
  sumPermStep_x_cons_split (k' + 1) x xs acc G hnod hperm

theorem sumPermStep_eq_fact_mul_subsetsWithRem :
    ∀ (rem : List (Fin 8)) (a : Nat) (G : List (Fin 8) → List (Fin 8) → Int),
      rem.Nodup →
      (∀ y1 y2 r1 r2, y1.Perm y2 → r1.Perm r2 → G y1 r1 = G y2 r2) →
      sumPermStep rem a [] G =
        Int.ofNat (factNat a) * sumList (subsetsWithRem a rem) (fun (ys, rem') => G ys rem')
  | [], 0, G, _, _ => by simp [sumPermStep, subsetsWithRem, factNat, sumList]
  | [], a + 1, G, _, _ => by simp [sumPermStep, subsetsWithRem, sumList]
  | x :: xs, 0, G, _, _ => by simp [sumPermStep, subsetsWithRem, factNat, sumList]
  | x :: xs, a + 1, G, hnod, hperm => by
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    rw [sumPermStep_x_cons_succ a x xs [] G hnod hperm]
    rw [sumPermStep_acc_shift xs a [x] G]
    have ih1 := sumPermStep_eq_fact_mul_subsetsWithRem xs a (fun p r => G ([x] ++ p) r) hxs_nod
      (fun y1 y2 r1 r2 hy hr => hperm _ _ r1 r2 (hy.append_left [x]) hr)
    have ih2 := sumPermStep_eq_fact_mul_subsetsWithRem xs (a + 1) (fun p r => G p (x :: r)) hxs_nod
      (fun y1 y2 r1 r2 hy hr => hperm y1 y2 _ _ hy (hr.cons x))
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [ih1, ih2]
    simp only [subsetsWithRem, sumList_append_priv, sumList_map_priv]
    have hfact : Int.ofNat (factNat (a + 1)) = Int.ofNat (a + 1) * Int.ofNat (factNat a) :=
      int_ofNat_mul (a + 1) (factNat a)
    rw [hfact, Int.mul_assoc, Int.mul_add]
    simp only [List.singleton_append, Int.mul_assoc]

theorem sumPermStep_nodup (rem : List (Fin 8)) (hnod : rem.Nodup) :
    ∀ (k : Nat) (acc : List (Fin 8)) (F G : List (Fin 8) → List (Fin 8) → Int),
      (∀ p r, p.length = acc.length + k → r.Nodup → (p ++ r).Perm (acc.reverse ++ rem) → F p r = G p r) →
      sumPermStep rem k acc F = sumPermStep rem k acc G
  | 0, acc, F, G, h => h acc.reverse rem (by simp) hnod (by simp)
  | k + 1, acc, F, G, h => by
    simp only [sumPermStep]
    apply sumList_congr; intro y hy
    apply sumPermStep_nodup (rem.erase y) (nodup_erase rem y hnod) k (y :: acc) F G
    intro p r hlen hrnod hperm
    apply h p r (by simp at hlen ⊢; omega) hrnod
    have hy_perm : (y :: rem.erase y).Perm rem := (List.perm_cons_erase hy).symm
    have hacc_perm : ((y :: acc).reverse ++ rem.erase y).Perm (acc.reverse ++ (y :: rem.erase y)) := by
      simp only [List.reverse_cons, List.append_assoc]
      exact List.Perm.append_left acc.reverse (List.Perm.refl _)
    exact hperm.trans (hacc_perm.trans (List.Perm.append_left acc.reverse hy_perm))

theorem subsetsWithRem_spec :
    ∀ (a : Nat) (xs : List (Fin 8)), xs.Nodup →
      ∀ p ∈ subsetsWithRem a xs, p.1.length = a ∧ p.2.Nodup ∧ (p.1 ++ p.2).Perm xs
  | 0, xs, hnod, p, hp => by
    simp only [subsetsWithRem, List.mem_singleton] at hp
    subst hp; exact ⟨rfl, hnod, List.Perm.refl xs⟩
  | _ + 1, [], _, p, hp => by simp [subsetsWithRem] at hp
  | a + 1, x :: xs, hnod, p, hp => by
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hx_notin : x ∉ xs := (List.nodup_cons.mp hnod).1
    simp only [subsetsWithRem, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨ys, rem⟩, hmem, rfl⟩ | ⟨⟨ys, rem⟩, hmem, rfl⟩
    · obtain ⟨hlen, hrnod, hperm⟩ := subsetsWithRem_spec a xs hxs_nod (ys, rem) hmem
      exact ⟨by simp [hlen], hrnod, hperm.cons x⟩
    · obtain ⟨hlen, hrnod, hperm⟩ := subsetsWithRem_spec (a + 1) xs hxs_nod (ys, rem) hmem
      have hx_rem : x ∉ rem := fun hxm => hx_notin (hperm.subset (by simp [hxm]))
      have hperm2 : (ys ++ x :: rem).Perm (x :: (ys ++ rem)) :=
        List.perm_middle
      exact ⟨hlen, List.nodup_cons.mpr ⟨hx_rem, hrnod⟩, hperm2.trans (hperm.cons x)⟩

/- ========================================================================= -/
/- 5. `PairTrie` + `evalFactoredSOS` Equivalence                             -/
/- ========================================================================= -/

def WellFormedNatTrie : Nat → NatTrie → Prop
  | 0, .empty => True
  | _ + 1, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node lo hi => WellFormedNatTrie d lo ∧ WellFormedNatTrie d hi

theorem wf_nat_empty : ∀ d : Nat, WellFormedNatTrie d .empty
  | 0 => trivial
  | _ + 1 => trivial

def WellFormedPairTrie (dfz : Nat) : Nat → PairTrie → Prop
  | 0, .empty => True
  | _ + 1, .empty => True
  | 0, .leaf t => WellFormedNatTrie dfz t
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node lo hi => WellFormedPairTrie dfz d lo ∧ WellFormedPairTrie dfz d hi

theorem wf_pair_empty (dfz : Nat) : ∀ d : Nat, WellFormedPairTrie dfz d .empty
  | 0 => trivial
  | _ + 1 => trivial

def NatTrie.evalSum (d : Nat) (t : NatTrie) (f : Nat → Int) : Int :=
  (NatTrie.toListAux d 0 1 t).foldl (fun acc (idx, c) => acc + Int.ofNat c * f idx) 0

def PairTrie.evalSum (dfz d : Nat) (pt : PairTrie) (f : Nat → Nat → Int) : Int :=
  (PairTrie.toGroupedAux dfz d 0 1 pt).foldl (fun acc (fy, row) =>
    row.foldl (fun a (fz, c) => a + Int.ofNat c * f fy fz) acc) 0

theorem foldl_evalRow_shift {α : Type} (xs : List α) (g : Int → α → Int) (init : Int)
    (hadd : ∀ a x, g a x = a + g 0 x) :
    xs.foldl g init = init + xs.foldl g 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [hadd init x, ih (init + g 0 x), ih (g 0 x)]
    omega

theorem NatTrie.toListAux_shift (d acc bitVal : Nat) (t : NatTrie) (f : Nat → Int) :
    (NatTrie.toListAux d acc bitVal t).foldl (fun s (idx, c) => s + Int.ofNat c * f idx) 0 =
      (NatTrie.toListAux d 0 1 t).foldl (fun s (idx, c) => s + Int.ofNat c * f (acc + bitVal * idx)) 0 := by
  induction d generalizing acc bitVal t f with
  | zero => cases t <;> simp [NatTrie.toListAux]
  | succ d' ih =>
    cases t with
    | empty => rfl
    | leaf c => simp [NatTrie.toListAux]
    | node lo hi =>
      simp only [NatTrie.toListAux, List.foldl_append]
      rw [foldl_evalRow_shift (NatTrie.toListAux d' (acc + bitVal) (bitVal * 2) hi) _ _ (fun a x => by simp)]
      rw [foldl_evalRow_shift (NatTrie.toListAux d' 1 2 hi) _ _ (fun a x => by simp)]
      have h12 : (1 : Nat) * 2 = 2 := rfl
      rw [h12]
      rw [ih acc (bitVal * 2) lo f, ih (acc + bitVal) (bitVal * 2) hi f,
          ih 0 2 lo (fun z => f (acc + bitVal * z)), ih 1 2 hi (fun z => f (acc + bitVal * z))]
      congr 1
      · apply list_foldl_congr; intro s x _; rcases x with ⟨idx, c⟩
        have heq : acc + bitVal * 2 * idx = acc + bitVal * (0 + 2 * idx) := by
          rw [Nat.zero_add, Nat.mul_assoc]
        dsimp only; rw [heq]
      · apply list_foldl_congr; intro s x _; rcases x with ⟨idx, c⟩
        have heq : acc + bitVal + bitVal * 2 * idx = acc + bitVal * (1 + 2 * idx) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.add_assoc]
        dsimp only; rw [heq]

theorem NatTrie.inc_wf :
    ∀ (d : Nat) (t : NatTrie) (idx : Nat), WellFormedNatTrie d t → WellFormedNatTrie d (NatTrie.inc d t idx)
  | 0, .empty, _ => fun _ => trivial
  | 0, .leaf _, _ => fun _ => trivial
  | 0, .node _ _, _ => fun _ => trivial
  | d + 1, .empty, idx => fun _ => by
    simp only [NatTrie.inc]
    split
    · exact ⟨NatTrie.inc_wf d .empty (idx >>> 1) (wf_nat_empty d), wf_nat_empty d⟩
    · exact ⟨wf_nat_empty d, NatTrie.inc_wf d .empty (idx >>> 1) (wf_nat_empty d)⟩
  | _ + 1, .leaf _, _ => fun h => False.elim h
  | d + 1, .node lo hi, idx => fun ⟨hlo, hhi⟩ => by
    simp only [NatTrie.inc]
    split
    · exact ⟨NatTrie.inc_wf d lo (idx >>> 1) hlo, hhi⟩
    · exact ⟨hlo, NatTrie.inc_wf d hi (idx >>> 1) hhi⟩

theorem NatTrie.inc_evalSum :
    ∀ (d : Nat) (t : NatTrie) (idx : Nat) (f : Nat → Int),
      WellFormedNatTrie d t → idx < 2 ^ d →
      NatTrie.evalSum d (NatTrie.inc d t idx) f = NatTrie.evalSum d t f + f idx
  | 0, .empty, idx, f, _, hlt => by
    have : idx = 0 := by omega
    subst this; simp [NatTrie.inc, NatTrie.evalSum, NatTrie.toListAux]
  | 0, .leaf c, idx, f, _, hlt => by
    have : idx = 0 := by omega
    subst this
    simp only [NatTrie.inc, NatTrie.evalSum, NatTrie.toListAux, List.foldl_cons, List.foldl_nil, Int.zero_add]
    have hadd1 : Int.ofNat (c + 1) = Int.ofNat c + 1 := rfl
    rw [hadd1, Int.add_mul, Int.one_mul]
  | 0, .node _ _, _, _, hwf, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, hwf, _ => False.elim hwf
  | d + 1, .empty, idx, f, _, hlt => by
    have hsplit_idx : idx = (idx &&& 1) + 2 * (idx >>> 1) := by
      have h1 : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
      have h2 : idx >>> 1 = idx / 2 := Nat.shiftRight_eq_div_pow idx 1
      rw [h1, h2]; have hdm := Nat.div_add_mod idx 2; omega
    have hlt' : idx >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt)
    simp only [NatTrie.inc]
    by_cases hbit : (idx &&& 1) == 0
    · have hb0 : (idx &&& 1) = 0 := of_decide_eq_true (by simpa using hbit)
      simp only [hbit, ↓reduceIte, NatTrie.evalSum, NatTrie.toListAux, List.append_nil]
      rw [NatTrie.toListAux_shift d 0 2 (NatTrie.inc d .empty (idx >>> 1)) f]
      have ih := NatTrie.inc_evalSum d .empty (idx >>> 1) (fun z => f (0 + 2 * z)) (wf_nat_empty d) hlt'
      simp only [NatTrie.evalSum, NatTrie.toListAux, List.foldl_nil, Int.zero_add] at ih
      rw [ih]; have heq : 0 + 2 * (idx >>> 1) = idx := by omega
      simp [heq]
    · have hbf : ((idx &&& 1) == 0) = false := Bool.eq_false_iff.mpr hbit
      have h1 : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
      have hne0 : idx &&& 1 ≠ 0 := fun h => hbit (by simp [h])
      have hb1 : idx &&& 1 = 1 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, NatTrie.evalSum, NatTrie.toListAux, List.nil_append]
      rw [NatTrie.toListAux_shift d 1 2 (NatTrie.inc d .empty (idx >>> 1)) f]
      have ih := NatTrie.inc_evalSum d .empty (idx >>> 1) (fun z => f (1 + 2 * z)) (wf_nat_empty d) hlt'
      simp only [NatTrie.evalSum, NatTrie.toListAux, List.foldl_nil, Int.zero_add] at ih
      rw [ih]; have heq : 1 + 2 * (idx >>> 1) = idx := by omega
      simp [heq]
  | d + 1, .node lo hi, idx, f, hwf, hlt => by
    rcases hwf with ⟨hlo, hhi⟩
    have hsplit_idx : idx = (idx &&& 1) + 2 * (idx >>> 1) := by
      have h1 : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
      have h2 : idx >>> 1 = idx / 2 := Nat.shiftRight_eq_div_pow idx 1
      rw [h1, h2]; have hdm := Nat.div_add_mod idx 2; omega
    have hlt' : idx >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt)
    simp only [NatTrie.inc]
    have hsum_node : ∀ (l r : NatTrie),
        NatTrie.evalSum (d + 1) (.node l r) f =
          NatTrie.evalSum d l (fun z => f (0 + 2 * z)) + NatTrie.evalSum d r (fun z => f (1 + 2 * z)) := by
      intro l r
      simp only [NatTrie.evalSum, NatTrie.toListAux, List.foldl_append]
      rw [foldl_evalRow_shift (NatTrie.toListAux d 1 2 r) _ _ (fun a x => by simp)]
      have h12 : (1 : Nat) * 2 = 2 := rfl
      rw [h12, NatTrie.toListAux_shift d 0 2 l f, NatTrie.toListAux_shift d 1 2 r f]
    by_cases hbit : (idx &&& 1) == 0
    · have hb0 : (idx &&& 1) = 0 := of_decide_eq_true (by simpa using hbit)
      simp only [hbit, ↓reduceIte]
      rw [hsum_node (NatTrie.inc d lo (idx >>> 1)) hi, hsum_node lo hi]
      rw [NatTrie.inc_evalSum d lo (idx >>> 1) (fun z => f (0 + 2 * z)) hlo hlt']
      have heq : 0 + 2 * (idx >>> 1) = idx := by omega
      rw [heq]; omega
    · have hbf : ((idx &&& 1) == 0) = false := Bool.eq_false_iff.mpr hbit
      have h1 : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
      have hne0 : idx &&& 1 ≠ 0 := fun h => hbit (by simp [h])
      have hb1 : idx &&& 1 = 1 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [hsum_node lo (NatTrie.inc d hi (idx >>> 1)), hsum_node lo hi]
      rw [NatTrie.inc_evalSum d hi (idx >>> 1) (fun z => f (1 + 2 * z)) hhi hlt']
      have heq : 1 + 2 * (idx >>> 1) = idx := by omega
      rw [heq]; omega

theorem PairTrie.toGroupedAux_shift (dfz d acc bitVal : Nat) (pt : PairTrie) (f : Nat → Nat → Int) :
    (PairTrie.toGroupedAux dfz d acc bitVal pt).foldl (fun s (fy, row) =>
      row.foldl (fun a (fz, c) => a + Int.ofNat c * f fy fz) s) 0 =
    (PairTrie.toGroupedAux dfz d 0 1 pt).foldl (fun s (fy, row) =>
      row.foldl (fun a (fz, c) => a + Int.ofNat c * f (acc + bitVal * fy) fz) s) 0 := by
  induction d generalizing acc bitVal pt f with
  | zero =>
    cases pt with
    | empty => rfl
    | leaf t =>
      simp only [PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil]
      apply list_foldl_congr; intro a x _; rcases x with ⟨fz, c⟩; simp
    | node _ _ => rfl
  | succ d' ih =>
    cases pt with
    | empty => rfl
    | leaf t =>
      simp only [PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil]
      apply list_foldl_congr; intro a x _; rcases x with ⟨fz, c⟩; simp
    | node lo hi =>
      simp only [PairTrie.toGroupedAux, List.foldl_append]
      rw [foldl_evalRow_shift (PairTrie.toGroupedAux dfz d' (acc + bitVal) (bitVal * 2) hi)
            (fun s (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f fy fz) s)
            ((PairTrie.toGroupedAux dfz d' acc (bitVal * 2) lo).foldl (fun s (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f fy fz) s) 0)
            (fun a (_, row) => foldl_evalRow_shift row _ a (fun _ _ => by simp)),
          foldl_evalRow_shift (PairTrie.toGroupedAux dfz d' 1 2 hi)
            (fun s (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f (acc + bitVal * fy) fz) s)
            ((PairTrie.toGroupedAux dfz d' 0 2 lo).foldl (fun s (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f (acc + bitVal * fy) fz) s) 0)
            (fun a (_, row) => foldl_evalRow_shift row _ a (fun _ _ => by simp))]
      rw [ih acc (bitVal * 2) lo f, ih (acc + bitVal) (bitVal * 2) hi f,
          ih 0 2 lo (fun z w => f (acc + bitVal * z) w), ih 1 2 hi (fun z w => f (acc + bitVal * z) w)]
      congr 1
      · apply list_foldl_congr; intro s x _; rcases x with ⟨fy, row⟩
        apply list_foldl_congr; intro a y _; rcases y with ⟨fz, c⟩
        have heq : acc + bitVal * 2 * fy = acc + bitVal * (0 + 2 * fy) := by
          rw [Nat.zero_add, Nat.mul_assoc]
        dsimp only; rw [heq]
      · apply list_foldl_congr; intro s x _; rcases x with ⟨fy, row⟩
        apply list_foldl_congr; intro a y _; rcases y with ⟨fz, c⟩
        have heq : acc + bitVal + bitVal * 2 * fy = acc + bitVal * (1 + 2 * fy) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.add_assoc]
        dsimp only; rw [heq]

theorem PairTrie.inc_wf (dfz : Nat) :
    ∀ (d : Nat) (pt : PairTrie) (fy fz : Nat),
      WellFormedPairTrie dfz d pt → WellFormedPairTrie dfz d (PairTrie.inc dfz d pt fy fz)
  | 0, .empty, _, fz => fun _ => NatTrie.inc_wf dfz .empty fz (wf_nat_empty dfz)
  | 0, .leaf t, _, fz => fun h => NatTrie.inc_wf dfz t fz h
  | 0, .node _ _, _, fz => fun _ => NatTrie.inc_wf dfz .empty fz (wf_nat_empty dfz)
  | d + 1, .empty, fy, fz => fun _ => by
    simp only [PairTrie.inc]
    split
    · exact ⟨PairTrie.inc_wf dfz d .empty (fy >>> 1) fz (wf_pair_empty dfz d), wf_pair_empty dfz d⟩
    · exact ⟨wf_pair_empty dfz d, PairTrie.inc_wf dfz d .empty (fy >>> 1) fz (wf_pair_empty dfz d)⟩
  | _ + 1, .leaf _, _, _ => fun h => False.elim h
  | d + 1, .node lo hi, fy, fz => fun ⟨hlo, hhi⟩ => by
    simp only [PairTrie.inc]
    split
    · exact ⟨PairTrie.inc_wf dfz d lo (fy >>> 1) fz hlo, hhi⟩
    · exact ⟨hlo, PairTrie.inc_wf dfz d hi (fy >>> 1) fz hhi⟩

theorem PairTrie.inc_evalSum (dfz : Nat) :
    ∀ (d : Nat) (pt : PairTrie) (fy fz : Nat) (f : Nat → Nat → Int),
      WellFormedPairTrie dfz d pt → fy < 2 ^ d → fz < 2 ^ dfz →
      PairTrie.evalSum dfz d (PairTrie.inc dfz d pt fy fz) f = PairTrie.evalSum dfz d pt f + f fy fz
  | 0, .empty, fy, fz, f, _, hfy, hfz => by
    have : fy = 0 := by omega
    subst this
    simp only [PairTrie.inc, PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil]
    have h := NatTrie.inc_evalSum dfz .empty fz (f 0) (wf_nat_empty dfz) hfz
    simpa [NatTrie.evalSum, NatTrie.toListAux] using h
  | 0, .leaf t, fy, fz, f, hwf, hfy, hfz => by
    have : fy = 0 := by omega
    subst this
    simp only [PairTrie.inc, PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil]
    exact NatTrie.inc_evalSum dfz t fz (f 0) hwf hfz
  | 0, .node _ _, _, _, _, hwf, _, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, _, hwf, _, _ => False.elim hwf
  | d + 1, .empty, fy, fz, f, _, hfy, hfz => by
    have hsplit_fy : fy = (fy &&& 1) + 2 * (fy >>> 1) := by
      have h1 : fy &&& 1 = fy % 2 := Nat.and_one_is_mod fy
      have h2 : fy >>> 1 = fy / 2 := Nat.shiftRight_eq_div_pow fy 1
      rw [h1, h2]; have hdm := Nat.div_add_mod fy 2; omega
    have hfy' : fy >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hfy; exact hfy)
    simp only [PairTrie.inc]
    by_cases hbit : (fy &&& 1) == 0
    · have hb0 : (fy &&& 1) = 0 := of_decide_eq_true (by simpa using hbit)
      simp only [hbit, ↓reduceIte, PairTrie.evalSum, PairTrie.toGroupedAux, List.append_nil]
      rw [PairTrie.toGroupedAux_shift dfz d 0 2 (PairTrie.inc dfz d .empty (fy >>> 1) fz) f]
      have ih := PairTrie.inc_evalSum dfz d .empty (fy >>> 1) fz (fun z w => f (0 + 2 * z) w) (wf_pair_empty dfz d) hfy' hfz
      simp only [PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_nil, Int.zero_add] at ih
      rw [ih]; have heq : 0 + 2 * (fy >>> 1) = fy := by omega
      simp [heq]
    · have hbf : ((fy &&& 1) == 0) = false := Bool.eq_false_iff.mpr hbit
      have h1 : fy &&& 1 = fy % 2 := Nat.and_one_is_mod fy
      have hne0 : fy &&& 1 ≠ 0 := fun h => hbit (by simp [h])
      have hb1 : fy &&& 1 = 1 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, PairTrie.evalSum, PairTrie.toGroupedAux, List.nil_append]
      rw [PairTrie.toGroupedAux_shift dfz d 1 2 (PairTrie.inc dfz d .empty (fy >>> 1) fz) f]
      have ih := PairTrie.inc_evalSum dfz d .empty (fy >>> 1) fz (fun z w => f (1 + 2 * z) w) (wf_pair_empty dfz d) hfy' hfz
      simp only [PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_nil, Int.zero_add] at ih
      rw [ih]; have heq : 1 + 2 * (fy >>> 1) = fy := by omega
      simp [heq]
  | d + 1, .node lo hi, fy, fz, f, hwf, hfy, hfz => by
    rcases hwf with ⟨hlo, hhi⟩
    have hsplit_fy : fy = (fy &&& 1) + 2 * (fy >>> 1) := by
      have h1 : fy &&& 1 = fy % 2 := Nat.and_one_is_mod fy
      have h2 : fy >>> 1 = fy / 2 := Nat.shiftRight_eq_div_pow fy 1
      rw [h1, h2]; have hdm := Nat.div_add_mod fy 2; omega
    have hfy' : fy >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hfy; exact hfy)
    simp only [PairTrie.inc]
    have hsum_node : ∀ (l r : PairTrie),
        PairTrie.evalSum dfz (d + 1) (.node l r) f =
          PairTrie.evalSum dfz d l (fun z w => f (0 + 2 * z) w) +
          PairTrie.evalSum dfz d r (fun z w => f (1 + 2 * z) w) := by
      intro l r
      simp only [PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_append]
      rw [foldl_evalRow_shift (PairTrie.toGroupedAux dfz d 1 2 r) _ _
        (fun a (_, row) => foldl_evalRow_shift row _ a (fun _ _ => by simp))]
      have h12 : (1 : Nat) * 2 = 2 := rfl
      rw [h12, PairTrie.toGroupedAux_shift dfz d 0 2 l f, PairTrie.toGroupedAux_shift dfz d 1 2 r f]
    by_cases hbit : (fy &&& 1) == 0
    · have hb0 : (fy &&& 1) = 0 := of_decide_eq_true (by simpa using hbit)
      simp only [hbit, ↓reduceIte]
      rw [hsum_node (PairTrie.inc dfz d lo (fy >>> 1) fz) hi, hsum_node lo hi]
      rw [PairTrie.inc_evalSum dfz d lo (fy >>> 1) fz (fun z w => f (0 + 2 * z) w) hlo hfy' hfz]
      have heq : 0 + 2 * (fy >>> 1) = fy := by omega
      rw [heq]; omega
    · have hbf : ((fy &&& 1) == 0) = false := Bool.eq_false_iff.mpr hbit
      have h1 : fy &&& 1 = fy % 2 := Nat.and_one_is_mod fy
      have hne0 : fy &&& 1 ≠ 0 := fun h => hbit (by simp [h])
      have hb1 : fy &&& 1 = 1 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [hsum_node lo (PairTrie.inc dfz d hi (fy >>> 1) fz), hsum_node lo hi]
      rw [PairTrie.inc_evalSum dfz d hi (fy >>> 1) fz (fun z w => f (1 + 2 * z) w) hhi hfy' hfz]
      have heq : 1 + 2 * (fy >>> 1) = fy := by omega
      rw [heq]; omega

theorem evalGroupedRowPos_spec (v : VecTree) (a : Nat) (row : List (Nat × Nat)) :
    ∀ pa na : Nat,
      let (pa', na') := evalGroupedRowPos v a pa na row
      Int.ofNat pa' - Int.ofNat na' =
        (Int.ofNat pa - Int.ofNat na) +
          row.foldl (fun acc (fz, c) => acc + Int.ofNat c * (Int.ofNat a * (v.get fz).toInt)) 0 := by
  induction row with
  | nil => intro pa na; simp [evalGroupedRowPos]
  | cons hd tl ih =>
    intro pa na; rcases hd with ⟨fz, c⟩
    simp only [evalGroupedRowPos, List.foldl_cons]
    have hstep := ih (match v.get fz with | .zero => pa | .pos b => pa + c * a * b | .neg _ => pa)
                     (match v.get fz with | .zero => na | .pos _ => na | .neg b => na + c * a * b)
    dsimp only at hstep ⊢
    have hshift := foldl_evalRow_shift tl
      (fun acc (fz, c) => acc + Int.ofNat c * (Int.ofNat a * (v.get fz).toInt))
      (0 + Int.ofNat c * (Int.ofNat a * (v.get fz).toInt)) (fun _ _ => by simp)
    cases hget : v.get fz with
    | zero =>
      simp only [hget, evalGroupedRowPos, SInt.toInt, Int.mul_zero, Int.add_zero] at hstep hshift ⊢
      rw [hstep, hshift]
    | pos b =>
      simp only [hget, evalGroupedRowPos, SInt.toInt] at hstep hshift ⊢
      rw [hstep, hshift]
      have hmul : Int.ofNat (c * a * b) = Int.ofNat c * (Int.ofNat a * Int.ofNat b) := by
        rw [int_ofNat_mul, int_ofNat_mul, Int.mul_assoc]
      rw [int_ofNat_add]; omega
    | neg b =>
      simp only [hget, evalGroupedRowPos, SInt.toInt] at hstep hshift ⊢
      rw [hstep, hshift]
      have hmul : -(Int.ofNat (c * a * b)) = Int.ofNat c * (Int.ofNat a * -(Int.ofNat b)) := by
        simp [Int.mul_assoc, Int.mul_neg]
      rw [int_ofNat_add]; omega

theorem evalGroupedRowNeg_spec (v : VecTree) (a : Nat) (row : List (Nat × Nat)) :
    ∀ pa na : Nat,
      let (pa', na') := evalGroupedRowNeg v a pa na row
      Int.ofNat pa' - Int.ofNat na' =
        (Int.ofNat pa - Int.ofNat na) +
          row.foldl (fun acc (fz, c) => acc + Int.ofNat c * (-(Int.ofNat a) * (v.get fz).toInt)) 0 := by
  induction row with
  | nil => intro pa na; simp [evalGroupedRowNeg]
  | cons hd tl ih =>
    intro pa na; rcases hd with ⟨fz, c⟩
    simp only [evalGroupedRowNeg, List.foldl_cons]
    have hstep := ih (match v.get fz with | .zero => pa | .pos _ => pa | .neg b => pa + c * a * b)
                     (match v.get fz with | .zero => na | .pos b => na + c * a * b | .neg _ => na)
    dsimp only at hstep ⊢
    have hshift := foldl_evalRow_shift tl
      (fun acc (fz, c) => acc + Int.ofNat c * (-(Int.ofNat a) * (v.get fz).toInt))
      (0 + Int.ofNat c * (-(Int.ofNat a) * (v.get fz).toInt)) (fun _ _ => by simp)
    cases hget : v.get fz with
    | zero =>
      simp only [hget, evalGroupedRowNeg, SInt.toInt, Int.mul_zero, Int.add_zero] at hstep hshift ⊢
      rw [hstep, hshift]
    | pos b =>
      simp only [hget, evalGroupedRowNeg, SInt.toInt] at hstep hshift ⊢
      rw [hstep, hshift]
      have hmul : -(Int.ofNat (c * a * b)) = Int.ofNat c * (-(Int.ofNat a) * Int.ofNat b) := by
        simp [Int.mul_assoc, Int.neg_mul, Int.mul_neg]
      rw [int_ofNat_add]; omega
    | neg b =>
      simp only [hget, evalGroupedRowNeg, SInt.toInt] at hstep hshift ⊢
      rw [hstep, hshift]
      have hmul : Int.ofNat (c * a * b) = Int.ofNat c * (-(Int.ofNat a) * -(Int.ofNat b)) := by
        simp [Int.mul_assoc, Int.neg_mul_neg]
      rw [int_ofNat_add]; omega

theorem evalGroupedSquarePN_spec (v : VecTree) (grouped : List (Nat × List (Nat × Nat))) :
    let (pa, na) := evalGroupedSquarePN v grouped
    Int.ofNat pa - Int.ofNat na =
      grouped.foldl (fun acc (fy, row) =>
        row.foldl (fun a (fz, c) => a + Int.ofNat c * ((v.get fy).toInt * (v.get fz).toInt)) acc) 0 := by
  have hgen : ∀ (gs : List (Nat × List (Nat × Nat))) (pa na : Nat),
      let (pa', na') := gs.foldl (fun (pa, na) (fy, row) =>
        match v.get fy with
        | .zero => (pa, na)
        | .pos a => evalGroupedRowPos v a pa na row
        | .neg a => evalGroupedRowNeg v a pa na row) (pa, na)
      Int.ofNat pa' - Int.ofNat na' =
        (Int.ofNat pa - Int.ofNat na) +
          gs.foldl (fun acc (fy, row) =>
            row.foldl (fun a (fz, c) => a + Int.ofNat c * ((v.get fy).toInt * (v.get fz).toInt)) acc) 0 := by
    intro gs
    induction gs with
    | nil => intro pa na; simp
    | cons hd tl ih =>
      intro pa na; rcases hd with ⟨fy, row⟩
      simp only [List.foldl_cons]
      have hshift_tl := foldl_evalRow_shift tl
        (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * ((v.get fy).toInt * (v.get fz).toInt)) acc)
        (row.foldl (fun a (fz, c) => a + Int.ofNat c * ((v.get fy).toInt * (v.get fz).toInt)) 0)
        (fun a (_, row') => foldl_evalRow_shift row' _ a (fun _ _ => by simp))
      cases hget : v.get fy with
      | zero =>
        have hrow0 : row.foldl (fun a (fz, c) => a + Int.ofNat c * ((v.get fy).toInt * (v.get fz).toInt)) 0 = 0 := by
          clear ih hshift_tl
          have h0 : ∀ init : Int, row.foldl (fun a (fz, c) => a + Int.ofNat c * ((SInt.zero).toInt * (v.get fz).toInt)) init = init := by
            induction row with
            | nil => intro init; rfl
            | cons x _ ihr =>
              intro init; rcases x with ⟨_, _⟩
              simp only [List.foldl_cons]
              rw [show SInt.zero.toInt = 0 from rfl, Int.zero_mul, Int.mul_zero, Int.add_zero]
              exact ihr init
          rw [hget]; exact h0 0
        have ih1 := ih pa na
        dsimp only at ih1 hshift_tl hrow0 ⊢
        rw [hget] at hshift_tl hrow0
        rw [ih1, hshift_tl, hrow0]; omega
      | pos a =>
        have hpos := evalGroupedRowPos_spec v a row pa na
        dsimp only at hpos hshift_tl
        have ih1 := ih (evalGroupedRowPos v a pa na row).1 (evalGroupedRowPos v a pa na row).2
        dsimp only at ih1 ⊢
        rw [hget] at hshift_tl
        simp only [SInt.toInt] at ih1 hpos hshift_tl ⊢
        rw [ih1, hpos, hshift_tl]; omega
      | neg a =>
        have hneg := evalGroupedRowNeg_spec v a row pa na
        dsimp only at hneg hshift_tl
        have ih1 := ih (evalGroupedRowNeg v a pa na row).1 (evalGroupedRowNeg v a pa na row).2
        dsimp only at ih1 ⊢
        rw [hget] at hshift_tl
        simp only [SInt.toInt] at ih1 hneg hshift_tl ⊢
        rw [ih1, hneg, hshift_tl]; omega
  unfold evalGroupedSquarePN
  have h := hgen grouped 0 0
  dsimp only at h ⊢
  rw [show Int.ofNat 0 - Int.ofNat 0 = (0 : Int) from rfl, Int.zero_add] at h
  exact h

theorem evalFactoredSOS_eq_evalSum (squaresPN : List (Nat × VecTree))
    (dfz d : Nat) (pt : PairTrie) :
    evalFactoredSOS squaresPN (PairTrie.toGroupedAux dfz d 0 1 pt) =
      PairTrie.evalSum dfz d pt (fun fy fz =>
        evalSquaresOnCodes (squaresPN.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt))) fy fz) := by
  let grouped := PairTrie.toGroupedAux dfz d 0 1 pt
  have hgen : ∀ (sqs : List (Nat × VecTree)) (pa na : Nat),
      let (pa', na') := sqs.foldl (fun (pa, na) (w, vt) =>
        let (sp, sn) := evalGroupedSquarePN vt grouped
        (pa + w * sp, na + w * sn)) (pa, na)
      Int.ofNat pa' - Int.ofNat na' =
        (Int.ofNat pa - Int.ofNat na) +
          grouped.foldl (fun acc (fy, row) =>
            row.foldl (fun a (fz, c) =>
              a + Int.ofNat c * evalSquaresOnCodes (sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt))) fy fz) acc) 0 := by
    intro sqs
    induction sqs with
    | nil =>
      intro pa na
      simp only [List.foldl_nil, List.map_nil]
      have hz : ∀ gs : List (Nat × List (Nat × Nat)), gs.foldl (fun acc (fy, row) =>
          row.foldl (fun a (fz, c) => a + Int.ofNat c * evalSquaresOnCodes [] fy fz) acc) 0 = 0 := by
        intro gs
        induction gs with
        | nil => rfl
        | cons hd tl ihg =>
          rcases hd with ⟨fy, row⟩
          simp only [List.foldl_cons]
          have hr0 : ∀ (r : List (Nat × Nat)) (init : Int),
              r.foldl (fun a (fz, c) => a + Int.ofNat c * evalSquaresOnCodes [] fy fz) init = init := by
            intro r
            induction r with
            | nil => intro init; rfl
            | cons x rt ihr =>
              intro init; rcases x with ⟨_, _⟩
              simp only [List.foldl_cons]
              rw [show evalSquaresOnCodes [] fy _ = 0 from rfl, Int.mul_zero, Int.add_zero]
              exact ihr init
          have hsh := foldl_evalRow_shift tl
            (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * evalSquaresOnCodes [] fy fz) acc)
            (row.foldl (fun a (fz, c) => a + Int.ofNat c * evalSquaresOnCodes [] fy fz) 0)
            (fun a (_, r) => foldl_evalRow_shift r _ a (fun _ _ => by simp))
          rw [hsh, hr0 row 0, ihg]; rfl
      rw [hz grouped, Int.add_zero]
    | cons hd tl ih =>
      intro pa na; rcases hd with ⟨w, vt⟩
      simp only [List.foldl_cons, List.map_cons]
      have hsq := evalGroupedSquarePN_spec vt grouped
      rcases hpn : evalGroupedSquarePN vt grouped with ⟨sp, sn⟩
      rw [hpn] at hsq
      dsimp only at hsq
      have ih1 := ih (pa + w * sp) (na + w * sn)
      dsimp only at ih1 ⊢
      rw [ih1]
      have hgrp_add : ∀ (gs : List (Nat × List (Nat × Nat))) (f1 f2 : Nat → Nat → Int),
          gs.foldl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * (f1 fy fz + f2 fy fz)) acc) 0 =
          gs.foldl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) acc) 0 +
          gs.foldl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f2 fy fz) acc) 0 := by
        intro gs f1 f2
        induction gs with
        | nil => rfl
        | cons ghd gtl ihg =>
          rcases ghd with ⟨fy, row⟩
          simp only [List.foldl_cons]
          have hr_add : row.foldl (fun a (fz, c) => a + Int.ofNat c * (f1 fy fz + f2 fy fz)) 0 =
              row.foldl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) 0 +
              row.foldl (fun a (fz, c) => a + Int.ofNat c * f2 fy fz) 0 := by
            induction row with
            | nil => rfl
            | cons rhd rtl ihr =>
              rcases rhd with ⟨fz, c⟩
              simp only [List.foldl_cons]
              have s1 := foldl_evalRow_shift rtl (fun a (fz, c) => a + Int.ofNat c * (f1 fy fz + f2 fy fz)) (0 + Int.ofNat c * (f1 fy fz + f2 fy fz)) (fun _ _ => by simp)
              have s2 := foldl_evalRow_shift rtl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) (0 + Int.ofNat c * f1 fy fz) (fun _ _ => by simp)
              have s3 := foldl_evalRow_shift rtl (fun a (fz, c) => a + Int.ofNat c * f2 fy fz) (0 + Int.ofNat c * f2 fy fz) (fun _ _ => by simp)
              rw [s1, s2, s3, ihr, Int.mul_add]
              simp only [Int.zero_add]; omega
          have g1 := foldl_evalRow_shift gtl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * (f1 fy fz + f2 fy fz)) acc) (row.foldl (fun a (fz, c) => a + Int.ofNat c * (f1 fy fz + f2 fy fz)) 0) (fun a (_, r) => foldl_evalRow_shift r _ a (fun _ _ => by simp))
          have g2 := foldl_evalRow_shift gtl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) acc) (row.foldl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) 0) (fun a (_, r) => foldl_evalRow_shift r _ a (fun _ _ => by simp))
          have g3 := foldl_evalRow_shift gtl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f2 fy fz) acc) (row.foldl (fun a (fz, c) => a + Int.ofNat c * f2 fy fz) 0) (fun a (_, r) => foldl_evalRow_shift r _ a (fun _ _ => by simp))
          rw [g1, g2, g3, hr_add, ihg]
          ac_rfl
      have hgrp_smul : ∀ (gs : List (Nat × List (Nat × Nat))) (c0 : Int) (f1 : Nat → Nat → Int),
          gs.foldl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * (c0 * f1 fy fz)) acc) 0 =
          c0 * gs.foldl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) acc) 0 := by
        intro gs c0 f1
        induction gs with
        | nil => simp
        | cons ghd gtl ihg =>
          rcases ghd with ⟨fy, row⟩
          simp only [List.foldl_cons]
          have hr_smul : row.foldl (fun a (fz, c) => a + Int.ofNat c * (c0 * f1 fy fz)) 0 =
              c0 * row.foldl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) 0 := by
            induction row with
            | nil => simp
            | cons rhd rtl ihr =>
              rcases rhd with ⟨fz, c⟩
              simp only [List.foldl_cons]
              have s1 := foldl_evalRow_shift rtl (fun a (fz, c) => a + Int.ofNat c * (c0 * f1 fy fz)) (0 + Int.ofNat c * (c0 * f1 fy fz)) (fun _ _ => by simp)
              have s2 := foldl_evalRow_shift rtl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) (0 + Int.ofNat c * f1 fy fz) (fun _ _ => by simp)
              rw [s1, s2, ihr]
              simp only [Int.zero_add]
              rw [Int.mul_add, Int.mul_left_comm (Int.ofNat c) c0 (f1 fy fz)]
          have g1 := foldl_evalRow_shift gtl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * (c0 * f1 fy fz)) acc) (row.foldl (fun a (fz, c) => a + Int.ofNat c * (c0 * f1 fy fz)) 0) (fun a (_, r) => foldl_evalRow_shift r _ a (fun _ _ => by simp))
          have g2 := foldl_evalRow_shift gtl (fun acc (fy, row) => row.foldl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) acc) (row.foldl (fun a (fz, c) => a + Int.ofNat c * f1 fy fz) 0) (fun a (_, r) => foldl_evalRow_shift r _ a (fun _ _ => by simp))
          rw [g1, g2, hr_smul, ihg, Int.mul_add]
      have hcongr : grouped.foldl (fun acc (fy, row) => row.foldl (fun a (fz, c) =>
          a + Int.ofNat c * evalSquaresOnCodes ((w, fun idx => (vt.get idx).toInt) :: tl.map (fun (w', vt') => (w', fun idx => (vt'.get idx).toInt))) fy fz) acc) (0 : Int) =
          grouped.foldl (fun acc (fy, row) => row.foldl (fun a (fz, c) =>
            a + Int.ofNat c * (Int.ofNat w * ((vt.get fy).toInt * (vt.get fz).toInt) +
              evalSquaresOnCodes (tl.map (fun (w', vt') => (w', fun idx => (vt'.get idx).toInt))) fy fz)) acc) (0 : Int) := by
        apply list_foldl_congr; intro acc x _
        rcases x with ⟨fy, row⟩
        apply list_foldl_congr; intro a y _
        rcases y with ⟨fz, c⟩
        simp only [evalSquaresOnCodes_cons]
      have hsplit := hgrp_add grouped
        (fun fy fz => Int.ofNat w * ((vt.get fy).toInt * (vt.get fz).toInt))
        (fun fy fz => evalSquaresOnCodes (tl.map (fun (w', vt') => (w', fun idx => (vt'.get idx).toInt))) fy fz)
      have hsmul := hgrp_smul grouped (Int.ofNat w) (fun fy fz => (vt.get fy).toInt * (vt.get fz).toInt)
      rw [hcongr, hsplit, hsmul, ← hsq]
      dsimp only at ih1 ⊢
      have hmul : Int.ofNat (pa + w * sp) - Int.ofNat (na + w * sn) =
          (Int.ofNat pa - Int.ofNat na) + (Int.ofNat w * Int.ofNat sp - Int.ofNat w * Int.ofNat sn) := by
        rw [int_ofNat_add, int_ofNat_add, int_ofNat_mul, int_ofNat_mul]; omega
      rw [hmul, Int.mul_sub]
      omega
  unfold evalFactoredSOS PairTrie.evalSum
  have h := hgen squaresPN 0 0
  dsimp only at h ⊢
  simpa using h

/- ========================================================================= -/
/- 6. Edge-Pruned `fastRoleGapSum` for All `13` `HalfName`s (`d = 0..4`)     -/
/- ========================================================================= -/

def gapOfRoles (name : HalfName) (g8 : Fin 8 → Fin 8 → Bool) (r0 r1 : Fin 8)
    (roles : List (Fin 8)) : Int :=
  5000 * evalTermList g8 r0 r1 (rolesFn r0 roles) (spec4N name) -
  253 * evalTermList g8 r0 r1 (rolesFn r0 roles) (spec4D name)

def fastGapPair4 (name : HalfName) (g8 : Fin 8 → Fin 8 → Bool) (r0 r1 a b c d : Fin 8) : Int :=
  let g4N : Int :=
    if g8 a b then
      match name with
      | .V_pad =>
        let ua := boolToInt (g8 r0 a); let ub := boolToInt (g8 r0 b)
        let uc := boolToInt (g8 r0 c); let ud := boolToInt (g8 r0 d)
        let rua := 1 - ua; let rub := 1 - ub; let ruc := 1 - uc; let rud := 1 - ud
        let huc := 1 - 2 * uc; let hud := 1 - 2 * ud
        4 * (huc * rud + hud * ruc) * (ua * rub + ub * rua) + 4 * huc * hud * rua * rub
      | .E_mu1 =>
        let ua := boolToInt (g8 r0 a); let ub := boolToInt (g8 r0 b)
        let uc := boolToInt (g8 r0 c); let ud := boolToInt (g8 r0 d)
        let ra := 1 - boolToInt (g8 r0 a || g8 r1 a)
        let rb := 1 - boolToInt (g8 r0 b || g8 r1 b)
        let rc := 1 - boolToInt (g8 r0 c || g8 r1 c)
        let rd := 1 - boolToInt (g8 r0 d || g8 r1 d)
        let huc := 1 - 2 * uc; let hud := 1 - 2 * ud
        4 * (huc * rd + hud * rc) * (ua * rb + ub * ra) + 4 * huc * hud * ra * rb
      | .E_mu2 =>
        let wa := boolToInt (g8 r1 a); let wb := boolToInt (g8 r1 b)
        let wc := boolToInt (g8 r1 c); let wd := boolToInt (g8 r1 d)
        let ra := 1 - boolToInt (g8 r0 a || g8 r1 a)
        let rb := 1 - boolToInt (g8 r0 b || g8 r1 b)
        let rc := 1 - boolToInt (g8 r0 c || g8 r1 c)
        let rd := 1 - boolToInt (g8 r0 d || g8 r1 d)
        let hwc := 1 - 2 * wc; let hwd := 1 - 2 * wd
        4 * (hwc * rd + hwd * rc) * (wa * rb + wb * ra) + 4 * hwc * hwd * ra * rb
      | .C_shr_sym =>
        let aa := boolToInt (g8 r0 a && !(g8 r1 a)); let ba := boolToInt (g8 r1 a && !(g8 r0 a))
        let ab := boolToInt (g8 r0 b && !(g8 r1 b)); let bb := boolToInt (g8 r1 b && !(g8 r0 b))
        let hcc := 1 - 2 * boolToInt (g8 r0 c && g8 r1 c)
        let hcd := 1 - 2 * boolToInt (g8 r0 d && g8 r1 d)
        4 * hcc * hcd * (aa * bb + ab * ba)
      | .N_pad =>
        let sa := boolToInt (g8 r0 a || g8 r1 a); let sb := boolToInt (g8 r0 b || g8 r1 b)
        let sc := boolToInt (g8 r0 c || g8 r1 c); let sd := boolToInt (g8 r0 d || g8 r1 d)
        let ra := 1 - sa; let rb := 1 - sb; let rc := 1 - sc; let rd := 1 - sd
        let hsc := 1 - 2 * sc; let hsd := 1 - 2 * sd
        16 * rc * rd * sa * sb + 4 * (hsc * rd + hsd * rc) * (sa * rb + sb * ra) + 4 * hsc * hsd * ra * rb
      | _ => 0
    else 0
  5000 * g4N

def fast4DSum4 (name : HalfName) (g8 : Fin 8 → Fin 8 → Bool) (r0 r1 x0 x1 x2 x3 : Fin 8) : Int :=
  let s : Int :=
    match name with
    | .V_pad =>
      (1 - boolToInt (g8 r0 x0)) + (1 - boolToInt (g8 r0 x1)) +
      (1 - boolToInt (g8 r0 x2)) + (1 - boolToInt (g8 r0 x3))
    | .E_mu1 | .E_mu2 | .N_pad =>
      (1 - boolToInt (g8 r0 x0 || g8 r1 x0)) + (1 - boolToInt (g8 r0 x1 || g8 r1 x1)) +
      (1 - boolToInt (g8 r0 x2 || g8 r1 x2)) + (1 - boolToInt (g8 r0 x3 || g8 r1 x3))
    | .C_shr_sym =>
      boolToInt (g8 r0 x0 != g8 r1 x0) + boolToInt (g8 r0 x1 != g8 r1 x1) +
      boolToInt (g8 r0 x2 != g8 r1 x2) + boolToInt (g8 r0 x3 != g8 r1 x3)
    | _ => 0
  8 * (s * (s - 1))

def fastRoleGapSum (name : HalfName) (g8 : Fin 8 → Fin 8 → Bool) (r0 r1 : Fin 8) :
    List (Fin 8) → Int
  | [] =>
    match name with
    | .C_sq | .N_sq => 20000
    | _ => 0
  | [x0] =>
    match name with
    | .V_deg => 10000 * (1 - 2 * boolToInt (g8 r0 x0))
    | .C_reg => -10000 * (1 - 2 * boolToInt (g8 r0 x0 || g8 r1 x0))
    | .N_reg => 10000 * (1 - 2 * boolToInt (g8 r0 x0 || g8 r1 x0))
    | _ => 0
  | [x0, x1] =>
    match name with
    | .C_hom =>
      let s0 := boolToInt (g8 r0 x0 || g8 r1 x0)
      let s1 := boolToInt (g8 r0 x1 || g8 r1 x1)
      let n4 := if g8 x0 x1 then 8 * s0 * s1 else 0
      let d4 := 32 * s0 * s1
      5000 * n4 - 253 * d4
    | _ => 0
  | [x0, x1, x2] =>
    match name with
    | .C_shr_u =>
      let u0 := boolToInt (g8 r0 x0); let u1 := boolToInt (g8 r0 x1); let u2 := boolToInt (g8 r0 x2)
      let b0 := boolToInt (g8 r1 x0 && !(g8 r0 x0))
      let b1 := boolToInt (g8 r1 x1 && !(g8 r0 x1))
      let b2 := boolToInt (g8 r1 x2 && !(g8 r0 x2))
      let n4 :=
        (if g8 x0 x1 then 4 * (1 - 2 * u2) * (u0 * b1 + u1 * b0) else 0) +
        (if g8 x0 x2 then 4 * (1 - 2 * u1) * (u0 * b2 + u2 * b0) else 0) +
        (if g8 x1 x2 then 4 * (1 - 2 * u0) * (u1 * b2 + u2 * b1) else 0)
      let d4 := 8 * (b0 + b1 + b2)
      5000 * n4 - 253 * d4
    | .C_shr_w =>
      let w0 := boolToInt (g8 r1 x0); let w1 := boolToInt (g8 r1 x1); let w2 := boolToInt (g8 r1 x2)
      let a0 := boolToInt (g8 r0 x0 && !(g8 r1 x0))
      let a1 := boolToInt (g8 r0 x1 && !(g8 r1 x1))
      let a2 := boolToInt (g8 r0 x2 && !(g8 r1 x2))
      let n4 :=
        (if g8 x0 x1 then 4 * (1 - 2 * w2) * (w0 * a1 + w1 * a0) else 0) +
        (if g8 x0 x2 then 4 * (1 - 2 * w1) * (w0 * a2 + w2 * a0) else 0) +
        (if g8 x1 x2 then 4 * (1 - 2 * w0) * (w1 * a2 + w2 * a1) else 0)
      let d4 := 8 * (a0 + a1 + a2)
      5000 * n4 - 253 * d4
    | _ => 0
  | [x0, x1, x2, x3] =>
    fastGapPair4 name g8 r0 r1 x0 x1 x2 x3 +
    fastGapPair4 name g8 r0 r1 x0 x2 x1 x3 +
    fastGapPair4 name g8 r0 r1 x0 x3 x1 x2 +
    fastGapPair4 name g8 r0 r1 x1 x2 x0 x3 +
    fastGapPair4 name g8 r0 r1 x1 x3 x0 x2 +
    fastGapPair4 name g8 r0 r1 x2 x3 x0 x1 -
    253 * fast4DSum4 name g8 r0 r1 x0 x1 x2 x3
  | _ => 0

theorem sumPermStep2_eq (x0 x1 : Fin 8) (hne : x0 ≠ x1) (F : List (Fin 8) → Int) :
    sumPermStep [x0, x1] 2 [] (fun p _ => F p) = F [x0, x1] + F [x1, x0] := by
  have hb : (x0 == x1) = false := beq_false_of_ne hne
  simp [sumPermStep, sumList, hb]

theorem sumPermStep3_eq (x0 x1 x2 : Fin 8) (hnod : [x0, x1, x2].Nodup) (F : List (Fin 8) → Int) :
    sumPermStep [x0, x1, x2] 3 [] (fun p _ => F p) =
      F [x0, x1, x2] + F [x0, x2, x1] + F [x1, x0, x2] +
      F [x1, x2, x0] + F [x2, x0, x1] + F [x2, x1, x0] := by
  have h01 : x0 ≠ x1 := fun h => by simp [h] at hnod
  have h02 : x0 ≠ x2 := fun h => by simp [h] at hnod
  have h12 : x1 ≠ x2 := fun h => by simp [h] at hnod
  have b01 : (x0 == x1) = false := beq_false_of_ne h01
  have b02 : (x0 == x2) = false := beq_false_of_ne h02
  have b12 : (x1 == x2) = false := beq_false_of_ne h12
  simp [sumPermStep, sumList, b01, b02, b12]
  omega

theorem sumPermStep4_eq (x0 x1 x2 x3 : Fin 8) (hnod : [x0, x1, x2, x3].Nodup) (F : List (Fin 8) → Int) :
    sumPermStep [x0, x1, x2, x3] 4 [] (fun p _ => F p) =
      (F [x2, x3, x0, x1] + F [x2, x3, x1, x0] + F [x3, x2, x0, x1] + F [x3, x2, x1, x0]) +
      (F [x1, x3, x0, x2] + F [x1, x3, x2, x0] + F [x3, x1, x0, x2] + F [x3, x1, x2, x0]) +
      (F [x1, x2, x0, x3] + F [x1, x2, x3, x0] + F [x2, x1, x0, x3] + F [x2, x1, x3, x0]) +
      (F [x0, x3, x1, x2] + F [x0, x3, x2, x1] + F [x3, x0, x1, x2] + F [x3, x0, x2, x1]) +
      (F [x0, x2, x1, x3] + F [x0, x2, x3, x1] + F [x2, x0, x1, x3] + F [x2, x0, x3, x1]) +
      (F [x0, x1, x2, x3] + F [x0, x1, x3, x2] + F [x1, x0, x2, x3] + F [x1, x0, x3, x2]) := by
  have h01 : x0 ≠ x1 := fun h => by simp [h] at hnod
  have h02 : x0 ≠ x2 := fun h => by simp [h] at hnod
  have h03 : x0 ≠ x3 := fun h => by simp [h] at hnod
  have h12 : x1 ≠ x2 := fun h => by simp [h] at hnod
  have h13 : x1 ≠ x3 := fun h => by simp [h] at hnod
  have h23 : x2 ≠ x3 := fun h => by simp [h] at hnod
  have b01 : (x0 == x1) = false := beq_false_of_ne h01
  have b02 : (x0 == x2) = false := beq_false_of_ne h02
  have b03 : (x0 == x3) = false := beq_false_of_ne h03
  have b12 : (x1 == x2) = false := beq_false_of_ne h12
  have b13 : (x1 == x3) = false := beq_false_of_ne h13
  have b23 : (x2 == x3) = false := beq_false_of_ne h23
  simp [sumPermStep, sumList, b01, b02, b03, b12, b13, b23]
  omega

private theorem allBool4_sound (f : Bool → Bool → Bool → Bool → Bool)
    (h : allBool1 (fun b0 => allBool1 (fun b1 => allBool1 (fun b2 => allBool1 (fun b3 => f b0 b1 b2 b3)))) = true) :
    ∀ b0 b1 b2 b3 : Bool, f b0 b1 b2 b3 = true :=
  fun b0 b1 b2 b3 => allBool1_sound _ (allBool1_sound _ (allBool1_sound _ (allBool1_sound _ h b0) b1) b2) b3

private theorem allBool5_sound (f : Bool → Bool → Bool → Bool → Bool → Bool)
    (h : allBool1 (fun b0 => allBool1 (fun b1 => allBool1 (fun b2 => allBool1 (fun b3 => allBool1 (fun b4 => f b0 b1 b2 b3 b4))))) = true) :
    ∀ b0 b1 b2 b3 b4 : Bool, f b0 b1 b2 b3 b4 = true :=
  fun b0 b1 b2 b3 b4 => allBool1_sound _ (allBool1_sound _ (allBool1_sound _ (allBool1_sound _ (allBool1_sound _ h b0) b1) b2) b3) b4

private theorem bool_d2_chom :
    allBool1 (fun e01 => allBool1 (fun u0 => allBool1 (fun w0 => allBool1 (fun u1 => allBool1 (fun w1 =>
      let s0 := boolToInt (u0 || w0); let s1 := boolToInt (u1 || w1)
      let n4 := if e01 then 8 * s0 * s1 else 0
      let d4 := 32 * s0 * s1
      let lhs := 5000 * n4 - 253 * d4
      let rhs :=
        (5000 * (if e01 then 4 * s0 * s1 else 0) - 253 * (16 * s0 * s1)) +
        (5000 * (if e01 then 4 * s1 * s0 else 0) - 253 * (16 * s1 * s0))
      lhs == rhs))))) = true := by
  decide

private theorem bool_d3_cshru :
    allBool9 (fun e01 e02 e12 u0 w0 u1 w1 u2 w2 =>
      let bu0 := boolToInt u0; let bu1 := boolToInt u1; let bu2 := boolToInt u2
      let bb0 := boolToInt (w0 && !u0); let bb1 := boolToInt (w1 && !u1); let bb2 := boolToInt (w2 && !u2)
      let n4 :=
        (if e01 then 4 * (1 - 2 * bu2) * (bu0 * bb1 + bu1 * bb0) else 0) +
        (if e02 then 4 * (1 - 2 * bu1) * (bu0 * bb2 + bu2 * bb0) else 0) +
        (if e12 then 4 * (1 - 2 * bu0) * (bu1 * bb2 + bu2 * bb1) else 0)
      let d4 := 8 * (bb0 + bb1 + bb2)
      let lhs := 5000 * n4 - 253 * d4
      let g (e : Bool) (h0 u1 b2 b0 : Int) :=
        5000 * (if e then 4 * h0 * u1 * b2 else 0) - 253 * (4 * b0)
      let h0 := 1 - 2 * bu0; let h1 := 1 - 2 * bu1; let h2 := 1 - 2 * bu2
      let rhs :=
        g e12 h0 bu1 bb2 bb0 + g e12 h0 bu2 bb1 bb0 +
        g e02 h1 bu0 bb2 bb1 + g e02 h1 bu2 bb0 bb1 +
        g e01 h2 bu0 bb1 bb2 + g e01 h2 bu1 bb0 bb2
      lhs == rhs) = true := by
  decide

private theorem bool_d3_cshrw :
    allBool9 (fun e01 e02 e12 u0 w0 u1 w1 u2 w2 =>
      let bw0 := boolToInt w0; let bw1 := boolToInt w1; let bw2 := boolToInt w2
      let ba0 := boolToInt (u0 && !w0); let ba1 := boolToInt (u1 && !w1); let ba2 := boolToInt (u2 && !w2)
      let n4 :=
        (if e01 then 4 * (1 - 2 * bw2) * (bw0 * ba1 + bw1 * ba0) else 0) +
        (if e02 then 4 * (1 - 2 * bw1) * (bw0 * ba2 + bw2 * ba0) else 0) +
        (if e12 then 4 * (1 - 2 * bw0) * (bw1 * ba2 + bw2 * ba1) else 0)
      let d4 := 8 * (ba0 + ba1 + ba2)
      let lhs := 5000 * n4 - 253 * d4
      let g (e : Bool) (h0 w1 a2 a0 : Int) :=
        5000 * (if e then 4 * h0 * w1 * a2 else 0) - 253 * (4 * a0)
      let h0 := 1 - 2 * bw0; let h1 := 1 - 2 * bw1; let h2 := 1 - 2 * bw2
      let rhs :=
        g e12 h0 bw1 ba2 ba0 + g e12 h0 bw2 ba1 ba0 +
        g e02 h1 bw0 ba2 ba1 + g e02 h1 bw2 ba0 ba1 +
        g e01 h2 bw0 ba1 ba2 + g e01 h2 bw1 ba0 ba2
      lhs == rhs) = true := by
  decide

private theorem bool_4d_sum4 :
    allBool1 (fun b0 => allBool1 (fun b1 => allBool1 (fun b2 => allBool1 (fun b3 =>
      let f0 := boolToInt b0; let f1 := boolToInt b1
      let f2 := boolToInt b2; let f3 := boolToInt b3
      let s := f0 + f1 + f2 + f3
      8 * (s * (s - 1)) ==
        (4 * f2 * f3 + 4 * f2 * f3 + 4 * f3 * f2 + 4 * f3 * f2) +
        (4 * f1 * f3 + 4 * f1 * f3 + 4 * f3 * f1 + 4 * f3 * f1) +
        (4 * f1 * f2 + 4 * f1 * f2 + 4 * f2 * f1 + 4 * f2 * f1) +
        (4 * f0 * f3 + 4 * f0 * f3 + 4 * f3 * f0 + 4 * f3 * f0) +
        (4 * f0 * f2 + 4 * f0 * f2 + 4 * f2 * f0 + 4 * f2 * f0) +
        (4 * f0 * f1 + 4 * f0 * f1 + 4 * f1 * f0 + 4 * f1 * f0))))) = true := by
  decide

private theorem bool_pair4_vpad_chk :
    allBool1 (fun eab => allBool1 (fun u0 => allBool1 (fun u1 => allBool1 (fun u2 => allBool1 (fun u3 =>
      let b0 := boolToInt u0; let b1 := boolToInt u1; let b2 := boolToInt u2; let b3 := boolToInt u3
      let r0 := 1 - b0; let r1 := 1 - b1; let r2 := 1 - b2; let r3 := 1 - b3
      let h0 := 1 - 2 * b0; let h1 := 1 - 2 * b1; let h2 := 1 - 2 * b2; let h3 := 1 - 2 * b3
      let lhs := if eab then 4 * (h2 * r3 + h3 * r2) * (b0 * r1 + b1 * r0) + 4 * h2 * h3 * r0 * r1 else 0
      let p (p0 p1 p2 p3 : Nat) :=
        let hh := fun x => if x == 0 then h0 else if x == 1 then h1 else if x == 2 then h2 else h3
        let rr := fun x => if x == 0 then r0 else if x == 1 then r1 else if x == 2 then r2 else r3
        let uu := fun x => if x == 0 then b0 else if x == 1 then b1 else if x == 2 then b2 else b3
        if eab then 4 * hh p0 * rr p1 * uu p2 * rr p3 + 1 * hh p0 * hh p1 * rr p2 * rr p3 else 0
      lhs == p 2 3 0 1 + p 2 3 1 0 + p 3 2 0 1 + p 3 2 1 0))))) = true := by
  decide

private theorem bool_pair4_emu1_chk :
    allBool9 (fun eab u0 w0 u1 w1 u2 w2 u3 w3 =>
      let r0 := 1 - boolToInt (u0 || w0); let r1 := 1 - boolToInt (u1 || w1)
      let r2 := 1 - boolToInt (u2 || w2); let r3 := 1 - boolToInt (u3 || w3)
      let h0 := 1 - 2 * boolToInt u0; let h1 := 1 - 2 * boolToInt u1
      let h2 := 1 - 2 * boolToInt u2; let h3 := 1 - 2 * boolToInt u3
      let b0 := boolToInt u0; let b1 := boolToInt u1; let b2 := boolToInt u2; let b3 := boolToInt u3
      let lhs := if eab then 4 * (h2 * r3 + h3 * r2) * (b0 * r1 + b1 * r0) + 4 * h2 * h3 * r0 * r1 else 0
      let p (p0 p1 p2 p3 : Nat) :=
        let hh := fun x => if x == 0 then h0 else if x == 1 then h1 else if x == 2 then h2 else h3
        let rr := fun x => if x == 0 then r0 else if x == 1 then r1 else if x == 2 then r2 else r3
        let uu := fun x => if x == 0 then b0 else if x == 1 then b1 else if x == 2 then b2 else b3
        if eab then 4 * hh p0 * rr p1 * uu p2 * rr p3 + 1 * hh p0 * hh p1 * rr p2 * rr p3 else 0
      lhs == p 2 3 0 1 + p 2 3 1 0 + p 3 2 0 1 + p 3 2 1 0) = true := by
  decide

private theorem bool_pair4_emu2_chk :
    allBool9 (fun eab u0 w0 u1 w1 u2 w2 u3 w3 =>
      let r0 := 1 - boolToInt (u0 || w0); let r1 := 1 - boolToInt (u1 || w1)
      let r2 := 1 - boolToInt (u2 || w2); let r3 := 1 - boolToInt (u3 || w3)
      let h0 := 1 - 2 * boolToInt w0; let h1 := 1 - 2 * boolToInt w1
      let h2 := 1 - 2 * boolToInt w2; let h3 := 1 - 2 * boolToInt w3
      let b0 := boolToInt w0; let b1 := boolToInt w1; let b2 := boolToInt w2; let b3 := boolToInt w3
      let lhs := if eab then 4 * (h2 * r3 + h3 * r2) * (b0 * r1 + b1 * r0) + 4 * h2 * h3 * r0 * r1 else 0
      let p (p0 p1 p2 p3 : Nat) :=
        let hh := fun x => if x == 0 then h0 else if x == 1 then h1 else if x == 2 then h2 else h3
        let rr := fun x => if x == 0 then r0 else if x == 1 then r1 else if x == 2 then r2 else r3
        let ww := fun x => if x == 0 then b0 else if x == 1 then b1 else if x == 2 then b2 else b3
        if eab then 4 * hh p0 * rr p1 * ww p2 * rr p3 + 1 * hh p0 * hh p1 * rr p2 * rr p3 else 0
      lhs == p 2 3 0 1 + p 2 3 1 0 + p 3 2 0 1 + p 3 2 1 0) = true := by
  decide

private theorem bool_pair4_cshrsym_chk :
    allBool9 (fun eab u0 w0 u1 w1 u2 w2 u3 w3 =>
      let a0 := boolToInt (u0 && !w0); let b0 := boolToInt (w0 && !u0)
      let a1 := boolToInt (u1 && !w1); let b1 := boolToInt (w1 && !u1)
      let hc2 := 1 - 2 * boolToInt (u2 && w2); let hc3 := 1 - 2 * boolToInt (u3 && w3)
      let lhs := if eab then 4 * hc2 * hc3 * (a0 * b1 + a1 * b0) else 0
      let p (p0 p1 p2 p3 : Nat) :=
        let hc := fun x => if x == 2 then hc2 else hc3
        let aa := fun x => if x == 0 then a0 else a1
        let bb := fun x => if x == 0 then b0 else b1
        if eab then 2 * hc p0 * hc p1 * aa p2 * bb p3 else 0
      lhs == p 2 3 0 1 + p 2 3 1 0 + p 3 2 0 1 + p 3 2 1 0) = true := by
  decide

private theorem bool_pair4_npad_chk :
    allBool9 (fun eab u0 w0 u1 w1 u2 w2 u3 w3 =>
      let s0 := boolToInt (u0 || w0); let s1 := boolToInt (u1 || w1)
      let s2 := boolToInt (u2 || w2); let s3 := boolToInt (u3 || w3)
      let r0 := 1 - s0; let r1 := 1 - s1; let r2 := 1 - s2; let r3 := 1 - s3
      let hs0 := 1 - 2 * s0; let hs1 := 1 - 2 * s1; let hs2 := 1 - 2 * s2; let hs3 := 1 - 2 * s3
      let lhs := if eab then 16 * r2 * r3 * s0 * s1 + 4 * (hs2 * r3 + hs3 * r2) * (s0 * r1 + s1 * r0) + 4 * hs2 * hs3 * r0 * r1 else 0
      let p (p0 p1 p2 p3 : Nat) :=
        let hs := fun x => if x == 0 then hs0 else if x == 1 then hs1 else if x == 2 then hs2 else hs3
        let rr := fun x => if x == 0 then r0 else if x == 1 then r1 else if x == 2 then r2 else r3
        let ss := fun x => if x == 0 then s0 else if x == 1 then s1 else if x == 2 then s2 else s3
        if eab then 4 * rr p0 * rr p1 * ss p2 * ss p3 + 4 * hs p0 * rr p1 * ss p2 * rr p3 + 1 * hs p0 * hs p1 * rr p2 * rr p3 else 0
      lhs == p 2 3 0 1 + p 2 3 1 0 + p 3 2 0 1 + p 3 2 1 0) = true := by
  decide

private theorem one_sub_boolToInt (b : Bool) :
    1 - boolToInt b = boolToInt (!b) := by
  cases b <;> rfl

theorem fastRoleGapSum_eq (name : HalfName) (g8 : Fin 8 → Fin 8 → Bool)
    (hsymm : IsSymm 8 g8) (r0 r1 : Fin 8) (xs : List (Fin 8))
    (hlen : xs.length = (specMeta name).2.1) (hnod : xs.Nodup) :
    fastRoleGapSum name g8 r0 r1 xs =
      sumPermStep xs (specMeta name).2.1 [] (fun roles _ => gapOfRoles name g8 r0 r1 roles) := by
  cases name
  · -- V_deg (d = 1)
    rcases xs with _ | ⟨x0, _ | _⟩ <;> simp [specMeta] at hlen
    simp [fastRoleGapSum, specMeta, sumPermStep, sumList, gapOfRoles, evalTermList, spec4N, spec4D, evalFeature, rolesFn]
    omega
  · -- V_pad (d = 4)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [specMeta] at hlen
    simp only [fastRoleGapSum, specMeta]
    rw [sumPermStep4_eq x0 x1 x2 x3 hnod]
    have h4N : ∀ a b c d : Fin 8,
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, a, b]) (spec4N .V_pad) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, b, a]) (spec4N .V_pad) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, a, b]) (spec4N .V_pad) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, b, a]) (spec4N .V_pad) =
        fastGapPair4 .V_pad g8 r0 r1 a b c d := by
      intro a b c d
      have hba : g8 b a = g8 a b := hsymm b a
      have hc := of_decide_eq_true (allBool5_sound _ bool_pair4_vpad_chk (g8 a b) (g8 r0 a) (g8 r0 b) (g8 r0 c) (g8 r0 d))
      simp only [fastGapPair4, evalTermList, spec4N, evalFeature, rolesFn, List.foldl_cons, List.foldl_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc ⊢
      simp only [hba]
      by_cases hgab : g8 a b = true
      · simp only [hgab, ↓reduceIte, Int.zero_add] at hc ⊢
        rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
        exact congrArg (5000 * ·) (by simpa [Int.mul_assoc] using hc.symm)
      · have hgabf : (g8 a b = true) = False := propext ⟨fun h => absurd h hgab, False.elim⟩
        simp only [hgabf, ↓reduceIte, Int.add_zero, Int.mul_zero] at hc ⊢
    have h4D : ∀ a b c d : Fin 8,
        evalTermList g8 r0 r1 (rolesFn r0 [a, b, c, d]) (spec4D .V_pad) =
          4 * boolToInt (!(g8 r0 a)) * boolToInt (!(g8 r0 b)) := by
      intro a b c d
      simp [evalTermList, spec4D, evalFeature, rolesFn, one_sub_boolToInt, Int.mul_assoc]
    have hd := of_decide_eq_true (allBool4_sound _ bool_4d_sum4 (!(g8 r0 x0)) (!(g8 r0 x1)) (!(g8 r0 x2)) (!(g8 r0 x3)))
    have h253 := congrArg (fun z : Int => 253 * z) hd
    simp only [Int.mul_add, Int.mul_assoc] at h253
    simp only [gapOfRoles, h4D, fast4DSum4, one_sub_boolToInt, Int.mul_assoc] at h253 ⊢
    have h01 := h4N x0 x1 x2 x3; have h02 := h4N x0 x2 x1 x3; have h03 := h4N x0 x3 x1 x2
    have h12 := h4N x1 x2 x0 x3; have h13 := h4N x1 x3 x0 x2; have h23 := h4N x2 x3 x0 x1
    omega
  · -- E_mu1 (d = 4)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [specMeta] at hlen
    simp only [fastRoleGapSum, specMeta]
    rw [sumPermStep4_eq x0 x1 x2 x3 hnod]
    have h4N : ∀ a b c d : Fin 8,
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, a, b]) (spec4N .E_mu1) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, b, a]) (spec4N .E_mu1) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, a, b]) (spec4N .E_mu1) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, b, a]) (spec4N .E_mu1) =
        fastGapPair4 .E_mu1 g8 r0 r1 a b c d := by
      intro a b c d
      have hba : g8 b a = g8 a b := hsymm b a
      have hc := of_decide_eq_true (allBool9_sound _ bool_pair4_emu1_chk (g8 a b) (g8 r0 a) (g8 r1 a) (g8 r0 b) (g8 r1 b) (g8 r0 c) (g8 r1 c) (g8 r0 d) (g8 r1 d))
      simp only [fastGapPair4, evalTermList, spec4N, evalFeature, rolesFn, List.foldl_cons, List.foldl_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc ⊢
      simp only [hba]
      by_cases hgab : g8 a b = true
      · simp only [hgab, ↓reduceIte, Int.zero_add] at hc ⊢
        rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
        exact congrArg (5000 * ·) (by simpa [Int.mul_assoc] using hc.symm)
      · have hgabf : (g8 a b = true) = False := propext ⟨fun h => absurd h hgab, False.elim⟩
        simp only [hgabf, ↓reduceIte, Int.add_zero, Int.mul_zero] at hc ⊢
    have h4D : ∀ a b c d : Fin 8,
        evalTermList g8 r0 r1 (rolesFn r0 [a, b, c, d]) (spec4D .E_mu1) =
          4 * boolToInt (!(g8 r0 a || g8 r1 a)) * boolToInt (!(g8 r0 b || g8 r1 b)) := by
      intro a b c d; simp [evalTermList, spec4D, evalFeature, rolesFn, one_sub_boolToInt, Int.mul_assoc]
    have hd := of_decide_eq_true (allBool4_sound _ bool_4d_sum4 (!(g8 r0 x0 || g8 r1 x0)) (!(g8 r0 x1 || g8 r1 x1)) (!(g8 r0 x2 || g8 r1 x2)) (!(g8 r0 x3 || g8 r1 x3)))
    have h253 := congrArg (fun z : Int => 253 * z) hd
    simp only [Int.mul_add, Int.mul_assoc] at h253
    simp only [gapOfRoles, h4D, fast4DSum4, one_sub_boolToInt, Int.mul_assoc] at h253 ⊢
    have h01 := h4N x0 x1 x2 x3; have h02 := h4N x0 x2 x1 x3; have h03 := h4N x0 x3 x1 x2
    have h12 := h4N x1 x2 x0 x3; have h13 := h4N x1 x3 x0 x2; have h23 := h4N x2 x3 x0 x1
    omega
  · -- E_mu2 (d = 4)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [specMeta] at hlen
    simp only [fastRoleGapSum, specMeta]
    rw [sumPermStep4_eq x0 x1 x2 x3 hnod]
    have h4N : ∀ a b c d : Fin 8,
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, a, b]) (spec4N .E_mu2) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, b, a]) (spec4N .E_mu2) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, a, b]) (spec4N .E_mu2) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, b, a]) (spec4N .E_mu2) =
        fastGapPair4 .E_mu2 g8 r0 r1 a b c d := by
      intro a b c d
      have hba : g8 b a = g8 a b := hsymm b a
      have hc := of_decide_eq_true (allBool9_sound _ bool_pair4_emu2_chk (g8 a b) (g8 r0 a) (g8 r1 a) (g8 r0 b) (g8 r1 b) (g8 r0 c) (g8 r1 c) (g8 r0 d) (g8 r1 d))
      simp only [fastGapPair4, evalTermList, spec4N, evalFeature, rolesFn, List.foldl_cons, List.foldl_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc ⊢
      simp only [hba]
      by_cases hgab : g8 a b = true
      · simp only [hgab, ↓reduceIte, Int.zero_add] at hc ⊢
        rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
        exact congrArg (5000 * ·) (by simpa [Int.mul_assoc] using hc.symm)
      · have hgabf : (g8 a b = true) = False := propext ⟨fun h => absurd h hgab, False.elim⟩
        simp only [hgabf, ↓reduceIte, Int.add_zero, Int.mul_zero] at hc ⊢
    have h4D : ∀ a b c d : Fin 8,
        evalTermList g8 r0 r1 (rolesFn r0 [a, b, c, d]) (spec4D .E_mu2) =
          4 * boolToInt (!(g8 r0 a || g8 r1 a)) * boolToInt (!(g8 r0 b || g8 r1 b)) := by
      intro a b c d; simp [evalTermList, spec4D, evalFeature, rolesFn, one_sub_boolToInt, Int.mul_assoc]
    have hd := of_decide_eq_true (allBool4_sound _ bool_4d_sum4 (!(g8 r0 x0 || g8 r1 x0)) (!(g8 r0 x1 || g8 r1 x1)) (!(g8 r0 x2 || g8 r1 x2)) (!(g8 r0 x3 || g8 r1 x3)))
    have h253 := congrArg (fun z : Int => 253 * z) hd
    simp only [Int.mul_add, Int.mul_assoc] at h253
    simp only [gapOfRoles, h4D, fast4DSum4, one_sub_boolToInt, Int.mul_assoc] at h253 ⊢
    have h01 := h4N x0 x1 x2 x3; have h02 := h4N x0 x2 x1 x3; have h03 := h4N x0 x3 x1 x2
    have h12 := h4N x1 x2 x0 x3; have h13 := h4N x1 x3 x0 x2; have h23 := h4N x2 x3 x0 x1
    omega
  · -- C_reg (d = 1)
    rcases xs with _ | ⟨x0, _ | _⟩ <;> simp [specMeta] at hlen
    simp [fastRoleGapSum, specMeta, sumPermStep, sumList, gapOfRoles, evalTermList, spec4N, spec4D, evalFeature, rolesFn]
    omega
  · -- N_reg (d = 1)
    rcases xs with _ | ⟨x0, _ | _⟩ <;> simp [specMeta] at hlen
    simp [fastRoleGapSum, specMeta, sumPermStep, sumList, gapOfRoles, evalTermList, spec4N, spec4D, evalFeature, rolesFn]
    omega
  · -- C_shr_u (d = 3)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp [specMeta] at hlen
    simp only [fastRoleGapSum, specMeta]
    rw [sumPermStep3_eq x0 x1 x2 hnod]
    have h10 : g8 x1 x0 = g8 x0 x1 := hsymm x1 x0
    have h20 : g8 x2 x0 = g8 x0 x2 := hsymm x2 x0
    have h21 : g8 x2 x1 = g8 x1 x2 := hsymm x2 x1
    have hc := of_decide_eq_true (allBool9_sound _ bool_d3_cshru (g8 x0 x1) (g8 x0 x2) (g8 x1 x2) (g8 r0 x0) (g8 r1 x0) (g8 r0 x1) (g8 r1 x1) (g8 r0 x2) (g8 r1 x2))
    simp only [gapOfRoles, evalTermList, spec4N, spec4D, evalFeature, rolesFn, List.foldl_cons, List.foldl_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc ⊢
    simp only [h10, h20, h21]
    simpa [Int.mul_assoc] using hc
  · -- C_shr_w (d = 3)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp [specMeta] at hlen
    simp only [fastRoleGapSum, specMeta]
    rw [sumPermStep3_eq x0 x1 x2 hnod]
    have h10 : g8 x1 x0 = g8 x0 x1 := hsymm x1 x0
    have h20 : g8 x2 x0 = g8 x0 x2 := hsymm x2 x0
    have h21 : g8 x2 x1 = g8 x1 x2 := hsymm x2 x1
    have hc := of_decide_eq_true (allBool9_sound _ bool_d3_cshrw (g8 x0 x1) (g8 x0 x2) (g8 x1 x2) (g8 r0 x0) (g8 r1 x0) (g8 r0 x1) (g8 r1 x1) (g8 r0 x2) (g8 r1 x2))
    simp only [gapOfRoles, evalTermList, spec4N, spec4D, evalFeature, rolesFn, List.foldl_cons, List.foldl_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc ⊢
    simp only [h10, h20, h21]
    simpa [Int.mul_assoc] using hc
  · -- C_shr_sym (d = 4)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [specMeta] at hlen
    simp only [fastRoleGapSum, specMeta]
    rw [sumPermStep4_eq x0 x1 x2 x3 hnod]
    have h4N : ∀ a b c d : Fin 8,
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, a, b]) (spec4N .C_shr_sym) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, b, a]) (spec4N .C_shr_sym) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, a, b]) (spec4N .C_shr_sym) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, b, a]) (spec4N .C_shr_sym) =
        fastGapPair4 .C_shr_sym g8 r0 r1 a b c d := by
      intro a b c d
      have hba : g8 b a = g8 a b := hsymm b a
      have hc := of_decide_eq_true (allBool9_sound _ bool_pair4_cshrsym_chk (g8 a b) (g8 r0 a) (g8 r1 a) (g8 r0 b) (g8 r1 b) (g8 r0 c) (g8 r1 c) (g8 r0 d) (g8 r1 d))
      simp only [fastGapPair4, evalTermList, spec4N, evalFeature, rolesFn, List.foldl_cons, List.foldl_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc ⊢
      simp only [hba]
      by_cases hgab : g8 a b = true
      · simp only [hgab, ↓reduceIte, Int.zero_add] at hc ⊢
        rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
        exact congrArg (5000 * ·) (by simpa [Int.mul_assoc] using hc.symm)
      · have hgabf : (g8 a b = true) = False := propext ⟨fun h => absurd h hgab, False.elim⟩
        simp only [hgabf, ↓reduceIte, Int.add_zero, Int.mul_zero] at hc ⊢
    have h4D : ∀ a b c d : Fin 8,
        evalTermList g8 r0 r1 (rolesFn r0 [a, b, c, d]) (spec4D .C_shr_sym) =
          4 * boolToInt (g8 r0 a != g8 r1 a) * boolToInt (g8 r0 b != g8 r1 b) := by
      intro a b c d; simp [evalTermList, spec4D, evalFeature, rolesFn, Int.mul_assoc]
    have hd := of_decide_eq_true (allBool4_sound _ bool_4d_sum4 (g8 r0 x0 != g8 r1 x0) (g8 r0 x1 != g8 r1 x1) (g8 r0 x2 != g8 r1 x2) (g8 r0 x3 != g8 r1 x3))
    have h253 := congrArg (fun z : Int => 253 * z) hd
    simp only [Int.mul_add, Int.mul_assoc] at h253
    simp only [gapOfRoles, h4D, fast4DSum4, Int.mul_assoc] at h253 ⊢
    have h01 := h4N x0 x1 x2 x3; have h02 := h4N x0 x2 x1 x3; have h03 := h4N x0 x3 x1 x2
    have h12 := h4N x1 x2 x0 x3; have h13 := h4N x1 x3 x0 x2; have h23 := h4N x2 x3 x0 x1
    omega
  · -- C_hom (d = 2)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [specMeta] at hlen
    simp only [fastRoleGapSum, specMeta]
    have hne : x0 ≠ x1 := fun h => by simp [h] at hnod
    rw [sumPermStep2_eq x0 x1 hne]
    have h10 : g8 x1 x0 = g8 x0 x1 := hsymm x1 x0
    have hc := of_decide_eq_true (allBool5_sound _ bool_d2_chom (g8 x0 x1) (g8 r0 x0) (g8 r1 x0) (g8 r0 x1) (g8 r1 x1))
    simp only [gapOfRoles, evalTermList, spec4N, spec4D, evalFeature, rolesFn, List.foldl_cons, List.foldl_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc ⊢
    simp only [h10]
    simpa [Int.mul_assoc] using hc
  · -- N_pad (d = 4)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp [specMeta] at hlen
    simp only [fastRoleGapSum, specMeta]
    rw [sumPermStep4_eq x0 x1 x2 x3 hnod]
    have h4N : ∀ a b c d : Fin 8,
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, a, b]) (spec4N .N_pad) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [c, d, b, a]) (spec4N .N_pad) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, a, b]) (spec4N .N_pad) +
        5000 * evalTermList g8 r0 r1 (rolesFn r0 [d, c, b, a]) (spec4N .N_pad) =
        fastGapPair4 .N_pad g8 r0 r1 a b c d := by
      intro a b c d
      have hba : g8 b a = g8 a b := hsymm b a
      have hc := of_decide_eq_true (allBool9_sound _ bool_pair4_npad_chk (g8 a b) (g8 r0 a) (g8 r1 a) (g8 r0 b) (g8 r1 b) (g8 r0 c) (g8 r1 c) (g8 r0 d) (g8 r1 d))
      simp only [fastGapPair4, evalTermList, spec4N, evalFeature, rolesFn, List.foldl_cons, List.foldl_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hc ⊢
      simp only [hba]
      by_cases hgab : g8 a b = true
      · simp only [hgab, ↓reduceIte, Int.zero_add] at hc ⊢
        rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
        exact congrArg (5000 * ·) (by simpa [Int.mul_assoc] using hc.symm)
      · have hgabf : (g8 a b = true) = False := propext ⟨fun h => absurd h hgab, False.elim⟩
        simp only [hgabf, ↓reduceIte, Int.add_zero, Int.mul_zero] at hc ⊢
    have h4D : ∀ a b c d : Fin 8,
        evalTermList g8 r0 r1 (rolesFn r0 [a, b, c, d]) (spec4D .N_pad) =
          4 * boolToInt (!(g8 r0 a || g8 r1 a)) * boolToInt (!(g8 r0 b || g8 r1 b)) := by
      intro a b c d; simp [evalTermList, spec4D, evalFeature, rolesFn, one_sub_boolToInt, Int.mul_assoc]
    have hd := of_decide_eq_true (allBool4_sound _ bool_4d_sum4 (!(g8 r0 x0 || g8 r1 x0)) (!(g8 r0 x1 || g8 r1 x1)) (!(g8 r0 x2 || g8 r1 x2)) (!(g8 r0 x3 || g8 r1 x3)))
    have h253 := congrArg (fun z : Int => 253 * z) hd
    simp only [Int.mul_add, Int.mul_assoc] at h253
    simp only [gapOfRoles, h4D, fast4DSum4, one_sub_boolToInt, Int.mul_assoc] at h253 ⊢
    have h01 := h4N x0 x1 x2 x3; have h02 := h4N x0 x2 x1 x3; have h03 := h4N x0 x3 x1 x2
    have h12 := h4N x1 x2 x0 x3; have h13 := h4N x1 x3 x0 x2; have h23 := h4N x2 x3 x0 x1
    omega
  · -- C_sq (d = 0)
    rcases xs with _ | _ <;> simp [specMeta] at hlen
    simp [fastRoleGapSum, specMeta, sumPermStep, gapOfRoles, evalTermList, spec4N, spec4D]
  · -- N_sq (d = 0)
    rcases xs with _ | _ <;> simp [specMeta] at hlen
    simp [fastRoleGapSum, specMeta, sumPermStep, gapOfRoles, evalTermList, spec4N, spec4D]

def NatTree.allLt (bound : Nat) : NatTree → Bool
  | .empty => 0 < bound
  | .leaf v => v < bound
  | .node lo hi => lo.allLt bound && hi.allLt bound

theorem NatTree.allLt_sound (bound : Nat) :
    ∀ (t : NatTree), t.allLt bound = true → ∀ idx : Nat, t.getD 0 idx < bound
  | .empty, h, _ => by simpa [NatTree.allLt, NatTree.getD] using h
  | .leaf v, h, _ => by simpa [NatTree.allLt, NatTree.getD] using h
  | .node lo hi, h, idx => by
    simp only [NatTree.allLt] at h
    have hp := Bool.and_eq_true _ _ |>.mp h
    simp only [NatTree.getD]
    split
    · exact NatTree.allLt_sound bound lo hp.1 (idx >>> 1)
    · exact NatTree.allLt_sound bound hi hp.2 (idx >>> 1)

def FamPermInv (k a tc : Nat) (fn : Nat → Nat) : Prop :=
  ∀ (g8 : Fin 8 → Fin 8 → Bool) (roots y1 y2 : List (Fin 8)),
    IsIrrefl 8 g8 → IsSymm 8 g8 →
    roots.length = k → y1.length = a → y1.Perm y2 →
    inducedCodeLen ⟨0, by decide⟩ g8 roots k = tc →
    fn (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y1) (k + a)) =
      fn (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y2) (k + a))

theorem famPermInv_singleton (k tc : Nat) (fn : Nat → Nat) :
    FamPermInv k 1 tc fn := by
  intro g8 roots y1 y2 _ _ _ hy1 hperm _
  rcases y1 with _ | ⟨x, _ | _⟩ <;> simp at hy1
  have hy2 : y2 = [x] := List.perm_singleton.mp hperm.symm
  subst hy2; rfl

theorem famPermInv_of_tree (k a tc ebits : Nat) (tree : NatTree)
    (hebits : ebits = (k + a) * (k + a - 1) / 2 - k * (k - 1) / 2)
    (hchk : ((List.range (a - 1)).all fun s =>
      allRangeAux ebits 0 (1 <<< ebits) fun upper =>
        tree.getD 0 (swapAdjUpper k (k + a) tc s upper) == tree.getD 0 upper) = true) :
    FamPermInv k a tc (fun cy => tree.getD 0 (cy >>> (k * (k - 1) / 2))) :=
  famTree_perm_inv k a tc ebits tree hebits hchk

theorem famPermInv_of_sigKey (k a tc : Nat) (f : Nat → Nat) :
    FamPermInv k a tc (fun cy => f (sigKey k (k + a) cy)) := by
  intro g8 roots y1 y2 hirr hsymm hr hy1 hperm _
  dsimp only
  rw [sigKey_perm_invariant k a g8 hirr hsymm roots y1 y2 hr hy1 hperm]

def FastCertInv (fc : FastCertData) : Prop :=
  (∀ b ∈ fc.blocks,
    b.k + 2 * b.a = 8 ∧
    (∀ cy, b.fam cy < 256) ∧
    FamPermInv b.k b.a b.typeCode b.fam) ∧
  (∀ c ∈ fc.cons,
    (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8 ∧
    c.typeCode = (if c.name == .E_mu1 || c.name == .E_mu2 then 1 else 0) ∧
    FamPermInv (specMeta c.name).1 c.a c.typeCode c.lam) ∧
  (∀ l ∈ fc.locs,
    (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8 ∧
    l.typeCode = (if l.name == .E_mu1 || l.name == .E_mu2 then 1 else 0) ∧
    (∀ cy, l.fam cy < 256) ∧
    FamPermInv (specMeta l.name).1 l.a l.typeCode l.fam)

/- ========================================================================= -/
/- 7. `TrieMap.merge`, `PairTrie.addSym`, `QMat`, and `checkMatSlicePN`      -/
/- ========================================================================= -/

def TrieMap.merge {α : Type} (m : α → α → α) : TrieMap α → TrieMap α → TrieMap α
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (m a b)
  | .node l1 r1, .node l2 r2 => .node (TrieMap.merge m l1 l2) (TrieMap.merge m r1 r2)
  | .leaf a, .node _ _ => .leaf a
  | .node _ _, .leaf b => .leaf b

def TrieMap.set {α : Type} : Nat → TrieMap α → Nat → α → TrieMap α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, idx, v =>
    if (idx &&& 1) == 0 then
      .node (TrieMap.set d .empty (idx >>> 1) v) .empty
    else
      .node .empty (TrieMap.set d .empty (idx >>> 1) v)
  | d + 1, .leaf _, idx, v =>
    if (idx &&& 1) == 0 then
      .node (TrieMap.set d .empty (idx >>> 1) v) .empty
    else
      .node .empty (TrieMap.set d .empty (idx >>> 1) v)
  | d + 1, .node lo hi, idx, v =>
    if (idx &&& 1) == 0 then
      .node (TrieMap.set d lo (idx >>> 1) v) hi
    else
      .node lo (TrieMap.set d hi (idx >>> 1) v)

def NatTrie.add (w : Nat) : Nat → NatTrie → Nat → NatTrie
  | 0, .empty, _ => .leaf w
  | 0, .leaf c, _ => .leaf (c + w)
  | 0, .node _ _, _ => .leaf w
  | d + 1, .empty, idx =>
    if (idx &&& 1) == 0 then
      .node (NatTrie.add w d .empty (idx >>> 1)) .empty
    else
      .node .empty (NatTrie.add w d .empty (idx >>> 1))
  | _ + 1, .leaf c, _ => .leaf (c + w)
  | d + 1, .node lo hi, idx =>
    if (idx &&& 1) == 0 then
      .node (NatTrie.add w d lo (idx >>> 1)) hi
    else
      .node lo (NatTrie.add w d hi (idx >>> 1))

def PairTrie.add (dfz w : Nat) : Nat → PairTrie → Nat → Nat → PairTrie
  | 0, .empty, _, fz => .leaf (NatTrie.add w dfz .empty fz)
  | 0, .leaf t, _, fz => .leaf (NatTrie.add w dfz t fz)
  | 0, .node _ _, _, fz => .leaf (NatTrie.add w dfz .empty fz)
  | d + 1, .empty, fy, fz =>
    if (fy &&& 1) == 0 then
      .node (PairTrie.add dfz w d .empty (fy >>> 1) fz) .empty
    else
      .node .empty (PairTrie.add dfz w d .empty (fy >>> 1) fz)
  | _ + 1, .leaf t, _, fz => .leaf (NatTrie.add w dfz t fz)
  | d + 1, .node lo hi, fy, fz =>
    if (fy &&& 1) == 0 then
      .node (PairTrie.add dfz w d lo (fy >>> 1) fz) hi
    else
      .node lo (PairTrie.add dfz w d hi (fy >>> 1) fz)

def PairTrie.incSym (dfz d : Nat) (pt : PairTrie) (fy fz : Nat) : PairTrie :=
  if fy ≤ fz then PairTrie.inc dfz d pt fy fz else PairTrie.inc dfz d pt fz fy

def PairTrie.addSym (dfz w d : Nat) (pt : PairTrie) (fy fz : Nat) : PairTrie :=
  if fy ≤ fz then PairTrie.add dfz w d pt fy fz else PairTrie.add dfz w d pt fz fy

theorem NatTrie.evalSum_zero :
    ∀ (d : Nat) (t : NatTrie), NatTrie.evalSum d t (fun _ => 0) = 0 := by
  intro d t
  unfold NatTrie.evalSum
  have hfn : (fun (acc : Int) (x : Nat × Nat) => acc + Int.ofNat x.2 * (0 : Int)) = (fun acc _ => acc) := by
    funext acc _; simp
  have hgen : ∀ (xs : List (Nat × Nat)) (init : Int),
      xs.foldl (fun acc _ => acc) init = init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons _ _ ih => intro init; exact ih init
  change (NatTrie.toListAux d 0 1 t).foldl (fun acc x => acc + Int.ofNat x.2 * (0 : Int)) 0 = 0
  rw [hfn]
  exact hgen _ 0

theorem PairTrie.evalSum_zero :
    ∀ (dfz d : Nat) (pt : PairTrie), PairTrie.evalSum dfz d pt (fun _ _ => 0) = 0 := by
  intro dfz d pt
  unfold PairTrie.evalSum
  have hgen : ∀ (gs : List (Nat × List (Nat × Nat))) (init : Int),
      gs.foldl (fun acc (fy, row) =>
        row.foldl (fun a (fz, c) => a + Int.ofNat c * (0 : Int)) acc) init = init := by
    intro gs
    induction gs with
    | nil => intro init; rfl
    | cons hd _ ih =>
      intro init
      rcases hd with ⟨_, row⟩
      simp only [List.foldl_cons]
      have hrfn : (fun (a : Int) (x : Nat × Nat) => a + Int.ofNat x.2 * (0 : Int)) = (fun a _ => a) := by
        funext a _; simp
      have hr : ∀ (r : List (Nat × Nat)) (a0 : Int), r.foldl (fun a _ => a) a0 = a0 := by
        intro r
        induction r with
        | nil => intro a0; rfl
        | cons _ _ ihr => intro a0; exact ihr a0
      have hrow0 : row.foldl (fun a (fz, c) => a + Int.ofNat c * (0 : Int)) init = init := by
        change row.foldl (fun a x => a + Int.ofNat x.2 * (0 : Int)) init = init
        rw [hrfn]
        exact hr row init
      rw [hrow0]
      exact ih init
  exact hgen _ 0

theorem NatTrie.evalSum_node (d : Nat) (l r : NatTrie) (f : Nat → Int) :
    NatTrie.evalSum (d + 1) (.node l r) f =
      NatTrie.evalSum d l (fun z => f (0 + 2 * z)) +
      NatTrie.evalSum d r (fun z => f (1 + 2 * z)) := by
  simp only [NatTrie.evalSum, NatTrie.toListAux, List.foldl_append]
  rw [foldl_evalRow_shift (NatTrie.toListAux d 1 2 r) _ _ (fun a x => by simp)]
  have h12 : (1 : Nat) * 2 = 2 := rfl
  rw [h12, NatTrie.toListAux_shift d 0 2 l f, NatTrie.toListAux_shift d 1 2 r f]

theorem PairTrie.evalSum_node (dfz d : Nat) (l r : PairTrie) (f : Nat → Nat → Int) :
    PairTrie.evalSum dfz (d + 1) (.node l r) f =
      PairTrie.evalSum dfz d l (fun z w => f (0 + 2 * z) w) +
      PairTrie.evalSum dfz d r (fun z w => f (1 + 2 * z) w) := by
  simp only [PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_append]
  rw [foldl_evalRow_shift (PairTrie.toGroupedAux dfz d 1 2 r) _ _
    (fun a (_, row) => foldl_evalRow_shift row _ a (fun _ _ => by simp))]
  have h12 : (1 : Nat) * 2 = 2 := rfl
  rw [h12, PairTrie.toGroupedAux_shift dfz d 0 2 l f, PairTrie.toGroupedAux_shift dfz d 1 2 r f]

theorem NatTrie.add_wf (w : Nat) :
    ∀ (d : Nat) (t : NatTrie) (idx : Nat), WellFormedNatTrie d t → WellFormedNatTrie d (NatTrie.add w d t idx)
  | 0, .empty, _ => fun _ => trivial
  | 0, .leaf _, _ => fun _ => trivial
  | 0, .node _ _, _ => fun _ => trivial
  | d + 1, .empty, idx => fun _ => by
    simp only [NatTrie.add]
    split
    · exact ⟨NatTrie.add_wf w d .empty (idx >>> 1) (wf_nat_empty d), wf_nat_empty d⟩
    · exact ⟨wf_nat_empty d, NatTrie.add_wf w d .empty (idx >>> 1) (wf_nat_empty d)⟩
  | _ + 1, .leaf _, _ => fun h => False.elim h
  | d + 1, .node lo hi, idx => fun ⟨hlo, hhi⟩ => by
    simp only [NatTrie.add]
    split
    · exact ⟨NatTrie.add_wf w d lo (idx >>> 1) hlo, hhi⟩
    · exact ⟨hlo, NatTrie.add_wf w d hi (idx >>> 1) hhi⟩

theorem NatTrie.add_evalSum (w : Nat) :
    ∀ (d : Nat) (t : NatTrie) (idx : Nat) (f : Nat → Int),
      WellFormedNatTrie d t → idx < 2 ^ d →
      NatTrie.evalSum d (NatTrie.add w d t idx) f = NatTrie.evalSum d t f + Int.ofNat w * f idx
  | 0, .empty, idx, f, _, hlt => by
    have : idx = 0 := by omega
    subst this; simp [NatTrie.add, NatTrie.evalSum, NatTrie.toListAux]
  | 0, .leaf c, idx, f, _, hlt => by
    have : idx = 0 := by omega
    subst this
    simp only [NatTrie.add, NatTrie.evalSum, NatTrie.toListAux, List.foldl_cons, List.foldl_nil, Int.zero_add]
    rw [int_ofNat_add, Int.add_mul]
  | 0, .node _ _, _, _, hwf, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, hwf, _ => False.elim hwf
  | d + 1, .empty, idx, f, _, hlt => by
    have hsplit : idx = (idx &&& 1) + 2 * (idx >>> 1) := by
      have h1 : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
      have h2 : idx >>> 1 = idx / 2 := Nat.shiftRight_eq_div_pow idx 1
      rw [h1, h2]; have hdm := Nat.div_add_mod idx 2; omega
    have hidx' : idx >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt)
    simp only [NatTrie.add]
    by_cases hbit : (idx &&& 1) == 0
    · have hb0 : (idx &&& 1) = 0 := of_decide_eq_true (by simpa using hbit)
      simp only [hbit, ↓reduceIte]
      rw [NatTrie.evalSum_node]
      have ih := NatTrie.add_evalSum w d .empty (idx >>> 1) (fun z => f (0 + 2 * z)) (wf_nat_empty d) hidx'
      have he : NatTrie.evalSum d .empty (fun z => f (0 + 2 * z)) = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
      have he2 : NatTrie.evalSum d .empty (fun z => f (1 + 2 * z)) = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
      have he0 : NatTrie.evalSum (d + 1) .empty f = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
      rw [he] at ih; rw [ih, he2, he0]
      have heq : 0 + 2 * (idx >>> 1) = idx := by omega
      simp [heq]
    · have hbf : ((idx &&& 1) == 0) = false := Bool.eq_false_iff.mpr hbit
      have h1 : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
      have hne0 : idx &&& 1 ≠ 0 := fun h => hbit (by simp [h])
      have hb1 : idx &&& 1 = 1 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [NatTrie.evalSum_node]
      have ih := NatTrie.add_evalSum w d .empty (idx >>> 1) (fun z => f (1 + 2 * z)) (wf_nat_empty d) hidx'
      have he : NatTrie.evalSum d .empty (fun z => f (1 + 2 * z)) = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
      have he2 : NatTrie.evalSum d .empty (fun z => f (0 + 2 * z)) = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
      have he0 : NatTrie.evalSum (d + 1) .empty f = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
      rw [he] at ih; rw [ih, he2, he0]
      have heq : 1 + 2 * (idx >>> 1) = idx := by omega
      simp [heq]
  | d + 1, .node lo hi, idx, f, hwf, hlt => by
    rcases hwf with ⟨hlo, hhi⟩
    have hsplit : idx = (idx &&& 1) + 2 * (idx >>> 1) := by
      have h1 : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
      have h2 : idx >>> 1 = idx / 2 := Nat.shiftRight_eq_div_pow idx 1
      rw [h1, h2]; have hdm := Nat.div_add_mod idx 2; omega
    have hidx' : idx >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt)
    simp only [NatTrie.add]
    by_cases hbit : (idx &&& 1) == 0
    · have hb0 : (idx &&& 1) = 0 := of_decide_eq_true (by simpa using hbit)
      simp only [hbit, ↓reduceIte]
      rw [NatTrie.evalSum_node, NatTrie.evalSum_node]
      rw [NatTrie.add_evalSum w d lo (idx >>> 1) (fun z => f (0 + 2 * z)) hlo hidx']
      have heq : 0 + 2 * (idx >>> 1) = idx := by omega
      rw [heq]; omega
    · have hbf : ((idx &&& 1) == 0) = false := Bool.eq_false_iff.mpr hbit
      have h1 : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
      have hne0 : idx &&& 1 ≠ 0 := fun h => hbit (by simp [h])
      have hb1 : idx &&& 1 = 1 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [NatTrie.evalSum_node, NatTrie.evalSum_node]
      rw [NatTrie.add_evalSum w d hi (idx >>> 1) (fun z => f (1 + 2 * z)) hhi hidx']
      have heq : 1 + 2 * (idx >>> 1) = idx := by omega
      rw [heq]; omega

theorem PairTrie.add_wf (dfz w : Nat) :
    ∀ (d : Nat) (pt : PairTrie) (fy fz : Nat),
      WellFormedPairTrie dfz d pt → WellFormedPairTrie dfz d (PairTrie.add dfz w d pt fy fz)
  | 0, .empty, _, fz => fun _ => NatTrie.add_wf w dfz .empty fz (wf_nat_empty dfz)
  | 0, .leaf t, _, fz => fun h => NatTrie.add_wf w dfz t fz h
  | 0, .node _ _, _, fz => fun _ => NatTrie.add_wf w dfz .empty fz (wf_nat_empty dfz)
  | d + 1, .empty, fy, fz => fun _ => by
    simp only [PairTrie.add]
    split
    · exact ⟨PairTrie.add_wf dfz w d .empty (fy >>> 1) fz (wf_pair_empty dfz d), wf_pair_empty dfz d⟩
    · exact ⟨wf_pair_empty dfz d, PairTrie.add_wf dfz w d .empty (fy >>> 1) fz (wf_pair_empty dfz d)⟩
  | _ + 1, .leaf _, _, _ => fun h => False.elim h
  | d + 1, .node lo hi, fy, fz => fun ⟨hlo, hhi⟩ => by
    simp only [PairTrie.add]
    split
    · exact ⟨PairTrie.add_wf dfz w d lo (fy >>> 1) fz hlo, hhi⟩
    · exact ⟨hlo, PairTrie.add_wf dfz w d hi (fy >>> 1) fz hhi⟩

theorem PairTrie.add_evalSum (dfz w : Nat) :
    ∀ (d : Nat) (pt : PairTrie) (fy fz : Nat) (f : Nat → Nat → Int),
      WellFormedPairTrie dfz d pt → fy < 2 ^ d → fz < 2 ^ dfz →
      PairTrie.evalSum dfz d (PairTrie.add dfz w d pt fy fz) f =
        PairTrie.evalSum dfz d pt f + Int.ofNat w * f fy fz
  | 0, .empty, fy, fz, f, _, hfy, hfz => by
    have : fy = 0 := by omega
    subst this
    simp only [PairTrie.add, PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil]
    have h := NatTrie.add_evalSum w dfz .empty fz (f 0) (wf_nat_empty dfz) hfz
    simpa [NatTrie.evalSum, NatTrie.toListAux] using h
  | 0, .leaf t, fy, fz, f, hwf, hfy, hfz => by
    have : fy = 0 := by omega
    subst this
    simp only [PairTrie.add, PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil]
    exact NatTrie.add_evalSum w dfz t fz (f 0) hwf hfz
  | 0, .node _ _, _, _, _, hwf, _, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, _, hwf, _, _ => False.elim hwf
  | d + 1, .empty, fy, fz, f, _, hfy, hfz => by
    have hsplit : fy = (fy &&& 1) + 2 * (fy >>> 1) := by
      have h1 : fy &&& 1 = fy % 2 := Nat.and_one_is_mod fy
      have h2 : fy >>> 1 = fy / 2 := Nat.shiftRight_eq_div_pow fy 1
      rw [h1, h2]; have hdm := Nat.div_add_mod fy 2; omega
    have hfy' : fy >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hfy; exact hfy)
    simp only [PairTrie.add]
    by_cases hbit : (fy &&& 1) == 0
    · have hb0 : (fy &&& 1) = 0 := of_decide_eq_true (by simpa using hbit)
      simp only [hbit, ↓reduceIte]
      rw [PairTrie.evalSum_node]
      have ih := PairTrie.add_evalSum dfz w d .empty (fy >>> 1) fz (fun z u => f (0 + 2 * z) u)
        (wf_pair_empty dfz d) hfy' hfz
      have he : PairTrie.evalSum dfz d .empty (fun z u => f (0 + 2 * z) u) = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
      have he2 : PairTrie.evalSum dfz d .empty (fun z u => f (1 + 2 * z) u) = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
      have he0 : PairTrie.evalSum dfz (d + 1) .empty f = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
      rw [he] at ih; rw [ih, he2, he0]
      have heq : 0 + 2 * (fy >>> 1) = fy := by omega
      simp [heq]
    · have hbf : ((fy &&& 1) == 0) = false := Bool.eq_false_iff.mpr hbit
      have h1 : fy &&& 1 = fy % 2 := Nat.and_one_is_mod fy
      have hne0 : fy &&& 1 ≠ 0 := fun h => hbit (by simp [h])
      have hb1 : fy &&& 1 = 1 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [PairTrie.evalSum_node]
      have ih := PairTrie.add_evalSum dfz w d .empty (fy >>> 1) fz (fun z u => f (1 + 2 * z) u)
        (wf_pair_empty dfz d) hfy' hfz
      have he : PairTrie.evalSum dfz d .empty (fun z u => f (1 + 2 * z) u) = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
      have he2 : PairTrie.evalSum dfz d .empty (fun z u => f (0 + 2 * z) u) = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
      have he0 : PairTrie.evalSum dfz (d + 1) .empty f = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
      rw [he] at ih; rw [ih, he2, he0]
      have heq : 1 + 2 * (fy >>> 1) = fy := by omega
      simp [heq]
  | d + 1, .node lo hi, fy, fz, f, hwf, hfy, hfz => by
    rcases hwf with ⟨hlo, hhi⟩
    have hsplit : fy = (fy &&& 1) + 2 * (fy >>> 1) := by
      have h1 : fy &&& 1 = fy % 2 := Nat.and_one_is_mod fy
      have h2 : fy >>> 1 = fy / 2 := Nat.shiftRight_eq_div_pow fy 1
      rw [h1, h2]; have hdm := Nat.div_add_mod fy 2; omega
    have hfy' : fy >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hfy; exact hfy)
    simp only [PairTrie.add]
    by_cases hbit : (fy &&& 1) == 0
    · have hb0 : (fy &&& 1) = 0 := of_decide_eq_true (by simpa using hbit)
      simp only [hbit, ↓reduceIte]
      rw [PairTrie.evalSum_node, PairTrie.evalSum_node]
      rw [PairTrie.add_evalSum dfz w d lo (fy >>> 1) fz (fun z u => f (0 + 2 * z) u) hlo hfy' hfz]
      have heq : 0 + 2 * (fy >>> 1) = fy := by omega
      rw [heq]; omega
    · have hbf : ((fy &&& 1) == 0) = false := Bool.eq_false_iff.mpr hbit
      have h1 : fy &&& 1 = fy % 2 := Nat.and_one_is_mod fy
      have hne0 : fy &&& 1 ≠ 0 := fun h => hbit (by simp [h])
      have hb1 : fy &&& 1 = 1 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [PairTrie.evalSum_node, PairTrie.evalSum_node]
      rw [PairTrie.add_evalSum dfz w d hi (fy >>> 1) fz (fun z u => f (1 + 2 * z) u) hhi hfy' hfz]
      have heq : 1 + 2 * (fy >>> 1) = fy := by omega
      rw [heq]; omega

theorem PairTrie.incSym_wf (dfz d : Nat) (pt : PairTrie) (fy fz : Nat)
    (hwf : WellFormedPairTrie dfz d pt) :
    WellFormedPairTrie dfz d (PairTrie.incSym dfz d pt fy fz) := by
  unfold PairTrie.incSym
  split
  · exact PairTrie.inc_wf dfz d pt fy fz hwf
  · exact PairTrie.inc_wf dfz d pt fz fy hwf

theorem PairTrie.addSym_wf (dfz w d : Nat) (pt : PairTrie) (fy fz : Nat)
    (hwf : WellFormedPairTrie dfz d pt) :
    WellFormedPairTrie dfz d (PairTrie.addSym dfz w d pt fy fz) := by
  unfold PairTrie.addSym
  split
  · exact PairTrie.add_wf dfz w d pt fy fz hwf
  · exact PairTrie.add_wf dfz w d pt fz fy hwf

theorem NatTrie.merge_wf :
    ∀ (d : Nat) (t1 t2 : NatTrie),
      WellFormedNatTrie d t1 → WellFormedNatTrie d t2 →
      WellFormedNatTrie d (NatTrie.merge t1 t2)
  | 0, .empty, _t2, _, h2 => h2
  | 0, .leaf _, .empty, _, _ => trivial
  | 0, .leaf _, .leaf _, _, _ => trivial
  | 0, .leaf _, .node _ _, _, h2 => False.elim h2
  | 0, .node _ _, _, h1, _ => False.elim h1
  | _d + 1, .empty, _t2, _, h2 => h2
  | _ + 1, .leaf _, _, h1, _ => False.elim h1
  | _d + 1, .node _l1 _r1, .empty, h1, _ => h1
  | _ + 1, .node _ _, .leaf _, _, h2 => False.elim h2
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
    ⟨NatTrie.merge_wf d l1 l2 hl1 hl2, NatTrie.merge_wf d r1 r2 hr1 hr2⟩

theorem NatTrie.merge_evalSum :
    ∀ (d : Nat) (t1 t2 : NatTrie) (f : Nat → Int),
      WellFormedNatTrie d t1 → WellFormedNatTrie d t2 →
      NatTrie.evalSum d (NatTrie.merge t1 t2) f =
        NatTrie.evalSum d t1 f + NatTrie.evalSum d t2 f
  | 0, .empty, t2, f, _, _ => by
    have he : NatTrie.evalSum 0 .empty f = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
    simp [NatTrie.merge, he]
  | 0, .leaf a, .empty, f, _, _ => by
    have he : NatTrie.evalSum 0 .empty f = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
    simp [NatTrie.merge, he]
  | 0, .leaf a, .leaf b, f, _, _ => by
    simp only [NatTrie.merge, NatTrie.evalSum, NatTrie.toListAux, List.foldl_cons, List.foldl_nil, Int.zero_add]
    rw [int_ofNat_add, Int.add_mul]
  | 0, .leaf _, .node _ _, _, _, h2 => False.elim h2
  | 0, .node _ _, _, _, h1, _ => False.elim h1
  | d + 1, .empty, t2, f, _, _ => by
    have he : NatTrie.evalSum (d + 1) .empty f = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
    simp [NatTrie.merge, he]
  | _ + 1, .leaf _, _, _, h1, _ => False.elim h1
  | d + 1, .node l1 r1, .empty, f, _, _ => by
    have he : NatTrie.evalSum (d + 1) .empty f = 0 := by simp [NatTrie.evalSum, NatTrie.toListAux]
    simp [NatTrie.merge, he]
  | _ + 1, .node _ _, .leaf _, _, _, h2 => False.elim h2
  | d + 1, .node l1 r1, .node l2 r2, f, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [NatTrie.merge]
    rw [NatTrie.evalSum_node, NatTrie.evalSum_node, NatTrie.evalSum_node]
    rw [NatTrie.merge_evalSum d l1 l2 _ hl1 hl2, NatTrie.merge_evalSum d r1 r2 _ hr1 hr2]
    omega

theorem PairTrie.merge_wf (dfz : Nat) :
    ∀ (d : Nat) (p1 p2 : PairTrie),
      WellFormedPairTrie dfz d p1 → WellFormedPairTrie dfz d p2 →
      WellFormedPairTrie dfz d (PairTrie.merge p1 p2)
  | 0, .empty, _p2, _, h2 => h2
  | 0, .leaf _, .empty, h1, _ => h1
  | 0, .leaf a, .leaf b, h1, h2 => NatTrie.merge_wf dfz a b h1 h2
  | 0, .leaf _, .node _ _, _, h2 => False.elim h2
  | 0, .node _ _, _, h1, _ => False.elim h1
  | _d + 1, .empty, _p2, _, h2 => h2
  | _ + 1, .leaf _, _, h1, _ => False.elim h1
  | _d + 1, .node _l1 _r1, .empty, h1, _ => h1
  | _ + 1, .node _ _, .leaf _, _, h2 => False.elim h2
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
    ⟨PairTrie.merge_wf dfz d l1 l2 hl1 hl2, PairTrie.merge_wf dfz d r1 r2 hr1 hr2⟩

theorem PairTrie.merge_evalSum (dfz : Nat) :
    ∀ (d : Nat) (p1 p2 : PairTrie) (f : Nat → Nat → Int),
      WellFormedPairTrie dfz d p1 → WellFormedPairTrie dfz d p2 →
      PairTrie.evalSum dfz d (PairTrie.merge p1 p2) f =
        PairTrie.evalSum dfz d p1 f + PairTrie.evalSum dfz d p2 f
  | 0, .empty, p2, f, _, _ => by
    have he : PairTrie.evalSum dfz 0 .empty f = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
    simp [PairTrie.merge, he]
  | 0, .leaf a, .empty, f, _, _ => by
    have he : PairTrie.evalSum dfz 0 .empty f = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
    simp [PairTrie.merge, he]
  | 0, .leaf a, .leaf b, f, h1, h2 => by
    simp only [PairTrie.merge, PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil]
    exact NatTrie.merge_evalSum dfz a b (f 0) h1 h2
  | 0, .leaf _, .node _ _, _, _, h2 => False.elim h2
  | 0, .node _ _, _, _, h1, _ => False.elim h1
  | d + 1, .empty, p2, f, _, _ => by
    have he : PairTrie.evalSum dfz (d + 1) .empty f = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
    simp [PairTrie.merge, he]
  | _ + 1, .leaf _, _, _, h1, _ => False.elim h1
  | d + 1, .node l1 r1, .empty, f, _, _ => by
    have he : PairTrie.evalSum dfz (d + 1) .empty f = 0 := by simp [PairTrie.evalSum, PairTrie.toGroupedAux]
    simp [PairTrie.merge, he]
  | _ + 1, .node _ _, .leaf _, _, _, h2 => False.elim h2
  | d + 1, .node l1 r1, .node l2 r2, f, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [PairTrie.merge]
    rw [PairTrie.evalSum_node, PairTrie.evalSum_node, PairTrie.evalSum_node]
    rw [PairTrie.merge_evalSum dfz d l1 l2 _ hl1 hl2, PairTrie.merge_evalSum dfz d r1 r2 _ hr1 hr2]
    omega

abbrev QMat := TrieMap (TrieMap Int)

def QMat.getRaw (q : QMat) (fy fz : Nat) : Int :=
  (((q.get? fy).getD .empty).get? fz).getD 0

def WellFormedIntTrie : Nat → TrieMap Int → Prop
  | 0, .empty => True
  | _ + 1, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node lo hi => WellFormedIntTrie d lo ∧ WellFormedIntTrie d hi

def WellFormedQMat (dfz : Nat) : Nat → QMat → Prop
  | 0, .empty => True
  | _ + 1, .empty => True
  | 0, .leaf t => WellFormedIntTrie dfz t
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node lo hi => WellFormedQMat dfz d lo ∧ WellFormedQMat dfz d hi

def NatTrie.evalQ : NatTrie → TrieMap Int → Int
  | .empty, _ => 0
  | _, .empty => 0
  | .leaf c, .leaf q => Int.ofNat c * q
  | .node l1 r1, .node l2 r2 => l1.evalQ l2 + r1.evalQ r2
  | _, _ => 0

def PairTrie.evalQ : PairTrie → QMat → Int
  | .empty, _ => 0
  | _, .empty => 0
  | .leaf t, .leaf qt => NatTrie.evalQ t qt
  | .node l1 r1, .node l2 r2 => l1.evalQ l2 + r1.evalQ r2
  | _, _ => 0

theorem TrieMap.get?_node_even {α : Type} (lo hi : TrieMap α) (z : Nat) :
    (TrieMap.node lo hi).get? (0 + 2 * z) = lo.get? z := by
  have hm : (0 + 2 * z) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; simp
  have hs : (0 + 2 * z) >>> 1 = z := by rw [Nat.shiftRight_eq_div_pow]; simp
  change (if ((0 + 2 * z) &&& 1) == 0 then lo.get? ((0 + 2 * z) >>> 1) else hi.get? ((0 + 2 * z) >>> 1)) = lo.get? z
  rw [hm, hs]; rfl

theorem TrieMap.get?_node_odd {α : Type} (lo hi : TrieMap α) (z : Nat) :
    (TrieMap.node lo hi).get? (1 + 2 * z) = hi.get? z := by
  have hm : (1 + 2 * z) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
  have hs : (1 + 2 * z) >>> 1 = z := by rw [Nat.shiftRight_eq_div_pow]; omega
  change (if ((1 + 2 * z) &&& 1) == 0 then lo.get? ((1 + 2 * z) >>> 1) else hi.get? ((1 + 2 * z) >>> 1)) = hi.get? z
  rw [hm, hs]; rfl

theorem NatTrie.evalQ_eq :
    ∀ (d : Nat) (t : NatTrie) (qt : TrieMap Int),
      WellFormedNatTrie d t → WellFormedIntTrie d qt →
      NatTrie.evalQ t qt = NatTrie.evalSum d t (fun fz => (qt.get? fz).getD 0)
  | 0, .empty, _, _, _ => rfl
  | 0, .leaf _, .empty, _, _ => by
    simp [NatTrie.evalQ, NatTrie.evalSum, NatTrie.toListAux, TrieMap.get?]
  | 0, .leaf _, .leaf _, _, _ => by
    simp [NatTrie.evalQ, NatTrie.evalSum, NatTrie.toListAux, TrieMap.get?]
  | 0, .leaf _, .node _ _, _, hq => False.elim hq
  | 0, .node _ _, _, ht, _ => False.elim ht
  | d + 1, .empty, _, _, _ => rfl
  | _ + 1, .leaf _, _, ht, _ => False.elim ht
  | d + 1, .node l1 r1, .empty, _, _ => by
    have hg : ∀ fz : Nat, ((TrieMap.empty : TrieMap Int).get? fz).getD 0 = 0 := fun _ => rfl
    simp only [NatTrie.evalQ, hg]
    exact (NatTrie.evalSum_zero (d + 1) (.node l1 r1)).symm
  | _ + 1, .node _ _, .leaf _, _, hq => False.elim hq
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [NatTrie.evalQ]
    rw [NatTrie.evalSum_node]
    have hlo := NatTrie.evalQ_eq d l1 l2 hl1 hl2
    have hhi := NatTrie.evalQ_eq d r1 r2 hr1 hr2
    have hev : (fun z => ((TrieMap.node l2 r2).get? (0 + 2 * z)).getD 0) = (fun z => (l2.get? z).getD 0) := by
      funext z; rw [TrieMap.get?_node_even]
    have hod : (fun z => ((TrieMap.node l2 r2).get? (1 + 2 * z)).getD 0) = (fun z => (r2.get? z).getD 0) := by
      funext z; rw [TrieMap.get?_node_odd]
    rw [hev, hod, hlo, hhi]

theorem PairTrie.evalQ_eq (dfz : Nat) :
    ∀ (d : Nat) (pt : PairTrie) (q : QMat),
      WellFormedPairTrie dfz d pt → WellFormedQMat dfz d q →
      PairTrie.evalQ pt q = PairTrie.evalSum dfz d pt (fun fy fz => QMat.getRaw q fy fz)
  | 0, .empty, _, _, _ => rfl
  | 0, .leaf t, .empty, _, _ => by
    have hg : ∀ fz : Nat, QMat.getRaw .empty 0 fz = 0 := fun _ => rfl
    simp only [PairTrie.evalQ, PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil, hg]
    exact (NatTrie.evalSum_zero dfz t).symm
  | 0, .leaf t, .leaf qt, ht, hq => by
    simp only [PairTrie.evalQ, PairTrie.evalSum, PairTrie.toGroupedAux, List.foldl_cons, List.foldl_nil]
    have h := NatTrie.evalQ_eq dfz t qt ht hq
    simpa [NatTrie.evalSum, QMat.getRaw, TrieMap.get?] using h
  | 0, .leaf _, .node _ _, _, hq => False.elim hq
  | 0, .node _ _, _, hp, _ => False.elim hp
  | d + 1, .empty, _, _, _ => rfl
  | _ + 1, .leaf _, _, hp, _ => False.elim hp
  | d + 1, .node l1 r1, .empty, _, _ => by
    have hg : ∀ fy fz : Nat, QMat.getRaw .empty fy fz = 0 := fun _ _ => rfl
    simp only [PairTrie.evalQ, hg]
    exact (PairTrie.evalSum_zero dfz (d + 1) (.node l1 r1)).symm
  | _ + 1, .node _ _, .leaf _, _, hq => False.elim hq
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [PairTrie.evalQ]
    rw [PairTrie.evalSum_node]
    have hlo := PairTrie.evalQ_eq dfz d l1 l2 hl1 hl2
    have hhi := PairTrie.evalQ_eq dfz d r1 r2 hr1 hr2
    have hev : (fun z w => QMat.getRaw (.node l2 r2) (0 + 2 * z) w) = (fun z w => QMat.getRaw l2 z w) := by
      funext z w; unfold QMat.getRaw; rw [TrieMap.get?_node_even]
    have hod : (fun z w => QMat.getRaw (.node l2 r2) (1 + 2 * z) w) = (fun z w => QMat.getRaw r2 z w) := by
      funext z w; unfold QMat.getRaw; rw [TrieMap.get?_node_odd]
    rw [hev, hod, hlo, hhi]

def rowToIntTrie : Nat → TrieMap Int → List Int → TrieMap Int
  | _, t, [] => t
  | fz, t, q :: qs => rowToIntTrie (fz + 1) (TrieMap.set 8 t fz q) qs

def QMat.ofUpperRowsAux (fy : Nat) (q : QMat) : List (List Int) → QMat
  | [] => q
  | row :: rows =>
    let rt := rowToIntTrie fy .empty row
    QMat.ofUpperRowsAux (fy + 1) (TrieMap.set 8 q fy rt) rows

def QMat.ofUpperRows (rows : List (List Int)) : QMat :=
  QMat.ofUpperRowsAux 0 .empty rows

theorem wf_int_empty : ∀ d : Nat, WellFormedIntTrie d .empty
  | 0 => trivial
  | _ + 1 => trivial

theorem wf_qmat_empty (dfz : Nat) : ∀ d : Nat, WellFormedQMat dfz d .empty
  | 0 => trivial
  | _ + 1 => trivial

theorem TrieMap.set_wf_int :
    ∀ (d : Nat) (t : TrieMap Int) (idx : Nat) (v : Int),
      WellFormedIntTrie d t → WellFormedIntTrie d (TrieMap.set d t idx v)
  | 0, _, _, _, _ => trivial
  | d + 1, .empty, idx, v, _ => by
    simp only [TrieMap.set]
    split
    · exact ⟨TrieMap.set_wf_int d .empty (idx >>> 1) v (wf_int_empty d), wf_int_empty d⟩
    · exact ⟨wf_int_empty d, TrieMap.set_wf_int d .empty (idx >>> 1) v (wf_int_empty d)⟩
  | d + 1, .leaf _, _, _, h => False.elim h
  | d + 1, .node lo hi, idx, v, ⟨hlo, hhi⟩ => by
    simp only [TrieMap.set]
    split
    · exact ⟨TrieMap.set_wf_int d lo (idx >>> 1) v hlo, hhi⟩
    · exact ⟨hlo, TrieMap.set_wf_int d hi (idx >>> 1) v hhi⟩

theorem TrieMap.set_wf_qmat (dfz : Nat) :
    ∀ (d : Nat) (q : QMat) (idx : Nat) (v : TrieMap Int),
      WellFormedQMat dfz d q → WellFormedIntTrie dfz v →
      WellFormedQMat dfz d (TrieMap.set d q idx v)
  | 0, _, _, _, _, hv => hv
  | d + 1, .empty, idx, v, _, hv => by
    simp only [TrieMap.set]
    split
    · exact ⟨TrieMap.set_wf_qmat dfz d .empty (idx >>> 1) v (wf_qmat_empty dfz d) hv, wf_qmat_empty dfz d⟩
    · exact ⟨wf_qmat_empty dfz d, TrieMap.set_wf_qmat dfz d .empty (idx >>> 1) v (wf_qmat_empty dfz d) hv⟩
  | d + 1, .leaf _, _, _, hq, _ => False.elim hq
  | d + 1, .node lo hi, idx, v, ⟨hlo, hhi⟩, hv => by
    simp only [TrieMap.set]
    split
    · exact ⟨TrieMap.set_wf_qmat dfz d lo (idx >>> 1) v hlo hv, hhi⟩
    · exact ⟨hlo, TrieMap.set_wf_qmat dfz d hi (idx >>> 1) v hhi hv⟩

theorem rowToIntTrie_wf (fz : Nat) (t : TrieMap Int) (row : List Int)
    (ht : WellFormedIntTrie 8 t) :
    WellFormedIntTrie 8 (rowToIntTrie fz t row) := by
  induction row generalizing fz t with
  | nil => exact ht
  | cons q qs ih =>
    simp only [rowToIntTrie]
    exact ih (fz + 1) _ (TrieMap.set_wf_int 8 t fz q ht)

theorem QMat.ofUpperRowsAux_wf (fy : Nat) (q : QMat) (rows : List (List Int))
    (hq : WellFormedQMat 8 8 q) :
    WellFormedQMat 8 8 (QMat.ofUpperRowsAux fy q rows) := by
  induction rows generalizing fy q with
  | nil => exact hq
  | cons r rs ih =>
    simp only [QMat.ofUpperRowsAux]
    exact ih (fy + 1) _ (TrieMap.set_wf_qmat 8 8 q fy _ hq (rowToIntTrie_wf fy .empty r trivial))

theorem QMat.ofUpperRows_wf (rows : List (List Int)) :
    WellFormedQMat 8 8 (QMat.ofUpperRows rows) :=
  QMat.ofUpperRowsAux_wf 0 .empty rows trivial

theorem TrieMap.get?_set_eq {α : Type} :
    ∀ (d : Nat) (t : TrieMap α) (idx : Nat) (v : α),
      (TrieMap.set d t idx v).get? idx = some v
  | 0, _, _, _ => rfl
  | d + 1, .empty, idx, v => by
    simp only [TrieMap.set]
    by_cases hbit : (idx &&& 1) == 0
    · simp only [hbit, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_set_eq d .empty (idx >>> 1) v
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_set_eq d .empty (idx >>> 1) v
  | d + 1, .leaf _, idx, v => by
    simp only [TrieMap.set]
    by_cases hbit : (idx &&& 1) == 0
    · simp only [hbit, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_set_eq d .empty (idx >>> 1) v
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_set_eq d .empty (idx >>> 1) v
  | d + 1, .node lo hi, idx, v => by
    simp only [TrieMap.set]
    by_cases hbit : (idx &&& 1) == 0
    · simp only [hbit, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_set_eq d lo (idx >>> 1) v
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_set_eq d hi (idx >>> 1) v

def TrieMap.NoLeafGt0 {α : Type} : Nat → TrieMap α → Prop
  | 0, _ => True
  | _ + 1, .empty => True
  | _ + 1, .leaf _ => False
  | d + 1, .node lo hi => TrieMap.NoLeafGt0 d lo ∧ TrieMap.NoLeafGt0 d hi

theorem TrieMap.noLeafGt0_empty {α : Type} : ∀ d : Nat, TrieMap.NoLeafGt0 d (.empty : TrieMap α)
  | 0 => trivial
  | _ + 1 => trivial

theorem TrieMap.set_noLeafGt0 {α : Type} :
    ∀ (d : Nat) (t : TrieMap α) (idx : Nat) (v : α),
      TrieMap.NoLeafGt0 d t → TrieMap.NoLeafGt0 d (TrieMap.set d t idx v)
  | 0, _, _, _, _ => trivial
  | d + 1, .empty, idx, v, _ => by
    simp only [TrieMap.set]
    split
    · exact ⟨TrieMap.set_noLeafGt0 d .empty (idx >>> 1) v (TrieMap.noLeafGt0_empty d), TrieMap.noLeafGt0_empty d⟩
    · exact ⟨TrieMap.noLeafGt0_empty d, TrieMap.set_noLeafGt0 d .empty (idx >>> 1) v (TrieMap.noLeafGt0_empty d)⟩
  | _ + 1, .leaf _, _, _, h => False.elim h
  | d + 1, .node lo hi, idx, v, ⟨hlo, hhi⟩ => by
    simp only [TrieMap.set]
    split
    · exact ⟨TrieMap.set_noLeafGt0 d lo (idx >>> 1) v hlo, hhi⟩
    · exact ⟨hlo, TrieMap.set_noLeafGt0 d hi (idx >>> 1) v hhi⟩

theorem TrieMap.get?_set_ne {α : Type} :
    ∀ (d : Nat) (t : TrieMap α) (idx1 idx2 : Nat) (v : α),
      TrieMap.NoLeafGt0 d t → idx1 < 2 ^ d → idx2 < 2 ^ d → idx1 ≠ idx2 →
      (TrieMap.set d t idx1 v).get? idx2 = t.get? idx2
  | 0, _, idx1, idx2, _, _, h1, h2, hne => by omega
  | d + 1, .empty, idx1, idx2, v, _, h1, h2, hne => by
    have h1' : idx1 >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h1; exact h1)
    have h2' : idx2 >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h2; exact h2)
    simp only [TrieMap.set]
    by_cases hb1 : (idx1 &&& 1) == 0 <;> by_cases hb2 : (idx2 &&& 1) == 0
    · simp only [hb1, hb2, ↓reduceIte, TrieMap.get?]
      have he1 : idx1 % 2 = 0 := by simpa [Nat.and_one_is_mod] using hb1
      have he2 : idx2 % 2 = 0 := by simpa [Nat.and_one_is_mod] using hb2
      have hne' : idx1 >>> 1 ≠ idx2 >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
      have hrec := TrieMap.get?_set_ne d .empty (idx1 >>> 1) (idx2 >>> 1) v (TrieMap.noLeafGt0_empty d) h1' h2' hne'
      simpa [TrieMap.get?] using hrec
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      have hn1 : idx1 % 2 ≠ 0 := by simpa [Nat.and_one_is_mod] using hb1
      have hn2 : idx2 % 2 ≠ 0 := by simpa [Nat.and_one_is_mod] using hb2
      have hne' : idx1 >>> 1 ≠ idx2 >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
      have hrec := TrieMap.get?_set_ne d .empty (idx1 >>> 1) (idx2 >>> 1) v (TrieMap.noLeafGt0_empty d) h1' h2' hne'
      simpa [TrieMap.get?] using hrec
  | _ + 1, .leaf _, _, _, _, hnl, _, _, _ => False.elim hnl
  | d + 1, .node lo hi, idx1, idx2, v, ⟨hlo, hhi⟩, h1, h2, hne => by
    have h1' : idx1 >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h1; exact h1)
    have h2' : idx2 >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h2; exact h2)
    simp only [TrieMap.set]
    by_cases hb1 : (idx1 &&& 1) == 0 <;> by_cases hb2 : (idx2 &&& 1) == 0
    · simp only [hb1, hb2, ↓reduceIte, TrieMap.get?]
      have he1 : idx1 % 2 = 0 := by simpa [Nat.and_one_is_mod] using hb1
      have he2 : idx2 % 2 = 0 := by simpa [Nat.and_one_is_mod] using hb2
      have hne' : idx1 >>> 1 ≠ idx2 >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
      exact TrieMap.get?_set_ne d lo (idx1 >>> 1) (idx2 >>> 1) v hlo h1' h2' hne'
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      have hn1 : idx1 % 2 ≠ 0 := by simpa [Nat.and_one_is_mod] using hb1
      have hn2 : idx2 % 2 ≠ 0 := by simpa [Nat.and_one_is_mod] using hb2
      have hne' : idx1 >>> 1 ≠ idx2 >>> 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
      exact TrieMap.get?_set_ne d hi (idx1 >>> 1) (idx2 >>> 1) v hhi h1' h2' hne'

theorem rowToIntTrie_noLeafGt0 (fz : Nat) (t : TrieMap Int) (row : List Int)
    (ht : TrieMap.NoLeafGt0 8 t) : TrieMap.NoLeafGt0 8 (rowToIntTrie fz t row) := by
  induction row generalizing fz t with
  | nil => exact ht
  | cons q qs ih =>
    simp only [rowToIntTrie]
    exact ih (fz + 1) _ (TrieMap.set_noLeafGt0 8 t fz q ht)

theorem rowToIntTrie_get_lt (fz0 : Nat) (t : TrieMap Int) (row : List Int)
    (ht : TrieMap.NoLeafGt0 8 t) (fz : Nat) (hfz0 : fz < fz0)
    (hb : fz0 + row.length ≤ 256) :
    (rowToIntTrie fz0 t row).get? fz = t.get? fz := by
  induction row generalizing fz0 t with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.length_cons] at hb
    simp only [rowToIntTrie]
    rw [ih (fz0 + 1) _ (TrieMap.set_noLeafGt0 8 t fz0 q ht) (by omega) (by omega)]
    exact TrieMap.get?_set_ne 8 t fz0 fz q ht (by omega) (by omega) (by omega)

theorem rowToIntTrie_get (fz0 : Nat) (t : TrieMap Int) (row : List Int)
    (ht : TrieMap.NoLeafGt0 8 t) (dc : Nat) (hdc : dc < row.length)
    (hb : fz0 + row.length ≤ 256) :
    (rowToIntTrie fz0 t row).get? (fz0 + dc) = some (nthDef 0 row dc) := by
  induction row generalizing fz0 t dc with
  | nil => simp at hdc
  | cons q qs ih =>
    simp only [List.length_cons] at hdc hb
    simp only [rowToIntTrie]
    cases dc with
    | zero =>
      simp only [Nat.add_zero]
      rw [rowToIntTrie_get_lt (fz0 + 1) _ qs (TrieMap.set_noLeafGt0 8 t fz0 q ht) fz0 (by omega) (by omega)]
      exact TrieMap.get?_set_eq 8 t fz0 q
    | succ dc' =>
      rw [show fz0 + (dc' + 1) = (fz0 + 1) + dc' by omega]
      exact ih (fz0 + 1) _ (TrieMap.set_noLeafGt0 8 t fz0 q ht) dc' (by omega) (by omega)

theorem QMat.ofUpperRowsAux_noLeafGt0 (fy : Nat) (q : QMat) (rows : List (List Int))
    (hq : TrieMap.NoLeafGt0 8 q) :
    TrieMap.NoLeafGt0 8 (QMat.ofUpperRowsAux fy q rows) := by
  induction rows generalizing fy q with
  | nil => exact hq
  | cons r rs ih =>
    simp only [QMat.ofUpperRowsAux]
    exact ih (fy + 1) _ (TrieMap.set_noLeafGt0 8 q fy _ hq)

theorem QMat.ofUpperRowsAux_get_lt (fy0 : Nat) (q : QMat) (rows : List (List Int))
    (hq : TrieMap.NoLeafGt0 8 q) (fy : Nat) (hfy0 : fy < fy0)
    (hb : fy0 + rows.length ≤ 256) :
    (QMat.ofUpperRowsAux fy0 q rows).get? fy = q.get? fy := by
  induction rows generalizing fy0 q with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at hb
    simp only [QMat.ofUpperRowsAux]
    rw [ih (fy0 + 1) _ (TrieMap.set_noLeafGt0 8 q fy0 _ hq) (by omega) (by omega)]
    exact TrieMap.get?_set_ne 8 q fy0 fy _ hq (by omega) (by omega) (by omega)

theorem QMat.ofUpperRows_getRaw (rows : List (List Int))
    (hb_rows : rows.length ≤ 256)
    (hrow_len : ∀ (fy : Nat), fy < rows.length → fy + (nthDef [] rows fy).length ≤ 256)
    (fy fz : Nat) (hfy : fy < rows.length) (hle : fy ≤ fz)
    (hfz : fz - fy < (nthDef [] rows fy).length) :
    QMat.getRaw (QMat.ofUpperRows rows) fy fz = nthDef 0 (nthDef [] rows fy) (fz - fy) := by
  unfold QMat.getRaw QMat.ofUpperRows
  have hgen : ∀ (fy0 : Nat) (q : QMat) (rs : List (List Int))
      (hq : TrieMap.NoLeafGt0 8 q)
      (hbl : fy0 + rs.length ≤ 256)
      (hrl : ∀ dr, dr < rs.length → (fy0 + dr) + (nthDef [] rs dr).length ≤ 256)
      (dr : Nat) (hdr : dr < rs.length)
      (dc : Nat) (hdc : dc < (nthDef [] rs dr).length),
      (((QMat.ofUpperRowsAux fy0 q rs).get? (fy0 + dr)).getD .empty).get? ((fy0 + dr) + dc) =
        some (nthDef 0 (nthDef [] rs dr) dc) := by
    intro fy0 q rs
    induction rs generalizing fy0 q with
    | nil => intro _ _ _ dr hdr; simp at hdr
    | cons r rs ih =>
      intro hq hbl hrl dr hdr dc hdc
      simp only [List.length_cons] at hbl hdr
      simp only [QMat.ofUpperRowsAux]
      cases dr with
      | zero =>
        simp only [Nat.add_zero]
        have hlt := QMat.ofUpperRowsAux_get_lt (fy0 + 1) (TrieMap.set 8 q fy0 (rowToIntTrie fy0 .empty r))
          rs (TrieMap.set_noLeafGt0 8 q fy0 _ hq) fy0 (by omega) (by omega)
        rw [hlt, TrieMap.get?_set_eq 8 q fy0 _]
        simp only [Option.getD_some]
        have hr0 := hrl 0 (by simp)
        simp only [Nat.add_zero, nthDef] at hr0 hdc
        exact rowToIntTrie_get fy0 .empty r (TrieMap.noLeafGt0_empty 8) dc hdc hr0
      | succ dr' =>
        rw [show fy0 + (dr' + 1) = (fy0 + 1) + dr' by omega]
        apply ih (fy0 + 1) _ (TrieMap.set_noLeafGt0 8 q fy0 _ hq) (by omega)
        · intro k hk
          have h := hrl (k + 1) (by simp; omega)
          rw [show fy0 + (k + 1) = (fy0 + 1) + k by omega] at h
          exact h
        · omega
        · exact hdc
  have hg := hgen 0 .empty rows (TrieMap.noLeafGt0_empty 8) (by omega) (fun dr hdr => by simpa using hrow_len dr hdr) fy hfy (fz - fy) hfz
  simp only [Nat.zero_add] at hg
  rw [show fy + (fz - fy) = fz by omega] at hg
  rw [hg]
  rfl

def interleave2 {α : Type} : List α → List α → List α
  | x :: xs, y :: ys => x :: y :: interleave2 xs ys
  | _, _ => []

theorem interleave2_length {α : Type} :
    ∀ (xs ys : List α) (n : Nat), xs.length = n → ys.length = n →
      (interleave2 xs ys).length = 2 * n
  | [], [], 0, _, _ => rfl
  | x :: xs, y :: ys, n + 1, hx, hy => by
    simp only [interleave2, List.length_cons] at hx hy ⊢
    have ih := interleave2_length xs ys n (by omega) (by omega)
    omega
  | [], _ :: _, 0, _, hy => by simp at hy
  | _ :: _, [], 0, hx, _ => by simp at hx
  | [], _, _ + 1, hx, _ => by simp at hx
  | _, [], _ + 1, _, hy => by simp at hy

theorem interleave2_nthDef {α : Type} (d : α) :
    ∀ (xs ys : List α) (n i : Nat), xs.length = n → ys.length = n → i < 2 * n →
      nthDef d (interleave2 xs ys) i =
        if i % 2 == 0 then nthDef d xs (i / 2) else nthDef d ys (i / 2)
  | [], [], 0, _, _, _, hi => by omega
  | [], _ :: _, 0, _, _, hy, _ => by simp at hy
  | _ :: _, [], 0, _, hx, _, _ => by simp at hx
  | [], _, _ + 1, _, hx, _, _ => by simp at hx
  | _, [], _ + 1, _, _, hy, _ => by simp at hy
  | x :: xs, y :: ys, n + 1, 0, _, _, _ => rfl
  | x :: xs, y :: ys, n + 1, 1, _, _, _ => rfl
  | x :: xs, y :: ys, n + 1, i + 2, hx, hy, hi => by
    simp only [interleave2, nthDef]
    have hrec := interleave2_nthDef d xs ys n i (by simp at hx; omega) (by simp at hy; omega) (by omega)
    rw [hrec]
    have hmod : (i + 2) % 2 = i % 2 := by omega
    have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
    rw [hmod, hdiv]
    rfl

def VecTree.unpack : Nat → VecTree → List SInt
  | 0, vt => [vt.get 0]
  | d + 1, .zero => List.replicate (2 ^ (d + 1)) .zero
  | d + 1, .leaf v => List.replicate (2 ^ (d + 1)) v
  | d + 1, .node lo hi => interleave2 (VecTree.unpack d lo) (VecTree.unpack d hi)

theorem VecTree.unpack_length :
    ∀ (d : Nat) (vt : VecTree), (VecTree.unpack d vt).length = 2 ^ d
  | 0, _ => rfl
  | d + 1, .zero => by simp [VecTree.unpack]
  | d + 1, .leaf _ => by simp [VecTree.unpack]
  | d + 1, .node lo hi => by
    simp only [VecTree.unpack, Nat.pow_succ, Nat.mul_comm]
    exact interleave2_length _ _ (2 ^ d) (VecTree.unpack_length d lo) (VecTree.unpack_length d hi)

theorem nthDef_replicate {α : Type} (d v : α) :
    ∀ (n i : Nat), i < n → nthDef d (List.replicate n v) i = v
  | 0, _, hi => by omega
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, hi => nthDef_replicate d v n i (by omega)

theorem VecTree.unpack_nthDef :
    ∀ (d : Nat) (vt : VecTree) (i : Nat), i < 2 ^ d →
      nthDef .zero (VecTree.unpack d vt) i = vt.get i
  | 0, vt, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | d + 1, .zero, i, hi => by
    simp only [VecTree.unpack, VecTree.get]
    exact nthDef_replicate SInt.zero SInt.zero _ i hi
  | d + 1, .leaf v, i, hi => by
    simp only [VecTree.unpack, VecTree.get]
    exact nthDef_replicate SInt.zero v _ i hi
  | d + 1, .node lo hi, i, hlt => by
    simp only [VecTree.unpack]
    have hlt' : i < 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact hlt
    rw [interleave2_nthDef .zero _ _ (2 ^ d) i (VecTree.unpack_length d lo) (VecTree.unpack_length d hi) hlt']
    have hm : i &&& 1 = i % 2 := Nat.and_one_is_mod i
    have hs : i >>> 1 = i / 2 := Nat.shiftRight_eq_div_pow i 1
    have hdiv : i / 2 < 2 ^ d := by omega
    simp only [VecTree.get, hm, hs]
    by_cases h0 : i % 2 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact VecTree.unpack_nthDef d lo (i / 2) hdiv
    · have hbf : (i % 2 == 0) = false := beq_false_of_ne h0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact VecTree.unpack_nthDef d hi (i / 2) hdiv

def prependCol : List SInt → List (List SInt) → List (List SInt)
  | x :: xs, c :: cs => (x :: c) :: prependCol xs cs
  | _, _ => []

def transposeSInt (nf : Nat) : List (List SInt) → List (List SInt)
  | [] => List.replicate nf []
  | r :: rs => prependCol r (transposeSInt nf rs)

theorem transposeSInt_length (nf : Nat) :
    ∀ (rows : List (List SInt)), (∀ r ∈ rows, r.length = nf) →
      (transposeSInt nf rows).length = nf
  | [], _ => by simp [transposeSInt]
  | r :: rs, h => by
    simp only [transposeSInt]
    have hr : r.length = nf := h r (by simp)
    have hrs : (transposeSInt nf rs).length = nf := transposeSInt_length nf rs (fun x hx => h x (by simp [hx]))
    have hpre : ∀ (xs : List SInt) (cs : List (List SInt)) (n : Nat),
        xs.length = n → cs.length = n → (prependCol xs cs).length = n := by
      intro xs cs n hxs hcs
      induction xs generalizing cs n with
      | nil => cases n <;> simp_all [prependCol]
      | cons _ _ ih =>
        cases cs with
        | nil => simp at hxs hcs; omega
        | cons _ _ =>
          cases n with
          | zero => simp at hxs
          | succ n' =>
            simp only [prependCol, List.length_cons]
            exact congrArg (· + 1) (ih _ n' (by simp at hxs; omega) (by simp at hcs; omega))
    exact hpre r _ nf hr hrs

theorem transposeSInt_nthDef (nf : Nat) :
    ∀ (rows : List (List SInt)), (∀ r ∈ rows, r.length = nf) →
      ∀ fy : Nat, fy < nf →
        nthDef [] (transposeSInt nf rows) fy = rows.map (fun r => nthDef .zero r fy)
  | [], _, fy, hfy => by
    simp only [transposeSInt, List.map_nil]
    exact nthDef_replicate [] [] nf fy hfy
  | r :: rs, h, fy, hfy => by
    simp only [transposeSInt, List.map_cons]
    have hr : r.length = nf := h r (by simp)
    have hrs := transposeSInt_length nf rs (fun x hx => h x (by simp [hx]))
    have ih := transposeSInt_nthDef nf rs (fun x hx => h x (by simp [hx])) fy hfy
    have hpre : ∀ (xs : List SInt) (cs : List (List SInt)) (n k : Nat),
        xs.length = n → cs.length = n → k < n →
        nthDef [] (prependCol xs cs) k = nthDef .zero xs k :: nthDef [] cs k := by
      intro xs cs n k hxs hcs hk
      induction xs generalizing cs n k with
      | nil => simp at hxs; omega
      | cons x xs ihx =>
        cases cs with
        | nil => simp at hcs; omega
        | cons c cs =>
          cases n with
          | zero => simp at hxs
          | succ n' =>
            cases k with
            | zero => rfl
            | succ k' =>
              simp only [prependCol, nthDef]
              exact ihx cs n' k' (by simp at hxs; omega) (by simp at hcs; omega) (by omega)
    rw [hpre r (transposeSInt nf rs) nf fy hr hrs hfy, ih]

def mulWSInt : List Nat → List SInt → List SInt
  | w :: ws, v :: vs =>
    (match v with | .zero => .zero | .pos a => .pos (w * a) | .neg a => .neg (w * a)) :: mulWSInt ws vs
  | _, _ => []

def dotSIntPN : List SInt → List SInt → Nat → Nat → Nat × Nat
  | vy :: vys, vz :: vzs, pa, na =>
    match vy with
    | .zero => dotSIntPN vys vzs pa na
    | .pos a => match vz with
      | .zero => dotSIntPN vys vzs pa na
      | .pos b => dotSIntPN vys vzs (pa + a * b) na
      | .neg b => dotSIntPN vys vzs pa (na + a * b)
    | .neg a => match vz with
      | .zero => dotSIntPN vys vzs pa na
      | .pos b => dotSIntPN vys vzs pa (na + a * b)
      | .neg b => dotSIntPN vys vzs (pa + a * b) na
  | _, _, pa, na => (pa, na)

def checkRowSIntPN (wcol : List SInt) : List (List SInt) → List Int → Bool
  | _, [] => true
  | col :: cols, q :: qs =>
    let (pa, na) := dotSIntPN wcol col 0 0
    (match q with
     | Int.ofNat qp => pa == na + qp
     | Int.negSucc qn => pa + (qn + 1) == na) &&
    checkRowSIntPN wcol cols qs
  | [], _ :: _ => false

def checkMatDropPN (ws : List Nat) : List (List SInt) → List (List Int) → Bool
  | _, [] => true
  | col :: cols, qr :: qrs =>
    checkRowSIntPN (mulWSInt ws col) (col :: cols) qr &&
    checkMatDropPN ws cols qrs
  | [], _ :: _ => false

def checkMatSlicePN (ws : List Nat) (cols : List (List SInt)) (rowStart : Nat) (qRows : List (List Int)) : Bool :=
  checkMatDropPN ws (cols.drop rowStart) qRows

theorem dotSIntPN_mulW_spec (sqs : List (Nat × VecTree)) (fy fz : Nat) :
    ∀ pa na : Nat,
      let (pa', na') := dotSIntPN (mulWSInt (sqs.map Prod.fst) (sqs.map (fun p => p.2.get fy)))
        (sqs.map (fun p => p.2.get fz)) pa na
      Int.ofNat pa' - Int.ofNat na' =
        (Int.ofNat pa - Int.ofNat na) +
          evalSquaresOnCodes (sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt))) fy fz := by
  induction sqs with
  | nil =>
    intro pa na
    simp [mulWSInt, dotSIntPN, evalSquaresOnCodes]
  | cons p ps ih =>
    intro pa na
    rcases p with ⟨w, vt⟩
    simp only [List.map_cons, mulWSInt]
    have hfold : evalSquaresOnCodes ((w, fun idx => (vt.get idx).toInt) ::
        ps.map (fun (w', vt') => (w', fun idx => (vt'.get idx).toInt))) fy fz =
        Int.ofNat w * ((vt.get fy).toInt * (vt.get fz).toInt) +
        evalSquaresOnCodes (ps.map (fun (w', vt') => (w', fun idx => (vt'.get idx).toInt))) fy fz := by
      simp only [evalSquaresOnCodes, List.foldl_cons, Int.zero_add]
      exact foldl_evalRow_shift _ (fun acc (x : Nat × (Nat → Int)) => acc + Int.ofNat x.1 * (x.2 fy * x.2 fz))
        (Int.ofNat w * ((vt.get fy).toInt * (vt.get fz).toInt)) (fun a _ => by simp)
    rw [hfold]
    have hs0 : (SInt.zero).toInt = 0 := rfl
    have hsp : ∀ n : Nat, (SInt.pos n).toInt = Int.ofNat n := fun _ => rfl
    have hsn : ∀ n : Nat, (SInt.neg n).toInt = -(Int.ofNat n) := fun _ => rfl
    rcases hy : vt.get fy with _ | a | a <;> rcases hz : vt.get fz with _ | b | b <;>
      simp only [dotSIntPN]
    · have h := ih pa na; dsimp only at h; rw [h, hs0]; simp
    · have h := ih pa na; dsimp only at h; rw [h, hs0]; simp
    · have h := ih pa na; dsimp only at h; rw [h, hs0]; simp
    · have h := ih pa na; dsimp only at h; rw [h, hs0]; simp
    · have h := ih (pa + w * a * b) na; dsimp only at h; rw [h, hsp, hsp]
      rw [int_ofNat_add, int_ofNat_mul, int_ofNat_mul, Int.mul_assoc]; omega
    · have h := ih pa (na + w * a * b); dsimp only at h; rw [h, hsp, hsn]
      rw [int_ofNat_add, int_ofNat_mul, int_ofNat_mul, Int.mul_assoc, Int.mul_neg, Int.mul_neg]; omega
    · have h := ih pa na; dsimp only at h; rw [h, hs0]; simp
    · have h := ih pa (na + w * a * b); dsimp only at h; rw [h, hsn, hsp]
      rw [int_ofNat_add, int_ofNat_mul, int_ofNat_mul, Int.mul_assoc, Int.neg_mul, Int.mul_neg]; omega
    · have h := ih (pa + w * a * b) na; dsimp only at h; rw [h, hsn, hsn]
      rw [int_ofNat_add, int_ofNat_mul, int_ofNat_mul, Int.mul_assoc, Int.neg_mul_neg]; omega

theorem dotSIntPN_mulW_zero (sqs : List (Nat × VecTree)) (fy fz : Nat) :
    let (pa, na) := dotSIntPN (mulWSInt (sqs.map Prod.fst) (sqs.map (fun p => p.2.get fy)))
      (sqs.map (fun p => p.2.get fz)) 0 0
    Int.ofNat pa - Int.ofNat na =
      evalSquaresOnCodes (sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt))) fy fz := by
  have h := dotSIntPN_mulW_spec sqs fy fz 0 0
  dsimp only at h ⊢
  rw [show Int.ofNat 0 - Int.ofNat 0 = (0 : Int) from rfl, Int.zero_add] at h
  exact h

theorem list_getElem_eq_nthDef {α : Type} (d : α) :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length), xs[k] = nthDef d xs k
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => list_getElem_eq_nthDef d xs k (by simp at hk; omega)

theorem checkMatSlicePN_sound_cols (sqs : List (Nat × VecTree)) (nf : Nat)
    (cols : List (List SInt)) (hcols_len : cols.length = nf)
    (hcols_nth : ∀ f, f < nf → nthDef [] cols f = sqs.map (fun p => p.2.get f))
    (rowStart : Nat) (qRows : List (List Int)) :
    checkMatSlicePN (sqs.map Prod.fst) cols rowStart qRows = true →
    ∀ dr : Nat, dr < qRows.length →
      ∀ dc : Nat, dc < (nthDef [] qRows dr).length →
        nthDef 0 (nthDef [] qRows dr) dc =
          evalSquaresOnCodes (sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt)))
            (rowStart + dr) (rowStart + dr + dc) := by
  intro hchk dr hdr dc hdc
  let raw := sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt))
  have hdrop : ∀ (k : Nat) (qrs : List (List Int)),
      checkMatDropPN (sqs.map Prod.fst) (cols.drop k) qrs = true →
      ∀ dr', dr' < qrs.length →
        ∀ dc', dc' < (nthDef [] qrs dr').length →
          nthDef 0 (nthDef [] qrs dr') dc' = evalSquaresOnCodes raw (k + dr') (k + dr' + dc') := by
    intro k qrs
    induction qrs generalizing k with
    | nil => intro _ dr' hdr'; simp at hdr'
    | cons qr qrs ih =>
      intro hmd dr' hdr' dc' hdc'
      have hk_lt : k < cols.length := by
        cases hc : cols.drop k with
        | nil => rw [hc] at hmd; simp [checkMatDropPN] at hmd
        | cons _ _ =>
          have hne : (cols.drop k).length ≠ 0 := by rw [hc]; simp
          rw [List.length_drop] at hne; omega
      have hdrop_eq : cols.drop k = nthDef [] cols k :: cols.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hk_lt, list_getElem_eq_nthDef [] cols k hk_lt]
      rw [hdrop_eq] at hmd
      simp only [checkMatDropPN, Bool.and_eq_true] at hmd
      cases dr' with
      | zero =>
        simp only [Nat.add_zero, nthDef] at hdc' ⊢
        have hrow_sound : ∀ (fy m : Nat) (qs : List Int),
            checkRowSIntPN (mulWSInt (sqs.map Prod.fst) (sqs.map (fun p => p.2.get fy))) (cols.drop m) qs = true →
            ∀ c, c < qs.length → nthDef 0 qs c = evalSquaresOnCodes raw fy (m + c) := by
          intro fy m qs
          induction qs generalizing m with
          | nil => intro _ c hc; simp at hc
          | cons q qs ihq =>
            intro hr c hc
            have hm_lt : m < cols.length := by
              cases hc0 : cols.drop m with
              | nil => rw [hc0] at hr; simp [checkRowSIntPN] at hr
              | cons _ _ =>
                have hne : (cols.drop m).length ≠ 0 := by rw [hc0]; simp
                rw [List.length_drop] at hne; omega
            have hdm : cols.drop m = nthDef [] cols m :: cols.drop (m + 1) := by
              rw [List.drop_eq_getElem_cons hm_lt, list_getElem_eq_nthDef [] cols m hm_lt]
            rw [hdm] at hr
            simp only [checkRowSIntPN, Bool.and_eq_true] at hr
            cases c with
            | zero =>
              simp only [Nat.add_zero, nthDef]
              rw [hcols_nth m (by omega)] at hr
              have hdot := dotSIntPN_mulW_zero sqs fy m
              rcases hpn : dotSIntPN (mulWSInt (sqs.map Prod.fst) (sqs.map (fun p => p.2.get fy)))
                  (sqs.map (fun p => p.2.get m)) 0 0 with ⟨pa, na⟩
              rw [hpn] at hr hdot
              dsimp only at hr hdot
              cases q with
              | ofNat qp =>
                have heq : pa = na + qp := by simpa using hr.1
                rw [← hdot, heq, int_ofNat_add]; omega
              | negSucc qn =>
                have heq : pa + (qn + 1) = na := by simpa using hr.1
                rw [← hdot, ← heq, int_ofNat_add, Int.negSucc_eq]
                simp only [Int.ofNat_eq_natCast]
                omega
            | succ c' =>
              rw [show m + (c' + 1) = (m + 1) + c' by omega]
              exact ihq (m + 1) hr.2 c' (by simp at hc; omega)
        have hr0 := hmd.1
        rw [← hdrop_eq, hcols_nth k (by omega)] at hr0
        exact hrow_sound k k qr hr0 dc' hdc'
      | succ dr'' =>
        rw [show k + (dr'' + 1) = (k + 1) + dr'' by omega]
        exact ih (k + 1) hmd.2 dr'' (by simp at hdr'; omega) dc' hdc'
  exact hdrop rowStart qRows hchk dr hdr dc hdc

theorem checkMatSlicePN_sound (sqs : List (Nat × VecTree)) (nf : Nat) (hnf : nf ≤ 256)
    (rowStart : Nat) (qRows : List (List Int)) :
    let cols := transposeSInt nf (sqs.map (fun (_, vt) => (VecTree.unpack 8 vt).take nf))
    checkMatSlicePN (sqs.map Prod.fst) cols rowStart qRows = true →
    ∀ dr : Nat, dr < qRows.length →
      ∀ dc : Nat, dc < (nthDef [] qRows dr).length →
        nthDef 0 (nthDef [] qRows dr) dc =
          evalSquaresOnCodes (sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt)))
            (rowStart + dr) (rowStart + dr + dc) := by
  intro cols hchk
  have hrow_len : ∀ r ∈ sqs.map (fun (_, vt) => (VecTree.unpack 8 vt).take nf), r.length = nf := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨⟨w, vt⟩, _, rfl⟩
    simp only [List.length_take, VecTree.unpack_length]
    omega
  have hcols_len : cols.length = nf := transposeSInt_length nf _ hrow_len
  have hcols_nth : ∀ f, f < nf → nthDef [] cols f = sqs.map (fun p => p.2.get f) := by
    intro f hf
    dsimp only [cols]
    rw [transposeSInt_nthDef nf _ hrow_len f hf, List.map_map]
    apply List.map_congr_left
    intro ⟨w, vt⟩ _
    dsimp only [Function.comp_def]
    have htake : nthDef .zero ((VecTree.unpack 8 vt).take nf) f = nthDef .zero (VecTree.unpack 8 vt) f := by
      clear hchk
      have : ∀ (xs : List SInt) (m k : Nat), k < m → nthDef .zero (xs.take m) k = nthDef .zero xs k := by
        intro xs m k hk
        induction xs generalizing m k with
        | nil => simp
        | cons x xs ih =>
          cases m with
          | zero => omega
          | succ m' =>
            cases k with
            | zero => rfl
            | succ k' => exact ih m' k' (by omega)
      exact this (VecTree.unpack 8 vt) nf f hf
    rw [htake, VecTree.unpack_nthDef 8 vt f (by omega)]
  exact checkMatSlicePN_sound_cols sqs nf cols hcols_len hcols_nth rowStart qRows hchk

def FastBlock.rawSquares (b : FastBlock) : List (Nat × (Nat → Int)) :=
  b.squaresPN.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt))

def FastLoc.rawSquares (l : FastLoc) : List (Nat × (Nat → Int)) :=
  l.squaresPN.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt))

def upperRowLensOk (nf : Nat) : Nat → List (List Int) → Bool
  | fy, [] => fy == nf
  | fy, r :: rs => (r.length == nf - fy) && upperRowLensOk nf (fy + 1) rs

theorem upperRowLensOk_sound (nf : Nat) :
    ∀ (fy0 : Nat) (rs : List (List Int)),
      upperRowLensOk nf fy0 rs = true →
      fy0 + rs.length = nf ∧ ∀ dr < rs.length, (nthDef [] rs dr).length = nf - (fy0 + dr)
  | fy0, [], h => by
    have heq : fy0 = nf := by simpa [upperRowLensOk] using h
    exact ⟨by simp [heq], fun dr hdr => by simp at hdr⟩
  | fy0, r :: rs, h => by
    simp only [upperRowLensOk, Bool.and_eq_true] at h
    have hr : r.length = nf - fy0 := by simpa using h.1
    have ih := upperRowLensOk_sound nf (fy0 + 1) rs h.2
    refine ⟨by simp; omega, ?_⟩
    intro dr hdr
    cases dr with
    | zero => simpa [nthDef] using hr
    | succ dr' =>
      rw [show fy0 + (dr' + 1) = (fy0 + 1) + dr' by omega]
      exact ih.2 dr' (by simp at hdr; omega)

def checkMatSlicesFrom (ws : List Nat) (cols : List (List SInt)) : Nat → List (List (List Int)) → Bool
  | _, [] => true
  | start, sl :: sls =>
    checkMatSlicePN ws cols start sl && checkMatSlicesFrom ws cols (start + sl.length) sls

theorem nthDef_append {α : Type} (d : α) (xs ys : List α) (i : Nat) :
    nthDef d (xs ++ ys) i = if i < xs.length then nthDef d xs i else nthDef d ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [nthDef]
    | succ i' =>
      simp only [List.cons_append, nthDef, List.length_cons]
      by_cases hlt : i' < xs.length
      · have h1 : i' + 1 < xs.length + 1 := by omega
        simp [hlt, h1, ih i']
      · have h1 : ¬ (i' + 1 < xs.length + 1) := by omega
        simp [hlt, h1, ih i']

theorem checkMatSlicesFrom_sound_cols (sqs : List (Nat × VecTree)) (nf : Nat)
    (cols : List (List SInt)) (hcols_len : cols.length = nf)
    (hcols_nth : ∀ f, f < nf → nthDef [] cols f = sqs.map (fun p => p.2.get f)) :
    ∀ (start : Nat) (sls : List (List (List Int))),
      checkMatSlicesFrom (sqs.map Prod.fst) cols start sls = true →
      ∀ dr : Nat, dr < sls.flatten.length →
        ∀ dc : Nat, dc < (nthDef [] sls.flatten dr).length →
          nthDef 0 (nthDef [] sls.flatten dr) dc =
            evalSquaresOnCodes (sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt)))
              (start + dr) (start + dr + dc)
  | _, [], _, dr, hdr, _, _ => by simp at hdr
  | start, sl :: sls, hchk, dr, hdr, dc, hdc => by
    simp only [checkMatSlicesFrom, Bool.and_eq_true] at hchk
    simp only [List.flatten_cons, List.length_append] at hdr
    simp only [List.flatten_cons] at hdc ⊢
    rw [nthDef_append [] sl sls.flatten dr] at hdc ⊢
    by_cases hlt : dr < sl.length
    · simp only [hlt, ↓reduceIte] at hdc ⊢
      exact checkMatSlicePN_sound_cols sqs nf cols hcols_len hcols_nth start sl hchk.1 dr hlt dc hdc
    · simp only [hlt, ↓reduceIte] at hdc ⊢
      have ih := checkMatSlicesFrom_sound_cols sqs nf cols hcols_len hcols_nth (start + sl.length) sls hchk.2
        (dr - sl.length) (by omega) dc hdc
      rw [show start + sl.length + (dr - sl.length) = start + dr by omega] at ih
      exact ih

theorem checkMatSlicesFrom_sound (sqs : List (Nat × VecTree)) (nf : Nat) (hnf : nf ≤ 256) :
    ∀ (start : Nat) (sls : List (List (List Int))),
      let cols := transposeSInt nf (sqs.map (fun (_, vt) => (VecTree.unpack 8 vt).take nf))
      checkMatSlicesFrom (sqs.map Prod.fst) cols start sls = true →
      ∀ dr : Nat, dr < sls.flatten.length →
        ∀ dc : Nat, dc < (nthDef [] sls.flatten dr).length →
          nthDef 0 (nthDef [] sls.flatten dr) dc =
            evalSquaresOnCodes (sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt)))
              (start + dr) (start + dr + dc)
  | _, [], _, dr, hdr, _, _ => by simp at hdr
  | start, sl :: sls, hchk, dr, hdr, dc, hdc => by
    let cols := transposeSInt nf (sqs.map (fun (_, vt) => (VecTree.unpack 8 vt).take nf))
    change checkMatSlicesFrom (sqs.map Prod.fst) cols start (sl :: sls) = true at hchk
    simp only [checkMatSlicesFrom, Bool.and_eq_true] at hchk
    simp only [List.flatten_cons, List.length_append] at hdr
    simp only [List.flatten_cons] at hdc ⊢
    rw [nthDef_append [] sl sls.flatten dr] at hdc ⊢
    by_cases hlt : dr < sl.length
    · simp only [hlt, ↓reduceIte] at hdc ⊢
      exact checkMatSlicePN_sound sqs nf hnf start sl hchk.1 dr hlt dc hdc
    · simp only [hlt, ↓reduceIte] at hdc ⊢
      have ih := checkMatSlicesFrom_sound sqs nf hnf (start + sl.length) sls hchk.2
        (dr - sl.length) (by omega) dc hdc
      rw [show start + sl.length + (dr - sl.length) = start + dr by omega] at ih
      exact ih

def BlockQValid (b : FastBlock) (q : QMat) : Prop :=
  WellFormedQMat 8 8 q ∧
  ∃ nf : Nat, nf ≤ 256 ∧ (∀ cy, b.fam cy < nf) ∧
    ∀ fy fz : Nat, fy ≤ fz → fz < nf →
      QMat.getRaw q fy fz = evalSquaresOnCodes b.rawSquares fy fz

def LocQValid (l : FastLoc) (q : QMat) : Prop :=
  WellFormedQMat 8 8 q ∧
  ∃ nf : Nat, nf ≤ 256 ∧ (∀ cy, l.fam cy < nf) ∧
    ∀ fy fz : Nat, fy ≤ fz → fz < nf →
      QMat.getRaw q fy fz = evalSquaresOnCodes l.rawSquares fy fz

theorem blockQValid_of_slices (b : FastBlock) (nf : Nat) (hnf : nf ≤ 256)
    (hfam : ∀ cy, b.fam cy < nf) (sls : List (List (List Int)))
    (hlens : upperRowLensOk nf 0 sls.flatten = true)
    (hchk : checkMatSlicesFrom (b.squaresPN.map Prod.fst)
      (transposeSInt nf (b.squaresPN.map (fun (_, vt) => (VecTree.unpack 8 vt).take nf))) 0 sls = true) :
    BlockQValid b (QMat.ofUpperRows sls.flatten) := by
  refine ⟨QMat.ofUpperRows_wf _, nf, hnf, hfam, ?_⟩
  have hlen := upperRowLensOk_sound nf 0 sls.flatten hlens
  simp only [Nat.zero_add] at hlen
  intro fy fz hle hfz
  have hfy : fy < sls.flatten.length := by omega
  have hrow := hlen.2 fy hfy
  have hdc : fz - fy < (nthDef [] sls.flatten fy).length := by rw [hrow]; omega
  rw [QMat.ofUpperRows_getRaw sls.flatten (by omega) (fun k hk => by rw [hlen.2 k hk]; omega) fy fz hfy hle hdc]
  have hs := checkMatSlicesFrom_sound b.squaresPN nf hnf 0 sls hchk fy hfy (fz - fy) hdc
  simp only [Nat.zero_add] at hs
  rw [show fy + (fz - fy) = fz by omega] at hs
  exact hs

theorem locQValid_of_slices (l : FastLoc) (nf : Nat) (hnf : nf ≤ 256)
    (hfam : ∀ cy, l.fam cy < nf) (sls : List (List (List Int)))
    (hlens : upperRowLensOk nf 0 sls.flatten = true)
    (hchk : checkMatSlicesFrom (l.squaresPN.map Prod.fst)
      (transposeSInt nf (l.squaresPN.map (fun (_, vt) => (VecTree.unpack 8 vt).take nf))) 0 sls = true) :
    LocQValid l (QMat.ofUpperRows sls.flatten) := by
  refine ⟨QMat.ofUpperRows_wf _, nf, hnf, hfam, ?_⟩
  have hlen := upperRowLensOk_sound nf 0 sls.flatten hlens
  simp only [Nat.zero_add] at hlen
  intro fy fz hle hfz
  have hfy : fy < sls.flatten.length := by omega
  have hrow := hlen.2 fy hfy
  have hdc : fz - fy < (nthDef [] sls.flatten fy).length := by rw [hrow]; omega
  rw [QMat.ofUpperRows_getRaw sls.flatten (by omega) (fun k hk => by rw [hlen.2 k hk]; omega) fy fz hfy hle hdc]
  have hs := checkMatSlicesFrom_sound l.squaresPN nf hnf 0 sls hchk fy hfy (fz - fy) hdc
  simp only [Nat.zero_add] at hs
  rw [show fy + (fz - fy) = fz by omega] at hs
  exact hs

def checkColsRange (sqs : List (Nat × VecTree)) : Nat → List (List SInt) → Bool
  | _, [] => true
  | fy, col :: cols => (col == sqs.map (fun p => p.2.get fy)) && checkColsRange sqs (fy + 1) cols

theorem checkColsRange_sound (sqs : List (Nat × VecTree)) :
    ∀ (start : Nat) (cols : List (List SInt)),
      checkColsRange sqs start cols = true →
      ∀ k, k < cols.length → nthDef [] cols k = sqs.map (fun p => p.2.get (start + k))
  | _, [], _, k, hk => by simp at hk
  | start, col :: cols, hchk, k, hk => by
    simp only [checkColsRange, Bool.and_eq_true] at hchk
    cases k with
    | zero =>
      simp only [Nat.add_zero, nthDef]
      exact beq_iff_eq.mp hchk.1
    | succ k' =>
      rw [show start + (k' + 1) = (start + 1) + k' by omega]
      exact checkColsRange_sound sqs (start + 1) cols hchk.2 k' (by simp at hk; omega)

def checkColsSlicesFrom (sqs : List (Nat × VecTree)) : Nat → List (List (List SInt)) → Bool
  | _, [] => true
  | start, sl :: sls => checkColsRange sqs start sl && checkColsSlicesFrom sqs (start + sl.length) sls

theorem checkColsSlicesFrom_sound (sqs : List (Nat × VecTree)) :
    ∀ (start : Nat) (sls : List (List (List SInt))),
      checkColsSlicesFrom sqs start sls = true →
      ∀ k, k < sls.flatten.length → nthDef [] sls.flatten k = sqs.map (fun p => p.2.get (start + k))
  | _, [], _, k, hk => by simp at hk
  | start, sl :: sls, hchk, k, hk => by
    simp only [checkColsSlicesFrom, Bool.and_eq_true] at hchk
    simp only [List.flatten_cons, List.length_append] at hk
    simp only [List.flatten_cons]
    rw [nthDef_append [] sl sls.flatten k]
    by_cases hlt : k < sl.length
    · simp only [hlt, ↓reduceIte]
      exact checkColsRange_sound sqs start sl hchk.1 k hlt
    · simp only [hlt, ↓reduceIte]
      have ih := checkColsSlicesFrom_sound sqs (start + sl.length) sls hchk.2 (k - sl.length) (by omega)
      rw [show start + sl.length + (k - sl.length) = start + k by omega] at ih
      exact ih

theorem blockQValid_of_lit_slices (b : FastBlock) (nf : Nat) (hnf : nf ≤ 256)
    (hfam : ∀ cy, b.fam cy < nf)
    (ws : List Nat) (hws : (ws == b.squaresPN.map Prod.fst) = true)
    (cols : List (List SInt)) (colSlices : List (List (List SInt)))
    (hflat : colSlices.flatten = cols)
    (hcols_len : cols.length = nf)
    (hcols_chk : checkColsSlicesFrom b.squaresPN 0 colSlices = true)
    (sls : List (List (List Int)))
    (hlens : upperRowLensOk nf 0 sls.flatten = true)
    (hchk : checkMatSlicesFrom ws cols 0 sls = true) :
    BlockQValid b (QMat.ofUpperRows sls.flatten) := by
  refine ⟨QMat.ofUpperRows_wf _, nf, hnf, hfam, ?_⟩
  have hws_eq : ws = b.squaresPN.map Prod.fst := beq_iff_eq.mp hws
  rw [hws_eq] at hchk
  have hcols_nth : ∀ f, f < nf → nthDef [] cols f = b.squaresPN.map (fun p => p.2.get f) := by
    intro f hf
    rw [← hflat]
    have hs := checkColsSlicesFrom_sound b.squaresPN 0 colSlices hcols_chk f (by rw [hflat, hcols_len]; exact hf)
    simpa only [Nat.zero_add] using hs
  have hlen := upperRowLensOk_sound nf 0 sls.flatten hlens
  simp only [Nat.zero_add] at hlen
  intro fy fz hle hfz
  have hfy : fy < sls.flatten.length := by omega
  have hrow := hlen.2 fy hfy
  have hdc : fz - fy < (nthDef [] sls.flatten fy).length := by rw [hrow]; omega
  rw [QMat.ofUpperRows_getRaw sls.flatten (by omega) (fun k hk => by rw [hlen.2 k hk]; omega) fy fz hfy hle hdc]
  have hs := checkMatSlicesFrom_sound_cols b.squaresPN nf cols hcols_len hcols_nth 0 sls hchk fy hfy (fz - fy) hdc
  simp only [Nat.zero_add] at hs
  rw [show fy + (fz - fy) = fz by omega] at hs
  exact hs

theorem locQValid_of_lit_slices (l : FastLoc) (nf : Nat) (hnf : nf ≤ 256)
    (hfam : ∀ cy, l.fam cy < nf)
    (ws : List Nat) (hws : (ws == l.squaresPN.map Prod.fst) = true)
    (cols : List (List SInt)) (colSlices : List (List (List SInt)))
    (hflat : colSlices.flatten = cols)
    (hcols_len : cols.length = nf)
    (hcols_chk : checkColsSlicesFrom l.squaresPN 0 colSlices = true)
    (sls : List (List (List Int)))
    (hlens : upperRowLensOk nf 0 sls.flatten = true)
    (hchk : checkMatSlicesFrom ws cols 0 sls = true) :
    LocQValid l (QMat.ofUpperRows sls.flatten) := by
  refine ⟨QMat.ofUpperRows_wf _, nf, hnf, hfam, ?_⟩
  have hws_eq : ws = l.squaresPN.map Prod.fst := beq_iff_eq.mp hws
  rw [hws_eq] at hchk
  have hcols_nth : ∀ f, f < nf → nthDef [] cols f = l.squaresPN.map (fun p => p.2.get f) := by
    intro f hf
    rw [← hflat]
    have hs := checkColsSlicesFrom_sound l.squaresPN 0 colSlices hcols_chk f (by rw [hflat, hcols_len]; exact hf)
    simpa only [Nat.zero_add] using hs
  have hlen := upperRowLensOk_sound nf 0 sls.flatten hlens
  simp only [Nat.zero_add] at hlen
  intro fy fz hle hfz
  have hfy : fy < sls.flatten.length := by omega
  have hrow := hlen.2 fy hfy
  have hdc : fz - fy < (nthDef [] sls.flatten fy).length := by rw [hrow]; omega
  rw [QMat.ofUpperRows_getRaw sls.flatten (by omega) (fun k hk => by rw [hlen.2 k hk]; omega) fy fz hfy hle hdc]
  have hs := checkMatSlicesFrom_sound_cols l.squaresPN nf cols hcols_len hcols_nth 0 sls hchk fy hfy (fz - fy) hdc
  simp only [Nat.zero_add] at hs
  rw [show fy + (fz - fy) = fz by omega] at hs
  exact hs

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

def FastCertQValid (fc : FastCertData) (qBlocks qLocs : List QMat) : Prop :=
  ListRel BlockQValid fc.blocks qBlocks ∧
  ListRel LocQValid fc.locs qLocs

end Erdos128

end
