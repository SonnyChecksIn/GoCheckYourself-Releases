module

public import Erdos128.RoleSums

@[expose] public section

namespace Erdos128

/-!
# Coherent Pair Buckets (`W5`) & Direct `Fin 8 → V` Homomorphism Bridge (`W8`)

Eliminates `G(t)` blowups and `56M/(nt)` collision bounds via Wiseman's direct
with-replacement `Fin 8 → Fin n` homomorphism sum (`sumTuples8`), slot-permutation
invariance (`AdjSwap8` / `permIndex`), `roleSumList` factorization across arbitrary
`(k, d, a)` arities, and the `v_i = v_j` diagonal `N`-side lemma (`chooseC_diag_false`).
-/

/- ========================================================================= -/
/- 1. Pullback Graph `graph8Of` & `chooseC` Diagonal Lemma                   -/
/- ========================================================================= -/

def graph8Of {n : Nat} (adj : Fin n → Fin n → Bool) (v : Fin 8 → Fin n) : Fin 8 → Fin 8 → Bool :=
  fun i j => adj (v i) (v j)

theorem graph8Of_irrefl {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_irrefl : IsIrrefl n adj) (v : Fin 8 → Fin n) :
    IsIrrefl 8 (graph8Of adj v) :=
  fun i => h_irrefl (v i)

theorem graph8Of_symm {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_symm : IsSymm n adj) (v : Fin 8 → Fin n) :
    IsSymm 8 (graph8Of adj v) :=
  fun i j => h_symm (v i) (v j)

theorem graph8Of_triFree {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_tf : IsTriFree n adj) (v : Fin 8 → Fin n) :
    IsTriFree 8 (graph8Of adj v) :=
  fun i j k hij hjk => h_tf (v i) (v j) (v k) hij hjk

def chooseC (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) : Bool :=
  decide (Int.ofNat n ≤ 2 * cardMask (maskS adj u w))

theorem chooseC_symm (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) :
    chooseC n adj u w = chooseC n adj w u := by
  unfold chooseC
  have hS : maskS adj u w = maskS adj w u := by
    funext v; simp [maskS, Bool.or_comm]
  rw [hS]

theorem chooseC_true_spec {n : Nat} {adj : Fin n → Fin n → Bool} {u w : Fin n}
    (h : chooseC n adj u w = true) :
    Int.ofNat n ≤ 2 * cardMask (maskS adj u w) := by
  unfold chooseC at h
  exact of_decide_eq_true h

theorem chooseC_false_spec {n : Nat} {adj : Fin n → Fin n → Bool} {u w : Fin n}
    (h : chooseC n adj u w = false) :
    2 * cardMask (maskS adj u w) < Int.ofNat n := by
  unfold chooseC at h
  have hnot : ¬ (Int.ofNat n ≤ 2 * cardMask (maskS adj u w)) := of_decide_eq_false h
  omega

/-- With-replacement `v_i = v_j` edge case: when `2 * deg(u) < n`, `chooseC n adj u u = false` (`N`-side). -/
theorem chooseC_diag_false {n : Nat} {adj : Fin n → Fin n → Bool} {u : Fin n}
    (hdu : 2 * deg n adj u < Int.ofNat n) :
    chooseC n adj u u = false := by
  have hSuu : cardMask (maskS adj u u) = deg n adj u := by
    unfold cardMask maskS deg
    apply sumList_congr; intro v _
    cases adj u v <;> rfl
  unfold chooseC
  rw [hSuu]
  exact decide_eq_false (by omega)

/- ========================================================================= -/
/- 2. Coherent Pair-Bucket Dominance (`W5`)                                  -/
/- ========================================================================= -/

structure PairBucket where
  cVal : Int
  nVal : Int
  chooseC : Bool
  deriving DecidableEq, Repr

def bucketSelected (b : PairBucket) : Int :=
  if b.chooseC then b.cVal else b.nVal

def bucketMax (b : PairBucket) : Int :=
  intMax b.cVal b.nVal

def sumSelected : List PairBucket → Int
  | [] => 0
  | b :: rest => bucketSelected b + sumSelected rest

def sumBucketMax : List PairBucket → Int
  | [] => 0
  | b :: rest => bucketMax b + sumBucketMax rest

theorem coherent_pair_bucket_max_dominance :
    ∀ (base : Int) (buckets : List PairBucket),
      base + sumSelected buckets ≤ base + sumBucketMax buckets := by
  intro base buckets
  have hsum : sumSelected buckets ≤ sumBucketMax buckets := by
    induction buckets with
    | nil => simp [sumSelected, sumBucketMax]
    | cons b rest ih =>
      simp only [sumSelected, sumBucketMax, bucketSelected, bucketMax, intMax]
      cases b.chooseC <;> split <;> omega
  omega

/- ========================================================================= -/
/- 3. General `roleSumList` Algebra & `sumTuples8` Permutation Invariance    -/
/- ========================================================================= -/

theorem roleSumList_congr {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) {F G : List (Fin n) → Int},
      (∀ ps, F ps = G ps) → roleSumList xs m F = roleSumList xs m G
  | 0, _, _, h => h []
  | m + 1, F, G, h => by
    simp only [roleSumList]
    apply sumList_congr; intro x _
    exact roleSumList_congr xs m (fun rest => h (x :: rest))

theorem roleSumList_len_congr {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) {F G : List (Fin n) → Int},
      (∀ ps, ps.length = m → F ps = G ps) → roleSumList xs m F = roleSumList xs m G
  | 0, _, _, h => h [] rfl
  | m + 1, F, G, h => by
    simp only [roleSumList]
    apply sumList_congr; intro x _
    exact roleSumList_len_congr xs m (fun rest hlen => h (x :: rest) (by simp [hlen]))

theorem roleSumList_add {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) (F G : List (Fin n) → Int),
      roleSumList xs m (fun ps => F ps + G ps) =
        roleSumList xs m F + roleSumList xs m G
  | 0, _, _ => rfl
  | m + 1, F, G => by
    simp only [roleSumList]
    have h1 : ∀ x ∈ xs,
        roleSumList xs m (fun rest => F (x :: rest) + G (x :: rest)) =
          roleSumList xs m (fun rest => F (x :: rest)) +
          roleSumList xs m (fun rest => G (x :: rest)) :=
      fun x _ => roleSumList_add xs m (fun rest => F (x :: rest)) (fun rest => G (x :: rest))
    rw [sumList_congr h1, sumList_add]

theorem roleSumList_smul_left {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) (c : Int) (F : List (Fin n) → Int),
      roleSumList xs m (fun ps => c * F ps) = c * roleSumList xs m F
  | 0, _, _ => rfl
  | m + 1, c, F => by
    simp only [roleSumList]
    have h1 : ∀ x ∈ xs,
        roleSumList xs m (fun rest => c * F (x :: rest)) =
          c * roleSumList xs m (fun rest => F (x :: rest)) :=
      fun x _ => roleSumList_smul_left xs m c (fun rest => F (x :: rest))
    rw [sumList_congr h1, sumList_smul_left]

theorem roleSumList_nonneg {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) (F : List (Fin n) → Int),
      (∀ ps, 0 ≤ F ps) → 0 ≤ roleSumList xs m F
  | 0, F, h => h []
  | m + 1, F, h => by
    simp only [roleSumList]
    apply sumList_nonneg; intro x _
    exact roleSumList_nonneg xs m (fun rest => F (x :: rest)) (fun rest => h (x :: rest))

theorem roleSumList_le {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) (F G : List (Fin n) → Int),
      (∀ ps, F ps ≤ G ps) → roleSumList xs m F ≤ roleSumList xs m G
  | 0, F, G, h => h []
  | m + 1, F, G, h => by
    simp only [roleSumList]
    apply sumList_le; intro x _
    exact roleSumList_le xs m (fun rest => F (x :: rest)) (fun rest => G (x :: rest))
      (fun rest => h (x :: rest))

theorem roleSumList_neg_of_all_neg {n : Nat} (xs : List (Fin n)) (hne : xs ≠ []) :
    ∀ (m : Nat) (F : List (Fin n) → Int),
      (∀ ps, F ps < 0) → roleSumList xs m F < 0
  | 0, F, h => h []
  | m + 1, F, h => by
    simp only [roleSumList]
    apply sumList_neg_of_all_neg hne; intro x _
    exact roleSumList_neg_of_all_neg xs hne m (fun rest => F (x :: rest)) (fun rest => h (x :: rest))

theorem roleSumList_const {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) (c : Int),
      roleSumList xs m (fun _ => c) = Int.ofNat xs.length ^ m * c
  | 0, c => by simp [roleSumList]
  | m + 1, c => by
    simp only [roleSumList]
    have h1 : ∀ _ ∈ xs, roleSumList xs m (fun _ => c) = Int.ofNat xs.length ^ m * c :=
      fun _ _ => roleSumList_const xs m c
    rw [sumList_congr h1, sumList_const]
    have hp : Int.ofNat xs.length ^ (m + 1) = Int.ofNat xs.length ^ m * Int.ofNat xs.length := by
      simp [Int.pow_succ]
    rw [hp, Int.mul_comm (Int.ofNat xs.length ^ m) (Int.ofNat xs.length), Int.mul_assoc]

theorem roleSumList_append {n : Nat} (xs : List (Fin n)) :
    ∀ (m1 m2 : Nat) (F : List (Fin n) → Int),
      roleSumList xs (m1 + m2) F =
        roleSumList xs m1 (fun p1 => roleSumList xs m2 (fun p2 => F (p1 ++ p2)))
  | 0, m2, F => by
    rw [Nat.zero_add]
    simp [roleSumList]
  | m1 + 1, m2, F => by
    rw [Nat.add_right_comm m1 1 m2]
    simp only [roleSumList]
    apply sumList_congr; intro x _
    exact roleSumList_append xs m1 m2 (fun p => F (x :: p))

theorem roleSumList_append_prod {n : Nat} (xs : List (Fin n)) (m1 m2 : Nat)
    (f g : List (Fin n) → Int) :
    roleSumList xs m1 (fun p1 => roleSumList xs m2 (fun p2 => f p1 * g p2)) =
      roleSumList xs m1 f * roleSumList xs m2 g := by
  have h1 : ∀ p1, roleSumList xs m2 (fun p2 => f p1 * g p2) = f p1 * roleSumList xs m2 g :=
    fun p1 => roleSumList_smul_left xs m2 (f p1) g
  rw [roleSumList_congr xs m1 h1]
  clear h1
  induction m1 generalizing f with
  | zero => simp [roleSumList]
  | succ k ih =>
    simp only [roleSumList]
    have h2 : ∀ x ∈ xs,
        roleSumList xs k (fun rest => f (x :: rest) * roleSumList xs m2 g) =
          roleSumList xs k (fun rest => f (x :: rest)) * roleSumList xs m2 g :=
      fun x _ => ih (fun rest => f (x :: rest))
    rw [sumList_congr h2, sumList_smul_right]

def nthDef {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthDef d xs i

theorem nthDef_map_lt {α β : Type} (f : α → β) (z0 : β) (s0 : α) :
    ∀ (xs : List α) (i : Nat), i < xs.length → nthDef z0 (xs.map f) i = f (nthDef s0 xs i)
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => nthDef_map_lt f z0 s0 xs i (by simp at hi; omega)

theorem nthDef_append_eq_head {α : Type} (d : α) :
    ∀ (p0 : List α) (x : α) (rest : List α),
      nthDef d (p0 ++ x :: rest) p0.length = x
  | [], _, _ => rfl
  | _ :: p0, x, rest => nthDef_append_eq_head d p0 x rest

def vec8OfList {n : Nat} (z0 : Fin n) (xs : List (Fin n)) : Fin 8 → Fin n :=
  fun i => nthDef z0 xs i.val

def sumTuples8 (n : Nat) (hn : 0 < n) (F : (Fin 8 → Fin n) → Int) : Int :=
  let z0 : Fin n := ⟨0, hn⟩
  roleSumList (List.finRange n) 8 (fun xs => F (vec8OfList z0 xs))

theorem sumTuples8_add (n : Nat) (hn : 0 < n) (F G : (Fin 8 → Fin n) → Int) :
    sumTuples8 n hn (fun v => F v + G v) = sumTuples8 n hn F + sumTuples8 n hn G := by
  unfold sumTuples8
  exact roleSumList_add (List.finRange n) 8 _ _

theorem sumTuples8_smul_left (n : Nat) (hn : 0 < n) (c : Int) (F : (Fin 8 → Fin n) → Int) :
    sumTuples8 n hn (fun v => c * F v) = c * sumTuples8 n hn F := by
  unfold sumTuples8
  exact roleSumList_smul_left (List.finRange n) 8 c _

theorem sumTuples8_nonneg (n : Nat) (hn : 0 < n) (F : (Fin 8 → Fin n) → Int)
    (h : ∀ v, 0 ≤ F v) : 0 ≤ sumTuples8 n hn F :=
  roleSumList_nonneg (List.finRange n) 8 _ (fun _ => h _)

theorem sumTuples8_le (n : Nat) (hn : 0 < n) (F G : (Fin 8 → Fin n) → Int)
    (h : ∀ v, F v ≤ G v) : sumTuples8 n hn F ≤ sumTuples8 n hn G :=
  roleSumList_le (List.finRange n) 8 _ _ (fun _ => h _)

theorem sumTuples8_neg_of_all_neg (n : Nat) (hn : 0 < n) (F : (Fin 8 → Fin n) → Int)
    (h : ∀ v, F v < 0) : sumTuples8 n hn F < 0 := by
  have hne : List.finRange n ≠ [] := by
    intro hemp
    have hlen : (List.finRange n).length = 0 := by rw [hemp]; rfl
    rw [List.length_finRange] at hlen
    omega
  exact roleSumList_neg_of_all_neg (List.finRange n) hne 8 _ (fun _ => h _)

inductive AdjSwap8 where
  | s01 | s12 | s23 | s34 | s45 | s56 | s67
  deriving Repr, DecidableEq

def adjSwapIdx : AdjSwap8 → Fin 8 → Fin 8
  | .s01, ⟨0, _⟩ => ⟨1, by decide⟩
  | .s01, ⟨1, _⟩ => ⟨0, by decide⟩
  | .s12, ⟨1, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨2, _⟩ => ⟨1, by decide⟩
  | .s23, ⟨2, _⟩ => ⟨3, by decide⟩
  | .s23, ⟨3, _⟩ => ⟨2, by decide⟩
  | .s34, ⟨3, _⟩ => ⟨4, by decide⟩
  | .s34, ⟨4, _⟩ => ⟨3, by decide⟩
  | .s45, ⟨4, _⟩ => ⟨5, by decide⟩
  | .s45, ⟨5, _⟩ => ⟨4, by decide⟩
  | .s56, ⟨5, _⟩ => ⟨6, by decide⟩
  | .s56, ⟨6, _⟩ => ⟨5, by decide⟩
  | .s67, ⟨6, _⟩ => ⟨7, by decide⟩
  | .s67, ⟨7, _⟩ => ⟨6, by decide⟩
  | _, i => i

def permIndex : List AdjSwap8 → Fin 8 → Fin 8
  | [], i => i
  | s :: rest, i => permIndex rest (adjSwapIdx s i)

def applyPerm8 {α : Type} (ps : List AdjSwap8) (v : Fin 8 → α) : Fin 8 → α :=
  fun i => v (permIndex ps i)

theorem vec8OfList_swap_01 {n : Nat} (z0 x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) :
    (fun i => vec8OfList z0 [x1, x0, x2, x3, x4, x5, x6, x7] (adjSwapIdx .s01 i)) =
      vec8OfList z0 [x0, x1, x2, x3, x4, x5, x6, x7] := by
  funext i; rcases i with ⟨k, hk⟩
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem vec8OfList_swap_12 {n : Nat} (z0 x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) :
    (fun i => vec8OfList z0 [x0, x2, x1, x3, x4, x5, x6, x7] (adjSwapIdx .s12 i)) =
      vec8OfList z0 [x0, x1, x2, x3, x4, x5, x6, x7] := by
  funext i; rcases i with ⟨k, hk⟩
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem vec8OfList_swap_23 {n : Nat} (z0 x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) :
    (fun i => vec8OfList z0 [x0, x1, x3, x2, x4, x5, x6, x7] (adjSwapIdx .s23 i)) =
      vec8OfList z0 [x0, x1, x2, x3, x4, x5, x6, x7] := by
  funext i; rcases i with ⟨k, hk⟩
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem vec8OfList_swap_34 {n : Nat} (z0 x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) :
    (fun i => vec8OfList z0 [x0, x1, x2, x4, x3, x5, x6, x7] (adjSwapIdx .s34 i)) =
      vec8OfList z0 [x0, x1, x2, x3, x4, x5, x6, x7] := by
  funext i; rcases i with ⟨k, hk⟩
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem vec8OfList_swap_45 {n : Nat} (z0 x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) :
    (fun i => vec8OfList z0 [x0, x1, x2, x3, x5, x4, x6, x7] (adjSwapIdx .s45 i)) =
      vec8OfList z0 [x0, x1, x2, x3, x4, x5, x6, x7] := by
  funext i; rcases i with ⟨k, hk⟩
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem vec8OfList_swap_56 {n : Nat} (z0 x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) :
    (fun i => vec8OfList z0 [x0, x1, x2, x3, x4, x6, x5, x7] (adjSwapIdx .s56 i)) =
      vec8OfList z0 [x0, x1, x2, x3, x4, x5, x6, x7] := by
  funext i; rcases i with ⟨k, hk⟩
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem vec8OfList_swap_67 {n : Nat} (z0 x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) :
    (fun i => vec8OfList z0 [x0, x1, x2, x3, x4, x5, x7, x6] (adjSwapIdx .s67 i)) =
      vec8OfList z0 [x0, x1, x2, x3, x4, x5, x6, x7] := by
  funext i; rcases i with ⟨k, hk⟩
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem sumTuples8_adjSwap (n : Nat) (hn : 0 < n) (s : AdjSwap8) (F : (Fin 8 → Fin n) → Int) :
    sumTuples8 n hn (fun v => F (fun i => v (adjSwapIdx s i))) = sumTuples8 n hn F := by
  simp only [sumTuples8, roleSumList]
  cases s
  · rw [sumList_swap]
    apply sumList_congr; intro x0 _; apply sumList_congr; intro x1 _
    apply sumList_congr; intro x2 _; apply sumList_congr; intro x3 _
    apply sumList_congr; intro x4 _; apply sumList_congr; intro x5 _
    apply sumList_congr; intro x6 _; apply sumList_congr; intro x7 _
    rw [vec8OfList_swap_01]
  · apply sumList_congr; intro x0 _; rw [sumList_swap]
    apply sumList_congr; intro x1 _; apply sumList_congr; intro x2 _
    apply sumList_congr; intro x3 _; apply sumList_congr; intro x4 _
    apply sumList_congr; intro x5 _; apply sumList_congr; intro x6 _
    apply sumList_congr; intro x7 _; rw [vec8OfList_swap_12]
  · apply sumList_congr; intro x0 _; apply sumList_congr; intro x1 _; rw [sumList_swap]
    apply sumList_congr; intro x2 _; apply sumList_congr; intro x3 _
    apply sumList_congr; intro x4 _; apply sumList_congr; intro x5 _
    apply sumList_congr; intro x6 _; apply sumList_congr; intro x7 _; rw [vec8OfList_swap_23]
  · apply sumList_congr; intro x0 _; apply sumList_congr; intro x1 _
    apply sumList_congr; intro x2 _; rw [sumList_swap]
    apply sumList_congr; intro x3 _; apply sumList_congr; intro x4 _
    apply sumList_congr; intro x5 _; apply sumList_congr; intro x6 _
    apply sumList_congr; intro x7 _; rw [vec8OfList_swap_34]
  · apply sumList_congr; intro x0 _; apply sumList_congr; intro x1 _
    apply sumList_congr; intro x2 _; apply sumList_congr; intro x3 _; rw [sumList_swap]
    apply sumList_congr; intro x4 _; apply sumList_congr; intro x5 _
    apply sumList_congr; intro x6 _; apply sumList_congr; intro x7 _; rw [vec8OfList_swap_45]
  · apply sumList_congr; intro x0 _; apply sumList_congr; intro x1 _
    apply sumList_congr; intro x2 _; apply sumList_congr; intro x3 _
    apply sumList_congr; intro x4 _; rw [sumList_swap]
    apply sumList_congr; intro x5 _; apply sumList_congr; intro x6 _
    apply sumList_congr; intro x7 _; rw [vec8OfList_swap_56]
  · apply sumList_congr; intro x0 _; apply sumList_congr; intro x1 _
    apply sumList_congr; intro x2 _; apply sumList_congr; intro x3 _
    apply sumList_congr; intro x4 _; apply sumList_congr; intro x5 _; rw [sumList_swap]
    apply sumList_congr; intro x6 _; apply sumList_congr; intro x7 _; rw [vec8OfList_swap_67]

theorem sumTuples8_perm8 (n : Nat) (hn : 0 < n) (ps : List AdjSwap8) (F : (Fin 8 → Fin n) → Int) :
    sumTuples8 n hn (fun v => F (applyPerm8 ps v)) = sumTuples8 n hn F := by
  induction ps generalizing F with
  | nil => rfl
  | cons s rest ih =>
    exact (ih (fun w => F (fun i => w (adjSwapIdx s i)))).trans (sumTuples8_adjSwap n hn s F)

/- ========================================================================= -/
/- 4. Abstract Level-8 Certificate Model & Term-Level Evaluation             -/
/- ========================================================================= -/

def sliceVec8 {α : Type} (d : α) (v : Fin 8 → α) (start : Nat) : Nat → List α
  | 0 => []
  | len + 1 => (if h : start < 8 then v ⟨start, h⟩ else d) :: sliceVec8 d v (start + 1) len

theorem sliceVec8_length {α : Type} (d : α) (v : Fin 8 → α) :
    ∀ (start len : Nat), (sliceVec8 d v start len).length = len
  | _, 0 => rfl
  | start, len + 1 => by simp [sliceVec8, sliceVec8_length d v (start + 1) len]

theorem sliceVec8_pullback {n : Nat} (z0 : Fin n) (v : Fin 8 → Fin n)
    (vp : Fin 8 → Fin 8) :
    ∀ (start len : Nat), start + len ≤ 8 →
      sliceVec8 z0 (fun i => v (vp i)) start len =
        (sliceVec8 ⟨0, by decide⟩ vp start len).map v
  | _, 0, _ => rfl
  | start, len + 1, hle => by
    have hs : start < 8 := by omega
    simp only [sliceVec8, List.map_cons, hs, ↓reduceDIte]
    rw [sliceVec8_pullback z0 v vp (start + 1) len (by omega)]

theorem sliceVec8_vec8OfList {n : Nat} (z0 : Fin n) :
    ∀ (p0 p1 p2 : List (Fin n)),
      p0.length + p1.length ≤ 8 →
      sliceVec8 z0 (vec8OfList z0 (p0 ++ p1 ++ p2)) p0.length p1.length = p1
  | _, [], _, _ => rfl
  | p0, x :: rest, p2, hle => by
    have hs : p0.length < 8 := by simp at hle; omega
    simp only [List.length_cons, sliceVec8, hs, ↓reduceDIte]
    have hhead : vec8OfList z0 (p0 ++ (x :: rest) ++ p2) ⟨p0.length, hs⟩ = x := by
      unfold vec8OfList
      rw [List.append_assoc]
      exact nthDef_append_eq_head z0 p0 x (rest ++ p2)
    have htail : sliceVec8 z0 (vec8OfList z0 (p0 ++ (x :: rest) ++ p2)) (p0.length + 1) rest.length = rest := by
      have hre : p0 ++ (x :: rest) ++ p2 = (p0 ++ [x]) ++ rest ++ p2 := by
        simp [List.append_assoc]
      have hlen : p0.length + 1 = (p0 ++ [x]).length := by simp
      rw [hre, hlen]
      exact sliceVec8_vec8OfList z0 (p0 ++ [x]) rest p2 (by simp at hle ⊢; omega)
    rw [hhead, htail]

def addPairsLt {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (verts : List (Fin n))
    (j : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let acc' := addPairsLt z0 adj verts j i acc
    if adj (nthDef z0 verts i) (nthDef z0 verts j) then acc' + 2 ^ pairBit i j else acc'

def inducedCodeLen {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (verts : List (Fin n)) : Nat → Nat
  | 0 => 0
  | j + 1 => addPairsLt z0 adj verts j j (inducedCodeLen z0 adj verts j)

theorem addPairsLt_pullback {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (v : Fin 8 → Fin n) (slots : List (Fin 8)) (j : Nat) (hj : j < slots.length) :
    ∀ (i : Nat), i ≤ j → ∀ (acc : Nat),
      addPairsLt z0 adj (slots.map v) j i acc =
        addPairsLt ⟨0, by decide⟩ (graph8Of adj v) slots j i acc
  | 0, _, _ => rfl
  | i + 1, hi, acc => by
    simp only [addPairsLt]
    rw [addPairsLt_pullback z0 adj v slots j hj i (by omega) acc]
    have hi' : i < slots.length := by omega
    rw [nthDef_map_lt v z0 ⟨0, by decide⟩ slots i hi']
    rw [nthDef_map_lt v z0 ⟨0, by decide⟩ slots j hj]
    rfl

theorem inducedCodeLen_pullback {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (v : Fin 8 → Fin n) (slots : List (Fin 8)) :
    ∀ (m : Nat), m ≤ slots.length →
      inducedCodeLen z0 adj (slots.map v) m =
        inducedCodeLen ⟨0, by decide⟩ (graph8Of adj v) slots m
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [inducedCodeLen]
    rw [inducedCodeLen_pullback z0 adj v slots m (by omega)]
    exact addPairsLt_pullback z0 adj v slots m (by omega) m (Nat.le_refl m) _

theorem inducedCodeLen_2_eq_1_adj {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (u w : Fin n) :
    inducedCodeLen z0 adj [u, w] 2 = 1 → adj u w = true := by
  intro h
  have hdef : inducedCodeLen z0 adj [u, w] 2 =
      if adj u w then 0 + 2 ^ pairBit 0 1 else 0 := rfl
  rw [hdef] at h
  cases hadj : adj u w
  · simp [hadj] at h
  · rfl

structure BlockTerm8 where
  perm : List AdjSwap8
  k : Nat
  a : Nat
  typeCode : Nat
  weight : Nat
  squares : List (Nat × (Nat → Int))

structure ConsTerm8 where
  perm : List AdjSwap8
  name : HalfName
  a : Nat
  typeCode : Nat
  weight : Nat
  lam : Nat → Nat

structure LocTerm8 where
  perm : List AdjSwap8
  name : HalfName
  a : Nat
  typeCode : Nat
  weight : Nat
  squares : List (Nat × (Nat → Int))

structure CertData8 where
  blocks : List BlockTerm8
  cons : List ConsTerm8
  locs : List LocTerm8

def CertDataValid (cert : CertData8) : Prop :=
  (∀ b ∈ cert.blocks, b.k + 2 * b.a = 8) ∧
  (∀ c ∈ cert.cons,
    (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8 ∧
    c.typeCode = (if c.name == .E_mu1 || c.name == .E_mu2 then 1 else 0) ∧
    ((specMeta c.name).2.2.isSome →
      permIndex c.perm ⟨0, by decide⟩ ≠ permIndex c.perm ⟨1, by decide⟩)) ∧
  (∀ l ∈ cert.locs,
    (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8 ∧
    l.typeCode = (if l.name == .E_mu1 || l.name == .E_mu2 then 1 else 0) ∧
    ((specMeta l.name).2.2.isSome →
      permIndex l.perm ⟨0, by decide⟩ ≠ permIndex l.perm ⟨1, by decide⟩))

def evalSquaresOnCodes (squares : List (Nat × (Nat → Int))) (cy cz : Nat) : Int :=
  squares.foldl (fun acc (d, vec) => acc + Int.ofNat d * (vec cy * vec cz)) 0

theorem evalSquaresOnCodes_cons (d : Nat) (vec : Nat → Int)
    (rest : List (Nat × (Nat → Int))) (cy cz : Nat) :
    evalSquaresOnCodes ((d, vec) :: rest) cy cz =
      Int.ofNat d * (vec cy * vec cz) + evalSquaresOnCodes rest cy cz := by
  unfold evalSquaresOnCodes
  have hshift : ∀ (sq : List (Nat × (Nat → Int))) (init : Int),
      sq.foldl (fun acc (di, vi) => acc + Int.ofNat di * (vi cy * vi cz)) init =
        init + sq.foldl (fun acc (di, vi) => acc + Int.ofNat di * (vi cy * vi cz)) 0 := by
    intro sq
    induction sq with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init; rcases hd with ⟨di, vi⟩
      simp only [List.foldl_cons]
      rw [ih (init + Int.ofNat di * (vi cy * vi cz)), ih (0 + Int.ofNat di * (vi cy * vi cz))]
      omega
  simp only [List.foldl_cons, Int.zero_add]
  exact hshift rest (Int.ofNat d * (vec cy * vec cz))

def evalBlockCore {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (b : BlockTerm8)
    (vp : Fin 8 → Fin n) : Int :=
  let roots := sliceVec8 z0 vp 0 b.k
  if inducedCodeLen z0 adj roots b.k == b.typeCode then
    let y := sliceVec8 z0 vp b.k b.a
    let z := sliceVec8 z0 vp (b.k + b.a) b.a
    let cy := inducedCodeLen z0 adj (roots ++ y) (b.k + b.a)
    let cz := inducedCodeLen z0 adj (roots ++ z) (b.k + b.a)
    Int.ofNat b.weight * evalSquaresOnCodes b.squares cy cz
  else 0

def evalConsCore {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (c : ConsTerm8)
    (vp : Fin 8 → Fin n) : Int :=
  let k := (specMeta c.name).1
  let d := (specMeta c.name).2.1
  let roots := sliceVec8 z0 vp 0 k
  if inducedCodeLen z0 adj roots k == c.typeCode then
    let r0 := vp ⟨0, by decide⟩
    let r1 := vp ⟨1, by decide⟩
    let roles := sliceVec8 z0 vp k d
    let y := sliceVec8 z0 vp (k + d) c.a
    let cy := inducedCodeLen z0 adj (roots ++ y) (k + c.a)
    let gap := 5000 * evalTermList adj r0 r1 (rolesFn r0 roles) (spec4N c.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 roles) (spec4D c.name)
    Int.ofNat c.weight * gap * Int.ofNat (c.lam cy)
  else 0

def evalLocCore {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (l : LocTerm8)
    (vp : Fin 8 → Fin n) : Int :=
  let k := (specMeta l.name).1
  let d := (specMeta l.name).2.1
  let roots := sliceVec8 z0 vp 0 k
  if inducedCodeLen z0 adj roots k == l.typeCode then
    let r0 := vp ⟨0, by decide⟩
    let r1 := vp ⟨1, by decide⟩
    let roles := sliceVec8 z0 vp k d
    let y := sliceVec8 z0 vp (k + d) l.a
    let z := sliceVec8 z0 vp (k + d + l.a) l.a
    let cy := inducedCodeLen z0 adj (roots ++ y) (k + l.a)
    let cz := inducedCodeLen z0 adj (roots ++ z) (k + l.a)
    let gap := 5000 * evalTermList adj r0 r1 (rolesFn r0 roles) (spec4N l.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 roles) (spec4D l.name)
    Int.ofNat l.weight * gap * evalSquaresOnCodes l.squares cy cz
  else 0

def branchMatchesGraph {n : Nat} (adj : Fin n → Fin n → Bool)
    (name : HalfName) (r0 r1 : Fin n) : Bool :=
  match (specMeta name).2.2 with
  | none => true
  | some b => chooseC n adj r0 r1 == b

def evalConsSelected {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (c : ConsTerm8)
    (v : Fin 8 → Fin n) : Int :=
  let vp := applyPerm8 c.perm v
  if branchMatchesGraph adj c.name (vp ⟨0, by decide⟩) (vp ⟨1, by decide⟩) then
    evalConsCore z0 adj c vp
  else 0

def evalLocSelected {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool) (l : LocTerm8)
    (v : Fin 8 → Fin n) : Int :=
  let vp := applyPerm8 l.perm v
  if branchMatchesGraph adj l.name (vp ⟨0, by decide⟩) (vp ⟨1, by decide⟩) then
    evalLocCore z0 adj l vp
  else 0

def selectedTotal8 (cert : CertData8) (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (v : Fin 8 → Fin n) : Int :=
  let z0 : Fin n := ⟨0, hn⟩
  sumList cert.blocks (fun b => evalBlockCore z0 adj b (applyPerm8 b.perm v)) +
  sumList cert.cons (fun c => evalConsSelected z0 adj c v) +
  sumList cert.locs (fun l => evalLocSelected z0 adj l v)

/- ========================================================================= -/
/- 5. Host Total `hostTotal8` & Pointwise Coherent Bucket Dominance (`W5`)   -/
/- ========================================================================= -/

def allPairs8 : List (Fin 8 × Fin 8) :=
  (List.finRange 8).foldr (fun i acc =>
    ((List.finRange 8).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j)) ++ acc) []

def isUnbranched (name : HalfName) : Bool :=
  (specMeta name).2.2.isNone

def hostBase8 (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  sumList cert.blocks (fun b => evalBlockCore z8 g8 b (applyPerm8 b.perm id8)) +
  sumList cert.cons (fun c => if isUnbranched c.name then evalConsCore z8 g8 c (applyPerm8 c.perm id8) else 0) +
  sumList cert.locs (fun l => if isUnbranched l.name then evalLocCore z8 g8 l (applyPerm8 l.perm id8) else 0)

def pairBucketC (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) : Int :=
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun x => x
  sumList cert.cons (fun c =>
    let r0 := permIndex c.perm ⟨0, by decide⟩
    let r1 := permIndex c.perm ⟨1, by decide⟩
    if (specMeta c.name).2.2 == some true && ((r0 == i && r1 == j) || (r0 == j && r1 == i)) then
      evalConsCore z8 g8 c (applyPerm8 c.perm id8)
    else 0) +
  sumList cert.locs (fun l =>
    let r0 := permIndex l.perm ⟨0, by decide⟩
    let r1 := permIndex l.perm ⟨1, by decide⟩
    if (specMeta l.name).2.2 == some true && ((r0 == i && r1 == j) || (r0 == j && r1 == i)) then
      evalLocCore z8 g8 l (applyPerm8 l.perm id8)
    else 0)

def pairBucketN (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) : Int :=
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun x => x
  sumList cert.cons (fun c =>
    let r0 := permIndex c.perm ⟨0, by decide⟩
    let r1 := permIndex c.perm ⟨1, by decide⟩
    if (specMeta c.name).2.2 == some false && ((r0 == i && r1 == j) || (r0 == j && r1 == i)) then
      evalConsCore z8 g8 c (applyPerm8 c.perm id8)
    else 0) +
  sumList cert.locs (fun l =>
    let r0 := permIndex l.perm ⟨0, by decide⟩
    let r1 := permIndex l.perm ⟨1, by decide⟩
    if (specMeta l.name).2.2 == some false && ((r0 == i && r1 == j) || (r0 == j && r1 == i)) then
      evalLocCore z8 g8 l (applyPerm8 l.perm id8)
    else 0)

def hostBuckets (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (col : Fin 8 → Fin 8 → Bool) :
    List PairBucket :=
  allPairs8.map fun (i, j) =>
    ⟨pairBucketC cert g8 i j, pairBucketN cert g8 i j, col i j⟩

def hostTotal8 (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  hostBase8 cert g8 + sumBucketMax (hostBuckets cert g8 (fun _ _ => false))

/- ========================================================================= -/
/- 6. Pullback Equality & Pointwise Coherent Bucket Dominance                -/
/- ========================================================================= -/

theorem evalTermList_pullback {n : Nat} (adj : Fin n → Fin n → Bool)
    (v : Fin 8 → Fin n) (r0 r1 : Fin 8) (roles : List (Fin 8)) (poly : List PolyTerm) :
    evalTermList adj (v r0) (v r1) (rolesFn (v r0) (roles.map v)) poly =
      evalTermList (graph8Of adj v) r0 r1 (rolesFn r0 roles) poly := by
  unfold evalTermList
  have hroles : ∀ k : Nat, rolesFn (v r0) (roles.map v) k = v (rolesFn r0 roles k) := by
    intro k
    induction roles generalizing k with
    | nil => cases k <;> rfl
    | cons r rs ih =>
      cases k with
      | zero => rfl
      | succ k' => simp [rolesFn]
  have hfold : ∀ (ps : List PolyTerm) (acc : Int),
      ps.foldl (fun acc t =>
        let edgeOk := match t.edge with | none => true | some (i, j) => adj (rolesFn (v r0) (roles.map v) i) (rolesFn (v r0) (roles.map v) j)
        if edgeOk then acc + t.factors.foldl (fun p (pos, ft) => p * evalFeature adj (v r0) (v r1) (rolesFn (v r0) (roles.map v) pos) ft) t.coeff else acc) acc =
      ps.foldl (fun acc t =>
        let edgeOk := match t.edge with | none => true | some (i, j) => graph8Of adj v (rolesFn r0 roles i) (rolesFn r0 roles j)
        if edgeOk then acc + t.factors.foldl (fun p (pos, ft) => p * evalFeature (graph8Of adj v) r0 r1 (rolesFn r0 roles pos) ft) t.coeff else acc) acc := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons t rest ih =>
      intro acc
      simp only [List.foldl_cons]
      have hedge : (match t.edge with | none => true | some (i, j) => adj (rolesFn (v r0) (roles.map v) i) (rolesFn (v r0) (roles.map v) j)) =
          (match t.edge with | none => true | some (i, j) => graph8Of adj v (rolesFn r0 roles i) (rolesFn r0 roles j)) := by
        cases t.edge with
        | none => rfl
        | some ij => rcases ij with ⟨i, j⟩; simp [hroles, graph8Of]
      have hfac : ∀ (fs : List (Nat × Feature)) (p0 : Int),
          fs.foldl (fun p (pos, ft) => p * evalFeature adj (v r0) (v r1) (rolesFn (v r0) (roles.map v) pos) ft) p0 =
          fs.foldl (fun p (pos, ft) => p * evalFeature (graph8Of adj v) r0 r1 (rolesFn r0 roles pos) ft) p0 := by
        intro fs
        induction fs with
        | nil => intro p0; rfl
        | cons pf frest ihf =>
          intro p0; rcases pf with ⟨pos, ft⟩
          simp only [List.foldl_cons]
          have hft : evalFeature adj (v r0) (v r1) (rolesFn (v r0) (roles.map v) pos) ft =
              evalFeature (graph8Of adj v) r0 r1 (rolesFn r0 roles pos) ft := by
            rw [hroles]; cases ft <;> rfl
          rw [hft]
          exact ihf _
      rw [hedge, hfac]
      exact ih _
  exact hfold poly 0

theorem evalBlockCore_pullback {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (b : BlockTerm8) (hb : b.k + 2 * b.a = 8) (v : Fin 8 → Fin n) :
    evalBlockCore z0 adj b (applyPerm8 b.perm v) =
      evalBlockCore ⟨0, by decide⟩ (graph8Of adj v) b (applyPerm8 b.perm (fun i => i)) := by
  unfold evalBlockCore applyPerm8
  dsimp only
  rw [sliceVec8_pullback z0 v (permIndex b.perm) 0 b.k (by omega)]
  rw [sliceVec8_pullback z0 v (permIndex b.perm) b.k b.a (by omega)]
  rw [sliceVec8_pullback z0 v (permIndex b.perm) (b.k + b.a) b.a (by omega)]
  rw [← List.map_append, ← List.map_append]
  rw [inducedCodeLen_pullback z0 adj v _ b.k (by rw [sliceVec8_length]; exact Nat.le_refl _)]
  rw [inducedCodeLen_pullback z0 adj v _ (b.k + b.a) (by rw [List.length_append, sliceVec8_length, sliceVec8_length]; exact Nat.le_refl _)]
  rw [inducedCodeLen_pullback z0 adj v _ (b.k + b.a) (by rw [List.length_append, sliceVec8_length, sliceVec8_length]; exact Nat.le_refl _)]

theorem evalConsCore_pullback {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (c : ConsTerm8) (hc : (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8) (v : Fin 8 → Fin n) :
    evalConsCore z0 adj c (applyPerm8 c.perm v) =
      evalConsCore ⟨0, by decide⟩ (graph8Of adj v) c (applyPerm8 c.perm (fun i => i)) := by
  unfold evalConsCore applyPerm8
  dsimp only
  let k := (specMeta c.name).1
  let d := (specMeta c.name).2.1
  rw [sliceVec8_pullback z0 v (permIndex c.perm) 0 k (by dsimp only [k]; omega)]
  rw [sliceVec8_pullback z0 v (permIndex c.perm) k d (by dsimp only [k, d]; omega)]
  rw [sliceVec8_pullback z0 v (permIndex c.perm) (k + d) c.a (by dsimp only [k, d]; omega)]
  rw [← List.map_append]
  rw [inducedCodeLen_pullback z0 adj v _ k (by rw [sliceVec8_length]; exact Nat.le_refl _)]
  rw [inducedCodeLen_pullback z0 adj v _ (k + c.a) (by rw [List.length_append, sliceVec8_length, sliceVec8_length]; exact Nat.le_refl _)]
  rw [evalTermList_pullback, evalTermList_pullback]

theorem evalLocCore_pullback {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (l : LocTerm8) (hl : (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8) (v : Fin 8 → Fin n) :
    evalLocCore z0 adj l (applyPerm8 l.perm v) =
      evalLocCore ⟨0, by decide⟩ (graph8Of adj v) l (applyPerm8 l.perm (fun i => i)) := by
  unfold evalLocCore applyPerm8
  dsimp only
  let k := (specMeta l.name).1
  let d := (specMeta l.name).2.1
  rw [sliceVec8_pullback z0 v (permIndex l.perm) 0 k (by dsimp only [k]; omega)]
  rw [sliceVec8_pullback z0 v (permIndex l.perm) k d (by dsimp only [k, d]; omega)]
  rw [sliceVec8_pullback z0 v (permIndex l.perm) (k + d) l.a (by dsimp only [k, d]; omega)]
  rw [sliceVec8_pullback z0 v (permIndex l.perm) (k + d + l.a) l.a (by dsimp only [k, d]; omega)]
  rw [← List.map_append, ← List.map_append]
  rw [inducedCodeLen_pullback z0 adj v _ k (by rw [sliceVec8_length]; exact Nat.le_refl _)]
  rw [inducedCodeLen_pullback z0 adj v _ (k + l.a) (by rw [List.length_append, sliceVec8_length, sliceVec8_length]; exact Nat.le_refl _)]
  rw [inducedCodeLen_pullback z0 adj v _ (k + l.a) (by rw [List.length_append, sliceVec8_length, sliceVec8_length]; exact Nat.le_refl _)]
  rw [evalTermList_pullback, evalTermList_pullback]

def pairMatch8 (r0 r1 i j : Fin 8) : Bool :=
  (r0 == i && r1 == j) || (r0 == j && r1 == i)

theorem sumSelected_hostBuckets_eq {cert : CertData8} {n : Nat} {adj : Fin n → Fin n → Bool}
    (hvalid : CertDataValid cert) (v : Fin 8 → Fin n) :
    let g8 := graph8Of adj v
    let col : Fin 8 → Fin 8 → Bool := fun i j => chooseC n adj (v i) (v j)
    let z8 : Fin 8 := ⟨0, by decide⟩
    let id8 : Fin 8 → Fin 8 := fun i => i
    sumSelected (hostBuckets cert g8 col) =
      sumList cert.cons (fun c =>
        if (specMeta c.name).2.2.isSome &&
            branchMatchesGraph adj c.name (applyPerm8 c.perm v ⟨0, by decide⟩) (applyPerm8 c.perm v ⟨1, by decide⟩) then
          evalConsCore z8 g8 c (applyPerm8 c.perm id8)
        else 0) +
      sumList cert.locs (fun l =>
        if (specMeta l.name).2.2.isSome &&
            branchMatchesGraph adj l.name (applyPerm8 l.perm v ⟨0, by decide⟩) (applyPerm8 l.perm v ⟨1, by decide⟩) then
          evalLocCore z8 g8 l (applyPerm8 l.perm id8)
        else 0) := by
  intro g8 col z8 id8
  have hmem_pair : ∀ (a b : Fin 8), a ≠ b →
      (allPairs8.countP (fun (i, j) => pairMatch8 a b i j)) = 1 := by
    have hbool : (List.finRange 8).all (fun a => (List.finRange 8).all (fun b =>
        !(a != b) || (allPairs8.countP (fun (i, j) => pairMatch8 a b i j) == 1))) = true := by
      decide
    intro a b hab
    have h1 := List.all_eq_true.mp hbool a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    have hne : (a != b) = true := bne_iff_ne.mpr hab
    simp [hne] at h2
    exact h2
  have hsum_single : ∀ (a b : Fin 8) (hab : a ≠ b) (w : Int),
      sumList allPairs8 (fun (i, j) => if pairMatch8 a b i j then w else 0) = w := by
    intro a b hab w
    have hall : ∀ (xs : List (Fin 8 × Fin 8)),
        xs.countP (fun (i, j) => pairMatch8 a b i j) = 1 →
        sumList xs (fun (i, j) => if pairMatch8 a b i j then w else 0) = w := by
      intro xs
      induction xs with
      | nil => intro h; simp [List.countP_nil] at h
      | cons p rest ih =>
        intro hcnt
        rcases p with ⟨i, j⟩
        simp only [List.countP_cons, sumList] at hcnt ⊢
        by_cases hp : pairMatch8 a b i j = true
        · simp only [hp, ↓reduceIte] at hcnt ⊢
          have hzero_cnt : rest.countP (fun (i, j) => pairMatch8 a b i j) = 0 := by
            rw [Nat.add_comm] at hcnt; exact Nat.add_left_cancel hcnt
          have hrest0 : sumList rest (fun (i, j) => if pairMatch8 a b i j then w else 0) = 0 := by
            clear ih hcnt
            induction rest with
            | nil => rfl
            | cons q qr ihq =>
              rcases q with ⟨qi, qj⟩
              simp only [List.countP_cons, sumList] at hzero_cnt ⊢
              by_cases hq : pairMatch8 a b qi qj = true
              · simp [hq] at hzero_cnt
              · have hqf : pairMatch8 a b qi qj = false := by cases h : pairMatch8 a b qi qj <;> simp_all
                simp only [hqf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hzero_cnt
                simp only [hqf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
                exact ihq hzero_cnt
          rw [hrest0, Int.add_zero]
        · have hpf : pairMatch8 a b i j = false := by cases h : pairMatch8 a b i j <;> simp_all
          simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hcnt ⊢
          rw [Int.zero_add]
          exact ih hcnt
    exact hall allPairs8 (hmem_pair a b hab)
  have hcol_match : ∀ (r0 r1 i j : Fin 8), pairMatch8 r0 r1 i j = true → col i j = col r0 r1 := by
    intro r0 r1 i j hm
    unfold pairMatch8 at hm
    have hcases : (r0 = i ∧ r1 = j) ∨ (r0 = j ∧ r1 = i) := by
      by_cases h1 : r0 = i <;> by_cases h2 : r1 = j <;> by_cases h3 : r0 = j <;> by_cases h4 : r1 = i <;>
        simp_all [pairMatch8]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (chooseC_symm n adj (v r0) (v r1)).symm
  have hmap : ∀ (xs : List (Fin 8 × Fin 8)),
      sumSelected (xs.map fun (i, j) => ⟨pairBucketC cert g8 i j, pairBucketN cert g8 i j, col i j⟩) =
        sumList xs (fun (i, j) => if col i j then pairBucketC cert g8 i j else pairBucketN cert g8 i j) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons ij rest ih =>
      rcases ij with ⟨i, j⟩
      simp only [List.map_cons, sumSelected, bucketSelected, sumList, ih]
  unfold hostBuckets
  rw [hmap]
  have hsplit_pair : ∀ (i j : Fin 8),
      (if col i j then pairBucketC cert g8 i j else pairBucketN cert g8 i j) =
      sumList cert.cons (fun c =>
        let r0 := permIndex c.perm ⟨0, by decide⟩
        let r1 := permIndex c.perm ⟨1, by decide⟩
        if pairMatch8 r0 r1 i j then
          if (specMeta c.name).2.2.isSome && branchMatchesGraph adj c.name (v r0) (v r1) then
            evalConsCore z8 g8 c (applyPerm8 c.perm id8)
          else 0
        else 0) +
      sumList cert.locs (fun l =>
        let r0 := permIndex l.perm ⟨0, by decide⟩
        let r1 := permIndex l.perm ⟨1, by decide⟩
        if pairMatch8 r0 r1 i j then
          if (specMeta l.name).2.2.isSome && branchMatchesGraph adj l.name (v r0) (v r1) then
            evalLocCore z8 g8 l (applyPerm8 l.perm id8)
          else 0
        else 0) := by
    intro i j
    unfold pairBucketC pairBucketN
    have hc_fn : ∀ (r0 r1 : Fin 8) (name : HalfName) (val : Int),
        (if col i j then
          (if (specMeta name).2.2 == some true && ((r0 == i && r1 == j) || (r0 == j && r1 == i)) then val else 0)
         else
          (if (specMeta name).2.2 == some false && ((r0 == i && r1 == j) || (r0 == j && r1 == i)) then val else 0)) =
        (if pairMatch8 r0 r1 i j then
          if (specMeta name).2.2.isSome && branchMatchesGraph adj name (v r0) (v r1) then val else 0
         else 0) := by
      intro r0 r1 name val
      by_cases hm : pairMatch8 r0 r1 i j = true
      · have hpm : ((r0 == i && r1 == j) || (r0 == j && r1 == i)) = true := hm
        have hcol : col i j = chooseC n adj (v r0) (v r1) := hcol_match r0 r1 i j hm
        simp only [hm, hpm, Bool.and_true, ↓reduceIte, branchMatchesGraph]
        have hopt : ∀ x : Option Bool,
            (if col i j then
              (if x == some true then val else 0)
             else
              (if x == some false then val else 0)) =
            (if x.isSome && match x with | none => true | some b => chooseC n adj (v r0) (v r1) == b then val else 0) := by
          intro x
          cases x with
          | none => cases col i j <;> rfl
          | some b =>
            cases hcij : col i j
            · rw [hcij] at hcol; cases b <;> simp [← hcol]
            · rw [hcij] at hcol; cases b <;> simp [← hcol]
        exact hopt (specMeta name).2.2
      · have hmf : pairMatch8 r0 r1 i j = false := by cases h : pairMatch8 r0 r1 i j <;> simp_all
        have hpmf : ((r0 == i && r1 == j) || (r0 == j && r1 == i)) = false := hmf
        simp only [hmf, hpmf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        cases col i j <;> rfl
    cases hcij : col i j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine congr (congrArg (· + ·) (sumList_congr fun c _ => ?_)) (sumList_congr fun l _ => ?_)
      · have hthis := hc_fn (permIndex c.perm ⟨0, by decide⟩) (permIndex c.perm ⟨1, by decide⟩) c.name (evalConsCore z8 g8 c (applyPerm8 c.perm id8))
        rw [hcij] at hthis
        simp only [Bool.false_eq_true, ↓reduceIte] at hthis
        exact hthis
      · have hthis := hc_fn (permIndex l.perm ⟨0, by decide⟩) (permIndex l.perm ⟨1, by decide⟩) l.name (evalLocCore z8 g8 l (applyPerm8 l.perm id8))
        rw [hcij] at hthis
        simp only [Bool.false_eq_true, ↓reduceIte] at hthis
        exact hthis
    · simp only [↓reduceIte]
      refine congr (congrArg (· + ·) (sumList_congr fun c _ => ?_)) (sumList_congr fun l _ => ?_)
      · have hthis := hc_fn (permIndex c.perm ⟨0, by decide⟩) (permIndex c.perm ⟨1, by decide⟩) c.name (evalConsCore z8 g8 c (applyPerm8 c.perm id8))
        rw [hcij] at hthis
        simp only [↓reduceIte] at hthis
        exact hthis
      · have hthis := hc_fn (permIndex l.perm ⟨0, by decide⟩) (permIndex l.perm ⟨1, by decide⟩) l.name (evalLocCore z8 g8 l (applyPerm8 l.perm id8))
        rw [hcij] at hthis
        simp only [↓reduceIte] at hthis
        exact hthis
  rw [sumList_congr (fun ij _ => hsplit_pair ij.1 ij.2), sumList_add]
  rw [sumList_swap allPairs8 cert.cons, sumList_swap allPairs8 cert.locs]
  have hcons_eq : sumList cert.cons (fun c => sumList allPairs8 (fun ij =>
      if pairMatch8 (permIndex c.perm ⟨0, by decide⟩) (permIndex c.perm ⟨1, by decide⟩) ij.1 ij.2 then
        if (specMeta c.name).2.2.isSome && branchMatchesGraph adj c.name (v (permIndex c.perm ⟨0, by decide⟩)) (v (permIndex c.perm ⟨1, by decide⟩)) then
          evalConsCore z8 g8 c (applyPerm8 c.perm id8)
        else 0
      else 0)) =
      sumList cert.cons (fun c =>
        if (specMeta c.name).2.2.isSome &&
            branchMatchesGraph adj c.name (applyPerm8 c.perm v ⟨0, by decide⟩) (applyPerm8 c.perm v ⟨1, by decide⟩) then
          evalConsCore z8 g8 c (applyPerm8 c.perm id8)
        else 0) := by
    apply sumList_congr; intro c hc
    by_cases hsome : (specMeta c.name).2.2.isSome = true
    · have hne := (hvalid.2.1 c hc).2.2 hsome
      exact hsum_single _ _ hne _
    · have hnone : (specMeta c.name).2.2.isSome = false := Bool.eq_false_iff.mpr hsome
      simp only [hnone, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hz : sumList allPairs8 (fun ij =>
          if pairMatch8 (permIndex c.perm ⟨0, by decide⟩) (permIndex c.perm ⟨1, by decide⟩) ij.1 ij.2 then
            (0 : Int)
          else 0) = sumList allPairs8 (fun _ => (0 : Int)) := by
        apply sumList_congr; intro ij _
        cases pairMatch8 (permIndex c.perm ⟨0, by decide⟩) (permIndex c.perm ⟨1, by decide⟩) ij.1 ij.2 <;> rfl
      exact hz.trans (sumList_zero _)
  have hlocs_eq : sumList cert.locs (fun l => sumList allPairs8 (fun ij =>
      if pairMatch8 (permIndex l.perm ⟨0, by decide⟩) (permIndex l.perm ⟨1, by decide⟩) ij.1 ij.2 then
        if (specMeta l.name).2.2.isSome && branchMatchesGraph adj l.name (v (permIndex l.perm ⟨0, by decide⟩)) (v (permIndex l.perm ⟨1, by decide⟩)) then
          evalLocCore z8 g8 l (applyPerm8 l.perm id8)
        else 0
      else 0)) =
      sumList cert.locs (fun l =>
        if (specMeta l.name).2.2.isSome &&
            branchMatchesGraph adj l.name (applyPerm8 l.perm v ⟨0, by decide⟩) (applyPerm8 l.perm v ⟨1, by decide⟩) then
          evalLocCore z8 g8 l (applyPerm8 l.perm id8)
        else 0) := by
    apply sumList_congr; intro l hl
    by_cases hsome : (specMeta l.name).2.2.isSome = true
    · have hne := (hvalid.2.2 l hl).2.2 hsome
      exact hsum_single _ _ hne _
    · have hnone : (specMeta l.name).2.2.isSome = false := Bool.eq_false_iff.mpr hsome
      simp only [hnone, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hz : sumList allPairs8 (fun ij =>
          if pairMatch8 (permIndex l.perm ⟨0, by decide⟩) (permIndex l.perm ⟨1, by decide⟩) ij.1 ij.2 then
            (0 : Int)
          else 0) = sumList allPairs8 (fun _ => (0 : Int)) := by
        apply sumList_congr; intro ij _
        cases pairMatch8 (permIndex l.perm ⟨0, by decide⟩) (permIndex l.perm ⟨1, by decide⟩) ij.1 ij.2 <;> rfl
      exact hz.trans (sumList_zero _)
  rw [hcons_eq, hlocs_eq]

theorem sumBucketMax_hostBuckets_indep (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool)
    (col1 col2 : Fin 8 → Fin 8 → Bool) :
    sumBucketMax (hostBuckets cert g8 col1) = sumBucketMax (hostBuckets cert g8 col2) := by
  unfold hostBuckets
  induction allPairs8 with
  | nil => rfl
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    simp only [List.map_cons, sumBucketMax, bucketMax, ih]

theorem selectedTotal8_le_hostTotal8 {cert : CertData8} (hvalid : CertDataValid cert)
    (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool) (v : Fin 8 → Fin n) :
    selectedTotal8 cert n hn adj v ≤ hostTotal8 cert (graph8Of adj v) := by
  let z0 : Fin n := ⟨0, hn⟩
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  let g8 := graph8Of adj v
  let col : Fin 8 → Fin 8 → Bool := fun i j => chooseC n adj (v i) (v j)
  have hblk : sumList cert.blocks (fun b => evalBlockCore z0 adj b (applyPerm8 b.perm v)) =
      sumList cert.blocks (fun b => evalBlockCore z8 g8 b (applyPerm8 b.perm id8)) := by
    apply sumList_congr; intro b hb
    exact evalBlockCore_pullback z0 adj b (hvalid.1 b hb) v
  have hcons_split : sumList cert.cons (fun c => evalConsSelected z0 adj c v) =
      sumList cert.cons (fun c => if isUnbranched c.name then evalConsCore z8 g8 c (applyPerm8 c.perm id8) else 0) +
      sumList cert.cons (fun c =>
        if (specMeta c.name).2.2.isSome &&
            branchMatchesGraph adj c.name (applyPerm8 c.perm v ⟨0, by decide⟩) (applyPerm8 c.perm v ⟨1, by decide⟩) then
          evalConsCore z8 g8 c (applyPerm8 c.perm id8)
        else 0) := by
    rw [← sumList_add]
    apply sumList_congr; intro c hc
    unfold evalConsSelected isUnbranched branchMatchesGraph
    dsimp only
    rw [evalConsCore_pullback z0 adj c (hvalid.2.1 c hc).1 v]
    cases (specMeta c.name).2.2 with
    | none =>
      change evalConsCore z8 g8 c (applyPerm8 c.perm id8) = evalConsCore z8 g8 c (applyPerm8 c.perm id8) + 0
      rw [Int.add_zero]
    | some b =>
      change (if chooseC n adj (applyPerm8 c.perm v ⟨0, by decide⟩) (applyPerm8 c.perm v ⟨1, by decide⟩) == b then
          evalConsCore z8 g8 c (applyPerm8 c.perm id8) else 0) =
        0 + (if chooseC n adj (applyPerm8 c.perm v ⟨0, by decide⟩) (applyPerm8 c.perm v ⟨1, by decide⟩) == b then
          evalConsCore z8 g8 c (applyPerm8 c.perm id8) else 0)
      rw [Int.zero_add]
  have hlocs_split : sumList cert.locs (fun l => evalLocSelected z0 adj l v) =
      sumList cert.locs (fun l => if isUnbranched l.name then evalLocCore z8 g8 l (applyPerm8 l.perm id8) else 0) +
      sumList cert.locs (fun l =>
        if (specMeta l.name).2.2.isSome &&
            branchMatchesGraph adj l.name (applyPerm8 l.perm v ⟨0, by decide⟩) (applyPerm8 l.perm v ⟨1, by decide⟩) then
          evalLocCore z8 g8 l (applyPerm8 l.perm id8)
        else 0) := by
    rw [← sumList_add]
    apply sumList_congr; intro l hl
    unfold evalLocSelected isUnbranched branchMatchesGraph
    dsimp only
    rw [evalLocCore_pullback z0 adj l (hvalid.2.2 l hl).1 v]
    cases (specMeta l.name).2.2 with
    | none =>
      change evalLocCore z8 g8 l (applyPerm8 l.perm id8) = evalLocCore z8 g8 l (applyPerm8 l.perm id8) + 0
      rw [Int.add_zero]
    | some b =>
      change (if chooseC n adj (applyPerm8 l.perm v ⟨0, by decide⟩) (applyPerm8 l.perm v ⟨1, by decide⟩) == b then
          evalLocCore z8 g8 l (applyPerm8 l.perm id8) else 0) =
        0 + (if chooseC n adj (applyPerm8 l.perm v ⟨0, by decide⟩) (applyPerm8 l.perm v ⟨1, by decide⟩) == b then
          evalLocCore z8 g8 l (applyPerm8 l.perm id8) else 0)
      rw [Int.zero_add]
  have hsel : selectedTotal8 cert n hn adj v =
      hostBase8 cert g8 + sumSelected (hostBuckets cert g8 col) := by
    unfold selectedTotal8 hostBase8
    dsimp only
    rw [hblk, hcons_split, hlocs_split, sumSelected_hostBuckets_eq hvalid v]
    dsimp only [z8, g8, id8]
    omega
  rw [hsel]
  unfold hostTotal8
  rw [sumBucketMax_hostBuckets_indep cert g8 (fun _ _ => false) col]
  exact coherent_pair_bucket_max_dominance (hostBase8 cert g8) (hostBuckets cert g8 col)

/- ========================================================================= -/
/- 7. `sumTuples8` Factorization & Nonnegativity (`W8` With-Replacement)     -/
/- ========================================================================= -/

theorem roleSumList_squares_nonneg {n : Nat} (xs : List (Fin n)) (a : Nat)
    (f : List (Fin n) → Nat) (squares : List (Nat × (Nat → Int))) :
    0 ≤ roleSumList xs a (fun py => roleSumList xs a (fun pz =>
      evalSquaresOnCodes squares (f py) (f pz))) := by
  induction squares with
  | nil =>
    have h0 : ∀ py, roleSumList xs a (fun pz => evalSquaresOnCodes [] (f py) (f pz)) = 0 := by
      intro py
      rw [roleSumList_congr xs a (F := fun pz => evalSquaresOnCodes [] (f py) (f pz)) (G := fun _ => (0 : Int)) (fun _ => rfl),
          roleSumList_const, Int.mul_zero]
    rw [roleSumList_congr xs a h0, roleSumList_const, Int.mul_zero]
    exact Int.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨d, vec⟩
    have hstep : ∀ py, roleSumList xs a (fun pz => evalSquaresOnCodes ((d, vec) :: tl) (f py) (f pz)) =
        roleSumList xs a (fun pz => Int.ofNat d * (vec (f py) * vec (f pz))) +
        roleSumList xs a (fun pz => evalSquaresOnCodes tl (f py) (f pz)) := by
      intro py
      rw [← roleSumList_add]
      exact roleSumList_congr xs a (fun pz => evalSquaresOnCodes_cons d vec tl (f py) (f pz))
    rw [roleSumList_congr xs a hstep, roleSumList_add]
    have hsq : roleSumList xs a (fun py => roleSumList xs a (fun pz => Int.ofNat d * (vec (f py) * vec (f pz)))) =
        Int.ofNat d * (roleSumList xs a (fun p => vec (f p)) * roleSumList xs a (fun p => vec (f p))) := by
      have hpull : ∀ py, roleSumList xs a (fun pz => Int.ofNat d * (vec (f py) * vec (f pz))) =
          Int.ofNat d * roleSumList xs a (fun pz => vec (f py) * vec (f pz)) :=
        fun py => roleSumList_smul_left xs a (Int.ofNat d) _
      rw [roleSumList_congr xs a hpull, roleSumList_smul_left]
      rw [roleSumList_append_prod xs a a (fun p => vec (f p)) (fun p => vec (f p))]
    have hnn_sq : 0 ≤ Int.ofNat d * (roleSumList xs a (fun p => vec (f p)) * roleSumList xs a (fun p => vec (f p))) :=
      Int.mul_nonneg (Int.natCast_nonneg d) (int_sq_nonneg _)
    rw [hsq]
    omega

theorem roleSumList_nonneg_of_len {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) (F : List (Fin n) → Int),
      (∀ ps, ps.length = m → 0 ≤ F ps) → 0 ≤ roleSumList xs m F
  | 0, F, h => h [] rfl
  | m + 1, F, h => by
    simp only [roleSumList]
    apply sumList_nonneg; intro x _
    exact roleSumList_nonneg_of_len xs m (fun rest => F (x :: rest))
      (fun rest hlen => h (x :: rest) (by simp [hlen]))

theorem sliceVec8_prefix0 {n : Nat} (z0 : Fin n) (p1 p2 : List (Fin n))
    (hle : p1.length ≤ 8) :
    sliceVec8 z0 (vec8OfList z0 (p1 ++ p2)) 0 p1.length = p1 := by
  have h := sliceVec8_vec8OfList z0 [] p1 p2 (by simp; exact hle)
  simpa using h

theorem sliceVec8_prefix2 {n : Nat} (z0 : Fin n) (p0 p1 : List (Fin n))
    (hle : p0.length + p1.length ≤ 8) :
    sliceVec8 z0 (vec8OfList z0 (p0 ++ p1)) p0.length p1.length = p1 := by
  have h := sliceVec8_vec8OfList z0 p0 p1 [] hle
  simpa using h

theorem evalTermList_k1_indep_r1 {n : Nat} (adj : Fin n → Fin n → Bool)
    (r0 r1 r1' : Fin n) (roles : Nat → Fin n) (name : HalfName)
    (hk1 : (specMeta name).1 = 1) :
    evalTermList adj r0 r1 roles (spec4N name) = evalTermList adj r0 r1' roles (spec4N name) ∧
    evalTermList adj r0 r1 roles (spec4D name) = evalTermList adj r0 r1' roles (spec4D name) := by
  cases name <;> simp [specMeta] at hk1
  · constructor <;> (simp only [evalTermList, spec4N, spec4D, evalFeature]; simp)
  · constructor
    · simp only [evalTermList, spec4N, evalFeature]; simp
    · simp only [evalTermList, spec4D, evalFeature]; simp

theorem roleSumList_smul_right {n : Nat} (xs : List (Fin n)) :
    ∀ (m : Nat) (F : List (Fin n) → Int) (c : Int),
      roleSumList xs m (fun ps => F ps * c) = roleSumList xs m F * c
  | 0, _, _ => rfl
  | m + 1, F, c => by
    simp only [roleSumList]
    have h1 : ∀ x ∈ xs, roleSumList xs m (fun rest => F (x :: rest) * c) =
        roleSumList xs m (fun rest => F (x :: rest)) * c :=
      fun x _ => roleSumList_smul_right xs m (fun rest => F (x :: rest)) c
    rw [sumList_congr h1, sumList_smul_right]

theorem roleSumList_evalTermList_eq {n : Nat} (adj : Fin n → Fin n → Bool)
    (r0 r1 : Fin n) (name : HalfName) :
    roleSumList (List.finRange n) (specMeta name).2.1 (fun rs =>
      5000 * evalTermList adj r0 r1 (rolesFn r0 rs) (spec4N name) -
      253 * evalTermList adj r0 r1 (rolesFn r0 rs) (spec4D name)) =
    roleGap name n adj r0 r1 := by
  have hsub : ∀ rs,
      5000 * evalTermList adj r0 r1 (rolesFn r0 rs) (spec4N name) -
      253 * evalTermList adj r0 r1 (rolesFn r0 rs) (spec4D name) =
      5000 * evalTermList adj r0 r1 (rolesFn r0 rs) (spec4N name) +
      (-253) * evalTermList adj r0 r1 (rolesFn r0 rs) (spec4D name) := by
    intro rs; omega
  rw [roleSumList_congr _ _ hsub, roleSumList_add, roleSumList_smul_left, roleSumList_smul_left]
  unfold roleGap roleSum4N roleSum4D
  cases name <;> (dsimp only [specMeta]; omega)

theorem evalBlockCore_sum_nonneg (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (b : BlockTerm8) (hb : b.k + 2 * b.a = 8) :
    0 ≤ sumTuples8 n hn (fun v => evalBlockCore ⟨0, hn⟩ adj b (applyPerm8 b.perm v)) := by
  rw [sumTuples8_perm8]
  unfold sumTuples8
  dsimp only
  let z0 : Fin n := ⟨0, hn⟩
  have h8 : 8 = b.k + (b.a + b.a) := by omega
  rw [h8]
  rw [roleSumList_append (List.finRange n) b.k (b.a + b.a)]
  apply roleSumList_nonneg_of_len; intro pk hlenk
  rw [roleSumList_append (List.finRange n) b.a b.a]
  have hcong : roleSumList (List.finRange n) b.a (fun py =>
      roleSumList (List.finRange n) b.a (fun pz =>
        evalBlockCore z0 adj b (vec8OfList z0 (pk ++ (py ++ pz))))) =
      roleSumList (List.finRange n) b.a (fun py =>
      roleSumList (List.finRange n) b.a (fun pz =>
        if inducedCodeLen z0 adj pk b.k == b.typeCode then
          Int.ofNat b.weight * evalSquaresOnCodes b.squares
            (inducedCodeLen z0 adj (pk ++ py) (b.k + b.a))
            (inducedCodeLen z0 adj (pk ++ pz) (b.k + b.a))
        else 0)) := by
    apply roleSumList_len_congr; intro py hleny
    apply roleSumList_len_congr; intro pz hlenz
    unfold evalBlockCore
    have hr : sliceVec8 z0 (vec8OfList z0 (pk ++ (py ++ pz))) 0 b.k = pk := by
      have := sliceVec8_prefix0 z0 pk (py ++ pz) (by rw [hlenk]; omega)
      simpa [hlenk] using this
    have hy : sliceVec8 z0 (vec8OfList z0 (pk ++ (py ++ pz))) b.k b.a = py := by
      have := sliceVec8_vec8OfList z0 pk py pz (by rw [hlenk, hleny]; omega)
      simpa [hlenk, hleny, List.append_assoc] using this
    have hz : sliceVec8 z0 (vec8OfList z0 (pk ++ (py ++ pz))) (b.k + b.a) b.a = pz := by
      have hre : pk ++ (py ++ pz) = (pk ++ py) ++ pz := (List.append_assoc pk py pz).symm
      have := sliceVec8_prefix2 z0 (pk ++ py) pz (by rw [List.length_append, hlenk, hleny]; omega)
      rw [← hre, List.length_append, hlenk, hleny, hlenz] at this
      exact this
    rw [hr, hy, hz]
  rw [hcong]
  by_cases htc : (inducedCodeLen z0 adj pk b.k == b.typeCode) = true
  · simp only [htc, ↓reduceIte]
    have hpull : ∀ py, roleSumList (List.finRange n) b.a (fun pz =>
        Int.ofNat b.weight * evalSquaresOnCodes b.squares
          (inducedCodeLen z0 adj (pk ++ py) (b.k + b.a))
          (inducedCodeLen z0 adj (pk ++ pz) (b.k + b.a))) =
        Int.ofNat b.weight * roleSumList (List.finRange n) b.a (fun pz =>
          evalSquaresOnCodes b.squares
            (inducedCodeLen z0 adj (pk ++ py) (b.k + b.a))
            (inducedCodeLen z0 adj (pk ++ pz) (b.k + b.a))) :=
      fun py => roleSumList_smul_left _ _ _ _
    rw [roleSumList_congr _ _ hpull, roleSumList_smul_left]
    apply Int.mul_nonneg (Int.natCast_nonneg b.weight)
    exact roleSumList_squares_nonneg (List.finRange n) b.a
      (fun p => inducedCodeLen z0 adj (pk ++ p) (b.k + b.a)) b.squares
  · have htcf : (inducedCodeLen z0 adj pk b.k == b.typeCode) = false := by
      cases h : (inducedCodeLen z0 adj pk b.k == b.typeCode) <;> simp_all
    simp only [htcf, Bool.false_eq_true, ↓reduceIte]
    rw [roleSumList_congr _ _ (fun _ => by rw [roleSumList_const, Int.mul_zero]), roleSumList_const, Int.mul_zero]
    exact Int.le_refl 0

private theorem specMeta_k1_none (nm : HalfName) (h : (specMeta nm).1 = 1) :
    (specMeta nm).2.2 = none := by
  revert h; cases nm <;> decide

theorem evalConsSelected_sum_nonneg (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj)
    (hsub : ∀ v : Fin n, 2 * deg n adj v < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000)
    (c : ConsTerm8)
    (hbound : (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8)
    (htc : c.typeCode = (if c.name == .E_mu1 || c.name == .E_mu2 then 1 else 0)) :
    0 ≤ sumTuples8 n hn (evalConsSelected ⟨0, hn⟩ adj c) := by
  unfold evalConsSelected
  dsimp only
  rw [sumTuples8_perm8 n hn c.perm (fun vp =>
    if branchMatchesGraph adj c.name (vp ⟨0, by decide⟩) (vp ⟨1, by decide⟩) then
      evalConsCore ⟨0, hn⟩ adj c vp
    else 0)]
  unfold sumTuples8
  dsimp only
  let z0 : Fin n := ⟨0, hn⟩
  let k := (specMeta c.name).1
  let d := (specMeta c.name).2.1
  let u := 8 - (k + d + c.a)
  have h8 : 8 = k + (d + (c.a + u)) := by omega
  have hsplit : roleSumList (List.finRange n) 8 (fun xs =>
      if branchMatchesGraph adj c.name (vec8OfList ⟨0, hn⟩ xs ⟨0, by decide⟩) (vec8OfList ⟨0, hn⟩ xs ⟨1, by decide⟩) then
        evalConsCore ⟨0, hn⟩ adj c (vec8OfList ⟨0, hn⟩ xs)
      else 0) = roleSumList (List.finRange n) (k + (d + (c.a + u))) (fun xs =>
      if branchMatchesGraph adj c.name (vec8OfList ⟨0, hn⟩ xs ⟨0, by decide⟩) (vec8OfList ⟨0, hn⟩ xs ⟨1, by decide⟩) then
        evalConsCore ⟨0, hn⟩ adj c (vec8OfList ⟨0, hn⟩ xs)
      else 0) := congrArg (fun m => roleSumList (List.finRange n) m _) h8
  rw [hsplit]
  rw [roleSumList_append (List.finRange n) k (d + (c.a + u))]
  apply roleSumList_nonneg_of_len; intro pk hlenk
  have hk_cases : k = 1 ∨ k = 2 := by
    have : (specMeta c.name).1 = 1 ∨ (specMeta c.name).1 = 2 := by cases c.name <;> decide
    exact this
  rcases hk_cases with hk1 | hk2
  · have hpk_ex : ∃ r0, pk = [r0] := by
      rcases pk with _ | ⟨r0, _ | _⟩ <;> simp [hk1] at hlenk
      exact ⟨r0, rfl⟩
    rcases hpk_ex with ⟨r0, rfl⟩
    have hnone : (specMeta c.name).2.2 = none := specMeta_k1_none c.name hk1
    rw [roleSumList_append (List.finRange n) d (c.a + u)]
    have hcong : roleSumList (List.finRange n) d (fun prs =>
        roleSumList (List.finRange n) (c.a + u) (fun pyu =>
          if branchMatchesGraph adj c.name
              (vec8OfList z0 ([r0] ++ (prs ++ pyu)) ⟨0, by decide⟩)
              (vec8OfList z0 ([r0] ++ (prs ++ pyu)) ⟨1, by decide⟩) then
            evalConsCore z0 adj c (vec8OfList z0 ([r0] ++ (prs ++ pyu)))
          else 0)) =
        roleSumList (List.finRange n) d (fun prs =>
        roleSumList (List.finRange n) c.a (fun py =>
        roleSumList (List.finRange n) u (fun _ =>
          if inducedCodeLen z0 adj [r0] k == c.typeCode then
            Int.ofNat c.weight *
              (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N c.name) -
               253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D c.name)) *
              Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0] ++ py) (k + c.a)))
          else 0))) := by
      apply roleSumList_len_congr; intro prs hlenrs
      rw [roleSumList_append (List.finRange n) c.a u]
      apply roleSumList_len_congr; intro py hleny
      apply roleSumList_len_congr; intro pu hlenu
      unfold branchMatchesGraph evalConsCore
      rw [hnone]
      simp only [↓reduceIte]
      have hr : sliceVec8 z0 (vec8OfList z0 ([r0] ++ (prs ++ (py ++ pu)))) 0 k = [r0] := by
        have := sliceVec8_prefix0 z0 [r0] (prs ++ (py ++ pu)) (by dsimp [List.length]; omega)
        simpa [hk1] using this
      have hrs : sliceVec8 z0 (vec8OfList z0 ([r0] ++ (prs ++ (py ++ pu)))) k d = prs := by
        have := sliceVec8_vec8OfList z0 [r0] prs (py ++ pu) (by simp [hlenrs]; omega)
        simpa [hk1, hlenrs, List.append_assoc] using this
      have hy : sliceVec8 z0 (vec8OfList z0 ([r0] ++ (prs ++ (py ++ pu)))) (k + d) c.a = py := by
        have hre : [r0] ++ (prs ++ (py ++ pu)) = ([r0] ++ prs) ++ py ++ pu := by simp [List.append_assoc]
        have hlen1 : ([r0] ++ prs).length = k + d := by simp [hk1, hlenrs]; omega
        rw [hre, ← hlen1, ← hleny]
        exact sliceVec8_vec8OfList z0 ([r0] ++ prs) py pu (by rw [hlen1, hleny]; omega)
      have h0 : vec8OfList z0 ([r0] ++ (prs ++ (py ++ pu))) ⟨0, by decide⟩ = r0 := rfl
      rw [hr, hrs, hy, h0]
      have hind := evalTermList_k1_indep_r1 adj r0
        (vec8OfList z0 ([r0] ++ (prs ++ (py ++ pu))) ⟨1, by decide⟩) r0 (rolesFn r0 prs) c.name hk1
      rw [hind.1, hind.2]
    rw [hcong]
    by_cases hok : (inducedCodeLen z0 adj [r0] k == c.typeCode) = true
    · simp only [hok, ↓reduceIte]
      have hinner : ∀ prs,
          roleSumList (List.finRange n) c.a (fun py =>
            roleSumList (List.finRange n) u (fun _ =>
              Int.ofNat c.weight *
                (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N c.name) -
                 253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D c.name)) *
                Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0] ++ py) (k + c.a))))) =
          (Int.ofNat c.weight *
            (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N c.name) -
             253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D c.name))) *
          (roleSumList (List.finRange n) c.a (fun py =>
            Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0] ++ py) (k + c.a)))) *
           (Int.ofNat (List.finRange n).length ^ u)) := by
        intro prs
        have hu_fn : ∀ py, roleSumList (List.finRange n) u (fun _ =>
            Int.ofNat c.weight *
              (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N c.name) -
               253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D c.name)) *
              Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0] ++ py) (k + c.a)))) =
            (Int.ofNat c.weight *
              (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N c.name) -
               253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D c.name))) *
            (Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0] ++ py) (k + c.a))) *
             (Int.ofNat (List.finRange n).length ^ u)) := by
          intro py
          rw [roleSumList_const, Int.mul_comm (Int.ofNat (List.finRange n).length ^ u) _, Int.mul_assoc (Int.ofNat _ * _) _ _]
        rw [roleSumList_congr _ _ hu_fn, roleSumList_smul_left]
        have hright : roleSumList (List.finRange n) c.a (fun py =>
            Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0] ++ py) (k + c.a))) *
            (Int.ofNat (List.finRange n).length ^ u)) =
            roleSumList (List.finRange n) c.a (fun py =>
              Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0] ++ py) (k + c.a)))) *
            (Int.ofNat (List.finRange n).length ^ u) :=
          roleSumList_smul_right (List.finRange n) c.a _ _
        rw [hright]
      rw [roleSumList_congr _ _ hinner, roleSumList_smul_right, roleSumList_smul_left, roleSumList_evalTermList_eq]
      have hgap_nn : 0 ≤ roleGap c.name n adj r0 r0 := by
        apply roleGap_nonneg_of_valid adj h_symm h_tf hn hsub hnolow c.name r0 r0
        · intro hadj
          dsimp only [k] at hk1
          cases hadj with
          | inl h => rw [h] at hk1; cases hk1
          | inr h => rw [h] at hk1; cases hk1
        · rw [hnone]; trivial
      have hlam_nn : 0 ≤ roleSumList (List.finRange n) c.a (fun py =>
          Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0] ++ py) (k + c.a)))) :=
        roleSumList_nonneg _ _ _ (fun _ => Int.natCast_nonneg _)
      have hpow_nn : 0 ≤ Int.ofNat (List.finRange n).length ^ u :=
        Int.le_of_lt (int_pow_pos (by rw [List.length_finRange]; change 0 < (n : Int); omega) u)
      exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hgap_nn) (Int.mul_nonneg hlam_nn hpow_nn)
    · have hokf : (inducedCodeLen z0 adj [r0] k == c.typeCode) = false := by
        cases h : (inducedCodeLen z0 adj [r0] k == c.typeCode) <;> simp_all
      rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
        rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
          rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by simp [hokf]), roleSumList_const, Int.mul_zero]),
          roleSumList_const, Int.mul_zero]),
        roleSumList_const, Int.mul_zero]
      exact Int.le_refl 0
  · have hpk_ex : ∃ r0 r1, pk = [r0, r1] := by
      rcases pk with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩ <;> simp [hk2] at hlenk
      exact ⟨r0, r1, rfl⟩
    rcases hpk_ex with ⟨r0, r1, rfl⟩
    rw [roleSumList_append (List.finRange n) d (c.a + u)]
    have hcong : roleSumList (List.finRange n) d (fun prs =>
        roleSumList (List.finRange n) (c.a + u) (fun pyu =>
          if branchMatchesGraph adj c.name
              (vec8OfList z0 ([r0, r1] ++ (prs ++ pyu)) ⟨0, by decide⟩)
              (vec8OfList z0 ([r0, r1] ++ (prs ++ pyu)) ⟨1, by decide⟩) then
            evalConsCore z0 adj c (vec8OfList z0 ([r0, r1] ++ (prs ++ pyu)))
          else 0)) =
        roleSumList (List.finRange n) d (fun prs =>
        roleSumList (List.finRange n) c.a (fun py =>
        roleSumList (List.finRange n) u (fun _ =>
          if branchMatchesGraph adj c.name r0 r1 && (inducedCodeLen z0 adj [r0, r1] k == c.typeCode) then
            Int.ofNat c.weight *
              (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N c.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D c.name)) *
              Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + c.a)))
          else 0))) := by
      apply roleSumList_len_congr; intro prs hlenrs
      rw [roleSumList_append (List.finRange n) c.a u]
      apply roleSumList_len_congr; intro py hleny
      apply roleSumList_len_congr; intro pu hlenu
      unfold evalConsCore
      dsimp only
      have hr : sliceVec8 z0 (vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ pu)))) 0 k = [r0, r1] := by
        have := sliceVec8_prefix0 z0 [r0, r1] (prs ++ (py ++ pu)) (by dsimp [List.length]; omega)
        simpa [hk2] using this
      have hrs : sliceVec8 z0 (vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ pu)))) k d = prs := by
        have := sliceVec8_vec8OfList z0 [r0, r1] prs (py ++ pu) (by simp [hlenrs]; omega)
        simpa [hk2, hlenrs, List.append_assoc] using this
      have hy : sliceVec8 z0 (vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ pu)))) (k + d) c.a = py := by
        have hre : [r0, r1] ++ (prs ++ (py ++ pu)) = ([r0, r1] ++ prs) ++ py ++ pu := by simp [List.append_assoc]
        have hlen1 : ([r0, r1] ++ prs).length = k + d := by simp [hk2, hlenrs]; omega
        rw [hre, ← hlen1, ← hleny]
        exact sliceVec8_vec8OfList z0 ([r0, r1] ++ prs) py pu (by rw [hlen1, hleny]; omega)
      have h0 : vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ pu))) ⟨0, by decide⟩ = r0 := rfl
      have h1 : vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ pu))) ⟨1, by decide⟩ = r1 := rfl
      rw [hr, hrs, hy, h0, h1]
      cases branchMatchesGraph adj c.name r0 r1 <;> simp [k]
    rw [hcong]
    by_cases hok : (branchMatchesGraph adj c.name r0 r1 && (inducedCodeLen z0 adj [r0, r1] k == c.typeCode)) = true
    · simp only [hok, ↓reduceIte]
      have hbr : branchMatchesGraph adj c.name r0 r1 = true := (Bool.and_eq_true _ _ |>.mp hok).1
      have hcode : (inducedCodeLen z0 adj [r0, r1] k == c.typeCode) = true := (Bool.and_eq_true _ _ |>.mp hok).2
      have hinner : ∀ prs,
          roleSumList (List.finRange n) c.a (fun py =>
            roleSumList (List.finRange n) u (fun _ =>
              Int.ofNat c.weight *
                (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N c.name) -
                 253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D c.name)) *
                Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + c.a))))) =
          (Int.ofNat c.weight *
            (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N c.name) -
             253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D c.name))) *
          (roleSumList (List.finRange n) c.a (fun py =>
            Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + c.a)))) *
           (Int.ofNat (List.finRange n).length ^ u)) := by
        intro prs
        have hu_fn : ∀ py, roleSumList (List.finRange n) u (fun _ =>
            Int.ofNat c.weight *
              (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N c.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D c.name)) *
              Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + c.a)))) =
            (Int.ofNat c.weight *
              (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N c.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D c.name))) *
            (Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + c.a))) *
             (Int.ofNat (List.finRange n).length ^ u)) := by
          intro py
          rw [roleSumList_const, Int.mul_comm (Int.ofNat (List.finRange n).length ^ u) _, Int.mul_assoc (Int.ofNat _ * _) _ _]
        rw [roleSumList_congr _ _ hu_fn, roleSumList_smul_left, roleSumList_smul_right]
      rw [roleSumList_congr _ _ hinner, roleSumList_smul_right, roleSumList_smul_left, roleSumList_evalTermList_eq]
      have hgap_nn : 0 ≤ roleGap c.name n adj r0 r1 := by
        apply roleGap_nonneg_of_valid adj h_symm h_tf hn hsub hnolow c.name r0 r1
        · intro hadj
          have h1tc : c.typeCode = 1 := by
            rcases hadj with he1 | he2
            · simp [htc, he1]
            · simp [htc, he2]
          have hlen_eq : inducedCodeLen z0 adj [r0, r1] 2 = 1 := by
            simpa [hk2, h1tc] using hcode
          exact inducedCodeLen_2_eq_1_adj z0 adj r0 r1 hlen_eq
        · unfold branchMatchesGraph at hbr
          cases hsp : (specMeta c.name).2.2 with
          | none => trivial
          | some b =>
            rw [hsp] at hbr
            have hb_eq : chooseC n adj r0 r1 = b := by simpa using hbr
            cases b
            · exact chooseC_false_spec hb_eq
            · exact chooseC_true_spec hb_eq
      have hlam_nn : 0 ≤ roleSumList (List.finRange n) c.a (fun py =>
          Int.ofNat (c.lam (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + c.a)))) :=
        roleSumList_nonneg _ _ _ (fun _ => Int.natCast_nonneg _)
      have hpow_nn : 0 ≤ Int.ofNat (List.finRange n).length ^ u :=
        Int.le_of_lt (int_pow_pos (by rw [List.length_finRange]; change 0 < (n : Int); omega) u)
      exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hgap_nn) (Int.mul_nonneg hlam_nn hpow_nn)
    · have hokf : (branchMatchesGraph adj c.name r0 r1 && (inducedCodeLen z0 adj [r0, r1] k == c.typeCode)) = false := by
        cases h : (branchMatchesGraph adj c.name r0 r1 && (inducedCodeLen z0 adj [r0, r1] k == c.typeCode)) <;> simp_all
      rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
        rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
          rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by simp [hokf]), roleSumList_const, Int.mul_zero]),
          roleSumList_const, Int.mul_zero]),
        roleSumList_const, Int.mul_zero]
      exact Int.le_refl 0

theorem evalLocSelected_sum_nonneg (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj)
    (hsub : ∀ v : Fin n, 2 * deg n adj v < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000)
    (l : LocTerm8)
    (hbound : (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8)
    (htc : l.typeCode = (if l.name == .E_mu1 || l.name == .E_mu2 then 1 else 0)) :
    0 ≤ sumTuples8 n hn (evalLocSelected ⟨0, hn⟩ adj l) := by
  unfold evalLocSelected
  dsimp only
  rw [sumTuples8_perm8 n hn l.perm (fun vp =>
    if branchMatchesGraph adj l.name (vp ⟨0, by decide⟩) (vp ⟨1, by decide⟩) then
      evalLocCore ⟨0, hn⟩ adj l vp
    else 0)]
  unfold sumTuples8
  dsimp only
  let z0 : Fin n := ⟨0, hn⟩
  let k := (specMeta l.name).1
  let d := (specMeta l.name).2.1
  let u := 8 - (k + d + 2 * l.a)
  have h8 : 8 = k + (d + (l.a + (l.a + u))) := by omega
  have hsplit : roleSumList (List.finRange n) 8 (fun xs =>
      if branchMatchesGraph adj l.name (vec8OfList ⟨0, hn⟩ xs ⟨0, by decide⟩) (vec8OfList ⟨0, hn⟩ xs ⟨1, by decide⟩) then
        evalLocCore ⟨0, hn⟩ adj l (vec8OfList ⟨0, hn⟩ xs)
      else 0) = roleSumList (List.finRange n) (k + (d + (l.a + (l.a + u)))) (fun xs =>
      if branchMatchesGraph adj l.name (vec8OfList ⟨0, hn⟩ xs ⟨0, by decide⟩) (vec8OfList ⟨0, hn⟩ xs ⟨1, by decide⟩) then
        evalLocCore ⟨0, hn⟩ adj l (vec8OfList ⟨0, hn⟩ xs)
      else 0) := congrArg (fun m => roleSumList (List.finRange n) m _) h8
  rw [hsplit]
  rw [roleSumList_append (List.finRange n) k (d + (l.a + (l.a + u)))]
  apply roleSumList_nonneg_of_len; intro pk hlenk
  have hk_cases : k = 1 ∨ k = 2 := by
    have : (specMeta l.name).1 = 1 ∨ (specMeta l.name).1 = 2 := by cases l.name <;> decide
    exact this
  rcases hk_cases with hk1 | hk2
  · have hpk_ex : ∃ r0, pk = [r0] := by
      rcases pk with _ | ⟨r0, _ | _⟩ <;> simp [hk1] at hlenk
      exact ⟨r0, rfl⟩
    rcases hpk_ex with ⟨r0, rfl⟩
    have hnone : (specMeta l.name).2.2 = none := specMeta_k1_none l.name hk1
    rw [roleSumList_append (List.finRange n) d (l.a + (l.a + u))]
    have hcong : roleSumList (List.finRange n) d (fun prs =>
        roleSumList (List.finRange n) (l.a + (l.a + u)) (fun pyzu =>
          if branchMatchesGraph adj l.name
              (vec8OfList z0 ([r0] ++ (prs ++ pyzu)) ⟨0, by decide⟩)
              (vec8OfList z0 ([r0] ++ (prs ++ pyzu)) ⟨1, by decide⟩) then
            evalLocCore z0 adj l (vec8OfList z0 ([r0] ++ (prs ++ pyzu)))
          else 0)) =
        roleSumList (List.finRange n) d (fun prs =>
        roleSumList (List.finRange n) l.a (fun py =>
        roleSumList (List.finRange n) l.a (fun pz =>
        roleSumList (List.finRange n) u (fun _ =>
          if inducedCodeLen z0 adj [r0] k == l.typeCode then
            Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D l.name)) *
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0] ++ pz) (k + l.a))
          else 0)))) := by
      apply roleSumList_len_congr; intro prs hlenrs
      rw [roleSumList_append (List.finRange n) l.a (l.a + u)]
      apply roleSumList_len_congr; intro py hleny
      rw [roleSumList_append (List.finRange n) l.a u]
      apply roleSumList_len_congr; intro pz hlenz
      apply roleSumList_len_congr; intro pu hlenu
      unfold branchMatchesGraph evalLocCore
      rw [hnone]
      simp only [↓reduceIte]
      have hr : sliceVec8 z0 (vec8OfList z0 ([r0] ++ (prs ++ (py ++ (pz ++ pu))))) 0 k = [r0] := by
        have := sliceVec8_prefix0 z0 [r0] (prs ++ (py ++ (pz ++ pu))) (by dsimp [List.length]; omega)
        simpa [hk1] using this
      have hrs : sliceVec8 z0 (vec8OfList z0 ([r0] ++ (prs ++ (py ++ (pz ++ pu))))) k d = prs := by
        have := sliceVec8_vec8OfList z0 [r0] prs (py ++ (pz ++ pu)) (by simp [hlenrs]; omega)
        simpa [hk1, hlenrs, List.append_assoc] using this
      have hy : sliceVec8 z0 (vec8OfList z0 ([r0] ++ (prs ++ (py ++ (pz ++ pu))))) (k + d) l.a = py := by
        have hre : [r0] ++ (prs ++ (py ++ (pz ++ pu))) = ([r0] ++ prs) ++ py ++ (pz ++ pu) := by simp [List.append_assoc]
        have hlen1 : ([r0] ++ prs).length = k + d := by simp [hk1, hlenrs]; omega
        rw [hre, ← hlen1, ← hleny]
        exact sliceVec8_vec8OfList z0 ([r0] ++ prs) py (pz ++ pu) (by rw [hlen1, hleny]; omega)
      have hz : sliceVec8 z0 (vec8OfList z0 ([r0] ++ (prs ++ (py ++ (pz ++ pu))))) (k + d + l.a) l.a = pz := by
        have hre : [r0] ++ (prs ++ (py ++ (pz ++ pu))) = ([r0] ++ prs ++ py) ++ pz ++ pu := by simp [List.append_assoc]
        have hlen1 : ([r0] ++ prs ++ py).length = k + d + l.a := by simp [hk1, hlenrs, hleny]; omega
        rw [hre, ← hlen1, ← hlenz]
        exact sliceVec8_vec8OfList z0 ([r0] ++ prs ++ py) pz pu (by rw [hlen1, hlenz]; omega)
      have h0 : vec8OfList z0 ([r0] ++ (prs ++ (py ++ (pz ++ pu)))) ⟨0, by decide⟩ = r0 := rfl
      rw [hr, hrs, hy, hz, h0]
      have hind := evalTermList_k1_indep_r1 adj r0
        (vec8OfList z0 ([r0] ++ (prs ++ (py ++ (pz ++ pu)))) ⟨1, by decide⟩) r0 (rolesFn r0 prs) l.name hk1
      rw [hind.1, hind.2]
    rw [hcong]
    by_cases hok : (inducedCodeLen z0 adj [r0] k == l.typeCode) = true
    · simp only [hok, ↓reduceIte]
      have hinner : ∀ prs,
          roleSumList (List.finRange n) l.a (fun py =>
          roleSumList (List.finRange n) l.a (fun pz =>
          roleSumList (List.finRange n) u (fun _ =>
            Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D l.name)) *
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0] ++ pz) (k + l.a))))) =
          (Int.ofNat l.weight *
            (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N l.name) -
             253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D l.name))) *
          (roleSumList (List.finRange n) l.a (fun py =>
            roleSumList (List.finRange n) l.a (fun pz =>
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0] ++ pz) (k + l.a)))) *
           (Int.ofNat (List.finRange n).length ^ u)) := by
        intro prs
        have hu_fn : ∀ py pz, roleSumList (List.finRange n) u (fun _ =>
            Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D l.name)) *
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0] ++ pz) (k + l.a))) =
            (Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D l.name))) *
            (evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0] ++ pz) (k + l.a)) *
             (Int.ofNat (List.finRange n).length ^ u)) := by
          intro py pz
          rw [roleSumList_const, Int.mul_comm (Int.ofNat (List.finRange n).length ^ u) _, Int.mul_assoc (Int.ofNat _ * _) _ _]
        have h1 : ∀ py, roleSumList (List.finRange n) l.a (fun pz =>
            roleSumList (List.finRange n) u (fun _ =>
              Int.ofNat l.weight *
                (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N l.name) -
                 253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D l.name)) *
                evalSquaresOnCodes l.squares
                  (inducedCodeLen z0 adj ([r0] ++ py) (k + l.a))
                  (inducedCodeLen z0 adj ([r0] ++ pz) (k + l.a)))) =
            (Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r0 (rolesFn r0 prs) (spec4D l.name))) *
            (roleSumList (List.finRange n) l.a (fun pz =>
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0] ++ pz) (k + l.a))) *
             (Int.ofNat (List.finRange n).length ^ u)) := by
          intro py
          rw [roleSumList_congr _ _ (hu_fn py), roleSumList_smul_left, roleSumList_smul_right]
        rw [roleSumList_congr _ _ h1, roleSumList_smul_left, roleSumList_smul_right]
      rw [roleSumList_congr _ _ hinner, roleSumList_smul_right, roleSumList_smul_left, roleSumList_evalTermList_eq]
      have hgap_nn : 0 ≤ roleGap l.name n adj r0 r0 := by
        apply roleGap_nonneg_of_valid adj h_symm h_tf hn hsub hnolow l.name r0 r0
        · intro hadj
          dsimp only [k] at hk1
          cases hadj with
          | inl h => rw [h] at hk1; cases hk1
          | inr h => rw [h] at hk1; cases hk1
        · rw [hnone]; trivial
      have hsq_nn := roleSumList_squares_nonneg (List.finRange n) l.a
        (fun p => inducedCodeLen z0 adj ([r0] ++ p) (k + l.a)) l.squares
      have hpow_nn : 0 ≤ Int.ofNat (List.finRange n).length ^ u :=
        Int.le_of_lt (int_pow_pos (by rw [List.length_finRange]; change 0 < (n : Int); omega) u)
      exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hgap_nn) (Int.mul_nonneg hsq_nn hpow_nn)
    · have hokf : (inducedCodeLen z0 adj [r0] k == l.typeCode) = false := by
        cases h : (inducedCodeLen z0 adj [r0] k == l.typeCode) <;> simp_all
      rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
        rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
          rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
            rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by simp [hokf]), roleSumList_const, Int.mul_zero]),
            roleSumList_const, Int.mul_zero]),
          roleSumList_const, Int.mul_zero]),
        roleSumList_const, Int.mul_zero]
      exact Int.le_refl 0
  · have hpk_ex : ∃ r0 r1, pk = [r0, r1] := by
      rcases pk with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩ <;> simp [hk2] at hlenk
      exact ⟨r0, r1, rfl⟩
    rcases hpk_ex with ⟨r0, r1, rfl⟩
    rw [roleSumList_append (List.finRange n) d (l.a + (l.a + u))]
    have hcong : roleSumList (List.finRange n) d (fun prs =>
        roleSumList (List.finRange n) (l.a + (l.a + u)) (fun pyzu =>
          if branchMatchesGraph adj l.name
              (vec8OfList z0 ([r0, r1] ++ (prs ++ pyzu)) ⟨0, by decide⟩)
              (vec8OfList z0 ([r0, r1] ++ (prs ++ pyzu)) ⟨1, by decide⟩) then
            evalLocCore z0 adj l (vec8OfList z0 ([r0, r1] ++ (prs ++ pyzu)))
          else 0)) =
        roleSumList (List.finRange n) d (fun prs =>
        roleSumList (List.finRange n) l.a (fun py =>
        roleSumList (List.finRange n) l.a (fun pz =>
        roleSumList (List.finRange n) u (fun _ =>
          if branchMatchesGraph adj l.name r0 r1 && (inducedCodeLen z0 adj [r0, r1] k == l.typeCode) then
            Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D l.name)) *
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0, r1] ++ pz) (k + l.a))
          else 0)))) := by
      apply roleSumList_len_congr; intro prs hlenrs
      rw [roleSumList_append (List.finRange n) l.a (l.a + u)]
      apply roleSumList_len_congr; intro py hleny
      rw [roleSumList_append (List.finRange n) l.a u]
      apply roleSumList_len_congr; intro pz hlenz
      apply roleSumList_len_congr; intro pu hlenu
      unfold evalLocCore
      dsimp only
      have hr : sliceVec8 z0 (vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ (pz ++ pu))))) 0 k = [r0, r1] := by
        have := sliceVec8_prefix0 z0 [r0, r1] (prs ++ (py ++ (pz ++ pu))) (by dsimp [List.length]; omega)
        simpa [hk2] using this
      have hrs : sliceVec8 z0 (vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ (pz ++ pu))))) k d = prs := by
        have := sliceVec8_vec8OfList z0 [r0, r1] prs (py ++ (pz ++ pu)) (by simp [hlenrs]; omega)
        simpa [hk2, hlenrs, List.append_assoc] using this
      have hy : sliceVec8 z0 (vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ (pz ++ pu))))) (k + d) l.a = py := by
        have hre : [r0, r1] ++ (prs ++ (py ++ (pz ++ pu))) = ([r0, r1] ++ prs) ++ py ++ (pz ++ pu) := by simp [List.append_assoc]
        have hlen1 : ([r0, r1] ++ prs).length = k + d := by simp [hk2, hlenrs]; omega
        rw [hre, ← hlen1, ← hleny]
        exact sliceVec8_vec8OfList z0 ([r0, r1] ++ prs) py (pz ++ pu) (by rw [hlen1, hleny]; omega)
      have hz : sliceVec8 z0 (vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ (pz ++ pu))))) (k + d + l.a) l.a = pz := by
        have hre : [r0, r1] ++ (prs ++ (py ++ (pz ++ pu))) = ([r0, r1] ++ prs ++ py) ++ pz ++ pu := by simp [List.append_assoc]
        have hlen1 : ([r0, r1] ++ prs ++ py).length = k + d + l.a := by simp [hk2, hlenrs, hleny]; omega
        rw [hre, ← hlen1, ← hlenz]
        exact sliceVec8_vec8OfList z0 ([r0, r1] ++ prs ++ py) pz pu (by rw [hlen1, hlenz]; omega)
      have h0 : vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ (pz ++ pu)))) ⟨0, by decide⟩ = r0 := rfl
      have h1 : vec8OfList z0 ([r0, r1] ++ (prs ++ (py ++ (pz ++ pu)))) ⟨1, by decide⟩ = r1 := rfl
      rw [hr, hrs, hy, hz, h0, h1]
      cases branchMatchesGraph adj l.name r0 r1 <;> simp [k]
    rw [hcong]
    by_cases hok : (branchMatchesGraph adj l.name r0 r1 && (inducedCodeLen z0 adj [r0, r1] k == l.typeCode)) = true
    · simp only [hok, ↓reduceIte]
      have hbr : branchMatchesGraph adj l.name r0 r1 = true := (Bool.and_eq_true _ _ |>.mp hok).1
      have hcode : (inducedCodeLen z0 adj [r0, r1] k == l.typeCode) = true := (Bool.and_eq_true _ _ |>.mp hok).2
      have hinner : ∀ prs,
          roleSumList (List.finRange n) l.a (fun py =>
          roleSumList (List.finRange n) l.a (fun pz =>
          roleSumList (List.finRange n) u (fun _ =>
            Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D l.name)) *
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0, r1] ++ pz) (k + l.a))))) =
          (Int.ofNat l.weight *
            (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N l.name) -
             253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D l.name))) *
          (roleSumList (List.finRange n) l.a (fun py =>
            roleSumList (List.finRange n) l.a (fun pz =>
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0, r1] ++ pz) (k + l.a)))) *
           (Int.ofNat (List.finRange n).length ^ u)) := by
        intro prs
        have hu_fn : ∀ py pz, roleSumList (List.finRange n) u (fun _ =>
            Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D l.name)) *
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0, r1] ++ pz) (k + l.a))) =
            (Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D l.name))) *
            (evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0, r1] ++ pz) (k + l.a)) *
             (Int.ofNat (List.finRange n).length ^ u)) := by
          intro py pz
          rw [roleSumList_const, Int.mul_comm (Int.ofNat (List.finRange n).length ^ u) _, Int.mul_assoc (Int.ofNat _ * _) _ _]
        have h1 : ∀ py, roleSumList (List.finRange n) l.a (fun pz =>
            roleSumList (List.finRange n) u (fun _ =>
              Int.ofNat l.weight *
                (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N l.name) -
                 253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D l.name)) *
                evalSquaresOnCodes l.squares
                  (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + l.a))
                  (inducedCodeLen z0 adj ([r0, r1] ++ pz) (k + l.a)))) =
            (Int.ofNat l.weight *
              (5000 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4N l.name) -
               253 * evalTermList adj r0 r1 (rolesFn r0 prs) (spec4D l.name))) *
            (roleSumList (List.finRange n) l.a (fun pz =>
              evalSquaresOnCodes l.squares
                (inducedCodeLen z0 adj ([r0, r1] ++ py) (k + l.a))
                (inducedCodeLen z0 adj ([r0, r1] ++ pz) (k + l.a))) *
             (Int.ofNat (List.finRange n).length ^ u)) := by
          intro py
          rw [roleSumList_congr _ _ (hu_fn py), roleSumList_smul_left, roleSumList_smul_right]
        rw [roleSumList_congr _ _ h1, roleSumList_smul_left, roleSumList_smul_right]
      rw [roleSumList_congr _ _ hinner, roleSumList_smul_right, roleSumList_smul_left, roleSumList_evalTermList_eq]
      have hgap_nn : 0 ≤ roleGap l.name n adj r0 r1 := by
        apply roleGap_nonneg_of_valid adj h_symm h_tf hn hsub hnolow l.name r0 r1
        · intro hadj
          have h1tc : l.typeCode = 1 := by
            rcases hadj with he1 | he2
            · simp [htc, he1]
            · simp [htc, he2]
          have hlen_eq : inducedCodeLen z0 adj [r0, r1] 2 = 1 := by
            simpa [hk2, h1tc] using hcode
          exact inducedCodeLen_2_eq_1_adj z0 adj r0 r1 hlen_eq
        · unfold branchMatchesGraph at hbr
          cases hsp : (specMeta l.name).2.2 with
          | none => trivial
          | some b =>
            rw [hsp] at hbr
            have hb_eq : chooseC n adj r0 r1 = b := by simpa using hbr
            cases b
            · exact chooseC_false_spec hb_eq
            · exact chooseC_true_spec hb_eq
      have hsq_nn := roleSumList_squares_nonneg (List.finRange n) l.a
        (fun p => inducedCodeLen z0 adj ([r0, r1] ++ p) (k + l.a)) l.squares
      have hpow_nn : 0 ≤ Int.ofNat (List.finRange n).length ^ u :=
        Int.le_of_lt (int_pow_pos (by rw [List.length_finRange]; change 0 < (n : Int); omega) u)
      exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hgap_nn) (Int.mul_nonneg hsq_nn hpow_nn)
    · have hokf : (branchMatchesGraph adj l.name r0 r1 && (inducedCodeLen z0 adj [r0, r1] k == l.typeCode)) = false := by
        cases h : (branchMatchesGraph adj l.name r0 r1 && (inducedCodeLen z0 adj [r0, r1] k == l.typeCode)) <;> simp_all
      rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
        rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
          rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by
            rw [roleSumList_congr _ _ (G := fun _ => (0 : Int)) (fun _ => by simp [hokf]), roleSumList_const, Int.mul_zero]),
            roleSumList_const, Int.mul_zero]),
          roleSumList_const, Int.mul_zero]),
        roleSumList_const, Int.mul_zero]
      exact Int.le_refl 0

theorem selectedTotal8_sum_nonneg {cert : CertData8} (hvalid : CertDataValid cert)
    (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj)
    (hsub : ∀ v : Fin n, 2 * deg n adj v < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ sumTuples8 n hn (selectedTotal8 cert n hn adj) := by
  unfold selectedTotal8
  rw [sumTuples8_add, sumTuples8_add]
  have h1 : 0 ≤ sumTuples8 n hn (fun v => sumList cert.blocks (fun b => evalBlockCore ⟨0, hn⟩ adj b (applyPerm8 b.perm v))) := by
    have hb_valid : ∀ b ∈ cert.blocks, b.k + 2 * b.a = 8 := hvalid.1
    generalize cert.blocks = bs0 at hb_valid
    induction bs0 with
    | nil => unfold sumTuples8; simp only [sumList]; rw [roleSumList_const, Int.mul_zero]; omega
    | cons b bs ih =>
      simp only [sumList]
      rw [sumTuples8_add]
      have hb := evalBlockCore_sum_nonneg n hn adj b (hb_valid b (List.Mem.head bs))
      have hbs := ih (fun x hx => hb_valid x (List.Mem.tail b hx))
      omega
  have h2 : 0 ≤ sumTuples8 n hn (fun v => sumList cert.cons (fun c => evalConsSelected ⟨0, hn⟩ adj c v)) := by
    have hc_valid : ∀ c ∈ cert.cons,
        (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8 ∧
        c.typeCode = (if c.name == .E_mu1 || c.name == .E_mu2 then 1 else 0) ∧
        ((specMeta c.name).2.2.isSome →
          permIndex c.perm ⟨0, by decide⟩ ≠ permIndex c.perm ⟨1, by decide⟩) := hvalid.2.1
    generalize cert.cons = cs0 at hc_valid
    induction cs0 with
    | nil => unfold sumTuples8; simp only [sumList]; rw [roleSumList_const, Int.mul_zero]; omega
    | cons c cs ih =>
      simp only [sumList]
      rw [sumTuples8_add]
      have hc0 := hc_valid c (List.Mem.head cs)
      have hc := evalConsSelected_sum_nonneg n hn adj h_symm h_tf hsub hnolow c hc0.1 hc0.2.1
      have hcs := ih (fun x hx => hc_valid x (List.Mem.tail c hx))
      omega
  have h3 : 0 ≤ sumTuples8 n hn (fun v => sumList cert.locs (fun l => evalLocSelected ⟨0, hn⟩ adj l v)) := by
    have hl_valid : ∀ l ∈ cert.locs,
        (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8 ∧
        l.typeCode = (if l.name == .E_mu1 || l.name == .E_mu2 then 1 else 0) ∧
        ((specMeta l.name).2.2.isSome →
          permIndex l.perm ⟨0, by decide⟩ ≠ permIndex l.perm ⟨1, by decide⟩) := hvalid.2.2
    generalize cert.locs = ls0 at hl_valid
    induction ls0 with
    | nil => unfold sumTuples8; simp only [sumList]; rw [roleSumList_const, Int.mul_zero]; omega
    | cons l ls ih =>
      simp only [sumList]
      rw [sumTuples8_add]
      have hl0 := hl_valid l (List.Mem.head ls)
      have hl := evalLocSelected_sum_nonneg n hn adj h_symm h_tf hsub hnolow l hl0.1 hl0.2.1
      have hls := ih (fun x hx => hl_valid x (List.Mem.tail l hx))
      omega
  omega

/-- Direct Wiseman with-replacement `Fin 8 → V` contradiction (`W8`, zero blowup). -/
theorem with_replacement_contradiction {cert : CertData8} (hvalid : CertDataValid cert)
    (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_irrefl : IsIrrefl n adj) (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj)
    (hsub : ∀ v : Fin n, 2 * deg n adj v < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000)
    (hcert_neg : ∀ g8 : Fin 8 → Fin 8 → Bool,
      IsIrrefl 8 g8 → IsSymm 8 g8 → IsTriFree 8 g8 → hostTotal8 cert g8 < 0) :
    False := by
  have hge : 0 ≤ sumTuples8 n hn (selectedTotal8 cert n hn adj) :=
    selectedTotal8_sum_nonneg hvalid n hn adj h_symm h_tf hsub hnolow
  have hle : sumTuples8 n hn (selectedTotal8 cert n hn adj) ≤
      sumTuples8 n hn (fun v => hostTotal8 cert (graph8Of adj v)) :=
    sumTuples8_le n hn _ _ (fun v => selectedTotal8_le_hostTotal8 hvalid n hn adj v)
  have hlt : sumTuples8 n hn (fun v => hostTotal8 cert (graph8Of adj v)) < 0 :=
    sumTuples8_neg_of_all_neg n hn _ (fun v =>
      hcert_neg (graph8Of adj v) (graph8Of_irrefl h_irrefl v) (graph8Of_symm h_symm v) (graph8Of_triFree h_tf v))
  omega

end Erdos128

end
