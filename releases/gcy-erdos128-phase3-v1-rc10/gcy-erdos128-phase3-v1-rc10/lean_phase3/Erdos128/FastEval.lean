module

public import Erdos128.FastEvalCore

@[expose] public section

namespace Erdos128

/-!
# Kernel-Fast Algebraic Evaluator (`FastEval`) for `Erdos128` Phase 3

Proves `fastHostTotal8S8 fc g8 = hostTotal8S8 fc.toCertData8 g8` from proved algebraic identities:
1. `sumPermStep` decomposition into unordered subsets via `sumPermStep_eq_sumList_subsetsWithRem`
   and `sumPermStep_eq_fact_mul_subsetsWithRem`.
2. Prefix-pruned `TrieMap` traversal (`foldPermTrie` + `stepTrie`) + global `PairTrie` +
   `evalFactoredSOS` for `FastBlock`s.
3. Edge-pruned `fastRoleGapSum` + `subsetsWithRem` for `FastCons` and `PairTrie` + `evalFactoredSOS`
   for `FastLoc`s.
4. Direct 2-root filtering (`[i, j]` and `[j, i]`) for `pairBucketCS8` and `pairBucketNS8`.
-/

/- ========================================================================= -/
/- 1. Basic `sumList`, `sumS8`, `sliceVec8`, and `sumPermStep` Helpers        -/
/- ========================================================================= -/

theorem sumList_smul {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumList xs (fun x => c * f x) = c * sumList xs f := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList]
    rw [ih, Int.mul_add]

theorem sumList_append {α : Type} (xs ys : List α) (f : α → Int) :
    sumList (xs ++ ys) f = sumList xs f + sumList ys f := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.cons_append, sumList]
    rw [ih]
    omega

theorem sumList_ite_eq {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (hnod : xs.Nodup) (x0 : α) (f : α → Int) :
    sumList xs (fun x => if (x == x0) = true then f x else 0) =
      if x0 ∈ xs then f x0 else 0 := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    simp only [sumList, List.mem_cons]
    by_cases heq : x = x0
    · subst heq
      have h0 : sumList xs (fun y => if (y == x) = true then f y else 0) = 0 := by
        rw [ih hxs_nod]
        simp [hx_not]
      simp [h0]
    · have hne : (x == x0) = false := beq_false_of_ne heq
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      rw [ih hxs_nod]
      have hne' : x0 ≠ x := fun h => heq h.symm
      simp [hne']

theorem sumS8Aux_smul (k : Nat) (rem : List (Fin 8)) (acc : Fin 8 → Fin 8)
    (c : Int) (f : (Fin 8 → Fin 8) → Int) :
    sumS8Aux k rem acc (fun π => c * f π) = c * sumS8Aux k rem acc f := by
  induction k generalizing rem acc with
  | zero => rfl
  | succ k ih =>
    simp only [sumS8Aux]
    have h1 : sumList rem (fun y =>
        sumS8Aux k (rem.erase y) (fun i => if (i.val == 7 - k) then y else acc i) (fun π => c * f π)) =
        sumList rem (fun y =>
          c * sumS8Aux k (rem.erase y) (fun i => if (i.val == 7 - k) then y else acc i) f) := by
      apply sumList_congr
      intro y _
      exact ih (rem.erase y) _
    rw [h1, sumList_smul]

theorem sumS8_smul (c : Int) (f : (Fin 8 → Fin 8) → Int) :
    sumS8 (fun π => c * f π) = c * sumS8 f :=
  sumS8Aux_smul 8 (List.finRange 8) (fun i => i) c f

theorem sumS8_zero : sumS8 (fun _ => (0 : Int)) = 0 := by
  have h0 : (fun _ : Fin 8 → Fin 8 => (0 : Int)) = (fun π => (0 : Int) * 1) := by
    funext _; rfl
  rw [h0, sumS8_smul, Int.zero_mul]

theorem sliceVec8_append {α : Type} (d : α) (v : Fin 8 → α) (s a b : Nat) :
    sliceVec8 d v s (a + b) = sliceVec8 d v s a ++ sliceVec8 d v (s + a) b := by
  induction a generalizing s with
  | zero =>
    have h0 : sliceVec8 d v s 0 = [] := rfl
    simp [h0]
  | succ a ih =>
    have h1 : sliceVec8 d v s (a + 1 + b) =
        (if h : s < 8 then v ⟨s, h⟩ else d) :: sliceVec8 d v (s + 1) (a + b) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      rfl
    have h2 : sliceVec8 d v s (a + 1) =
        (if h : s < 8 then v ⟨s, h⟩ else d) :: sliceVec8 d v (s + 1) a := rfl
    rw [show s + (a + 1) = (s + 1) + a by omega]
    rw [h1, h2, ih (s + 1), List.cons_append]

theorem sliceVec8_append_zero {α : Type} (d : α) (v : Fin 8 → α) (a b : Nat) :
    sliceVec8 d v 0 (a + b) = sliceVec8 d v 0 a ++ sliceVec8 d v a b := by
  rw [sliceVec8_append, Nat.zero_add]

theorem nthDef_sliceVec8 {α : Type} (d : α) (v : Fin 8 → α) (s m i : Nat)
    (him : i < m) (hsm : s + i < 8) :
    nthDef d (sliceVec8 d v s m) i = v ⟨s + i, hsm⟩ := by
  induction m generalizing s i with
  | zero => omega
  | succ m ih =>
    have hstep : sliceVec8 d v s (m + 1) =
        (if h : s < 8 then v ⟨s, h⟩ else d) :: sliceVec8 d v (s + 1) m := rfl
    rw [hstep]
    cases i with
    | zero =>
      simp only [nthDef]
      have hs : s < 8 := by omega
      simp [hs]
    | succ i =>
      simp only [nthDef]
      have h1 := ih (s + 1) i (by omega) (by omega)
      rw [h1]
      congr 1
      apply Fin.ext
      simp only
      omega

theorem sumPermStep_succ (rem : List (Fin 8)) (k : Nat) (acc : List (Fin 8))
    (F : List (Fin 8) → List (Fin 8) → Int) :
    sumPermStep rem (k + 1) acc F =
      sumList rem (fun y => sumPermStep (rem.erase y) k (y :: acc) F) := rfl

theorem sumPermStep_smul_right (rem : List (Fin 8)) (k : Nat) (acc : List (Fin 8))
    (F : List (Fin 8) → List (Fin 8) → Int) (c : Int) :
    sumPermStep rem k acc (fun p r => F p r * c) = sumPermStep rem k acc F * c := by
  induction k generalizing rem acc with
  | zero => rfl
  | succ k ih =>
    rw [sumPermStep_succ, sumPermStep_succ]
    rw [sumList_congr (fun y _ => ih (rem.erase y) (y :: acc))]
    exact sumList_smul_right rem _ c

theorem sumPermStep_add_fn (rem : List (Fin 8)) (k : Nat) (acc : List (Fin 8))
    (F G : List (Fin 8) → List (Fin 8) → Int) :
    sumPermStep rem k acc (fun p r => F p r + G p r) =
      sumPermStep rem k acc F + sumPermStep rem k acc G := by
  induction k generalizing rem acc with
  | zero => rfl
  | succ k ih =>
    rw [sumPermStep_succ, sumPermStep_succ, sumPermStep_succ]
    rw [sumList_congr (fun y _ => ih (rem.erase y) (y :: acc))]
    exact sumList_add rem _ _

theorem sumPermStep_zero_fn (rem : List (Fin 8)) (k : Nat) (acc : List (Fin 8)) :
    sumPermStep rem k acc (fun _ _ => 0) = 0 := by
  induction k generalizing rem acc with
  | zero => rfl
  | succ k ih =>
    rw [sumPermStep_succ]
    rw [sumList_congr (fun y _ => ih (rem.erase y) (y :: acc))]
    exact sumList_zero rem

theorem sumPermStep_len_lt (rem : List (Fin 8)) (k : Nat) (acc : List (Fin 8))
    (F : List (Fin 8) → List (Fin 8) → Int) (h : rem.length < k) :
    sumPermStep rem k acc F = 0 := by
  induction k generalizing rem acc with
  | zero => omega
  | succ k ih =>
    rw [sumPermStep_succ]
    have h0 : sumList rem (fun y => sumPermStep (rem.erase y) k (y :: acc) F) =
        sumList rem (fun _ => 0) := by
      apply sumList_congr
      intro y hy
      apply ih
      have hlen := List.length_erase_of_mem hy
      have hpos : 0 < rem.length := List.length_pos_of_mem hy
      omega
    rw [h0, sumList_zero]

theorem sumPermStep_perm_rem :
    ∀ (k : Nat) (rem1 rem2 acc : List (Fin 8)) (F : List (Fin 8) → List (Fin 8) → Int),
      rem1.Perm rem2 →
      (∀ p r1 r2, r1.Perm r2 → F p r1 = F p r2) →
      sumPermStep rem1 k acc F = sumPermStep rem2 k acc F
  | 0, rem1, rem2, acc, F, hperm, hF => hF acc.reverse rem1 rem2 hperm
  | k + 1, rem1, rem2, acc, F, hperm, hF => by
    rw [sumPermStep_succ, sumPermStep_succ]
    have h1 : sumList rem1 (fun y => sumPermStep (rem1.erase y) k (y :: acc) F) =
        sumList rem1 (fun y => sumPermStep (rem2.erase y) k (y :: acc) F) := by
      apply sumList_congr
      intro y _
      exact sumPermStep_perm_rem k (rem1.erase y) (rem2.erase y) (y :: acc) F (hperm.erase y) hF
    rw [h1]
    exact sumList_perm hperm _

theorem int_ofNat_mul_eq (a b : Nat) : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := by
  change (a : Int) * (b : Int) = ((a * b : Nat) : Int)
  exact (Int.natCast_mul a b).symm

theorem sumPermStep_double_subsets (rem : List (Fin 8)) (hnod : rem.Nodup) (a : Nat)
    (G : List (Fin 8) → List (Fin 8) → Int)
    (hperm : ∀ y1 y2 z1 z2, y1.Perm y2 → z1.Perm z2 → G y1 z1 = G y2 z2) :
    sumPermStep rem (a + a) [] (fun yz _ => G (yz.take a) ((yz.drop a).take a)) =
      Int.ofNat (factNat a * factNat a) *
        sumList (subsetsWithRem a rem) (fun (y, rem2) =>
          sumList (subsetsWithRem a rem2) (fun (z, _) => G y z)) := by
  rw [sumPermStep_add rem a a]
  have h1 : sumPermStep rem a [] (fun y rem2 =>
      sumPermStep rem2 a [] (fun z _ => G ((y ++ z).take a) (((y ++ z).drop a).take a))) =
      sumPermStep rem a [] (fun y rem2 => sumPermStep rem2 a [] (fun z _ => G y z)) := by
    apply sumPermStep_nodup rem hnod a []
    intro y rem2 hy hrem2_nod _
    have hy_len : y.length = a := by simpa using hy
    apply sumPermStep_nodup rem2 hrem2_nod a []
    intro z _ hz _ _
    have hz_len : z.length = a := by simpa using hz
    rw [List.take_left' hy_len, List.drop_left' hy_len, List.take_of_length_le (Nat.le_of_eq hz_len)]
  rw [h1]
  rw [sumPermStep_eq_fact_mul_subsetsWithRem rem a _ hnod (fun y1 y2 r1 r2 hyperm hrperm => by
    have hinner : sumPermStep r1 a [] (fun z _ => G y1 z) = sumPermStep r1 a [] (fun z _ => G y2 z) := by
      apply sumPermStep_congr
      intro z _ _
      exact hperm y1 y2 z z hyperm (List.Perm.refl z)
    rw [hinner]
    exact sumPermStep_perm_rem a r1 r2 [] (fun z _ => G y2 z) hrperm (fun _ _ _ _ => rfl))]
  have h2 : sumList (subsetsWithRem a rem) (fun (y, rem2) => sumPermStep rem2 a [] (fun z _ => G y z)) =
      sumList (subsetsWithRem a rem) (fun (y, rem2) =>
        Int.ofNat (factNat a) * sumList (subsetsWithRem a rem2) (fun (z, _) => G y z)) := by
    apply sumList_congr
    intro yr hyr
    have hspec := subsetsWithRem_spec a rem hnod yr hyr
    exact sumPermStep_eq_fact_mul_subsetsWithRem yr.2 a (fun z _ => G yr.1 z) hspec.2.1
      (fun z1 z2 _ _ hzperm _ => hperm yr.1 yr.1 z1 z2 (List.Perm.refl yr.1) hzperm)
  rw [h2, sumList_smul, ← Int.mul_assoc, int_ofNat_mul_eq]

def insertAt (x : Fin 8) : Nat → List (Fin 8) → List (Fin 8)
  | 0, ys => x :: ys
  | _ + 1, [] => [x]
  | j + 1, y :: ys => y :: insertAt x j ys

theorem sumPermStep_x_cons_insert :
    ∀ (k : Nat) (x : Fin 8) (xs acc : List (Fin 8)) (F : List (Fin 8) → List (Fin 8) → Int),
      (x :: xs).Nodup →
      (∀ p r1 r2, r1.Perm r2 → F p r1 = F p r2) →
      sumPermStep (x :: xs) (k + 1) acc F =
        sumPermStep xs (k + 1) acc (fun p r => F p (x :: r)) +
        sumPermStep xs k [] (fun p r =>
          sumList (List.range (k + 1)) (fun j => F (acc.reverse ++ insertAt x j p) r))
  | 0, x, xs, acc, F, hnod, _ => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    rw [sumPermStep_succ, sumPermStep_succ]
    simp only [sumList, List.erase_cons_head, sumPermStep]
    have hrest : sumList xs (fun y => F (y :: acc).reverse ((x :: xs).erase y)) =
        sumList xs (fun y => F (y :: acc).reverse (x :: xs.erase y)) := by
      apply sumList_congr
      intro y hy
      have hxy : (x == y) = false := beq_false_of_ne (fun h => hx_not (h ▸ hy))
      simp only [List.erase_cons, hxy, Bool.false_eq_true, ↓reduceIte]
    rw [hrest]
    simp only [List.range_succ, List.range_zero, List.nil_append, sumList, insertAt,
      List.reverse_cons, List.reverse_nil, Int.add_zero]
    omega
  | k + 1, x, xs, acc, F, hnod, hF => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hsplit : sumPermStep (x :: xs) (k + 2) acc F =
        sumPermStep xs (k + 1) (x :: acc) F +
        sumList xs (fun y => sumPermStep (x :: xs.erase y) (k + 1) (y :: acc) F) := by
      rw [sumPermStep_succ]
      simp only [sumList, List.erase_cons_head]
      congr 1
      apply sumList_congr
      intro y hy
      have hxy : (x == y) = false := beq_false_of_ne (fun h => hx_not (h ▸ hy))
      simp only [List.erase_cons, hxy, Bool.false_eq_true, ↓reduceIte]
    rw [hsplit]
    have hrec : sumList xs (fun y => sumPermStep (x :: xs.erase y) (k + 1) (y :: acc) F) =
        sumList xs (fun y =>
          sumPermStep (xs.erase y) (k + 1) (y :: acc) (fun p r => F p (x :: r)) +
          sumPermStep (xs.erase y) k [] (fun p r =>
            sumList (List.range (k + 1)) (fun j => F ((y :: acc).reverse ++ insertAt x j p) r))) := by
      apply sumList_congr
      intro y _
      have hy_nod : (x :: xs.erase y).Nodup := by
        rw [List.nodup_cons]
        exact ⟨fun h => hx_not (List.mem_of_mem_erase h), hxs_nod.erase y⟩
      exact sumPermStep_x_cons_insert k x (xs.erase y) (y :: acc) F hy_nod hF
    rw [hrec, sumList_add]
    have hfirst : sumList xs (fun y => sumPermStep (xs.erase y) (k + 1) (y :: acc) (fun p r => F p (x :: r))) =
        sumPermStep xs (k + 2) acc (fun p r => F p (x :: r)) := rfl
    have hsecond : sumList xs (fun y => sumPermStep (xs.erase y) k [] (fun p r =>
          sumList (List.range (k + 1)) (fun j => F ((y :: acc).reverse ++ insertAt x j p) r))) =
        sumPermStep xs (k + 1) [] (fun p r =>
          sumList (List.range (k + 1)) (fun j => F (acc.reverse ++ insertAt x (j + 1) p) r)) := by
      rw [sumPermStep_succ]
      apply sumList_congr
      intro y _
      rw [sumPermStep_acc_shift (xs.erase y) k [y]
        (fun p r => sumList (List.range (k + 1)) (fun j => F (acc.reverse ++ insertAt x (j + 1) p) r))]
      apply sumPermStep_congr
      intro p r _
      apply sumList_congr
      intro j _
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.append_assoc, insertAt]
    have hhead : sumPermStep xs (k + 1) (x :: acc) F =
        sumPermStep xs (k + 1) [] (fun p r => F (acc.reverse ++ insertAt x 0 p) r) := by
      rw [sumPermStep_acc_shift xs (k + 1) (x :: acc) F]
      apply sumPermStep_congr
      intro p r _
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, insertAt]
    rw [hfirst, hsecond, hhead, Int.add_left_comm, ← sumPermStep_add_fn]
    congr 1
    apply sumPermStep_congr
    intro p r _
    have hr : List.range (k + 1 + 1) = 0 :: (List.range (k + 1)).map Nat.succ :=
      List.range_succ_eq_map
    rw [hr, sumList, sumList_map]

theorem sumPermStep_eq_sumList_subsetsWithRem :
    ∀ (rem : List (Fin 8)) (k : Nat) (acc : List (Fin 8)) (F : List (Fin 8) → List (Fin 8) → Int),
      rem.Nodup →
      (∀ p r1 r2, r1.Perm r2 → F p r1 = F p r2) →
      sumPermStep rem k acc F =
        sumList (subsetsWithRem k rem) (fun (ds, rem') =>
          sumPermStep ds k acc (fun p _ => F p rem'))
  | [], 0, acc, F, _, _ => by
    simp [subsetsWithRem, sumPermStep, sumList]
  | [], k + 1, acc, F, _, _ => by
    simp [subsetsWithRem, sumPermStep, sumList]
  | x :: xs, 0, acc, F, _, _ => by
    simp [subsetsWithRem, sumPermStep, sumList]
  | x :: xs, k + 1, acc, F, hnod, hF => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
    have hswr : subsetsWithRem (k + 1) (x :: xs) =
        (subsetsWithRem k xs).map (fun (ys, rem) => (x :: ys, rem)) ++
        (subsetsWithRem (k + 1) xs).map (fun (ys, rem) => (ys, x :: rem)) := rfl
    rw [hswr, sumList_append, sumList_map, sumList_map]
    rw [sumPermStep_x_cons_insert k x xs acc F hnod hF]
    have hA : sumPermStep xs (k + 1) acc (fun p r => F p (x :: r)) =
        sumList (subsetsWithRem (k + 1) xs) (fun xr =>
          sumPermStep xr.1 (k + 1) acc (fun p _ => F p (x :: xr.2))) := by
      exact sumPermStep_eq_sumList_subsetsWithRem xs (k + 1) acc (fun p r => F p (x :: r)) hxs_nod
        (fun p r1 r2 hr => hF p (x :: r1) (x :: r2) (hr.cons x))
    have hB : sumPermStep xs k [] (fun p r =>
          sumList (List.range (k + 1)) (fun j => F (acc.reverse ++ insertAt x j p) r)) =
        sumList (subsetsWithRem k xs) (fun xr =>
          sumPermStep xr.1 k [] (fun p _ =>
            sumList (List.range (k + 1)) (fun j => F (acc.reverse ++ insertAt x j p) xr.2))) := by
      apply sumPermStep_eq_sumList_subsetsWithRem xs k [] _ hxs_nod
      intro p r1 r2 hr
      apply sumList_congr
      intro j _
      exact hF _ r1 r2 hr
    have hfirst : sumList (subsetsWithRem k xs) (fun xr =>
          sumPermStep (x :: xr.1) (k + 1) acc (fun p _ => F p xr.2)) =
        sumList (subsetsWithRem k xs) (fun xr =>
          sumPermStep xr.1 k [] (fun p _ =>
            sumList (List.range (k + 1)) (fun j => F (acc.reverse ++ insertAt x j p) xr.2))) := by
      apply sumList_congr
      intro xr hxr
      have hspec := subsetsWithRem_spec k xs hxs_nod xr hxr
      have hx_not_xr1 : x ∉ xr.1 := by
        intro hmem
        exact hx_not (hspec.2.2.mem_iff.mp (List.mem_append_left xr.2 hmem))
      have hxr1_nod : xr.1.Nodup := by
        have hperm_nod : (xr.1 ++ xr.2).Nodup := hspec.2.2.nodup_iff.mpr hxs_nod
        exact (List.nodup_append.mp hperm_nod).1
      have hxxr_nod : (x :: xr.1).Nodup := List.nodup_cons.mpr ⟨hx_not_xr1, hxr1_nod⟩
      rw [sumPermStep_x_cons_insert k x xr.1 acc (fun p _ => F p xr.2) hxxr_nod
        (fun _ _ _ _ => rfl)]
      have hzero : sumPermStep xr.1 (k + 1) acc (fun p _ => F p xr.2) = 0 :=
        sumPermStep_len_lt xr.1 (k + 1) acc _ (by rw [hspec.1]; omega)
      rw [hzero, Int.zero_add]
    rw [hfirst, ← hB, ← hA]
    omega

theorem sumPermStep_pairFilter (i j : Fin 8) (hij : i ≠ j)
    (H : Fin 8 → Fin 8 → List (Fin 8) → Int) :
    sumPermStep (List.finRange 8) 2 [] (fun p rem =>
      match p with
      | [a, b] => if (a == i && b == j || a == j && b == i) = true then H a b rem else 0
      | _ => 0) =
      H i j (((List.finRange 8).erase i).erase j) +
      H j i (((List.finRange 8).erase j).erase i) := by
  have hfin_nod : (List.finRange 8).Nodup := List.nodup_finRange 8
  have hi_mem : i ∈ List.finRange 8 := List.mem_finRange i
  have hj_mem : j ∈ List.finRange 8 := List.mem_finRange j
  have hji_mem : j ∈ (List.finRange 8).erase i := by
    rw [List.mem_erase_of_ne (fun h => hij h.symm)]
    exact hj_mem
  have hij_mem : i ∈ (List.finRange 8).erase j := by
    rw [List.mem_erase_of_ne hij]
    exact hi_mem
  rw [sumPermStep_succ]
  have houter : sumList (List.finRange 8) (fun y =>
      sumPermStep ((List.finRange 8).erase y) 1 [y] (fun p rem =>
        match p with
        | [a, b] => if (a == i && b == j || a == j && b == i) = true then H a b rem else 0
        | _ => 0)) =
      sumList (List.finRange 8) (fun a =>
        (if (a == i) = true then H i j (((List.finRange 8).erase i).erase j) else 0) +
        (if (a == j) = true then H j i (((List.finRange 8).erase j).erase i) else 0)) := by
    apply sumList_congr
    intro a _
    have hstep1 : sumPermStep ((List.finRange 8).erase a) 1 [a] (fun p rem =>
        match p with
        | [a', b] => if (a' == i && b == j || a' == j && b == i) = true then H a' b rem else 0
        | _ => 0) =
        sumList ((List.finRange 8).erase a) (fun b =>
          if (a == i && b == j || a == j && b == i) = true then
            H a b (((List.finRange 8).erase a).erase b)
          else 0) := rfl
    rw [hstep1]
    have ha_nod : ((List.finRange 8).erase a).Nodup := hfin_nod.erase a
    by_cases hai : a = i
    · subst hai
      have haj : (a == j) = false := beq_false_of_ne hij
      have h1 : sumList ((List.finRange 8).erase a) (fun b =>
          if (a == a && b == j || a == j && b == a) = true then
            H a b (((List.finRange 8).erase a).erase b)
          else 0) =
          sumList ((List.finRange 8).erase a) (fun b =>
            if (b == j) = true then H a b (((List.finRange 8).erase a).erase b) else 0) := by
        apply sumList_congr
        intro b _
        simp [haj]
      rw [h1, sumList_ite_eq _ ha_nod j]
      simp [hji_mem, haj]
    · have hai_b : (a == i) = false := beq_false_of_ne hai
      by_cases haj : a = j
      · subst haj
        have h1 : sumList ((List.finRange 8).erase a) (fun b =>
            if (a == i && b == a || a == a && b == i) = true then
              H a b (((List.finRange 8).erase a).erase b)
            else 0) =
            sumList ((List.finRange 8).erase a) (fun b =>
              if (b == i) = true then H a b (((List.finRange 8).erase a).erase b) else 0) := by
          apply sumList_congr
          intro b _
          simp [hai_b]
        rw [h1, sumList_ite_eq _ ha_nod i]
        simp [hij_mem, hai_b]
      · have haj_b : (a == j) = false := beq_false_of_ne haj
        have h1 : sumList ((List.finRange 8).erase a) (fun b =>
            if (a == i && b == j || a == j && b == i) = true then
              H a b (((List.finRange 8).erase a).erase b)
            else 0) =
            sumList ((List.finRange 8).erase a) (fun _ => 0) := by
          apply sumList_congr
          intro b _
          simp [hai_b, haj_b]
        rw [h1, sumList_zero]
        simp [hai_b, haj_b]
  exact Eq.trans houter (by
    rw [sumList_add, sumList_ite_eq _ hfin_nod i, sumList_ite_eq _ hfin_nod j]
    simp [hi_mem, hj_mem])

theorem specMeta_k_cases (name : HalfName) :
    (specMeta name).1 = 1 ∨ (specMeta name).1 = 2 := by
  cases name <;> decide

theorem specMeta_branch_k2 (name : HalfName) (b : Bool) :
    (specMeta name).2.2 = some b → (specMeta name).1 = 2 := by
  intro h
  revert h
  cases name <;> cases b <;> decide

theorem allPairs8_ne : ∀ p ∈ allPairs8, p.1 ≠ p.2 := by
  intro p hp
  have hmem := (allPairs8_mem_iff p.1 p.2).mp hp
  intro heq
  rw [heq] at hmem
  omega

/- ========================================================================= -/
/- 2. `TrieMap` Invariants, `dropBits`, `stepTrie`, and `inducedCodeLen`     -/
/- ========================================================================= -/

def TrieMap.IsFullDepth {α : Type} : Nat → TrieMap α → Prop
  | 0, .empty => True
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .empty => True
  | _ + 1, .leaf _ => False
  | d + 1, .node lo hi => IsFullDepth d lo ∧ IsFullDepth d hi

theorem TrieMap.isFullDepth_empty {α : Type} (d : Nat) :
    TrieMap.IsFullDepth d (.empty : TrieMap α) := by
  cases d <;> trivial

theorem TrieMap.modify_isFullDepth {α : Type} (default : α) (f : α → α) :
    ∀ (d : Nat) (t : TrieMap α) (idx : Nat),
      TrieMap.IsFullDepth d t →
      TrieMap.IsFullDepth d (TrieMap.modify default f d t idx)
  | 0, .empty, _, _ => trivial
  | 0, .leaf _, _, _ => trivial
  | 0, .node _ _, _, h => False.elim h
  | d + 1, .empty, idx, _ => by
    simp only [TrieMap.modify]
    split
    · exact ⟨TrieMap.modify_isFullDepth default f d .empty (idx >>> 1) (isFullDepth_empty d),
        isFullDepth_empty d⟩
    · exact ⟨isFullDepth_empty d,
        TrieMap.modify_isFullDepth default f d .empty (idx >>> 1) (isFullDepth_empty d)⟩
  | _ + 1, .leaf _, _, h => False.elim h
  | d + 1, .node lo hi, idx, ⟨hlo, hhi⟩ => by
    simp only [TrieMap.modify]
    split
    · exact ⟨TrieMap.modify_isFullDepth default f d lo (idx >>> 1) hlo, hhi⟩
    · exact ⟨hlo, TrieMap.modify_isFullDepth default f d hi (idx >>> 1) hhi⟩

theorem TrieMap.get?_modify_eq {α : Type} (default : α) (f : α → α) :
    ∀ (d : Nat) (t : TrieMap α) (idx : Nat),
      TrieMap.IsFullDepth d t →
      (TrieMap.modify default f d t idx).get? idx = some (f ((t.get? idx).getD default))
  | 0, .empty, _, _ => rfl
  | 0, .leaf _, _, _ => rfl
  | 0, .node _ _, _, h => False.elim h
  | d + 1, .empty, idx, _ => by
    simp only [TrieMap.modify]
    by_cases hbit : (idx &&& 1) == 0
    · simp only [hbit, ↓reduceIte, TrieMap.get?]
      rw [TrieMap.get?_modify_eq default f d .empty (idx >>> 1) (isFullDepth_empty d)]
      rfl
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      rw [TrieMap.get?_modify_eq default f d .empty (idx >>> 1) (isFullDepth_empty d)]
      rfl
  | _ + 1, .leaf _, _, h => False.elim h
  | d + 1, .node lo hi, idx, ⟨hlo, hhi⟩ => by
    simp only [TrieMap.modify]
    by_cases hbit : (idx &&& 1) == 0
    · simp only [hbit, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_modify_eq default f d lo (idx >>> 1) hlo
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_modify_eq default f d hi (idx >>> 1) hhi

theorem TrieMap.get?_modify_cases {α : Type} (default : α) (f : α → α) :
    ∀ (d : Nat) (t : TrieMap α) (idx1 idx2 : Nat),
      TrieMap.IsFullDepth d t →
      (TrieMap.modify default f d t idx1).get? idx2 =
        some (f ((t.get? idx2).getD default)) ∨
      (TrieMap.modify default f d t idx1).get? idx2 = t.get? idx2
  | 0, .empty, _, _, _ => Or.inl rfl
  | 0, .leaf _, _, _, _ => Or.inl rfl
  | 0, .node _ _, _, _, h => False.elim h
  | d + 1, .empty, idx1, idx2, _ => by
    simp only [TrieMap.modify]
    by_cases hb1 : (idx1 &&& 1) == 0 <;> by_cases hb2 : (idx2 &&& 1) == 0
    · simp only [hb1, hb2, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_modify_cases default f d .empty (idx1 >>> 1) (idx2 >>> 1) (isFullDepth_empty d)
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact Or.inr trivial
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact Or.inr trivial
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_modify_cases default f d .empty (idx1 >>> 1) (idx2 >>> 1) (isFullDepth_empty d)
  | _ + 1, .leaf _, _, _, h => False.elim h
  | d + 1, .node lo hi, idx1, idx2, ⟨hlo, hhi⟩ => by
    simp only [TrieMap.modify]
    by_cases hb1 : (idx1 &&& 1) == 0 <;> by_cases hb2 : (idx2 &&& 1) == 0
    · simp only [hb1, hb2, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_modify_cases default f d lo (idx1 >>> 1) (idx2 >>> 1) hlo
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact Or.inr trivial
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact Or.inr trivial
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      exact TrieMap.get?_modify_cases default f d hi (idx1 >>> 1) (idx2 >>> 1) hhi

theorem TrieMap.get?_modify_ne {α : Type} (default : α) (f : α → α) :
    ∀ (d : Nat) (t : TrieMap α) (idx1 idx2 : Nat),
      TrieMap.IsFullDepth d t →
      idx1 < 2 ^ d → idx2 < 2 ^ d → idx1 ≠ idx2 →
      (TrieMap.modify default f d t idx1).get? idx2 = t.get? idx2
  | 0, _, idx1, idx2, _, h1, h2, hne => by
    have : idx1 = 0 := by omega
    have : idx2 = 0 := by omega
    exact absurd (by omega) hne
  | d + 1, .empty, idx1, idx2, _, h1, h2, hne => by
    have h1' : idx1 >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow]; simp; omega
    have h2' : idx2 >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow]; simp; omega
    simp only [TrieMap.modify]
    by_cases hb1 : (idx1 &&& 1) == 0 <;> by_cases hb2 : (idx2 &&& 1) == 0
    · simp only [hb1, hb2, ↓reduceIte, TrieMap.get?]
      have hne' : idx1 >>> 1 ≠ idx2 >>> 1 := by
        intro heq
        have m1 : idx1 % 2 = 0 := by
          have := Nat.and_one_is_mod idx1; simp only [beq_iff_eq] at hb1; omega
        have m2 : idx2 % 2 = 0 := by
          have := Nat.and_one_is_mod idx2; simp only [beq_iff_eq] at hb2; omega
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one] at heq
        omega
      exact TrieMap.get?_modify_ne default f d .empty (idx1 >>> 1) (idx2 >>> 1)
        (isFullDepth_empty d) h1' h2' hne'
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      have hne' : idx1 >>> 1 ≠ idx2 >>> 1 := by
        intro heq
        have m1 : idx1 % 2 = 1 := by
          have := Nat.and_one_is_mod idx1
          have : idx1 % 2 < 2 := Nat.mod_lt _ (by omega)
          simp only [beq_iff_eq] at hb1; omega
        have m2 : idx2 % 2 = 1 := by
          have := Nat.and_one_is_mod idx2
          have : idx2 % 2 < 2 := Nat.mod_lt _ (by omega)
          simp only [beq_iff_eq] at hb2; omega
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one] at heq
        omega
      exact TrieMap.get?_modify_ne default f d .empty (idx1 >>> 1) (idx2 >>> 1)
        (isFullDepth_empty d) h1' h2' hne'
  | _ + 1, .leaf _, _, _, h, _, _, _ => False.elim h
  | d + 1, .node lo hi, idx1, idx2, ⟨hlo, hhi⟩, h1, h2, hne => by
    have h1' : idx1 >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow]; simp; omega
    have h2' : idx2 >>> 1 < 2 ^ d := by rw [Nat.shiftRight_eq_div_pow]; simp; omega
    simp only [TrieMap.modify]
    by_cases hb1 : (idx1 &&& 1) == 0 <;> by_cases hb2 : (idx2 &&& 1) == 0
    · simp only [hb1, hb2, ↓reduceIte, TrieMap.get?]
      have hne' : idx1 >>> 1 ≠ idx2 >>> 1 := by
        intro heq
        have m1 : idx1 % 2 = 0 := by
          have := Nat.and_one_is_mod idx1; simp only [beq_iff_eq] at hb1; omega
        have m2 : idx2 % 2 = 0 := by
          have := Nat.and_one_is_mod idx2; simp only [beq_iff_eq] at hb2; omega
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one] at heq
        omega
      exact TrieMap.get?_modify_ne default f d lo (idx1 >>> 1) (idx2 >>> 1) hlo h1' h2' hne'
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, TrieMap.get?]
      have hne' : idx1 >>> 1 ≠ idx2 >>> 1 := by
        intro heq
        have m1 : idx1 % 2 = 1 := by
          have := Nat.and_one_is_mod idx1
          have : idx1 % 2 < 2 := Nat.mod_lt _ (by omega)
          simp only [beq_iff_eq] at hb1; omega
        have m2 : idx2 % 2 = 1 := by
          have := Nat.and_one_is_mod idx2
          have : idx2 % 2 < 2 := Nat.mod_lt _ (by omega)
          simp only [beq_iff_eq] at hb2; omega
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one] at heq
        omega
      exact TrieMap.get?_modify_ne default f d hi (idx1 >>> 1) (idx2 >>> 1) hhi h1' h2' hne'

def TrieMap.stepBit {α : Type} (b : Bool) : TrieMap α → TrieMap α
  | .empty => .empty
  | .leaf v => .leaf v
  | .node lo hi => if b then hi else lo

def TrieMap.dropBits {α : Type} : Nat → Nat → TrieMap α → TrieMap α
  | 0, _, t => t
  | d + 1, idx, t => TrieMap.dropBits d (idx >>> 1) (t.stepBit (idx.testBit 0))

theorem TrieMap.dropBits_add {α : Type} :
    ∀ (d1 d2 idx : Nat) (t : TrieMap α),
      TrieMap.dropBits (d1 + d2) idx t =
        TrieMap.dropBits d2 (idx >>> d1) (TrieMap.dropBits d1 idx t)
  | 0, _, _, t => by simp [TrieMap.dropBits]
  | d1 + 1, d2, idx, t => by
    rw [show (d1 + 1) + d2 = (d1 + d2) + 1 by omega]
    simp only [TrieMap.dropBits]
    rw [TrieMap.dropBits_add d1 d2 (idx >>> 1) (t.stepBit (idx.testBit 0))]
    rw [show idx >>> (d1 + 1) = (idx >>> 1) >>> d1 by
      rw [Nat.add_comm d1 1, Nat.shiftRight_add]]

theorem TrieMap.get?_stepBit {α : Type} (idx : Nat) (t : TrieMap α) :
    (t.stepBit (idx.testBit 0)).get? (idx >>> 1) = t.get? idx := by
  have hmod : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
  have hlt : idx % 2 < 2 := Nat.mod_lt _ (by omega)
  have htb : idx.testBit 0 = decide (idx % 2 = 1) := Nat.testBit_zero idx
  cases t with
  | empty => rfl
  | leaf v => rfl
  | node lo hi =>
    simp only [TrieMap.stepBit, TrieMap.get?, htb, hmod]
    by_cases h0 : idx % 2 = 0
    · simp [h0]
    · have h1 : idx % 2 = 1 := by omega
      simp [h1]

theorem TrieMap.get?_dropBits {α : Type} :
    ∀ (d idx : Nat) (t : TrieMap α),
      (TrieMap.dropBits d idx t).get? (idx >>> d) = t.get? idx
  | 0, _, t => by simp [TrieMap.dropBits]
  | d + 1, idx, t => by
    simp only [TrieMap.dropBits]
    rw [show idx >>> (d + 1) = (idx >>> 1) >>> d by
      rw [Nat.add_comm d 1, Nat.shiftRight_add]]
    rw [TrieMap.get?_dropBits d (idx >>> 1) (t.stepBit (idx.testBit 0))]
    exact TrieMap.get?_stepBit idx t

theorem TrieMap.dropBits_congr {α : Type} :
    ∀ (d c1 c2 : Nat) (t : TrieMap α),
      (∀ i, i < d → c1.testBit i = c2.testBit i) →
      TrieMap.dropBits d c1 t = TrieMap.dropBits d c2 t
  | 0, _, _, _, _ => rfl
  | d + 1, c1, c2, t, h => by
    simp only [TrieMap.dropBits]
    have h0 : c1.testBit 0 = c2.testBit 0 := h 0 (by omega)
    rw [h0]
    apply TrieMap.dropBits_congr d (c1 >>> 1) (c2 >>> 1) (t.stepBit (c2.testBit 0))
    intro i hi
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    exact h (1 + i) (by omega)

def stepTrie {α : Type} (g8 : Fin 8 → Fin 8 → Bool) (v : Fin 8) :
    List (Fin 8) → TrieMap α → TrieMap α
  | [], t => t
  | u :: us, t => stepTrie g8 v us (t.stepBit (g8 u v))

theorem stepTrie_empty {α : Type} (g8 : Fin 8 → Fin 8 → Bool) (v : Fin 8) :
    ∀ (roots : List (Fin 8)), stepTrie g8 v roots (.empty : TrieMap α) = .empty
  | [] => rfl
  | _ :: us => stepTrie_empty g8 v us

theorem dropBits_eq_stepTrie_aux {α : Type} (g8 : Fin 8 → Fin 8 → Bool) (v : Fin 8) :
    ∀ (roots : List (Fin 8)) (off code : Nat) (t : TrieMap α),
      (∀ i, i < roots.length → code.testBit (off + i) = g8 (nthDef ⟨0, by decide⟩ roots i) v) →
      TrieMap.dropBits roots.length (code >>> off) t = stepTrie g8 v roots t
  | [], _, _, t, _ => rfl
  | u :: us, off, code, t, h => by
    simp only [List.length_cons, TrieMap.dropBits, stepTrie]
    have h0 : (code >>> off).testBit 0 = g8 u v := by
      rw [Nat.testBit_shiftRight]
      exact h 0 (by simp)
    rw [h0]
    rw [show (code >>> off) >>> 1 = code >>> (off + 1) by
      rw [← Nat.shiftRight_add]]
    apply dropBits_eq_stepTrie_aux g8 v us (off + 1) code (t.stepBit (g8 u v))
    intro i hi
    rw [show (off + 1) + i = off + (i + 1) by omega]
    exact h (i + 1) (by simp; omega)

theorem dropBits_inducedCodeLen_step {α : Type} (g8 : Fin 8 → Fin 8 → Bool)
    (roots : List (Fin 8)) (v : Fin 8) (t : TrieMap α) :
    let j := roots.length
    let d0 := j * (j - 1) / 2
    let d1 := (j + 1) * j / 2
    let z8 : Fin 8 := ⟨0, by decide⟩
    let c0 := inducedCodeLen z8 g8 roots j
    let c1 := inducedCodeLen z8 g8 (roots ++ [v]) (j + 1)
    TrieMap.dropBits d1 c1 t = stepTrie g8 v roots (TrieMap.dropBits d0 c0 t) := by
  intro j d0 d1 z8 c0 c1
  have hd_sum : d1 = d0 + j := by
    dsimp [d1, d0]
    cases hj : j with
    | zero => simp
    | succ m =>
      have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
        calc (m + 2) * (m + 1) = (m + 1) * (m + 2) := Nat.mul_comm _ _
          _ = (m + 1) * m + (m + 1) * 2 := Nat.mul_add _ _ _
          _ = (m + 1) * m + 2 * (m + 1) := by rw [Nat.mul_comm (m + 1) 2]
      simp only [Nat.add_sub_cancel]
      rw [show (m + 1 + 1) = m + 2 by rfl, hmul, Nat.add_mul_div_left _ _ (by omega)]
  rw [hd_sum, TrieMap.dropBits_add]
  have hpref : TrieMap.dropBits d0 c1 t = TrieMap.dropBits d0 c0 t := by
    apply TrieMap.dropBits_congr
    intro i hi
    have hmod : c1 % 2 ^ d0 = c0 := by
      dsimp [c1, c0, d0, j]
      rw [inducedCodeLen_mod_prefix z8 g8 (roots ++ [v]) roots.length (roots.length + 1) (by omega)]
      exact inducedCodeLen_take z8 g8 roots.length roots [v] (Nat.le_refl _)
    rw [← hmod, Nat.testBit_mod_two_pow]
    simp [hi]
  rw [hpref]
  apply dropBits_eq_stepTrie_aux g8 v roots d0 c1
  intro i hi
  have hlt_j : i < j := hi
  have hpb : d0 + i = pairBit i j := by
    dsimp [d0, pairBit]
    simp only [hlt_j, ↓reduceIte]
  rw [hpb]
  have htb := inducedCodeLen_testBit z8 g8 (roots ++ [v]) (j + 1) i j hlt_j (by omega)
  rw [htb]
  have hni : nthDef z8 (roots ++ [v]) i = nthDef z8 roots i := nthDef_append_left z8 roots [v] i hi
  have hnj : nthDef z8 (roots ++ [v]) j = v := by
    have hj_eq : j = roots.length + 0 := rfl
    rw [hj_eq, nthDef_append_right z8 roots [v] 0]
    rfl
  rw [hni, hnj]

/- ========================================================================= -/
/- 3. Fast Blocks (`fastBlocksS8`)                                           -/
/- ========================================================================= -/

def enumList {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: enumList (i + 1) xs

theorem enumList_map_snd {α : Type} (i : Nat) (xs : List α) :
    (enumList i xs).map Prod.snd = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [enumList, ih]

theorem enumList_lt_add {α : Type} (i : Nat) (xs : List α) :
    ∀ p ∈ enumList i xs, i ≤ p.1 ∧ p.1 < i + xs.length := by
  induction xs generalizing i with
  | nil => intro p hp; simp [enumList] at hp
  | cons _ xs ih =>
    intro p hp
    simp only [enumList, List.mem_cons] at hp
    simp only [List.length_cons]
    rcases hp with rfl | hp'
    · omega
    · have := ih (i + 1) p hp'
      omega

theorem enumList_nodup_fst {α : Type} (i : Nat) (xs : List α) :
    ((enumList i xs).map Prod.fst).Nodup := by
  induction xs generalizing i with
  | nil => simp [enumList]
  | cons _ xs ih =>
    simp only [enumList, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (i + 1)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hp, hpf⟩
    have hlt := enumList_lt_add (i + 1) xs p hp
    omega

theorem evalFactoredSOS_empty (sqs : List (Nat × VecTree)) :
    evalFactoredSOS sqs (PairTrie.toGroupedAux 8 8 0 1 .empty) = 0 := by
  rw [evalFactoredSOS_eq_evalSum]
  rfl

theorem evalSquaresOnCodes_map_fam_aux (sqs : List (Nat × VecTree)) (fam : Nat → Nat)
    (cy cz : Nat) (init : Int) :
    List.foldl (fun acc x => match x with | (d, vec) => acc + Int.ofNat d * (vec cy * vec cz))
      init (sqs.map (fun (w, vt) => (w, fun k => (vt.get (fam k)).toInt))) =
    List.foldl (fun acc x => match x with | (d, vec) => acc + Int.ofNat d * (vec (fam cy) * vec (fam cz)))
      init (sqs.map (fun (w, vt) => (w, fun idx => (vt.get idx).toInt))) := by
  induction sqs generalizing init with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨w, vt⟩
    simp only [List.map_cons, List.foldl_cons]
    exact ih _

theorem FastBlock.evalSquares_eq (b : FastBlock) (cy cz : Nat) :
    evalSquaresOnCodes b.toBlockTerm8.squares cy cz =
      evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz) :=
  evalSquaresOnCodes_map_fam_aux b.squaresPN b.fam cy cz 0

theorem FastLoc.evalSquares_eq (l : FastLoc) (cy cz : Nat) :
    evalSquaresOnCodes l.toLocTerm8.squares cy cz =
      evalSquaresOnCodes l.rawSquares (l.fam cy) (l.fam cz) :=
  evalSquaresOnCodes_map_fam_aux l.squaresPN l.fam cy cz 0

def blockLeafMult (b : FastBlock) : Int :=
  Int.ofNat (factNat (8 - (b.k + 2 * b.a)) * factNat b.a * factNat b.a * b.weight)

def evalBlockTrieMap (blocks : List (Nat × FastBlock)) (ptMap : TrieMap PairTrie) : Int :=
  sumList blocks (fun (idx, b) =>
    let pt := (ptMap.get? idx).getD .empty
    blockLeafMult b * evalFactoredSOS b.squaresPN (PairTrie.toGroupedAux 8 8 0 1 pt))

def WFBlockPTMap (depth : Nat) (ptMap : TrieMap PairTrie) : Prop :=
  TrieMap.IsFullDepth depth ptMap ∧ ∀ idx : Nat, WellFormedPairTrie 8 8 ((ptMap.get? idx).getD .empty)

theorem wfBlockPTMap_empty (depth : Nat) : WFBlockPTMap depth .empty :=
  ⟨TrieMap.isFullDepth_empty depth, fun _ => wf_pair_empty 8 8⟩

theorem evalBlockTrieMap_empty (blocks : List (Nat × FastBlock)) :
    evalBlockTrieMap blocks .empty = 0 := by
  induction blocks with
  | nil => rfl
  | cons xb _ ih =>
    rcases xb with ⟨idx, b⟩
    simp only [evalBlockTrieMap, sumList]
    have hget : ((TrieMap.empty : TrieMap PairTrie).get? idx).getD .empty = .empty := rfl
    rw [hget, evalFactoredSOS_empty, Int.mul_zero, Int.zero_add]
    exact ih

theorem wfBlockPTMap_inc {depth idx fy fz : Nat} {ptMap : TrieMap PairTrie}
    (hwf : WFBlockPTMap depth ptMap) :
    WFBlockPTMap depth (ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) depth idx) := by
  refine ⟨TrieMap.modify_isFullDepth .empty _ depth ptMap idx hwf.1, ?_⟩
  intro j
  rcases TrieMap.get?_modify_cases .empty (fun pt => PairTrie.inc 8 8 pt fy fz) depth ptMap idx j hwf.1
    with h | h
  · rw [h]
    exact PairTrie.inc_wf 8 8 _ fy fz (hwf.2 j)
  · rw [h]
    exact hwf.2 j

theorem evalBlockTrieMap_inc (blocks : List (Nat × FastBlock))
    (hnod : (blocks.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ blocks, p.1 < 2 ^ 8)
    (ptMap : TrieMap PairTrie) (hwf : WFBlockPTMap 8 ptMap)
    (idx0 : Nat) (b0 : FastBlock) (hmem : (idx0, b0) ∈ blocks)
    (fy fz : Nat) (hfy : fy < 256) (hfz : fz < 256) :
    evalBlockTrieMap blocks (ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0) =
      evalBlockTrieMap blocks ptMap +
        blockLeafMult b0 * evalSquaresOnCodes b0.rawSquares fy fz := by
  have hidx0_lt : idx0 < 2 ^ 8 := hlt (idx0, b0) hmem
  have hfy' : fy < 2 ^ 8 := by omega
  have hfz' : fz < 2 ^ 8 := by omega
  induction blocks with
  | nil => simp at hmem
  | cons p ps ih =>
    rcases p with ⟨idx, b⟩
    have hidx_not : idx ∉ ps.map Prod.fst := (List.nodup_cons.mp hnod).1
    have hps_nod : (ps.map Prod.fst).Nodup := (List.nodup_cons.mp hnod).2
    have hps_lt : ∀ q ∈ ps, q.1 < 2 ^ 8 := fun q hq => hlt q (by simp [hq])
    simp only [evalBlockTrieMap, sumList]
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem_ps
    · cases heq
      have hget_eq : (((ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0).get? idx0).getD .empty) =
          PairTrie.inc 8 8 ((ptMap.get? idx0).getD .empty) fy fz := by
        rw [TrieMap.get?_modify_eq .empty _ 8 ptMap idx0 hwf.1]
        rfl
      have htail : evalBlockTrieMap ps (ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0) =
          evalBlockTrieMap ps ptMap := by
        apply sumList_congr
        intro q hq
        have hne : idx0 ≠ q.1 := by
          intro hqeq
          apply hidx_not
          rw [hqeq]
          exact List.mem_map.mpr ⟨q, hq, rfl⟩
        have hq_lt : q.1 < 2 ^ 8 := hps_lt q hq
        have hq_get : (ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0).get? q.1 =
            ptMap.get? q.1 :=
          TrieMap.get?_modify_ne .empty _ 8 ptMap idx0 q.1 hwf.1 hidx0_lt hq_lt hne
        dsimp only
        rw [hq_get]
      change blockLeafMult b0 * evalFactoredSOS b0.squaresPN (PairTrie.toGroupedAux 8 8 0 1
          (((ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0).get? idx0).getD .empty)) +
        evalBlockTrieMap ps (ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0) =
        (blockLeafMult b0 * evalFactoredSOS b0.squaresPN (PairTrie.toGroupedAux 8 8 0 1
          ((ptMap.get? idx0).getD .empty)) + evalBlockTrieMap ps ptMap) +
        blockLeafMult b0 * evalSquaresOnCodes b0.rawSquares fy fz
      rw [hget_eq, htail]
      rw [evalFactoredSOS_eq_evalSum, PairTrie.inc_evalSum 8 8 _ fy fz _ (hwf.2 idx0) hfy' hfz']
      rw [← evalFactoredSOS_eq_evalSum]
      have hsq : evalSquaresOnCodes (b0.squaresPN.map (fun (w, vt) => (w, fun i => (vt.get i).toInt))) fy fz =
          evalSquaresOnCodes b0.rawSquares fy fz := rfl
      rw [hsq, Int.mul_add]
      omega
    · have hne : idx0 ≠ idx := by
        intro heq
        apply hidx_not
        rw [← heq]
        exact List.mem_map.mpr ⟨(idx0, b0), hmem_ps, rfl⟩
      have hidx_lt : idx < 2 ^ 8 := hlt (idx, b) (by simp)
      have hget_ne : (ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0).get? idx =
          ptMap.get? idx :=
        TrieMap.get?_modify_ne .empty _ 8 ptMap idx0 idx hwf.1 hidx0_lt hidx_lt hne
      have hrec := ih hps_nod hps_lt hmem_ps
      change blockLeafMult b * evalFactoredSOS b.squaresPN (PairTrie.toGroupedAux 8 8 0 1
          (((ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0).get? idx).getD .empty)) +
        evalBlockTrieMap ps (ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx0) =
        (blockLeafMult b * evalFactoredSOS b.squaresPN (PairTrie.toGroupedAux 8 8 0 1
          ((ptMap.get? idx).getD .empty)) + evalBlockTrieMap ps ptMap) +
        blockLeafMult b0 * evalSquaresOnCodes b0.rawSquares fy fz
      rw [hget_ne, hrec]
      omega

def addBlockPairsForZ (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (idx : Nat) (b : FastBlock) (fy : Nat) (ptMap : TrieMap PairTrie) :
    List (List (Fin 8) × List (Fin 8)) → TrieMap PairTrie
  | [] => ptMap
  | (z, _) :: zs =>
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cz := inducedCodeLen z8 g8 (roots ++ z) (b.k + b.a)
    let fz := b.fam cz
    let ptMap' := ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy fz) 8 idx
    addBlockPairsForZ roots g8 idx b fy ptMap' zs

def addBlockPairsForY (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (idx : Nat) (b : FastBlock) (ptMap : TrieMap PairTrie) :
    List (List (Fin 8) × List (Fin 8)) → TrieMap PairTrie
  | [] => ptMap
  | (y, rem2) :: ys =>
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cy := inducedCodeLen z8 g8 (roots ++ y) (b.k + b.a)
    let fy := b.fam cy
    let ptMap' := addBlockPairsForZ roots g8 idx b fy ptMap (subsetsWithRem b.a rem2)
    addBlockPairsForY roots g8 idx b ptMap' ys

def addBlockLeaf (roots rem : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (ptMap : TrieMap PairTrie) : List (Nat × FastBlock) → TrieMap PairTrie
  | [] => ptMap
  | (idx, b) :: bs =>
    let ptMap' := addBlockPairsForY roots g8 idx b ptMap (subsetsWithRem b.a rem)
    addBlockLeaf roots rem g8 ptMap' bs

theorem addBlockPairsForZ_wf (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (idx : Nat) (b : FastBlock) (zs : List (List (Fin 8) × List (Fin 8))) (fy : Nat)
    (ptMap : TrieMap PairTrie) (hwf : WFBlockPTMap 8 ptMap) :
    WFBlockPTMap 8 (addBlockPairsForZ roots g8 idx b fy ptMap zs) := by
  induction zs generalizing ptMap with
  | nil => exact hwf
  | cons _ _ ih =>
    simp only [addBlockPairsForZ]
    exact ih _ (wfBlockPTMap_inc hwf)

theorem addBlockPairsForY_wf (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (idx : Nat) (b : FastBlock) (ys : List (List (Fin 8) × List (Fin 8)))
    (ptMap : TrieMap PairTrie) (hwf : WFBlockPTMap 8 ptMap) :
    WFBlockPTMap 8 (addBlockPairsForY roots g8 idx b ptMap ys) := by
  induction ys generalizing ptMap with
  | nil => exact hwf
  | cons _ _ ih =>
    simp only [addBlockPairsForY]
    exact ih _ (addBlockPairsForZ_wf roots g8 idx b _ _ ptMap hwf)

theorem addBlockLeaf_wf (roots rem : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (bs : List (Nat × FastBlock)) (ptMap : TrieMap PairTrie) (hwf : WFBlockPTMap 8 ptMap) :
    WFBlockPTMap 8 (addBlockLeaf roots rem g8 ptMap bs) := by
  induction bs generalizing ptMap with
  | nil => exact hwf
  | cons xb _ ih =>
    simp only [addBlockLeaf]
    exact ih _ (addBlockPairsForY_wf roots g8 xb.1 xb.2 _ ptMap hwf)

theorem addBlockPairsForZ_eval (allBlocks : List (Nat × FastBlock))
    (hnod : (allBlocks.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ allBlocks, p.1 < 2 ^ 8)
    (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (idx : Nat) (b : FastBlock) (hmem : (idx, b) ∈ allBlocks)
    (hfam_lt : ∀ cy, b.fam cy < 256) (fy : Nat) (hfy : fy < 256)
    (zs : List (List (Fin 8) × List (Fin 8)))
    (ptMap : TrieMap PairTrie) (hwf : WFBlockPTMap 8 ptMap) :
    evalBlockTrieMap allBlocks (addBlockPairsForZ roots g8 idx b fy ptMap zs) =
      evalBlockTrieMap allBlocks ptMap +
        sumList zs (fun (z, _) =>
          let z8 : Fin 8 := ⟨0, by decide⟩
          let cz := inducedCodeLen z8 g8 (roots ++ z) (b.k + b.a)
          blockLeafMult b * evalSquaresOnCodes b.rawSquares fy (b.fam cz)) := by
  induction zs generalizing ptMap with
  | nil => simp [addBlockPairsForZ, sumList]
  | cons z zs ih =>
    rcases z with ⟨zv, _⟩
    simp only [addBlockPairsForZ, sumList]
    let cz := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ zv) (b.k + b.a)
    have hfz_lt : b.fam cz < 256 := hfam_lt cz
    have hinc := evalBlockTrieMap_inc allBlocks hnod hlt ptMap hwf idx b hmem fy (b.fam cz) hfy hfz_lt
    have hrec := ih (ptMap.modify .empty (fun pt => PairTrie.inc 8 8 pt fy (b.fam cz)) 8 idx)
      (wfBlockPTMap_inc hwf)
    rw [hrec, hinc, Int.add_assoc]

theorem addBlockPairsForY_eval (allBlocks : List (Nat × FastBlock))
    (hnod : (allBlocks.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ allBlocks, p.1 < 2 ^ 8)
    (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (idx : Nat) (b : FastBlock) (hmem : (idx, b) ∈ allBlocks)
    (hfam_lt : ∀ cy, b.fam cy < 256)
    (ys : List (List (Fin 8) × List (Fin 8)))
    (ptMap : TrieMap PairTrie) (hwf : WFBlockPTMap 8 ptMap) :
    evalBlockTrieMap allBlocks (addBlockPairsForY roots g8 idx b ptMap ys) =
      evalBlockTrieMap allBlocks ptMap +
        sumList ys (fun (y, rem2) =>
          sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
            let z8 : Fin 8 := ⟨0, by decide⟩
            let cy := inducedCodeLen z8 g8 (roots ++ y) (b.k + b.a)
            let cz := inducedCodeLen z8 g8 (roots ++ z) (b.k + b.a)
            blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz))) := by
  induction ys generalizing ptMap with
  | nil => simp [addBlockPairsForY, sumList]
  | cons y ys ih =>
    rcases y with ⟨yv, rem2⟩
    simp only [addBlockPairsForY, sumList]
    let cy := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ yv) (b.k + b.a)
    have hfy_lt : b.fam cy < 256 := hfam_lt cy
    have hz := addBlockPairsForZ_eval allBlocks hnod hlt roots g8 idx b hmem hfam_lt (b.fam cy) hfy_lt
      (subsetsWithRem b.a rem2) ptMap hwf
    have hrec := ih (addBlockPairsForZ roots g8 idx b (b.fam cy) ptMap (subsetsWithRem b.a rem2))
      (addBlockPairsForZ_wf roots g8 idx b (subsetsWithRem b.a rem2) (b.fam cy) ptMap hwf)
    rw [hrec, hz, Int.add_assoc]

theorem addBlockLeaf_eval (allBlocks : List (Nat × FastBlock))
    (hnod : (allBlocks.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ allBlocks, p.1 < 2 ^ 8)
    (roots rem : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (bs : List (Nat × FastBlock))
    (hsub : ∀ p ∈ bs, p ∈ allBlocks)
    (hfam_lt : ∀ p ∈ bs, ∀ cy, p.2.fam cy < 256)
    (ptMap : TrieMap PairTrie) (hwf : WFBlockPTMap 8 ptMap) :
    evalBlockTrieMap allBlocks (addBlockLeaf roots rem g8 ptMap bs) =
      evalBlockTrieMap allBlocks ptMap +
        sumList bs (fun (_, b) =>
          sumList (subsetsWithRem b.a rem) (fun (y, rem2) =>
            sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
              let z8 : Fin 8 := ⟨0, by decide⟩
              let cy := inducedCodeLen z8 g8 (roots ++ y) (b.k + b.a)
              let cz := inducedCodeLen z8 g8 (roots ++ z) (b.k + b.a)
              blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz)))) := by
  induction bs generalizing ptMap with
  | nil => simp [addBlockLeaf, sumList]
  | cons xb bs ih =>
    rcases xb with ⟨idx, b⟩
    simp only [addBlockLeaf, sumList]
    have hmem_xb : (idx, b) ∈ (idx, b) :: bs := List.mem_cons_self
    have hy := addBlockPairsForY_eval allBlocks hnod hlt roots g8 idx b (hsub _ hmem_xb)
      (hfam_lt _ hmem_xb) (subsetsWithRem b.a rem) ptMap hwf
    have hrec := ih (fun p hp => hsub p (by simp [hp])) (fun p hp => hfam_lt p (by simp [hp]))
      (addBlockPairsForY roots g8 idx b ptMap (subsetsWithRem b.a rem))
      (addBlockPairsForY_wf roots g8 idx b (subsetsWithRem b.a rem) ptMap hwf)
    rw [hrec, hy, Int.add_assoc]

def insertBlocksTrie (depth : Nat) : List (Nat × FastBlock) → TrieMap (List (Nat × FastBlock))
  | [] => .empty
  | (idx, b) :: bs =>
    let rest := insertBlocksTrie depth bs
    if b.typeCode < 2 ^ depth then
      rest.modify [] (fun xs => (idx, b) :: xs) depth b.typeCode
    else rest

theorem insertBlocksTrie_isFullDepth (depth : Nat) (bs : List (Nat × FastBlock)) :
    TrieMap.IsFullDepth depth (insertBlocksTrie depth bs) := by
  induction bs with
  | nil => exact TrieMap.isFullDepth_empty depth
  | cons xb bs ih =>
    simp only [insertBlocksTrie]
    split
    · exact TrieMap.modify_isFullDepth [] _ depth _ _ ih
    · exact ih

theorem insertBlocksTrie_mem (depth : Nat) (bs : List (Nat × FastBlock)) :
    ∀ c p, p ∈ ((insertBlocksTrie depth bs).get? c).getD [] → p ∈ bs := by
  induction bs with
  | nil =>
    intro c p hp
    simp [insertBlocksTrie, TrieMap.get?] at hp
  | cons xb bs ih =>
    intro c p hp
    simp only [insertBlocksTrie] at hp
    split at hp
    · rcases TrieMap.get?_modify_cases [] (fun xs => xb :: xs) depth
        (insertBlocksTrie depth bs) xb.2.typeCode c (insertBlocksTrie_isFullDepth depth bs)
        with hmod | hmod
      · rw [hmod] at hp
        simp only [Option.getD_some, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · simp
        · exact List.mem_cons_of_mem _ (ih c p hp')
      · rw [hmod] at hp
        exact List.mem_cons_of_mem _ (ih c p hp)
    · exact List.mem_cons_of_mem _ (ih c p hp)

theorem insertBlocksTrie_sumList (depth : Nat) (bs : List (Nat × FastBlock))
    (c : Nat) (hc : c < 2 ^ depth) (f : Nat × FastBlock → Int) :
    sumList (((insertBlocksTrie depth bs).get? c).getD []) f =
      sumList bs (fun p => if (c == p.2.typeCode) = true then f p else 0) := by
  induction bs with
  | nil =>
    simp [insertBlocksTrie, TrieMap.get?, sumList]
  | cons xb bs ih =>
    rcases xb with ⟨idx, b⟩
    simp only [insertBlocksTrie, sumList]
    by_cases hlt : b.typeCode < 2 ^ depth
    · simp only [hlt, ↓reduceIte]
      by_cases heq : c = b.typeCode
      · subst heq
        rw [TrieMap.get?_modify_eq [] (fun xs => (idx, b) :: xs) depth _ _
          (insertBlocksTrie_isFullDepth depth bs)]
        simp only [Option.getD_some, sumList, beq_self_eq_true, ↓reduceIte]
        rw [ih]
      · have hne_beq : (c == b.typeCode) = false := beq_false_of_ne heq
        rw [TrieMap.get?_modify_ne [] (fun xs => (idx, b) :: xs) depth _ b.typeCode c
          (insertBlocksTrie_isFullDepth depth bs) hlt hc (fun h => heq h.symm)]
        rw [ih, hne_beq]
        simp
    · simp only [hlt, ↓reduceIte]
      have hne : c ≠ b.typeCode := by omega
      have hne_beq : (c == b.typeCode) = false := beq_false_of_ne hne
      rw [ih, hne_beq]
      simp

def foldPermTrie (g8 : Fin 8 → Fin 8 → Bool) :
    Nat → List (Fin 8) → List (Fin 8) →
    TrieMap (List (Nat × FastBlock)) → TrieMap PairTrie → TrieMap PairTrie
  | 0, rem, revRoots, subTrie, acc =>
    match subTrie.get? 0 with
    | none => acc
    | some bs => addBlockLeaf revRoots.reverse rem g8 acc bs
  | t + 1, rem, revRoots, subTrie, acc =>
    match subTrie with
    | .empty => acc
    | _ =>
      let roots := revRoots.reverse
      rem.foldl (fun acc1 v =>
        let sub' := stepTrie g8 v roots subTrie
        match sub' with
        | .empty => acc1
        | _ => foldPermTrie g8 t (rem.erase v) (v :: revRoots) sub' acc1
      ) acc

def foldPermTrieList (g8 : Fin 8 → Fin 8 → Bool) (t : Nat) (fullRem : List (Fin 8))
    (revRoots : List (Fin 8)) (subTrie : TrieMap (List (Nat × FastBlock)))
    (acc : TrieMap PairTrie) : List (Fin 8) → TrieMap PairTrie
  | [] => acc
  | v :: vs =>
    let roots := revRoots.reverse
    let sub' := stepTrie g8 v roots subTrie
    let acc' := match sub' with
      | .empty => acc
      | _ => foldPermTrie g8 t (fullRem.erase v) (v :: revRoots) sub' acc
    foldPermTrieList g8 t fullRem revRoots subTrie acc' vs

theorem rem_foldl_eq_foldPermTrieList (g8 : Fin 8 → Fin 8 → Bool) (t : Nat)
    (fullRem : List (Fin 8)) (revRoots : List (Fin 8))
    (subTrie : TrieMap (List (Nat × FastBlock))) (acc : TrieMap PairTrie) (xs : List (Fin 8)) :
    xs.foldl (fun acc1 v =>
      let sub' := stepTrie g8 v revRoots.reverse subTrie
      match sub' with
      | .empty => acc1
      | _ => foldPermTrie g8 t (fullRem.erase v) (v :: revRoots) sub' acc1) acc =
      foldPermTrieList g8 t fullRem revRoots subTrie acc xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons, foldPermTrieList]
    exact ih _

theorem foldPermTrie_wf (g8 : Fin 8 → Fin 8 → Bool) :
    ∀ (t : Nat) (rem revRoots : List (Fin 8))
      (subTrie : TrieMap (List (Nat × FastBlock))) (acc : TrieMap PairTrie),
      WFBlockPTMap 8 acc →
      WFBlockPTMap 8 (foldPermTrie g8 t rem revRoots subTrie acc)
  | 0, rem, revRoots, subTrie, acc, hwf => by
    simp only [foldPermTrie]
    cases hget : subTrie.get? 0 with
    | none => exact hwf
    | some bs => exact addBlockLeaf_wf revRoots.reverse rem g8 bs acc hwf
  | t + 1, rem, revRoots, subTrie, acc, hwf => by
    have hstep_list : ∀ (xs : List (Fin 8)) (cur : TrieMap PairTrie),
        WFBlockPTMap 8 cur →
        WFBlockPTMap 8 (foldPermTrieList g8 t rem revRoots subTrie cur xs) := by
      intro xs cur hcur
      induction xs generalizing cur with
      | nil => exact hcur
      | cons v vs ih =>
        simp only [foldPermTrieList]
        apply ih
        cases hs : stepTrie g8 v revRoots.reverse subTrie with
        | empty => exact hcur
        | leaf w => exact foldPermTrie_wf g8 t (rem.erase v) (v :: revRoots) (.leaf w) cur hcur
        | node lo hi => exact foldPermTrie_wf g8 t (rem.erase v) (v :: revRoots) (.node lo hi) cur hcur
    cases subTrie with
    | empty => exact hwf
    | leaf w =>
      simp only [foldPermTrie, rem_foldl_eq_foldPermTrieList]
      exact hstep_list rem acc hwf
    | node lo hi =>
      simp only [foldPermTrie, rem_foldl_eq_foldPermTrieList]
      exact hstep_list rem acc hwf

theorem foldPermTrie_empty_res (g8 : Fin 8 → Fin 8 → Bool) :
    ∀ (t : Nat) (rem revRoots : List (Fin 8)) (acc : TrieMap PairTrie),
      foldPermTrie g8 t rem revRoots .empty acc = acc
  | 0, _, _, acc => by simp [foldPermTrie, TrieMap.get?]
  | _ + 1, _, _, acc => by simp [foldPermTrie]

theorem foldPermTrie_eval (allBlocks : List (Nat × FastBlock))
    (hnod : (allBlocks.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ allBlocks, p.1 < 2 ^ 8)
    (k : Nat) (trie0 : TrieMap (List (Nat × FastBlock)))
    (hsub : ∀ c p, p ∈ (trie0.get? c).getD [] → p ∈ allBlocks ∧ p.2.k = k ∧ ∀ cy, p.2.fam cy < 256)
    (g8 : Fin 8 → Fin 8 → Bool) :
    ∀ (t : Nat) (rem revRoots : List (Fin 8)) (acc : TrieMap PairTrie),
      revRoots.length + t = k →
      WFBlockPTMap 8 acc →
      let z8 : Fin 8 := ⟨0, by decide⟩
      let roots := revRoots.reverse
      let j := roots.length
      let subTrie := TrieMap.dropBits (j * (j - 1) / 2) (inducedCodeLen z8 g8 roots j) trie0
      evalBlockTrieMap allBlocks (foldPermTrie g8 t rem revRoots subTrie acc) =
        evalBlockTrieMap allBlocks acc +
          sumPermStep rem t revRoots (fun rts rem' =>
            let c := inducedCodeLen z8 g8 rts k
            sumList ((trie0.get? c).getD []) (fun (_, b) =>
              sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
                sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
                  let cy := inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)
                  let cz := inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)
                  blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz)))))
  | 0, rem, revRoots, acc, hk, hwf => by
    intro z8 roots j subTrie
    have hjk : j = k := by simp [j, roots]; omega
    have hlt_c : inducedCodeLen z8 g8 roots k < 2 ^ (k * (k - 1) / 2) :=
      inducedCodeLen_lt z8 g8 roots k
    have hdiv0 : inducedCodeLen z8 g8 roots k >>> (k * (k - 1) / 2) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hlt_c
    have hget : subTrie.get? 0 = trie0.get? (inducedCodeLen z8 g8 roots k) := by
      dsimp [subTrie]
      rw [hjk, ← hdiv0]
      exact TrieMap.get?_dropBits (k * (k - 1) / 2) (inducedCodeLen z8 g8 roots k) trie0
    simp only [foldPermTrie, sumPermStep]
    rw [hget]
    cases hopt : trie0.get? (inducedCodeLen z8 g8 roots k) with
    | none =>
      simp [Option.getD, sumList]
    | some bs =>
      simp only [Option.getD]
      have hmem_all : ∀ p ∈ bs, p ∈ allBlocks := fun p hp =>
        (hsub _ p (by rw [hopt]; exact hp)).1
      have hfam_lt : ∀ p ∈ bs, ∀ cy, p.2.fam cy < 256 := fun p hp =>
        (hsub _ p (by rw [hopt]; exact hp)).2.2
      exact addBlockLeaf_eval allBlocks hnod hlt roots rem g8 bs hmem_all hfam_lt acc hwf
  | t + 1, rem, revRoots, acc, hk, hwf => by
    intro z8 roots j subTrie
    have hstep_match : evalBlockTrieMap allBlocks (foldPermTrie g8 (t + 1) rem revRoots subTrie acc) =
        evalBlockTrieMap allBlocks (foldPermTrieList g8 t rem revRoots subTrie acc rem) := by
      have hempty_list : ∀ xs : List (Fin 8),
          foldPermTrieList g8 t rem revRoots .empty acc xs = acc := by
        intro xs
        induction xs with
        | nil => rfl
        | cons v vs ih =>
          simp only [foldPermTrieList, stepTrie_empty]
          exact ih
      cases hst : subTrie with
      | empty =>
        simp only [foldPermTrie, hempty_list rem]
      | leaf _ =>
        simp only [foldPermTrie, rem_foldl_eq_foldPermTrieList]
      | node _ _ =>
        simp only [foldPermTrie, rem_foldl_eq_foldPermTrieList]
    rw [hstep_match]
    clear hstep_match
    rw [sumPermStep_succ]
    suffices hlist : ∀ (xs : List (Fin 8)) (cur : TrieMap PairTrie),
        WFBlockPTMap 8 cur →
        evalBlockTrieMap allBlocks (foldPermTrieList g8 t rem revRoots subTrie cur xs) =
          evalBlockTrieMap allBlocks cur +
            sumList xs (fun v =>
              sumPermStep (rem.erase v) t (v :: revRoots) (fun rts rem' =>
                let c := inducedCodeLen z8 g8 rts k
                sumList ((trie0.get? c).getD []) (fun (_, b) =>
                  sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
                    sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
                      let cy := inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)
                      let cz := inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)
                      blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz)))))) by
      exact hlist rem acc hwf
    intro xs cur hcur
    induction xs generalizing cur with
    | nil => simp [foldPermTrieList, sumList]
    | cons v vs ih =>
      simp only [foldPermTrieList, sumList]
      have hdrop : stepTrie g8 v roots subTrie =
          TrieMap.dropBits ((j + 1) * j / 2) (inducedCodeLen z8 g8 (roots ++ [v]) (j + 1)) trie0 := by
        dsimp [subTrie, roots, j]
        exact (dropBits_inducedCodeLen_step g8 roots v trie0).symm
      have hrev_next : (v :: revRoots).reverse = roots ++ [v] := by
        simp [roots, List.reverse_cons]
      have hlen_next : (v :: revRoots).length + t = k := by simp; omega
      have hj_next : (roots ++ [v]).length = j + 1 := by simp [j, roots]
      have hstep_eval :
          evalBlockTrieMap allBlocks
            (match stepTrie g8 v roots subTrie with
             | .empty => cur
             | _ => foldPermTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie) cur) =
          evalBlockTrieMap allBlocks cur +
            sumPermStep (rem.erase v) t (v :: revRoots) (fun rts rem' =>
              let c := inducedCodeLen z8 g8 rts k
              sumList ((trie0.get? c).getD []) (fun (_, b) =>
                sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
                  sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
                    let cy := inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)
                    let cz := inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)
                    blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz))))) := by
        have hrec := foldPermTrie_eval allBlocks hnod hlt k trie0 hsub g8 t (rem.erase v) (v :: revRoots)
          cur hlen_next hcur
        dsimp only at hrec
        rw [hrev_next, hj_next, Nat.add_sub_cancel, ← hdrop] at hrec
        cases hs : stepTrie g8 v roots subTrie with
        | empty =>
          rw [hs, foldPermTrie_empty_res] at hrec
          exact hrec
        | leaf w =>
          dsimp only
          rw [← hs]
          exact hrec
        | node lo hi =>
          dsimp only
          rw [← hs]
          exact hrec
      have hnext_wf : WFBlockPTMap 8
          (match stepTrie g8 v roots subTrie with
           | .empty => cur
           | _ => foldPermTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie) cur) := by
        cases hs : stepTrie g8 v roots subTrie with
        | empty => exact hcur
        | leaf _ => exact foldPermTrie_wf g8 t _ _ _ cur hcur
        | node _ _ => exact foldPermTrie_wf g8 t _ _ _ cur hcur
      have hnext_val := ih
        (match stepTrie g8 v roots subTrie with
         | .empty => cur
         | _ => foldPermTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie) cur)
        hnext_wf
      change evalBlockTrieMap allBlocks
          (foldPermTrieList g8 t rem revRoots subTrie
            (match stepTrie g8 v roots subTrie with
             | .empty => cur
             | _ => foldPermTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie) cur)
            vs) = _
      rw [hnext_val, hstep_eval, Int.add_assoc]

def foldBlocksForK (g8 : Fin 8 → Fin 8 → Bool) (k : Nat)
    (bs : List (Nat × FastBlock)) (acc : TrieMap PairTrie) : TrieMap PairTrie :=
  let trie0 := insertBlocksTrie (k * (k - 1) / 2) bs
  foldPermTrie g8 k (List.finRange 8) [] trie0 acc

theorem foldBlocksForK_wf (g8 : Fin 8 → Fin 8 → Bool) (k : Nat)
    (bs : List (Nat × FastBlock)) (acc : TrieMap PairTrie) (hwf : WFBlockPTMap 8 acc) :
    WFBlockPTMap 8 (foldBlocksForK g8 k bs acc) :=
  foldPermTrie_wf g8 k (List.finRange 8) [] _ acc hwf

theorem sumList_sumPermStep_swap {α : Type} (xs : List α)
    (rem : List (Fin 8)) (k : Nat) (acc : List (Fin 8))
    (F : α → List (Fin 8) → List (Fin 8) → Int) :
    sumList xs (fun x => sumPermStep rem k acc (F x)) =
      sumPermStep rem k acc (fun p r => sumList xs (fun x => F x p r)) := by
  induction xs with
  | nil => simp [sumList, sumPermStep_zero_fn]
  | cons _ _ ih =>
    simp only [sumList]
    rw [ih, ← sumPermStep_add_fn]

theorem foldBlocksForK_eval (allBlocks : List (Nat × FastBlock))
    (hnod : (allBlocks.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ allBlocks, p.1 < 2 ^ 8)
    (k : Nat) (hk : k ≤ 8) (bs : List (Nat × FastBlock))
    (hbs : ∀ p ∈ bs, p ∈ allBlocks ∧ p.2.k = k ∧ p.2.k + 2 * p.2.a = 8 ∧
      (∀ cy, p.2.fam cy < 256) ∧ FamPermInv p.2.k p.2.a p.2.typeCode p.2.fam)
    (g8 : Fin 8 → Fin 8 → Bool) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (acc : TrieMap PairTrie) (hwf : WFBlockPTMap 8 acc) :
    evalBlockTrieMap allBlocks (foldBlocksForK g8 k bs acc) =
      evalBlockTrieMap allBlocks acc +
        sumS8 (fun π => sumList bs (fun (_, b) =>
          evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i))) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  let D := k * (k - 1) / 2
  let trie0 := insertBlocksTrie D bs
  have hsub : ∀ c p, p ∈ (trie0.get? c).getD [] →
      p ∈ allBlocks ∧ p.2.k = k ∧ ∀ cy, p.2.fam cy < 256 := by
    intro c p hp
    have hmem := insertBlocksTrie_mem D bs c p hp
    have h1 := hbs p hmem
    exact ⟨h1.1, h1.2.1, h1.2.2.2.1⟩
  have hfold := foldPermTrie_eval allBlocks hnod hlt k trie0 hsub g8 k (List.finRange 8) [] acc
    (by simp) hwf
  have hsub0 : TrieMap.dropBits (([ ] : List (Fin 8)).reverse.length * (([ ] : List (Fin 8)).reverse.length - 1) / 2)
      (inducedCodeLen z8 g8 ([] : List (Fin 8)).reverse ([] : List (Fin 8)).reverse.length) trie0 = trie0 := rfl
  dsimp only at hfold
  change evalBlockTrieMap allBlocks (foldBlocksForK g8 k bs acc) = _
  dsimp only [foldBlocksForK]
  change evalBlockTrieMap allBlocks (foldPermTrie g8 k (List.finRange 8) [] trie0 acc) = _
  rw [← hsub0]
  dsimp only [z8] at hfold ⊢
  rw [hfold]
  congr 1
  rw [sumS8_swap_sumList]
  have heach : ∀ p ∈ bs,
      sumS8 (fun π => evalBlockCore z8 (relabel8 π g8) p.2.toBlockTerm8 id8) =
      sumPermStep (List.finRange 8) k [] (fun rts rem' =>
        if (inducedCodeLen z8 g8 rts k == p.2.typeCode) = true then
          sumList (subsetsWithRem p.2.a rem') (fun (y, rem2) =>
            sumList (subsetsWithRem p.2.a rem2) (fun (z, _) =>
              let cy := inducedCodeLen z8 g8 (rts ++ y) (p.2.k + p.2.a)
              let cz := inducedCodeLen z8 g8 (rts ++ z) (p.2.k + p.2.a)
              blockLeafMult p.2 * evalSquaresOnCodes p.2.rawSquares (p.2.fam cy) (p.2.fam cz)))
        else 0) := by
    intro p hp
    rcases p with ⟨idx, b⟩
    have hb := hbs (idx, b) hp
    have hbk : b.k = k := hb.2.1
    have hka : b.k + 2 * b.a = 8 := hb.2.2.1
    have hfam : FamPermInv b.k b.a b.typeCode b.fam := hb.2.2.2.2
    let F : List (Fin 8) → Int := fun v8 =>
      if (inducedCodeLen z8 g8 (v8.take k) k == b.typeCode) = true then
        let y := (v8.drop k).take b.a
        let z := (v8.drop (k + b.a)).take b.a
        Int.ofNat b.weight * evalSquaresOnCodes b.rawSquares
          (b.fam (inducedCodeLen z8 g8 (v8.take k ++ y) (b.k + b.a)))
          (b.fam (inducedCodeLen z8 g8 (v8.take k ++ z) (b.k + b.a)))
      else 0
    have hbridge : ∀ π : Fin 8 → Fin 8, IsPerm8 π →
        evalBlockCore z8 (relabel8 π g8) b.toBlockTerm8 id8 = F (sliceVec8 z8 π 0 8) := by
      intro π _
      have hpull_rts : inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 k) k =
          inducedCodeLen z8 g8 (sliceVec8 z8 π 0 k) k := by
        change inducedCodeLen z8 (graph8Of g8 π) (sliceVec8 z8 id8 0 k) k = _
        have hlen_rts : (sliceVec8 z8 id8 0 k).length = k := sliceVec8_length z8 id8 0 k
        rw [← inducedCodeLen_pullback z8 g8 π (sliceVec8 z8 id8 0 k) k (by omega)]
        rw [← sliceVec8_pullback z8 π id8 0 k (by omega)]
      have h8k : sliceVec8 z8 π 0 8 = sliceVec8 z8 π 0 k ++ sliceVec8 z8 π k (8 - k) := by
        have h := sliceVec8_append_zero z8 π k (8 - k)
        rw [show k + (8 - k) = 8 by omega] at h
        exact h
      have htake_rts : (sliceVec8 z8 π 0 8).take k = sliceVec8 z8 π 0 k := by
        rw [h8k, List.take_left' (sliceVec8_length z8 π 0 k)]
      have hdrop_y : ((sliceVec8 z8 π 0 8).drop k).take b.a = sliceVec8 z8 π k b.a := by
        rw [h8k, List.drop_left' (sliceVec8_length z8 π 0 k)]
        rw [show 8 - k = b.a + b.a by omega, sliceVec8_append, List.take_left' (sliceVec8_length z8 π k b.a)]
      have hdrop_z : ((sliceVec8 z8 π 0 8).drop (k + b.a)).take b.a = sliceVec8 z8 π (k + b.a) b.a := by
        have h8ka : sliceVec8 z8 π 0 8 = sliceVec8 z8 π 0 (k + b.a) ++ sliceVec8 z8 π (k + b.a) b.a := by
          have h := sliceVec8_append_zero z8 π (k + b.a) b.a
          rw [show k + b.a + b.a = 8 by omega] at h
          exact h
        rw [h8ka, List.drop_left' (sliceVec8_length z8 π 0 (k + b.a))]
        rw [List.take_of_length_le (Nat.le_of_eq (sliceVec8_length z8 π (k + b.a) b.a))]
      have hpull_y : inducedCodeLen z8 (relabel8 π g8)
          (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 b.k b.a) (b.k + b.a) =
          inducedCodeLen z8 g8 (sliceVec8 z8 π 0 k ++ sliceVec8 z8 π k b.a) (b.k + b.a) := by
        change inducedCodeLen z8 (graph8Of g8 π) _ _ = _
        have hlen : (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 b.k b.a).length = b.k + b.a := by
          simp [sliceVec8_length]
        rw [← inducedCodeLen_pullback z8 g8 π _ (b.k + b.a) (by omega), List.map_append]
        rw [← sliceVec8_pullback z8 π id8 0 b.k (by omega),
            ← sliceVec8_pullback z8 π id8 b.k b.a (by omega), hbk]
      have hpull_z : inducedCodeLen z8 (relabel8 π g8)
          (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 (b.k + b.a) b.a) (b.k + b.a) =
          inducedCodeLen z8 g8 (sliceVec8 z8 π 0 k ++ sliceVec8 z8 π (k + b.a) b.a) (b.k + b.a) := by
        change inducedCodeLen z8 (graph8Of g8 π) _ _ = _
        have hlen : (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 (b.k + b.a) b.a).length = b.k + b.a := by
          simp [sliceVec8_length]
        rw [← inducedCodeLen_pullback z8 g8 π _ (b.k + b.a) (by omega), List.map_append]
        rw [← sliceVec8_pullback z8 π id8 0 b.k (by omega),
            ← sliceVec8_pullback z8 π id8 (b.k + b.a) b.a (by omega), hbk]
      simp only [evalBlockCore, F, htake_rts, hdrop_y, hdrop_z]
      rw [hbk] at hpull_y hpull_z
      have hk_bt : b.toBlockTerm8.k = k := hbk
      have ha_bt : b.toBlockTerm8.a = b.a := rfl
      have htc_bt : b.toBlockTerm8.typeCode = b.typeCode := rfl
      have hw_bt : b.toBlockTerm8.weight = b.weight := rfl
      simp only [hk_bt, ha_bt, htc_bt, hw_bt]
      rw [hpull_rts, hpull_y, hpull_z, b.evalSquares_eq, hbk]
    rw [sumS8_eq_fact_mul_sumPermStep 8 (by omega) _ F hbridge]
    have hfact0 : Int.ofNat (factNat (8 - 8)) = 1 := rfl
    rw [hfact0, Int.one_mul]
    have h8eq : sumPermStep (List.finRange 8) 8 [] (fun p _ => F p) =
        sumPermStep (List.finRange 8) (k + (b.a + b.a)) [] (fun p _ => F p) :=
      congrArg (fun n => sumPermStep (List.finRange 8) n [] (fun p _ => F p)) (by omega)
    rw [h8eq, sumPermStep_add (List.finRange 8) k (b.a + b.a)]
    apply sumPermStep_nodup (List.finRange 8) (List.nodup_finRange 8) k []
    intro rts rem' hrts hrem_nod _
    have hrts_len : rts.length = k := by simpa using hrts
    by_cases htc : (inducedCodeLen z8 g8 rts k == b.typeCode) = true
    · simp only [htc, ↓reduceIte]
      have htc_eq : inducedCodeLen z8 g8 rts k = b.typeCode := by simpa using htc
      have htc_bk : inducedCodeLen z8 g8 rts b.k = b.typeCode := by rw [hbk]; exact htc_eq
      let G : List (Fin 8) → List (Fin 8) → Int := fun y z =>
        if (y.length == b.a && z.length == b.a) = true then
          Int.ofNat b.weight * evalSquaresOnCodes b.rawSquares
            (b.fam (inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)))
            (b.fam (inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)))
        else 0
      have hmatch : sumPermStep rem' (b.a + b.a) [] (fun yz _ => F (rts ++ yz)) =
          sumPermStep rem' (b.a + b.a) [] (fun yz _ => G (yz.take b.a) ((yz.drop b.a).take b.a)) := by
        apply sumPermStep_nodup rem' hrem_nod (b.a + b.a) []
        intro yz _ hyz _ _
        have hyz_len : yz.length = b.a + b.a := by simpa using hyz
        have hly : (yz.take b.a).length = b.a := List.length_take_of_le (by omega)
        have hlz : ((yz.drop b.a).take b.a).length = b.a := by simp; omega
        dsimp only [F, G]
        have hdz : ((rts ++ yz).drop (k + b.a)).take b.a = (yz.drop b.a).take b.a := by
          rw [show k + b.a = rts.length + b.a by rw [hrts_len], ← List.drop_drop, List.drop_left' rfl]
        rw [List.take_left' hrts_len, List.drop_left' hrts_len, hdz, htc]
        simp [hly, hlz]
      rw [hmatch]
      rw [sumPermStep_double_subsets rem' hrem_nod b.a G (fun y1 y2 z1 z2 hyperm hzperm => by
        dsimp only [G]
        by_cases hy1 : y1.length = b.a <;> by_cases hz1 : z1.length = b.a
        · have hy2 : y2.length = b.a := hyperm.length_eq.symm.trans hy1
          have hz2 : z2.length = b.a := hzperm.length_eq.symm.trans hz1
          simp only [hy1, hy2, hz1, hz2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          rw [hfam g8 rts y1 y2 hirr hsym (by omega) hy1 hyperm htc_bk,
              hfam g8 rts z1 z2 hirr hsym (by omega) hz1 hzperm htc_bk]
        · have hz2 : z2.length ≠ b.a := fun h => hz1 (hzperm.length_eq.trans h)
          simp [beq_false_of_ne hz1, beq_false_of_ne hz2]
        · have hy2 : y2.length ≠ b.a := fun h => hy1 (hyperm.length_eq.trans h)
          simp [beq_false_of_ne hy1, beq_false_of_ne hy2]
        · have hy2 : y2.length ≠ b.a := fun h => hy1 (hyperm.length_eq.trans h)
          simp [beq_false_of_ne hy1, beq_false_of_ne hy2])]
      rw [← sumList_smul]
      apply sumList_congr
      intro yr hyr
      have hspec1 := subsetsWithRem_spec b.a rem' hrem_nod yr hyr
      rw [← sumList_smul]
      apply sumList_congr
      intro zr hzr
      have hspec2 := subsetsWithRem_spec b.a yr.2 hspec1.2.1 zr hzr
      dsimp only [G, blockLeafMult]
      simp only [hspec1.1, hspec2.1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hrem8 : 8 - (b.k + 2 * b.a) = 0 := by omega
      rw [hrem8]
      have hf0 : factNat 0 = 1 := rfl
      rw [hf0, Nat.one_mul, ← Int.mul_assoc _ (Int.ofNat b.weight), int_ofNat_mul_eq]
    · have htc_f : (inducedCodeLen z8 g8 rts k == b.typeCode) = false := Bool.eq_false_iff.mpr htc
      simp only [htc_f, Bool.false_eq_true, ↓reduceIte]
      have hz2 : sumPermStep rem' (b.a + b.a) [] (fun p _ => F (rts ++ p)) =
          sumPermStep rem' (b.a + b.a) [] (fun _ _ => 0) := by
        apply sumPermStep_congr
        intro p _ _
        dsimp only [F]
        have htake : (rts ++ p).take k = rts := List.take_left' hrts_len
        rw [htake, htc_f]
        rfl
      rw [hz2, sumPermStep_zero_fn]
  rw [sumList_congr heach, sumList_sumPermStep_swap]
  apply sumPermStep_congr
  intro rts _ _
  have hc_lt : inducedCodeLen z8 g8 rts k < 2 ^ D := inducedCodeLen_lt z8 g8 rts k
  rw [insertBlocksTrie_sumList D bs (inducedCodeLen z8 g8 rts k) hc_lt]

def fastBlocksS8 (blocks : List FastBlock) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  let indexed := enumList 0 blocks
  if blocks.length ≤ 256 then
    let b0 := indexed.filter (fun p => p.2.k == 0)
    let b2 := indexed.filter (fun p => p.2.k == 2)
    let b4 := indexed.filter (fun p => p.2.k == 4)
    let b6 := indexed.filter (fun p => p.2.k == 6)
    let b8 := indexed.filter (fun p => p.2.k == 8)
    let pt0 := foldBlocksForK g8 0 b0 .empty
    let pt2 := foldBlocksForK g8 2 b2 pt0
    let pt4 := foldBlocksForK g8 4 b4 pt2
    let pt6 := foldBlocksForK g8 6 b6 pt4
    let pt8 := foldBlocksForK g8 8 b8 pt6
    evalBlockTrieMap indexed pt8
  else
    sumList blocks (fun b =>
      let pt := foldBlocksForK g8 b.k [(0, b)] .empty
      evalBlockTrieMap [(0, b)] pt)

theorem sumList_blocks_partition (indexed : List (Nat × FastBlock))
    (heven : ∀ p ∈ indexed, p.2.k = 0 ∨ p.2.k = 2 ∨ p.2.k = 4 ∨ p.2.k = 6 ∨ p.2.k = 8)
    (f : Nat × FastBlock → Int) :
    sumList (indexed.filter (fun p => p.2.k == 0)) f +
      sumList (indexed.filter (fun p => p.2.k == 2)) f +
      sumList (indexed.filter (fun p => p.2.k == 4)) f +
      sumList (indexed.filter (fun p => p.2.k == 6)) f +
      sumList (indexed.filter (fun p => p.2.k == 8)) f =
      sumList indexed f := by
  induction indexed with
  | nil => simp [sumList]
  | cons x xs ih =>
    have hxs := ih (fun p hp => heven p (by simp [hp]))
    have hx := heven x (by simp)
    simp only [List.filter_cons]
    rcases hx with h0 | h2 | h4 | h6 | h8
    · simp [h0, sumList]; omega
    · simp [h2, sumList]; omega
    · simp [h4, sumList]; omega
    · simp [h6, sumList]; omega
    · simp [h8, sumList]; omega

theorem fastBlocksS8_eq (blocks : List FastBlock)
    (hinv : ∀ b ∈ blocks, b.k + 2 * b.a = 8 ∧ (∀ cy, b.fam cy < 256) ∧ FamPermInv b.k b.a b.typeCode b.fam)
    (g8 : Fin 8 → Fin 8 → Bool) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8) :
    fastBlocksS8 blocks g8 =
      sumS8 (fun π => sumList (blocks.map FastBlock.toBlockTerm8)
        (fun b => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b (fun i => i))) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  unfold fastBlocksS8
  by_cases hlen : blocks.length ≤ 256
  · simp only [hlen, ↓reduceIte]
    let indexed := enumList 0 blocks
    have hnod : (indexed.map Prod.fst).Nodup := enumList_nodup_fst 0 blocks
    have hlt : ∀ p ∈ indexed, p.1 < 2 ^ 8 := by
      intro p hp
      have := enumList_lt_add 0 blocks p hp
      omega
    have hall : ∀ p ∈ indexed, p.2 ∈ blocks := by
      intro p hp
      have hm : p.2 ∈ indexed.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [enumList_map_snd] at hm
      exact hm
    have heven : ∀ p ∈ indexed, p.2.k = 0 ∨ p.2.k = 2 ∨ p.2.k = 4 ∨ p.2.k = 6 ∨ p.2.k = 8 := by
      intro p hp
      have := (hinv p.2 (hall p hp)).1
      omega
    have hbs : ∀ (k : Nat), ∀ p ∈ indexed.filter (fun p => p.2.k == k),
        p ∈ indexed ∧ p.2.k = k ∧ p.2.k + 2 * p.2.a = 8 ∧
        (∀ cy, p.2.fam cy < 256) ∧ FamPermInv p.2.k p.2.a p.2.typeCode p.2.fam := by
      intro k p hp
      have hp' := List.mem_filter.mp hp
      have hb := hinv p.2 (hall p hp'.1)
      exact ⟨hp'.1, by simpa using hp'.2, hb.1, hb.2.1, hb.2.2⟩
    have hwf0 : WFBlockPTMap 8 (foldBlocksForK g8 0 (indexed.filter (fun p => p.2.k == 0)) .empty) :=
      foldBlocksForK_wf g8 0 _ .empty (wfBlockPTMap_empty 8)
    have hwf2 : WFBlockPTMap 8 (foldBlocksForK g8 2 (indexed.filter (fun p => p.2.k == 2)) _) :=
      foldBlocksForK_wf g8 2 _ _ hwf0
    have hwf4 : WFBlockPTMap 8 (foldBlocksForK g8 4 (indexed.filter (fun p => p.2.k == 4)) _) :=
      foldBlocksForK_wf g8 4 _ _ hwf2
    have hwf6 : WFBlockPTMap 8 (foldBlocksForK g8 6 (indexed.filter (fun p => p.2.k == 6)) _) :=
      foldBlocksForK_wf g8 6 _ _ hwf4
    rw [foldBlocksForK_eval indexed hnod hlt 8 (by omega) _ (hbs 8) g8 hirr hsym _ hwf6]
    rw [foldBlocksForK_eval indexed hnod hlt 6 (by omega) _ (hbs 6) g8 hirr hsym _ hwf4]
    rw [foldBlocksForK_eval indexed hnod hlt 4 (by omega) _ (hbs 4) g8 hirr hsym _ hwf2]
    rw [foldBlocksForK_eval indexed hnod hlt 2 (by omega) _ (hbs 2) g8 hirr hsym _ hwf0]
    rw [foldBlocksForK_eval indexed hnod hlt 0 (by omega) _ (hbs 0) g8 hirr hsym _ (wfBlockPTMap_empty 8)]
    rw [evalBlockTrieMap_empty, Int.zero_add]
    rw [← sumS8_add, ← sumS8_add, ← sumS8_add, ← sumS8_add]
    congr 1
    funext π
    rw [sumList_blocks_partition indexed heven]
    have hmap : blocks.map FastBlock.toBlockTerm8 = indexed.map (fun p => p.2.toBlockTerm8) := by
      rw [← enumList_map_snd 0 blocks, List.map_map]
      rfl
    rw [hmap, sumList_map]
  · simp only [hlen, ↓reduceIte]
    rw [sumS8_swap_sumList, sumList_map]
    apply sumList_congr
    intro b hb
    have hbi := hinv b hb
    have hk_le : b.k ≤ 8 := by omega
    have hnod1 : ([(0, b)].map Prod.fst).Nodup := by simp
    have hlt1 : ∀ p ∈ ([(0, b)] : List (Nat × FastBlock)), p.1 < 2 ^ 8 := by simp
    have hbs1 : ∀ p ∈ ([(0, b)] : List (Nat × FastBlock)),
        p ∈ ([(0, b)] : List (Nat × FastBlock)) ∧ p.2.k = b.k ∧ p.2.k + 2 * p.2.a = 8 ∧
        (∀ cy, p.2.fam cy < 256) ∧ FamPermInv p.2.k p.2.a p.2.typeCode p.2.fam := by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by simp, rfl, hbi.1, hbi.2.1, hbi.2.2⟩
    rw [foldBlocksForK_eval [(0, b)] hnod1 hlt1 b.k hk_le [(0, b)] hbs1 g8 hirr hsym .empty
      (wfBlockPTMap_empty 8)]
    rw [evalBlockTrieMap_empty, Int.zero_add]
    simp [sumList]

/- ========================================================================= -/
/- 4. Fast Cons (`fastConsSingle`, `fastConsBaseTerm`)                       -/
/- ========================================================================= -/

def fastConsSingle (c : FastCons) (g8 : Fin 8 → Fin 8 → Bool)
    (roots rem1 : List (Fin 8)) : Int :=
  let z8 : Fin 8 := ⟨0, by decide⟩
  let k := (specMeta c.name).1
  let d := (specMeta c.name).2.1
  if (inducedCodeLen z8 g8 roots k == c.typeCode) = true then
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    let mult := Int.ofNat (factNat (8 - (k + d + c.a)) * factNat c.a)
    sumList (subsetsWithRem d rem1) (fun (ds, rem2) =>
      let gsum := fastRoleGapSum c.name g8 r0 r1 ds
      if gsum == 0 then 0
      else
        let ysum := sumList (subsetsWithRem c.a rem2) (fun (y, _) =>
          Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a))))
        Int.ofNat c.weight * gsum * mult * ysum)
  else 0

theorem fastConsSingle_eq (c : FastCons) (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (_hle : (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8)
    (hfam : FamPermInv (specMeta c.name).1 c.a c.typeCode c.lam)
    (roots rem1 : List (Fin 8)) (hroots : roots.length = (specMeta c.name).1)
    (hrem_nod : rem1.Nodup) :
    fastConsSingle c g8 roots rem1 =
      Int.ofNat (factNat (8 - ((specMeta c.name).1 + (specMeta c.name).2.1 + c.a))) *
        sumPermStep rem1 ((specMeta c.name).2.1 + c.a) [] (fun roles_y _ =>
          let k := (specMeta c.name).1
          let d := (specMeta c.name).2.1
          if (inducedCodeLen ⟨0, by decide⟩ g8 roots k == c.typeCode) = true then
            let roles := roles_y.take d
            let y := (roles_y.drop d).take c.a
            let r0 := nthDef ⟨0, by decide⟩ roots 0
            let r1 := if k == 1 then r0 else nthDef ⟨0, by decide⟩ roots 1
            let cy := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (k + c.a)
            Int.ofNat c.weight * gapOfRoles c.name g8 r0 r1 roles * Int.ofNat (c.lam cy)
          else 0) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let k := (specMeta c.name).1
  let d := (specMeta c.name).2.1
  dsimp only [fastConsSingle]
  by_cases htc : (inducedCodeLen z8 g8 roots k == c.typeCode) = true
  · have htc' : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta c.name).1 == c.typeCode) = true := htc
    simp only [htc', ↓reduceIte]
    have htc_eq : inducedCodeLen z8 g8 roots k = c.typeCode := by simpa using htc
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    rw [sumPermStep_add rem1 d c.a]
    have hinner : sumPermStep rem1 d [] (fun roles rem2 =>
        sumPermStep rem2 c.a [] (fun y _ =>
          Int.ofNat c.weight * gapOfRoles c.name g8 r0 r1 ((roles ++ y).take d) *
            Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ ((roles ++ y).drop d).take c.a) (k + c.a))))) =
        sumPermStep rem1 d [] (fun roles rem2 =>
          if roles.length = d then
            gapOfRoles c.name g8 r0 r1 roles *
              (Int.ofNat c.weight * sumPermStep rem2 c.a [] (fun y _ =>
                if y.length = c.a then
                  Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a)))
                else 0))
          else 0) := by
      apply sumPermStep_nodup rem1 hrem_nod d []
      intro roles rem2 hroles hrem2_nod _
      have hroles_len : roles.length = d := by simpa using hroles
      simp only [hroles_len, ↓reduceIte]
      have h1 : sumPermStep rem2 c.a [] (fun y _ =>
          Int.ofNat c.weight * gapOfRoles c.name g8 r0 r1 ((roles ++ y).take d) *
            Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ ((roles ++ y).drop d).take c.a) (k + c.a)))) =
          sumPermStep rem2 c.a [] (fun y _ =>
            (gapOfRoles c.name g8 r0 r1 roles * Int.ofNat c.weight) *
              if y.length = c.a then
                Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a)))
              else 0) := by
        apply sumPermStep_nodup rem2 hrem2_nod c.a []
        intro y _ hy _ _
        have hy_len : y.length = c.a := by simpa using hy
        rw [List.take_left' hroles_len, List.drop_left' hroles_len, List.take_of_length_le (Nat.le_of_eq hy_len)]
        simp only [hy_len, ↓reduceIte]
        rw [Int.mul_comm (Int.ofNat c.weight) (gapOfRoles c.name g8 r0 r1 roles)]
      rw [h1, sumPermStep_smul, Int.mul_assoc]
    dsimp only [k, d, r0, r1] at hinner
    rw [hinner]
    rw [sumPermStep_eq_sumList_subsetsWithRem rem1 d [] _ hrem_nod (fun roles r1' r2' hr => by
      have h_perm : sumPermStep r1' c.a [] (fun y _ =>
          if y.length = c.a then
            Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) ((specMeta c.name).1 + c.a)))
          else 0) =
          sumPermStep r2' c.a [] (fun y _ =>
          if y.length = c.a then
            Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) ((specMeta c.name).1 + c.a)))
          else 0) :=
        sumPermStep_perm_rem c.a r1' r2' [] _ hr (fun _ _ _ _ => rfl)
      by_cases hrl : roles.length = (specMeta c.name).2.1
      · simp only [hrl, ↓reduceIte]
        dsimp only [z8] at h_perm ⊢
        rw [h_perm]
      · simp only [hrl, ↓reduceIte])]
    rw [← sumList_smul]
    apply sumList_congr
    intro dr hdr
    rcases dr with ⟨ds, rem2⟩
    have hspec := subsetsWithRem_spec d rem1 hrem_nod (ds, rem2) hdr
    have hds_len : ds.length = d := hspec.1
    have hds_nod : ds.Nodup := by
      have hperm_nod : (ds ++ rem2).Nodup := hspec.2.2.nodup_iff.mpr hrem_nod
      exact (List.nodup_append.mp hperm_nod).1
    have hds_step : sumPermStep ds d [] (fun roles _ =>
        if roles.length = d then
          gapOfRoles c.name g8 r0 r1 roles *
            (Int.ofNat c.weight * sumPermStep rem2 c.a [] (fun y _ =>
              if y.length = c.a then Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a))) else 0))
        else 0) =
        fastRoleGapSum c.name g8 r0 r1 ds *
          (Int.ofNat c.weight * sumPermStep rem2 c.a [] (fun y _ =>
            if y.length = c.a then Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a))) else 0)) := by
      have hcon : sumPermStep ds d [] (fun roles _ =>
          if roles.length = d then
            gapOfRoles c.name g8 r0 r1 roles *
              (Int.ofNat c.weight * sumPermStep rem2 c.a [] (fun y _ =>
                if y.length = c.a then Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a))) else 0))
          else 0) =
          sumPermStep ds d [] (fun roles _ =>
            gapOfRoles c.name g8 r0 r1 roles *
              (Int.ofNat c.weight * sumPermStep rem2 c.a [] (fun y _ =>
                if y.length = c.a then Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a))) else 0))) := by
        apply sumPermStep_congr
        intro roles _ hr_len
        simp only [List.length_nil, Nat.zero_add] at hr_len
        simp [hr_len]
      rw [hcon, sumPermStep_smul_right, fastRoleGapSum_eq c.name g8 hsym r0 r1 ds hds_len hds_nod]
    dsimp only
    dsimp only [d, r0, r1] at hds_step
    rw [hds_step]
    have hy_step : sumPermStep rem2 c.a [] (fun y _ =>
        if y.length = c.a then Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a))) else 0) =
        Int.ofNat (factNat c.a) * sumList (subsetsWithRem c.a rem2) (fun (y, _) =>
          Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a)))) := by
      rw [sumPermStep_eq_fact_mul_subsetsWithRem rem2 c.a _ hspec.2.1 (fun y1 y2 _ _ hyperm _ => by
        by_cases hy1 : y1.length = c.a
        · have hy2 : y2.length = c.a := hyperm.length_eq.symm.trans hy1
          simp only [hy1, hy2, ↓reduceIte]
          congr 1
          exact hfam g8 roots y1 y2 hirr hsym hroots hy1 hyperm htc_eq
        · have hy2 : y2.length ≠ c.a := fun h => hy1 (hyperm.length_eq.trans h)
          simp [hy1, hy2])]
      congr 1
      apply sumList_congr
      intro yz hyz
      have hspec_y := subsetsWithRem_spec c.a rem2 hspec.2.1 yz hyz
      simp [hspec_y.1]
    dsimp only [k] at hy_step
    rw [hy_step]
    dsimp only [k, d, r0, r1, z8]
    by_cases hg0 : (fastRoleGapSum c.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta c.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
          else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = true
    · have hgeq : fastRoleGapSum c.name g8 (nthDef ⟨0, by decide⟩ roots 0)
          (if ((specMeta c.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
            else nthDef ⟨0, by decide⟩ roots 1) ds = 0 := by simpa using hg0
      simp only [hg0, ↓reduceIte]
      rw [hgeq]
      simp only [Int.zero_mul, Int.mul_zero]
    · have hg0_f : (fastRoleGapSum c.name g8 (nthDef ⟨0, by decide⟩ roots 0)
          (if ((specMeta c.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
            else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = false := Bool.eq_false_iff.mpr hg0
      simp only [hg0_f, Bool.false_eq_true, ↓reduceIte]
      rw [← int_ofNat_mul_eq (factNat (8 - ((specMeta c.name).1 + (specMeta c.name).2.1 + c.a))) (factNat c.a)]
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (Int.ofNat c.weight) (fastRoleGapSum c.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta c.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
          else nthDef ⟨0, by decide⟩ roots 1) ds)]
      rw [Int.mul_left_comm (Int.ofNat c.weight)
        (Int.ofNat (factNat (8 - ((specMeta c.name).1 + (specMeta c.name).2.1 + c.a))))]
      rw [Int.mul_left_comm (fastRoleGapSum c.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta c.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
          else nthDef ⟨0, by decide⟩ roots 1) ds)
        (Int.ofNat (factNat (8 - ((specMeta c.name).1 + (specMeta c.name).2.1 + c.a))))]
  · have htc_f : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta c.name).1 == c.typeCode) = false :=
      Bool.eq_false_iff.mpr htc
    simp only [htc_f, Bool.false_eq_true, ↓reduceIte]
    rw [sumPermStep_zero_fn, Int.mul_zero]

theorem evalConsCore_eq_sliced (c : FastCons) (g8 : Fin 8 → Fin 8 → Bool)
    (hle : (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8)
    (π : Fin 8 → Fin 8) :
    let z8 : Fin 8 := ⟨0, by decide⟩
    let id8 : Fin 8 → Fin 8 := fun i => i
    let k := (specMeta c.name).1
    let d := (specMeta c.name).2.1
    let t := k + d + c.a
    let vt := sliceVec8 z8 π 0 t
    let roots := vt.take k
    let roles := (vt.drop k).take d
    let y := (vt.drop (k + d)).take c.a
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    evalConsCore z8 (relabel8 π g8) c.toConsTerm8 id8 =
      if (inducedCodeLen z8 g8 roots k == c.typeCode) = true then
        Int.ofNat c.weight * gapOfRoles c.name g8 r0 r1 roles *
          Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a)))
      else 0 := by
  intro z8 id8 k d t vt roots roles y r0 r1
  have hk_cases := specMeta_k_cases c.name
  have hk_pos : 0 < k := by rcases hk_cases with h | h <;> omega
  have htk : vt = sliceVec8 z8 π 0 k ++ sliceVec8 z8 π k (d + c.a) := by
    dsimp [vt, t]
    rw [show k + d + c.a = k + (d + c.a) by omega, sliceVec8_append_zero]
  have htake_rts : roots = sliceVec8 z8 π 0 k := by
    dsimp [roots]
    rw [htk, List.take_left' (sliceVec8_length z8 π 0 k)]
  have hdrop_roles : roles = sliceVec8 z8 π k d := by
    dsimp [roles]
    rw [htk, List.drop_left' (sliceVec8_length z8 π 0 k), sliceVec8_append,
        List.take_left' (sliceVec8_length z8 π k d)]
  have hdrop_y : y = sliceVec8 z8 π (k + d) c.a := by
    dsimp [y]
    have htkd : vt = sliceVec8 z8 π 0 (k + d) ++ sliceVec8 z8 π (k + d) c.a := by
      dsimp [vt, t]
      rw [sliceVec8_append_zero]
    rw [htkd, List.drop_left' (sliceVec8_length z8 π 0 (k + d)),
        List.take_of_length_le (Nat.le_of_eq (sliceVec8_length z8 π (k + d) c.a))]
  have hpull_rts : inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 k) k =
      inducedCodeLen z8 g8 roots k := by
    change inducedCodeLen z8 (graph8Of g8 π) (sliceVec8 z8 id8 0 k) k = _
    have hlen : (sliceVec8 z8 id8 0 k).length = k := sliceVec8_length z8 id8 0 k
    rw [← inducedCodeLen_pullback z8 g8 π (sliceVec8 z8 id8 0 k) k (by omega)]
    rw [← sliceVec8_pullback z8 π id8 0 k (by omega), htake_rts]
  have hpull_y : inducedCodeLen z8 (relabel8 π g8)
      (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d) c.a) (k + c.a) =
      inducedCodeLen z8 g8 (roots ++ y) (k + c.a) := by
    change inducedCodeLen z8 (graph8Of g8 π) _ _ = _
    have hlen : (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d) c.a).length = k + c.a := by
      simp [sliceVec8_length]
    rw [← inducedCodeLen_pullback z8 g8 π _ (k + c.a) (by omega), List.map_append]
    rw [← sliceVec8_pullback z8 π id8 0 k (by omega),
        ← sliceVec8_pullback z8 π id8 (k + d) c.a (by omega), htake_rts, hdrop_y]
  have hr0_eq : r0 = π ⟨0, by decide⟩ := by
    dsimp [r0]
    rw [htake_rts]
    exact nthDef_sliceVec8 z8 π 0 k 0 hk_pos (by omega)
  have hgap_pull :
      5000 * evalTermList (relabel8 π g8) ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
          (rolesFn ⟨0, adjSwapIdx._proof_4⟩ (sliceVec8 z8 id8 k d)) (spec4N c.name) -
        253 * evalTermList (relabel8 π g8) ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
          (rolesFn ⟨0, adjSwapIdx._proof_4⟩ (sliceVec8 z8 id8 k d)) (spec4D c.name) =
      gapOfRoles c.name g8 r0 r1 roles := by
    change 5000 * evalTermList (graph8Of g8 π) _ _ (rolesFn _ _) _ -
      253 * evalTermList (graph8Of g8 π) _ _ (rolesFn _ _) _ = _
    have hp1 := evalTermList_pullback g8 π ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
      (sliceVec8 z8 id8 k d) (spec4N c.name)
    have hp2 := evalTermList_pullback g8 π ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
      (sliceVec8 z8 id8 k d) (spec4D c.name)
    rw [← hp1, ← hp2]
    rw [← sliceVec8_pullback z8 π id8 k d (by omega), ← hdrop_roles]
    have hpi0 : π ⟨0, adjSwapIdx._proof_4⟩ = r0 := hr0_eq.symm
    rw [hpi0]
    rcases hk_cases with hk1 | hk2
    · have hk1b : (k == 1) = true := beq_iff_eq.mpr hk1
      have hr1_eq : r1 = r0 := by dsimp [r1]; simp [hk1b]
      rw [hr1_eq]
      have hind := evalTermList_k1_indep_r1 g8 r0 (π ⟨1, adjSwapIdx._proof_3⟩) r0
        (rolesFn r0 roles) c.name hk1
      rw [hind.1, hind.2]
      rfl
    · have hk2b : (k == 1) = false := beq_false_of_ne (by dsimp [k]; omega)
      have hr1_eq : r1 = π ⟨1, by decide⟩ := by
        dsimp [r1]
        simp only [hk2b, Bool.false_eq_true, ↓reduceIte]
        rw [htake_rts]
        exact nthDef_sliceVec8 z8 π 0 k 1 (by omega) (by omega)
      have hpi1 : π ⟨1, adjSwapIdx._proof_3⟩ = r1 := hr1_eq.symm
      rw [hpi1]
      rfl
  change (if (inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 k) k == c.typeCode) = true then
      Int.ofNat c.weight *
        (5000 * evalTermList (relabel8 π g8) ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
            (rolesFn ⟨0, adjSwapIdx._proof_4⟩ (sliceVec8 z8 id8 k d)) (spec4N c.name) -
          253 * evalTermList (relabel8 π g8) ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
            (rolesFn ⟨0, adjSwapIdx._proof_4⟩ (sliceVec8 z8 id8 k d)) (spec4D c.name)) *
        Int.ofNat (c.lam (inducedCodeLen z8 (relabel8 π g8)
          (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d) c.a) (k + c.a)))
    else 0) = _
  rw [hpull_rts, hgap_pull, hpull_y]

def fastConsBaseTerm (c : FastCons) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  if (specMeta c.name).1 == 1 then
    sumList (List.finRange 8) (fun r0 => fastConsSingle c g8 [r0] ((List.finRange 8).erase r0))
  else
    sumList (List.finRange 8) (fun r0 =>
      sumList ((List.finRange 8).erase r0) (fun r1 =>
        fastConsSingle c g8 [r0, r1] (((List.finRange 8).erase r0).erase r1)))

theorem fastConsBaseTerm_eq (c : FastCons) (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (hle : (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8)
    (hfam : FamPermInv (specMeta c.name).1 c.a c.typeCode c.lam) :
    fastConsBaseTerm c g8 =
      sumS8 (fun π => evalConsCore ⟨0, by decide⟩ (relabel8 π g8) c.toConsTerm8 (fun i => i)) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  let k := (specMeta c.name).1
  let d := (specMeta c.name).2.1
  let t := k + d + c.a
  let F : List (Fin 8) → Int := fun vt =>
    let roots := vt.take k
    let roles := (vt.drop k).take d
    let y := (vt.drop (k + d)).take c.a
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    if (inducedCodeLen z8 g8 roots k == c.typeCode) = true then
      Int.ofNat c.weight * gapOfRoles c.name g8 r0 r1 roles *
        Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (k + c.a)))
    else 0
  rw [sumS8_eq_fact_mul_sumPermStep t hle _ F (fun π _ => evalConsCore_eq_sliced c g8 hle π)]
  rw [show t = k + (d + c.a) by omega, sumPermStep_add (List.finRange 8) k (d + c.a)]
  rw [← sumPermStep_smul]
  have hstep_k : sumPermStep (List.finRange 8) k [] (fun roots rem1 =>
      Int.ofNat (factNat (8 - t)) * sumPermStep rem1 (d + c.a) [] (fun roles_y _ => F (roots ++ roles_y))) =
      sumPermStep (List.finRange 8) k [] (fun roots rem1 => fastConsSingle c g8 roots rem1) := by
    apply sumPermStep_nodup (List.finRange 8) (List.nodup_finRange 8) k []
    intro roots rem1 hroots hrem1_nod _
    have hrts_len : roots.length = k := by simpa using hroots
    have hmatch : sumPermStep rem1 (d + c.a) [] (fun roles_y _ => F (roots ++ roles_y)) =
        sumPermStep rem1 (d + c.a) [] (fun roles_y _ =>
          if (inducedCodeLen z8 g8 roots k == c.typeCode) = true then
            let roles := roles_y.take d
            let y := (roles_y.drop d).take c.a
            let r0 := nthDef z8 roots 0
            let r1 := if k == 1 then r0 else nthDef z8 roots 1
            let cy := inducedCodeLen z8 g8 (roots ++ y) (k + c.a)
            Int.ofNat c.weight * gapOfRoles c.name g8 r0 r1 roles * Int.ofNat (c.lam cy)
          else 0) := by
      apply sumPermStep_nodup rem1 hrem1_nod (d + c.a) []
      intro roles_y _ _ _ _
      dsimp only [F]
      rw [List.take_left' hrts_len, List.drop_left' hrts_len]
      have hdy : ((roots ++ roles_y).drop (k + d)).take c.a = (roles_y.drop d).take c.a := by
        rw [show k + d = roots.length + d by rw [hrts_len], ← List.drop_drop,
            List.drop_left' rfl]
      rw [hdy]
    rw [hmatch]
    exact (fastConsSingle_eq c g8 hirr hsym hle hfam roots rem1 hrts_len hrem1_nod).symm
  rw [show k + (d + c.a) = t by dsimp only [t]; omega, hstep_k]
  unfold fastConsBaseTerm
  rcases specMeta_k_cases c.name with hk1 | hk2
  · have hkb : ((specMeta c.name).1 == 1) = true := beq_iff_eq.mpr hk1
    simp only [hkb, ↓reduceIte]
    dsimp only [k]
    rw [hk1, sumPermStep_succ]
    rfl
  · have hkb : ((specMeta c.name).1 == 1) = false := beq_false_of_ne (by omega)
    simp only [hkb, Bool.false_eq_true, ↓reduceIte]
    dsimp only [k]
    rw [hk2, sumPermStep_succ]
    apply sumList_congr
    intro r0 _
    rw [sumPermStep_succ]
    rfl

theorem fastConsSingle_pairBucket (c : FastCons) (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (hle : (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8)
    (hfam : FamPermInv (specMeta c.name).1 c.a c.typeCode c.lam)
    (hk2 : (specMeta c.name).1 = 2)
    (i j : Fin 8) (hij : i ≠ j) :
    fastConsSingle c g8 [i, j] (((List.finRange 8).erase i).erase j) +
      fastConsSingle c g8 [j, i] (((List.finRange 8).erase j).erase i) =
      sumS8 (fun π =>
        let r0 := permIndex c.toConsTerm8.perm ⟨0, adjSwapIdx._proof_4⟩
        let r1 := permIndex c.toConsTerm8.perm ⟨1, adjSwapIdx._proof_3⟩
        if (r0 == invPerm8 π i && r1 == invPerm8 π j ||
            r0 == invPerm8 π j && r1 == invPerm8 π i) = true then
          evalConsCore ⟨0, by decide⟩ (relabel8 π g8) c.toConsTerm8 (fun x => x)
        else 0) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun x => x
  let d := (specMeta c.name).2.1
  let t := 2 + d + c.a
  have hle' : t ≤ 8 := by dsimp [t]; omega
  let F : List (Fin 8) → Int := fun vt =>
    let roots := vt.take 2
    let roles := (vt.drop 2).take d
    let y := (vt.drop (2 + d)).take c.a
    let r0 := nthDef z8 roots 0
    let r1 := nthDef z8 roots 1
    let a0 := nthDef z8 vt 0
    let a1 := nthDef z8 vt 1
    if (a0 == i && a1 == j || a0 == j && a1 == i) = true then
      if (inducedCodeLen z8 g8 roots 2 == c.typeCode) = true then
        Int.ofNat c.weight * gapOfRoles c.name g8 r0 r1 roles *
          Int.ofNat (c.lam (inducedCodeLen z8 g8 (roots ++ y) (2 + c.a)))
      else 0
    else 0
  have hinv_iff : ∀ (π : Fin 8 → Fin 8) (hπ : IsPerm8 π) (r k : Fin 8),
      (r == invPerm8 π k) = (π r == k) := by
    intro π hπ r k
    cases h : (π r == k)
    · apply beq_false_of_ne
      intro heq
      have h1 : π r = π (invPerm8 π k) := congrArg π heq
      rw [invPerm8_right hπ k] at h1
      have h2 : (π r == k) = true := beq_iff_eq.mpr h1
      rw [h] at h2; cases h2
    · apply beq_iff_eq.mpr
      have h1 : π r = k := beq_iff_eq.mp h
      calc r = invPerm8 π (π r) := (invPerm8_left hπ r).symm
        _ = invPerm8 π k := by rw [h1]
  have hbridge : ∀ π : Fin 8 → Fin 8, IsPerm8 π →
      (let r0 := permIndex c.toConsTerm8.perm ⟨0, adjSwapIdx._proof_4⟩
       let r1 := permIndex c.toConsTerm8.perm ⟨1, adjSwapIdx._proof_3⟩
       if (r0 == invPerm8 π i && r1 == invPerm8 π j ||
           r0 == invPerm8 π j && r1 == invPerm8 π i) = true then
         evalConsCore z8 (relabel8 π g8) c.toConsTerm8 id8
       else 0) = F (sliceVec8 z8 π 0 t) := by
    intro π hπ
    have hperm0 : permIndex c.toConsTerm8.perm ⟨0, adjSwapIdx._proof_4⟩ = ⟨0, adjSwapIdx._proof_4⟩ := rfl
    have hperm1 : permIndex c.toConsTerm8.perm ⟨1, adjSwapIdx._proof_3⟩ = ⟨1, adjSwapIdx._proof_3⟩ := rfl
    have ha0 : nthDef z8 (sliceVec8 z8 π 0 t) 0 = π ⟨0, adjSwapIdx._proof_4⟩ :=
      nthDef_sliceVec8 z8 π 0 t 0 (by dsimp [t]; omega) (by decide)
    have ha1 : nthDef z8 (sliceVec8 z8 π 0 t) 1 = π ⟨1, adjSwapIdx._proof_3⟩ :=
      nthDef_sliceVec8 z8 π 0 t 1 (by dsimp [t]; omega) (by decide)
    dsimp only [F]
    rw [hperm0, hperm1, hinv_iff π hπ _ i, hinv_iff π hπ _ j, hinv_iff π hπ _ j, hinv_iff π hπ _ i,
        ← ha0, ← ha1]
    by_cases hcond : (nthDef z8 (sliceVec8 z8 π 0 t) 0 == i && nthDef z8 (sliceVec8 z8 π 0 t) 1 == j ||
        nthDef z8 (sliceVec8 z8 π 0 t) 0 == j && nthDef z8 (sliceVec8 z8 π 0 t) 1 == i) = true
    · simp only [hcond, ↓reduceIte]
      have hs := evalConsCore_eq_sliced c g8 hle π
      dsimp only at hs
      rw [hk2] at hs
      exact hs
    · have hcond_f : (nthDef z8 (sliceVec8 z8 π 0 t) 0 == i && nthDef z8 (sliceVec8 z8 π 0 t) 1 == j ||
          nthDef z8 (sliceVec8 z8 π 0 t) 0 == j && nthDef z8 (sliceVec8 z8 π 0 t) 1 == i) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
  rw [sumS8_eq_fact_mul_sumPermStep t hle' _ F hbridge]
  rw [show t = 2 + (d + c.a) by omega, sumPermStep_add (List.finRange 8) 2 (d + c.a)]
  rw [← sumPermStep_smul]
  have hstep2 : sumPermStep (List.finRange 8) 2 [] (fun p rem1 =>
      Int.ofNat (factNat (8 - t)) * sumPermStep rem1 (d + c.a) [] (fun roles_y _ => F (p ++ roles_y))) =
      sumPermStep (List.finRange 8) 2 [] (fun p rem1 =>
        match p with
        | [a, b] =>
          if (a == i && b == j || a == j && b == i) = true then fastConsSingle c g8 [a, b] rem1
          else 0
        | _ => 0) := by
    apply sumPermStep_nodup (List.finRange 8) (List.nodup_finRange 8) 2 []
    intro p rem1 hp hrem1_nod _
    have hp_len : p.length = 2 := by simpa using hp
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c', _⟩⟩⟩
    · simp at hp_len
    · simp at hp_len
    · by_cases hcond : (a == i && b == j || a == j && b == i) = true
      · simp only [hcond, ↓reduceIte]
        have hmatch : sumPermStep rem1 (d + c.a) [] (fun roles_y _ => F ([a, b] ++ roles_y)) =
            sumPermStep rem1 (d + c.a) [] (fun roles_y _ =>
              if (inducedCodeLen z8 g8 [a, b] (specMeta c.name).1 == c.typeCode) = true then
                let roles := roles_y.take d
                let y := (roles_y.drop d).take c.a
                let r0 := nthDef z8 [a, b] 0
                let r1 := if (specMeta c.name).1 == 1 then r0 else nthDef z8 [a, b] 1
                let cy := inducedCodeLen z8 g8 ([a, b] ++ y) ((specMeta c.name).1 + c.a)
                Int.ofNat c.weight * gapOfRoles c.name g8 r0 r1 roles * Int.ofNat (c.lam cy)
              else 0) := by
          apply sumPermStep_nodup rem1 hrem1_nod (d + c.a) []
          intro roles_y _ _ _ _
          dsimp only [F]
          have ha0 : nthDef z8 ([a, b] ++ roles_y) 0 = a := rfl
          have ha1 : nthDef z8 ([a, b] ++ roles_y) 1 = b := rfl
          rw [ha0, ha1, hcond]
          simp only [↓reduceIte]
          have ht2 : ([a, b] ++ roles_y).take 2 = [a, b] := rfl
          have hd2 : (([a, b] ++ roles_y).drop 2).take d = roles_y.take d := rfl
          have hdy : (([a, b] ++ roles_y).drop (2 + d)).take c.a = (roles_y.drop d).take c.a := by
            rw [show 2 + d = [a, b].length + d by rfl, ← List.drop_drop, List.drop_left' rfl]
          rw [ht2, hd2, hdy, hk2]
          rfl
        rw [hmatch]
        have hfeq := fastConsSingle_eq c g8 hirr hsym hle hfam [a, b] rem1 (by simp [hk2]) hrem1_nod
        dsimp only [t, d, z8]
        rw [show (2 : Nat) + (specMeta c.name).2.1 + c.a = (specMeta c.name).1 + (specMeta c.name).2.1 + c.a by omega]
        dsimp only at hfeq
        exact hfeq.symm
      · have hcond_f : (a == i && b == j || a == j && b == i) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
        have hz : sumPermStep rem1 (d + c.a) [] (fun roles_y _ => F ([a, b] ++ roles_y)) =
            sumPermStep rem1 (d + c.a) [] (fun _ _ => 0) := by
          apply sumPermStep_congr
          intro roles_y _ _
          dsimp only [F]
          have ha0 : nthDef z8 ([a, b] ++ roles_y) 0 = a := rfl
          have ha1 : nthDef z8 ([a, b] ++ roles_y) 1 = b := rfl
          rw [ha0, ha1, hcond_f]
          rfl
        rw [hz, sumPermStep_zero_fn, Int.mul_zero]
    · simp at hp_len
  rw [show 2 + (d + c.a) = t by dsimp only [t]; omega, hstep2]
  exact (sumPermStep_pairFilter i j hij (fun a b rem => fastConsSingle c g8 [a, b] rem)).symm

/- ========================================================================= -/
/- 5. Fast Locs (`fastLocSingle`, `fastLocBaseTerm`)                          -/
/- ========================================================================= -/

def buildLocPairTrieForZ (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool) (roots : List (Fin 8))
    (fy : Nat) (pt : PairTrie) : List (List (Fin 8) × List (Fin 8)) → PairTrie
  | [] => pt
  | (z, _) :: zs =>
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cz := inducedCodeLen z8 g8 (roots ++ z) ((specMeta l.name).1 + l.a)
    let fz := l.fam cz
    buildLocPairTrieForZ l g8 roots fy (PairTrie.inc 8 8 pt fy fz) zs

def buildLocPairTrieForY (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool) (roots : List (Fin 8))
    (pt : PairTrie) : List (List (Fin 8) × List (Fin 8)) → PairTrie
  | [] => pt
  | (y, rem3) :: ys =>
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cy := inducedCodeLen z8 g8 (roots ++ y) ((specMeta l.name).1 + l.a)
    let fy := l.fam cy
    let pt' := buildLocPairTrieForZ l g8 roots fy pt (subsetsWithRem l.a rem3)
    buildLocPairTrieForY l g8 roots pt' ys

def buildLocPairTrie (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool) (roots rem2 : List (Fin 8)) : PairTrie :=
  buildLocPairTrieForY l g8 roots .empty (subsetsWithRem l.a rem2)

theorem buildLocPairTrieForZ_wf (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool) (roots : List (Fin 8))
    (fy : Nat) (zs : List (List (Fin 8) × List (Fin 8))) (pt : PairTrie)
    (hwf : WellFormedPairTrie 8 8 pt) :
    WellFormedPairTrie 8 8 (buildLocPairTrieForZ l g8 roots fy pt zs) := by
  induction zs generalizing pt with
  | nil => exact hwf
  | cons _ _ ih =>
    simp only [buildLocPairTrieForZ]
    exact ih _ (PairTrie.inc_wf 8 8 pt fy _ hwf)

theorem buildLocPairTrieForY_wf (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool) (roots : List (Fin 8))
    (ys : List (List (Fin 8) × List (Fin 8))) (pt : PairTrie)
    (hwf : WellFormedPairTrie 8 8 pt) :
    WellFormedPairTrie 8 8 (buildLocPairTrieForY l g8 roots pt ys) := by
  induction ys generalizing pt with
  | nil => exact hwf
  | cons _ _ ih =>
    simp only [buildLocPairTrieForY]
    exact ih _ (buildLocPairTrieForZ_wf l g8 roots _ _ pt hwf)

theorem buildLocPairTrieForZ_eval (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool) (roots : List (Fin 8))
    (hfam_lt : ∀ cy, l.fam cy < 256) (fy : Nat) (hfy : fy < 256)
    (zs : List (List (Fin 8) × List (Fin 8))) (pt : PairTrie) (hwf : WellFormedPairTrie 8 8 pt) :
    evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 (buildLocPairTrieForZ l g8 roots fy pt zs)) =
      evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 pt) +
        sumList zs (fun (z, _) =>
          let z8 : Fin 8 := ⟨0, by decide⟩
          let cz := inducedCodeLen z8 g8 (roots ++ z) ((specMeta l.name).1 + l.a)
          evalSquaresOnCodes l.rawSquares fy (l.fam cz)) := by
  have hfy' : fy < 2 ^ 8 := by omega
  induction zs generalizing pt with
  | nil => simp [buildLocPairTrieForZ, sumList]
  | cons z zs ih =>
    rcases z with ⟨zv, _⟩
    simp only [buildLocPairTrieForZ, sumList]
    let cz := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ zv) ((specMeta l.name).1 + l.a)
    have hfz' : l.fam cz < 2 ^ 8 := by
      have := hfam_lt cz
      omega
    have hinc : evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 (PairTrie.inc 8 8 pt fy (l.fam cz))) =
        evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 pt) +
          evalSquaresOnCodes l.rawSquares fy (l.fam cz) := by
      rw [evalFactoredSOS_eq_evalSum, PairTrie.inc_evalSum 8 8 pt fy (l.fam cz) _ hwf hfy' hfz']
      rw [← evalFactoredSOS_eq_evalSum]
      rfl
    have hrec := ih (PairTrie.inc 8 8 pt fy (l.fam cz)) (PairTrie.inc_wf 8 8 pt fy (l.fam cz) hwf)
    rw [hrec, hinc, Int.add_assoc]

theorem buildLocPairTrie_eval (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool) (roots rem2 : List (Fin 8))
    (hfam_lt : ∀ cy, l.fam cy < 256) :
    evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 (buildLocPairTrie l g8 roots rem2)) =
      sumList (subsetsWithRem l.a rem2) (fun (y, rem3) =>
        sumList (subsetsWithRem l.a rem3) (fun (z, _) =>
          let z8 : Fin 8 := ⟨0, by decide⟩
          let cy := inducedCodeLen z8 g8 (roots ++ y) ((specMeta l.name).1 + l.a)
          let cz := inducedCodeLen z8 g8 (roots ++ z) ((specMeta l.name).1 + l.a)
          evalSquaresOnCodes l.rawSquares (l.fam cy) (l.fam cz))) := by
  unfold buildLocPairTrie
  suffices hgen : ∀ (ys : List (List (Fin 8) × List (Fin 8))) (pt : PairTrie),
      WellFormedPairTrie 8 8 pt →
      evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 (buildLocPairTrieForY l g8 roots pt ys)) =
        evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 pt) +
          sumList ys (fun (y, rem3) =>
            sumList (subsetsWithRem l.a rem3) (fun (z, _) =>
              let z8 : Fin 8 := ⟨0, by decide⟩
              let cy := inducedCodeLen z8 g8 (roots ++ y) ((specMeta l.name).1 + l.a)
              let cz := inducedCodeLen z8 g8 (roots ++ z) ((specMeta l.name).1 + l.a)
              evalSquaresOnCodes l.rawSquares (l.fam cy) (l.fam cz))) by
    have h0 := hgen (subsetsWithRem l.a rem2) .empty (wf_pair_empty 8 8)
    rw [evalFactoredSOS_empty, Int.zero_add] at h0
    exact h0
  intro ys pt hwf
  induction ys generalizing pt with
  | nil => simp [buildLocPairTrieForY, sumList]
  | cons y ys ih =>
    rcases y with ⟨yv, rem3⟩
    simp only [buildLocPairTrieForY, sumList]
    let cy := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ yv) ((specMeta l.name).1 + l.a)
    have hfy_lt : l.fam cy < 256 := hfam_lt cy
    have hz := buildLocPairTrieForZ_eval l g8 roots hfam_lt (l.fam cy) hfy_lt
      (subsetsWithRem l.a rem3) pt hwf
    have hrec := ih (buildLocPairTrieForZ l g8 roots (l.fam cy) pt (subsetsWithRem l.a rem3))
      (buildLocPairTrieForZ_wf l g8 roots (l.fam cy) (subsetsWithRem l.a rem3) pt hwf)
    rw [hrec, hz, Int.add_assoc]

def fastLocSingle (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool)
    (roots rem1 : List (Fin 8)) : Int :=
  let z8 : Fin 8 := ⟨0, by decide⟩
  let k := (specMeta l.name).1
  let d := (specMeta l.name).2.1
  if (inducedCodeLen z8 g8 roots k == l.typeCode) = true then
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    let mult := Int.ofNat (factNat (8 - (k + d + 2 * l.a)) * factNat l.a * factNat l.a)
    sumList (subsetsWithRem d rem1) (fun (ds, rem2) =>
      let gsum := fastRoleGapSum l.name g8 r0 r1 ds
      if gsum == 0 then 0
      else
        let pt := buildLocPairTrie l g8 roots rem2
        Int.ofNat l.weight * gsum * mult *
          evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 pt))
  else 0

theorem fastLocSingle_eq (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (_hle : (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8)
    (hfam_lt : ∀ cy, l.fam cy < 256)
    (hfam : FamPermInv (specMeta l.name).1 l.a l.typeCode l.fam)
    (roots rem1 : List (Fin 8)) (hroots : roots.length = (specMeta l.name).1)
    (hrem_nod : rem1.Nodup) :
    fastLocSingle l g8 roots rem1 =
      Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a))) *
        sumPermStep rem1 ((specMeta l.name).2.1 + (l.a + l.a)) [] (fun roles_yz _ =>
          let k := (specMeta l.name).1
          let d := (specMeta l.name).2.1
          if (inducedCodeLen ⟨0, by decide⟩ g8 roots k == l.typeCode) = true then
            let roles := roles_yz.take d
            let y := (roles_yz.drop d).take l.a
            let z := (roles_yz.drop (d + l.a)).take l.a
            let r0 := nthDef ⟨0, by decide⟩ roots 0
            let r1 := if k == 1 then r0 else nthDef ⟨0, by decide⟩ roots 1
            let cy := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (k + l.a)
            let cz := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ z) (k + l.a)
            Int.ofNat l.weight * gapOfRoles l.name g8 r0 r1 roles *
              evalSquaresOnCodes l.rawSquares (l.fam cy) (l.fam cz)
          else 0) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let k := (specMeta l.name).1
  let d := (specMeta l.name).2.1
  dsimp only [fastLocSingle]
  by_cases htc : (inducedCodeLen z8 g8 roots k == l.typeCode) = true
  · have htc' : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta l.name).1 == l.typeCode) = true := htc
    simp only [htc', ↓reduceIte]
    have htc_eq : inducedCodeLen z8 g8 roots k = l.typeCode := by simpa using htc
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    let G : List (Fin 8) → List (Fin 8) → Int := fun y z =>
      if (y.length == l.a && z.length == l.a) = true then
        evalSquaresOnCodes l.rawSquares
          (l.fam (inducedCodeLen z8 g8 (roots ++ y) (k + l.a)))
          (l.fam (inducedCodeLen z8 g8 (roots ++ z) (k + l.a)))
      else 0
    have hG_perm : ∀ y1 y2 z1 z2, y1.Perm y2 → z1.Perm z2 → G y1 z1 = G y2 z2 := by
      intro y1 y2 z1 z2 hyperm hzperm
      dsimp only [G]
      by_cases hy1 : y1.length = l.a <;> by_cases hz1 : z1.length = l.a
      · have hy2 : y2.length = l.a := hyperm.length_eq.symm.trans hy1
        have hz2 : z2.length = l.a := hzperm.length_eq.symm.trans hz1
        simp only [hy1, hy2, hz1, hz2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [hfam g8 roots y1 y2 hirr hsym hroots hy1 hyperm htc_eq,
            hfam g8 roots z1 z2 hirr hsym hroots hz1 hzperm htc_eq]
      · have hz2 : z2.length ≠ l.a := fun h => hz1 (hzperm.length_eq.trans h)
        simp [beq_false_of_ne hz1, beq_false_of_ne hz2]
      · have hy2 : y2.length ≠ l.a := fun h => hy1 (hyperm.length_eq.trans h)
        simp [beq_false_of_ne hy1, beq_false_of_ne hy2]
      · have hy2 : y2.length ≠ l.a := fun h => hy1 (hyperm.length_eq.trans h)
        simp [beq_false_of_ne hy1, beq_false_of_ne hy2]
    rw [sumPermStep_add rem1 d (l.a + l.a)]
    have hinner : sumPermStep rem1 d [] (fun roles rem2 =>
        sumPermStep rem2 (l.a + l.a) [] (fun yz _ =>
          Int.ofNat l.weight * gapOfRoles l.name g8 r0 r1 ((roles ++ yz).take d) *
            evalSquaresOnCodes l.rawSquares
              (l.fam (inducedCodeLen z8 g8 (roots ++ ((roles ++ yz).drop d).take l.a) (k + l.a)))
              (l.fam (inducedCodeLen z8 g8 (roots ++ ((roles ++ yz).drop (d + l.a)).take l.a) (k + l.a))))) =
        sumPermStep rem1 d [] (fun roles rem2 =>
          if roles.length = d then
            gapOfRoles l.name g8 r0 r1 roles *
              (Int.ofNat l.weight * sumPermStep rem2 (l.a + l.a) [] (fun yz _ =>
                G (yz.take l.a) ((yz.drop l.a).take l.a)))
          else 0) := by
      apply sumPermStep_nodup rem1 hrem_nod d []
      intro roles rem2 hroles hrem2_nod _
      have hroles_len : roles.length = d := by simpa using hroles
      simp only [hroles_len, ↓reduceIte]
      have h1 : sumPermStep rem2 (l.a + l.a) [] (fun yz _ =>
          Int.ofNat l.weight * gapOfRoles l.name g8 r0 r1 ((roles ++ yz).take d) *
            evalSquaresOnCodes l.rawSquares
              (l.fam (inducedCodeLen z8 g8 (roots ++ ((roles ++ yz).drop d).take l.a) (k + l.a)))
              (l.fam (inducedCodeLen z8 g8 (roots ++ ((roles ++ yz).drop (d + l.a)).take l.a) (k + l.a)))) =
          sumPermStep rem2 (l.a + l.a) [] (fun yz _ =>
            (gapOfRoles l.name g8 r0 r1 roles * Int.ofNat l.weight) *
              G (yz.take l.a) ((yz.drop l.a).take l.a)) := by
        apply sumPermStep_nodup rem2 hrem2_nod (l.a + l.a) []
        intro yz _ hyz _ _
        have hyz_len : yz.length = l.a + l.a := by simpa using hyz
        have hly : (yz.take l.a).length = l.a := List.length_take_of_le (by omega)
        have hlz : ((yz.drop l.a).take l.a).length = l.a := by simp; omega
        have hdd : ((roles ++ yz).drop (d + l.a)).take l.a = (yz.drop l.a).take l.a := by
          rw [show d + l.a = roles.length + l.a by rw [hroles_len], ← List.drop_drop,
              List.drop_left' rfl]
        rw [List.take_left' hroles_len, List.drop_left' hroles_len, hdd]
        dsimp only [G]
        simp only [hly, hlz, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [Int.mul_comm (Int.ofNat l.weight) (gapOfRoles l.name g8 r0 r1 roles)]
      rw [h1, sumPermStep_smul, Int.mul_assoc]
    dsimp only [k, d, r0, r1] at hinner
    rw [hinner]
    rw [sumPermStep_eq_sumList_subsetsWithRem rem1 d [] _ hrem_nod (fun roles r1' r2' hr => by
      have h_perm : sumPermStep r1' (l.a + l.a) [] (fun yz _ => G (yz.take l.a) ((yz.drop l.a).take l.a)) =
          sumPermStep r2' (l.a + l.a) [] (fun yz _ => G (yz.take l.a) ((yz.drop l.a).take l.a)) :=
        sumPermStep_perm_rem (l.a + l.a) r1' r2' [] _ hr (fun _ _ _ _ => rfl)
      by_cases hrl : roles.length = (specMeta l.name).2.1
      · simp only [hrl, ↓reduceIte]
        dsimp only [z8] at h_perm ⊢
        rw [h_perm]
      · simp only [hrl, ↓reduceIte])]
    rw [← sumList_smul]
    apply sumList_congr
    intro dr hdr
    rcases dr with ⟨ds, rem2⟩
    have hspec := subsetsWithRem_spec d rem1 hrem_nod (ds, rem2) hdr
    have hds_len : ds.length = d := hspec.1
    have hds_nod : ds.Nodup := by
      have hperm_nod : (ds ++ rem2).Nodup := hspec.2.2.nodup_iff.mpr hrem_nod
      exact (List.nodup_append.mp hperm_nod).1
    have hds_step : sumPermStep ds d [] (fun roles _ =>
        if roles.length = d then
          gapOfRoles l.name g8 r0 r1 roles *
            (Int.ofNat l.weight * sumPermStep rem2 (l.a + l.a) [] (fun yz _ =>
              G (yz.take l.a) ((yz.drop l.a).take l.a)))
        else 0) =
        fastRoleGapSum l.name g8 r0 r1 ds *
          (Int.ofNat l.weight * sumPermStep rem2 (l.a + l.a) [] (fun yz _ =>
            G (yz.take l.a) ((yz.drop l.a).take l.a))) := by
      have hcon : sumPermStep ds d [] (fun roles _ =>
          if roles.length = d then
            gapOfRoles l.name g8 r0 r1 roles *
              (Int.ofNat l.weight * sumPermStep rem2 (l.a + l.a) [] (fun yz _ =>
                G (yz.take l.a) ((yz.drop l.a).take l.a)))
          else 0) =
          sumPermStep ds d [] (fun roles _ =>
            gapOfRoles l.name g8 r0 r1 roles *
              (Int.ofNat l.weight * sumPermStep rem2 (l.a + l.a) [] (fun yz _ =>
                G (yz.take l.a) ((yz.drop l.a).take l.a)))) := by
        apply sumPermStep_congr
        intro roles _ hr_len
        simp only [List.length_nil, Nat.zero_add] at hr_len
        simp [hr_len]
      rw [hcon, sumPermStep_smul_right, fastRoleGapSum_eq l.name g8 hsym r0 r1 ds hds_len hds_nod]
    dsimp only
    dsimp only [d, r0, r1] at hds_step
    rw [hds_step]
    rw [sumPermStep_double_subsets rem2 hspec.2.1 l.a G hG_perm]
    have hG_match : sumList (subsetsWithRem l.a rem2) (fun (y, rem3) =>
        sumList (subsetsWithRem l.a rem3) (fun (z, _) => G y z)) =
        evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 (buildLocPairTrie l g8 roots rem2)) := by
      rw [buildLocPairTrie_eval l g8 roots rem2 hfam_lt]
      apply sumList_congr
      intro yr hyr
      have hsp1 := subsetsWithRem_spec l.a rem2 hspec.2.1 yr hyr
      apply sumList_congr
      intro zr hzr
      have hsp2 := subsetsWithRem_spec l.a yr.2 hsp1.2.1 zr hzr
      dsimp only [G]
      simp only [hsp1.1, hsp2.1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rfl
    rw [hG_match]
    dsimp only [k, d, r0, r1, z8]
    by_cases hg0 : (fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
          else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = true
    · have hgeq : fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
          (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
            else nthDef ⟨0, by decide⟩ roots 1) ds = 0 := by simpa using hg0
      simp only [hg0, ↓reduceIte]
      rw [hgeq]
      simp only [Int.zero_mul, Int.mul_zero]
    · have hg0_f : (fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
          (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
            else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = false := Bool.eq_false_iff.mpr hg0
      simp only [hg0_f, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mul_assoc (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a))) (factNat l.a) (factNat l.a)]
      rw [← int_ofNat_mul_eq (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a))) (factNat l.a * factNat l.a)]
      rw [show (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a =
          (specMeta l.name).1 + (specMeta l.name).2.1 + (l.a + l.a) by omega]
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (Int.ofNat l.weight) (fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
          else nthDef ⟨0, by decide⟩ roots 1) ds)]
      rw [Int.mul_left_comm (Int.ofNat l.weight)
        (Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + (l.a + l.a)))))]
      rw [Int.mul_left_comm (fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0
          else nthDef ⟨0, by decide⟩ roots 1) ds)
        (Int.ofNat (factNat (8 - ((specMeta l.name).1 + (specMeta l.name).2.1 + (l.a + l.a)))))]
  · have htc_f : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta l.name).1 == l.typeCode) = false :=
      Bool.eq_false_iff.mpr htc
    simp only [htc_f, Bool.false_eq_true, ↓reduceIte]
    rw [sumPermStep_zero_fn, Int.mul_zero]

theorem evalLocCore_eq_sliced (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool)
    (hle : (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8)
    (π : Fin 8 → Fin 8) :
    let z8 : Fin 8 := ⟨0, by decide⟩
    let id8 : Fin 8 → Fin 8 := fun i => i
    let k := (specMeta l.name).1
    let d := (specMeta l.name).2.1
    let t := k + d + (l.a + l.a)
    let vt := sliceVec8 z8 π 0 t
    let roots := vt.take k
    let roles := (vt.drop k).take d
    let y := (vt.drop (k + d)).take l.a
    let z := (vt.drop (k + d + l.a)).take l.a
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    evalLocCore z8 (relabel8 π g8) l.toLocTerm8 id8 =
      if (inducedCodeLen z8 g8 roots k == l.typeCode) = true then
        Int.ofNat l.weight * gapOfRoles l.name g8 r0 r1 roles *
          evalSquaresOnCodes l.rawSquares
            (l.fam (inducedCodeLen z8 g8 (roots ++ y) (k + l.a)))
            (l.fam (inducedCodeLen z8 g8 (roots ++ z) (k + l.a)))
      else 0 := by
  intro z8 id8 k d t vt roots roles y z r0 r1
  have hk_cases := specMeta_k_cases l.name
  have hk_pos : 0 < k := by rcases hk_cases with h | h <;> omega
  have htk : vt = sliceVec8 z8 π 0 k ++ sliceVec8 z8 π k (d + (l.a + l.a)) := by
    dsimp [vt, t]
    rw [show k + d + (l.a + l.a) = k + (d + (l.a + l.a)) by omega, sliceVec8_append_zero]
  have htake_rts : roots = sliceVec8 z8 π 0 k := by
    dsimp [roots]
    rw [htk, List.take_left' (sliceVec8_length z8 π 0 k)]
  have hdrop_roles : roles = sliceVec8 z8 π k d := by
    dsimp [roles]
    rw [htk, List.drop_left' (sliceVec8_length z8 π 0 k), sliceVec8_append,
        List.take_left' (sliceVec8_length z8 π k d)]
  have hdrop_y : y = sliceVec8 z8 π (k + d) l.a := by
    dsimp [y]
    have htkd : vt = sliceVec8 z8 π 0 (k + d) ++ sliceVec8 z8 π (k + d) (l.a + l.a) := by
      dsimp [vt, t]
      rw [show k + d + (l.a + l.a) = (k + d) + (l.a + l.a) by omega, sliceVec8_append_zero]
    rw [htkd, List.drop_left' (sliceVec8_length z8 π 0 (k + d)), sliceVec8_append,
        List.take_left' (sliceVec8_length z8 π (k + d) l.a)]
  have hdrop_z : z = sliceVec8 z8 π (k + d + l.a) l.a := by
    dsimp [z]
    have htkda : vt = sliceVec8 z8 π 0 (k + d + l.a) ++ sliceVec8 z8 π (k + d + l.a) l.a := by
      dsimp [vt, t]
      rw [show k + d + (l.a + l.a) = (k + d + l.a) + l.a by omega, sliceVec8_append_zero]
    rw [htkda, List.drop_left' (sliceVec8_length z8 π 0 (k + d + l.a)),
        List.take_of_length_le (Nat.le_of_eq (sliceVec8_length z8 π (k + d + l.a) l.a))]
  have hpull_rts : inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 k) k =
      inducedCodeLen z8 g8 roots k := by
    change inducedCodeLen z8 (graph8Of g8 π) (sliceVec8 z8 id8 0 k) k = _
    have hlen : (sliceVec8 z8 id8 0 k).length = k := sliceVec8_length z8 id8 0 k
    rw [← inducedCodeLen_pullback z8 g8 π (sliceVec8 z8 id8 0 k) k (by omega)]
    rw [← sliceVec8_pullback z8 π id8 0 k (by omega), htake_rts]
  have hpull_y : inducedCodeLen z8 (relabel8 π g8)
      (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d) l.a) (k + l.a) =
      inducedCodeLen z8 g8 (roots ++ y) (k + l.a) := by
    change inducedCodeLen z8 (graph8Of g8 π) _ _ = _
    have hlen : (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d) l.a).length = k + l.a := by
      simp [sliceVec8_length]
    rw [← inducedCodeLen_pullback z8 g8 π _ (k + l.a) (by omega), List.map_append]
    rw [← sliceVec8_pullback z8 π id8 0 k (by omega),
        ← sliceVec8_pullback z8 π id8 (k + d) l.a (by omega), htake_rts, hdrop_y]
  have hpull_z : inducedCodeLen z8 (relabel8 π g8)
      (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d + l.a) l.a) (k + l.a) =
      inducedCodeLen z8 g8 (roots ++ z) (k + l.a) := by
    change inducedCodeLen z8 (graph8Of g8 π) _ _ = _
    have hlen : (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d + l.a) l.a).length = k + l.a := by
      simp [sliceVec8_length]
    rw [← inducedCodeLen_pullback z8 g8 π _ (k + l.a) (by omega), List.map_append]
    rw [← sliceVec8_pullback z8 π id8 0 k (by omega),
        ← sliceVec8_pullback z8 π id8 (k + d + l.a) l.a (by omega), htake_rts, hdrop_z]
  have hr0_eq : r0 = π ⟨0, by decide⟩ := by
    dsimp [r0]
    rw [htake_rts]
    exact nthDef_sliceVec8 z8 π 0 k 0 hk_pos (by omega)
  have hgap_pull :
      5000 * evalTermList (relabel8 π g8) ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
          (rolesFn ⟨0, adjSwapIdx._proof_4⟩ (sliceVec8 z8 id8 k d)) (spec4N l.name) -
        253 * evalTermList (relabel8 π g8) ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
          (rolesFn ⟨0, adjSwapIdx._proof_4⟩ (sliceVec8 z8 id8 k d)) (spec4D l.name) =
      gapOfRoles l.name g8 r0 r1 roles := by
    change 5000 * evalTermList (graph8Of g8 π) _ _ (rolesFn _ _) _ -
      253 * evalTermList (graph8Of g8 π) _ _ (rolesFn _ _) _ = _
    have hp1 := evalTermList_pullback g8 π ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
      (sliceVec8 z8 id8 k d) (spec4N l.name)
    have hp2 := evalTermList_pullback g8 π ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
      (sliceVec8 z8 id8 k d) (spec4D l.name)
    rw [← hp1, ← hp2]
    rw [← sliceVec8_pullback z8 π id8 k d (by omega), ← hdrop_roles]
    have hpi0 : π ⟨0, adjSwapIdx._proof_4⟩ = r0 := hr0_eq.symm
    rw [hpi0]
    rcases hk_cases with hk1 | hk2
    · have hk1b : (k == 1) = true := beq_iff_eq.mpr hk1
      have hr1_eq : r1 = r0 := by dsimp [r1]; simp [hk1b]
      rw [hr1_eq]
      have hind := evalTermList_k1_indep_r1 g8 r0 (π ⟨1, adjSwapIdx._proof_3⟩) r0
        (rolesFn r0 roles) l.name hk1
      rw [hind.1, hind.2]
      rfl
    · have hk2b : (k == 1) = false := beq_false_of_ne (by dsimp [k]; omega)
      have hr1_eq : r1 = π ⟨1, by decide⟩ := by
        dsimp [r1]
        simp only [hk2b, Bool.false_eq_true, ↓reduceIte]
        rw [htake_rts]
        exact nthDef_sliceVec8 z8 π 0 k 1 (by omega) (by omega)
      have hpi1 : π ⟨1, adjSwapIdx._proof_3⟩ = r1 := hr1_eq.symm
      rw [hpi1]
      rfl
  change (if (inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 k) k == l.typeCode) = true then
      Int.ofNat l.weight *
        (5000 * evalTermList (relabel8 π g8) ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
            (rolesFn ⟨0, adjSwapIdx._proof_4⟩ (sliceVec8 z8 id8 k d)) (spec4N l.name) -
          253 * evalTermList (relabel8 π g8) ⟨0, adjSwapIdx._proof_4⟩ ⟨1, adjSwapIdx._proof_3⟩
            (rolesFn ⟨0, adjSwapIdx._proof_4⟩ (sliceVec8 z8 id8 k d)) (spec4D l.name)) *
        evalSquaresOnCodes l.toLocTerm8.squares
          (inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d) l.a) (k + l.a))
          (inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 k ++ sliceVec8 z8 id8 (k + d + l.a) l.a) (k + l.a))
    else 0) = _
  rw [hpull_rts, hgap_pull, hpull_y, hpull_z, l.evalSquares_eq]

def fastLocBaseTerm (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  if (specMeta l.name).1 == 1 then
    sumList (List.finRange 8) (fun r0 => fastLocSingle l g8 [r0] ((List.finRange 8).erase r0))
  else
    sumList (List.finRange 8) (fun r0 =>
      sumList ((List.finRange 8).erase r0) (fun r1 =>
        fastLocSingle l g8 [r0, r1] (((List.finRange 8).erase r0).erase r1)))

theorem fastLocBaseTerm_eq (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (hle : (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8)
    (hfam_lt : ∀ cy, l.fam cy < 256)
    (hfam : FamPermInv (specMeta l.name).1 l.a l.typeCode l.fam) :
    fastLocBaseTerm l g8 =
      sumS8 (fun π => evalLocCore ⟨0, by decide⟩ (relabel8 π g8) l.toLocTerm8 (fun i => i)) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  let k := (specMeta l.name).1
  let d := (specMeta l.name).2.1
  let t := k + d + (l.a + l.a)
  have hle' : t ≤ 8 := by dsimp [t]; omega
  let F : List (Fin 8) → Int := fun vt =>
    let roots := vt.take k
    let roles := (vt.drop k).take d
    let y := (vt.drop (k + d)).take l.a
    let z := (vt.drop (k + d + l.a)).take l.a
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    if (inducedCodeLen z8 g8 roots k == l.typeCode) = true then
      Int.ofNat l.weight * gapOfRoles l.name g8 r0 r1 roles *
        evalSquaresOnCodes l.rawSquares
          (l.fam (inducedCodeLen z8 g8 (roots ++ y) (k + l.a)))
          (l.fam (inducedCodeLen z8 g8 (roots ++ z) (k + l.a)))
    else 0
  rw [sumS8_eq_fact_mul_sumPermStep t hle' _ F (fun π _ => evalLocCore_eq_sliced l g8 hle π)]
  rw [show t = k + (d + (l.a + l.a)) by omega, sumPermStep_add (List.finRange 8) k (d + (l.a + l.a))]
  rw [← sumPermStep_smul]
  have hstep_k : sumPermStep (List.finRange 8) k [] (fun roots rem1 =>
      Int.ofNat (factNat (8 - t)) * sumPermStep rem1 (d + (l.a + l.a)) [] (fun roles_yz _ => F (roots ++ roles_yz))) =
      sumPermStep (List.finRange 8) k [] (fun roots rem1 => fastLocSingle l g8 roots rem1) := by
    apply sumPermStep_nodup (List.finRange 8) (List.nodup_finRange 8) k []
    intro roots rem1 hroots hrem1_nod _
    have hrts_len : roots.length = k := by simpa using hroots
    have hmatch : sumPermStep rem1 (d + (l.a + l.a)) [] (fun roles_yz _ => F (roots ++ roles_yz)) =
        sumPermStep rem1 (d + (l.a + l.a)) [] (fun roles_yz _ =>
          if (inducedCodeLen z8 g8 roots k == l.typeCode) = true then
            let roles := roles_yz.take d
            let y := (roles_yz.drop d).take l.a
            let z := (roles_yz.drop (d + l.a)).take l.a
            let r0 := nthDef z8 roots 0
            let r1 := if k == 1 then r0 else nthDef z8 roots 1
            let cy := inducedCodeLen z8 g8 (roots ++ y) (k + l.a)
            let cz := inducedCodeLen z8 g8 (roots ++ z) (k + l.a)
            Int.ofNat l.weight * gapOfRoles l.name g8 r0 r1 roles *
              evalSquaresOnCodes l.rawSquares (l.fam cy) (l.fam cz)
          else 0) := by
      apply sumPermStep_nodup rem1 hrem1_nod (d + (l.a + l.a)) []
      intro roles_yz _ _ _ _
      dsimp only [F]
      rw [List.take_left' hrts_len, List.drop_left' hrts_len]
      have hdy : ((roots ++ roles_yz).drop (k + d)).take l.a = (roles_yz.drop d).take l.a := by
        rw [show k + d = roots.length + d by rw [hrts_len], ← List.drop_drop, List.drop_left' rfl]
      have hdz : ((roots ++ roles_yz).drop (k + d + l.a)).take l.a = (roles_yz.drop (d + l.a)).take l.a := by
        rw [show k + d + l.a = roots.length + (d + l.a) by rw [hrts_len]; omega,
            ← List.drop_drop, List.drop_left' rfl]
      rw [hdy, hdz]
    rw [hmatch]
    have hfeq := fastLocSingle_eq l g8 hirr hsym hle hfam_lt hfam roots rem1 hrts_len hrem1_nod
    dsimp only [t, k, d]
    rw [show (specMeta l.name).1 + (specMeta l.name).2.1 + (l.a + l.a) =
        (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a by omega]
    exact hfeq.symm
  rw [show k + (d + (l.a + l.a)) = t by dsimp only [t]; omega, hstep_k]
  unfold fastLocBaseTerm
  rcases specMeta_k_cases l.name with hk1 | hk2
  · have hkb : ((specMeta l.name).1 == 1) = true := beq_iff_eq.mpr hk1
    simp only [hkb, ↓reduceIte]
    dsimp only [k]
    rw [hk1, sumPermStep_succ]
    rfl
  · have hkb : ((specMeta l.name).1 == 1) = false := beq_false_of_ne (by omega)
    simp only [hkb, Bool.false_eq_true, ↓reduceIte]
    dsimp only [k]
    rw [hk2, sumPermStep_succ]
    apply sumList_congr
    intro r0 _
    rw [sumPermStep_succ]
    rfl

theorem fastLocSingle_pairBucket (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool)
    (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (hle : (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8)
    (hfam_lt : ∀ cy, l.fam cy < 256)
    (hfam : FamPermInv (specMeta l.name).1 l.a l.typeCode l.fam)
    (hk2 : (specMeta l.name).1 = 2)
    (i j : Fin 8) (hij : i ≠ j) :
    fastLocSingle l g8 [i, j] (((List.finRange 8).erase i).erase j) +
      fastLocSingle l g8 [j, i] (((List.finRange 8).erase j).erase i) =
      sumS8 (fun π =>
        let r0 := permIndex l.toLocTerm8.perm ⟨0, adjSwapIdx._proof_4⟩
        let r1 := permIndex l.toLocTerm8.perm ⟨1, adjSwapIdx._proof_3⟩
        if (r0 == invPerm8 π i && r1 == invPerm8 π j ||
            r0 == invPerm8 π j && r1 == invPerm8 π i) = true then
          evalLocCore ⟨0, by decide⟩ (relabel8 π g8) l.toLocTerm8 (fun x => x)
        else 0) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun x => x
  let d := (specMeta l.name).2.1
  let t := 2 + d + (l.a + l.a)
  have hle' : t ≤ 8 := by dsimp [t]; omega
  let F : List (Fin 8) → Int := fun vt =>
    let roots := vt.take 2
    let roles := (vt.drop 2).take d
    let y := (vt.drop (2 + d)).take l.a
    let z := (vt.drop (2 + d + l.a)).take l.a
    let r0 := nthDef z8 roots 0
    let r1 := nthDef z8 roots 1
    let a0 := nthDef z8 vt 0
    let a1 := nthDef z8 vt 1
    if (a0 == i && a1 == j || a0 == j && a1 == i) = true then
      if (inducedCodeLen z8 g8 roots 2 == l.typeCode) = true then
        Int.ofNat l.weight * gapOfRoles l.name g8 r0 r1 roles *
          evalSquaresOnCodes l.rawSquares
            (l.fam (inducedCodeLen z8 g8 (roots ++ y) (2 + l.a)))
            (l.fam (inducedCodeLen z8 g8 (roots ++ z) (2 + l.a)))
      else 0
    else 0
  have hinv_iff : ∀ (π : Fin 8 → Fin 8) (hπ : IsPerm8 π) (r k : Fin 8),
      (r == invPerm8 π k) = (π r == k) := by
    intro π hπ r k
    cases h : (π r == k)
    · apply beq_false_of_ne
      intro heq
      have h1 : π r = π (invPerm8 π k) := congrArg π heq
      rw [invPerm8_right hπ k] at h1
      have h2 : (π r == k) = true := beq_iff_eq.mpr h1
      rw [h] at h2; cases h2
    · apply beq_iff_eq.mpr
      have h1 : π r = k := beq_iff_eq.mp h
      calc r = invPerm8 π (π r) := (invPerm8_left hπ r).symm
        _ = invPerm8 π k := by rw [h1]
  have hbridge : ∀ π : Fin 8 → Fin 8, IsPerm8 π →
      (let r0 := permIndex l.toLocTerm8.perm ⟨0, adjSwapIdx._proof_4⟩
       let r1 := permIndex l.toLocTerm8.perm ⟨1, adjSwapIdx._proof_3⟩
       if (r0 == invPerm8 π i && r1 == invPerm8 π j ||
           r0 == invPerm8 π j && r1 == invPerm8 π i) = true then
         evalLocCore z8 (relabel8 π g8) l.toLocTerm8 id8
       else 0) = F (sliceVec8 z8 π 0 t) := by
    intro π hπ
    have hperm0 : permIndex l.toLocTerm8.perm ⟨0, adjSwapIdx._proof_4⟩ = ⟨0, adjSwapIdx._proof_4⟩ := rfl
    have hperm1 : permIndex l.toLocTerm8.perm ⟨1, adjSwapIdx._proof_3⟩ = ⟨1, adjSwapIdx._proof_3⟩ := rfl
    have ha0 : nthDef z8 (sliceVec8 z8 π 0 t) 0 = π ⟨0, adjSwapIdx._proof_4⟩ :=
      nthDef_sliceVec8 z8 π 0 t 0 (by dsimp [t]; omega) (by decide)
    have ha1 : nthDef z8 (sliceVec8 z8 π 0 t) 1 = π ⟨1, adjSwapIdx._proof_3⟩ :=
      nthDef_sliceVec8 z8 π 0 t 1 (by dsimp [t]; omega) (by decide)
    dsimp only [F]
    rw [hperm0, hperm1, hinv_iff π hπ _ i, hinv_iff π hπ _ j, hinv_iff π hπ _ j, hinv_iff π hπ _ i,
        ← ha0, ← ha1]
    by_cases hcond : (nthDef z8 (sliceVec8 z8 π 0 t) 0 == i && nthDef z8 (sliceVec8 z8 π 0 t) 1 == j ||
        nthDef z8 (sliceVec8 z8 π 0 t) 0 == j && nthDef z8 (sliceVec8 z8 π 0 t) 1 == i) = true
    · simp only [hcond, ↓reduceIte]
      have hs := evalLocCore_eq_sliced l g8 hle π
      dsimp only at hs
      rw [hk2] at hs
      exact hs
    · have hcond_f : (nthDef z8 (sliceVec8 z8 π 0 t) 0 == i && nthDef z8 (sliceVec8 z8 π 0 t) 1 == j ||
          nthDef z8 (sliceVec8 z8 π 0 t) 0 == j && nthDef z8 (sliceVec8 z8 π 0 t) 1 == i) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
  rw [sumS8_eq_fact_mul_sumPermStep t hle' _ F hbridge]
  rw [show t = 2 + (d + (l.a + l.a)) by omega, sumPermStep_add (List.finRange 8) 2 (d + (l.a + l.a))]
  rw [← sumPermStep_smul]
  have hstep2 : sumPermStep (List.finRange 8) 2 [] (fun p rem1 =>
      Int.ofNat (factNat (8 - t)) * sumPermStep rem1 (d + (l.a + l.a)) [] (fun roles_yz _ => F (p ++ roles_yz))) =
      sumPermStep (List.finRange 8) 2 [] (fun p rem1 =>
        match p with
        | [a, b] =>
          if (a == i && b == j || a == j && b == i) = true then fastLocSingle l g8 [a, b] rem1
          else 0
        | _ => 0) := by
    apply sumPermStep_nodup (List.finRange 8) (List.nodup_finRange 8) 2 []
    intro p rem1 hp hrem1_nod _
    have hp_len : p.length = 2 := by simpa using hp
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c', _⟩⟩⟩
    · simp at hp_len
    · simp at hp_len
    · by_cases hcond : (a == i && b == j || a == j && b == i) = true
      · simp only [hcond, ↓reduceIte]
        have hmatch : sumPermStep rem1 (d + (l.a + l.a)) [] (fun roles_yz _ => F ([a, b] ++ roles_yz)) =
            sumPermStep rem1 (d + (l.a + l.a)) [] (fun roles_yz _ =>
              if (inducedCodeLen z8 g8 [a, b] (specMeta l.name).1 == l.typeCode) = true then
                let roles := roles_yz.take d
                let y := (roles_yz.drop d).take l.a
                let z := (roles_yz.drop (d + l.a)).take l.a
                let r0 := nthDef z8 [a, b] 0
                let r1 := if (specMeta l.name).1 == 1 then r0 else nthDef z8 [a, b] 1
                let cy := inducedCodeLen z8 g8 ([a, b] ++ y) ((specMeta l.name).1 + l.a)
                let cz := inducedCodeLen z8 g8 ([a, b] ++ z) ((specMeta l.name).1 + l.a)
                Int.ofNat l.weight * gapOfRoles l.name g8 r0 r1 roles *
                  evalSquaresOnCodes l.rawSquares (l.fam cy) (l.fam cz)
              else 0) := by
          apply sumPermStep_nodup rem1 hrem1_nod (d + (l.a + l.a)) []
          intro roles_yz _ _ _ _
          dsimp only [F]
          have ha0 : nthDef z8 ([a, b] ++ roles_yz) 0 = a := rfl
          have ha1 : nthDef z8 ([a, b] ++ roles_yz) 1 = b := rfl
          rw [ha0, ha1, hcond]
          simp only [↓reduceIte]
          have ht2 : ([a, b] ++ roles_yz).take 2 = [a, b] := rfl
          have hd2 : (([a, b] ++ roles_yz).drop 2).take d = roles_yz.take d := rfl
          have hdy : (([a, b] ++ roles_yz).drop (2 + d)).take l.a = (roles_yz.drop d).take l.a := by
            rw [show 2 + d = [a, b].length + d by rfl, ← List.drop_drop, List.drop_left' rfl]
          have hdz : (([a, b] ++ roles_yz).drop (2 + d + l.a)).take l.a = (roles_yz.drop (d + l.a)).take l.a := by
            rw [show 2 + d + l.a = [a, b].length + (d + l.a) by simp [Nat.add_assoc], ← List.drop_drop, List.drop_left' rfl]
          rw [ht2, hd2, hdy, hdz, hk2]
          rfl
        rw [hmatch]
        have hfeq := fastLocSingle_eq l g8 hirr hsym hle hfam_lt hfam [a, b] rem1 (by simp [hk2]) hrem1_nod
        dsimp only [t, d, z8]
        rw [show 2 + (specMeta l.name).2.1 + (l.a + l.a) =
            (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a by omega]
        dsimp only at hfeq
        exact hfeq.symm
      · have hcond_f : (a == i && b == j || a == j && b == i) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
        have hz : sumPermStep rem1 (d + (l.a + l.a)) [] (fun roles_yz _ => F ([a, b] ++ roles_yz)) =
            sumPermStep rem1 (d + (l.a + l.a)) [] (fun _ _ => 0) := by
          apply sumPermStep_congr
          intro roles_yz _ _
          dsimp only [F]
          have ha0 : nthDef z8 ([a, b] ++ roles_yz) 0 = a := rfl
          have ha1 : nthDef z8 ([a, b] ++ roles_yz) 1 = b := rfl
          rw [ha0, ha1, hcond_f]
          rfl
        rw [hz, sumPermStep_zero_fn, Int.mul_zero]
    · simp at hp_len
  rw [show 2 + (d + (l.a + l.a)) = t by dsimp only [t]; omega, hstep2]
  exact (sumPermStep_pairFilter i j hij (fun a b rem => fastLocSingle l g8 [a, b] rem)).symm

/- ========================================================================= -/
/- 6. Full `fastHostTotal8S8` & Equivalence with `hostTotal8S8`              -/
/- ========================================================================= -/

def fastHostBase8S8 (fc : FastCertData) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  let bSum := fastBlocksS8 fc.blocks g8
  let cUnbr := fc.cons.filter (fun c => isUnbranched c.name)
  let lUnbr := fc.locs.filter (fun l => isUnbranched l.name)
  let cSum := sumList cUnbr (fun c => fastConsBaseTerm c g8)
  let lSum := sumList lUnbr (fun l => fastLocBaseTerm l g8)
  bSum + cSum + lSum

def fastPairBucketFromLists (consList : List FastCons) (locsList : List FastLoc)
    (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) : Int :=
  let remIJ := ((List.finRange 8).erase i).erase j
  let remJI := ((List.finRange 8).erase j).erase i
  sumList consList (fun c => fastConsSingle c g8 [i, j] remIJ + fastConsSingle c g8 [j, i] remJI) +
    sumList locsList (fun l => fastLocSingle l g8 [i, j] remIJ + fastLocSingle l g8 [j, i] remJI)

def fastHostBucketsS8 (fc : FastCertData) (g8 : Fin 8 → Fin 8 → Bool) : List PairBucket :=
  let consC := fc.cons.filter (fun c => (specMeta c.name).2.2 == some true)
  let locsC := fc.locs.filter (fun l => (specMeta l.name).2.2 == some true)
  let consN := fc.cons.filter (fun c => (specMeta c.name).2.2 == some false)
  let locsN := fc.locs.filter (fun l => (specMeta l.name).2.2 == some false)
  allPairs8.map (fun (i, j) =>
    { cVal := fastPairBucketFromLists consC locsC g8 i j
      nVal := fastPairBucketFromLists consN locsN g8 i j
      chooseC := false })

def fastHostTotal8S8 (fc : FastCertData) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  fastHostBase8S8 fc g8 + sumBucketMax (fastHostBucketsS8 fc g8)

theorem sumList_filter_ite {α : Type} (xs : List α) (p : α → Bool) (f : α → Int) :
    sumList (xs.filter p) f = sumList xs (fun x => if p x = true then f x else 0) := by
  induction xs with
  | nil => simp [sumList]
  | cons x _ ih =>
    simp only [List.filter_cons, sumList]
    cases hs_p : p x <;> simp [ih, sumList]

theorem fastHostBase8S8_eq (fc : FastCertData) (g8 : Fin 8 → Fin 8 → Bool)
    (hinv : FastCertInv fc) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8) :
    fastHostBase8S8 fc g8 = hostBase8S8 fc.toCertData8 g8 := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  unfold fastHostBase8S8 hostBase8S8
  have hbase : (fun π => hostBase8 fc.toCertData8 (relabel8 π g8)) =
      (fun π =>
        (sumList (fc.blocks.map FastBlock.toBlockTerm8) (fun b => evalBlockCore z8 (relabel8 π g8) b id8) +
         sumList (fc.cons.map FastCons.toConsTerm8) (fun c =>
           if isUnbranched c.name = true then evalConsCore z8 (relabel8 π g8) c id8 else 0)) +
        sumList (fc.locs.map FastLoc.toLocTerm8) (fun l =>
          if isUnbranched l.name = true then evalLocCore z8 (relabel8 π g8) l id8 else 0)) := by
    funext π
    simp only [hostBase8, FastCertData.toCertData8, sumList_map]
    rfl
  rw [hbase, sumS8_add, sumS8_add]
  have hb_eq : fastBlocksS8 fc.blocks g8 =
      sumS8 (fun π => sumList (fc.blocks.map FastBlock.toBlockTerm8)
        (fun b => evalBlockCore z8 (relabel8 π g8) b id8)) :=
    fastBlocksS8_eq fc.blocks hinv.1 g8 hirr hsym
  have hc_eq : sumList (fc.cons.filter (fun c => isUnbranched c.name)) (fun c => fastConsBaseTerm c g8) =
      sumS8 (fun π => sumList (fc.cons.map FastCons.toConsTerm8) (fun c =>
        if isUnbranched c.name = true then evalConsCore z8 (relabel8 π g8) c id8 else 0)) := by
    rw [sumList_filter_ite, sumS8_swap_sumList, sumList_map]
    apply sumList_congr
    intro c hc
    have hcname : c.toConsTerm8.name = c.name := rfl
    rw [hcname]
    by_cases hu : isUnbranched c.name = true
    · simp only [hu, ↓reduceIte]
      have hci := hinv.2.1 c hc
      exact fastConsBaseTerm_eq c g8 hirr hsym hci.1 hci.2.2
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact sumS8_zero.symm
  have hl_eq : sumList (fc.locs.filter (fun l => isUnbranched l.name)) (fun l => fastLocBaseTerm l g8) =
      sumS8 (fun π => sumList (fc.locs.map FastLoc.toLocTerm8) (fun l =>
        if isUnbranched l.name = true then evalLocCore z8 (relabel8 π g8) l id8 else 0)) := by
    rw [sumList_filter_ite, sumS8_swap_sumList, sumList_map]
    apply sumList_congr
    intro l hl
    have hlname : l.toLocTerm8.name = l.name := rfl
    rw [hlname]
    by_cases hu : isUnbranched l.name = true
    · simp only [hu, ↓reduceIte]
      have hli := hinv.2.2 l hl
      exact fastLocBaseTerm_eq l g8 hirr hsym hli.1 hli.2.2.1 hli.2.2.2
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact sumS8_zero.symm
  dsimp only
  rw [hb_eq, hc_eq, hl_eq]

theorem fastPairBucket_eq_C (fc : FastCertData) (g8 : Fin 8 → Fin 8 → Bool)
    (hinv : FastCertInv fc) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (i j : Fin 8) (hij : i ≠ j) :
    fastPairBucketFromLists
      (fc.cons.filter (fun c => (specMeta c.name).2.2 == some true))
      (fc.locs.filter (fun l => (specMeta l.name).2.2 == some true))
      g8 i j =
      pairBucketCS8 fc.toCertData8 g8 i j := by
  dsimp only [fastPairBucketFromLists, pairBucketCS8]
  have hfun : (fun π => pairBucketC fc.toCertData8 (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)) =
      (fun π =>
        sumList fc.cons (fun c =>
          let r0 := permIndex c.toConsTerm8.perm ⟨0, by decide⟩
          let r1 := permIndex c.toConsTerm8.perm ⟨1, by decide⟩
          if ((specMeta c.name).2.2 == some true &&
              (r0 == invPerm8 π i && r1 == invPerm8 π j || r0 == invPerm8 π j && r1 == invPerm8 π i)) = true then
            evalConsCore ⟨0, by decide⟩ (relabel8 π g8) c.toConsTerm8 (fun x => x)
          else 0) +
        sumList fc.locs (fun l =>
          let r0 := permIndex l.toLocTerm8.perm ⟨0, by decide⟩
          let r1 := permIndex l.toLocTerm8.perm ⟨1, by decide⟩
          if ((specMeta l.name).2.2 == some true &&
              (r0 == invPerm8 π i && r1 == invPerm8 π j || r0 == invPerm8 π j && r1 == invPerm8 π i)) = true then
            evalLocCore ⟨0, by decide⟩ (relabel8 π g8) l.toLocTerm8 (fun x => x)
          else 0)) := by
    funext π
    simp only [pairBucketC, FastCertData.toCertData8, sumList_map]
    rfl
  rw [hfun, sumS8_add]
  congr 1
  · rw [sumList_filter_ite, sumS8_swap_sumList]
    apply sumList_congr
    intro c hc
    dsimp only
    by_cases hbr : ((specMeta c.name).2.2 == some true) = true
    · simp only [hbr, Bool.true_and, ↓reduceIte]
      have hci := hinv.2.1 c hc
      have hk2 := specMeta_branch_k2 c.name true (by simpa using hbr)
      exact fastConsSingle_pairBucket c g8 hirr hsym hci.1 hci.2.2 hk2 i j hij
    · have hbr_f : ((specMeta c.name).2.2 == some true) = false := Bool.eq_false_iff.mpr hbr
      simp only [hbr_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumS8_zero.symm
  · rw [sumList_filter_ite, sumS8_swap_sumList]
    apply sumList_congr
    intro l hl
    dsimp only
    by_cases hbr : ((specMeta l.name).2.2 == some true) = true
    · simp only [hbr, Bool.true_and, ↓reduceIte]
      have hli := hinv.2.2 l hl
      have hk2 := specMeta_branch_k2 l.name true (by simpa using hbr)
      exact fastLocSingle_pairBucket l g8 hirr hsym hli.1 hli.2.2.1 hli.2.2.2 hk2 i j hij
    · have hbr_f : ((specMeta l.name).2.2 == some true) = false := Bool.eq_false_iff.mpr hbr
      simp only [hbr_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumS8_zero.symm

theorem fastPairBucket_eq_N (fc : FastCertData) (g8 : Fin 8 → Fin 8 → Bool)
    (hinv : FastCertInv fc) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8)
    (i j : Fin 8) (hij : i ≠ j) :
    fastPairBucketFromLists
      (fc.cons.filter (fun c => (specMeta c.name).2.2 == some false))
      (fc.locs.filter (fun l => (specMeta l.name).2.2 == some false))
      g8 i j =
      pairBucketNS8 fc.toCertData8 g8 i j := by
  dsimp only [fastPairBucketFromLists, pairBucketNS8]
  have hfun : (fun π => pairBucketN fc.toCertData8 (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)) =
      (fun π =>
        sumList fc.cons (fun c =>
          let r0 := permIndex c.toConsTerm8.perm ⟨0, by decide⟩
          let r1 := permIndex c.toConsTerm8.perm ⟨1, by decide⟩
          if ((specMeta c.name).2.2 == some false &&
              (r0 == invPerm8 π i && r1 == invPerm8 π j || r0 == invPerm8 π j && r1 == invPerm8 π i)) = true then
            evalConsCore ⟨0, by decide⟩ (relabel8 π g8) c.toConsTerm8 (fun x => x)
          else 0) +
        sumList fc.locs (fun l =>
          let r0 := permIndex l.toLocTerm8.perm ⟨0, by decide⟩
          let r1 := permIndex l.toLocTerm8.perm ⟨1, by decide⟩
          if ((specMeta l.name).2.2 == some false &&
              (r0 == invPerm8 π i && r1 == invPerm8 π j || r0 == invPerm8 π j && r1 == invPerm8 π i)) = true then
            evalLocCore ⟨0, by decide⟩ (relabel8 π g8) l.toLocTerm8 (fun x => x)
          else 0)) := by
    funext π
    simp only [pairBucketN, FastCertData.toCertData8, sumList_map]
    rfl
  rw [hfun, sumS8_add]
  congr 1
  · rw [sumList_filter_ite, sumS8_swap_sumList]
    apply sumList_congr
    intro c hc
    dsimp only
    by_cases hbr : ((specMeta c.name).2.2 == some false) = true
    · simp only [hbr, Bool.true_and, ↓reduceIte]
      have hci := hinv.2.1 c hc
      have hk2 := specMeta_branch_k2 c.name false (by simpa using hbr)
      exact fastConsSingle_pairBucket c g8 hirr hsym hci.1 hci.2.2 hk2 i j hij
    · have hbr_f : ((specMeta c.name).2.2 == some false) = false := Bool.eq_false_iff.mpr hbr
      simp only [hbr_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumS8_zero.symm
  · rw [sumList_filter_ite, sumS8_swap_sumList]
    apply sumList_congr
    intro l hl
    dsimp only
    by_cases hbr : ((specMeta l.name).2.2 == some false) = true
    · simp only [hbr, Bool.true_and, ↓reduceIte]
      have hli := hinv.2.2 l hl
      have hk2 := specMeta_branch_k2 l.name false (by simpa using hbr)
      exact fastLocSingle_pairBucket l g8 hirr hsym hli.1 hli.2.2.1 hli.2.2.2 hk2 i j hij
    · have hbr_f : ((specMeta l.name).2.2 == some false) = false := Bool.eq_false_iff.mpr hbr
      simp only [hbr_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumS8_zero.symm

theorem fastHostTotal8S8_eq (fc : FastCertData) (g8 : Fin 8 → Fin 8 → Bool)
    (hinv : FastCertInv fc) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8) :
    fastHostTotal8S8 fc g8 = hostTotal8S8 fc.toCertData8 g8 := by
  unfold fastHostTotal8S8 hostTotal8S8
  rw [fastHostBase8S8_eq fc g8 hinv hirr hsym]
  congr 2
  unfold fastHostBucketsS8 hostBucketsS8
  apply List.map_congr_left
  intro ij hij_mem
  rcases ij with ⟨i, j⟩
  have hne : i ≠ j := allPairs8_ne (i, j) hij_mem
  dsimp only
  rw [fastPairBucket_eq_C fc g8 hinv hirr hsym i j hne,
      fastPairBucket_eq_N fc g8 hinv hirr hsym i j hne]

/- ========================================================================= -/
/- 7. Q-Backed Bottom-Up `fastHostTotal8S8Q` & Equivalence                   -/
/- ========================================================================= -/

theorem evalSquaresOnCodes_symm (sqs : List (Nat × (Nat → Int))) (a b : Nat) :
    evalSquaresOnCodes sqs a b = evalSquaresOnCodes sqs b a := by
  have hgen : ∀ (xs : List (Nat × (Nat → Int))) (init : Int),
      xs.foldl (fun acc x => acc + Int.ofNat x.1 * (x.2 a * x.2 b)) init =
      xs.foldl (fun acc x => acc + Int.ofNat x.1 * (x.2 b * x.2 a)) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x _ ih =>
      intro init
      simp only [List.foldl_cons]
      rw [Int.mul_comm (x.2 a) (x.2 b)]
      exact ih _
  exact hgen sqs 0

theorem PairTrie.incSym_evalSum_match (pt : PairTrie) (q : QMat)
    (sqs : List (Nat × (Nat → Int))) (nf : Nat)
    (hqwf : WellFormedQMat 8 8 q)
    (hqmatch : ∀ fy fz : Nat, fy ≤ fz → fz < nf → QMat.getRaw q fy fz = evalSquaresOnCodes sqs fy fz)
    (hwf : WellFormedPairTrie 8 8 pt)
    (heval : PairTrie.evalSum 8 8 pt (QMat.getRaw q) = PairTrie.evalSum 8 8 pt (evalSquaresOnCodes sqs))
    (fy fz : Nat) (hfy : fy < nf) (hfz : fz < nf) (hnf : nf ≤ 256) :
    PairTrie.evalSum 8 8 (PairTrie.incSym 8 8 pt fy fz) (QMat.getRaw q) =
      PairTrie.evalSum 8 8 (PairTrie.incSym 8 8 pt fy fz) (evalSquaresOnCodes sqs) ∧
    PairTrie.evalSum 8 8 (PairTrie.incSym 8 8 pt fy fz) (evalSquaresOnCodes sqs) =
      PairTrie.evalSum 8 8 pt (evalSquaresOnCodes sqs) + evalSquaresOnCodes sqs fy fz := by
  have _ := hqwf
  unfold PairTrie.incSym
  by_cases hle : fy ≤ fz
  · simp only [hle, ↓reduceIte]
    rw [PairTrie.inc_evalSum 8 8 pt fy fz (QMat.getRaw q) hwf (by omega) (by omega)]
    rw [PairTrie.inc_evalSum 8 8 pt fy fz (evalSquaresOnCodes sqs) hwf (by omega) (by omega)]
    rw [hqmatch fy fz hle (by omega), heval]
    exact ⟨rfl, rfl⟩
  · simp only [hle, ↓reduceIte]
    have hle' : fz ≤ fy := by omega
    rw [PairTrie.inc_evalSum 8 8 pt fz fy (QMat.getRaw q) hwf (by omega) (by omega)]
    rw [PairTrie.inc_evalSum 8 8 pt fz fy (evalSquaresOnCodes sqs) hwf (by omega) (by omega)]
    rw [hqmatch fz fy hle' (by omega), heval, evalSquaresOnCodes_symm sqs fz fy]
    exact ⟨rfl, rfl⟩

theorem PairTrie.addSym_evalSum_match (pt : PairTrie) (q : QMat)
    (sqs : List (Nat × (Nat → Int))) (nf : Nat)
    (hqmatch : ∀ fy fz : Nat, fy ≤ fz → fz < nf → QMat.getRaw q fy fz = evalSquaresOnCodes sqs fy fz)
    (hwf : WellFormedPairTrie 8 8 pt)
    (heval : PairTrie.evalSum 8 8 pt (QMat.getRaw q) = PairTrie.evalSum 8 8 pt (evalSquaresOnCodes sqs))
    (w fy fz : Nat) (hfy : fy < nf) (hfz : fz < nf) (hnf : nf ≤ 256) :
    PairTrie.evalSum 8 8 (PairTrie.addSym 8 w 8 pt fy fz) (QMat.getRaw q) =
      PairTrie.evalSum 8 8 (PairTrie.addSym 8 w 8 pt fy fz) (evalSquaresOnCodes sqs) ∧
    PairTrie.evalSum 8 8 (PairTrie.addSym 8 w 8 pt fy fz) (evalSquaresOnCodes sqs) =
      PairTrie.evalSum 8 8 pt (evalSquaresOnCodes sqs) + Int.ofNat w * evalSquaresOnCodes sqs fy fz := by
  unfold PairTrie.addSym
  by_cases hle : fy ≤ fz
  · simp only [hle, ↓reduceIte]
    rw [PairTrie.add_evalSum 8 w 8 pt fy fz (QMat.getRaw q) hwf (by omega) (by omega)]
    rw [PairTrie.add_evalSum 8 w 8 pt fy fz (evalSquaresOnCodes sqs) hwf (by omega) (by omega)]
    rw [hqmatch fy fz hle (by omega), heval]
    exact ⟨rfl, rfl⟩
  · simp only [hle, ↓reduceIte]
    have hle' : fz ≤ fy := by omega
    rw [PairTrie.add_evalSum 8 w 8 pt fz fy (QMat.getRaw q) hwf (by omega) (by omega)]
    rw [PairTrie.add_evalSum 8 w 8 pt fz fy (evalSquaresOnCodes sqs) hwf (by omega) (by omega)]
    rw [hqmatch fz fy hle' (by omega), heval, evalSquaresOnCodes_symm sqs fz fy]
    exact ⟨rfl, rfl⟩

theorem TrieMap.merge_isFullDepth {α : Type} (m : α → α → α) :
    ∀ (d : Nat) (t1 t2 : TrieMap α),
      TrieMap.IsFullDepth d t1 → TrieMap.IsFullDepth d t2 →
      TrieMap.IsFullDepth d (TrieMap.merge m t1 t2)
  | 0, .empty, _t2, _, h2 => h2
  | 0, .leaf _, .empty, _, _ => trivial
  | 0, .leaf _, .leaf _, _, _ => trivial
  | 0, .leaf _, .node _ _, _, h2 => False.elim h2
  | 0, .node _ _, _, h1, _ => False.elim h1
  | _ + 1, .empty, _t2, _, h2 => h2
  | _ + 1, .leaf _, _, h1, _ => False.elim h1
  | _ + 1, .node _l1 _r1, .empty, h1, _ => h1
  | _ + 1, .node _ _, .leaf _, _, h2 => False.elim h2
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
    ⟨TrieMap.merge_isFullDepth m d l1 l2 hl1 hl2, TrieMap.merge_isFullDepth m d r1 r2 hr1 hr2⟩

theorem PairTrie.merge_empty_right (pt : PairTrie) : PairTrie.merge pt .empty = pt := by
  cases pt <;> rfl

theorem TrieMap.get?_merge_pairTrie :
    ∀ (d : Nat) (t1 t2 : TrieMap PairTrie) (idx : Nat),
      TrieMap.IsFullDepth d t1 → TrieMap.IsFullDepth d t2 →
      ((TrieMap.merge PairTrie.merge t1 t2).get? idx).getD .empty =
        PairTrie.merge ((t1.get? idx).getD .empty) ((t2.get? idx).getD .empty)
  | 0, .empty, t2, idx, _, _ => by
    have he : ((TrieMap.empty : TrieMap PairTrie).get? idx).getD .empty = .empty := rfl
    rw [he]
    cases t2 <;> rfl
  | 0, .leaf a, .empty, idx, _, _ => by
    have he : ((TrieMap.empty : TrieMap PairTrie).get? idx).getD .empty = .empty := rfl
    rw [he]
    simp [TrieMap.merge, TrieMap.get?, PairTrie.merge_empty_right]
  | 0, .leaf a, .leaf b, _, _, _ => rfl
  | 0, .leaf _, .node _ _, _, _, h2 => False.elim h2
  | 0, .node _ _, _, _, h1, _ => False.elim h1
  | _d + 1, .empty, t2, idx, _, _ => by
    have he : ((TrieMap.empty : TrieMap PairTrie).get? idx).getD .empty = .empty := rfl
    rw [he]
    cases t2 <;> rfl
  | _ + 1, .leaf _, _, _, h1, _ => False.elim h1
  | _d + 1, .node l1 r1, .empty, idx, _, _ => by
    have he : ((TrieMap.empty : TrieMap PairTrie).get? idx).getD .empty = .empty := rfl
    rw [he]
    simp only [TrieMap.merge, PairTrie.merge_empty_right]
  | _ + 1, .node _ _, .leaf _, _, _, h2 => False.elim h2
  | d + 1, .node l1 r1, .node l2 r2, idx, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [TrieMap.merge, TrieMap.get?]
    split
    · exact TrieMap.get?_merge_pairTrie d l1 l2 (idx >>> 1) hl1 hl2
    · exact TrieMap.get?_merge_pairTrie d r1 r2 (idx >>> 1) hr1 hr2

def BlockPTMatchQ (blocksQ : List (Nat × FastBlock × QMat)) (ptMap : TrieMap PairTrie) : Prop :=
  WFBlockPTMap 8 ptMap ∧
  ∀ idx b q, (idx, b, q) ∈ blocksQ →
    PairTrie.evalSum 8 8 ((ptMap.get? idx).getD .empty) (QMat.getRaw q) =
      PairTrie.evalSum 8 8 ((ptMap.get? idx).getD .empty) (evalSquaresOnCodes b.rawSquares)

theorem blockPTMatchQ_empty (blocksQ : List (Nat × FastBlock × QMat)) :
    BlockPTMatchQ blocksQ .empty := by
  refine ⟨wfBlockPTMap_empty 8, ?_⟩
  intro idx b q _
  rfl

theorem blockPTMatchQ_merge (blocksQ : List (Nat × FastBlock × QMat))
    (m1 m2 : TrieMap PairTrie)
    (h1 : BlockPTMatchQ blocksQ m1) (h2 : BlockPTMatchQ blocksQ m2) :
    BlockPTMatchQ blocksQ (TrieMap.merge PairTrie.merge m1 m2) := by
  refine ⟨⟨TrieMap.merge_isFullDepth PairTrie.merge 8 m1 m2 h1.1.1 h2.1.1, ?_⟩, ?_⟩
  · intro idx
    rw [TrieMap.get?_merge_pairTrie 8 m1 m2 idx h1.1.1 h2.1.1]
    exact PairTrie.merge_wf 8 8 _ _ (h1.1.2 idx) (h2.1.2 idx)
  · intro idx b q hmem
    rw [TrieMap.get?_merge_pairTrie 8 m1 m2 idx h1.1.1 h2.1.1]
    rw [PairTrie.merge_evalSum 8 8 _ _ _ (h1.1.2 idx) (h2.1.2 idx)]
    rw [PairTrie.merge_evalSum 8 8 _ _ _ (h1.1.2 idx) (h2.1.2 idx)]
    rw [h1.2 idx b q hmem, h2.2 idx b q hmem]

def evalBlockTrieMapQ (blocksQ : List (Nat × FastBlock × QMat)) (ptMap : TrieMap PairTrie) : Int :=
  sumList blocksQ (fun (idx, b, q) =>
    let pt := (ptMap.get? idx).getD .empty
    blockLeafMult b * PairTrie.evalQ pt q)

theorem evalBlockTrieMapQ_empty (blocksQ : List (Nat × FastBlock × QMat)) :
    evalBlockTrieMapQ blocksQ .empty = 0 := by
  induction blocksQ with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨idx, b, q⟩
    simp only [evalBlockTrieMapQ, sumList]
    have h0 : PairTrie.evalQ (((TrieMap.empty : TrieMap PairTrie).get? idx).getD .empty) q = 0 := rfl
    rw [h0, Int.mul_zero, Int.zero_add]
    exact ih

theorem evalBlockTrieMapQ_eq_evalBlockTrieMap (blocksQ : List (Nat × FastBlock × QMat))
    (hq : ∀ p ∈ blocksQ, BlockQValid p.2.1 p.2.2)
    (ptMap : TrieMap PairTrie) (hm : BlockPTMatchQ blocksQ ptMap) :
    evalBlockTrieMapQ blocksQ ptMap =
      sumList blocksQ (fun (idx, b, _) =>
        let pt := (ptMap.get? idx).getD .empty
        blockLeafMult b * PairTrie.evalSum 8 8 pt (evalSquaresOnCodes b.rawSquares)) := by
  unfold evalBlockTrieMapQ
  apply sumList_congr
  intro p hp
  rcases p with ⟨idx, b, q⟩
  dsimp only
  have hqv := hq (idx, b, q) hp
  rw [PairTrie.evalQ_eq 8 8 ((ptMap.get? idx).getD .empty) q (hm.1.2 idx) hqv.1]
  rw [hm.2 idx b q hp]

theorem evalBlockTrieMapQ_merge (blocksQ : List (Nat × FastBlock × QMat))
    (hq : ∀ p ∈ blocksQ, BlockQValid p.2.1 p.2.2)
    (m1 m2 : TrieMap PairTrie)
    (h1 : BlockPTMatchQ blocksQ m1) (h2 : BlockPTMatchQ blocksQ m2) :
    evalBlockTrieMapQ blocksQ (TrieMap.merge PairTrie.merge m1 m2) =
      evalBlockTrieMapQ blocksQ m1 + evalBlockTrieMapQ blocksQ m2 := by
  have hm := blockPTMatchQ_merge blocksQ m1 m2 h1 h2
  rw [evalBlockTrieMapQ_eq_evalBlockTrieMap blocksQ hq _ hm]
  rw [evalBlockTrieMapQ_eq_evalBlockTrieMap blocksQ hq m1 h1]
  rw [evalBlockTrieMapQ_eq_evalBlockTrieMap blocksQ hq m2 h2]
  rw [← sumList_add]
  apply sumList_congr
  intro p _
  rcases p with ⟨idx, b, q⟩
  dsimp only
  rw [TrieMap.get?_merge_pairTrie 8 m1 m2 idx h1.1.1 h2.1.1]
  rw [PairTrie.merge_evalSum 8 8 _ _ _ (h1.1.2 idx) (h2.1.2 idx), Int.mul_add]

def buildBlockPTForZ (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (b : FastBlock) (fy : Nat) (pt : PairTrie) :
    List (List (Fin 8) × List (Fin 8)) → PairTrie
  | [] => pt
  | (z, _) :: zs =>
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cz := inducedCodeLen z8 g8 (roots ++ z) (b.k + b.a)
    let fz := b.fam cz
    buildBlockPTForZ roots g8 b fy (PairTrie.incSym 8 8 pt fy fz) zs

def buildBlockPTForY (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (b : FastBlock) (pt : PairTrie) :
    List (List (Fin 8) × List (Fin 8)) → PairTrie
  | [] => pt
  | (y, rem2) :: ys =>
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cy := inducedCodeLen z8 g8 (roots ++ y) (b.k + b.a)
    let fy := b.fam cy
    let pt' := buildBlockPTForZ roots g8 b fy pt (subsetsWithRem b.a rem2)
    buildBlockPTForY roots g8 b pt' ys

def addBlockLeafQ (roots rem : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (ptMap : TrieMap PairTrie) : List (Nat × FastBlock) → TrieMap PairTrie
  | [] => ptMap
  | (idx, b) :: bs =>
    let pt := buildBlockPTForY roots g8 b .empty (subsetsWithRem b.a rem)
    let ptMap' := ptMap.modify .empty (fun old => PairTrie.merge old pt) 8 idx
    addBlockLeafQ roots rem g8 ptMap' bs

theorem buildBlockPTForZ_match (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (b : FastBlock) (q : QMat) (hq : BlockQValid b q) (fy : Nat)
    (hfy : fy < hq.2.choose) (zs : List (List (Fin 8) × List (Fin 8)))
    (pt : PairTrie) (hwf : WellFormedPairTrie 8 8 pt)
    (heq : PairTrie.evalSum 8 8 pt (QMat.getRaw q) = PairTrie.evalSum 8 8 pt (evalSquaresOnCodes b.rawSquares)) :
    WellFormedPairTrie 8 8 (buildBlockPTForZ roots g8 b fy pt zs) ∧
    PairTrie.evalSum 8 8 (buildBlockPTForZ roots g8 b fy pt zs) (QMat.getRaw q) =
      PairTrie.evalSum 8 8 (buildBlockPTForZ roots g8 b fy pt zs) (evalSquaresOnCodes b.rawSquares) ∧
    PairTrie.evalSum 8 8 (buildBlockPTForZ roots g8 b fy pt zs) (evalSquaresOnCodes b.rawSquares) =
      PairTrie.evalSum 8 8 pt (evalSquaresOnCodes b.rawSquares) +
        sumList zs (fun (z, _) =>
          let z8 : Fin 8 := ⟨0, by decide⟩
          let cz := inducedCodeLen z8 g8 (roots ++ z) (b.k + b.a)
          evalSquaresOnCodes b.rawSquares fy (b.fam cz)) := by
  have hspec := hq.2.choose_spec
  induction zs generalizing pt with
  | nil => exact ⟨hwf, heq, by simp [buildBlockPTForZ, sumList]⟩
  | cons z zs ih =>
    rcases z with ⟨zv, _⟩
    simp only [buildBlockPTForZ, sumList]
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cz := inducedCodeLen z8 g8 (roots ++ zv) (b.k + b.a)
    have hfz : b.fam cz < hq.2.choose := hspec.2.1 cz
    have hwf' := PairTrie.incSym_wf 8 8 pt fy (b.fam cz) hwf
    have hm := PairTrie.incSym_evalSum_match pt q b.rawSquares hq.2.choose hq.1 hspec.2.2 hwf heq
      fy (b.fam cz) hfy hfz hspec.1
    have ih1 := ih (PairTrie.incSym 8 8 pt fy (b.fam cz)) hwf' hm.1
    refine ⟨ih1.1, ih1.2.1, ?_⟩
    rw [ih1.2.2, hm.2, Int.add_assoc]

theorem buildBlockPTForY_match (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (b : FastBlock) (q : QMat) (hq : BlockQValid b q)
    (ys : List (List (Fin 8) × List (Fin 8)))
    (pt : PairTrie) (hwf : WellFormedPairTrie 8 8 pt)
    (heq : PairTrie.evalSum 8 8 pt (QMat.getRaw q) = PairTrie.evalSum 8 8 pt (evalSquaresOnCodes b.rawSquares)) :
    WellFormedPairTrie 8 8 (buildBlockPTForY roots g8 b pt ys) ∧
    PairTrie.evalSum 8 8 (buildBlockPTForY roots g8 b pt ys) (QMat.getRaw q) =
      PairTrie.evalSum 8 8 (buildBlockPTForY roots g8 b pt ys) (evalSquaresOnCodes b.rawSquares) ∧
    PairTrie.evalSum 8 8 (buildBlockPTForY roots g8 b pt ys) (evalSquaresOnCodes b.rawSquares) =
      PairTrie.evalSum 8 8 pt (evalSquaresOnCodes b.rawSquares) +
        sumList ys (fun (y, rem2) =>
          let z8 : Fin 8 := ⟨0, by decide⟩
          let cy := inducedCodeLen z8 g8 (roots ++ y) (b.k + b.a)
          sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
            let cz := inducedCodeLen z8 g8 (roots ++ z) (b.k + b.a)
            evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz))) := by
  have hspec := hq.2.choose_spec
  induction ys generalizing pt with
  | nil => exact ⟨hwf, heq, by simp [buildBlockPTForY, sumList]⟩
  | cons y ys ih =>
    rcases y with ⟨yv, rem2⟩
    simp only [buildBlockPTForY, sumList]
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cy := inducedCodeLen z8 g8 (roots ++ yv) (b.k + b.a)
    have hfy : b.fam cy < hq.2.choose := hspec.2.1 cy
    have hz := buildBlockPTForZ_match roots g8 b q hq (b.fam cy) hfy (subsetsWithRem b.a rem2) pt hwf heq
    have ih1 := ih (buildBlockPTForZ roots g8 b (b.fam cy) pt (subsetsWithRem b.a rem2)) hz.1 hz.2.1
    refine ⟨ih1.1, ih1.2.1, ?_⟩
    rw [ih1.2.2, hz.2.2, Int.add_assoc]

theorem blockPTMatchQ_merge_at (blocksQ : List (Nat × FastBlock × QMat))
    (hnod : (blocksQ.map (fun p => p.1)).Nodup)
    (hlt : ∀ p ∈ blocksQ, p.1 < 2 ^ 8)
    (hq : ∀ p ∈ blocksQ, BlockQValid p.2.1 p.2.2)
    (ptMap : TrieMap PairTrie) (hm : BlockPTMatchQ blocksQ ptMap)
    (idx0 : Nat) (b0 : FastBlock) (q0 : QMat) (hmem : (idx0, b0, q0) ∈ blocksQ)
    (pt : PairTrie) (hpt_wf : WellFormedPairTrie 8 8 pt)
    (hpt_eq : PairTrie.evalSum 8 8 pt (QMat.getRaw q0) = PairTrie.evalSum 8 8 pt (evalSquaresOnCodes b0.rawSquares)) :
    BlockPTMatchQ blocksQ (ptMap.modify .empty (fun old => PairTrie.merge old pt) 8 idx0) ∧
    evalBlockTrieMapQ blocksQ (ptMap.modify .empty (fun old => PairTrie.merge old pt) 8 idx0) =
      evalBlockTrieMapQ blocksQ ptMap +
        blockLeafMult b0 * PairTrie.evalSum 8 8 pt (evalSquaresOnCodes b0.rawSquares) := by
  have hidx0_lt : idx0 < 2 ^ 8 := hlt (idx0, b0, q0) hmem
  have hwf' : WFBlockPTMap 8 (ptMap.modify .empty (fun old => PairTrie.merge old pt) 8 idx0) := by
    refine ⟨TrieMap.modify_isFullDepth .empty _ 8 ptMap idx0 hm.1.1, ?_⟩
    intro j
    rcases TrieMap.get?_modify_cases .empty (fun old => PairTrie.merge old pt) 8 ptMap idx0 j hm.1.1
      with h | h
    · rw [h]; exact PairTrie.merge_wf 8 8 _ _ (hm.1.2 j) hpt_wf
    · rw [h]; exact hm.1.2 j
  have hmatch' : BlockPTMatchQ blocksQ (ptMap.modify .empty (fun old => PairTrie.merge old pt) 8 idx0) := by
    refine ⟨hwf', ?_⟩
    intro idx b q hmb
    by_cases heq : idx = idx0
    · subst heq
      have huniq : ∀ b1 q1 b2 q2, (idx, b1, q1) ∈ blocksQ → (idx, b2, q2) ∈ blocksQ → b1 = b2 ∧ q1 = q2 := by
        clear hwf' hm hpt_wf hpt_eq hq hmem hmb
        intro b1 q1 b2 q2 h1 h2
        induction blocksQ with
        | nil => simp at h1
        | cons p ps ih =>
          rcases p with ⟨i, bi, qi⟩
          simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnod h1 h2
          rcases h1 with ha1 | hb1 <;> rcases h2 with ha2 | hb2
          · cases ha1; cases ha2; exact ⟨rfl, rfl⟩
          · cases ha1
            exfalso; apply hnod.1
            exact List.mem_map.mpr ⟨(idx, b2, q2), hb2, rfl⟩
          · cases ha2
            exfalso; apply hnod.1
            exact List.mem_map.mpr ⟨(idx, b1, q1), hb1, rfl⟩
          · exact ih hnod.2 (fun q hq => hlt q (by simp [hq])) hb1 hb2
      rcases huniq b0 q0 b q hmem hmb with ⟨rfl, rfl⟩
      rw [TrieMap.get?_modify_eq .empty _ 8 ptMap idx hm.1.1]
      dsimp only [Option.getD_some]
      rw [PairTrie.merge_evalSum 8 8 _ _ _ (hm.1.2 idx) hpt_wf]
      rw [PairTrie.merge_evalSum 8 8 _ _ _ (hm.1.2 idx) hpt_wf]
      rw [hm.2 idx b0 q0 hmem, hpt_eq]
    · have hne : idx0 ≠ idx := fun h => heq h.symm
      have hidx_lt : idx < 2 ^ 8 := hlt (idx, b, q) hmb
      rw [TrieMap.get?_modify_ne .empty _ 8 ptMap idx0 idx hm.1.1 hidx0_lt hidx_lt hne]
      exact hm.2 idx b q hmb
  refine ⟨hmatch', ?_⟩
  rw [evalBlockTrieMapQ_eq_evalBlockTrieMap blocksQ hq _ hmatch']
  rw [evalBlockTrieMapQ_eq_evalBlockTrieMap blocksQ hq ptMap hm]
  clear hwf' hmatch'
  induction blocksQ with
  | nil => simp at hmem
  | cons p ps ih =>
    rcases p with ⟨idx, b, q⟩
    have hidx_not : idx ∉ ps.map (fun p => p.1) := (List.nodup_cons.mp hnod).1
    have hps_nod : (ps.map (fun p => p.1)).Nodup := (List.nodup_cons.mp hnod).2
    have hps_lt : ∀ x ∈ ps, x.1 < 2 ^ 8 := fun x hx => hlt x (by simp [hx])
    have hps_q : ∀ x ∈ ps, BlockQValid x.2.1 x.2.2 := fun x hx => hq x (by simp [hx])
    simp only [sumList, List.mem_cons] at hmem ⊢
    rcases hmem with heq | hmem_ps
    · cases heq
      have hget_eq : (((ptMap.modify .empty (fun old => PairTrie.merge old pt) 8 idx0).get? idx0).getD .empty) =
          PairTrie.merge ((ptMap.get? idx0).getD .empty) pt := by
        rw [TrieMap.get?_modify_eq .empty _ 8 ptMap idx0 hm.1.1]; rfl
      have htail : sumList ps (fun (idx, b, _) =>
          blockLeafMult b * PairTrie.evalSum 8 8
            (((ptMap.modify .empty (fun old => PairTrie.merge old pt) 8 idx0).get? idx).getD .empty)
            (evalSquaresOnCodes b.rawSquares)) =
          sumList ps (fun (idx, b, _) =>
            blockLeafMult b * PairTrie.evalSum 8 8 ((ptMap.get? idx).getD .empty) (evalSquaresOnCodes b.rawSquares)) := by
        apply sumList_congr
        intro x hx
        dsimp only
        have hne : idx0 ≠ x.1 := by
          intro hqeq; apply hidx_not; rw [hqeq]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        have hx_lt : x.1 < 2 ^ 8 := hps_lt x hx
        rw [TrieMap.get?_modify_ne .empty _ 8 ptMap idx0 x.1 hm.1.1 hidx0_lt hx_lt hne]
      rw [hget_eq, htail, PairTrie.merge_evalSum 8 8 _ _ _ (hm.1.2 idx0) hpt_wf, Int.mul_add]
      dsimp only
      omega
    · have hne : idx0 ≠ idx := by
        intro heq; apply hidx_not; rw [← heq]; exact List.mem_map.mpr ⟨(idx0, b0, q0), hmem_ps, rfl⟩
      have hidx_lt : idx < 2 ^ 8 := hlt (idx, b, q) (by simp)
      have hget_ne : (ptMap.modify .empty (fun old => PairTrie.merge old pt) 8 idx0).get? idx = ptMap.get? idx :=
        TrieMap.get?_modify_ne .empty _ 8 ptMap idx0 idx hm.1.1 hidx0_lt hidx_lt hne
      have hm_ps : BlockPTMatchQ ps ptMap :=
        ⟨hm.1, fun i b' q' h' => hm.2 i b' q' (by simp [h'])⟩
      have hrec := ih hps_nod hps_lt hps_q hm_ps hmem_ps
      dsimp only at hrec ⊢
      rw [hget_ne, hrec]
      omega

theorem addBlockLeafQ_eval (blocksQ : List (Nat × FastBlock × QMat))
    (hnod : (blocksQ.map (fun p => p.1)).Nodup)
    (hlt : ∀ p ∈ blocksQ, p.1 < 2 ^ 8)
    (hq : ∀ p ∈ blocksQ, BlockQValid p.2.1 p.2.2)
    (roots rem : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (bs : List (Nat × FastBlock))
    (hbs : ∀ p ∈ bs, ∃ q, (p.1, p.2, q) ∈ blocksQ)
    (ptMap : TrieMap PairTrie) (hm : BlockPTMatchQ blocksQ ptMap) :
    BlockPTMatchQ blocksQ (addBlockLeafQ roots rem g8 ptMap bs) ∧
    evalBlockTrieMapQ blocksQ (addBlockLeafQ roots rem g8 ptMap bs) =
      evalBlockTrieMapQ blocksQ ptMap +
        sumList bs (fun (_, b) =>
          sumList (subsetsWithRem b.a rem) (fun (y, rem2) =>
            sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
              let cy := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (b.k + b.a)
              let cz := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ z) (b.k + b.a)
              blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz)))) := by
  induction bs generalizing ptMap with
  | nil => exact ⟨hm, by simp [addBlockLeafQ, sumList]⟩
  | cons xb bs ih =>
    rcases xb with ⟨idx, b⟩
    rcases hbs (idx, b) (by simp) with ⟨q, hmem⟩
    have hqv := hq (idx, b, q) hmem
    have hpt := buildBlockPTForY_match roots g8 b q hqv (subsetsWithRem b.a rem) .empty (wf_pair_empty 8 8) rfl
    have hmerge := blockPTMatchQ_merge_at blocksQ hnod hlt hq ptMap hm idx b q hmem
      (buildBlockPTForY roots g8 b .empty (subsetsWithRem b.a rem)) hpt.1 hpt.2.1
    have ih1 := ih (fun p hp => hbs p (by simp [hp])) _ hmerge.1
    refine ⟨ih1.1, ?_⟩
    simp only [addBlockLeafQ, sumList]
    rw [ih1.2, hmerge.2, hpt.2.2]
    have h0 : PairTrie.evalSum 8 8 .empty (evalSquaresOnCodes b.rawSquares) = 0 := rfl
    rw [h0, Int.zero_add]
    have hsm : blockLeafMult b * sumList (subsetsWithRem b.a rem) (fun (y, rem2) =>
        let z8 : Fin 8 := ⟨0, by decide⟩
        let cy := inducedCodeLen z8 g8 (roots ++ y) (b.k + b.a)
        sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
          let cz := inducedCodeLen z8 g8 (roots ++ z) (b.k + b.a)
          evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz))) =
        sumList (subsetsWithRem b.a rem) (fun (y, rem2) =>
          sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
            let cy := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (b.k + b.a)
            let cz := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ z) (b.k + b.a)
            blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz))) := by
      rw [← sumList_smul]
      apply sumList_congr
      intro ⟨y, rem2⟩ _
      dsimp only
      rw [← sumList_smul]
    dsimp only
    rw [hsm]
    have hsm' : (sumList (subsetsWithRem b.a rem) fun (y, rem2) =>
        sumList (subsetsWithRem b.a rem2) fun (z, _) =>
          blockLeafMult b * evalSquaresOnCodes b.rawSquares
            (b.fam (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (b.k + b.a)))
            (b.fam (inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ z) (b.k + b.a)))) =
        (sumList (subsetsWithRem b.a rem) fun (y, rem2) =>
          sumList (subsetsWithRem b.a rem2) fun (z, _) =>
            let cy := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) (b.k + b.a)
            let cz := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ z) (b.k + b.a)
            blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz)) := rfl
    rw [hsm']
    omega

def mergeBlockPTMaps : List (TrieMap PairTrie) → TrieMap PairTrie
  | [] => .empty
  | m :: ms => TrieMap.merge PairTrie.merge m (mergeBlockPTMaps ms)

def collectBlockTrie (g8 : Fin 8 → Fin 8 → Bool) :
    Nat → List (Fin 8) → List (Fin 8) → TrieMap (List (Nat × FastBlock)) → TrieMap PairTrie
  | 0, rem, revRoots, subTrie =>
    match subTrie.get? 0 with
    | none => .empty
    | some bs => addBlockLeafQ revRoots.reverse rem g8 .empty bs
  | t + 1, rem, revRoots, subTrie =>
    match subTrie with
    | .empty => .empty
    | _ =>
      let roots := revRoots.reverse
      mergeBlockPTMaps (rem.map (fun v =>
        let sub' := stepTrie g8 v roots subTrie
        match sub' with
        | .empty => .empty
        | _ => collectBlockTrie g8 t (rem.erase v) (v :: revRoots) sub'))

theorem collectBlockTrie_empty (g8 : Fin 8 → Fin 8 → Bool) :
    ∀ (t : Nat) (rem revRoots : List (Fin 8)),
      collectBlockTrie g8 t rem revRoots .empty = .empty
  | 0, _, _ => by simp [collectBlockTrie, TrieMap.get?]
  | _ + 1, _, _ => by simp [collectBlockTrie]

theorem mergeBlockPTMaps_eval (blocksQ : List (Nat × FastBlock × QMat))
    (hq : ∀ p ∈ blocksQ, BlockQValid p.2.1 p.2.2)
    (ms : List (TrieMap PairTrie)) (hms : ∀ m ∈ ms, BlockPTMatchQ blocksQ m) :
    BlockPTMatchQ blocksQ (mergeBlockPTMaps ms) ∧
    evalBlockTrieMapQ blocksQ (mergeBlockPTMaps ms) =
      sumList ms (evalBlockTrieMapQ blocksQ) := by
  induction ms with
  | nil => exact ⟨blockPTMatchQ_empty blocksQ, by simp [mergeBlockPTMaps, evalBlockTrieMapQ_empty, sumList]⟩
  | cons m ms ih =>
    have hm := hms m (by simp)
    have ih1 := ih (fun x hx => hms x (by simp [hx]))
    refine ⟨blockPTMatchQ_merge blocksQ m (mergeBlockPTMaps ms) hm ih1.1, ?_⟩
    simp only [mergeBlockPTMaps, sumList]
    rw [evalBlockTrieMapQ_merge blocksQ hq m (mergeBlockPTMaps ms) hm ih1.1, ih1.2]

theorem collectBlockTrie_eval (blocksQ : List (Nat × FastBlock × QMat))
    (hnod : (blocksQ.map (fun p => p.1)).Nodup)
    (hlt : ∀ p ∈ blocksQ, p.1 < 2 ^ 8)
    (hq : ∀ p ∈ blocksQ, BlockQValid p.2.1 p.2.2)
    (k : Nat) (trie0 : TrieMap (List (Nat × FastBlock)))
    (hsub : ∀ c p, p ∈ (trie0.get? c).getD [] → (∃ q, (p.1, p.2, q) ∈ blocksQ) ∧ p.2.k = k)
    (g8 : Fin 8 → Fin 8 → Bool) :
    ∀ (t : Nat) (rem revRoots : List (Fin 8)),
      revRoots.length + t = k →
      let z8 : Fin 8 := ⟨0, by decide⟩
      let roots := revRoots.reverse
      let j := roots.length
      let subTrie := TrieMap.dropBits (j * (j - 1) / 2) (inducedCodeLen z8 g8 roots j) trie0
      BlockPTMatchQ blocksQ (collectBlockTrie g8 t rem revRoots subTrie) ∧
      evalBlockTrieMapQ blocksQ (collectBlockTrie g8 t rem revRoots subTrie) =
        sumPermStep rem t revRoots (fun rts rem' =>
          let c := inducedCodeLen z8 g8 rts k
          sumList ((trie0.get? c).getD []) (fun (_, b) =>
            sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
              sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
                let cy := inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)
                let cz := inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)
                blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz)))))
  | 0, rem, revRoots, hk => by
    intro z8 roots j subTrie
    have hjk : j = k := by simp [j, roots]; omega
    have hlt_c : inducedCodeLen z8 g8 roots k < 2 ^ (k * (k - 1) / 2) := inducedCodeLen_lt z8 g8 roots k
    have hdiv0 : inducedCodeLen z8 g8 roots k >>> (k * (k - 1) / 2) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt_c
    have hget : subTrie.get? 0 = trie0.get? (inducedCodeLen z8 g8 roots k) := by
      dsimp [subTrie]; rw [hjk, ← hdiv0]
      exact TrieMap.get?_dropBits (k * (k - 1) / 2) (inducedCodeLen z8 g8 roots k) trie0
    simp only [collectBlockTrie, sumPermStep]
    rw [hget]
    cases hopt : trie0.get? (inducedCodeLen z8 g8 roots k) with
    | none =>
      exact ⟨blockPTMatchQ_empty blocksQ, by simp [evalBlockTrieMapQ_empty, Option.getD, sumList]⟩
    | some bs =>
      simp only [Option.getD]
      have hbs : ∀ p ∈ bs, ∃ q, (p.1, p.2, q) ∈ blocksQ := fun p hp =>
        (hsub _ p (by rw [hopt]; exact hp)).1
      have ha := addBlockLeafQ_eval blocksQ hnod hlt hq roots rem g8 bs hbs .empty (blockPTMatchQ_empty blocksQ)
      refine ⟨ha.1, ?_⟩
      rw [ha.2, evalBlockTrieMapQ_empty, Int.zero_add]
  | t + 1, rem, revRoots, hk => by
    intro z8 roots j subTrie
    have hchild : ∀ v ∈ rem,
        let sub' := stepTrie g8 v roots subTrie
        let res := match sub' with
          | .empty => .empty
          | _ => collectBlockTrie g8 t (rem.erase v) (v :: revRoots) sub'
        BlockPTMatchQ blocksQ res ∧
        evalBlockTrieMapQ blocksQ res =
          sumPermStep (rem.erase v) t (v :: revRoots) (fun rts rem' =>
            let c := inducedCodeLen z8 g8 rts k
            sumList ((trie0.get? c).getD []) (fun (_, b) =>
              sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
                sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
                  let cy := inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)
                  let cz := inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)
                  blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz))))) := by
      intro v _
      have hdrop : stepTrie g8 v roots subTrie =
          TrieMap.dropBits ((j + 1) * j / 2) (inducedCodeLen z8 g8 (roots ++ [v]) (j + 1)) trie0 := by
        dsimp [subTrie, roots, j]
        exact (dropBits_inducedCodeLen_step g8 roots v trie0).symm
      have hrev_next : (v :: revRoots).reverse = roots ++ [v] := by simp [roots, List.reverse_cons]
      have hlen_next : (v :: revRoots).length + t = k := by simp; omega
      have hj_next : (roots ++ [v]).length = j + 1 := by simp [j, roots]
      have hrec := collectBlockTrie_eval blocksQ hnod hlt hq k trie0 hsub g8 t (rem.erase v) (v :: revRoots) hlen_next
      dsimp only at hrec
      rw [hrev_next, hj_next, Nat.add_sub_cancel, ← hdrop] at hrec
      have hs_eq : (match stepTrie g8 v roots subTrie with
          | .empty => .empty
          | _ => collectBlockTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie)) =
          collectBlockTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie) := by
        cases hs : stepTrie g8 v roots subTrie with
        | empty => exact (collectBlockTrie_empty g8 t (rem.erase v) (v :: revRoots)).symm
        | leaf _ => rfl
        | node _ _ => rfl
      dsimp only
      rw [hs_eq]
      exact hrec
    have hms : ∀ m ∈ rem.map (fun v =>
        match stepTrie g8 v roots subTrie with
        | .empty => .empty
        | _ => collectBlockTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie)),
        BlockPTMatchQ blocksQ m := by
      intro m hm
      rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩
      exact (hchild v hv).1
    have hmg := mergeBlockPTMaps_eval blocksQ hq _ hms
    cases hst : subTrie with
    | empty =>
      simp only [collectBlockTrie]
      have hsub_empty : ∀ v ∈ rem, stepTrie g8 v roots (.empty : TrieMap (List (Nat × FastBlock))) = .empty :=
        fun v _ => stepTrie_empty g8 v roots
      have hev0 : sumPermStep rem (t + 1) revRoots (fun rts rem' =>
          let c := inducedCodeLen z8 g8 rts k
          sumList ((trie0.get? c).getD []) (fun (_, b) =>
            sumList (subsetsWithRem b.a rem') (fun (y, rem2) =>
              sumList (subsetsWithRem b.a rem2) (fun (z, _) =>
                let cy := inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)
                let cz := inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)
                blockLeafMult b * evalSquaresOnCodes b.rawSquares (b.fam cy) (b.fam cz))))) = 0 := by
        rw [sumPermStep_succ]
        have hsum0 : ∀ (xs : List (Fin 8)) (f : Fin 8 → Int), (∀ v ∈ xs, f v = 0) → sumList xs f = 0 := by
          intro xs f hxs
          induction xs with
          | nil => rfl
          | cons x xs ihx =>
            simp only [sumList]
            rw [hxs x (by simp), ihx (fun y hy => hxs y (by simp [hy])), Int.zero_add]
        apply hsum0 rem
        intro v hv
        have hc := hchild v hv
        rw [hst, hsub_empty v hv] at hc
        simpa [evalBlockTrieMapQ_empty] using hc.2.symm
      change BlockPTMatchQ blocksQ .empty ∧ evalBlockTrieMapQ blocksQ .empty = _
      exact ⟨blockPTMatchQ_empty blocksQ, by rw [evalBlockTrieMapQ_empty, hev0]⟩
    | leaf _ =>
      simp only [collectBlockTrie]
      rw [← hst]
      refine ⟨hmg.1, ?_⟩
      change evalBlockTrieMapQ blocksQ (mergeBlockPTMaps (rem.map fun v =>
          match stepTrie g8 v roots subTrie with
          | .empty => .empty
          | _ => collectBlockTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie))) = _
      rw [hmg.2, sumList_map, sumPermStep_succ]
      apply sumList_congr
      intro v hv
      exact (hchild v hv).2
    | node _ _ =>
      simp only [collectBlockTrie]
      rw [← hst]
      refine ⟨hmg.1, ?_⟩
      change evalBlockTrieMapQ blocksQ (mergeBlockPTMaps (rem.map fun v =>
          match stepTrie g8 v roots subTrie with
          | .empty => .empty
          | _ => collectBlockTrie g8 t (rem.erase v) (v :: revRoots) (stepTrie g8 v roots subTrie))) = _
      rw [hmg.2, sumList_map, sumPermStep_succ]
      apply sumList_congr
      intro v hv
      exact (hchild v hv).2

def collectBlocksForK (g8 : Fin 8 → Fin 8 → Bool) (k : Nat) (bs : List (Nat × FastBlock)) :
    TrieMap PairTrie :=
  let trie0 := insertBlocksTrie (k * (k - 1) / 2) bs
  collectBlockTrie g8 k (List.finRange 8) [] trie0

theorem collectBlocksForK_eval (blocksQ : List (Nat × FastBlock × QMat))
    (hnod : (blocksQ.map (fun p => p.1)).Nodup)
    (hlt : ∀ p ∈ blocksQ, p.1 < 2 ^ 8)
    (hq : ∀ p ∈ blocksQ, BlockQValid p.2.1 p.2.2)
    (k : Nat) (hk : k ≤ 8) (bs : List (Nat × FastBlock))
    (hbs : ∀ p ∈ bs, (∃ q, (p.1, p.2, q) ∈ blocksQ) ∧ p.2.k = k ∧ p.2.k + 2 * p.2.a = 8 ∧
      FamPermInv p.2.k p.2.a p.2.typeCode p.2.fam)
    (g8 : Fin 8 → Fin 8 → Bool) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8) :
    BlockPTMatchQ blocksQ (collectBlocksForK g8 k bs) ∧
    evalBlockTrieMapQ blocksQ (collectBlocksForK g8 k bs) =
      sumS8 (fun π => sumList bs (fun (_, b) =>
        evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i))) := by
  let z8 : Fin 8 := ⟨0, by decide⟩
  let id8 : Fin 8 → Fin 8 := fun i => i
  let D := k * (k - 1) / 2
  let trie0 := insertBlocksTrie D bs
  have hsub : ∀ c p, p ∈ (trie0.get? c).getD [] → (∃ q, (p.1, p.2, q) ∈ blocksQ) ∧ p.2.k = k := by
    intro c p hp
    have hmem := insertBlocksTrie_mem D bs c p hp
    have h1 := hbs p hmem
    exact ⟨h1.1, h1.2.1⟩
  have hfold := collectBlockTrie_eval blocksQ hnod hlt hq k trie0 hsub g8 k (List.finRange 8) [] (by simp)
  have hsub0 : TrieMap.dropBits (([ ] : List (Fin 8)).reverse.length * (([ ] : List (Fin 8)).reverse.length - 1) / 2)
      (inducedCodeLen z8 g8 ([] : List (Fin 8)).reverse ([] : List (Fin 8)).reverse.length) trie0 = trie0 := rfl
  dsimp only at hfold
  change BlockPTMatchQ blocksQ (collectBlocksForK g8 k bs) ∧
    evalBlockTrieMapQ blocksQ (collectBlocksForK g8 k bs) = _
  dsimp only [collectBlocksForK]
  dsimp only [trie0, D] at hfold hsub0
  rw [← hsub0]
  refine ⟨hfold.1, ?_⟩
  rw [hfold.2, sumS8_swap_sumList]
  have heach : ∀ p ∈ bs,
      sumS8 (fun π => evalBlockCore z8 (relabel8 π g8) p.2.toBlockTerm8 id8) =
      sumPermStep (List.finRange 8) k [] (fun rts rem' =>
        if (inducedCodeLen z8 g8 rts k == p.2.typeCode) = true then
          sumList (subsetsWithRem p.2.a rem') (fun (y, rem2) =>
            sumList (subsetsWithRem p.2.a rem2) (fun (z, _) =>
              let cy := inducedCodeLen z8 g8 (rts ++ y) (p.2.k + p.2.a)
              let cz := inducedCodeLen z8 g8 (rts ++ z) (p.2.k + p.2.a)
              blockLeafMult p.2 * evalSquaresOnCodes p.2.rawSquares (p.2.fam cy) (p.2.fam cz)))
        else 0) := by
    intro p hp
    rcases p with ⟨idx, b⟩
    have hb := hbs (idx, b) hp
    have hbk : b.k = k := hb.2.1
    have hka : b.k + 2 * b.a = 8 := hb.2.2.1
    have hfam : FamPermInv b.k b.a b.typeCode b.fam := hb.2.2.2
    let F : List (Fin 8) → Int := fun v8 =>
      if (inducedCodeLen z8 g8 (v8.take k) k == b.typeCode) = true then
        let y := (v8.drop k).take b.a
        let z := (v8.drop (k + b.a)).take b.a
        Int.ofNat b.weight * evalSquaresOnCodes b.rawSquares
          (b.fam (inducedCodeLen z8 g8 (v8.take k ++ y) (b.k + b.a)))
          (b.fam (inducedCodeLen z8 g8 (v8.take k ++ z) (b.k + b.a)))
      else 0
    have hbridge : ∀ π : Fin 8 → Fin 8, IsPerm8 π →
        evalBlockCore z8 (relabel8 π g8) b.toBlockTerm8 id8 = F (sliceVec8 z8 π 0 8) := by
      intro π _
      have hpull_rts : inducedCodeLen z8 (relabel8 π g8) (sliceVec8 z8 id8 0 k) k =
          inducedCodeLen z8 g8 (sliceVec8 z8 π 0 k) k := by
        change inducedCodeLen z8 (graph8Of g8 π) (sliceVec8 z8 id8 0 k) k = _
        have hlen_rts : (sliceVec8 z8 id8 0 k).length = k := sliceVec8_length z8 id8 0 k
        rw [← inducedCodeLen_pullback z8 g8 π (sliceVec8 z8 id8 0 k) k (by omega)]
        rw [← sliceVec8_pullback z8 π id8 0 k (by omega)]
      have h8k : sliceVec8 z8 π 0 8 = sliceVec8 z8 π 0 k ++ sliceVec8 z8 π k (8 - k) := by
        have h := sliceVec8_append_zero z8 π k (8 - k)
        rw [show k + (8 - k) = 8 by omega] at h; exact h
      have htake_rts : (sliceVec8 z8 π 0 8).take k = sliceVec8 z8 π 0 k := by
        rw [h8k, List.take_left' (sliceVec8_length z8 π 0 k)]
      have hdrop_y : ((sliceVec8 z8 π 0 8).drop k).take b.a = sliceVec8 z8 π k b.a := by
        rw [h8k, List.drop_left' (sliceVec8_length z8 π 0 k)]
        rw [show 8 - k = b.a + b.a by omega, sliceVec8_append, List.take_left' (sliceVec8_length z8 π k b.a)]
      have hdrop_z : ((sliceVec8 z8 π 0 8).drop (k + b.a)).take b.a = sliceVec8 z8 π (k + b.a) b.a := by
        have h8ka : sliceVec8 z8 π 0 8 = sliceVec8 z8 π 0 (k + b.a) ++ sliceVec8 z8 π (k + b.a) b.a := by
          have h := sliceVec8_append_zero z8 π (k + b.a) b.a
          rw [show k + b.a + b.a = 8 by omega] at h; exact h
        rw [h8ka, List.drop_left' (sliceVec8_length z8 π 0 (k + b.a))]
        rw [List.take_of_length_le (Nat.le_of_eq (sliceVec8_length z8 π (k + b.a) b.a))]
      have hpull_y : inducedCodeLen z8 (relabel8 π g8)
          (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 b.k b.a) (b.k + b.a) =
          inducedCodeLen z8 g8 (sliceVec8 z8 π 0 k ++ sliceVec8 z8 π k b.a) (b.k + b.a) := by
        change inducedCodeLen z8 (graph8Of g8 π) _ _ = _
        have hlen : (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 b.k b.a).length = b.k + b.a := by simp [sliceVec8_length]
        rw [← inducedCodeLen_pullback z8 g8 π _ (b.k + b.a) (by omega), List.map_append]
        rw [← sliceVec8_pullback z8 π id8 0 b.k (by omega), ← sliceVec8_pullback z8 π id8 b.k b.a (by omega), hbk]
      have hpull_z : inducedCodeLen z8 (relabel8 π g8)
          (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 (b.k + b.a) b.a) (b.k + b.a) =
          inducedCodeLen z8 g8 (sliceVec8 z8 π 0 k ++ sliceVec8 z8 π (k + b.a) b.a) (b.k + b.a) := by
        change inducedCodeLen z8 (graph8Of g8 π) _ _ = _
        have hlen : (sliceVec8 z8 id8 0 b.k ++ sliceVec8 z8 id8 (b.k + b.a) b.a).length = b.k + b.a := by simp [sliceVec8_length]
        rw [← inducedCodeLen_pullback z8 g8 π _ (b.k + b.a) (by omega), List.map_append]
        rw [← sliceVec8_pullback z8 π id8 0 b.k (by omega), ← sliceVec8_pullback z8 π id8 (b.k + b.a) b.a (by omega), hbk]
      simp only [evalBlockCore, F, htake_rts, hdrop_y, hdrop_z]
      rw [hbk] at hpull_y hpull_z
      have hk_bt : b.toBlockTerm8.k = k := hbk
      have ha_bt : b.toBlockTerm8.a = b.a := rfl
      have htc_bt : b.toBlockTerm8.typeCode = b.typeCode := rfl
      have hw_bt : b.toBlockTerm8.weight = b.weight := rfl
      simp only [hk_bt, ha_bt, htc_bt, hw_bt]
      rw [hpull_rts, hpull_y, hpull_z, b.evalSquares_eq, hbk]
    rw [sumS8_eq_fact_mul_sumPermStep 8 (by omega) _ F hbridge]
    have hfact0 : Int.ofNat (factNat (8 - 8)) = 1 := rfl
    rw [hfact0, Int.one_mul]
    have h8eq : sumPermStep (List.finRange 8) 8 [] (fun p _ => F p) =
        sumPermStep (List.finRange 8) (k + (b.a + b.a)) [] (fun p _ => F p) :=
      congrArg (fun n => sumPermStep (List.finRange 8) n [] (fun p _ => F p)) (by omega)
    rw [h8eq, sumPermStep_add (List.finRange 8) k (b.a + b.a)]
    apply sumPermStep_nodup (List.finRange 8) (List.nodup_finRange 8) k []
    intro rts rem' hrts hrem_nod _
    have hrts_len : rts.length = k := by simpa using hrts
    by_cases htc : (inducedCodeLen z8 g8 rts k == b.typeCode) = true
    · simp only [htc, ↓reduceIte]
      have htc_eq : inducedCodeLen z8 g8 rts k = b.typeCode := by simpa using htc
      have htc_bk : inducedCodeLen z8 g8 rts b.k = b.typeCode := by rw [hbk]; exact htc_eq
      let G : List (Fin 8) → List (Fin 8) → Int := fun y z =>
        if (y.length == b.a && z.length == b.a) = true then
          Int.ofNat b.weight * evalSquaresOnCodes b.rawSquares
            (b.fam (inducedCodeLen z8 g8 (rts ++ y) (b.k + b.a)))
            (b.fam (inducedCodeLen z8 g8 (rts ++ z) (b.k + b.a)))
        else 0
      have hmatch : sumPermStep rem' (b.a + b.a) [] (fun yz _ => F (rts ++ yz)) =
          sumPermStep rem' (b.a + b.a) [] (fun yz _ => G (yz.take b.a) ((yz.drop b.a).take b.a)) := by
        apply sumPermStep_nodup rem' hrem_nod (b.a + b.a) []
        intro yz _ hyz _ _
        have hyz_len : yz.length = b.a + b.a := by simpa using hyz
        have hly : (yz.take b.a).length = b.a := List.length_take_of_le (by omega)
        have hlz : ((yz.drop b.a).take b.a).length = b.a := by simp; omega
        dsimp only [F, G]
        have hdz : ((rts ++ yz).drop (k + b.a)).take b.a = (yz.drop b.a).take b.a := by
          rw [show k + b.a = rts.length + b.a by rw [hrts_len], ← List.drop_drop, List.drop_left' rfl]
        rw [List.take_left' hrts_len, List.drop_left' hrts_len, hdz, htc]
        simp [hly, hlz]
      rw [hmatch]
      rw [sumPermStep_double_subsets rem' hrem_nod b.a G (fun y1 y2 z1 z2 hyperm hzperm => by
        dsimp only [G]
        by_cases hy1 : y1.length = b.a <;> by_cases hz1 : z1.length = b.a
        · have hy2 : y2.length = b.a := hyperm.length_eq.symm.trans hy1
          have hz2 : z2.length = b.a := hzperm.length_eq.symm.trans hz1
          simp only [hy1, hy2, hz1, hz2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          rw [hfam g8 rts y1 y2 hirr hsym (by omega) hy1 hyperm htc_bk,
              hfam g8 rts z1 z2 hirr hsym (by omega) hz1 hzperm htc_bk]
        · have hz2 : z2.length ≠ b.a := fun h => hz1 (hzperm.length_eq.trans h)
          simp [beq_false_of_ne hz1, beq_false_of_ne hz2]
        · have hy2 : y2.length ≠ b.a := fun h => hy1 (hyperm.length_eq.trans h)
          simp [beq_false_of_ne hy1, beq_false_of_ne hy2]
        · have hy2 : y2.length ≠ b.a := fun h => hy1 (hyperm.length_eq.trans h)
          simp [beq_false_of_ne hy1, beq_false_of_ne hy2])]
      rw [← sumList_smul]
      apply sumList_congr
      intro yr hyr
      have hspec1 := subsetsWithRem_spec b.a rem' hrem_nod yr hyr
      rw [← sumList_smul]
      apply sumList_congr
      intro zr hzr
      have hspec2 := subsetsWithRem_spec b.a yr.2 hspec1.2.1 zr hzr
      dsimp only [G, blockLeafMult]
      simp only [hspec1.1, hspec2.1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hrem8 : 8 - (b.k + 2 * b.a) = 0 := by omega
      rw [hrem8]
      have hf0 : factNat 0 = 1 := rfl
      rw [hf0, Nat.one_mul, ← Int.mul_assoc _ (Int.ofNat b.weight), int_ofNat_mul_eq]
    · have htc_f : (inducedCodeLen z8 g8 rts k == b.typeCode) = false := Bool.eq_false_iff.mpr htc
      simp only [htc_f, Bool.false_eq_true, ↓reduceIte]
      have hz2 : sumPermStep rem' (b.a + b.a) [] (fun p _ => F (rts ++ p)) =
          sumPermStep rem' (b.a + b.a) [] (fun _ _ => 0) := by
        apply sumPermStep_congr
        intro p _ _
        dsimp only [F]
        have htake : (rts ++ p).take k = rts := List.take_left' hrts_len
        rw [htake, htc_f]; rfl
      rw [hz2, sumPermStep_zero_fn]
  rw [sumList_congr heach, sumList_sumPermStep_swap]
  apply sumPermStep_congr
  intro rts _ _
  have hc_lt : inducedCodeLen z8 g8 rts k < 2 ^ D := inducedCodeLen_lt z8 g8 rts k
  rw [insertBlocksTrie_sumList D bs (inducedCodeLen z8 g8 rts k) hc_lt]

def fastBlocksS8Q (blocks : List FastBlock) (qBlocks : List QMat) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  let blocksQ := enumList 0 (blocks.zip qBlocks)
  let indexed := blocksQ.map (fun (idx, b, _) => (idx, b))
  if blocks.length ≤ 256 then
    let b0 := indexed.filter (fun p => p.2.k == 0)
    let b2 := indexed.filter (fun p => p.2.k == 2)
    let b4 := indexed.filter (fun p => p.2.k == 4)
    let b6 := indexed.filter (fun p => p.2.k == 6)
    let b8 := indexed.filter (fun p => p.2.k == 8)
    let ptMap := mergeBlockPTMaps [
      collectBlocksForK g8 0 b0,
      collectBlocksForK g8 2 b2,
      collectBlocksForK g8 4 b4,
      collectBlocksForK g8 6 b6,
      collectBlocksForK g8 8 b8 ]
    evalBlockTrieMapQ blocksQ ptMap
  else
    sumList (blocks.zip qBlocks) (fun (b, q) =>
      let pt := collectBlocksForK g8 b.k [(0, b)]
      evalBlockTrieMapQ [(0, b, q)] pt)

theorem fastBlocksS8Q_eq (blocks : List FastBlock) (qBlocks : List QMat)
    (hinv : ∀ b ∈ blocks, b.k + 2 * b.a = 8 ∧ (∀ cy, b.fam cy < 256) ∧ FamPermInv b.k b.a b.typeCode b.fam)
    (hq : ListRel BlockQValid blocks qBlocks)
    (g8 : Fin 8 → Fin 8 → Bool) (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8) :
    fastBlocksS8Q blocks qBlocks g8 =
      sumS8 (fun π => sumList (blocks.map FastBlock.toBlockTerm8)
        (fun b => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b (fun i => i))) := by
  have hzip_len : blocks.length = qBlocks.length := by
    clear hinv
    induction hq with
    | nil => rfl
    | cons _ _ ih => simp only [List.length_cons, ih]
  have hzip_mem : ∀ p ∈ blocks.zip qBlocks, p.1 ∈ blocks ∧ BlockQValid p.1 p.2 := by
    intro p hp
    clear hinv hzip_len
    induction hq with
    | nil => simp at hp
    | cons hab _ ih =>
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨by simp, hab⟩
      · have := ih hp'; exact ⟨by simp [this.1], this.2⟩
  have hzip_fst : (blocks.zip qBlocks).map Prod.fst = blocks := by
    clear hinv hzip_len hzip_mem
    induction hq with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  unfold fastBlocksS8Q
  by_cases hlen : blocks.length ≤ 256
  · simp only [hlen, ↓reduceIte]
    let blocksQ := enumList 0 (blocks.zip qBlocks)
    let indexed := blocksQ.map (fun (idx, b, _) => (idx, b))
    have hnod : (blocksQ.map (fun p => p.1)).Nodup := enumList_nodup_fst 0 (blocks.zip qBlocks)
    have hlt : ∀ p ∈ blocksQ, p.1 < 2 ^ 8 := by
      intro p hp
      have := enumList_lt_add 0 (blocks.zip qBlocks) p hp
      have hzl : (blocks.zip qBlocks).length = blocks.length := by simp [List.length_zip, hzip_len]
      omega
    have hbq_v : ∀ p ∈ blocksQ, BlockQValid p.2.1 p.2.2 := by
      intro p hp
      have hm : p.2 ∈ blocksQ.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [enumList_map_snd] at hm
      exact (hzip_mem p.2 hm).2
    have hall : ∀ p ∈ indexed, p.2 ∈ blocks ∧ ∃ q, (p.1, p.2, q) ∈ blocksQ := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨⟨i, b, q⟩, hmem, rfl⟩
      have hm : (b, q) ∈ blocksQ.map Prod.snd := List.mem_map.mpr ⟨(i, b, q), hmem, rfl⟩
      rw [enumList_map_snd] at hm
      exact ⟨(hzip_mem (b, q) hm).1, q, hmem⟩
    have heven : ∀ p ∈ indexed, p.2.k = 0 ∨ p.2.k = 2 ∨ p.2.k = 4 ∨ p.2.k = 6 ∨ p.2.k = 8 := by
      intro p hp
      have := (hinv p.2 (hall p hp).1).1
      omega
    have hbs : ∀ (k : Nat), ∀ p ∈ indexed.filter (fun p => p.2.k == k),
        (∃ q, (p.1, p.2, q) ∈ blocksQ) ∧ p.2.k = k ∧ p.2.k + 2 * p.2.a = 8 ∧
        FamPermInv p.2.k p.2.a p.2.typeCode p.2.fam := by
      intro k p hp
      have hp' := List.mem_filter.mp hp
      have ha := hall p hp'.1
      have hb := hinv p.2 ha.1
      exact ⟨ha.2, by simpa using hp'.2, hb.1, hb.2.2⟩
    have hc0 := collectBlocksForK_eval blocksQ hnod hlt hbq_v 0 (by omega) _ (hbs 0) g8 hirr hsym
    have hc2 := collectBlocksForK_eval blocksQ hnod hlt hbq_v 2 (by omega) _ (hbs 2) g8 hirr hsym
    have hc4 := collectBlocksForK_eval blocksQ hnod hlt hbq_v 4 (by omega) _ (hbs 4) g8 hirr hsym
    have hc6 := collectBlocksForK_eval blocksQ hnod hlt hbq_v 6 (by omega) _ (hbs 6) g8 hirr hsym
    have hc8 := collectBlocksForK_eval blocksQ hnod hlt hbq_v 8 (by omega) _ (hbs 8) g8 hirr hsym
    have hms : ∀ m ∈ [collectBlocksForK g8 0 (indexed.filter (fun p => p.2.k == 0)),
        collectBlocksForK g8 2 (indexed.filter (fun p => p.2.k == 2)),
        collectBlocksForK g8 4 (indexed.filter (fun p => p.2.k == 4)),
        collectBlocksForK g8 6 (indexed.filter (fun p => p.2.k == 6)),
        collectBlocksForK g8 8 (indexed.filter (fun p => p.2.k == 8))], BlockPTMatchQ blocksQ m := by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact hc0.1
      · exact hc2.1
      · exact hc4.1
      · exact hc6.1
      · exact hc8.1
    have hmg := mergeBlockPTMaps_eval blocksQ hbq_v _ hms
    rw [hmg.2]
    simp only [sumList]
    rw [hc0.2, hc2.2, hc4.2, hc6.2, hc8.2, Int.add_zero]
    rw [← sumS8_add, ← sumS8_add, ← sumS8_add, ← sumS8_add]
    congr 1; funext π
    have hsum_ord : sumList (indexed.filter (fun p => p.2.k == 0))
          (fun (_, b) => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i)) +
        (sumList (indexed.filter (fun p => p.2.k == 2))
          (fun (_, b) => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i)) +
         (sumList (indexed.filter (fun p => p.2.k == 4))
          (fun (_, b) => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i)) +
          (sumList (indexed.filter (fun p => p.2.k == 6))
          (fun (_, b) => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i)) +
           sumList (indexed.filter (fun p => p.2.k == 8))
          (fun (_, b) => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i))))) =
        sumList indexed (fun (_, b) => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i)) := by
      have hp := sumList_blocks_partition indexed heven
        (fun (_, b) => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i))
      omega
    rw [hsum_ord]
    have hind_snd : indexed.map Prod.snd = blocks := by
      dsimp only [indexed, blocksQ]
      rw [List.map_map]
      have h0 : (enumList 0 (blocks.zip qBlocks)).map (Prod.snd ∘ fun x => match x with | (idx, b, _) => (idx, b)) =
          ((enumList 0 (blocks.zip qBlocks)).map Prod.snd).map Prod.fst := by
        rw [List.map_map]; rfl
      rw [h0, enumList_map_snd, hzip_fst]
    have hmap : blocks.map FastBlock.toBlockTerm8 = indexed.map (fun p => p.2.toBlockTerm8) := by
      rw [← hind_snd, List.map_map]
      rfl
    have hrhs := sumList_map indexed (fun p => p.2.toBlockTerm8)
      (fun b => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b (fun i => i))
    rw [hmap, hrhs]
  · simp only [hlen, ↓reduceIte]
    have hsum_zip : sumList (blocks.zip qBlocks) (fun (b, q) =>
        evalBlockTrieMapQ [(0, b, q)] (collectBlocksForK g8 b.k [(0, b)])) =
        sumList (blocks.zip qBlocks) (fun (b, _) =>
          sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i))) := by
      apply sumList_congr
      intro ⟨b, q⟩ hbq
      have hzm := hzip_mem (b, q) hbq
      have hbi := hinv b hzm.1
      have hnod1 : (([(0, b, q)] : List (Nat × FastBlock × QMat)).map (fun p => p.1)).Nodup := by simp
      have hlt1 : ∀ p ∈ ([(0, b, q)] : List (Nat × FastBlock × QMat)), p.1 < 2 ^ 8 := by simp
      have hq1 : ∀ p ∈ ([(0, b, q)] : List (Nat × FastBlock × QMat)), BlockQValid p.2.1 p.2.2 := by
        intro p hp; simp at hp; subst hp; exact hzm.2
      have hbs1 : ∀ p ∈ ([(0, b)] : List (Nat × FastBlock)),
          (∃ q', (p.1, p.2, q') ∈ [(0, b, q)]) ∧ p.2.k = b.k ∧ p.2.k + 2 * p.2.a = 8 ∧
          FamPermInv p.2.k p.2.a p.2.typeCode p.2.fam := by
        intro p hp; simp at hp; subst hp; exact ⟨⟨q, by simp⟩, rfl, hbi.1, hbi.2.2⟩
      have hc := (collectBlocksForK_eval [(0, b, q)] hnod1 hlt1 hq1 b.k (by omega) [(0, b)] hbs1 g8 hirr hsym).2
      simpa [sumList] using hc
    rw [hsum_zip]
    have hmap_s : sumList (blocks.zip qBlocks) (fun (b, _) =>
        sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i))) =
        sumList blocks (fun b =>
          sumS8 (fun π => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i))) := by
      clear hinv hzip_len hzip_mem hzip_fst hlen hsum_zip
      induction hq with
      | nil => rfl
      | cons _ _ ih => simp only [List.zip_cons_cons, sumList]; rw [ih]
    rw [hmap_s]
    rw [← sumS8_swap_sumList blocks (fun π b => evalBlockCore ⟨0, by decide⟩ (relabel8 π g8) b.toBlockTerm8 (fun i => i))]
    congr 1
    funext π
    rw [sumList_map]

def addLocPairsForZ (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (l : FastLoc) (w fy : Nat) (pt : PairTrie) :
    List (List (Fin 8) × List (Fin 8)) → PairTrie
  | [] => pt
  | (z, _) :: zs =>
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cz := inducedCodeLen z8 g8 (roots ++ z) ((specMeta l.name).1 + l.a)
    let fz := l.fam cz
    addLocPairsForZ roots g8 l w fy (PairTrie.addSym 8 w 8 pt fy fz) zs

def addLocPairsForY (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (l : FastLoc) (w : Nat) (pt : PairTrie) :
    List (List (Fin 8) × List (Fin 8)) → PairTrie
  | [] => pt
  | (y, rem2) :: ys =>
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cy := inducedCodeLen z8 g8 (roots ++ y) ((specMeta l.name).1 + l.a)
    let fy := l.fam cy
    let pt' := addLocPairsForZ roots g8 l w fy pt (subsetsWithRem l.a rem2)
    addLocPairsForY roots g8 l w pt' ys

def accumLocBuckets (l : FastLoc) (g8 : Fin 8 → Fin 8 → Bool)
    (roots : List (Fin 8)) (r0 r1 : Fin 8) :
    List (List (Fin 8) × List (Fin 8)) → PairTrie → PairTrie → PairTrie × PairTrie
  | [], posPt, negPt => (posPt, negPt)
  | (ds, rem2) :: rest, posPt, negPt =>
    match fastRoleGapSum l.name g8 r0 r1 ds with
    | Int.ofNat 0 => accumLocBuckets l g8 roots r0 r1 rest posPt negPt
    | Int.ofNat (w + 1) =>
      let ys := subsetsWithRem l.a rem2
      accumLocBuckets l g8 roots r0 r1 rest (addLocPairsForY roots g8 l (w + 1) posPt ys) negPt
    | Int.negSucc wn =>
      let ys := subsetsWithRem l.a rem2
      accumLocBuckets l g8 roots r0 r1 rest posPt (addLocPairsForY roots g8 l (wn + 1) negPt ys)

def fastLocSingleQ (l : FastLoc) (q : QMat) (g8 : Fin 8 → Fin 8 → Bool)
    (roots rem1 : List (Fin 8)) : Int :=
  let z8 : Fin 8 := ⟨0, by decide⟩
  let k := (specMeta l.name).1
  let d := (specMeta l.name).2.1
  if (inducedCodeLen z8 g8 roots k == l.typeCode) = true then
    let r0 := nthDef z8 roots 0
    let r1 := if k == 1 then r0 else nthDef z8 roots 1
    let mult := Int.ofNat (factNat (8 - (k + d + 2 * l.a)) * factNat l.a * factNat l.a)
    let (posPt, negPt) := accumLocBuckets l g8 roots r0 r1 (subsetsWithRem d rem1) .empty .empty
    Int.ofNat l.weight * mult * (PairTrie.evalQ posPt q - PairTrie.evalQ negPt q)
  else 0

theorem addLocPairsForZ_match (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (l : FastLoc) (q : QMat) (hq : LocQValid l q) (w fy : Nat)
    (hfy : fy < hq.2.choose) (zs : List (List (Fin 8) × List (Fin 8)))
    (pt : PairTrie) (hwf : WellFormedPairTrie 8 8 pt)
    (heq : PairTrie.evalSum 8 8 pt (QMat.getRaw q) = PairTrie.evalSum 8 8 pt (evalSquaresOnCodes l.rawSquares)) :
    WellFormedPairTrie 8 8 (addLocPairsForZ roots g8 l w fy pt zs) ∧
    PairTrie.evalSum 8 8 (addLocPairsForZ roots g8 l w fy pt zs) (QMat.getRaw q) =
      PairTrie.evalSum 8 8 (addLocPairsForZ roots g8 l w fy pt zs) (evalSquaresOnCodes l.rawSquares) ∧
    PairTrie.evalSum 8 8 (addLocPairsForZ roots g8 l w fy pt zs) (evalSquaresOnCodes l.rawSquares) =
      PairTrie.evalSum 8 8 pt (evalSquaresOnCodes l.rawSquares) +
        Int.ofNat w * sumList zs (fun (z, _) =>
          let z8 : Fin 8 := ⟨0, by decide⟩
          let cz := inducedCodeLen z8 g8 (roots ++ z) ((specMeta l.name).1 + l.a)
          evalSquaresOnCodes l.rawSquares fy (l.fam cz)) := by
  have hspec := hq.2.choose_spec
  induction zs generalizing pt with
  | nil => exact ⟨hwf, heq, by simp [addLocPairsForZ, sumList]⟩
  | cons z zs ih =>
    rcases z with ⟨zv, _⟩
    simp only [addLocPairsForZ, sumList]
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cz := inducedCodeLen z8 g8 (roots ++ zv) ((specMeta l.name).1 + l.a)
    have hfz : l.fam cz < hq.2.choose := hspec.2.1 cz
    have hwf' := PairTrie.addSym_wf 8 w 8 pt fy (l.fam cz) hwf
    have hm := PairTrie.addSym_evalSum_match pt q l.rawSquares hq.2.choose hspec.2.2 hwf heq
      w fy (l.fam cz) hfy hfz hspec.1
    have ih1 := ih (PairTrie.addSym 8 w 8 pt fy (l.fam cz)) hwf' hm.1
    refine ⟨ih1.1, ih1.2.1, ?_⟩
    rw [ih1.2.2, hm.2, Int.mul_add, Int.add_assoc]

theorem addLocPairsForY_match (roots : List (Fin 8)) (g8 : Fin 8 → Fin 8 → Bool)
    (l : FastLoc) (q : QMat) (hq : LocQValid l q) (w : Nat)
    (ys : List (List (Fin 8) × List (Fin 8)))
    (pt : PairTrie) (hwf : WellFormedPairTrie 8 8 pt)
    (heq : PairTrie.evalSum 8 8 pt (QMat.getRaw q) = PairTrie.evalSum 8 8 pt (evalSquaresOnCodes l.rawSquares)) :
    WellFormedPairTrie 8 8 (addLocPairsForY roots g8 l w pt ys) ∧
    PairTrie.evalSum 8 8 (addLocPairsForY roots g8 l w pt ys) (QMat.getRaw q) =
      PairTrie.evalSum 8 8 (addLocPairsForY roots g8 l w pt ys) (evalSquaresOnCodes l.rawSquares) ∧
    PairTrie.evalSum 8 8 (addLocPairsForY roots g8 l w pt ys) (evalSquaresOnCodes l.rawSquares) =
      PairTrie.evalSum 8 8 pt (evalSquaresOnCodes l.rawSquares) +
        Int.ofNat w * sumList ys (fun (y, rem2) =>
          let z8 : Fin 8 := ⟨0, by decide⟩
          let cy := inducedCodeLen z8 g8 (roots ++ y) ((specMeta l.name).1 + l.a)
          sumList (subsetsWithRem l.a rem2) (fun (z, _) =>
            let cz := inducedCodeLen z8 g8 (roots ++ z) ((specMeta l.name).1 + l.a)
            evalSquaresOnCodes l.rawSquares (l.fam cy) (l.fam cz))) := by
  have hspec := hq.2.choose_spec
  induction ys generalizing pt with
  | nil => exact ⟨hwf, heq, by simp [addLocPairsForY, sumList]⟩
  | cons y ys ih =>
    rcases y with ⟨yv, rem2⟩
    simp only [addLocPairsForY, sumList]
    let z8 : Fin 8 := ⟨0, by decide⟩
    let cy := inducedCodeLen z8 g8 (roots ++ yv) ((specMeta l.name).1 + l.a)
    have hfy : l.fam cy < hq.2.choose := hspec.2.1 cy
    have hz := addLocPairsForZ_match roots g8 l q hq w (l.fam cy) hfy (subsetsWithRem l.a rem2) pt hwf heq
    have ih1 := ih (addLocPairsForZ roots g8 l w (l.fam cy) pt (subsetsWithRem l.a rem2)) hz.1 hz.2.1
    refine ⟨ih1.1, ih1.2.1, ?_⟩
    rw [ih1.2.2, hz.2.2, Int.mul_add, Int.add_assoc]

theorem accumLocBuckets_eval (l : FastLoc) (q : QMat) (hq : LocQValid l q)
    (g8 : Fin 8 → Fin 8 → Bool) (roots : List (Fin 8)) (r0 r1 : Fin 8)
    (hfam_lt : ∀ cy, l.fam cy < 256)
    (dsList : List (List (Fin 8) × List (Fin 8)))
    (posPt negPt : PairTrie)
    (hp_wf : WellFormedPairTrie 8 8 posPt) (hn_wf : WellFormedPairTrie 8 8 negPt)
    (hp_eq : PairTrie.evalSum 8 8 posPt (QMat.getRaw q) = PairTrie.evalSum 8 8 posPt (evalSquaresOnCodes l.rawSquares))
    (hn_eq : PairTrie.evalSum 8 8 negPt (QMat.getRaw q) = PairTrie.evalSum 8 8 negPt (evalSquaresOnCodes l.rawSquares)) :
    let (p', n') := accumLocBuckets l g8 roots r0 r1 dsList posPt negPt
    PairTrie.evalQ p' q - PairTrie.evalQ n' q =
      (PairTrie.evalSum 8 8 posPt (evalSquaresOnCodes l.rawSquares) -
       PairTrie.evalSum 8 8 negPt (evalSquaresOnCodes l.rawSquares)) +
      sumList dsList (fun (ds, rem2) =>
        let gsum := fastRoleGapSum l.name g8 r0 r1 ds
        if gsum == 0 then 0
        else gsum * evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 (buildLocPairTrie l g8 roots rem2))) := by
  induction dsList generalizing posPt negPt with
  | nil =>
    simp only [accumLocBuckets, sumList, Int.add_zero]
    rw [PairTrie.evalQ_eq 8 8 posPt q hp_wf hq.1, PairTrie.evalQ_eq 8 8 negPt q hn_wf hq.1, hp_eq, hn_eq]
  | cons hd tl ih =>
    rcases hd with ⟨ds, rem2⟩
    simp only [accumLocBuckets, sumList]
    have hrem2 : evalFactoredSOS l.squaresPN (PairTrie.toGroupedAux 8 8 0 1 (buildLocPairTrie l g8 roots rem2)) =
        sumList (subsetsWithRem l.a rem2) (fun (y, rem3) =>
          let cy := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ y) ((specMeta l.name).1 + l.a)
          sumList (subsetsWithRem l.a rem3) (fun (z, _) =>
            let cz := inducedCodeLen ⟨0, by decide⟩ g8 (roots ++ z) ((specMeta l.name).1 + l.a)
            evalSquaresOnCodes l.rawSquares (l.fam cy) (l.fam cz))) := by
      exact (buildLocPairTrie_eval l g8 roots rem2 hfam_lt).trans (by
        apply sumList_congr; intro ⟨y, rem3⟩ _; rfl)
    cases hg : fastRoleGapSum l.name g8 r0 r1 ds with
    | ofNat w =>
      cases w with
      | zero =>
        have hz : (Int.ofNat 0 == (0 : Int)) = true := rfl
        simp only [hz, ↓reduceIte, Int.zero_add]
        exact ih posPt negPt hp_wf hn_wf hp_eq hn_eq
      | succ w' =>
        have hnz : (Int.ofNat (w' + 1) == (0 : Int)) = false := by
          apply beq_false_of_ne; simp only [Int.ofNat_eq_natCast]; omega
        simp only [hnz, Bool.false_eq_true, ↓reduceIte]
        have hy := addLocPairsForY_match roots g8 l q hq (w' + 1) (subsetsWithRem l.a rem2) posPt hp_wf hp_eq
        have ih1 := ih (addLocPairsForY roots g8 l (w' + 1) posPt (subsetsWithRem l.a rem2)) negPt
          hy.1 hn_wf hy.2.1 hn_eq
        rcases hacc : accumLocBuckets l g8 roots r0 r1 tl
            (addLocPairsForY roots g8 l (w' + 1) posPt (subsetsWithRem l.a rem2)) negPt with ⟨p', n'⟩
        rw [hacc] at ih1
        dsimp only at ih1 ⊢
        rw [ih1, hy.2.2, ← hrem2]
        omega
    | negSucc wn =>
      have hnz : (Int.negSucc wn == (0 : Int)) = false := by
        apply beq_false_of_ne; intro h; cases h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      have hy := addLocPairsForY_match roots g8 l q hq (wn + 1) (subsetsWithRem l.a rem2) negPt hn_wf hn_eq
      have ih1 := ih posPt (addLocPairsForY roots g8 l (wn + 1) negPt (subsetsWithRem l.a rem2))
        hp_wf hy.1 hp_eq hy.2.1
      rcases hacc : accumLocBuckets l g8 roots r0 r1 tl
          posPt (addLocPairsForY roots g8 l (wn + 1) negPt (subsetsWithRem l.a rem2)) with ⟨p', n'⟩
      rw [hacc] at ih1
      dsimp only at ih1 ⊢
      have hns : Int.negSucc wn = -(Int.ofNat (wn + 1)) := by
        rw [Int.negSucc_eq]; rfl
      rw [ih1, hy.2.2, ← hrem2, hns, Int.neg_mul]
      omega

theorem fastLocSingleQ_eq_fastLocSingle (l : FastLoc) (q : QMat) (hq : LocQValid l q)
    (hfam_lt : ∀ cy, l.fam cy < 256) (g8 : Fin 8 → Fin 8 → Bool) (roots rem1 : List (Fin 8)) :
    fastLocSingleQ l q g8 roots rem1 = fastLocSingle l g8 roots rem1 := by
  unfold fastLocSingleQ fastLocSingle
  by_cases htc : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta l.name).1 == l.typeCode) = true
  · simp only [htc, ↓reduceIte]
    let r0 := nthDef ⟨0, by decide⟩ roots 0
    let r1 := if (specMeta l.name).1 == 1 then nthDef ⟨0, by decide⟩ roots 0 else nthDef ⟨0, by decide⟩ roots 1
    have hacc := accumLocBuckets_eval l q hq g8 roots r0 r1
      hfam_lt (subsetsWithRem (specMeta l.name).2.1 rem1) .empty .empty (wf_pair_empty 8 8) (wf_pair_empty 8 8) rfl rfl
    rcases hres : accumLocBuckets l g8 roots r0 r1 (subsetsWithRem (specMeta l.name).2.1 rem1) .empty .empty with ⟨p', n'⟩
    rw [hres] at hacc
    dsimp only at hacc ⊢
    have h0 : PairTrie.evalSum 8 8 .empty (evalSquaresOnCodes l.rawSquares) -
        PairTrie.evalSum 8 8 .empty (evalSquaresOnCodes l.rawSquares) = 0 := rfl
    rw [h0, Int.zero_add] at hacc
    change Int.ofNat l.weight * _ * (PairTrie.evalQ p' q - PairTrie.evalQ n' q) = _
    rw [hacc, ← sumList_smul]
    apply sumList_congr
    intro ⟨ds, rem2⟩ _
    dsimp only [r0, r1] at *
    by_cases hz : (fastRoleGapSum l.name g8 (nthDef ⟨0, by decide⟩ roots 0)
        (if ((specMeta l.name).1 == 1) = true then nthDef ⟨0, by decide⟩ roots 0 else nthDef ⟨0, by decide⟩ roots 1) ds == 0) = true
    · simp only [hz, ↓reduceIte, Int.mul_zero]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      ac_rfl
  · have htcf : (inducedCodeLen ⟨0, by decide⟩ g8 roots (specMeta l.name).1 == l.typeCode) = false :=
      Bool.eq_false_iff.mpr htc
    simp only [htcf, Bool.false_eq_true, ↓reduceIte]

def fastLocBaseTermQ (l : FastLoc) (q : QMat) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  if (specMeta l.name).1 == 1 then
    sumList (List.finRange 8) (fun r0 => fastLocSingleQ l q g8 [r0] ((List.finRange 8).erase r0))
  else
    sumList (List.finRange 8) (fun r0 =>
      sumList ((List.finRange 8).erase r0) (fun r1 =>
        fastLocSingleQ l q g8 [r0, r1] (((List.finRange 8).erase r0).erase r1)))

theorem fastLocBaseTermQ_eq (l : FastLoc) (q : QMat) (hq : LocQValid l q)
    (hfam_lt : ∀ cy, l.fam cy < 256) (g8 : Fin 8 → Fin 8 → Bool) :
    fastLocBaseTermQ l q g8 = fastLocBaseTerm l g8 := by
  unfold fastLocBaseTermQ fastLocBaseTerm
  split
  · apply sumList_congr; intro r0 _
    exact fastLocSingleQ_eq_fastLocSingle l q hq hfam_lt g8 [r0] _
  · apply sumList_congr; intro r0 _; apply sumList_congr; intro r1 _
    exact fastLocSingleQ_eq_fastLocSingle l q hq hfam_lt g8 [r0, r1] _

def fastHostBase8S8Q (fc : FastCertData) (qBlocks qLocs : List QMat) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  let bSum := fastBlocksS8Q fc.blocks qBlocks g8
  let cUnbr := fc.cons.filter (fun c => isUnbranched c.name)
  let lUnbr := (fc.locs.zip qLocs).filter (fun (l, _) => isUnbranched l.name)
  let cSum := sumList cUnbr (fun c => fastConsBaseTerm c g8)
  let lSum := sumList lUnbr (fun (l, q) => fastLocBaseTermQ l q g8)
  bSum + cSum + lSum

def fastPairBucketFromListsQ (consList : List FastCons) (locsList : List (FastLoc × QMat))
    (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) : Int :=
  let remIJ := ((List.finRange 8).erase i).erase j
  let remJI := ((List.finRange 8).erase j).erase i
  sumList consList (fun c => fastConsSingle c g8 [i, j] remIJ + fastConsSingle c g8 [j, i] remJI) +
    sumList locsList (fun (l, q) => fastLocSingleQ l q g8 [i, j] remIJ + fastLocSingleQ l q g8 [j, i] remJI)

def fastHostBucketsS8Q (fc : FastCertData) (qLocs : List QMat) (g8 : Fin 8 → Fin 8 → Bool) : List PairBucket :=
  let consC := fc.cons.filter (fun c => (specMeta c.name).2.2 == some true)
  let locsQ := fc.locs.zip qLocs
  let locsC := locsQ.filter (fun (l, _) => (specMeta l.name).2.2 == some true)
  let consN := fc.cons.filter (fun c => (specMeta c.name).2.2 == some false)
  let locsN := locsQ.filter (fun (l, _) => (specMeta l.name).2.2 == some false)
  allPairs8.map (fun (i, j) =>
    { cVal := fastPairBucketFromListsQ consC locsC g8 i j
      nVal := fastPairBucketFromListsQ consN locsN g8 i j
      chooseC := false })

def fastHostTotal8S8Q (fc : FastCertData) (qBlocks qLocs : List QMat) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  fastHostBase8S8Q fc qBlocks qLocs g8 + sumBucketMax (fastHostBucketsS8Q fc qLocs g8)

theorem sumList_filter_zip {α β : Type} (xs : List α) (ys : List β) (p : α → Bool)
    (f : α → β → Int) (g : α → Int)
    (hrel : ListRel (fun a b => f a b = g a) xs ys) :
    sumList ((xs.zip ys).filter (fun (a, _) => p a)) (fun (a, b) => f a b) =
      sumList (xs.filter p) g := by
  induction hrel with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    simp only [List.zip_cons_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [↓reduceIte, sumList]
      rw [hab, ih]

theorem fastHostTotal8S8Q_eq (fc : FastCertData) (qBlocks qLocs : List QMat) (g8 : Fin 8 → Fin 8 → Bool)
    (hinv : FastCertInv fc) (hq : FastCertQValid fc qBlocks qLocs)
    (hirr : IsIrrefl 8 g8) (hsym : IsSymm 8 g8) :
    fastHostTotal8S8Q fc qBlocks qLocs g8 = hostTotal8S8 fc.toCertData8 g8 := by
  have hloc_rel : ∀ (fn : FastLoc → QMat → Int) (gn : FastLoc → Int),
      (∀ l q, LocQValid l q → (∀ cy, l.fam cy < 256) → fn l q = gn l) →
      ListRel (fun l q => fn l q = gn l) fc.locs qLocs := by
    intro fn gn hfg
    have hinv_l := hinv.2.2
    have hq_l := hq.2
    clear hinv hq
    suffices h : ∀ (ls : List FastLoc) (qs : List QMat),
        (∀ l ∈ ls, (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8 ∧
          l.typeCode = (if l.name == .E_mu1 || l.name == .E_mu2 then 1 else 0) ∧
          (∀ cy, l.fam cy < 256) ∧ FamPermInv (specMeta l.name).1 l.a l.typeCode l.fam) →
        ListRel LocQValid ls qs →
        ListRel (fun l q => fn l q = gn l) ls qs from h fc.locs qLocs hinv_l hq_l
    intro ls qs hls hql
    induction hql with
    | nil => exact ListRel.nil
    | @cons l q ls' qs' h1 _ ih =>
      exact ListRel.cons (hfg l q h1 (hls l (by simp)).2.2.1)
        (ih (fun x hx => hls x (by simp [hx])))
  have hbase : fastHostBase8S8Q fc qBlocks qLocs g8 = hostBase8S8 fc.toCertData8 g8 := by
    rw [← fastHostBase8S8_eq fc g8 hinv hirr hsym]
    unfold fastHostBase8S8Q fastHostBase8S8
    dsimp only
    rw [fastBlocksS8Q_eq fc.blocks qBlocks hinv.1 hq.1 g8 hirr hsym]
    rw [fastBlocksS8_eq fc.blocks hinv.1 g8 hirr hsym]
    have hl : sumList ((fc.locs.zip qLocs).filter (fun (l, _) => isUnbranched l.name))
        (fun (l, q) => fastLocBaseTermQ l q g8) =
        sumList (fc.locs.filter (fun l => isUnbranched l.name)) (fun l => fastLocBaseTerm l g8) :=
      sumList_filter_zip fc.locs qLocs (fun l => isUnbranched l.name)
        (fun l q => fastLocBaseTermQ l q g8) (fun l => fastLocBaseTerm l g8)
        (hloc_rel (fun l q => fastLocBaseTermQ l q g8) (fun l => fastLocBaseTerm l g8)
          (fun l q hqv hfam => fastLocBaseTermQ_eq l q hqv hfam g8))
    rw [hl]
  have hbuckets : fastHostBucketsS8Q fc qLocs g8 = fastHostBucketsS8 fc g8 := by
    unfold fastHostBucketsS8Q fastHostBucketsS8
    apply List.map_congr_left
    intro ⟨i, j⟩ _
    dsimp only
    congr 1
    · unfold fastPairBucketFromListsQ fastPairBucketFromLists
      dsimp only
      congr 1
      exact sumList_filter_zip fc.locs qLocs (fun l => (specMeta l.name).2.2 == some true)
        (fun l q => fastLocSingleQ l q g8 [i, j] (((List.finRange 8).erase i).erase j) +
                    fastLocSingleQ l q g8 [j, i] (((List.finRange 8).erase j).erase i))
        (fun l => fastLocSingle l g8 [i, j] (((List.finRange 8).erase i).erase j) +
                  fastLocSingle l g8 [j, i] (((List.finRange 8).erase j).erase i))
        (hloc_rel _ _ (fun l q hqv hfam => by
          rw [fastLocSingleQ_eq_fastLocSingle l q hqv hfam,
              fastLocSingleQ_eq_fastLocSingle l q hqv hfam]))
    · unfold fastPairBucketFromListsQ fastPairBucketFromLists
      dsimp only
      congr 1
      exact sumList_filter_zip fc.locs qLocs (fun l => (specMeta l.name).2.2 == some false)
        (fun l q => fastLocSingleQ l q g8 [i, j] (((List.finRange 8).erase i).erase j) +
                    fastLocSingleQ l q g8 [j, i] (((List.finRange 8).erase j).erase i))
        (fun l => fastLocSingle l g8 [i, j] (((List.finRange 8).erase i).erase j) +
                  fastLocSingle l g8 [j, i] (((List.finRange 8).erase j).erase i))
        (hloc_rel _ _ (fun l q hqv hfam => by
          rw [fastLocSingleQ_eq_fastLocSingle l q hqv hfam,
              fastLocSingleQ_eq_fastLocSingle l q hqv hfam]))
  rw [← fastHostTotal8S8_eq fc g8 hinv hirr hsym]
  unfold fastHostTotal8S8Q fastHostTotal8S8
  rw [hbase, fastHostBase8S8_eq fc g8 hinv hirr hsym, hbuckets]

end Erdos128

end
