module

public import Erdos128.SamplingBridge

@[expose] public section

namespace Erdos128

/-!
# `S_8`-Symmetrized Host Bridge & Isomorphism Invariance (`HostIso`)

Defines `sumS8` (recursive sum over all `8! = 40,320` bijections `Fin 8 → Fin 8`),
`hostTotal8S8` (with `max(C_{i,j}, N_{i,j})` kept outside `sumS8` per pair `{i, j}`),
and proves:
1. `selectedTotal8S8_sum_nonneg`
2. `selectedTotal8S8_le_hostTotal8S8`
3. `hostTotal8S8_iso_invariant` (unconditionally for any `cert : CertData8`)
4. `with_replacement_contradiction_S8`
-/

/- ========================================================================= -/
/- 1. `Fin 8` Bijections (`IsPerm8`, `invPerm8`) & `AdjSwap8` Decomposition   -/
/- ========================================================================= -/

def IsPerm8 (π : Fin 8 → Fin 8) : Prop :=
  (∀ a b : Fin 8, π a = π b → a = b) ∧ (∀ b : Fin 8, ∃ a : Fin 8, π a = b)

theorem isPerm8_id : IsPerm8 (fun i => i) :=
  ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

theorem isPerm8_comp {σ π : Fin 8 → Fin 8} (hσ : IsPerm8 σ) (hπ : IsPerm8 π) :
    IsPerm8 (fun i => σ (π i)) := by
  refine ⟨fun a b h => hπ.1 a b (hσ.1 _ _ h), fun c => ?_⟩
  obtain ⟨b, hb⟩ := hσ.2 c
  obtain ⟨a, ha⟩ := hπ.2 b
  exact ⟨a, by simp [ha, hb]⟩

def invPerm8 (π : Fin 8 → Fin 8) (y : Fin 8) : Fin 8 :=
  ((List.finRange 8).find? (fun x => π x == y)).getD ⟨0, by decide⟩

theorem invPerm8_right {π : Fin 8 → Fin 8} (hπ : IsPerm8 π) (y : Fin 8) :
    π (invPerm8 π y) = y := by
  obtain ⟨a, ha⟩ := hπ.2 y
  have hsome : ∃ x, (List.finRange 8).find? (fun x => π x == y) = some x := by
    cases hf : (List.finRange 8).find? (fun x => π x == y) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf a (List.mem_finRange a)
      simp [ha] at hfalse
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hsome
  have hsat := List.find?_some hx
  have hinv : invPerm8 π y = x := by simp [invPerm8, hx]
  rw [hinv]
  simpa using hsat

theorem invPerm8_left {π : Fin 8 → Fin 8} (hπ : IsPerm8 π) (x : Fin 8) :
    invPerm8 π (π x) = x :=
  hπ.1 _ x (invPerm8_right hπ (π x))

theorem isPerm8_invPerm8 {π : Fin 8 → Fin 8} (hπ : IsPerm8 π) :
    IsPerm8 (invPerm8 π) := by
  refine ⟨fun a b h => ?_, fun y => ⟨π y, invPerm8_left hπ y⟩⟩
  have h1 := congrArg π h
  rw [invPerm8_right hπ a, invPerm8_right hπ b] at h1
  exact h1

theorem invPerm8_comp_left {σ π : Fin 8 → Fin 8} (hσ : IsPerm8 σ) (hπ : IsPerm8 π) (y : Fin 8) :
    invPerm8 (fun i => σ (π i)) (σ y) = invPerm8 π y := by
  have hcomp := isPerm8_comp hσ hπ
  apply hcomp.1
  have h1 : (fun i => σ (π i)) (invPerm8 (fun i => σ (π i)) (σ y)) = σ y :=
    invPerm8_right hcomp (σ y)
  have h2 : (fun i => σ (π i)) (invPerm8 π y) = σ y := by
    dsimp only; rw [invPerm8_right hπ y]
  exact h1.trans h2.symm

def adjSwapNat : Nat → AdjSwap8
  | 0 => .s01
  | 1 => .s12
  | 2 => .s23
  | 3 => .s34
  | 4 => .s45
  | 5 => .s56
  | _ => .s67

def upSwaps : Nat → Nat → List AdjSwap8
  | _, 0 => []
  | a, d + 1 => adjSwapNat a :: upSwaps (a + 1) d

def downSwaps : Nat → Nat → List AdjSwap8
  | _, 0 => []
  | b, d + 1 => adjSwapNat (b - 1) :: downSwaps (b - 1) d

def transpSwaps (a b : Fin 8) : List AdjSwap8 :=
  if a.val < b.val then
    let d := b.val - a.val
    upSwaps a.val d ++ downSwaps (b.val - 1) (d - 1)
  else if b.val < a.val then
    let d := a.val - b.val
    upSwaps b.val d ++ downSwaps (a.val - 1) (d - 1)
  else []

theorem permIndex_transpSwaps_all :
    ((List.finRange 8).all fun a =>
      (List.finRange 8).all fun b =>
        (List.finRange 8).all fun i =>
          permIndex (transpSwaps a b) i == (if i == a then b else if i == b then a else i)) = true := by
  decide

theorem permIndex_transpSwaps (a b i : Fin 8) :
    permIndex (transpSwaps a b) i = (if i == a then b else if i == b then a else i) := by
  have h1 := List.all_eq_true.mp permIndex_transpSwaps_all a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
  have h3 := List.all_eq_true.mp h2 i (List.mem_finRange i)
  exact of_decide_eq_true (by simpa using h3)

theorem permIndex_append (ps qs : List AdjSwap8) (i : Fin 8) :
    permIndex (ps ++ qs) i = permIndex qs (permIndex ps i) := by
  induction ps generalizing i with
  | nil => rfl
  | cons s rest ih => exact ih (adjSwapIdx s i)

theorem exists_adjSwaps_for_perm_aux (π : Fin 8 → Fin 8) (hπ : IsPerm8 π) :
    ∀ (m : Nat) (q : Fin 8 → Fin 8), IsPerm8 q →
      (∀ i : Fin 8, i.val < 8 - m → q i = π i) →
      ∃ ps : List AdjSwap8, ∀ i : Fin 8, q (permIndex ps i) = π i
  | 0, q, _, hagree => ⟨[], fun i => hagree i (by omega)⟩
  | m + 1, q, hq, hagree => by
    let k : Nat := 7 - m
    have hk8 : k < 8 := by omega
    have hk_eq : 8 - (m + 1) = k := by omega
    let kf : Fin 8 := ⟨k, hk8⟩
    obtain ⟨j, hj⟩ := hq.2 (π kf)
    have hjk : k ≤ j.val := by
      by_cases hlt : j.val < k
      · have hqj := hagree j (by omega)
        rw [hj] at hqj
        have heq := hπ.1 kf j hqj
        have hveq : kf.val = j.val := congrArg Fin.val heq
        dsimp [kf] at hveq
        omega
      · omega
    let ts := transpSwaps kf j
    let q' : Fin 8 → Fin 8 := fun i => q (permIndex ts i)
    have hts_perm : IsPerm8 (permIndex ts) := by
      refine ⟨fun x y hxy => ?_, fun y => ⟨permIndex ts y, ?_⟩⟩
      · rw [permIndex_transpSwaps, permIndex_transpSwaps] at hxy
        by_cases hx1 : x = kf <;> by_cases hx2 : x = j <;>
        by_cases hy1 : y = kf <;> by_cases hy2 : y = j <;>
        simp_all
      · rw [permIndex_transpSwaps]
        by_cases hy1 : y = kf <;> by_cases hy2 : y = j <;>
        (rw [permIndex_transpSwaps]; simp_all)
    have hq' : IsPerm8 q' := isPerm8_comp hq hts_perm
    have hagree' : ∀ i : Fin 8, i.val < 8 - m → q' i = π i := by
      intro i hi
      by_cases hik : i.val < k
      · have hne1 : (i == kf) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; dsimp [kf] at this; omega)
        have hne2 : (i == j) = false := beq_false_of_ne (fun h => by have := congrArg Fin.val h; omega)
        have hti : permIndex ts i = i := by simp [ts, permIndex_transpSwaps, hne1, hne2]
        simp only [q', hti]
        exact hagree i (by omega)
      · have hieq : i = kf := Fin.ext (by dsimp [kf]; omega)
        subst hieq
        have htk : permIndex ts kf = j := by simp [ts, permIndex_transpSwaps]
        simp only [q', htk, hj]
    obtain ⟨ps', hps'⟩ := exists_adjSwaps_for_perm_aux π hπ m q' hq' hagree'
    refine ⟨ps' ++ ts, fun i => ?_⟩
    rw [permIndex_append]
    exact hps' i

theorem exists_adjSwaps_for_perm (π : Fin 8 → Fin 8) (hπ : IsPerm8 π) :
    ∃ ps : List AdjSwap8, ∀ i : Fin 8, permIndex ps i = π i :=
  exists_adjSwaps_for_perm_aux π hπ 8 (fun i => i) isPerm8_id (fun i hi => by omega)

theorem sumTuples8_isPerm8 {n : Nat} (hn : 0 < n) (π : Fin 8 → Fin 8) (hπ : IsPerm8 π)
    (F : (Fin 8 → Fin n) → Int) :
    sumTuples8 n hn (fun v => F (fun i => v (π i))) = sumTuples8 n hn F := by
  obtain ⟨ps, hps⟩ := exists_adjSwaps_for_perm π hπ
  have heq : (fun v : Fin 8 → Fin n => F (fun i => v (π i))) =
      (fun v => F (applyPerm8 ps v)) := by
    funext v; congr 1; funext i; exact congrArg v (hps i).symm
  rw [heq]
  exact sumTuples8_perm8 n hn ps F

/- ========================================================================= -/
/- 2. Recursive `sumS8` & `sumS8_left_comp_perm`                              -/
/- ========================================================================= -/

def sumS8Aux : Nat → List (Fin 8) → (Fin 8 → Fin 8) → ((Fin 8 → Fin 8) → Int) → Int
  | 0, _, π, f => f π
  | m + 1, rem, π, f =>
    sumList rem (fun y =>
      sumS8Aux m (rem.erase y) (fun i => if i.val == 7 - m then y else π i) f)

def sumS8 (f : (Fin 8 → Fin 8) → Int) : Int :=
  sumS8Aux 8 (List.finRange 8) (fun i => i) f

theorem sumS8Aux_add :
    ∀ (m : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) (f g : (Fin 8 → Fin 8) → Int),
      sumS8Aux m rem π (fun p => f p + g p) = sumS8Aux m rem π f + sumS8Aux m rem π g
  | 0, _, _, _, _ => rfl
  | m + 1, rem, π, f, g => by
    simp only [sumS8Aux]
    have h1 : ∀ y ∈ rem,
        sumS8Aux m (rem.erase y) (fun i => if i.val == 7 - m then y else π i) (fun p => f p + g p) =
        sumS8Aux m (rem.erase y) (fun i => if i.val == 7 - m then y else π i) f +
        sumS8Aux m (rem.erase y) (fun i => if i.val == 7 - m then y else π i) g :=
      fun y _ => sumS8Aux_add m (rem.erase y) _ f g
    rw [sumList_congr h1, sumList_add]

theorem sumS8_add (f g : (Fin 8 → Fin 8) → Int) :
    sumS8 (fun p => f p + g p) = sumS8 f + sumS8 g :=
  sumS8Aux_add 8 (List.finRange 8) (fun i => i) f g

theorem sumS8Aux_le :
    ∀ (m : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) (f g : (Fin 8 → Fin 8) → Int),
      (∀ p, f p ≤ g p) → sumS8Aux m rem π f ≤ sumS8Aux m rem π g
  | 0, _, π, f, g, h => h π
  | m + 1, rem, π, f, g, h => by
    simp only [sumS8Aux]
    apply sumList_le; intro y _
    exact sumS8Aux_le m (rem.erase y) _ f g h

theorem sumS8_le (f g : (Fin 8 → Fin 8) → Int) (h : ∀ p, f p ≤ g p) :
    sumS8 f ≤ sumS8 g :=
  sumS8Aux_le 8 (List.finRange 8) (fun i => i) f g h

theorem sumS8Aux_nonneg :
    ∀ (m : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) (f : (Fin 8 → Fin 8) → Int),
      (∀ p, 0 ≤ f p) → 0 ≤ sumS8Aux m rem π f
  | 0, _, π, f, h => h π
  | m + 1, rem, π, f, h => by
    simp only [sumS8Aux]
    apply sumList_nonneg; intro y _
    exact sumS8Aux_nonneg m (rem.erase y) _ f h

theorem sumS8_nonneg (f : (Fin 8 → Fin 8) → Int) (h : ∀ p, 0 ≤ f p) :
    0 ≤ sumS8 f :=
  sumS8Aux_nonneg 8 (List.finRange 8) (fun i => i) f h

def PartialBij (k : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) : Prop :=
  rem.Nodup ∧
  rem.length = 8 - k ∧
  (∀ i : Fin 8, i.val < k → π i ∉ rem) ∧
  (∀ i j : Fin 8, i.val < k → j.val < k → π i = π j → i = j) ∧
  (∀ y : Fin 8, y ∉ rem → ∃ i : Fin 8, i.val < k ∧ π i = y)

theorem nodup_erase {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (y : α), xs.Nodup → (xs.erase y).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: rest, y, hnod => by
    cases hnod with
    | cons h1 h2 =>
      by_cases hxy : x = y
      · subst hxy; simp [List.erase_cons_head]; exact h2
      · have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.erase_cons, hb, Bool.false_eq_true, ↓reduceIte]
        refine List.Pairwise.cons ?_ (nodup_erase rest y h2)
        intro z hz heq
        exact h1 z (List.mem_of_mem_erase hz) heq

theorem mem_erase_iff_ne {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {y z : α}, xs.Nodup → (z ∈ xs.erase y ↔ z ∈ xs ∧ z ≠ y)
  | [], _, _, _ => by simp [List.erase_nil]
  | x :: rest, y, z, hnod => by
    cases hnod with
    | cons h1 h2 =>
      by_cases hxy : x = y
      · subst hxy
        simp only [List.erase_cons_head, List.mem_cons]
        constructor
        · intro hz
          refine ⟨Or.inr hz, fun hzx => ?_⟩
          subst hzx
          exact h1 z hz rfl
        · rintro ⟨rfl | hz, hne⟩
          · exact False.elim (hne rfl)
          · exact hz
      · have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.erase_cons, hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rw [mem_erase_iff_ne h2]
        constructor
        · rintro (rfl | ⟨hz, hne⟩)
          · exact ⟨Or.inl rfl, hxy⟩
          · exact ⟨Or.inr hz, hne⟩
        · rintro ⟨rfl | hz, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hz, hne⟩

theorem sumS8Aux_nonneg_of_partialBij :
    ∀ (m : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) (f : (Fin 8 → Fin 8) → Int),
      m ≤ 8 →
      PartialBij (8 - m) rem π →
      (∀ p, IsPerm8 p → 0 ≤ f p) →
      0 ≤ sumS8Aux m rem π f
  | 0, rem, π, f, _, hpb, hf => by
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hpb.2.1)
    subst hnil
    have hperm : IsPerm8 π := by
      refine ⟨fun a b h => hpb.2.2.2.1 a b (by omega) (by omega) h, fun b => ?_⟩
      obtain ⟨a, _, ha⟩ := hpb.2.2.2.2 b (by simp)
      exact ⟨a, ha⟩
    exact hf π hperm
  | m + 1, rem, π, f, hm8, hpb, hf => by
    simp only [sumS8Aux]
    apply sumList_nonneg; intro y hy
    let k := 7 - m
    have hk_eq : 8 - (m + 1) = k := by omega
    have hk_next : 8 - m = k + 1 := by omega
    rw [hk_eq] at hpb
    let rem' := rem.erase y
    let π' : Fin 8 → Fin 8 := fun i => if i.val == k then y else π i
    apply sumS8Aux_nonneg_of_partialBij m rem' π' f (by omega) _ hf
    rw [hk_next]
    have hnod' : rem'.Nodup := nodup_erase rem y hpb.1
    have hlen' : rem'.length = 8 - (k + 1) := by
      rw [List.length_erase_of_mem hy, hpb.2.1]; omega
    have hnotin' : ∀ i : Fin 8, i.val < k + 1 → π' i ∉ rem' := by
      intro i hi hmem
      rw [mem_erase_iff_ne hpb.1] at hmem
      by_cases hik : i.val = k
      · have hpi : π' i = y := by simp [π', hik]
        rw [hpi] at hmem
        exact hmem.2 rfl
      · have hpi : π' i = π i := by
          dsimp only [π']; split
          · rename_i hbeq; exfalso; exact hik (beq_iff_eq.mp hbeq)
          · rfl
        rw [hpi] at hmem
        exact hpb.2.2.1 i (by omega) hmem.1
    have hinj' : ∀ i j : Fin 8, i.val < k + 1 → j.val < k + 1 → π' i = π' j → i = j := by
      intro i j hi hj heq
      by_cases hik : i.val = k <;> by_cases hjk : j.val = k
      · exact Fin.ext (by omega)
      · have hpi : π' i = y := by simp [π', hik]
        have hpj : π' j = π j := by
          dsimp only [π']; split
          · rename_i hbeq; exfalso; exact hjk (beq_iff_eq.mp hbeq)
          · rfl
        rw [hpi, hpj] at heq
        exact False.elim (hpb.2.2.1 j (by omega) (heq ▸ hy))
      · have hpi : π' i = π i := by
          dsimp only [π']; split
          · rename_i hbeq; exfalso; exact hik (beq_iff_eq.mp hbeq)
          · rfl
        have hpj : π' j = y := by simp [π', hjk]
        rw [hpi, hpj] at heq
        exact False.elim (hpb.2.2.1 i (by omega) (heq.symm ▸ hy))
      · have hpi : π' i = π i := by
          dsimp only [π']; split
          · rename_i hbeq; exfalso; exact hik (beq_iff_eq.mp hbeq)
          · rfl
        have hpj : π' j = π j := by
          dsimp only [π']; split
          · rename_i hbeq; exfalso; exact hjk (beq_iff_eq.mp hbeq)
          · rfl
        rw [hpi, hpj] at heq
        exact hpb.2.2.2.1 i j (by omega) (by omega) heq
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

theorem sumS8_nonneg_of_perm8 (f : (Fin 8 → Fin 8) → Int) (h : ∀ p, IsPerm8 p → 0 ≤ f p) :
    0 ≤ sumS8 f := by
  unfold sumS8
  refine sumS8Aux_nonneg_of_partialBij 8 (List.finRange 8) (fun i => i) f (Nat.le_refl 8) ?_ h
  refine ⟨List.nodup_finRange 8, by simp, fun i hi => by omega, fun i j hi => by omega, ?_⟩
  intro y hy
  exact False.elim (hy (List.mem_finRange y))

theorem sumList_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumList (xs.map g) f = sumList xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, sumList, ih]

theorem sumList_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Int) :
    sumList xs f = sumList ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumList, ih]
  | swap x y l => simp only [sumList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (σ : α → β) (hinj : ∀ x y, σ x = σ y → x = y) :
    ∀ (xs : List α) (y : α), (xs.erase y).map σ = (xs.map σ).erase (σ y)
  | [], _ => rfl
  | x :: rest, y => by
    by_cases hxy : x = y
    · subst hxy
      simp [List.erase_cons_head]
    · have h1 : (x == y) = false := beq_false_of_ne hxy
      have h2 : (σ x == σ y) = false := beq_false_of_ne (fun h => hxy (hinj x y h))
      simp only [List.erase_cons, h1, Bool.false_eq_true, ↓reduceIte, List.map_cons, h2]
      rw [list_erase_map_inj σ hinj rest y]

theorem sumS8Aux_perm :
    ∀ (m : Nat) {rem1 rem2 : List (Fin 8)} (_h : rem1.Perm rem2) (π : Fin 8 → Fin 8)
      (f : (Fin 8 → Fin 8) → Int),
      sumS8Aux m rem1 π f = sumS8Aux m rem2 π f
  | 0, _, _, _, _, _ => rfl
  | m + 1, rem1, rem2, h, π, f => by
    simp only [sumS8Aux]
    have hperm : ∀ y, sumS8Aux m (rem1.erase y) (fun i => if i.val == 7 - m then y else π i) f =
        sumS8Aux m (rem2.erase y) (fun i => if i.val == 7 - m then y else π i) f :=
      fun y => sumS8Aux_perm m (h.erase y) _ f
    rw [sumList_congr (fun y _ => hperm y)]
    exact sumList_perm h _

theorem sumS8Aux_irrel_base :
    ∀ (m : Nat) (rem : List (Fin 8)) (π1 π2 : Fin 8 → Fin 8) (f : (Fin 8 → Fin 8) → Int),
      m ≤ 8 →
      (∀ i : Fin 8, i.val < 8 - m → π1 i = π2 i) →
      sumS8Aux m rem π1 f = sumS8Aux m rem π2 f
  | 0, _, π1, π2, f, _, hagree => by
    have hfun : π1 = π2 := funext fun i => hagree i (by omega)
    rw [hfun]
  | m + 1, rem, π1, π2, f, hm8, hagree => by
    simp only [sumS8Aux]
    apply sumList_congr; intro y _
    apply sumS8Aux_irrel_base m (rem.erase y) _ _ f (by omega)
    intro i hi
    by_cases hik : i.val = 7 - m
    · simp [hik]
    · have hb : (i.val == 7 - m) = false := beq_false_of_ne hik
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact hagree i (by omega)

theorem sumS8Aux_map_comp (σ : Fin 8 → Fin 8) (hσ : IsPerm8 σ) :
    ∀ (m : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) (f : (Fin 8 → Fin 8) → Int),
      rem.Nodup →
      sumS8Aux m rem π (fun p => f (fun i => σ (p i))) =
        sumS8Aux m (rem.map σ) (fun i => σ (π i)) f
  | 0, _, _, _, _ => rfl
  | m + 1, rem, π, f, hnod => by
    simp only [sumS8Aux, sumList_map]
    apply sumList_congr; intro y _
    have hih := sumS8Aux_map_comp σ hσ m (rem.erase y) (fun i => if i.val == 7 - m then y else π i) f
      (nodup_erase rem y hnod)
    rw [hih, list_erase_map_inj σ hσ.1 rem y]
    congr 1
    funext i
    split <;> rfl

theorem finRange8_map_perm (σ : Fin 8 → Fin 8) (hσ : IsPerm8 σ) :
    ((List.finRange 8).map σ).Perm (List.finRange 8) := by
  have hnod_map : ∀ (xs : List (Fin 8)), xs.Nodup → (xs.map σ).Nodup := by
    intro xs hxs
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons x rest ih =>
      cases hxs with
      | cons h1 h2 =>
        refine List.Pairwise.cons ?_ (ih h2)
        intro y hy heq
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact h1 z hz (hσ.1 x z heq)
  have hnod : ((List.finRange 8).map σ).Nodup :=
    hnod_map (List.finRange 8) (List.nodup_finRange 8)
  refine (List.perm_ext_iff_of_nodup hnod (List.nodup_finRange 8)).mpr ?_
  intro y
  constructor
  · intro _; exact List.mem_finRange y
  · intro _
    obtain ⟨x, hx⟩ := hσ.2 y
    exact List.mem_map.mpr ⟨x, List.mem_finRange x, hx⟩

theorem sumS8_left_comp_perm (σ : Fin 8 → Fin 8) (hσ : IsPerm8 σ)
    (f : (Fin 8 → Fin 8) → Int) :
    sumS8 (fun π => f (fun i => σ (π i))) = sumS8 f := by
  unfold sumS8
  rw [sumS8Aux_map_comp σ hσ 8 (List.finRange 8) (fun i => i) f (List.nodup_finRange 8)]
  rw [sumS8Aux_perm 8 (finRange8_map_perm σ hσ)]
  exact sumS8Aux_irrel_base 8 (List.finRange 8) (fun i => σ i) (fun i => i) f (Nat.le_refl 8)
    (fun _ hi => by omega)

theorem sumS8Aux_swap_sumList {α : Type} (xs : List α) :
    ∀ (m : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8) (f : (Fin 8 → Fin 8) → α → Int),
      sumS8Aux m rem π (fun p => sumList xs (fun x => f p x)) =
        sumList xs (fun x => sumS8Aux m rem π (fun p => f p x))
  | 0, _, _, _ => rfl
  | m + 1, rem, π, f => by
    simp only [sumS8Aux]
    have h1 : ∀ y ∈ rem,
        sumS8Aux m (rem.erase y) (fun i => if i.val == 7 - m then y else π i)
          (fun p => sumList xs (fun x => f p x)) =
        sumList xs (fun x => sumS8Aux m (rem.erase y) (fun i => if i.val == 7 - m then y else π i)
          (fun p => f p x)) :=
      fun y _ => sumS8Aux_swap_sumList xs m (rem.erase y) _ f
    rw [sumList_congr h1, sumList_swap]

theorem sumS8_swap_sumList {α : Type} (xs : List α) (f : (Fin 8 → Fin 8) → α → Int) :
    sumS8 (fun p => sumList xs (fun x => f p x)) = sumList xs (fun x => sumS8 (fun p => f p x)) :=
  sumS8Aux_swap_sumList xs 8 (List.finRange 8) (fun i => i) f

/- ========================================================================= -/
/- 3. Unordered-Pair Sum Symmetry over `allPairs8`                           -/
/- ========================================================================= -/

def ordPair8 (x y : Fin 8) : Fin 8 × Fin 8 :=
  if x.val < y.val then (x, y) else (y, x)

theorem allPairs8_nodup : allPairs8.Nodup := by
  decide

theorem allPairs8_mem_iff (x y : Fin 8) :
    (x, y) ∈ allPairs8 ↔ x.val < y.val := by
  have hcheck : ((List.finRange 8).all fun a =>
      (List.finRange 8).all fun b =>
        ((a, b) ∈ allPairs8) == decide (a.val < b.val)) = true := by
    decide
  have h1 := List.all_eq_true.mp hcheck x (List.mem_finRange x)
  have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)
  have hb : ((x, y) ∈ allPairs8) = decide (x.val < y.val) := by simpa using h2
  rw [hb]
  exact decide_eq_true_iff

theorem allPairs8_perm_of_isPerm8 (τ : Fin 8 → Fin 8) (hτ : IsPerm8 τ) :
    (allPairs8.map fun p => ordPair8 (τ p.1) (τ p.2)).Perm allPairs8 := by
  have hinj : ∀ p q : Fin 8 × Fin 8,
      p ∈ allPairs8 → q ∈ allPairs8 →
      ordPair8 (τ p.1) (τ p.2) = ordPair8 (τ q.1) (τ q.2) → p = q := by
    intro p q hp hq heq
    have hp_lt : p.1.val < p.2.val := (allPairs8_mem_iff p.1 p.2).mp hp
    have hq_lt : q.1.val < q.2.val := (allPairs8_mem_iff q.1 q.2).mp hq
    unfold ordPair8 at heq
    split at heq <;> split at heq
    · have h1 := hτ.1 _ _ (congrArg Prod.fst heq)
      have h2 := hτ.1 _ _ (congrArg Prod.snd heq)
      exact Prod.ext h1 h2
    · have h1 := hτ.1 _ _ (congrArg Prod.fst heq)
      have h2 := hτ.1 _ _ (congrArg Prod.snd heq)
      rw [h1, h2] at hp_lt; omega
    · have h1 := hτ.1 _ _ (congrArg Prod.fst heq)
      have h2 := hτ.1 _ _ (congrArg Prod.snd heq)
      rw [h1, h2] at hp_lt; omega
    · have h1 := hτ.1 _ _ (congrArg Prod.fst heq)
      have h2 := hτ.1 _ _ (congrArg Prod.snd heq)
      exact Prod.ext h2 h1
  have hnod : (allPairs8.map fun p => ordPair8 (τ p.1) (τ p.2)).Nodup := by
    clear hinj
    have hgen : ∀ (xs : List (Fin 8 × Fin 8)), xs.Nodup → (∀ p ∈ xs, p.1.val < p.2.val) →
        (xs.map fun p => ordPair8 (τ p.1) (τ p.2)).Nodup := by
      intro xs hxs hlt
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons a rest ih =>
        cases hxs with
        | cons h1 h2 =>
          simp only [List.map_cons]
          refine List.Pairwise.cons ?_ (ih h2 fun p hp => hlt p (List.Mem.tail a hp))
          intro y hy heq
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          have ha_lt := hlt a (List.Mem.head rest)
          have hb_lt := hlt b (List.Mem.tail a hb)
          have heq_ab : a = b := by
            unfold ordPair8 at heq
            split at heq <;> split at heq
            · exact Prod.ext (hτ.1 _ _ (congrArg Prod.fst heq)) (hτ.1 _ _ (congrArg Prod.snd heq))
            · have e1 := hτ.1 _ _ (congrArg Prod.fst heq)
              have e2 := hτ.1 _ _ (congrArg Prod.snd heq)
              rw [e1, e2] at ha_lt; omega
            · have e1 := hτ.1 _ _ (congrArg Prod.fst heq)
              have e2 := hτ.1 _ _ (congrArg Prod.snd heq)
              rw [e1, e2] at ha_lt; omega
            · exact Prod.ext (hτ.1 _ _ (congrArg Prod.snd heq)) (hτ.1 _ _ (congrArg Prod.fst heq))
          exact h1 b hb heq_ab
    exact hgen allPairs8 allPairs8_nodup fun p hp => (allPairs8_mem_iff p.1 p.2).mp hp
  refine (List.perm_ext_iff_of_nodup hnod allPairs8_nodup).mpr ?_
  intro xy
  rcases xy with ⟨x, y⟩
  constructor
  · intro hmem
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem
    have hp_lt : p.1.val < p.2.val := (allPairs8_mem_iff p.1 p.2).mp hp
    have hne : τ p.1 ≠ τ p.2 := fun h => by
      have := hτ.1 _ _ h; rw [this] at hp_lt; omega
    have hlt_ord : (ordPair8 (τ p.1) (τ p.2)).1.val < (ordPair8 (τ p.1) (τ p.2)).2.val := by
      unfold ordPair8
      split
      · assumption
      · rename_i hnot
        have hne' : (τ p.1).val ≠ (τ p.2).val := fun h => hne (Fin.ext h)
        dsimp only; omega
    rw [heq] at hlt_ord
    exact (allPairs8_mem_iff x y).mpr hlt_ord
  · intro hmem
    have hxy_lt : x.val < y.val := (allPairs8_mem_iff x y).mp hmem
    obtain ⟨a, ha⟩ := hτ.2 x
    obtain ⟨b, hb⟩ := hτ.2 y
    have hne : a ≠ b := fun h => by subst h; rw [ha] at hb; rw [hb] at hxy_lt; omega
    have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
    by_cases hab : a.val < b.val
    · refine List.mem_map.mpr ⟨(a, b), (allPairs8_mem_iff a b).mpr hab, ?_⟩
      simp [ordPair8, ha, hb, hxy_lt]
    · have hba : b.val < a.val := by omega
      refine List.mem_map.mpr ⟨(b, a), (allPairs8_mem_iff b a).mpr hba, ?_⟩
      have hnot : ¬ (y.val < x.val) := by omega
      simp [ordPair8, ha, hb, hnot]

theorem sumList_allPairs8_perm (τ : Fin 8 → Fin 8) (hτ : IsPerm8 τ)
    (F : Fin 8 → Fin 8 → Int) (hF : ∀ x y, F x y = F y x) :
    sumList allPairs8 (fun p => F (τ p.1) (τ p.2)) = sumList allPairs8 (fun p => F p.1 p.2) := by
  have h1 : sumList allPairs8 (fun p => F (τ p.1) (τ p.2)) =
      sumList allPairs8 (fun p => let q := ordPair8 (τ p.1) (τ p.2); F q.1 q.2) := by
    apply sumList_congr; intro p _
    unfold ordPair8
    split
    · rfl
    · exact hF (τ p.1) (τ p.2)
  rw [h1, ← sumList_map allPairs8 (fun p => ordPair8 (τ p.1) (τ p.2)) (fun q => F q.1 q.2)]
  exact sumList_perm (allPairs8_perm_of_isPerm8 τ hτ) _

/- ========================================================================= -/
/- 4. `S_8`-Symmetrized Totals, Coherent Dominance & Isomorphism Invariance -/
/- ========================================================================= -/

def relabel8 (π : Fin 8 → Fin 8) (g8 : Fin 8 → Fin 8 → Bool) : Fin 8 → Fin 8 → Bool :=
  fun a b => g8 (π a) (π b)

def selectedTotal8S8 (cert : CertData8) (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (v : Fin 8 → Fin n) : Int :=
  sumS8 (fun π => selectedTotal8 cert n hn adj (fun i => v (π i)))

def hostBase8S8 (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  sumS8 (fun π => hostBase8 cert (relabel8 π g8))

def pairBucketCS8 (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) : Int :=
  sumS8 (fun π => pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))

def pairBucketNS8 (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) : Int :=
  sumS8 (fun π => pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))

def hostBucketsS8 (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (col : Fin 8 → Fin 8 → Bool) :
    List PairBucket :=
  allPairs8.map fun (i, j) =>
    ⟨pairBucketCS8 cert g8 i j, pairBucketNS8 cert g8 i j, col i j⟩

def hostTotal8S8 (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) : Int :=
  hostBase8S8 cert g8 + sumBucketMax (hostBucketsS8 cert g8 (fun _ _ => false))

theorem pairBucketC_symm (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) :
    pairBucketC cert g8 i j = pairBucketC cert g8 j i := by
  unfold pairBucketC
  dsimp only
  refine congr (congrArg (· + ·) (sumList_congr fun c _ => ?_)) (sumList_congr fun l _ => ?_)
  · simp [Bool.or_comm]
  · simp [Bool.or_comm]

theorem pairBucketN_symm (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) :
    pairBucketN cert g8 i j = pairBucketN cert g8 j i := by
  unfold pairBucketN
  dsimp only
  refine congr (congrArg (· + ·) (sumList_congr fun c _ => ?_)) (sumList_congr fun l _ => ?_)
  · simp [Bool.or_comm]
  · simp [Bool.or_comm]

theorem pairBucketCS8_symm (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) :
    pairBucketCS8 cert g8 i j = pairBucketCS8 cert g8 j i := by
  unfold pairBucketCS8
  congr 1; funext π
  exact pairBucketC_symm cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)

theorem pairBucketNS8_symm (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool) (i j : Fin 8) :
    pairBucketNS8 cert g8 i j = pairBucketNS8 cert g8 j i := by
  unfold pairBucketNS8
  congr 1; funext π
  exact pairBucketN_symm cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)

theorem sumTuples8_sumList {n : Nat} (hn : 0 < n) {α : Type} (xs : List α)
    (F : α → (Fin 8 → Fin n) → Int) :
    sumTuples8 n hn (fun v => sumList xs (fun x => F x v)) =
      sumList xs (fun x => sumTuples8 n hn (F x)) := by
  induction xs with
  | nil =>
    unfold sumTuples8 sumList
    rw [roleSumList_const, Int.mul_zero]
  | cons x rest ih =>
    simp only [sumList]
    rw [sumTuples8_add, ih]

theorem sumS8Aux_swap_sumTuples8 {n : Nat} (hn : 0 < n) :
    ∀ (m : Nat) (rem : List (Fin 8)) (π : Fin 8 → Fin 8)
      (f : (Fin 8 → Fin 8) → (Fin 8 → Fin n) → Int),
      sumTuples8 n hn (fun v => sumS8Aux m rem π (fun p => f p v)) =
        sumS8Aux m rem π (fun p => sumTuples8 n hn (fun v => f p v))
  | 0, _, _, _ => rfl
  | m + 1, rem, π, f => by
    simp only [sumS8Aux]
    rw [sumTuples8_sumList hn rem]
    apply sumList_congr; intro y _
    exact sumS8Aux_swap_sumTuples8 hn m (rem.erase y) _ f

theorem sumS8_swap_sumTuples8 {n : Nat} (hn : 0 < n)
    (f : (Fin 8 → Fin 8) → (Fin 8 → Fin n) → Int) :
    sumTuples8 n hn (fun v => sumS8 (fun p => f p v)) =
      sumS8 (fun p => sumTuples8 n hn (fun v => f p v)) :=
  sumS8Aux_swap_sumTuples8 hn 8 (List.finRange 8) (fun i => i) f

theorem selectedTotal8S8_sum_nonneg {cert : CertData8} (hvalid : CertDataValid cert)
    (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj)
    (hsub : ∀ v : Fin n, 2 * deg n adj v < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ sumTuples8 n hn (selectedTotal8S8 cert n hn adj) := by
  unfold selectedTotal8S8
  rw [sumS8_swap_sumTuples8 hn]
  apply sumS8_nonneg_of_perm8
  intro π hπ
  rw [sumTuples8_isPerm8 hn π hπ]
  exact selectedTotal8_sum_nonneg hvalid n hn adj h_symm h_tf hsub hnolow

theorem sumBucketMax_hostBucketsS8_indep (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool)
    (col1 col2 : Fin 8 → Fin 8 → Bool) :
    sumBucketMax (hostBucketsS8 cert g8 col1) = sumBucketMax (hostBucketsS8 cert g8 col2) := by
  unfold hostBucketsS8
  induction allPairs8 with
  | nil => rfl
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    simp only [List.map_cons, sumBucketMax, bucketMax, ih]

theorem sumSelected_hostBucketsS8_map (cert : CertData8) (g8 : Fin 8 → Fin 8 → Bool)
    (col : Fin 8 → Fin 8 → Bool) :
    sumSelected (hostBucketsS8 cert g8 col) =
      sumList allPairs8 (fun (i, j) =>
        if col i j then pairBucketCS8 cert g8 i j else pairBucketNS8 cert g8 i j) := by
  unfold hostBucketsS8
  induction allPairs8 with
  | nil => rfl
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    simp only [List.map_cons, sumSelected, bucketSelected, sumList, ih]

theorem selectedTotal8S8_le_hostTotal8S8 {cert : CertData8} (hvalid : CertDataValid cert)
    (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool) (v : Fin 8 → Fin n) :
    selectedTotal8S8 cert n hn adj v ≤ hostTotal8S8 cert (graph8Of adj v) := by
  let g8 := graph8Of adj v
  let col : Fin 8 → Fin 8 → Bool := fun i j => chooseC n adj (v i) (v j)
  have hcol_symm : ∀ i j, col i j = col j i := fun i j => chooseC_symm n adj (v i) (v j)
  have hper_perm : ∀ (π : Fin 8 → Fin 8), IsPerm8 π →
      selectedTotal8 cert n hn adj (fun i => v (π i)) =
        hostBase8 cert (relabel8 π g8) +
        sumList allPairs8 (fun (i, j) =>
          if col i j then
            pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
          else
            pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)) := by
    intro π hπ
    let vπ : Fin 8 → Fin n := fun i => v (π i)
    let gπ : Fin 8 → Fin 8 → Bool := graph8Of adj vπ
    have hgπ : gπ = relabel8 π g8 := rfl
    let colπ : Fin 8 → Fin 8 → Bool := fun a b => chooseC n adj (vπ a) (vπ b)
    have hsplit : selectedTotal8 cert n hn adj vπ =
        hostBase8 cert gπ + sumSelected (hostBuckets cert gπ colπ) := by
      let z0 : Fin n := ⟨0, hn⟩
      let z8 : Fin 8 := ⟨0, by decide⟩
      let id8 : Fin 8 → Fin 8 := fun i => i
      have hblk : sumList cert.blocks (fun b => evalBlockCore z0 adj b (applyPerm8 b.perm vπ)) =
          sumList cert.blocks (fun b => evalBlockCore z8 gπ b (applyPerm8 b.perm id8)) := by
        apply sumList_congr; intro b hb
        exact evalBlockCore_pullback z0 adj b (hvalid.1 b hb) vπ
      have hcons_split : sumList cert.cons (fun c => evalConsSelected z0 adj c vπ) =
          sumList cert.cons (fun c => if isUnbranched c.name then evalConsCore z8 gπ c (applyPerm8 c.perm id8) else 0) +
          sumList cert.cons (fun c =>
            if (specMeta c.name).2.2.isSome &&
                branchMatchesGraph adj c.name (applyPerm8 c.perm vπ ⟨0, by decide⟩) (applyPerm8 c.perm vπ ⟨1, by decide⟩) then
              evalConsCore z8 gπ c (applyPerm8 c.perm id8)
            else 0) := by
        rw [← sumList_add]
        apply sumList_congr; intro c hc
        unfold evalConsSelected isUnbranched branchMatchesGraph
        dsimp only
        rw [evalConsCore_pullback z0 adj c (hvalid.2.1 c hc).1 vπ]
        cases (specMeta c.name).2.2 with
        | none =>
          change evalConsCore z8 gπ c (applyPerm8 c.perm id8) = evalConsCore z8 gπ c (applyPerm8 c.perm id8) + 0
          rw [Int.add_zero]
        | some b =>
          change (if chooseC n adj (applyPerm8 c.perm vπ ⟨0, by decide⟩) (applyPerm8 c.perm vπ ⟨1, by decide⟩) == b then
              evalConsCore z8 gπ c (applyPerm8 c.perm id8) else 0) =
            0 + (if chooseC n adj (applyPerm8 c.perm vπ ⟨0, by decide⟩) (applyPerm8 c.perm vπ ⟨1, by decide⟩) == b then
              evalConsCore z8 gπ c (applyPerm8 c.perm id8) else 0)
          rw [Int.zero_add]
      have hlocs_split : sumList cert.locs (fun l => evalLocSelected z0 adj l vπ) =
          sumList cert.locs (fun l => if isUnbranched l.name then evalLocCore z8 gπ l (applyPerm8 l.perm id8) else 0) +
          sumList cert.locs (fun l =>
            if (specMeta l.name).2.2.isSome &&
                branchMatchesGraph adj l.name (applyPerm8 l.perm vπ ⟨0, by decide⟩) (applyPerm8 l.perm vπ ⟨1, by decide⟩) then
              evalLocCore z8 gπ l (applyPerm8 l.perm id8)
            else 0) := by
        rw [← sumList_add]
        apply sumList_congr; intro l hl
        unfold evalLocSelected isUnbranched branchMatchesGraph
        dsimp only
        rw [evalLocCore_pullback z0 adj l (hvalid.2.2 l hl).1 vπ]
        cases (specMeta l.name).2.2 with
        | none =>
          change evalLocCore z8 gπ l (applyPerm8 l.perm id8) = evalLocCore z8 gπ l (applyPerm8 l.perm id8) + 0
          rw [Int.add_zero]
        | some b =>
          change (if chooseC n adj (applyPerm8 l.perm vπ ⟨0, by decide⟩) (applyPerm8 l.perm vπ ⟨1, by decide⟩) == b then
              evalLocCore z8 gπ l (applyPerm8 l.perm id8) else 0) =
            0 + (if chooseC n adj (applyPerm8 l.perm vπ ⟨0, by decide⟩) (applyPerm8 l.perm vπ ⟨1, by decide⟩) == b then
              evalLocCore z8 gπ l (applyPerm8 l.perm id8) else 0)
          rw [Int.zero_add]
      unfold selectedTotal8 hostBase8
      dsimp only
      rw [hblk, hcons_split, hlocs_split, sumSelected_hostBuckets_eq hvalid vπ]
      dsimp only [z8, gπ, id8]
      omega
    have hmap_buckets : sumSelected (hostBuckets cert gπ colπ) =
        sumList allPairs8 (fun (a, b) =>
          if colπ a b then pairBucketC cert gπ a b else pairBucketN cert gπ a b) := by
      unfold hostBuckets
      induction allPairs8 with
      | nil => rfl
      | cons ab rest ih =>
        rcases ab with ⟨a, b⟩
        simp only [List.map_cons, sumSelected, bucketSelected, sumList, ih]
    have hreidx : sumList allPairs8 (fun (a, b) =>
        if colπ a b then pairBucketC cert gπ a b else pairBucketN cert gπ a b) =
        sumList allPairs8 (fun (i, j) =>
          if col i j then
            pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
          else
            pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)) := by
      let F : Fin 8 → Fin 8 → Int := fun a b =>
        if colπ a b then pairBucketC cert gπ a b else pairBucketN cert gπ a b
      have hF : ∀ a b, F a b = F b a := by
        intro a b
        dsimp only [F]
        have hcs : colπ a b = colπ b a := chooseC_symm n adj (vπ a) (vπ b)
        rw [hcs, pairBucketC_symm, pairBucketN_symm]
      rw [← sumList_allPairs8_perm (invPerm8 π) (isPerm8_invPerm8 hπ) F hF]
      apply sumList_congr; intro ij _
      rcases ij with ⟨i, j⟩
      dsimp only [F, colπ, vπ, col]
      simp only [invPerm8_right hπ i, invPerm8_right hπ j]
      rfl
    rw [hsplit, hmap_buckets, hreidx]
    rfl
  have hsum_eq : selectedTotal8S8 cert n hn adj v =
      hostBase8S8 cert g8 +
      sumList allPairs8 (fun (i, j) =>
        if col i j then pairBucketCS8 cert g8 i j else pairBucketNS8 cert g8 i j) := by
    have hdiff : selectedTotal8S8 cert n hn adj v -
        (hostBase8S8 cert g8 +
         sumList allPairs8 (fun (i, j) =>
           if col i j then pairBucketCS8 cert g8 i j else pairBucketNS8 cert g8 i j)) = 0 := by
      unfold selectedTotal8S8 hostBase8S8 pairBucketCS8 pairBucketNS8
      have hswap1 : sumList allPairs8 (fun (i, j) =>
          if col i j then
            sumS8 (fun π => pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))
          else
            sumS8 (fun π => pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))) =
          sumS8 (fun π => sumList allPairs8 (fun (i, j) =>
            if col i j then
              pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
            else
              pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))) := by
        rw [sumS8_swap_sumList]
        apply sumList_congr; intro ij _
        rcases ij with ⟨i, j⟩
        cases hcol : col i j <;> simp [hcol]
      rw [hswap1, ← sumS8_add]
      have hzero : sumS8 (fun π =>
          selectedTotal8 cert n hn adj (fun i => v (π i)) -
          (hostBase8 cert (relabel8 π g8) +
           sumList allPairs8 (fun (i, j) =>
             if col i j then
               pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
             else
               pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)))) = 0 := by
        have hle0 : ∀ π, IsPerm8 π →
            0 ≤ selectedTotal8 cert n hn adj (fun i => v (π i)) -
              (hostBase8 cert (relabel8 π g8) +
               sumList allPairs8 (fun (i, j) =>
                 if col i j then
                   pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
                 else
                   pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))) := by
          intro π hπ
          rw [hper_perm π hπ]
          omega
        have hge0 : ∀ π, IsPerm8 π →
            0 ≤ -(selectedTotal8 cert n hn adj (fun i => v (π i)) -
              (hostBase8 cert (relabel8 π g8) +
               sumList allPairs8 (fun (i, j) =>
                 if col i j then
                   pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
                 else
                   pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)))) := by
          intro π hπ
          rw [hper_perm π hπ]
          omega
        have ha := sumS8_nonneg_of_perm8 _ hle0
        have hb := sumS8_nonneg_of_perm8 _ hge0
        have hadd := sumS8_add
          (fun π => selectedTotal8 cert n hn adj (fun i => v (π i)) -
            (hostBase8 cert (relabel8 π g8) +
             sumList allPairs8 (fun (i, j) =>
               if col i j then
                 pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
               else
                 pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))))
          (fun π => -(selectedTotal8 cert n hn adj (fun i => v (π i)) -
            (hostBase8 cert (relabel8 π g8) +
             sumList allPairs8 (fun (i, j) =>
               if col i j then
                 pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
               else
                 pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)))))
        have hsum0 : sumS8 (fun π =>
            (selectedTotal8 cert n hn adj (fun i => v (π i)) -
              (hostBase8 cert (relabel8 π g8) +
               sumList allPairs8 (fun (i, j) =>
                 if col i j then
                   pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
                 else
                   pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)))) +
            -(selectedTotal8 cert n hn adj (fun i => v (π i)) -
              (hostBase8 cert (relabel8 π g8) +
               sumList allPairs8 (fun (i, j) =>
                 if col i j then
                   pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
                 else
                   pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))))) = 0 := by
          have hfn : (fun π =>
            (selectedTotal8 cert n hn adj (fun i => v (π i)) -
              (hostBase8 cert (relabel8 π g8) +
               sumList allPairs8 (fun (i, j) =>
                 if col i j then
                   pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
                 else
                   pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)))) +
            -(selectedTotal8 cert n hn adj (fun i => v (π i)) -
              (hostBase8 cert (relabel8 π g8) +
               sumList allPairs8 (fun (i, j) =>
                 if col i j then
                   pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)
                 else
                   pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j))))) = (fun _ : Fin 8 → Fin 8 => (0 : Int)) := by
            funext π; omega
          rw [hfn]
          have haux0 : ∀ (m : Nat) (rem : List (Fin 8)) (π0 : Fin 8 → Fin 8),
              sumS8Aux m rem π0 (fun _ => (0 : Int)) = 0 := by
            intro m
            induction m with
            | zero => intro _ _; rfl
            | succ k ih =>
              intro rem π0
              simp only [sumS8Aux]
              rw [sumList_congr (fun y _ => ih (rem.erase y) _), sumList_zero]
          exact haux0 8 (List.finRange 8) (fun i => i)
        rw [hsum0] at hadd
        omega
      -- Relate hzero to the difference
      have hlin : ∀ (f1 f2 : (Fin 8 → Fin 8) → Int),
          sumS8 f1 - sumS8 f2 = sumS8 (fun π => f1 π - f2 π) := by
        intro f1 f2
        have h := sumS8_add (fun π => f1 π - f2 π) f2
        have heq : (fun π => (f1 π - f2 π) + f2 π) = f1 := by funext π; omega
        rw [heq] at h
        omega
      rw [hlin]
      exact hzero
    omega
  rw [hsum_eq, ← sumSelected_hostBucketsS8_map]
  unfold hostTotal8S8
  rw [sumBucketMax_hostBucketsS8_indep cert g8 (fun _ _ => false) col]
  exact coherent_pair_bucket_max_dominance (hostBase8S8 cert g8) (hostBucketsS8 cert g8 col)

theorem hostTotal8S8_iso_invariant (cert : CertData8) (σ : Fin 8 → Fin 8) (hσ : IsPerm8 σ)
    (g8 h8 : Fin 8 → Fin 8 → Bool) (hiso : ∀ a b : Fin 8, g8 a b = h8 (σ a) (σ b)) :
    hostTotal8S8 cert g8 = hostTotal8S8 cert h8 := by
  have hg_eq : g8 = relabel8 σ h8 := by
    funext a b; exact hiso a b
  have hrel : ∀ π : Fin 8 → Fin 8, relabel8 π g8 = relabel8 (fun i => σ (π i)) h8 := by
    intro π; funext a b; exact hiso (π a) (π b)
  have hbase : hostBase8S8 cert g8 = hostBase8S8 cert h8 := by
    unfold hostBase8S8
    have h1 : (fun π => hostBase8 cert (relabel8 π g8)) =
        (fun π => hostBase8 cert (relabel8 (fun i => σ (π i)) h8)) := by
      funext π; rw [hrel π]
    rw [h1]
    exact sumS8_left_comp_perm σ hσ (fun π => hostBase8 cert (relabel8 π h8))
  have hC : ∀ i j : Fin 8, pairBucketCS8 cert g8 i j = pairBucketCS8 cert h8 (σ i) (σ j) := by
    intro i j
    unfold pairBucketCS8
    have hzero : sumS8 (fun π =>
        pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j) -
        pairBucketC cert (relabel8 (fun x => σ (π x)) h8)
          (invPerm8 (fun x => σ (π x)) (σ i)) (invPerm8 (fun x => σ (π x)) (σ j))) = 0 := by
      have haux : ∀ (f : (Fin 8 → Fin 8) → Int), (∀ π, IsPerm8 π → f π = 0) → sumS8 f = 0 := by
        intro f hf
        have h1 := sumS8_nonneg_of_perm8 f (fun π hπ => by rw [hf π hπ]; exact Int.le_refl 0)
        have h2 := sumS8_nonneg_of_perm8 (fun π => -f π) (fun π hπ => by rw [hf π hπ]; exact Int.le_refl 0)
        have hadd := sumS8_add f (fun π => -f π)
        have hsum0 : sumS8 (fun π => f π + -f π) = 0 := by
          have hfn : (fun π => f π + -f π) = (fun _ => (0 : Int)) := by funext π; omega
          rw [hfn]
          have haux0 : ∀ (m : Nat) (rem : List (Fin 8)) (π0 : Fin 8 → Fin 8),
              sumS8Aux m rem π0 (fun _ => (0 : Int)) = 0 := by
            intro m; induction m with
            | zero => intro _ _; rfl
            | succ k ih => intro rem π0; simp only [sumS8Aux]; rw [sumList_congr (fun y _ => ih (rem.erase y) _), sumList_zero]
          exact haux0 8 (List.finRange 8) (fun i => i)
        rw [hsum0] at hadd
        omega
      apply haux
      intro π hπ
      rw [hrel π, invPerm8_comp_left hσ hπ i, invPerm8_comp_left hσ hπ j]
      omega
    have hlin : ∀ (f1 f2 : (Fin 8 → Fin 8) → Int),
        sumS8 f1 - sumS8 f2 = sumS8 (fun π => f1 π - f2 π) := by
      intro f1 f2
      have h := sumS8_add (fun π => f1 π - f2 π) f2
      have heq : (fun π => (f1 π - f2 π) + f2 π) = f1 := by funext π; omega
      rw [heq] at h
      omega
    have hcomp := sumS8_left_comp_perm σ hσ
      (fun π => pairBucketC cert (relabel8 π h8) (invPerm8 π (σ i)) (invPerm8 π (σ j)))
    have hdiff : sumS8 (fun π => pairBucketC cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)) -
        sumS8 (fun π => pairBucketC cert (relabel8 (fun x => σ (π x)) h8)
          (invPerm8 (fun x => σ (π x)) (σ i)) (invPerm8 (fun x => σ (π x)) (σ j))) = 0 := by
      rw [hlin]
      exact hzero
    rw [hcomp] at hdiff
    omega
  have hN : ∀ i j : Fin 8, pairBucketNS8 cert g8 i j = pairBucketNS8 cert h8 (σ i) (σ j) := by
    intro i j
    unfold pairBucketNS8
    have hzero : sumS8 (fun π =>
        pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j) -
        pairBucketN cert (relabel8 (fun x => σ (π x)) h8)
          (invPerm8 (fun x => σ (π x)) (σ i)) (invPerm8 (fun x => σ (π x)) (σ j))) = 0 := by
      have haux : ∀ (f : (Fin 8 → Fin 8) → Int), (∀ π, IsPerm8 π → f π = 0) → sumS8 f = 0 := by
        intro f hf
        have h1 := sumS8_nonneg_of_perm8 f (fun π hπ => by rw [hf π hπ]; exact Int.le_refl 0)
        have h2 := sumS8_nonneg_of_perm8 (fun π => -f π) (fun π hπ => by rw [hf π hπ]; exact Int.le_refl 0)
        have hadd := sumS8_add f (fun π => -f π)
        have hsum0 : sumS8 (fun π => f π + -f π) = 0 := by
          have hfn : (fun π => f π + -f π) = (fun _ => (0 : Int)) := by funext π; omega
          rw [hfn]
          have haux0 : ∀ (m : Nat) (rem : List (Fin 8)) (π0 : Fin 8 → Fin 8),
              sumS8Aux m rem π0 (fun _ => (0 : Int)) = 0 := by
            intro m; induction m with
            | zero => intro _ _; rfl
            | succ k ih => intro rem π0; simp only [sumS8Aux]; rw [sumList_congr (fun y _ => ih (rem.erase y) _), sumList_zero]
          exact haux0 8 (List.finRange 8) (fun i => i)
        rw [hsum0] at hadd
        omega
      apply haux
      intro π hπ
      rw [hrel π, invPerm8_comp_left hσ hπ i, invPerm8_comp_left hσ hπ j]
      omega
    have hlin : ∀ (f1 f2 : (Fin 8 → Fin 8) → Int),
        sumS8 f1 - sumS8 f2 = sumS8 (fun π => f1 π - f2 π) := by
      intro f1 f2
      have h := sumS8_add (fun π => f1 π - f2 π) f2
      have heq : (fun π => (f1 π - f2 π) + f2 π) = f1 := by funext π; omega
      rw [heq] at h
      omega
    have hcomp := sumS8_left_comp_perm σ hσ
      (fun π => pairBucketN cert (relabel8 π h8) (invPerm8 π (σ i)) (invPerm8 π (σ j)))
    have hdiff : sumS8 (fun π => pairBucketN cert (relabel8 π g8) (invPerm8 π i) (invPerm8 π j)) -
        sumS8 (fun π => pairBucketN cert (relabel8 (fun x => σ (π x)) h8)
          (invPerm8 (fun x => σ (π x)) (σ i)) (invPerm8 (fun x => σ (π x)) (σ j))) = 0 := by
      rw [hlin]
      exact hzero
    rw [hcomp] at hdiff
    omega
  have hmax_map : ∀ (xs : List (Fin 8 × Fin 8)) (f : Fin 8 → Fin 8 → Int),
      sumBucketMax (xs.map fun (i, j) => ⟨pairBucketCS8 cert h8 i j, pairBucketNS8 cert h8 i j, false⟩) =
        sumList xs (fun (i, j) => intMax (pairBucketCS8 cert h8 i j) (pairBucketNS8 cert h8 i j)) := by
    intro xs _
    induction xs with
    | nil => rfl
    | cons ij rest ih =>
      rcases ij with ⟨i, j⟩
      simp only [List.map_cons, sumBucketMax, bucketMax, sumList, ih]
  have hmax_g : sumBucketMax (hostBucketsS8 cert g8 (fun _ _ => false)) =
      sumList allPairs8 (fun (i, j) =>
        intMax (pairBucketCS8 cert h8 (σ i) (σ j)) (pairBucketNS8 cert h8 (σ i) (σ j))) := by
    unfold hostBucketsS8
    induction allPairs8 with
    | nil => rfl
    | cons ij rest ih =>
      rcases ij with ⟨i, j⟩
      simp only [List.map_cons, sumBucketMax, bucketMax, sumList, hC i j, hN i j, ih]
  have hmax_h : sumBucketMax (hostBucketsS8 cert h8 (fun _ _ => false)) =
      sumList allPairs8 (fun (i, j) =>
        intMax (pairBucketCS8 cert h8 i j) (pairBucketNS8 cert h8 i j)) := by
    unfold hostBucketsS8
    exact hmax_map allPairs8 (fun _ _ => 0)
  have hmax_eq : sumBucketMax (hostBucketsS8 cert g8 (fun _ _ => false)) =
      sumBucketMax (hostBucketsS8 cert h8 (fun _ _ => false)) := by
    rw [hmax_g, hmax_h]
    exact sumList_allPairs8_perm σ hσ
      (fun x y => intMax (pairBucketCS8 cert h8 x y) (pairBucketNS8 cert h8 x y))
      (fun x y => by rw [pairBucketCS8_symm, pairBucketNS8_symm])
  unfold hostTotal8S8
  rw [hbase, hmax_eq]

theorem with_replacement_contradiction_S8 {cert : CertData8} (hvalid : CertDataValid cert)
    (n : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_irrefl : IsIrrefl n adj) (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj)
    (hsub : ∀ v : Fin n, 2 * deg n adj v < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000)
    (hcert_neg : ∀ g8 : Fin 8 → Fin 8 → Bool,
      IsIrrefl 8 g8 → IsSymm 8 g8 → IsTriFree 8 g8 → hostTotal8S8 cert g8 < 0) :
    False := by
  have hge : 0 ≤ sumTuples8 n hn (selectedTotal8S8 cert n hn adj) :=
    selectedTotal8S8_sum_nonneg hvalid n hn adj h_symm h_tf hsub hnolow
  have hle : sumTuples8 n hn (selectedTotal8S8 cert n hn adj) ≤
      sumTuples8 n hn (fun v => hostTotal8S8 cert (graph8Of adj v)) :=
    sumTuples8_le n hn _ _ (fun v => selectedTotal8S8_le_hostTotal8S8 hvalid n hn adj v)
  have hlt : sumTuples8 n hn (fun v => hostTotal8S8 cert (graph8Of adj v)) < 0 :=
    sumTuples8_neg_of_all_neg n hn _ (fun v =>
      hcert_neg (graph8Of adj v) (graph8Of_irrefl h_irrefl v) (graph8Of_symm h_symm v) (graph8Of_triFree h_tf v))
  omega

end Erdos128

end
