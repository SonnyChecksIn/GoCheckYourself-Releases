/-
  EnsFoundationsF2Certified.lean
  Standalone zero-Mathlib Lean 4.34.1 algebraic proof-complexity core for
  gcy-p72-ens-foundations-f2-v1 (Tier-1 #4, COMP-1A):
  Degree-Five Floor (Theorem A), Two-Bit Preservation (Theorem C2),
  Product Survival & Inert Packages (Theorem P / Corollary P2),
  Column Theorem at Every Budget D (Theorem I / I_D, Lemma I.2_D, Prop I.5),
  Completion Floor & Mixed Substitution (Theorem G, Lemmas G2-G5, Prop G6),
  TableDesigns Sections & Retraction, Pair-Survival Counting Bounds,
  and Kernel-Checked Witness Certificates (SmallData, TwoBit.Three, H_4, H_5).

  Axiom profile (verified live at trustLevel = 0 via lean/CheckReplay.lean):
  Zero `Classical.choice`; 11 targets `[propext, Quot.sound]` (0 targets `[]`, 0 targets `[propext]`, 1 targets `[Quot.sound]`).
  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero Mathlib imports.

  Author: Sonny (CC-BY-4.0).
-/

namespace EnsFoundationsF2Certified

/-! ## Section 1: Bitmask Monomials and Canonical Boolean Polynomial Ring `BPoly` -/

def subMask (a b : Nat) : Bool := (a &&& b) == a
def disjMask (a b : Nat) : Bool := (a &&& b) == 0
def maskDiff (a b : Nat) : Nat := a ^^^ (a &&& b)

theorem testBit_one_shiftLeft (v i : Nat) : (1 <<< v).testBit i = decide (v = i) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem testBit_one_shiftLeft_eq_true {v i : Nat} (h : (1 <<< v).testBit i = true) : v = i := by
  rw [testBit_one_shiftLeft, decide_eq_true_eq] at h
  exact h

theorem beq_nat_comm (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem nat_beq_self (a : Nat) : (a == a) = true := beq_iff_eq.mpr rfl

theorem my_nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.range_succ, List.nodup_append]
    exact ⟨ih, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb => by
      have ha' := List.mem_range.mp ha
      have hb' : b = k := List.mem_singleton.mp hb
      omega⟩

theorem my_all_eq_false {α : Type} {l : List α} {p : α → Bool} :
    l.all p = false ↔ ∃ a ∈ l, p a = false := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_false_iff, List.mem_cons]
    constructor
    · rintro (ha | ht)
      · exact ⟨a, Or.inl rfl, ha⟩
      · obtain ⟨b, hb, hbp⟩ := ih.mp ht
        exact ⟨b, Or.inr hb, hbp⟩
    · rintro ⟨b, rfl | hb, hbp⟩
      · exact Or.inl hbp
      · exact Or.inr (ih.mpr ⟨b, hb, hbp⟩)

theorem my_testBit_two_pow_sub_one (n i : Nat) : (2 ^ n - 1).testBit i = decide (i < n) := by
  induction n generalizing i with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have heq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    rw [heq]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have hm : (2 * (2 ^ k - 1) + 1) % 2 = 1 := by omega
      simp [hm]
    | succ j =>
      rw [Nat.testBit_succ]
      have hd : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hd, ih j]
      by_cases hjk : j < k
      · have h1 : j + 1 < k + 1 := by omega
        simp [hjk, h1]
      · have h1 : ¬ (j + 1 < k + 1) := by omega
        simp [hjk, h1]

theorem shiftLeft_succ_eq (M k : Nat) :
    M <<< k = (if M % 2 = 1 then (1 <<< k) else 0) ||| ((M / 2) <<< (k + 1)) := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hmod : M % 2 = 1
  · simp only [hmod, ↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft]
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hik : k ≤ i
    · cases hj : i - k with
      | zero =>
        have hki : k = i := by omega
        subst hki
        have hnge : ¬ (k + 1 ≤ k) := by omega
        simp [hnge, Nat.testBit_zero, hmod]
      | succ r =>
        have hne : k ≠ i := by omega
        have hge : k + 1 ≤ i := by omega
        have hsub : i - (k + 1) = r := by omega
        simp [hne, hge, hik, hsub, Nat.testBit_div_two]
    · have hne : k ≠ i := by omega
      have hnge : ¬ (k + 1 ≤ i) := by omega
      simp [hne, hik, hnge]
  · have hmod0 : M % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte, Nat.zero_or]
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hik : k ≤ i
    · cases hj : i - k with
      | zero =>
        have hki : k = i := by omega
        subst hki
        have hnge : ¬ (k + 1 ≤ k) := by omega
        simp [hnge, Nat.testBit_zero, hmod0]
      | succ r =>
        have hge : k + 1 ≤ i := by omega
        have hsub : i - (k + 1) = r := by omega
        simp [hge, hik, hsub, Nat.testBit_div_two]
    · have hnge : ¬ (k + 1 ≤ i) := by omega
      simp [hik, hnge]

def monoDeg : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + monoDeg ((n + 1) / 2)

theorem monoDeg_zero : monoDeg 0 = 0 := by rw [monoDeg]

theorem monoDeg_succ_eq (n : Nat) : monoDeg (n + 1) = (n + 1) % 2 + monoDeg ((n + 1) / 2) := by
  rw [monoDeg]

theorem monoDeg_eq (n : Nat) : monoDeg n = n % 2 + monoDeg (n / 2) := by
  cases n with
  | zero => rw [monoDeg_zero]
  | succ k => exact monoDeg_succ_eq k

theorem monoDeg_bit_shift (v : Nat) : monoDeg (1 <<< v) = 1 := by
  induction v with
  | zero =>
    have h : (1 <<< 0 : Nat) = 1 := rfl
    rw [h, monoDeg_succ_eq 0, monoDeg_zero]
  | succ k ih =>
    have h1 : 1 <<< (k + 1) = (1 <<< k) * 2 := by
      simp only [Nat.shiftLeft_eq, Nat.pow_succ, Nat.one_mul]
    rw [h1, monoDeg_eq]
    have hm : ((1 <<< k) * 2) % 2 = 0 := by omega
    have hd : ((1 <<< k) * 2) / 2 = 1 <<< k := by omega
    rw [hm, hd, Nat.zero_add, ih]

theorem monoDeg_pos_of_ne_zero {n : Nat} (hn : n ≠ 0) : 0 < monoDeg n := by
  induction n using Nat.strongRecOn with
  | _ m ih =>
    cases m with
    | zero => exact absurd rfl hn
    | succ k =>
      rw [monoDeg_succ_eq]
      by_cases hmod : (k + 1) % 2 = 0
      · have hpos : (k + 1) / 2 ≠ 0 := by omega
        have hlt : (k + 1) / 2 < k + 1 := by omega
        have := ih ((k + 1) / 2) hlt hpos
        omega
      · omega

theorem monoDeg_lor_add_land (a b : Nat) : monoDeg (a ||| b) + monoDeg (a &&& b) = monoDeg a + monoDeg b := by
  induction hn : a + b using Nat.strongRecOn generalizing a b with
  | _ n ih =>
    cases a with
    | zero => simp [monoDeg_zero]
    | succ a' =>
      cases b with
      | zero => simp [monoDeg_zero]
      | succ b' =>
        let A := a' + 1
        let B := b' + 1
        change monoDeg (A ||| B) + monoDeg (A &&& B) = monoDeg A + monoDeg B
        have hlt : A / 2 + B / 2 < n := by omega
        have hrec := ih (A / 2 + B / 2) hlt (A / 2) (B / 2) rfl
        have hlor_div : (A ||| B) / 2 = A / 2 ||| B / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          simp [Nat.testBit_div_two, Nat.testBit_or]
        have hland_div : (A &&& B) / 2 = A / 2 &&& B / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          simp [Nat.testBit_div_two, Nat.testBit_and]
        have hlor_mod : (A ||| B) % 2 = if A % 2 = 1 ∨ B % 2 = 1 then 1 else 0 := by
          have h0 : (A ||| B).testBit 0 = (A.testBit 0 || B.testBit 0) := Nat.testBit_or A B 0
          simp only [Nat.testBit_zero] at h0
          have ha : A % 2 = 0 ∨ A % 2 = 1 := by omega
          have hb : B % 2 = 0 ∨ B % 2 = 1 := by omega
          have hlab : (A ||| B) % 2 = 0 ∨ (A ||| B) % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hlab with hlab | hlab <;>
            simp_all
        have hland_mod : (A &&& B) % 2 = if A % 2 = 1 ∧ B % 2 = 1 then 1 else 0 := by
          have h0 : (A &&& B).testBit 0 = (A.testBit 0 && B.testBit 0) := Nat.testBit_and A B 0
          simp only [Nat.testBit_zero] at h0
          have ha : A % 2 = 0 ∨ A % 2 = 1 := by omega
          have hb : B % 2 = 0 ∨ B % 2 = 1 := by omega
          have hlab : (A &&& B) % 2 = 0 ∨ (A &&& B) % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hlab with hlab | hlab <;>
            simp_all
        rw [monoDeg_eq (A ||| B), monoDeg_eq (A &&& B), monoDeg_eq A, monoDeg_eq B,
            hlor_div, hland_div, hlor_mod, hland_mod]
        have ha : A % 2 = 0 ∨ A % 2 = 1 := by omega
        have hb : B % 2 = 0 ∨ B % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp only [ha, hb, Nat.zero_ne_one, or_false, or_true, and_false, and_true, ↓reduceIte] <;> omega

theorem monoDeg_lor_le (a b : Nat) : monoDeg (a ||| b) ≤ monoDeg a + monoDeg b := by
  have h := monoDeg_lor_add_land a b; omega

theorem monoDeg_lor_of_disj {a b : Nat} (h : a &&& b = 0) : monoDeg (a ||| b) = monoDeg a + monoDeg b := by
  have hd := monoDeg_lor_add_land a b
  rw [h, monoDeg_zero, Nat.add_zero] at hd
  exact hd

theorem land_lor_maskDiff (m U : Nat) : (m &&& U) ||| maskDiff m U = m := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [maskDiff, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit i <;> cases U.testBit i <;> rfl

theorem land_disj_maskDiff (m U : Nat) : (m &&& U) &&& maskDiff m U = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  cases m.testBit i <;> cases U.testBit i <;> rfl

theorem monoDeg_split (m U : Nat) : monoDeg (m &&& U) + monoDeg (maskDiff m U) = monoDeg m := by
  rw [← monoDeg_lor_of_disj (land_disj_maskDiff m U), land_lor_maskDiff]

theorem subMask_iff_land (a b : Nat) : subMask a b = true ↔ a &&& b = a := by
  simp [subMask]

theorem subMask_iff_testBit (a b : Nat) :
    subMask a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  rw [subMask_iff_land]
  constructor
  · intro h i hi
    have hb := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_and, hi, Bool.true_and] at hb
    exact hb
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · rfl
    · simp [h i ha]

theorem disjMask_iff_land (a b : Nat) : disjMask a b = true ↔ a &&& b = 0 := by
  simp [disjMask]

theorem disjMask_iff_testBit (a b : Nat) :
    disjMask a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = false := by
  rw [disjMask_iff_land]
  constructor
  · intro h i hi
    have hb := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at hb
    exact hb
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit i
    · rfl
    · simp [h i ha]

theorem subMask_le_nat {a b : Nat} (h : subMask a b = true) : a ≤ b := by
  rw [subMask_iff_land] at h
  have h1 : a &&& b ≤ b := Nat.and_le_right
  omega

theorem monoDeg_le_of_subMask {a b : Nat} (h : subMask a b = true) : monoDeg a ≤ monoDeg b := by
  rw [subMask_iff_land] at h
  have hs := monoDeg_split b a
  rw [Nat.and_comm, h] at hs
  omega

theorem subMask_refl (a : Nat) : subMask a a = true := by
  rw [subMask_iff_testBit]; intro _ h; exact h

theorem subMask_zero (a : Nat) : subMask 0 a = true := by
  rw [subMask_iff_land]; simp

theorem subMask_trans {a b c : Nat} (h1 : subMask a b = true) (h2 : subMask b c = true) :
    subMask a c = true := by
  rw [subMask_iff_testBit] at h1 h2 ⊢
  intro i hi; exact h2 i (h1 i hi)

theorem subMask_lor {a b c : Nat} (ha : subMask a c = true) (hb : subMask b c = true) :
    subMask (a ||| b) c = true := by
  rw [subMask_iff_testBit] at ha hb ⊢
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h | h
  · exact ha i h
  · exact hb i h

theorem subMask_lor_left (a b : Nat) : subMask a (a ||| b) = true := by
  rw [subMask_iff_testBit]; intro i hi; rw [Nat.testBit_or, hi]; rfl

theorem subMask_lor_right (a b : Nat) : subMask b (a ||| b) = true := by
  rw [subMask_iff_testBit]; intro i hi; rw [Nat.testBit_or, hi, Bool.or_true]

theorem maskDiff_lor (a b U : Nat) : maskDiff (a ||| b) U = maskDiff a U ||| maskDiff b U := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [maskDiff, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> cases U.testBit i <;> rfl

theorem maskDiff_eq_zero_of_subMask {a U : Nat} (h : subMask a U = true) : maskDiff a U = 0 := by
  rw [subMask_iff_land] at h
  simp [maskDiff, h]

theorem maskDiff_eq_self_of_disj {a U : Nat} (h : disjMask a U = true) : maskDiff a U = a := by
  rw [disjMask_iff_land] at h
  simp [maskDiff, h]

theorem land_eq_zero_of_sub_disj {a U S : Nat} (ha : subMask a U = true) (hd : disjMask U S = true) :
    a &&& S = 0 := by
  rw [subMask_iff_testBit] at ha
  rw [disjMask_iff_testBit] at hd
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases h : a.testBit i
  · rfl
  · simp [hd i (ha i h)]

def xorList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorList bs)

theorem xorList_append (xs ys : List Bool) : xorList (xs ++ ys) = xor (xorList xs) (xorList ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons a t ih =>
    simp only [List.cons_append, xorList, ih]
    cases a <;> cases xorList t <;> cases xorList ys <;> rfl

theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem xor_self_b (a : Bool) : xor a a = false := by cases a <;> rfl

theorem xorList_map_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorList (l.map fun x => xor (f x) (g x)) = xor (xorList (l.map f)) (xorList (l.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, xorList, ih]
    cases f a <;> cases g a <;> cases xorList (t.map f) <;> cases xorList (t.map g) <;> rfl

theorem xorList_map_false {α : Type} (l : List α) : xorList (l.map fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [xorList, ih]

theorem xorList_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    xorList (xs.map fun a => xorList (ys.map fun b => f a b)) =
    xorList (ys.map fun b => xorList (xs.map fun a => f a b)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, xorList]
    symm
    exact xorList_map_false ys
  | cons a t ih =>
    simp only [List.map_cons, xorList, ih]
    rw [xorList_map_xor]

theorem xorList_map_and_left {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    xorList (l.map fun x => c && f x) = (c && xorList (l.map f)) := by
  cases c with
  | false => simp [xorList_map_false]
  | true => simp

/-! ### Canonical strictly-increasing lists of monomial bitmasks (`BPoly`) -/

def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSorted (b :: rest)

theorem isSorted_tail {a : Nat} {t : List Nat} (h : isSorted (a :: t) = true) : isSorted t = true := by
  cases t with
  | nil => rfl
  | cons b rest =>
    simp only [isSorted, Bool.and_eq_true] at h
    exact h.2

theorem isSorted_lt_all {a : Nat} {t : List Nat} (h : isSorted (a :: t) = true) :
    ∀ x ∈ t, a < x := by
  induction t generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact Nat.lt_trans h.1 (ih h.2 x hmem)

theorem isSorted_cons_of_lt_all {a : Nat} {t : List Nat} (ht : isSorted t = true)
    (hlt : ∀ x ∈ t, a < x) : isSorted (a :: t) = true := by
  cases t with
  | nil => rfl
  | cons b rest =>
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlt b (List.mem_cons_self ..), ht⟩

theorem contains_eq_true_iff (l : List Nat) (m : Nat) : l.contains m = true ↔ m ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

theorem sorted_not_mem_of_lt {a : Nat} {t : List Nat} (h : isSorted (a :: t) = true) : a ∉ t := by
  intro hm
  exact Nat.lt_irrefl a (isSorted_lt_all h a hm)

theorem sorted_list_ext {xs ys : List Nat} (hx : isSorted xs = true) (hy : isSorted ys = true)
    (heq : ∀ m, xs.contains m = ys.contains m) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b yt =>
      have h := heq b
      simp at h
  | cons a xt ih =>
    cases ys with
    | nil =>
      have h := heq a
      simp at h
    | cons b yt =>
      have ha_mem : a ∈ b :: yt := by
        rw [← contains_eq_true_iff, ← heq a, contains_eq_true_iff]; exact List.mem_cons_self ..
      have hb_mem : b ∈ a :: xt := by
        rw [← contains_eq_true_iff, heq b, contains_eq_true_iff]; exact List.mem_cons_self ..
      have hab : a = b := by
        cases ha_mem with
        | head => rfl
        | tail _ h1 =>
          have hba : b < a := isSorted_lt_all hy a h1
          cases hb_mem with
          | head => exact absurd rfl (Nat.ne_of_lt hba)
          | tail _ h2 =>
            have hab' : a < b := isSorted_lt_all hx b h2
            omega
      subst hab
      congr 1
      apply ih (isSorted_tail hx) (isSorted_tail hy)
      intro m
      by_cases hm : m = a
      · rw [hm]
        have h1 : xt.contains a = false := by
          cases hc : xt.contains a
          · rfl
          · rw [contains_eq_true_iff] at hc; exact absurd hc (sorted_not_mem_of_lt hx)
        have h2 : yt.contains a = false := by
          cases hc : yt.contains a
          · rfl
          · rw [contains_eq_true_iff] at hc; exact absurd hc (sorted_not_mem_of_lt hy)
        rw [h1, h2]
      · have h := heq m
        rw [List.contains_cons, List.contains_cons, beq_eq_false_iff_ne.mpr hm,
            Bool.false_or, Bool.false_or] at h
        exact h

def bitCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (if m.testBit k then 1 else 0) + bitCount k m

theorem bitCount_eq_monoDeg (k m : Nat) (h : m < 2 ^ k) : bitCount k m = monoDeg m := by
  induction k generalizing m with
  | zero =>
    have hm : m = 0 := by simp at h; omega
    subst hm; simp [bitCount, monoDeg_zero]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hdiv : m / 2 < 2 ^ k := by omega
    have hstep : ∀ (j n : Nat), bitCount (j + 1) n = (n % 2) + bitCount j (n / 2) := by
      intro j
      induction j with
      | zero =>
        intro n
        simp only [bitCount, Nat.add_zero, Nat.testBit_zero]
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hmod with hm | hm <;> simp [hm]
      | succ j' ihj =>
        intro n
        rw [bitCount, ihj n, bitCount, Nat.testBit_succ]
        omega
    rw [hstep k m, ih (m / 2) hdiv, ← monoDeg_eq m]

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if y < x then y :: insertSorted x ys
    else ys

theorem insertSorted_mem_subset (x : Nat) (ys : List Nat) :
    ∀ w ∈ insertSorted x ys, w = x ∨ w ∈ ys := by
  induction ys with
  | nil =>
    intro w hw; simp only [insertSorted, List.mem_singleton] at hw; exact Or.inl hw
  | cons y ys ih =>
    unfold insertSorted
    split
    · intro w hw
      cases hw with
      | head => exact Or.inl rfl
      | tail _ h => exact Or.inr h
    · split
      · intro w hw
        cases hw with
        | head => exact Or.inr (List.mem_cons_self ..)
        | tail _ h =>
          rcases ih w h with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro w hw; exact Or.inr (List.mem_cons_of_mem _ hw)

theorem insertSorted_sorted (x : Nat) {ys : List Nat} (hy : isSorted ys = true) :
    isSorted (insertSorted x ys) = true := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSorted
    split
    · rename_i hlt
      apply isSorted_cons_of_lt_all hy
      intro w hw
      cases hw with
      | head => exact hlt
      | tail _ h => exact Nat.lt_trans hlt (isSorted_lt_all hy w h)
    · split
      · rename_i _ hlt
        apply isSorted_cons_of_lt_all (ih (isSorted_tail hy))
        intro w hw
        rcases insertSorted_mem_subset x ys w hw with rfl | h
        · exact hlt
        · exact isSorted_lt_all hy w h
      · exact isSorted_tail hy

theorem xorList_insertSorted (f : Nat → Bool) (x : Nat) (ys : List Nat) :
    xorList ((insertSorted x ys).map f) = xor (f x) (xorList (ys.map f)) := by
  induction ys with
  | nil => simp [insertSorted, xorList]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp only [List.map_cons, xorList]
    · split
      · simp only [List.map_cons, xorList, ih]
        cases f x <;> cases f y <;> cases xorList (ys.map f) <;> rfl
      · rename_i h1 h2
        have hxy : x = y := by omega
        subst hxy
        simp only [List.map_cons, xorList]
        cases f x <;> cases xorList (ys.map f) <;> rfl

def addTerms : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => addTerms xs (insertSorted x ys)

theorem addTerms_mem_subset (xs ys : List Nat) :
    ∀ w ∈ addTerms xs ys, w ∈ xs ∨ w ∈ ys := by
  induction xs generalizing ys with
  | nil => intro w hw; exact Or.inr hw
  | cons x xs ih =>
    intro w hw
    rcases ih (insertSorted x ys) w hw with h1 | h2
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · rcases insertSorted_mem_subset x ys w h2 with rfl | h3
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr h3

theorem addTerms_sorted {xs ys : List Nat} (_hx : isSorted xs = true) (hy : isSorted ys = true) :
    isSorted (addTerms xs ys) = true := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih => exact ih (isSorted_tail _hx) (insertSorted_sorted x hy)

theorem xorList_addTerms (f : Nat → Bool) (xs ys : List Nat) :
    xorList ((addTerms xs ys).map f) = xor (xorList (xs.map f)) (xorList (ys.map f)) := by
  induction xs generalizing ys with
  | nil => simp [addTerms, xorList]
  | cons x xs ih =>
    simp only [addTerms, List.map_cons, xorList, ih, xorList_insertSorted]
    cases f x <;> cases xorList (xs.map f) <;> cases xorList (ys.map f) <;> rfl

theorem sorted_xorList_beq (xs : List Nat) (hx : isSorted xs = true) (m : Nat) :
    xorList (xs.map fun a => a == m) = xs.contains m := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, xorList, List.contains_cons, ih (isSorted_tail hx)]
    by_cases h : a = m
    · subst h
      have hnt : t.contains a = false := by
        cases hc : t.contains a
        · rfl
        · rw [contains_eq_true_iff] at hc; exact absurd hc (sorted_not_mem_of_lt hx)
      rw [nat_beq_self, hnt]; rfl
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h), Bool.false_xor, Bool.false_or]

structure BPoly where
  terms : List Nat
  sorted : isSorted terms = true
  deriving DecidableEq

namespace BPoly

def has (p : BPoly) (m : Nat) : Bool := p.terms.contains m

theorem has_iff_mem (p : BPoly) (m : Nat) : p.has m = true ↔ m ∈ p.terms :=
  contains_eq_true_iff p.terms m

theorem ext {p q : BPoly} (h : ∀ m, p.has m = q.has m) : p = q := by
  cases p; cases q
  have hl := sorted_list_ext ‹_› ‹_› h
  subst hl
  rfl

def zero : BPoly := ⟨[], rfl⟩
def X (m : Nat) : BPoly := ⟨[m], rfl⟩
def one : BPoly := X 0
def Xv (v : Nat) : BPoly := X (1 <<< v)

def add (p q : BPoly) : BPoly := ⟨addTerms p.terms q.terms, addTerms_sorted p.sorted q.sorted⟩

theorem has_zero (m : Nat) : zero.has m = false := rfl
theorem has_X (a m : Nat) : (X a).has m = (a == m) := by
  unfold has X
  rw [List.contains_cons, List.contains_nil, Bool.or_false, beq_nat_comm]

theorem has_add (p q : BPoly) (m : Nat) : (add p q).has m = xor (p.has m) (q.has m) := by
  change (addTerms p.terms q.terms).contains m = xor (p.terms.contains m) (q.terms.contains m)
  rw [← sorted_xorList_beq _ (addTerms_sorted p.sorted q.sorted),
      ← sorted_xorList_beq _ p.sorted, ← sorted_xorList_beq _ q.sorted]
  exact xorList_addTerms (fun a => a == m) p.terms q.terms

theorem add_comm (p q : BPoly) : add p q = add q p := by
  apply ext; intro m; rw [has_add, has_add, xor_comm_b]

theorem add_assoc (p q r : BPoly) : add (add p q) r = add p (add q r) := by
  apply ext; intro m; simp only [has_add, xor_assoc_b]

theorem add_self (p : BPoly) : add p p = zero := by
  apply ext; intro m; rw [has_add, has_zero, xor_self_b]

theorem zero_add (p : BPoly) : add zero p = p := by
  apply ext; intro m; rw [has_add, has_zero, Bool.false_xor]

theorem add_zero (p : BPoly) : add p zero = p := by
  rw [add_comm, zero_add]

theorem one_ne_zero : one ≠ zero := by
  intro h
  have := congrArg (fun p => p.has 0) h
  rw [one, has_X, has_zero] at this
  exact Bool.noConfusion this

def sumList : List BPoly → BPoly
  | [] => zero
  | p :: ps => add p (sumList ps)

theorem has_sumList (ps : List BPoly) (m : Nat) :
    (sumList ps).has m = xorList (ps.map fun p => p.has m) := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [sumList, has_add, xorList, ih]

theorem sumList_append (ps qs : List BPoly) :
    sumList (ps ++ qs) = add (sumList ps) (sumList qs) := by
  apply ext; intro m
  simp only [has_sumList, List.map_append, xorList_append, has_add]

theorem sumList_map_add {α : Type} (l : List α) (f g : α → BPoly) :
    sumList (l.map fun x => add (f x) (g x)) = add (sumList (l.map f)) (sumList (l.map g)) := by
  apply ext; intro m
  simp only [has_sumList, List.map_map, Function.comp_def, has_add]
  exact xorList_map_xor l (fun x => (f x).has m) (fun x => (g x).has m)

theorem sumList_map_zero {α : Type} (l : List α) : sumList (l.map fun _ => zero) = zero := by
  apply ext; intro m
  simp only [has_sumList, List.map_map, Function.comp_def, has_zero]
  exact xorList_map_false l

theorem sumList_addTerms (F : Nat → BPoly) (xs ys : List Nat) :
    sumList ((addTerms xs ys).map F) = add (sumList (xs.map F)) (sumList (ys.map F)) := by
  apply ext; intro m
  simp only [has_sumList, List.map_map, Function.comp_def, has_add]
  exact xorList_addTerms (fun a => (F a).has m) xs ys

def linMap (F : Nat → BPoly) (p : BPoly) : BPoly := sumList (p.terms.map F)

theorem linMap_zero (F : Nat → BPoly) : linMap F zero = zero := rfl

theorem linMap_X (F : Nat → BPoly) (m : Nat) : linMap F (X m) = F m := by
  simp [linMap, X, sumList, add_zero]

theorem linMap_add (F : Nat → BPoly) (p q : BPoly) :
    linMap F (add p q) = add (linMap F p) (linMap F q) :=
  sumList_addTerms F p.terms q.terms

theorem linMap_sumList (F : Nat → BPoly) (ps : List BPoly) :
    linMap F (sumList ps) = sumList (ps.map (linMap F)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [sumList, linMap_add, ih]

theorem linMap_congr {F G : Nat → BPoly} {p : BPoly} (h : ∀ m ∈ p.terms, F m = G m) :
    linMap F p = linMap G p := by
  unfold linMap
  congr 1
  exact List.map_congr_left h

theorem eq_sumList_X (p : BPoly) : p = sumList (p.terms.map X) := by
  apply ext; intro m
  rw [has_sumList, List.map_map]
  have hfn : (fun x => (X x).has m) = (fun x => x == m) := funext fun x => has_X x m
  change p.terms.contains m = xorList (List.map (fun x => (X x).has m) p.terms)
  rw [hfn, sorted_xorList_beq p.terms p.sorted m]

def ofList (l : List Nat) : BPoly := sumList (l.map X)

theorem ofList_nil : ofList [] = zero := rfl
theorem ofList_cons (a : Nat) (l : List Nat) : ofList (a :: l) = add (X a) (ofList l) := rfl
theorem ofList_append (l1 l2 : List Nat) : ofList (l1 ++ l2) = add (ofList l1) (ofList l2) := by
  simp [ofList, List.map_append, sumList_append]

def mulMono (a : Nat) (p : BPoly) : BPoly := linMap (fun b => X (a ||| b)) p
def mul (p q : BPoly) : BPoly := linMap (fun a => mulMono a q) p

theorem has_mulMono (a : Nat) (p : BPoly) (m : Nat) :
    (mulMono a p).has m = xorList (p.terms.map fun b => (a ||| b) == m) := by
  simp only [mulMono, linMap, has_sumList, List.map_map, Function.comp_def, has_X]

theorem has_mul (p q : BPoly) (m : Nat) :
    (mul p q).has m = xorList (p.terms.map fun a => xorList (q.terms.map fun b => (a ||| b) == m)) := by
  simp only [mul, linMap, has_sumList, List.map_map, Function.comp_def, has_mulMono]

theorem mul_X_X (a b : Nat) : mul (X a) (X b) = X (a ||| b) := by
  simp [mul, mulMono, linMap_X]

theorem mul_zero (p : BPoly) : mul p zero = zero := by
  apply ext; intro m; rw [has_mul, has_zero]; exact xorList_map_false p.terms

theorem zero_mul (p : BPoly) : mul zero p = zero := rfl

theorem mul_one (p : BPoly) : mul p one = p := by
  apply ext; intro m
  rw [has_mul]
  simp only [one, X, List.map_cons, List.map_nil, xorList, Nat.or_zero, Bool.xor_false]
  exact sorted_xorList_beq p.terms p.sorted m

theorem mul_comm (p q : BPoly) : mul p q = mul q p := by
  apply ext; intro m
  rw [has_mul, has_mul, xorList_swap]
  congr 1; apply List.map_congr_left; intro b _
  congr 1; apply List.map_congr_left; intro a _
  rw [Nat.or_comm]

theorem one_mul (p : BPoly) : mul one p = p := by rw [mul_comm, mul_one]

theorem add_mul (p q r : BPoly) : mul (add p q) r = add (mul p r) (mul q r) :=
  linMap_add (fun a => mulMono a r) p q

theorem mul_add (p q r : BPoly) : mul p (add q r) = add (mul p q) (mul p r) := by
  rw [mul_comm, add_mul, mul_comm q p, mul_comm r p]

theorem mul_sumList (p : BPoly) (qs : List BPoly) :
    mul p (sumList qs) = sumList (qs.map (mul p)) := by
  induction qs with
  | nil => simp [sumList, mul_zero]
  | cons q rest ih => simp [sumList, mul_add, ih]

theorem sumList_mul (ps : List BPoly) (q : BPoly) :
    mul (sumList ps) q = sumList (ps.map fun p => mul p q) := by
  rw [mul_comm, mul_sumList]
  congr 1; apply List.map_congr_left; intro p _; rw [mul_comm]

theorem mul_assoc_X (a b : Nat) (r : BPoly) : mul (mul (X a) (X b)) r = mul (X a) (mul (X b) r) := by
  rw [mul_X_X]
  calc mul (X (a ||| b)) r
      = mul (X (a ||| b)) (sumList (r.terms.map X)) := by rw [← eq_sumList_X r]
    _ = sumList (r.terms.map fun c => X ((a ||| b) ||| c)) := by
          simp only [mul_sumList, List.map_map, Function.comp_def, mul_X_X]
    _ = sumList (r.terms.map fun c => X (a ||| (b ||| c))) := by
          congr 1; apply List.map_congr_left; intro c _; rw [Nat.or_assoc]
    _ = mul (X a) (mul (X b) (sumList (r.terms.map X))) := by
          simp only [mul_sumList, List.map_map, Function.comp_def, mul_X_X]
    _ = mul (X a) (mul (X b) r) := by rw [← eq_sumList_X r]

theorem mul_assoc (p q r : BPoly) : mul (mul p q) r = mul p (mul q r) := by
  calc mul (mul p q) r
      = mul (mul (sumList (p.terms.map X)) q) r := by rw [← eq_sumList_X p]
    _ = sumList (p.terms.map fun a => mul (mul (X a) q) r) := by
          simp only [sumList_mul, List.map_map, Function.comp_def]
    _ = sumList (p.terms.map fun a => mul (X a) (mul q r)) := by
          congr 1; apply List.map_congr_left; intro a _
          calc mul (mul (X a) q) r
              = mul (mul (X a) (sumList (q.terms.map X))) r := by rw [← eq_sumList_X q]
            _ = sumList (q.terms.map fun b => mul (mul (X a) (X b)) r) := by
                  simp only [mul_sumList, sumList_mul, List.map_map, Function.comp_def]
            _ = sumList (q.terms.map fun b => mul (X a) (mul (X b) r)) := by
                  congr 1; apply List.map_congr_left; intro b _; exact mul_assoc_X a b r
            _ = mul (X a) (mul (sumList (q.terms.map X)) r) := by
                  simp only [sumList_mul, mul_sumList, List.map_map, Function.comp_def]
            _ = mul (X a) (mul q r) := by rw [← eq_sumList_X q]
    _ = mul (sumList (p.terms.map X)) (mul q r) := by
          simp only [sumList_mul, List.map_map, Function.comp_def]
    _ = mul p (mul q r) := by rw [← eq_sumList_X p]

theorem mul_self_sumList (ms : List Nat) :
    mul (sumList (ms.map X)) (sumList (ms.map X)) = sumList (ms.map X) := by
  induction ms with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumList]
    rw [add_mul, mul_add, mul_add, mul_X_X, Nat.or_self, ih, mul_comm (sumList _) (X a),
        ← add_assoc, add_assoc (X a), add_self, add_zero]

theorem mul_self (p : BPoly) : mul p p = p := by
  calc mul p p
      = mul (sumList (p.terms.map X)) (sumList (p.terms.map X)) := by rw [← eq_sumList_X p]
    _ = sumList (p.terms.map X) := mul_self_sumList p.terms
    _ = p := (eq_sumList_X p).symm

theorem one_add_mul_self (p : BPoly) : mul (add one p) p = zero := by
  rw [add_mul, one_mul, mul_self, add_self]

def prodList : List BPoly → BPoly
  | [] => one
  | p :: ps => mul p (prodList ps)

theorem prodList_append (ps qs : List BPoly) :
    prodList (ps ++ qs) = mul (prodList ps) (prodList qs) := by
  induction ps with
  | nil => simp [prodList, one_mul]
  | cons p rest ih => simp [prodList, ih, mul_assoc]

def smulBool (c : Bool) (p : BPoly) : BPoly := if c then p else zero

theorem smulBool_true (p : BPoly) : smulBool true p = p := rfl
theorem smulBool_false (p : BPoly) : smulBool false p = zero := rfl

theorem smulBool_add (c : Bool) (p q : BPoly) :
    smulBool c (add p q) = add (smulBool c p) (smulBool c q) := by
  cases c <;> simp [smulBool, add_zero]

theorem smulBool_mul (c : Bool) (p q : BPoly) :
    mul (smulBool c p) q = smulBool c (mul p q) := by
  cases c <;> simp [smulBool, zero_mul]

theorem mul_smulBool (c : Bool) (p q : BPoly) :
    mul p (smulBool c q) = smulBool c (mul p q) := by
  cases c <;> simp [smulBool, mul_zero]

/-! ### Variable support, degree, and selector-degree predicates -/

def VarsIn (p : BPoly) (U : Nat) : Prop := ∀ m ∈ p.terms, subMask m U = true
def DegLE (p : BPoly) (d : Nat) : Prop := ∀ m ∈ p.terms, monoDeg m ≤ d
def deg (p : BPoly) : Nat := p.terms.foldr (fun m acc => max (monoDeg m) acc) 0
def SelLE (p : BPoly) (old k : Nat) : Prop := ∀ m ∈ p.terms, monoDeg (maskDiff m old) ≤ k

theorem mem_of_has {p : BPoly} {m : Nat} (h : p.has m = true) : m ∈ p.terms :=
  (has_iff_mem p m).mp h

theorem mem_sumList_exists {ps : List BPoly} {m : Nat} (hm : m ∈ (sumList ps).terms) :
    ∃ p ∈ ps, m ∈ p.terms := by
  induction ps with
  | nil => cases hm
  | cons p rest ih =>
    have hh : (add p (sumList rest)).has m = true := (has_iff_mem _ m).mpr hm
    rw [has_add] at hh
    cases hp : p.has m
    · rw [hp, Bool.false_xor] at hh
      obtain ⟨q, hq, hqm⟩ := ih ((has_iff_mem _ m).mp hh)
      exact ⟨q, List.mem_cons_of_mem _ hq, hqm⟩
    · exact ⟨p, List.mem_cons_self .., (has_iff_mem _ m).mp hp⟩

theorem mem_mul_exists {p q : BPoly} {m : Nat} (hm : m ∈ (mul p q).terms) :
    ∃ a ∈ p.terms, ∃ b ∈ q.terms, a ||| b = m := by
  obtain ⟨r, hr, hrm⟩ := mem_sumList_exists hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  obtain ⟨s, hs, hsm⟩ := mem_sumList_exists hrm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  simp only [X, List.mem_singleton] at hsm
  exact ⟨a, ha, b, hb, hsm.symm⟩

theorem varsIn_zero (U : Nat) : zero.VarsIn U := fun _ h => nomatch h
theorem varsIn_X {m U : Nat} (h : subMask m U = true) : (X m).VarsIn U := by
  intro n hn; simp only [X, List.mem_singleton] at hn; subst hn; exact h
theorem varsIn_one (U : Nat) : one.VarsIn U := varsIn_X (subMask_zero U)
theorem varsIn_Xv {v U : Nat} (h : U.testBit v = true) : (Xv v).VarsIn U := by
  apply varsIn_X
  rw [subMask_iff_testBit]
  intro i hi
  rw [testBit_one_shiftLeft] at hi
  simp only [decide_eq_true_eq] at hi
  rw [← hi]; exact h

theorem VarsIn.mono {p : BPoly} {U V : Nat} (hp : p.VarsIn U) (hUV : subMask U V = true) : p.VarsIn V :=
  fun m hm => subMask_trans (hp m hm) hUV

theorem VarsIn.add {p q : BPoly} {U : Nat} (hp : p.VarsIn U) (hq : q.VarsIn U) : (add p q).VarsIn U := by
  intro m hm
  rcases addTerms_mem_subset p.terms q.terms m hm with h | h
  · exact hp m h
  · exact hq m h

theorem VarsIn.mul {p q : BPoly} {U : Nat} (hp : p.VarsIn U) (hq : q.VarsIn U) : (mul p q).VarsIn U := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_exists hm
  exact subMask_lor (hp a ha) (hq b hb)

theorem VarsIn.sumList {ps : List BPoly} {U : Nat} (h : ∀ p ∈ ps, p.VarsIn U) : (sumList ps).VarsIn U := by
  intro m hm
  obtain ⟨p, hp, hpm⟩ := mem_sumList_exists hm
  exact h p hp m hpm

theorem VarsIn.prodList {ps : List BPoly} {U : Nat} (h : ∀ p ∈ ps, p.VarsIn U) : (prodList ps).VarsIn U := by
  induction ps with
  | nil => exact varsIn_one U
  | cons p rest ih => exact (h p (List.mem_cons_self ..)).mul (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem degLE_zero (d : Nat) : zero.DegLE d := fun _ h => nomatch h
theorem degLE_X {m d : Nat} (h : monoDeg m ≤ d) : (X m).DegLE d := by
  intro n hn; simp only [X, List.mem_singleton] at hn; subst hn; exact h
theorem degLE_one (d : Nat) : one.DegLE d := degLE_X (by rw [monoDeg_zero]; exact Nat.zero_le d)
theorem degLE_Xv (v : Nat) : (Xv v).DegLE 1 := degLE_X (by rw [monoDeg_bit_shift]; exact Nat.le_refl 1)

theorem DegLE.mono {p : BPoly} {d1 d2 : Nat} (hp : p.DegLE d1) (hle : d1 ≤ d2) : p.DegLE d2 :=
  fun m hm => Nat.le_trans (hp m hm) hle

theorem DegLE.add {p q : BPoly} {d : Nat} (hp : p.DegLE d) (hq : q.DegLE d) : (add p q).DegLE d := by
  intro m hm
  rcases addTerms_mem_subset p.terms q.terms m hm with h | h
  · exact hp m h
  · exact hq m h

theorem DegLE.mul {p q : BPoly} {d1 d2 : Nat} (hp : p.DegLE d1) (hq : q.DegLE d2) :
    (mul p q).DegLE (d1 + d2) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_exists hm
  exact Nat.le_trans (monoDeg_lor_le a b) (Nat.add_le_add (hp a ha) (hq b hb))

theorem DegLE.sumList {ps : List BPoly} {d : Nat} (h : ∀ p ∈ ps, p.DegLE d) : (sumList ps).DegLE d := by
  intro m hm
  obtain ⟨p, hp, hpm⟩ := mem_sumList_exists hm
  exact h p hp m hpm

theorem DegLE.prodList {ps : List BPoly} {k : Nat} (h : ∀ p ∈ ps, p.DegLE k) :
    (prodList ps).DegLE (ps.length * k) := by
  induction ps with
  | nil =>
    change one.DegLE (0 * k)
    rw [Nat.zero_mul]; exact degLE_one 0
  | cons p rest ih =>
    simp only [List.length_cons, Nat.succ_mul]
    exact ((h p (List.mem_cons_self ..)).mul (ih fun q hq => h q (List.mem_cons_of_mem _ hq))).mono
      (by omega)

theorem le_foldr_max_nat (l : List Nat) (f : Nat → Nat) {x : Nat} (hx : x ∈ l) :
    f x ≤ l.foldr (fun m acc => max (f m) acc) 0 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem foldr_max_nat_le (l : List Nat) (f : Nat → Nat) (d : Nat) (h : ∀ x ∈ l, f x ≤ d) :
    l.foldr (fun m acc => max (f m) acc) 0 ≤ d := by
  induction l with
  | nil => exact Nat.zero_le d
  | cons a rest ih =>
    exact Nat.max_le.mpr ⟨h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem degLE_deg (p : BPoly) : p.DegLE p.deg :=
  fun _ hm => le_foldr_max_nat p.terms monoDeg hm

theorem deg_le_of_degLE {p : BPoly} {d : Nat} (h : p.DegLE d) : p.deg ≤ d :=
  foldr_max_nat_le p.terms monoDeg d h

theorem deg_zero_eq_one_or_zero {p : BPoly} (h : p.DegLE 0) : p = zero ∨ p = one := by
  cases ht : p.terms with
  | nil =>
    left; apply ext; intro m; simp [has, ht, zero]
  | cons a rest =>
    have ha0 : monoDeg a ≤ 0 := h a (by rw [ht]; exact List.mem_cons_self ..)
    have ha : a = 0 := by
      cases ha' : a with
      | zero => rfl
      | succ k =>
        have hpos := monoDeg_pos_of_ne_zero (Nat.succ_ne_zero k)
        rw [ha'] at ha0
        exact absurd (Nat.lt_of_lt_of_le hpos ha0) (Nat.lt_irrefl 0)
    subst ha
    cases rest with
    | nil =>
      right; apply ext; intro m; simp [has, ht, one, X]
    | cons b bs =>
      have hs := p.sorted
      rw [ht] at hs
      have hlt : 0 < b := isSorted_lt_all hs b (List.mem_cons_self ..)
      have hb0 : monoDeg b ≤ 0 := h b (by rw [ht]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hpos := monoDeg_pos_of_ne_zero (Nat.ne_of_gt hlt)
      omega

theorem selLE_zero (old k : Nat) : zero.SelLE old k := fun _ h => nomatch h
theorem selLE_X {old m k : Nat} (h : monoDeg (maskDiff m old) ≤ k) : (X m).SelLE old k := by
  intro n hn; simp only [X, List.mem_singleton] at hn; subst hn; exact h
theorem selLE_one (old k : Nat) : one.SelLE old k :=
  selLE_X (by simp [maskDiff, monoDeg_zero])

theorem SelLE.of_varsIn {p : BPoly} {old : Nat} (h : p.VarsIn old) (k : Nat) : p.SelLE old k := by
  intro m hm; rw [maskDiff_eq_zero_of_subMask (h m hm), monoDeg_zero]; exact Nat.zero_le k

theorem SelLE.mono {p : BPoly} {old k1 k2 : Nat} (h : p.SelLE old k1) (hle : k1 ≤ k2) : p.SelLE old k2 :=
  fun m hm => Nat.le_trans (h m hm) hle

theorem SelLE.add {p q : BPoly} {old k : Nat} (hp : p.SelLE old k) (hq : q.SelLE old k) :
    (add p q).SelLE old k := by
  intro m hm
  rcases addTerms_mem_subset p.terms q.terms m hm with h | h
  · exact hp m h
  · exact hq m h

theorem SelLE.mul {p q : BPoly} {old k1 k2 : Nat} (hp : p.SelLE old k1) (hq : q.SelLE old k2) :
    (mul p q).SelLE old (k1 + k2) := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_exists hm
  rw [maskDiff_lor]
  exact Nat.le_trans (monoDeg_lor_le _ _) (Nat.add_le_add (hp a ha) (hq b hb))

theorem SelLE.sumList {ps : List BPoly} {old k : Nat} (h : ∀ p ∈ ps, p.SelLE old k) :
    (sumList ps).SelLE old k := by
  intro m hm
  obtain ⟨p, hp, hpm⟩ := mem_sumList_exists hm
  exact h p hp m hpm

theorem SelLE.prodList {ps : List BPoly} {old k : Nat} (h : ∀ p ∈ ps, p.SelLE old k) :
    (prodList ps).SelLE old (ps.length * k) := by
  induction ps with
  | nil =>
    change one.SelLE old (0 * k)
    rw [Nat.zero_mul]; exact selLE_one old 0
  | cons p rest ih =>
    simp only [List.length_cons, Nat.succ_mul]
    exact ((h p (List.mem_cons_self ..)).mul (ih fun q hq => h q (List.mem_cons_of_mem _ hq))).mono
      (by omega)

/-! ### Cube Evaluation and Constructive Multilinear Uniqueness -/

def evalMonoAtAux (x : Nat → Bool) (k : Nat) : Nat → Bool
  | 0 => true
  | m + 1 =>
    let rest := evalMonoAtAux x (k + 1) ((m + 1) / 2)
    if (m + 1) % 2 = 1 then x k && rest else rest

def evalMonoAt (x : Nat → Bool) (m : Nat) : Bool := evalMonoAtAux x 0 m

theorem evalMonoAtAux_zero (x : Nat → Bool) (k : Nat) : evalMonoAtAux x k 0 = true := by
  rw [evalMonoAtAux]

theorem evalMonoAtAux_succ (x : Nat → Bool) (k m : Nat) :
    evalMonoAtAux x k (m + 1) =
      if (m + 1) % 2 = 1 then x k && evalMonoAtAux x (k + 1) ((m + 1) / 2)
      else evalMonoAtAux x (k + 1) ((m + 1) / 2) := by
  rw [evalMonoAtAux]

theorem evalMonoAtAux_iff (x : Nat → Bool) (k m : Nat) :
    evalMonoAtAux x k m = true ↔ ∀ i, m.testBit i = true → x (k + i) = true := by
  induction m using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero =>
      simp [evalMonoAtAux_zero]
    | succ m' =>
      let M := m' + 1
      have hlt : M / 2 < M := by omega
      have hrec := ih (M / 2) hlt (k + 1)
      rw [evalMonoAtAux_succ]
      change (if M % 2 = 1 then x k && evalMonoAtAux x (k + 1) (M / 2) else evalMonoAtAux x (k + 1) (M / 2)) = true ↔
        ∀ i, M.testBit i = true → x (k + i) = true
      by_cases hmod : M % 2 = 1
      · simp only [hmod, ↓reduceIte, Bool.and_eq_true, hrec]
        constructor
        · rintro ⟨hxk, hrest⟩ i hi
          cases i with
          | zero => simpa using hxk
          | succ j =>
            rw [Nat.testBit_succ] at hi
            have := hrest j hi
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · intro hall
          refine ⟨?_, fun j hj => ?_⟩
          · have h0 : M.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
            simpa using hall 0 h0
          · have h1 : M.testBit (j + 1) = true := by rwa [Nat.testBit_succ]
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hall (j + 1) h1
      · simp only [hmod, ↓reduceIte, hrec]
        have hmod0 : M % 2 = 0 := by omega
        constructor
        · intro hrest i hi
          cases i with
          | zero => simp [Nat.testBit_zero, hmod0] at hi
          | succ j =>
            rw [Nat.testBit_succ] at hi
            have := hrest j hi
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · intro hall j hj
          have h1 : M.testBit (j + 1) = true := by rwa [Nat.testBit_succ]
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hall (j + 1) h1

theorem evalMonoAt_iff (x : Nat → Bool) (m : Nat) :
    evalMonoAt x m = true ↔ ∀ i, m.testBit i = true → x i = true := by
  simpa [evalMonoAt] using evalMonoAtAux_iff x 0 m

theorem evalMonoAt_lor (x : Nat → Bool) (a b : Nat) :
    evalMonoAt x (a ||| b) = (evalMonoAt x a && evalMonoAt x b) := by
  cases h : evalMonoAt x (a ||| b)
  · cases ha : evalMonoAt x a <;> cases hb : evalMonoAt x b
    · rfl
    · rfl
    · rfl
    · exfalso
      have h1 : evalMonoAt x (a ||| b) = true := by
        rw [evalMonoAt_iff]
        intro i hi
        rw [Nat.testBit_or, Bool.or_eq_true] at hi
        rcases hi with h' | h'
        · exact (evalMonoAt_iff x a).mp ha i h'
        · exact (evalMonoAt_iff x b).mp hb i h'
      rw [h1] at h; cases h
  · have hall := (evalMonoAt_iff x (a ||| b)).mp h
    have ha : evalMonoAt x a = true := (evalMonoAt_iff x a).mpr fun i hi =>
      hall i (by rw [Nat.testBit_or, hi]; rfl)
    have hb : evalMonoAt x b = true := (evalMonoAt_iff x b).mpr fun i hi =>
      hall i (by rw [Nat.testBit_or, hi, Bool.or_true])
    simp [ha, hb]

def evalAt (x : Nat → Bool) (p : BPoly) : Bool :=
  xorList (p.terms.map (evalMonoAt x))

theorem evalAt_zero (x : Nat → Bool) : evalAt x zero = false := rfl
theorem evalAt_one (x : Nat → Bool) : evalAt x one = true := by
  simp [evalAt, one, X, evalMonoAt, evalMonoAtAux_zero, xorList]
theorem evalAt_X (x : Nat → Bool) (m : Nat) : evalAt x (X m) = evalMonoAt x m := by
  simp [evalAt, X, xorList]

theorem evalAt_Xv (x : Nat → Bool) (v : Nat) : evalAt x (Xv v) = x v := by
  rw [Xv, evalAt_X]
  cases hx : x v
  · cases he : evalMonoAt x (1 <<< v)
    · rfl
    · exfalso
      have := (evalMonoAt_iff x (1 <<< v)).mp he v (by rw [testBit_one_shiftLeft]; simp)
      rw [hx] at this; cases this
  · rw [evalMonoAt_iff]
    intro i hi
    rw [← testBit_one_shiftLeft_eq_true hi]
    exact hx

theorem evalAt_add (x : Nat → Bool) (p q : BPoly) :
    evalAt x (add p q) = xor (evalAt x p) (evalAt x q) :=
  xorList_addTerms (evalMonoAt x) p.terms q.terms

theorem evalAt_sumList (x : Nat → Bool) (ps : List BPoly) :
    evalAt x (sumList ps) = xorList (ps.map (evalAt x)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [sumList, evalAt_add, xorList, ih]

theorem evalAt_mul (x : Nat → Bool) (p q : BPoly) :
    evalAt x (mul p q) = (evalAt x p && evalAt x q) := by
  unfold mul linMap
  rw [evalAt_sumList, List.map_map]
  have hstep : ∀ a, evalAt x (mulMono a q) = (evalMonoAt x a && evalAt x q) := by
    intro a
    unfold mulMono linMap
    rw [evalAt_sumList, List.map_map]
    have hf : (fun b => evalAt x (X (a ||| b))) = (fun b => evalMonoAt x a && evalMonoAt x b) :=
      funext fun b => by rw [evalAt_X, evalMonoAt_lor]
    change xorList (List.map (fun b => evalAt x (X (a ||| b))) q.terms) = _
    rw [hf, xorList_map_and_left]
    rfl
  change xorList (List.map (fun a => evalAt x (mulMono a q)) p.terms) = _
  rw [show (fun a => evalAt x (mulMono a q)) = (fun a => evalAt x q && evalMonoAt x a) from
        funext fun a => by rw [hstep, Bool.and_comm]]
  rw [xorList_map_and_left, Bool.and_comm]
  rfl

theorem evalAt_prodList (x : Nat → Bool) (ps : List BPoly) :
    evalAt x (prodList ps) = ps.all (evalAt x) := by
  induction ps with
  | nil => exact evalAt_one x
  | cons p rest ih => simp [prodList, evalAt_mul, ih]

theorem evalAt_congr {U : Nat} {x y : Nat → Bool} {p : BPoly} (hp : p.VarsIn U)
    (hxy : ∀ v, U.testBit v = true → x v = y v) : evalAt x p = evalAt y p := by
  unfold evalAt
  congr 1; apply List.map_congr_left
  intro m hm
  have hsub := (subMask_iff_testBit m U).mp (hp m hm)
  cases hx : evalMonoAt x m
  · cases hy : evalMonoAt y m
    · rfl
    · exfalso
      have h1 : evalMonoAt x m = true := (evalMonoAt_iff x m).mpr fun i hi => by
        rw [hxy i (hsub i hi)]; exact (evalMonoAt_iff y m).mp hy i hi
      rw [h1] at hx; cases hx
  · symm; rw [evalMonoAt_iff]
    intro i hi
    rw [← hxy i (hsub i hi)]; exact (evalMonoAt_iff x m).mp hx i hi

/-- Constructive multilinear uniqueness on the Boolean cube (0 Classical.choice):
evaluating at the indicator of the smallest monomial isolates its coefficient. -/
theorem eq_zero_of_evalAt_false {p : BPoly} (h : ∀ x : Nat → Bool, evalAt x p = false) : p = zero := by
  cases ht : p.terms with
  | nil =>
    apply ext; intro m; simp [has, ht, zero]
  | cons m0 rest =>
    exfalso
    let x : Nat → Bool := fun v => m0.testBit v
    have hm0 : evalMonoAt x m0 = true := (evalMonoAt_iff x m0).mpr fun _ hi => hi
    have hrest : xorList (rest.map (evalMonoAt x)) = false := by
      have hall_false : ∀ m ∈ rest, evalMonoAt x m = false := by
        intro m hm
        cases he : evalMonoAt x m
        · rfl
        · exfalso
          have hsub : subMask m m0 = true := (subMask_iff_testBit m m0).mp |> fun _ =>
            (subMask_iff_testBit m m0).mpr ((evalMonoAt_iff x m).mp he)
          have hle : m ≤ m0 := subMask_le_nat hsub
          have hs := p.sorted
          rw [ht] at hs
          have hlt : m0 < m := isSorted_lt_all hs m hm
          omega
      have : rest.map (evalMonoAt x) = rest.map (fun _ => false) := List.map_congr_left hall_false
      rw [this, xorList_map_false]
    have hev := h x
    unfold evalAt at hev
    rw [ht, List.map_cons, xorList, hm0, hrest] at hev
    cases hev

/-! ### Boolean Ring Homomorphism `subst` and Selective Substitution `selSubst` -/

def substMonoAux (τ : Nat → BPoly) (k : Nat) : Nat → BPoly
  | 0 => one
  | m + 1 =>
    let rest := substMonoAux τ (k + 1) ((m + 1) / 2)
    if (m + 1) % 2 = 1 then mul (τ k) rest else rest

def substMono (τ : Nat → BPoly) (m : Nat) : BPoly := substMonoAux τ 0 m

theorem substMonoAux_zero (τ : Nat → BPoly) (k : Nat) : substMonoAux τ k 0 = one := by
  rw [substMonoAux]

theorem substMonoAux_succ (τ : Nat → BPoly) (k m : Nat) :
    substMonoAux τ k (m + 1) =
      if (m + 1) % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) ((m + 1) / 2))
      else substMonoAux τ (k + 1) ((m + 1) / 2) := by
  rw [substMonoAux]

theorem substMonoAux_lor (τ : Nat → BPoly) (k a b : Nat) :
    substMonoAux τ k (a ||| b) = mul (substMonoAux τ k a) (substMonoAux τ k b) := by
  induction hn : a + b using Nat.strongRecOn generalizing k a b with
  | _ n ih =>
    cases a with
    | zero => simp [substMonoAux_zero, one_mul]
    | succ a' =>
      cases b with
      | zero => simp [substMonoAux_zero, mul_one]
      | succ b' =>
        let A := a' + 1
        let B := b' + 1
        change substMonoAux τ k (A ||| B) = mul (substMonoAux τ k A) (substMonoAux τ k B)
        have hlt : A / 2 + B / 2 < n := by omega
        have hrec := ih (A / 2 + B / 2) hlt (k + 1) (A / 2) (B / 2) rfl
        have hdiv : (A ||| B) / 2 = A / 2 ||| B / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          simp [Nat.testBit_div_two, Nat.testBit_or]
        have hne : A ||| B ≠ 0 := by
          intro hz
          have h0 : A ≤ A ||| B := subMask_le_nat (subMask_lor_left A B)
          omega
        obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hstep : substMonoAux τ k (A ||| B) =
            if (A ||| B) % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) ((A ||| B) / 2))
            else substMonoAux τ (k + 1) ((A ||| B) / 2) := by
          rw [hc, substMonoAux_succ]
        have hAstep : substMonoAux τ k A =
            if A % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) (A / 2))
            else substMonoAux τ (k + 1) (A / 2) := substMonoAux_succ τ k a'
        have hBstep : substMonoAux τ k B =
            if B % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) (B / 2))
            else substMonoAux τ (k + 1) (B / 2) := substMonoAux_succ τ k b'
        rw [hstep, hAstep, hBstep, hdiv, hrec]
        have hlor_mod : (A ||| B) % 2 = if A % 2 = 1 ∨ B % 2 = 1 then 1 else 0 := by
          have h0 := Nat.testBit_or A B 0
          simp only [Nat.testBit_zero] at h0
          have ha : A % 2 = 0 ∨ A % 2 = 1 := by omega
          have hb : B % 2 = 0 ∨ B % 2 = 1 := by omega
          have hlab : (A ||| B) % 2 = 0 ∨ (A ||| B) % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hlab with hlab | hlab <;>
            simp_all
        rw [hlor_mod]
        have ha : A % 2 = 0 ∨ A % 2 = 1 := by omega
        have hb : B % 2 = 0 ∨ B % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · simp only [ha, hb, Nat.zero_ne_one, or_self, ↓reduceIte]
        · simp only [ha, hb, Nat.zero_ne_one, false_or, ↓reduceIte]
          rw [← mul_assoc, mul_comm (τ k), mul_assoc]
        · simp only [ha, hb, Nat.zero_ne_one, true_or, ↓reduceIte, mul_assoc]
        · simp only [ha, hb, or_self, ↓reduceIte]
          rw [mul_assoc (τ k) (substMonoAux τ (k + 1) (A / 2)),
              ← mul_assoc (substMonoAux τ (k + 1) (A / 2)) (τ k),
              mul_comm (substMonoAux τ (k + 1) (A / 2)) (τ k),
              mul_assoc (τ k), ← mul_assoc (τ k) (τ k), mul_self]

theorem substMono_lor (τ : Nat → BPoly) (a b : Nat) :
    substMono τ (a ||| b) = mul (substMono τ a) (substMono τ b) :=
  substMonoAux_lor τ 0 a b

theorem substMonoAux_shift (τ : Nat → BPoly) (k v : Nat) :
    substMonoAux τ k (1 <<< v) = τ (k + v) := by
  induction v generalizing k with
  | zero =>
    have h0 : (1 <<< 0 : Nat) = 1 := rfl
    rw [h0, substMonoAux_succ, substMonoAux_zero]
    simp [mul_one]
  | succ j ih =>
    have h1 : 1 <<< (j + 1) = (1 <<< j) * 2 := by
      simp only [Nat.shiftLeft_eq, Nat.pow_succ, Nat.one_mul]
    have hne : 1 <<< (j + 1) ≠ 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.ne_of_gt (Nat.two_pow_pos (j + 1))
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hstep : substMonoAux τ k (1 <<< (j + 1)) =
        if (1 <<< (j + 1)) % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) ((1 <<< (j + 1)) / 2))
        else substMonoAux τ (k + 1) ((1 <<< (j + 1)) / 2) := by
      rw [hc, substMonoAux_succ]
    rw [hstep, h1]
    have hm : ((1 <<< j) * 2) % 2 = 0 := by omega
    have hd : ((1 <<< j) * 2) / 2 = 1 <<< j := by omega
    rw [hm, hd]
    simp only [Nat.zero_ne_one, ↓reduceIte, ih (k + 1), Nat.add_assoc, Nat.add_comm 1 j]

theorem substMono_bit (τ : Nat → BPoly) (v : Nat) : substMono τ (1 <<< v) = τ v := by
  simpa [substMono] using substMonoAux_shift τ 0 v

def subst (τ : Nat → BPoly) (p : BPoly) : BPoly := linMap (substMono τ) p

theorem subst_zero (τ : Nat → BPoly) : subst τ zero = zero := rfl
theorem subst_one (τ : Nat → BPoly) : subst τ one = one := by
  simp [subst, one, linMap_X, substMono, substMonoAux_zero]
theorem subst_X (τ : Nat → BPoly) (m : Nat) : subst τ (X m) = substMono τ m := linMap_X _ m
theorem subst_Xv (τ : Nat → BPoly) (v : Nat) : subst τ (Xv v) = τ v := by
  rw [Xv, subst_X, substMono_bit]
theorem subst_add (τ : Nat → BPoly) (p q : BPoly) : subst τ (add p q) = add (subst τ p) (subst τ q) :=
  linMap_add _ p q
theorem subst_sumList (τ : Nat → BPoly) (ps : List BPoly) :
    subst τ (sumList ps) = sumList (ps.map (subst τ)) := linMap_sumList _ ps

theorem subst_mul (τ : Nat → BPoly) (p q : BPoly) : subst τ (mul p q) = mul (subst τ p) (subst τ q) := by
  calc subst τ (mul p q)
      = subst τ (mul (sumList (p.terms.map X)) q) := by rw [← eq_sumList_X p]
    _ = sumList (p.terms.map fun a => subst τ (mul (X a) q)) := by
          simp only [sumList_mul, subst_sumList, List.map_map, Function.comp_def]
    _ = sumList (p.terms.map fun a => mul (subst τ (X a)) (subst τ q)) := by
          congr 1; apply List.map_congr_left; intro a _
          calc subst τ (mul (X a) q)
              = subst τ (mul (X a) (sumList (q.terms.map X))) := by rw [← eq_sumList_X q]
            _ = sumList (q.terms.map fun b => subst τ (X (a ||| b))) := by
                  simp only [mul_sumList, subst_sumList, List.map_map, Function.comp_def, mul_X_X]
            _ = sumList (q.terms.map fun b => mul (subst τ (X a)) (subst τ (X b))) := by
                  congr 1; apply List.map_congr_left; intro b _; simp only [subst_X, substMono_lor]
            _ = mul (subst τ (X a)) (subst τ (sumList (q.terms.map X))) := by
                  simp only [mul_sumList, subst_sumList, List.map_map, Function.comp_def]
            _ = mul (subst τ (X a)) (subst τ q) := by rw [← eq_sumList_X q]
    _ = mul (subst τ (sumList (p.terms.map X))) (subst τ q) := by
          simp only [sumList_mul, subst_sumList, List.map_map, Function.comp_def]
    _ = mul (subst τ p) (subst τ q) := by rw [← eq_sumList_X p]

theorem subst_prodList (τ : Nat → BPoly) (ps : List BPoly) :
    subst τ (prodList ps) = prodList (ps.map (subst τ)) := by
  induction ps with
  | nil => exact subst_one τ
  | cons p rest ih => simp [prodList, subst_mul, ih]

theorem subst_smulBool (τ : Nat → BPoly) (c : Bool) (p : BPoly) :
    subst τ (smulBool c p) = smulBool c (subst τ p) := by
  cases c <;> simp [smulBool, subst_zero]

theorem evalAt_substMonoAux (τ : Nat → BPoly) (x : Nat → Bool) (k m : Nat) :
    evalAt x (substMonoAux τ k m) = evalMonoAtAux (fun v => evalAt x (τ v)) k m := by
  induction m using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => rw [substMonoAux_zero, evalMonoAtAux_zero, evalAt_one]
    | succ m' =>
      let M := m' + 1
      have hlt : M / 2 < M := by omega
      rw [substMonoAux_succ, evalMonoAtAux_succ]
      change evalAt x (if M % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) (M / 2))
                       else substMonoAux τ (k + 1) (M / 2)) =
             if M % 2 = 1 then evalAt x (τ k) && evalMonoAtAux (fun v => evalAt x (τ v)) (k + 1) (M / 2)
             else evalMonoAtAux (fun v => evalAt x (τ v)) (k + 1) (M / 2)
      split
      · rw [evalAt_mul, ih (M / 2) hlt (k + 1)]
      · exact ih (M / 2) hlt (k + 1)

theorem evalAt_subst (τ : Nat → BPoly) (x : Nat → Bool) (p : BPoly) :
    evalAt x (subst τ p) = evalAt (fun v => evalAt x (τ v)) p := by
  unfold subst linMap
  rw [evalAt_sumList, List.map_map]
  unfold evalAt
  congr 1; apply List.map_congr_left; intro m _
  exact evalAt_substMonoAux τ x 0 m

theorem substMonoAux_congr {τ τ' : Nat → BPoly} (k m : Nat)
    (h : ∀ i, m.testBit i = true → τ (k + i) = τ' (k + i)) :
    substMonoAux τ k m = substMonoAux τ' k m := by
  induction m using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => rw [substMonoAux_zero, substMonoAux_zero]
    | succ m' =>
      let M := m' + 1
      have hlt : M / 2 < M := by omega
      rw [substMonoAux_succ, substMonoAux_succ]
      change (if M % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) (M / 2))
              else substMonoAux τ (k + 1) (M / 2)) =
             (if M % 2 = 1 then mul (τ' k) (substMonoAux τ' (k + 1) (M / 2))
              else substMonoAux τ' (k + 1) (M / 2))
      have hrec : substMonoAux τ (k + 1) (M / 2) = substMonoAux τ' (k + 1) (M / 2) := by
        apply ih (M / 2) hlt (k + 1)
        intro j hj
        have h1 := h (j + 1) (by rwa [Nat.testBit_succ])
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
      by_cases hmod : M % 2 = 1
      · simp only [hmod, ↓reduceIte]
        have h0 := h 0 (by rw [Nat.testBit_zero]; exact decide_eq_true hmod)
        simp only [Nat.add_zero] at h0
        rw [h0, hrec]
      · simp only [hmod, ↓reduceIte, hrec]

theorem subst_congr {U : Nat} {τ τ' : Nat → BPoly} {p : BPoly}
    (hp : p.VarsIn U) (h : ∀ v, U.testBit v = true → τ v = τ' v) : subst τ p = subst τ' p := by
  apply linMap_congr; intro m hm
  apply substMonoAux_congr 0 m; intro i hi
  simp only [Nat.zero_add]
  exact h i ((subMask_iff_testBit m U).mp (hp m hm) i hi)

theorem substMonoAux_Xv (k m : Nat) : substMonoAux Xv k m = X (m <<< k) := by
  induction m using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => simp [substMonoAux_zero, one]
    | succ m' =>
      let M := m' + 1
      have hlt : M / 2 < M := by omega
      rw [substMonoAux_succ]
      change (if M % 2 = 1 then mul (Xv k) (substMonoAux Xv (k + 1) (M / 2))
              else substMonoAux Xv (k + 1) (M / 2)) = X (M <<< k)
      rw [ih (M / 2) hlt (k + 1), shiftLeft_succ_eq M k]
      by_cases hmod : M % 2 = 1
      · simp only [hmod, ↓reduceIte, Xv, mul_X_X]
      · simp only [hmod, ↓reduceIte, Nat.zero_or]

theorem subst_id (p : BPoly) : subst Xv p = p := by
  calc subst Xv p
      = sumList (p.terms.map (substMono Xv)) := rfl
    _ = sumList (p.terms.map X) := by
          congr 1; apply List.map_congr_left; intro m _
          simpa [substMono] using substMonoAux_Xv 0 m
    _ = p := (eq_sumList_X p).symm

theorem subst_eq_self {U : Nat} {τ : Nat → BPoly} {p : BPoly}
    (hp : p.VarsIn U) (h : ∀ v, U.testBit v = true → τ v = Xv v) : subst τ p = p := by
  rw [subst_congr hp h, subst_id]

theorem substMonoAux_varsIn {τ : Nat → BPoly} {U' : Nat} (k m : Nat)
    (h : ∀ i, m.testBit i = true → (τ (k + i)).VarsIn U') : (substMonoAux τ k m).VarsIn U' := by
  induction m using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => rw [substMonoAux_zero]; exact varsIn_one U'
    | succ m' =>
      let M := m' + 1
      have hlt : M / 2 < M := by omega
      have hrec : (substMonoAux τ (k + 1) (M / 2)).VarsIn U' := by
        apply ih (M / 2) hlt (k + 1); intro j hj
        have h1 := h (j + 1) (by rwa [Nat.testBit_succ])
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
      rw [substMonoAux_succ]
      change (if M % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) (M / 2))
              else substMonoAux τ (k + 1) (M / 2)).VarsIn U'
      by_cases hmod : M % 2 = 1
      · simp only [hmod, ↓reduceIte]
        have h0 := h 0 (by rw [Nat.testBit_zero]; exact decide_eq_true hmod)
        simp only [Nat.add_zero] at h0
        exact h0.mul hrec
      · simp only [hmod, ↓reduceIte]; exact hrec

theorem subst_varsIn {U U' : Nat} {τ : Nat → BPoly} {p : BPoly} (hp : p.VarsIn U)
    (h : ∀ v, U.testBit v = true → (τ v).VarsIn U') : (subst τ p).VarsIn U' := by
  apply VarsIn.sumList; intro q hq
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  apply substMonoAux_varsIn 0 m; intro i hi
  simp only [Nat.zero_add]
  exact h i ((subMask_iff_testBit m U).mp (hp m hm) i hi)

theorem substMonoAux_degLE_selective {τ : Nat → BPoly} {S e : Nat} (k m : Nat)
    (h : ∀ i, m.testBit i = true → (τ (k + i)).DegLE (if S.testBit (k + i) then e else 1)) :
    (substMonoAux τ k m).DegLE (monoDeg (maskDiff (m <<< k) S) + e * monoDeg ((m <<< k) &&& S)) := by
  induction m using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => rw [substMonoAux_zero]; exact degLE_one _
    | succ m' =>
      let M := m' + 1
      have hlt : M / 2 < M := by omega
      have hrec := ih (M / 2) hlt (k + 1) (fun j hj => by
        have h1 := h (j + 1) (by rwa [Nat.testBit_succ])
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1)
      have hshift_eq := shiftLeft_succ_eq M k
      have hdisj : (1 <<< k) &&& ((M / 2) <<< (k + 1)) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.testBit_shiftLeft, Nat.zero_testBit]
        by_cases hki : k = i
        · subst hki
          have hge : ¬ (k ≥ k + 1) := by omega
          simp [hge]
        · simp [hki]
      rw [substMonoAux_succ]
      change (if M % 2 = 1 then mul (τ k) (substMonoAux τ (k + 1) (M / 2))
              else substMonoAux τ (k + 1) (M / 2)).DegLE _
      by_cases hmod : M % 2 = 1
      · simp only [hmod, ↓reduceIte]
        have h0 := h 0 (by rw [Nat.testBit_zero]; exact decide_eq_true hmod)
        simp only [Nat.add_zero] at h0
        have hprod := h0.mul hrec
        have hbit : (M <<< k) = (1 <<< k) ||| ((M / 2) <<< (k + 1)) := by simpa [hmod] using hshift_eq
        have hland : (M <<< k) &&& S = ((1 <<< k) &&& S) ||| (((M / 2) <<< (k + 1)) &&& S) := by
          rw [hbit]; apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_and, Nat.testBit_or]
          cases ((1 <<< k).testBit i) <;> cases (((M / 2) <<< (k + 1)).testBit i) <;> cases S.testBit i <;> rfl
        have hdiff : maskDiff (M <<< k) S = maskDiff (1 <<< k) S ||| maskDiff ((M / 2) <<< (k + 1)) S := by
          rw [hbit, maskDiff_lor]
        have hd1 : ((1 <<< k) &&& S) &&& (((M / 2) <<< (k + 1)) &&& S) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hdi := congrArg (fun x => x.testBit i) hdisj
          rw [Nat.testBit_and, Nat.zero_testBit] at hdi
          simp only [Nat.testBit_and, Nat.zero_testBit]
          cases h1 : (1 <<< k).testBit i <;> cases h2 : ((M / 2) <<< (k + 1)).testBit i <;>
            cases h3 : S.testBit i <;> rw [h1, h2] at hdi <;> first | rfl | cases hdi
        have hd2 : maskDiff (1 <<< k) S &&& maskDiff ((M / 2) <<< (k + 1)) S = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hdi := congrArg (fun x => x.testBit i) hdisj
          rw [Nat.testBit_and, Nat.zero_testBit] at hdi
          simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
          cases h1 : (1 <<< k).testBit i <;> cases h2 : ((M / 2) <<< (k + 1)).testBit i <;>
            cases h3 : S.testBit i <;> rw [h1, h2] at hdi <;> first | rfl | cases hdi
        rw [hland, hdiff, monoDeg_lor_of_disj hd1, monoDeg_lor_of_disj hd2]
        cases hSk : S.testBit k
        · have hl0 : (1 <<< k) &&& S = 0 := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
            by_cases hki : k = i
            · subst hki; simp [hSk]
            · simp [hki]
          have hd0 : maskDiff (1 <<< k) S = 1 <<< k := by simp [maskDiff, hl0]
          rw [hl0, hd0, monoDeg_zero, monoDeg_bit_shift, Nat.zero_add]
          simp only [hSk, Bool.false_eq_true, ↓reduceIte] at hprod
          exact hprod.mono (by omega)
        · have hl1 : (1 <<< k) &&& S = 1 <<< k := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_and, testBit_one_shiftLeft]
            by_cases hki : k = i
            · subst hki; simp [hSk]
            · simp [hki]
          have hd1' : maskDiff (1 <<< k) S = 0 := by simp [maskDiff, hl1]
          rw [hl1, hd1', monoDeg_zero, monoDeg_bit_shift]
          simp only [hSk, ↓reduceIte] at hprod
          exact hprod.mono (by rw [Nat.mul_add, Nat.mul_one]; omega)
      · simp only [hmod, ↓reduceIte]
        have hbit : (M <<< k) = (M / 2) <<< (k + 1) := by simpa [hmod] using hshift_eq
        rw [hbit]
        exact hrec

theorem substMono_degLE_selective {τ : Nat → BPoly} {S e m : Nat}
    (h : ∀ v, m.testBit v = true → (τ v).DegLE (if S.testBit v then e else 1)) :
    (substMono τ m).DegLE (monoDeg (maskDiff m S) + e * monoDeg (m &&& S)) := by
  simpa [substMono] using substMonoAux_degLE_selective (τ := τ) (S := S) (e := e) 0 m (fun i hi => by
    simpa [Nat.zero_add] using h i hi)

def selSubst (S : Nat) (σ : Nat → BPoly) (v : Nat) : BPoly :=
  if S.testBit v then σ v else Xv v

theorem selSubst_of_mem {S v : Nat} (σ : Nat → BPoly) (h : S.testBit v = true) :
    selSubst S σ v = σ v := by simp [selSubst, h]

theorem selSubst_of_not_mem {S v : Nat} (σ : Nat → BPoly) (h : S.testBit v = false) :
    selSubst S σ v = Xv v := by simp [selSubst, h]

theorem subst_selSubst_X (S : Nat) (σ : Nat → BPoly) (m : Nat) :
    subst (selSubst S σ) (X m) = mul (X (maskDiff m S)) (substMono σ (m &&& S)) := by
  rw [subst_X]
  have hsplit : m = maskDiff m S ||| (m &&& S) := by
    rw [Nat.or_comm, land_lor_maskDiff]
  have h1 : substMono (selSubst S σ) m =
      mul (substMono (selSubst S σ) (maskDiff m S)) (substMono (selSubst S σ) (m &&& S)) := by
    rw [← substMono_lor, ← hsplit]
  rw [h1]
  congr 1
  · have : substMono (selSubst S σ) (maskDiff m S) = substMono Xv (maskDiff m S) := by
      apply substMonoAux_congr 0 (maskDiff m S); intro i hi
      simp only [Nat.zero_add, maskDiff, Nat.testBit_xor, Nat.testBit_and] at hi ⊢
      have hSf : S.testBit i = false := by
        cases h1 : m.testBit i <;> cases h2 : S.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
      exact selSubst_of_not_mem σ hSf
    rw [this]; simpa [substMono] using substMonoAux_Xv 0 (maskDiff m S)
  · apply substMonoAux_congr 0 (m &&& S); intro i hi
    simp only [Nat.zero_add, Nat.testBit_and, Bool.and_eq_true] at hi ⊢
    exact selSubst_of_mem σ hi.2

/-! ### Selector Coefficient Extraction `coef` and Möbius Identities -/

def coef (S T : Nat) (p : BPoly) : BPoly :=
  linMap (fun m => if (m &&& S) == T then X (maskDiff m S) else zero) p

theorem coef_zero (S T : Nat) : coef S T zero = zero := rfl
theorem coef_add (S T : Nat) (p q : BPoly) : coef S T (add p q) = add (coef S T p) (coef S T q) :=
  linMap_add _ p q
theorem coef_X (S T m : Nat) :
    coef S T (X m) = if (m &&& S) == T then X (maskDiff m S) else zero :=
  linMap_X _ m

theorem coef_empty_of_varsIn {U S : Nat} (hUS : disjMask U S = true) {p : BPoly} (hp : p.VarsIn U) :
    coef S 0 p = p := by
  calc coef S 0 p
      = sumList (p.terms.map fun m => if (m &&& S) == 0 then X (maskDiff m S) else zero) := rfl
    _ = sumList (p.terms.map X) := by
          congr 1; apply List.map_congr_left; intro m hm
          have hz : m &&& S = 0 := land_eq_zero_of_sub_disj (hp m hm) hUS
          rw [hz, nat_beq_self]; simp only [↓reduceIte, maskDiff, hz, Nat.xor_zero]
    _ = p := (eq_sumList_X p).symm

theorem coef_nonempty_of_varsIn {U S T : Nat} (hUS : disjMask U S = true) (hT : T ≠ 0)
    {p : BPoly} (hp : p.VarsIn U) : coef S T p = zero := by
  unfold coef linMap
  have hzero : p.terms.map (fun m => if (m &&& S) == T then X (maskDiff m S) else zero) =
      p.terms.map (fun _ => zero) := by
    apply List.map_congr_left; intro m hm
    have hz : m &&& S = 0 := land_eq_zero_of_sub_disj (hp m hm) hUS
    simp [hz, beq_eq_false_iff_ne.mpr (Ne.symm hT)]
  rw [hzero, sumList_map_zero]

def substBit (S σ : Nat) (p : BPoly) : BPoly :=
  subst (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) p

theorem substBit_X (S σ m : Nat) :
    substBit S σ (X m) = if subMask (m &&& S) σ then X (maskDiff m S) else zero := by
  unfold substBit
  rw [subst_X]
  have hsplit : m = maskDiff m S ||| (m &&& S) := by rw [Nat.or_comm, land_lor_maskDiff]
  have hmul : substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) m =
      mul (substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (maskDiff m S))
          (substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (m &&& S)) := by
    rw [← substMono_lor, ← hsplit]
  rw [hmul]
  have h1 : substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (maskDiff m S) =
      X (maskDiff m S) := by
    have : substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (maskDiff m S) =
        substMono Xv (maskDiff m S) := by
      apply substMonoAux_congr 0 (maskDiff m S); intro i hi
      simp only [Nat.zero_add, maskDiff, Nat.testBit_xor, Nat.testBit_and] at hi ⊢
      have hSf : S.testBit i = false := by
        cases h1 : m.testBit i <;> cases h2 : S.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
      simp [hSf]
    rw [this]; simpa [substMono] using substMonoAux_Xv 0 (maskDiff m S)
  rw [h1]
  have h2 : substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (m &&& S) =
      if subMask (m &&& S) σ then one else zero := by
    have hsub_eval : ∀ x : Nat → Bool,
        evalAt x (substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (m &&& S)) =
        subMask (m &&& S) σ := by
      intro x
      rw [← subst_X, evalAt_subst, evalAt_X]
      cases hsm : subMask (m &&& S) σ
      · cases he : evalMonoAt (fun v => evalAt x (if S.testBit v then (if σ.testBit v then one else zero) else Xv v)) (m &&& S)
        · rfl
        · exfalso
          have hsub : subMask (m &&& S) σ = true := by
            rw [subMask_iff_testBit]; intro i hi
            have hti := (evalMonoAt_iff _ _).mp he i hi
            have hSi : S.testBit i = true := by rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
            simp only [hSi, ↓reduceIte] at hti
            cases hσ : σ.testBit i
            · simp [hσ, evalAt_zero] at hti
            · rfl
          rw [hsub] at hsm; cases hsm
      · rw [evalMonoAt_iff]; intro i hi
        have hSi : S.testBit i = true := by rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
        have hσi : σ.testBit i = true := (subMask_iff_testBit _ _).mp hsm i hi
        simp [hSi, hσi, evalAt_one]
    have hdiff_zero :
        add (substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (m &&& S))
            (if subMask (m &&& S) σ then one else zero) = zero := by
      apply eq_zero_of_evalAt_false; intro x
      rw [evalAt_add, hsub_eval]
      cases subMask (m &&& S) σ <;> simp [evalAt_one, evalAt_zero]
    calc substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (m &&& S)
        = add (substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (m &&& S)) zero :=
            (add_zero _).symm
      _ = add (substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (m &&& S))
              (add (if subMask (m &&& S) σ then one else zero) (if subMask (m &&& S) σ then one else zero)) := by
            rw [add_self]
      _ = add (add (substMono (fun v => if S.testBit v then (if σ.testBit v then one else zero) else Xv v) (m &&& S))
                   (if subMask (m &&& S) σ then one else zero))
              (if subMask (m &&& S) σ then one else zero) := (add_assoc _ _ _).symm
      _ = if subMask (m &&& S) σ then one else zero := by rw [hdiff_zero, zero_add]
  rw [h2]
  cases subMask (m &&& S) σ <;> simp [mul_one, mul_zero]

theorem coef_empty_eq_substBit (S : Nat) (p : BPoly) : coef S 0 p = substBit S 0 p := by
  calc coef S 0 p
      = coef S 0 (sumList (p.terms.map X)) := by rw [← eq_sumList_X p]
    _ = sumList (p.terms.map fun m => coef S 0 (X m)) := by
          simp only [coef, linMap_sumList, List.map_map, Function.comp_def]
    _ = sumList (p.terms.map fun m => substBit S 0 (X m)) := by
          congr 1; apply List.map_congr_left; intro m _
          rw [coef_X, substBit_X]
          have h : subMask (m &&& S) 0 = ((m &&& S) == 0) := by
            rw [subMask, Nat.and_zero, beq_nat_comm]
          rw [h]
    _ = substBit S 0 (sumList (p.terms.map X)) := by
          simp only [substBit, subst_sumList, List.map_map, Function.comp_def]
    _ = substBit S 0 p := by rw [← eq_sumList_X p]

theorem subMask_zero_eq_beq (a : Nat) : subMask a 0 = (a == 0) := by
  rw [subMask, Nat.and_zero, beq_nat_comm]

theorem coef_single_eq_substBit (S v : Nat) (p : BPoly) :
    coef S (1 <<< v) p = add (substBit S 0 p) (substBit S (1 <<< v) p) := by
  calc coef S (1 <<< v) p
      = coef S (1 <<< v) (sumList (p.terms.map X)) := by rw [← eq_sumList_X p]
    _ = sumList (p.terms.map fun m => coef S (1 <<< v) (X m)) := by
          simp only [coef, linMap_sumList, List.map_map, Function.comp_def]
    _ = sumList (p.terms.map fun m => add (substBit S 0 (X m)) (substBit S (1 <<< v) (X m))) := by
          congr 1; apply List.map_congr_left; intro m _
          rw [coef_X, substBit_X, substBit_X, subMask_zero_eq_beq]
          generalize m &&& S = a
          by_cases ha0 : a = 0
          · subst ha0
            have hne : (0 : Nat) ≠ 1 <<< v := by
              intro heq
              have := congrArg (fun x => x.testBit v) heq
              rw [Nat.zero_testBit, testBit_one_shiftLeft] at this
              simp at this
            rw [beq_eq_false_iff_ne.mpr hne, nat_beq_self, subMask_zero]
            simp only [Bool.false_eq_true, ↓reduceIte, add_self]
          · have h0f : (a == 0) = false := beq_eq_false_iff_ne.mpr ha0
            rw [h0f]
            by_cases hav : a = 1 <<< v
            · subst hav
              rw [nat_beq_self, subMask_refl]
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            · have hvf : (a == 1 <<< v) = false := beq_eq_false_iff_ne.mpr hav
              have hsv : subMask a (1 <<< v) = false := by
                cases hc : subMask a (1 <<< v)
                · rfl
                · exfalso
                  have htb := (subMask_iff_testBit a (1 <<< v)).mp hc
                  cases hbit : a.testBit v
                  · apply ha0; apply Nat.eq_of_testBit_eq; intro i
                    cases hi : a.testBit i
                    · simp
                    · have hvi := testBit_one_shiftLeft_eq_true (htb i hi)
                      rw [← hvi, hbit] at hi; cases hi
                  · apply hav; apply Nat.eq_of_testBit_eq; intro i
                    rw [testBit_one_shiftLeft]
                    by_cases hvi : v = i
                    · subst hvi; simp [hbit]
                    · simp only [decide_eq_false hvi]
                      cases hi : a.testBit i
                      · rfl
                      · exact absurd (testBit_one_shiftLeft_eq_true (htb i hi)) hvi
              rw [hvf, hsv]
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    _ = add (substBit S 0 (sumList (p.terms.map X))) (substBit S (1 <<< v) (sumList (p.terms.map X))) := by
          rw [sumList_map_add]
          simp only [substBit, subst_sumList, List.map_map, Function.comp_def]
    _ = add (substBit S 0 p) (substBit S (1 <<< v) p) := by rw [← eq_sumList_X p]

theorem coef_pair_eq_substBit {S v w : Nat} (hvw : v ≠ w) (p : BPoly) :
    coef S ((1 <<< v) ||| (1 <<< w)) p =
      add (add (substBit S 0 p) (substBit S (1 <<< v) p))
          (add (substBit S (1 <<< w) p) (substBit S ((1 <<< v) ||| (1 <<< w)) p)) := by
  calc coef S ((1 <<< v) ||| (1 <<< w)) p
      = coef S ((1 <<< v) ||| (1 <<< w)) (sumList (p.terms.map X)) := by rw [← eq_sumList_X p]
    _ = sumList (p.terms.map fun m => coef S ((1 <<< v) ||| (1 <<< w)) (X m)) := by
          simp only [coef, linMap_sumList, List.map_map, Function.comp_def]
    _ = sumList (p.terms.map fun m =>
          add (add (substBit S 0 (X m)) (substBit S (1 <<< v) (X m)))
              (add (substBit S (1 <<< w) (X m)) (substBit S ((1 <<< v) ||| (1 <<< w)) (X m)))) := by
          congr 1; apply List.map_congr_left; intro m _
          rw [coef_X, substBit_X, substBit_X, substBit_X, substBit_X, subMask_zero_eq_beq]
          generalize m &&& S = a
          by_cases hsub : subMask a ((1 <<< v) ||| (1 <<< w)) = true
          · have htb := (subMask_iff_testBit a ((1 <<< v) ||| (1 <<< w))).mp hsub
            have hbit_only : ∀ i, a.testBit i = true → i = v ∨ i = w := by
              intro i hi
              have h1 := htb i hi
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft, Bool.or_eq_true,
                  decide_eq_true_eq, decide_eq_true_eq] at h1
              rcases h1 with h1 | h2
              · exact Or.inl h1.symm
              · exact Or.inr h2.symm
            cases hv : a.testBit v <;> cases hw : a.testBit w
            · have ha0 : a = 0 := by
                apply Nat.eq_of_testBit_eq; intro i
                cases hi : a.testBit i
                · simp
                · rcases hbit_only i hi with rfl | rfl
                  · rw [hv] at hi; cases hi
                  · rw [hw] at hi; cases hi
              subst ha0
              have hne : (0 : Nat) ≠ (1 <<< v) ||| (1 <<< w) := by
                intro heq
                have := congrArg (fun x => x.testBit v) heq
                rw [Nat.zero_testBit, Nat.testBit_or, testBit_one_shiftLeft] at this
                simp at this
              rw [beq_eq_false_iff_ne.mpr hne, nat_beq_self, subMask_zero, subMask_zero, subMask_zero]
              simp only [Bool.false_eq_true, ↓reduceIte, add_self]
            · have haw : a = 1 <<< w := by
                apply Nat.eq_of_testBit_eq; intro i
                rw [testBit_one_shiftLeft]
                by_cases hwi : w = i
                · subst hwi; simp [hw]
                · simp only [decide_eq_false hwi]
                  cases hi : a.testBit i
                  · rfl
                  · rcases hbit_only i hi with rfl | rfl
                    · rw [hv] at hi; cases hi
                    · exact absurd rfl hwi
              subst haw
              have hne : (1 <<< w) ≠ (1 <<< v) ||| (1 <<< w) := by
                intro heq
                have := congrArg (fun x => x.testBit v) heq
                rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
                simp [Ne.symm hvw] at this
              have h0f : ((1 <<< w) == 0) = false := beq_eq_false_iff_ne.mpr (by
                intro heq; have := congrArg (fun x => x.testBit w) heq
                rw [testBit_one_shiftLeft, Nat.zero_testBit] at this; simp at this)
              have hsv : subMask (1 <<< w) (1 <<< v) = false := by
                cases hc : subMask (1 <<< w) (1 <<< v)
                · rfl
                · have h1 := (subMask_iff_testBit _ _).mp hc w (by rw [testBit_one_shiftLeft]; simp)
                  exact absurd (testBit_one_shiftLeft_eq_true h1) hvw
              rw [beq_eq_false_iff_ne.mpr hne, h0f, hsv, subMask_refl, hsub]
              simp only [Bool.false_eq_true, ↓reduceIte, add_self]
            · have hav : a = 1 <<< v := by
                apply Nat.eq_of_testBit_eq; intro i
                rw [testBit_one_shiftLeft]
                by_cases hvi : v = i
                · subst hvi; simp [hv]
                · simp only [decide_eq_false hvi]
                  cases hi : a.testBit i
                  · rfl
                  · rcases hbit_only i hi with rfl | rfl
                    · exact absurd rfl hvi
                    · rw [hw] at hi; cases hi
              subst hav
              have hne : (1 <<< v) ≠ (1 <<< v) ||| (1 <<< w) := by
                intro heq
                have := congrArg (fun x => x.testBit w) heq
                rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
                simp [hvw] at this
              have h0f : ((1 <<< v) == 0) = false := beq_eq_false_iff_ne.mpr (by
                intro heq; have := congrArg (fun x => x.testBit v) heq
                rw [testBit_one_shiftLeft, Nat.zero_testBit] at this; simp at this)
              have hsw : subMask (1 <<< v) (1 <<< w) = false := by
                cases hc : subMask (1 <<< v) (1 <<< w)
                · rfl
                · have h1 := (subMask_iff_testBit _ _).mp hc v (by rw [testBit_one_shiftLeft]; simp)
                  exact absurd (testBit_one_shiftLeft_eq_true h1).symm hvw
              rw [beq_eq_false_iff_ne.mpr hne, h0f, subMask_refl, hsw, hsub]
              simp only [Bool.false_eq_true, ↓reduceIte, add_self]
            · have havw : a = (1 <<< v) ||| (1 <<< w) := by
                apply Nat.eq_of_testBit_eq; intro i
                rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
                by_cases hvi : v = i
                · subst hvi; simp [hv]
                · by_cases hwi : w = i
                  · subst hwi; simp [hw]
                  · simp only [decide_eq_false hvi, decide_eq_false hwi, Bool.or_false]
                    cases hi : a.testBit i
                    · rfl
                    · rcases hbit_only i hi with rfl | rfl
                      · exact absurd rfl hvi
                      · exact absurd rfl hwi
              subst havw
              have h0f : (((1 <<< v) ||| (1 <<< w)) == 0) = false := beq_eq_false_iff_ne.mpr (by
                intro heq; have := congrArg (fun x => x.testBit v) heq
                rw [Nat.testBit_or, testBit_one_shiftLeft, Nat.zero_testBit] at this; simp at this)
              have hsv : subMask ((1 <<< v) ||| (1 <<< w)) (1 <<< v) = false := by
                cases hc : subMask ((1 <<< v) ||| (1 <<< w)) (1 <<< v)
                · rfl
                · have h1 := (subMask_iff_testBit _ _).mp hc w (by rw [Nat.testBit_or, testBit_one_shiftLeft]; simp)
                  exact absurd (testBit_one_shiftLeft_eq_true h1) hvw
              have hsw : subMask ((1 <<< v) ||| (1 <<< w)) (1 <<< w) = false := by
                cases hc : subMask ((1 <<< v) ||| (1 <<< w)) (1 <<< w)
                · rfl
                · have h1 := (subMask_iff_testBit _ _).mp hc v (by rw [Nat.testBit_or, testBit_one_shiftLeft]; simp)
                  exact absurd (testBit_one_shiftLeft_eq_true h1).symm hvw
              rw [nat_beq_self, h0f, hsv, hsw, subMask_refl]
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          · have hsubf : subMask a ((1 <<< v) ||| (1 <<< w)) = false := by
              cases hc : subMask a ((1 <<< v) ||| (1 <<< w))
              · rfl
              · exact absurd hc hsub
            have hne : a ≠ (1 <<< v) ||| (1 <<< w) := fun heq => by rw [heq, subMask_refl] at hsubf; cases hsubf
            have h0f : (a == 0) = false := by
              rw [← subMask_zero_eq_beq]
              cases hc : subMask a 0
              · rfl
              · exfalso
                have := subMask_trans hc (subMask_zero ((1 <<< v) ||| (1 <<< w)))
                rw [this] at hsubf; cases hsubf
            have hsv : subMask a (1 <<< v) = false := by
              cases hc : subMask a (1 <<< v)
              · rfl
              · exfalso
                have := subMask_trans hc (subMask_lor_left (1 <<< v) (1 <<< w))
                rw [this] at hsubf; cases hsubf
            have hsw : subMask a (1 <<< w) = false := by
              cases hc : subMask a (1 <<< w)
              · rfl
              · exfalso
                have := subMask_trans hc (subMask_lor_right (1 <<< v) (1 <<< w))
                rw [this] at hsubf; cases hsubf
            rw [beq_eq_false_iff_ne.mpr hne, h0f, hsv, hsw, hsubf]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    _ = add (add (substBit S 0 (sumList (p.terms.map X))) (substBit S (1 <<< v) (sumList (p.terms.map X))))
            (add (substBit S (1 <<< w) (sumList (p.terms.map X))) (substBit S ((1 <<< v) ||| (1 <<< w)) (sumList (p.terms.map X)))) := by
          rw [sumList_map_add, sumList_map_add, sumList_map_add]
          simp only [substBit, subst_sumList, List.map_map, Function.comp_def]
    _ = add (add (substBit S 0 p) (substBit S (1 <<< v) p))
            (add (substBit S (1 <<< w) p) (substBit S ((1 <<< v) ||| (1 <<< w)) p)) := by
          rw [← eq_sumList_X p]

/-! ### Structurally Recursive Kernel Evaluators (`degFast`, `substFast`, `sumLog`) -/

def degFast (nbits : Nat) (p : BPoly) : Nat :=
  p.terms.foldr (fun m acc => max (bitCount nbits m) acc) 0

theorem degFast_eq (nbits : Nat) (p : BPoly) (h : ∀ m ∈ p.terms, m < 2 ^ nbits) :
    p.degFast nbits = p.deg := by
  unfold degFast deg
  suffices ∀ l : List Nat, (∀ m ∈ l, m < 2 ^ nbits) →
      l.foldr (fun m acc => max (bitCount nbits m) acc) 0 = l.foldr (fun m acc => max (monoDeg m) acc) 0 from
    this p.terms h
  intro l hl
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rw [bitCount_eq_monoDeg nbits a (hl a (List.mem_cons_self ..)),
        ih fun m hm => hl m (List.mem_cons_of_mem _ hm)]

def mergeXorAux (x : Nat) (xs : List Nat) (rec : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys =>
    if x < y then x :: rec (y :: ys)
    else if y < x then y :: mergeXorAux x xs rec ys
    else rec ys

def mergeXor : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeXorAux x xs (mergeXor xs) ys

theorem mergeXor_sorted_and_gt :
    ∀ (xs ys : List Nat), isSorted xs = true → isSorted ys = true →
      isSorted (mergeXor xs ys) = true ∧
      ∀ k, (∀ a ∈ xs, k < a) → (∀ b ∈ ys, k < b) → ∀ c ∈ mergeXor xs ys, k < c
  | [], ys, _, hy => ⟨hy, fun _ _ hb c hc => hb c hc⟩
  | x :: xs, ys, hx, hy => by
    have hx_tail : isSorted xs = true := isSorted_tail hx
    have hx_gt : ∀ a ∈ xs, x < a := isSorted_lt_all hx
    have ih := fun ys' hy' => mergeXor_sorted_and_gt xs ys' hx_tail hy'
    suffices ∀ zs, isSorted zs = true →
        isSorted (mergeXorAux x xs (mergeXor xs) zs) = true ∧
        ∀ k, k < x → (∀ a ∈ xs, k < a) → (∀ b ∈ zs, k < b) →
          ∀ c ∈ mergeXorAux x xs (mergeXor xs) zs, k < c by
      have hres := this ys hy
      refine ⟨hres.1, fun k hkx hky c hc =>
        hres.2 k (hkx x (List.mem_cons_self ..)) (fun a ha => hkx a (List.mem_cons_of_mem _ ha)) hky c hc⟩
    intro zs
    induction zs with
    | nil =>
      intro _
      refine ⟨hx, fun k hkx hxs _ c hc => ?_⟩
      cases hc with
      | head => exact hkx
      | tail _ h => exact hxs c h
    | cons y ys' ihz =>
      intro hzs
      have hy_tail : isSorted ys' = true := isSorted_tail hzs
      have hy_gt : ∀ b ∈ ys', y < b := isSorted_lt_all hzs
      simp only [mergeXorAux]
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte]
        have hrec := ih (y :: ys') hzs
        have hall_gt_x : ∀ c ∈ mergeXor xs (y :: ys'), x < c :=
          hrec.2 x hx_gt (fun b hb => by
            cases hb with
            | head => exact hxy
            | tail _ h => exact Nat.lt_trans hxy (hy_gt b h))
        refine ⟨isSorted_cons_of_lt_all hrec.1 hall_gt_x, fun k hkx hxs hys c hc => ?_⟩
        cases hc with
        | head => exact hkx
        | tail _ h => exact hrec.2 k hxs hys c h
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ↓reduceIte]
          have hrec := ihz hy_tail
          have hall_gt_y : ∀ c ∈ mergeXorAux x xs (mergeXor xs) ys', y < c :=
            hrec.2 y hyx (fun a ha => Nat.lt_trans hyx (hx_gt a ha)) hy_gt
          refine ⟨isSorted_cons_of_lt_all hrec.1 hall_gt_y, fun k hkx hxs hys c hc => ?_⟩
          cases hc with
          | head => exact hys y (List.mem_cons_self ..)
          | tail _ h => exact hrec.2 k hkx hxs (fun b hb => hys b (List.mem_cons_of_mem _ hb)) c h
        · simp only [hxy, hyx, ↓reduceIte]
          have hrec := ih ys' hy_tail
          exact ⟨hrec.1, fun k _ hxs hys c hc => hrec.2 k hxs (fun b hb => hys b (List.mem_cons_of_mem _ hb)) c hc⟩

theorem mergeXor_contains :
    ∀ (xs ys : List Nat) (m : Nat), isSorted xs = true → isSorted ys = true →
      (mergeXor xs ys).contains m = xor (xs.contains m) (ys.contains m)
  | [], ys, m, _, _ => by rw [mergeXor, List.contains_nil, Bool.false_xor]
  | x :: xs, ys, m, hx, hy => by
    have hx_tail : isSorted xs = true := isSorted_tail hx
    have hx_gt : ∀ a ∈ xs, x < a := isSorted_lt_all hx
    have hx_not : xs.contains x = false := by
      cases hc : xs.contains x
      · rfl
      · exact absurd (hx_gt x ((contains_eq_true_iff xs x).mp hc)) (Nat.lt_irrefl x)
    induction ys with
    | nil => rw [mergeXor, mergeXorAux, List.contains_nil, Bool.xor_false]
    | cons y ys' ihy =>
      have hy_tail : isSorted ys' = true := isSorted_tail hy
      have hy_gt : ∀ b ∈ ys', y < b := isSorted_lt_all hy
      have hy_not : ys'.contains y = false := by
        cases hc : ys'.contains y
        · rfl
        · exact absurd (hy_gt y ((contains_eq_true_iff ys' y).mp hc)) (Nat.lt_irrefl y)
      simp only [mergeXor, mergeXorAux]
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte]
        have hrec := mergeXor_contains xs (y :: ys') m hx_tail hy
        rw [List.contains_cons, List.contains_cons]
        by_cases hmx : m = x
        · subst hmx
          have hy_not_m : (y :: ys').contains m = false := by
            cases hc : (y :: ys').contains m
            · rfl
            · have hm := (contains_eq_true_iff (y :: ys') m).mp hc
              cases hm with
              | head => exact absurd hxy (Nat.lt_irrefl m)
              | tail _ h => exact absurd (Nat.lt_trans hxy (hy_gt m h)) (Nat.lt_irrefl m)
          rw [nat_beq_self, Bool.true_or, Bool.true_or, hy_not_m]; rfl
        · rw [beq_eq_false_iff_ne.mpr hmx, Bool.false_or, Bool.false_or]
          exact hrec
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ↓reduceIte]
          have hrec : (mergeXorAux x xs (mergeXor xs) ys').contains m = xor ((x :: xs).contains m) (ys'.contains m) :=
            ihy hy_tail
          rw [List.contains_cons, List.contains_cons (a := y)]
          by_cases hmy : m = y
          · rw [hmy]
            have hx_not_y : (x :: xs).contains y = false := by
              cases hc : (x :: xs).contains y
              · rfl
              · have hm := (contains_eq_true_iff (x :: xs) y).mp hc
                cases hm with
                | head => exact absurd hyx (Nat.lt_irrefl _)
                | tail _ h => exact absurd (Nat.lt_trans hyx (hx_gt _ h)) (Nat.lt_irrefl _)
            rw [nat_beq_self, Bool.true_or, Bool.true_or, hx_not_y]; rfl
          · rw [beq_eq_false_iff_ne.mpr hmy, Bool.false_or, Bool.false_or]
            exact hrec
        · have hxy_eq : x = y := by omega
          subst hxy_eq
          simp only [hxy, ↓reduceIte]
          have hrec := mergeXor_contains xs ys' m hx_tail hy_tail
          rw [List.contains_cons, List.contains_cons]
          by_cases hmx : m = x
          · subst hmx
            rw [nat_beq_self, Bool.true_or, Bool.true_or, hrec, hx_not, hy_not]; rfl
          · rw [beq_eq_false_iff_ne.mpr hmx, Bool.false_or, Bool.false_or]
            exact hrec

def addFast (p q : BPoly) : BPoly :=
  ⟨mergeXor p.terms q.terms, (mergeXor_sorted_and_gt p.terms q.terms p.sorted q.sorted).1⟩

theorem addFast_eq (p q : BPoly) : addFast p q = add p q := by
  apply ext; intro m
  rw [has_add]
  exact mergeXor_contains p.terms q.terms m p.sorted q.sorted

def sumPairs : List BPoly → List BPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => addFast p q :: sumPairs rest

theorem sumList_sumPairs : ∀ ps : List BPoly, sumList (sumPairs ps) = sumList ps
  | [] => rfl
  | [p] => rfl
  | p :: q :: rest => by
    simp only [sumPairs, sumList, addFast_eq, sumList_sumPairs rest, add_assoc]

def sumLog : Nat → List BPoly → BPoly
  | 0, ps => sumList ps
  | fuel + 1, ps =>
    match ps with
    | [] => zero
    | [p] => p
    | _ => sumLog fuel (sumPairs ps)

theorem sumLog_eq : ∀ (fuel : Nat) (ps : List BPoly), sumLog fuel ps = sumList ps
  | 0, _ => rfl
  | fuel + 1, [] => rfl
  | fuel + 1, [p] => by simp [sumLog, sumList, add_zero]
  | fuel + 1, p :: q :: rest => by
    simp only [sumLog]
    exact (sumLog_eq fuel (sumPairs (p :: q :: rest))).trans (sumList_sumPairs (p :: q :: rest))

def mulMonoFast (a : Nat) (q : BPoly) : BPoly :=
  sumLog 10 (q.terms.map fun b => X (a ||| b))

theorem mulMonoFast_eq (a : Nat) (q : BPoly) : mulMonoFast a q = mul (X a) q := by
  unfold mulMonoFast mul linMap mulMono
  rw [sumLog_eq]
  simp [X, sumList, add_zero, linMap]

def mulFast (p q : BPoly) : BPoly :=
  sumLog 10 (p.terms.map fun a => mulMonoFast a q)

theorem mulFast_eq (p q : BPoly) : mulFast p q = mul p q := by
  unfold mulFast
  rw [sumLog_eq]
  have hm : (p.terms.map fun a => mulMonoFast a q) = p.terms.map fun a => mulMono a q := by
    apply List.map_congr_left; intro a _
    unfold mulMonoFast mulMono linMap
    exact sumLog_eq 10 _
  rw [hm]; rfl

def substMonoFast : Nat → (Nat → BPoly) → Nat → Nat → BPoly
  | 0, _, _, _ => one
  | r + 1, τ, k, m =>
    let rest := substMonoFast r τ (k + 1) (m / 2)
    if m % 2 = 1 then mulFast (τ k) rest else rest

theorem substMonoFast_eq : ∀ (nbits : Nat) (τ : Nat → BPoly) (k m : Nat),
    m < 2 ^ nbits → substMonoFast nbits τ k m = substMonoAux τ k m
  | 0, τ, k, m, hm => by
    have hm0 : m = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hm0; rw [substMonoFast, substMonoAux_zero]
  | r + 1, τ, k, m, hm => by
    cases m with
    | zero =>
      simp only [substMonoFast, Nat.zero_div, Nat.zero_mod, show ¬ (0 = 1) by omega, ↓reduceIte,
        substMonoAux_zero]
      exact (substMonoFast_eq r τ (k + 1) 0 (Nat.two_pow_pos r)).trans (substMonoAux_zero τ (k + 1))
    | succ m' =>
      have hdiv : (m' + 1) / 2 < 2 ^ r := by
        rw [Nat.pow_succ] at hm; omega
      rw [substMonoFast, substMonoAux_succ, substMonoFast_eq r τ (k + 1) ((m' + 1) / 2) hdiv]
      simp only [mulFast_eq]

def substFast (nbits : Nat) (τ : Nat → BPoly) (p : BPoly) : BPoly :=
  sumLog 10 (p.terms.map (substMonoFast nbits τ 0))

theorem substFast_eq {nbits : Nat} {τ : Nat → BPoly} {p : BPoly}
    (h : p.terms.all (fun m => decide (m < 2 ^ nbits)) = true) :
    substFast nbits τ p = subst τ p := by
  unfold substFast subst linMap
  rw [sumLog_eq]
  congr 1; apply List.map_congr_left; intro m hm
  exact substMonoFast_eq nbits τ 0 m (decide_eq_true_eq.mp (List.all_eq_true.mp h m hm))

end BPoly

/-! ## Section 2: Extended Nullstellensatz Model & Row Calculus -/

structure Gen where
  poly : BPoly
  charge : Nat
  deriving DecidableEq

structure Block where
  args : List BPoly
  sel : List (List Nat)

def listMask (vs : List Nat) : Nat := vs.foldr (fun v acc => acc ||| (1 <<< v)) 0

theorem listMask_nil : listMask [] = 0 := rfl
theorem listMask_cons (v : Nat) (vs : List Nat) : listMask (v :: vs) = listMask vs ||| (1 <<< v) := rfl
theorem listMask_append (xs ys : List Nat) : listMask (xs ++ ys) = listMask xs ||| listMask ys := by
  induction xs with
  | nil => simp [listMask]
  | cons a rest ih =>
    simp only [List.cons_append, listMask_cons, ih]
    rw [Nat.or_assoc, Nat.or_comm (listMask ys) (1 <<< a), ← Nat.or_assoc]

theorem testBit_listMask_iff (vs : List Nat) (w : Nat) :
    (listMask vs).testBit w = true ↔ w ∈ vs := by
  induction vs with
  | nil => simp [listMask]
  | cons v rest ih =>
    simp only [listMask_cons, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons, ih]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h

namespace Block

def h (B : Block) : Nat := B.sel.length

def selectors (B : Block) : Nat := listMask B.sel.flatten

def argDeg (B : Block) : Nat := (B.args.map BPoly.deg).foldr max 0

def selSum (B : Block) (u : Nat) : BPoly :=
  BPoly.sumList (((B.sel.getD u []).zip B.args).map fun rg => BPoly.mul (BPoly.Xv rg.1) rg.2)

def factor (B : Block) : BPoly :=
  BPoly.prodList ((List.range B.h).map fun u => BPoly.add BPoly.one (B.selSum u))

def companions (B : Block) : List Gen :=
  B.args.map fun g => ⟨BPoly.mul g B.factor, g.deg + B.h * (B.argDeg + 1)⟩

def argsBounded (nbits : Nat) (B : Block) : Bool :=
  B.args.all fun p => p.terms.all fun m => decide (m < 2 ^ nbits)

def argDegFast (nbits : Nat) (B : Block) : Nat :=
  (B.args.map (BPoly.degFast nbits)).foldr max 0

def companionsFast (nbits : Nat) (B : Block) : List Gen :=
  let fac := BPoly.prodList ((List.range B.h).map fun u =>
    BPoly.addFast BPoly.one (BPoly.sumLog 10 (((B.sel.getD u []).zip B.args).map fun rg =>
      BPoly.mulMonoFast (1 <<< rg.1) rg.2)))
  B.args.map fun g => ⟨BPoly.mulFast g fac, g.degFast nbits + B.h * (B.argDegFast nbits + 1)⟩

theorem argDegFast_eq {nbits : Nat} {B : Block} (h : B.argsBounded nbits = true) :
    B.argDegFast nbits = B.argDeg := by
  unfold argDegFast argDeg
  congr 1; apply List.map_congr_left; intro p hp
  exact BPoly.degFast_eq nbits p fun m hm =>
    decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h p hp) m hm)

theorem companionsFast_eq {nbits : Nat} {B : Block} (h : B.argsBounded nbits = true) :
    B.companionsFast nbits = B.companions := by
  unfold companionsFast companions
  have hfac : BPoly.prodList ((List.range B.h).map fun u =>
      BPoly.addFast BPoly.one (BPoly.sumLog 10 (((B.sel.getD u []).zip B.args).map fun rg =>
        BPoly.mulMonoFast (1 <<< rg.1) rg.2))) = B.factor := by
    unfold factor selSum
    congr 1; apply List.map_congr_left; intro u _
    rw [BPoly.addFast_eq, BPoly.sumLog_eq]
    congr 1; congr 1; apply List.map_congr_left; intro rg _
    exact BPoly.mulMonoFast_eq (1 <<< rg.1) rg.2
  rw [hfac, argDegFast_eq h]
  apply List.map_congr_left; intro g hg
  rw [BPoly.mulFast_eq, BPoly.degFast_eq nbits g fun m hm =>
    decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h g hg) m hm)]

end Block

structure Package where
  blocks : List Block

namespace Package

def empty : Package := ⟨[]⟩
def sel (E : Package) : Nat := listMask (E.blocks.flatMap fun B => B.sel.flatten)
def gens (E : Package) : List Gen := E.blocks.flatMap Block.companions
def argsBounded (nbits : Nat) (E : Package) : Bool := E.blocks.all (Block.argsBounded nbits)
def gensFast (nbits : Nat) (E : Package) : List Gen := E.blocks.flatMap (Block.companionsFast nbits)
def union (E1 E2 : Package) : Package := ⟨E1.blocks ++ E2.blocks⟩

theorem gensFast_eq {nbits : Nat} {E : Package} (h : E.argsBounded nbits = true) :
    E.gensFast nbits = E.gens := by
  unfold gensFast gens
  have hcongr : ∀ (bs : List Block), (∀ B ∈ bs, B.argsBounded nbits = true) →
      bs.flatMap (Block.companionsFast nbits) = bs.flatMap Block.companions := by
    intro bs hbs
    induction bs with
    | nil => rfl
    | cons B rest ih =>
      simp only [List.flatMap_cons]
      rw [Block.companionsFast_eq (hbs B (List.mem_cons_self ..)),
          ih fun C hC => hbs C (List.mem_cons_of_mem _ hC)]
  exact hcongr E.blocks fun B hB => List.all_eq_true.mp h B hB

def unionList : List Package → Package
  | [] => empty
  | E :: rest => E.union (unionList rest)

theorem sel_empty : empty.sel = 0 := rfl
theorem gens_empty : empty.gens = [] := rfl
theorem sel_union (E1 E2 : Package) : (E1.union E2).sel = E1.sel ||| E2.sel := by
  simp [union, sel, List.flatMap_append, listMask_append]
theorem gens_union (E1 E2 : Package) : (E1.union E2).gens = E1.gens ++ E2.gens := by
  simp [union, gens, List.flatMap_append]

def GensIn (old : Nat) (E : Package) : Prop :=
  ∀ g ∈ E.gens, g.poly.VarsIn (old ||| E.sel)

end Package

/-- Admitted row span `W D G U`: the `F_2`-span of `X m * f.poly` with `f ∈ G`, `m ⊆ U`, `|m| + f.charge ≤ D`. -/
inductive W (D : Nat) (G : List Gen) (U : Nat) : BPoly → Prop where
  | zero : W D G U BPoly.zero
  | row (f : Gen) (hf : f ∈ G) (m : Nat) (hm : subMask m U = true)
      (hd : monoDeg m + f.charge ≤ D) : W D G U (BPoly.mul (BPoly.X m) f.poly)
  | add {p q : BPoly} (hp : W D G U p) (hq : W D G U q) : W D G U (BPoly.add p q)

def R (old D : Nat) (F : List Gen) (p : BPoly) : Prop := W D F old p
def Wext (old D : Nat) (F : List Gen) (E : Package) (p : BPoly) : Prop := W D (F ++ E.gens) (old ||| E.sel) p
def C (old D : Nat) (F : List Gen) (E : Package) (p : BPoly) : Prop := Wext old D F E p ∧ p.VarsIn old
def HasExtRefutation (old D : Nat) (F : List Gen) (E : Package) : Prop := C old D F E BPoly.one

theorem W_sumList {D : Nat} {G : List Gen} {U : Nat} {ps : List BPoly}
    (h : ∀ p ∈ ps, W D G U p) : W D G U (BPoly.sumList ps) := by
  induction ps with
  | nil => exact W.zero
  | cons p rest ih =>
    exact W.add (h p (List.mem_cons_self ..)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem W_mono_D {D1 D2 : Nat} (hD : D1 ≤ D2) {G : List Gen} {U : Nat} {p : BPoly}
    (hp : W D1 G U p) : W D2 G U p := by
  induction hp with
  | zero => exact W.zero
  | row f hf m hm hd => exact W.row f hf m hm (Nat.le_trans hd hD)
  | add _ _ ih1 ih2 => exact W.add ih1 ih2

theorem W_mono_G {D : Nat} {G1 G2 : List Gen} (hG : ∀ f ∈ G1, f ∈ G2) {U : Nat} {p : BPoly}
    (hp : W D G1 U p) : W D G2 U p := by
  induction hp with
  | zero => exact W.zero
  | row f hf m hm hd => exact W.row f (hG f hf) m hm hd
  | add _ _ ih1 ih2 => exact W.add ih1 ih2

theorem W_mono_U {D : Nat} {G : List Gen} {U1 U2 : Nat} (hU : subMask U1 U2 = true) {p : BPoly}
    (hp : W D G U1 p) : W D G U2 p := by
  induction hp with
  | zero => exact W.zero
  | row f hf m hm hd => exact W.row f hf m (subMask_trans hm hU) hd
  | add _ _ ih1 ih2 => exact W.add ih1 ih2

theorem W_zero_gen {D : Nat} {G : List Gen} {U : Nat} {f : Gen} (h0 : f.poly = BPoly.zero) (m : Nat) :
    W D G U (BPoly.mul (BPoly.X m) f.poly) := by
  rw [h0, BPoly.mul_zero]; exact W.zero

/-- Row Calculus Lemma 1(b): multiplying an element of `W_D` by `a` of degree `≤ k` lands in `W_{D+k}`. -/
theorem mul_mem_W {D k : Nat} {G : List Gen} {U : Nat} {a p : BPoly}
    (hdeg : a.DegLE k) (hvars : a.VarsIn U) (hp : W D G U p) : W (D + k) G U (BPoly.mul a p) := by
  induction hp with
  | zero => rw [BPoly.mul_zero]; exact W.zero
  | row f hf m hm hd =>
    rw [BPoly.eq_sumList_X a, BPoly.sumList_mul, List.map_map]
    apply W_sumList; intro q hq
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hq
    dsimp only [Function.comp_def]
    rw [← BPoly.mul_assoc, BPoly.mul_X_X]
    refine W.row f hf (n ||| m) (subMask_lor (hvars n hn) hm) ?_
    have h1 := monoDeg_lor_le n m
    have h2 := hdeg n hn
    omega
  | add _ _ ih1 ih2 => rw [BPoly.mul_add]; exact W.add ih1 ih2

theorem R_le_C {old D : Nat} {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old) (E : Package)
    {p : BPoly} (hp : R old D F p) : C old D F E p := by
  refine ⟨W_mono_U (subMask_lor_left old E.sel) (W_mono_G (fun f hf => List.mem_append_left _ hf) hp), ?_⟩
  induction hp with
  | zero => exact BPoly.varsIn_zero old
  | row f hf m hm _ => exact (BPoly.varsIn_X hm).mul (hF f hf)
  | add _ _ ih1 ih2 => exact ih1.add ih2

theorem C_mono {old D : Nat} {F : List Gen} {E1 E2 : Package}
    (hg : ∀ g ∈ E1.gens, g ∈ E2.gens) (hs : subMask E1.sel E2.sel = true)
    {p : BPoly} (hp : C old D F E1 p) : C old D F E2 p := by
  refine ⟨W_mono_U ?_ (W_mono_G ?_ hp.1), hp.2⟩
  · exact subMask_lor (subMask_lor_left old E2.sel) (subMask_trans hs (subMask_lor_right old E2.sel))
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (hg f h)

theorem R_eq_Wext_empty (old D : Nat) (F : List Gen) (p : BPoly) :
    R old D F p ↔ Wext old D F Package.empty p := by
  simp [R, Wext, Package.gens_empty, Package.sel_empty]

theorem W_append_split {D : Nat} {G L : List Gen} {U : Nat} {p : BPoly}
    (hp : W D (G ++ L) U p) : ∃ P Q, W D G U P ∧ W D L U Q ∧ p = BPoly.add P Q := by
  induction hp with
  | zero => exact ⟨BPoly.zero, BPoly.zero, W.zero, W.zero, (BPoly.add_zero _).symm⟩
  | row f hf m hm hd =>
    rcases List.mem_append.mp hf with h | h
    · exact ⟨BPoly.mul (BPoly.X m) f.poly, BPoly.zero, W.row f h m hm hd, W.zero, (BPoly.add_zero _).symm⟩
    · exact ⟨BPoly.zero, BPoly.mul (BPoly.X m) f.poly, W.zero, W.row f h m hm hd, (BPoly.zero_add _).symm⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨P1, Q1, hP1, hQ1, rfl⟩ := ih1
    obtain ⟨P2, Q2, hP2, hQ2, rfl⟩ := ih2
    refine ⟨BPoly.add P1 P2, BPoly.add Q1 Q2, W.add hP1 hP2, W.add hQ1 hQ2, ?_⟩
    rw [BPoly.add_assoc, ← BPoly.add_assoc Q1 P2 Q2, BPoly.add_comm Q1 P2, BPoly.add_assoc P2 Q1 Q2,
        ← BPoly.add_assoc]

/-- Row Calculus Lemma 2 (union-row decomposition): every element of `W_D(F, E1 ∪ E2)` decomposes
into sums of `X s2 * w` (`w ∈ W_{D-|s2|}(F, E1)`) and `X s1 * v` (`v ∈ W_{D-|s1|}(F, E2)`). -/
theorem W_union_decomp {old D : Nat} {F : List Gen} {E1 E2 : Package}
    (hS1 : disjMask old E1.sel = true) (hS2 : disjMask old E2.sel = true)
    (h12 : disjMask E1.sel E2.sel = true) {p : BPoly} (hp : Wext old D F (E1.union E2) p) :
    ∃ (ts1 ts2 : List (Nat × BPoly)),
      (∀ t ∈ ts1, subMask t.1 E2.sel = true ∧ monoDeg t.1 ≤ D ∧ Wext old (D - monoDeg t.1) F E1 t.2) ∧
      (∀ t ∈ ts2, subMask t.1 E1.sel = true ∧ monoDeg t.1 ≤ D ∧ Wext old (D - monoDeg t.1) F E2 t.2) ∧
      p = BPoly.add (BPoly.sumList (ts1.map fun t => BPoly.mul (BPoly.X t.1) t.2))
                    (BPoly.sumList (ts2.map fun t => BPoly.mul (BPoly.X t.1) t.2)) := by
  induction hp with
  | zero =>
    exact ⟨[], [], (fun _ h => nomatch h), (fun _ h => nomatch h), (BPoly.add_zero _).symm⟩
  | row f hf m hm hd =>
    rw [Package.sel_union] at hm
    rw [Package.gens_union, ← List.append_assoc] at hf
    have hdisj12 : (m &&& (old ||| E1.sel)) &&& (m &&& E2.sel) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
      cases h2 : E2.sel.testBit i
      · simp
      · have ho := (disjMask_iff_testBit old E2.sel).mp hS2 i
        have h1 := (disjMask_iff_testBit E1.sel E2.sel).mp h12 i
        cases ho' : old.testBit i
        · cases h1' : E1.sel.testBit i
          · simp
          · rw [h1 h1'] at h2; cases h2
        · rw [ho ho'] at h2; cases h2
    have hdisj21 : (m &&& (old ||| E2.sel)) &&& (m &&& E1.sel) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
      cases h1 : E1.sel.testBit i
      · simp
      · have ho := (disjMask_iff_testBit old E1.sel).mp hS1 i
        have h2 := (disjMask_iff_testBit E1.sel E2.sel).mp h12 i h1
        cases ho' : old.testBit i
        · simp [h2]
        · rw [ho ho'] at h1; cases h1
    have hsplit1 : (m &&& E2.sel) ||| (m &&& (old ||| E1.sel)) = m := by
      apply Nat.eq_of_testBit_eq; intro i
      have hsub := (subMask_iff_testBit m (old ||| (E1.sel ||| E2.sel))).mp hm i
      simp only [Nat.testBit_or, Nat.testBit_and] at hsub ⊢
      cases hm_i : m.testBit i
      · simp
      · have hbi := hsub hm_i
        cases h1 : old.testBit i <;> cases h2 : E1.sel.testBit i <;> cases h3 : E2.sel.testBit i <;>
          rw [h1, h2, h3] at hbi <;> first | rfl | cases hbi
    have hsplit2 : (m &&& E1.sel) ||| (m &&& (old ||| E2.sel)) = m := by
      apply Nat.eq_of_testBit_eq; intro i
      have hsub := (subMask_iff_testBit m (old ||| (E1.sel ||| E2.sel))).mp hm i
      simp only [Nat.testBit_or, Nat.testBit_and] at hsub ⊢
      cases hm_i : m.testBit i
      · simp
      · have hbi := hsub hm_i
        cases h1 : old.testBit i <;> cases h2 : E1.sel.testBit i <;> cases h3 : E2.sel.testBit i <;>
          rw [h1, h2, h3] at hbi <;> first | rfl | cases hbi
    rcases List.mem_append.mp hf with hf1 | hf2
    · let s2 := m &&& E2.sel
      let m1 := m &&& (old ||| E1.sel)
      have hdeg : monoDeg s2 + monoDeg m1 = monoDeg m := by
        rw [← monoDeg_lor_of_disj (by rw [Nat.and_comm]; exact hdisj12), hsplit1]
      refine ⟨[(s2, BPoly.mul (BPoly.X m1) f.poly)], [], ?_, (fun _ h => nomatch h), ?_⟩
      · intro t ht; simp only [List.mem_singleton] at ht; subst ht
        refine ⟨by rw [subMask_iff_testBit]; intro i hi; simp only [s2, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2,
                by dsimp only; omega, ?_⟩
        refine W.row f hf1 m1 ?_ (by dsimp only; omega)
        rw [subMask_iff_testBit]; intro i hi; simp only [m1, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
      · simp only [List.map_cons, List.map_nil, BPoly.sumList, BPoly.add_zero, ← BPoly.mul_assoc, BPoly.mul_X_X]
        dsimp only [s2, m1]; rw [hsplit1]
    · let s1 := m &&& E1.sel
      let m2 := m &&& (old ||| E2.sel)
      have hdeg : monoDeg s1 + monoDeg m2 = monoDeg m := by
        rw [← monoDeg_lor_of_disj (by rw [Nat.and_comm]; exact hdisj21), hsplit2]
      refine ⟨[], [(s1, BPoly.mul (BPoly.X m2) f.poly)], (fun _ h => nomatch h), ?_, ?_⟩
      · intro t ht; simp only [List.mem_singleton] at ht; subst ht
        refine ⟨by rw [subMask_iff_testBit]; intro i hi; simp only [s1, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2,
                by dsimp only; omega, ?_⟩
        refine W.row f (List.mem_append_right _ hf2) m2 ?_ (by dsimp only; omega)
        rw [subMask_iff_testBit]; intro i hi; simp only [m2, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
      · simp only [List.map_cons, List.map_nil, BPoly.sumList, BPoly.zero_add, BPoly.add_zero, ← BPoly.mul_assoc, BPoly.mul_X_X]
        dsimp only [s1, m2]; rw [hsplit2]
  | add _ _ ih1 ih2 =>
    obtain ⟨a1, b1, ha1, hb1, rfl⟩ := ih1
    obtain ⟨a2, b2, ha2, hb2, rfl⟩ := ih2
    refine ⟨a1 ++ a2, b1 ++ b2, ?_, ?_, ?_⟩
    · intro t ht; rcases List.mem_append.mp ht with h | h; exact ha1 t h; exact ha2 t h
    · intro t ht; rcases List.mem_append.mp ht with h | h; exact hb1 t h; exact hb2 t h
    · simp only [List.map_append, BPoly.sumList_append]
      rw [BPoly.add_assoc, ← BPoly.add_assoc (BPoly.sumList (b1.map _)), BPoly.add_comm (BPoly.sumList (b1.map _)),
          BPoly.add_assoc (BPoly.sumList (a2.map _)), ← BPoly.add_assoc]

/-- Target 1: Boolean ring laws, multilinear cube uniqueness, row calculus, and union-row decomposition. -/
theorem boolean_ring_and_row_calculus_foundations :
    (∀ p : BPoly, BPoly.mul p p = p ∧ BPoly.mul (BPoly.add BPoly.one p) p = BPoly.zero) ∧
    (∀ p : BPoly, (∀ x : Nat → Bool, BPoly.evalAt x p = false) → p = BPoly.zero) ∧
    (∀ D k G U a p, a.DegLE k → a.VarsIn U → W D G U p → W (D + k) G U (BPoly.mul a p)) ∧
    (∀ old D F E1 E2 p, disjMask old E1.sel = true → disjMask old E2.sel = true →
      disjMask E1.sel E2.sel = true → Wext old D F (E1.union E2) p →
      ∃ (ts1 ts2 : List (Nat × BPoly)),
        (∀ t ∈ ts1, subMask t.1 E2.sel = true ∧ monoDeg t.1 ≤ D ∧ Wext old (D - monoDeg t.1) F E1 t.2) ∧
        (∀ t ∈ ts2, subMask t.1 E1.sel = true ∧ monoDeg t.1 ≤ D ∧ Wext old (D - monoDeg t.1) F E2 t.2) ∧
        p = BPoly.add (BPoly.sumList (ts1.map fun t => BPoly.mul (BPoly.X t.1) t.2))
                      (BPoly.sumList (ts2.map fun t => BPoly.mul (BPoly.X t.1) t.2))) :=
  ⟨fun p => ⟨BPoly.mul_self p, BPoly.one_add_mul_self p⟩,
   fun _ h => BPoly.eq_zero_of_evalAt_false h,
   fun _ _ _ _ _ _ hd hv hp => mul_mem_W hd hv hp,
   fun _ _ _ _ _ _ h1 h2 h12 hp => W_union_decomp h1 h2 h12 hp⟩

/-! ## Section 3: Theorem A — Degree-Five Floor (`C_D(F, E) = R_D(F)` for `D ≤ 4`) -/

theorem BPoly.eq_of_evalAt {p q : BPoly} (h : ∀ x, BPoly.evalAt x p = BPoly.evalAt x q) : p = q := by
  have hz : BPoly.add p q = BPoly.zero :=
    BPoly.eq_zero_of_evalAt_false fun x => by rw [BPoly.evalAt_add, h x, xor_self_b]
  calc p = BPoly.add p BPoly.zero := (BPoly.add_zero p).symm
    _ = BPoly.add p (BPoly.add q q) := by rw [BPoly.add_self]
    _ = BPoly.add (BPoly.add p q) q := (BPoly.add_assoc p q q).symm
    _ = q := by rw [hz, BPoly.zero_add]

theorem list_rev_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l x, P l → P (l ++ [x])) : ∀ l, P l := by
  have hrev : ∀ xs : List α, P xs.reverse := by
    intro xs
    induction xs with
    | nil => exact hnil
    | cons a rest ih => rw [List.reverse_cons]; exact hsnoc rest.reverse a ih
  intro l
  simpa using hrev l.reverse

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    have ha : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hr : rest.Nodup := (List.nodup_cons.mp hnd).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simpa using hj)) ha
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simpa using hi)) ha
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hr (by simpa using hi) (by simpa using hj) heq)

theorem substBit_zero (S σ : Nat) : BPoly.substBit S σ BPoly.zero = BPoly.zero := rfl
theorem substBit_one (S σ : Nat) : BPoly.substBit S σ BPoly.one = BPoly.one := BPoly.subst_one _
theorem substBit_add (S σ : Nat) (p q : BPoly) :
    BPoly.substBit S σ (BPoly.add p q) = BPoly.add (BPoly.substBit S σ p) (BPoly.substBit S σ q) :=
  BPoly.subst_add _ p q
theorem substBit_mul (S σ : Nat) (p q : BPoly) :
    BPoly.substBit S σ (BPoly.mul p q) = BPoly.mul (BPoly.substBit S σ p) (BPoly.substBit S σ q) :=
  BPoly.subst_mul _ p q
theorem substBit_sumList (S σ : Nat) (ps : List BPoly) :
    BPoly.substBit S σ (BPoly.sumList ps) = BPoly.sumList (ps.map (BPoly.substBit S σ)) :=
  BPoly.subst_sumList _ ps
theorem substBit_smulBool (S σ : Nat) (c : Bool) (p : BPoly) :
    BPoly.substBit S σ (BPoly.smulBool c p) = BPoly.smulBool c (BPoly.substBit S σ p) :=
  BPoly.subst_smulBool _ c p

theorem substBit_varsIn_eq_self {U S : Nat} (hUS : disjMask U S = true) (σ : Nat)
    {p : BPoly} (hp : p.VarsIn U) : BPoly.substBit S σ p = p := by
  apply BPoly.subst_eq_self hp
  intro v hv
  have hSf := (disjMask_iff_testBit U S).mp hUS v hv
  simp [hSf]

theorem substBit_Xv_mem {S σ v : Nat} (h : S.testBit v = true) :
    BPoly.substBit S σ (BPoly.Xv v) = if σ.testBit v then BPoly.one else BPoly.zero := by
  simp [BPoly.substBit, BPoly.subst_Xv, h]

theorem substBit_mem_W {U S : Nat} (hUS : disjMask U S = true) (σ : Nat) {D : Nat} {G : List Gen}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) {p : BPoly} (hp : W D G (U ||| S) p) :
    W D G U (BPoly.substBit S σ p) := by
  induction hp with
  | zero => exact W.zero
  | row f hf m hm hd =>
    rw [substBit_mul, BPoly.substBit_X, substBit_varsIn_eq_self hUS σ (hG f hf)]
    split
    · refine W.row f hf (maskDiff m S) ?_ ?_
      · rw [subMask_iff_testBit]; intro i hi
        simp only [maskDiff, Nat.testBit_xor, Nat.testBit_and] at hi
        have hmi : m.testBit i = true := by
          cases h1 : m.testBit i <;> cases h2 : S.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
        have hSi : S.testBit i = false := by
          cases h1 : m.testBit i <;> cases h2 : S.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
        have hsub := (subMask_iff_testBit m (U ||| S)).mp hm i hmi
        rw [Nat.testBit_or, hSi, Bool.or_false] at hsub
        exact hsub
      · have hs := monoDeg_split m S; omega
    · rw [BPoly.zero_mul]; exact W.zero
  | add _ _ ih1 ih2 => rw [substBit_add]; exact W.add ih1 ih2

theorem coef_mem_W {U S : Nat} (hUS : disjMask U S = true) {D : Nat} {G : List Gen}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) (T : Nat) {p : BPoly} (hp : W D G (U ||| S) p) :
    W (D - monoDeg T) G U (BPoly.coef S T p) := by
  induction hp with
  | zero => exact W.zero
  | row f hf m hm hd =>
    have hcoeff_mul : BPoly.coef S T (BPoly.mul (BPoly.X m) f.poly) =
        if (m &&& S) == T then BPoly.mul (BPoly.X (maskDiff m S)) f.poly else BPoly.zero := by
      calc BPoly.coef S T (BPoly.mul (BPoly.X m) f.poly)
          = BPoly.coef S T (BPoly.mul (BPoly.X m) (BPoly.sumList (f.poly.terms.map BPoly.X))) := by
              rw [← BPoly.eq_sumList_X f.poly]
        _ = BPoly.sumList (f.poly.terms.map fun n => BPoly.coef S T (BPoly.X (m ||| n))) := by
              simp only [BPoly.mul_sumList, BPoly.coef, BPoly.linMap_sumList, List.map_map,
                Function.comp_def, BPoly.mul_X_X]
        _ = BPoly.sumList (f.poly.terms.map fun n =>
              if (m &&& S) == T then BPoly.X (maskDiff m S ||| n) else BPoly.zero) := by
              congr 1; apply List.map_congr_left; intro n hn
              rw [BPoly.coef_X]
              have hnS : n &&& S = 0 := land_eq_zero_of_sub_disj (hG f hf n hn) hUS
              have hland : (m ||| n) &&& S = m &&& S := by
                apply Nat.eq_of_testBit_eq; intro i
                have hni := congrArg (fun x => x.testBit i) hnS
                simp only [Nat.testBit_and, Nat.zero_testBit] at hni
                simp only [Nat.testBit_and, Nat.testBit_or]
                cases h1 : n.testBit i <;> cases h2 : S.testBit i <;> rw [h1, h2] at hni
                · simp
                · simp
                · simp
                · cases hni
              have hdiff : maskDiff (m ||| n) S = maskDiff m S ||| n := by
                rw [maskDiff_lor, maskDiff_eq_self_of_disj ((disjMask_iff_land n S).mpr hnS)]
              rw [hland, hdiff]
        _ = if (m &&& S) == T then BPoly.mul (BPoly.X (maskDiff m S)) f.poly else BPoly.zero := by
              split
              · calc BPoly.sumList (f.poly.terms.map fun n => BPoly.X (maskDiff m S ||| n))
                    = BPoly.mul (BPoly.X (maskDiff m S)) (BPoly.sumList (f.poly.terms.map BPoly.X)) := by
                        simp only [BPoly.mul_sumList, List.map_map, Function.comp_def, BPoly.mul_X_X]
                  _ = BPoly.mul (BPoly.X (maskDiff m S)) f.poly := by rw [← BPoly.eq_sumList_X f.poly]
              · exact BPoly.sumList_map_zero f.poly.terms
    rw [hcoeff_mul]
    split
    · rename_i hT
      have hTeq : m &&& S = T := beq_iff_eq.mp hT
      refine W.row f hf (maskDiff m S) ?_ ?_
      · rw [subMask_iff_testBit]; intro i hi
        simp only [maskDiff, Nat.testBit_xor, Nat.testBit_and] at hi
        have hmi : m.testBit i = true := by
          cases h1 : m.testBit i <;> cases h2 : S.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
        have hSi : S.testBit i = false := by
          cases h1 : m.testBit i <;> cases h2 : S.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
        have hsub := (subMask_iff_testBit m (U ||| S)).mp hm i hmi
        rw [Nat.testBit_or, hSi, Bool.or_false] at hsub
        exact hsub
      · have hs := monoDeg_split m S
        rw [hTeq] at hs; omega
    · exact W.zero
  | add _ _ ih1 ih2 => rw [BPoly.coef_add]; exact W.add ih1 ih2

theorem mem_W_of_varsIn {U S : Nat} (hUS : disjMask U S = true) {D : Nat} {G : List Gen}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) {p : BPoly} (hp : W D G (U ||| S) p) (hpU : p.VarsIn U) :
    W D G U p := by
  have h := coef_mem_W hUS hG 0 hp
  rw [BPoly.coef_empty_of_varsIn hUS hpU, monoDeg_zero, Nat.sub_zero] at h
  exact h

structure Block.WF (U : Nat) (B : Block) : Prop where
  acc : 1 ≤ B.h
  rows : ∀ l ∈ B.sel, l.length = B.args.length
  nodup : B.sel.flatten.Nodup
  fresh : ∀ v ∈ B.sel.flatten, U.testBit v = false
  args : ∀ g ∈ B.args, g.VarsIn U

def CompanionList (B : Block) (L : List Gen) : Prop :=
  ∀ e ∈ L, ∃ g ∈ B.args, e.poly = BPoly.mul g B.factor ∧
    (g ≠ BPoly.zero → g.deg + B.h * (g.deg + 1) ≤ e.charge)

theorem Block.WF.disjoint {U : Nat} {B : Block} (hB : B.WF U) : disjMask U B.selectors = true := by
  rw [disjMask_iff_testBit]; intro i hi
  cases hs : B.selectors.testBit i
  · rfl
  · exfalso
    have hmem : i ∈ B.sel.flatten := (testBit_listMask_iff B.sel.flatten i).mp hs
    rw [hB.fresh i hmem] at hi; cases hi

theorem Block.deg_le_argDeg {B : Block} {g : BPoly} (hg : g ∈ B.args) : g.deg ≤ B.argDeg :=
  BPoly.le_foldr_max_nat (B.args.map BPoly.deg) id (List.mem_map_of_mem hg)

theorem companionList_companions (B : Block) : CompanionList B B.companions := by
  intro e he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  refine ⟨g, hg, rfl, fun _ => ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Block.deg_le_argDeg hg) 1)) _

theorem Block.mem_getD_sel_subset (B : Block) (u r : Nat) (hr : r ∈ B.sel.getD u []) :
    r ∈ B.sel.flatten := by
  unfold List.getD at hr
  cases h : B.sel[u]? with
  | none => rw [h] at hr; simp at hr
  | some row =>
    rw [h] at hr
    exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? h, hr⟩

theorem Block.factor_varsIn {B : Block} {V : Nat} (hargs : ∀ g ∈ B.args, g.VarsIn V)
    (hS : subMask B.selectors V = true) : B.factor.VarsIn V := by
  apply BPoly.VarsIn.prodList; intro p hp
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
  apply (BPoly.varsIn_one V).add
  apply BPoly.VarsIn.sumList; intro q hq
  obtain ⟨⟨r, g⟩, hrg, rfl⟩ := List.mem_map.mp hq
  have hr : r ∈ B.sel.getD u [] := (List.of_mem_zip hrg).1
  have hg : g ∈ B.args := (List.of_mem_zip hrg).2
  have hrv : V.testBit r = true := (subMask_iff_testBit _ _).mp hS r
    ((testBit_listMask_iff _ _).mpr (B.mem_getD_sel_subset u r hr))
  exact (BPoly.varsIn_Xv hrv).mul (hargs g hg)

theorem CompanionList.varsIn {U : Nat} {B : Block} (hB : B.WF U) {L : List Gen}
    (hL : CompanionList B L) : ∀ e ∈ L, e.poly.VarsIn (U ||| B.selectors) := by
  intro e he
  obtain ⟨g, hg, hpe, _⟩ := hL e he
  rw [hpe]
  exact ((hB.args g hg).mono (subMask_lor_left U B.selectors)).mul
    (Block.factor_varsIn (fun a ha => (hB.args a ha).mono (subMask_lor_left U B.selectors))
      (subMask_lor_right U B.selectors))

theorem sumList_zip_ite (l1 : List Nat) (l2 : List BPoly) (hnd : l1.Nodup) (j : Nat)
    (h1 : j < l1.length) (h2 : j < l2.length) :
    BPoly.sumList ((l1.zip l2).map fun rg => if rg.1 == l1[j] then rg.2 else BPoly.zero) = l2[j] := by
  induction l1 generalizing l2 j with
  | nil => simp at h1
  | cons a t ih =>
    cases l2 with
    | nil => simp at h2
    | cons b t2 =>
      have ha : a ∉ t := (List.nodup_cons.mp hnd).1
      have ht : t.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.zip_cons_cons, List.map_cons, BPoly.sumList]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, nat_beq_self, ↓reduceIte]
        have hz : BPoly.sumList ((t.zip t2).map fun rg => if rg.1 == a then rg.2 else BPoly.zero) = BPoly.zero := by
          have : (t.zip t2).map (fun rg => if rg.1 == a then rg.2 else BPoly.zero) =
              (t.zip t2).map (fun _ => BPoly.zero) := by
            apply List.map_congr_left; intro rg hrg
            have hne : rg.1 ≠ a := fun h => ha (h ▸ (List.of_mem_zip hrg).1)
            rw [beq_eq_false_iff_ne.mpr hne]; rfl
          rw [this, BPoly.sumList_map_zero]
        rw [hz, BPoly.add_zero]
      | succ k =>
        have hk1 : k < t.length := by simpa using h1
        have hk2 : k < t2.length := by simpa using h2
        simp only [List.getElem_cons_succ]
        have hne : a ≠ t[k]'hk1 := fun h => ha (h ▸ List.getElem_mem hk1)
        simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, BPoly.zero_add]
        exact ih t2 ht k hk1 hk2

theorem prodList_eq_zero_of_mem {ps : List BPoly} (h : BPoly.zero ∈ ps) :
    BPoly.prodList ps = BPoly.zero := by
  induction ps with
  | nil => cases h
  | cons p rest ih =>
    cases h with
    | head => exact BPoly.zero_mul _
    | tail _ hm => rw [BPoly.prodList, ih hm, BPoly.mul_zero]

theorem substBit_factor_eq_zero {U : Nat} {B : Block} (hB : B.WF U) (h1 : BPoly.one ∈ B.args) :
    ∃ σ : Nat, BPoly.substBit B.selectors σ B.factor = BPoly.zero := by
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp h1
  have hsel : 0 < B.sel.length := hB.acc
  let row0 := B.sel.getD 0 []
  have hrow0mem : row0 ∈ B.sel := by
    have hget : B.sel[0]? = some (B.sel[0]'hsel) := List.getElem?_eq_getElem hsel
    have : row0 = B.sel[0]'hsel := by simp [row0, hget]
    rw [this]; exact List.getElem_mem hsel
  have hlen : row0.length = B.args.length := hB.rows row0 hrow0mem
  have hjr : j < row0.length := hlen ▸ hj
  have hnd : row0.Nodup := by
    have hsub : row0.Sublist B.sel.flatten := by
      have : ∃ l1 l2, B.sel = l1 ++ row0 :: l2 := List.append_of_mem hrow0mem
      obtain ⟨l1, l2, hsp⟩ := this
      rw [hsp, List.flatten_append, List.flatten_cons]
      exact (List.sublist_append_left row0 l2.flatten).trans (List.sublist_append_right l1.flatten _)
    exact hB.nodup.sublist hsub
  refine ⟨1 <<< (row0[j]'hjr), ?_⟩
  unfold Block.factor BPoly.substBit
  rw [BPoly.subst_prodList]
  apply prodList_eq_zero_of_mem
  rw [List.map_map, List.mem_map]
  refine ⟨0, List.mem_range.mpr hsel, ?_⟩
  dsimp only [Function.comp_def]
  rw [BPoly.subst_add, BPoly.subst_one]
  unfold Block.selSum
  rw [BPoly.subst_sumList, List.map_map]
  have hmap : ((row0.zip B.args).map (fun rg => BPoly.substBit B.selectors (1 <<< (row0[j]'hjr))
        (BPoly.mul (BPoly.Xv rg.1) rg.2))) =
      ((row0.zip B.args).map fun rg => if rg.1 == row0[j]'hjr then rg.2 else BPoly.zero) := by
    apply List.map_congr_left; intro rg hrg
    have hr : B.selectors.testBit rg.1 = true :=
      (testBit_listMask_iff _ _).mpr (List.mem_flatten.mpr ⟨row0, hrow0mem, (List.of_mem_zip hrg).1⟩)
    have harg : rg.2.VarsIn U := hB.args rg.2 (List.of_mem_zip hrg).2
    rw [substBit_mul, substBit_Xv_mem hr, substBit_varsIn_eq_self hB.disjoint _ harg, testBit_one_shiftLeft]
    by_cases heq : rg.1 = row0[j]'hjr
    · rw [heq, nat_beq_self]; simp only [decide_true, ↓reduceIte, BPoly.one_mul]
    · rw [beq_eq_false_iff_ne.mpr heq, decide_eq_false (Ne.symm heq)]; simp only [Bool.false_eq_true, ↓reduceIte, BPoly.zero_mul]
  change BPoly.add BPoly.one (BPoly.sumList ((row0.zip B.args).map
      (fun rg => BPoly.substBit B.selectors (1 <<< (row0[j]'hjr)) (BPoly.mul (BPoly.Xv rg.1) rg.2)))) = BPoly.zero
  rw [hmap, sumList_zip_ite row0 B.args hnd j hjr hj, hgj, BPoly.add_self]

theorem oneBlock_const {U : Nat} {G : List Gen} (hG : ∀ f ∈ G, f.poly.VarsIn U) {B : Block}
    (hB : B.WF U) {L : List Gen} (hL : CompanionList B L) (h1 : BPoly.one ∈ B.args) {D : Nat} {p : BPoly}
    (hp : W D (G ++ L) (U ||| B.selectors) p) (hpU : p.VarsIn U) : W D G U p := by
  obtain ⟨σ, hσ⟩ := substBit_factor_eq_zero hB h1
  have hkill : ∀ q, W D L (U ||| B.selectors) q → BPoly.substBit B.selectors σ q = BPoly.zero := by
    intro q hq
    induction hq with
    | zero => rfl
    | row e he m _ _ =>
      obtain ⟨g, _, hpe, _⟩ := hL e he
      rw [hpe, substBit_mul, substBit_mul, hσ, BPoly.mul_zero, BPoly.mul_zero]
    | add _ _ ih1 ih2 => rw [substBit_add, ih1, ih2, BPoly.add_zero]
  obtain ⟨P, Q, hP, hQ, rfl⟩ := W_append_split hp
  have hQ0 := hkill Q hQ
  have hP' := substBit_mem_W hB.disjoint σ hG hP
  have hadd : BPoly.substBit B.selectors σ (BPoly.add P Q) = BPoly.add P Q :=
    substBit_varsIn_eq_self hB.disjoint σ hpU
  rw [← hadd, substBit_add, hQ0, BPoly.add_zero]
  exact hP'

theorem one_le_deg_of_ne_zero_ne_one {g : BPoly} (h0 : g ≠ BPoly.zero) (h1 : g ≠ BPoly.one) :
    1 ≤ g.deg := by
  by_cases hd : g.deg = 0
  · exfalso
    have hle : g.DegLE 0 := by rw [← hd]; exact BPoly.degLE_deg g
    rcases BPoly.deg_zero_eq_one_or_zero hle with rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
  · omega

theorem companion_charge {B : Block} {L : List Gen} (hL : CompanionList B L)
    (h1 : BPoly.one ∉ B.args) {e : Gen} (he : e ∈ L) :
    ∃ g ∈ B.args, e.poly = BPoly.mul g B.factor ∧
      (g = BPoly.zero ∨ (1 ≤ g.deg ∧ g.deg + B.h * (g.deg + 1) ≤ e.charge)) := by
  obtain ⟨g, hg, hpe, hce⟩ := hL e he
  refine ⟨g, hg, hpe, ?_⟩
  by_cases g0 : g = BPoly.zero
  · exact Or.inl g0
  · exact Or.inr ⟨one_le_deg_of_ne_zero_ne_one g0 (fun h => h1 (h ▸ hg)), hce g0⟩

theorem oneBlock_acc {U : Nat} {G : List Gen} (hG : ∀ f ∈ G, f.poly.VarsIn U) {B : Block}
    (hB : B.WF U) {L : List Gen} (hL : CompanionList B L) (h1 : BPoly.one ∉ B.args) (hh : 2 ≤ B.h)
    {D : Nat} (hD : D ≤ 4) {p : BPoly} (hp : W D (G ++ L) (U ||| B.selectors) p) (hpU : p.VarsIn U) :
    W D G U p := by
  have hzero : ∀ q, W D L (U ||| B.selectors) q → q = BPoly.zero := by
    intro q hq
    induction hq with
    | zero => rfl
    | row e he m _ hd =>
      obtain ⟨g, _, hpe, hg⟩ := companion_charge hL h1 he
      rcases hg with rfl | ⟨hgd, hce⟩
      · rw [hpe, BPoly.zero_mul, BPoly.mul_zero]
      · exfalso
        have : 2 * (g.deg + 1) ≤ B.h * (g.deg + 1) := Nat.mul_le_mul_right _ hh
        omega
    | add _ _ ih1 ih2 => rw [ih1, ih2, BPoly.add_zero]
  obtain ⟨P, Q, hP, hQ, rfl⟩ := W_append_split hp
  have hQ0 := hzero Q hQ
  rw [hQ0, BPoly.add_zero] at hpU ⊢
  exact mem_W_of_varsIn hB.disjoint hG hP hpU

/-! ### Accuracy-one core computation (`parSum` over `List.finRange n`) -/

def sumFin {n : Nat} (f : Fin n → BPoly) : BPoly := BPoly.sumList ((List.finRange n).map f)

theorem sumFin_add {n : Nat} (f g : Fin n → BPoly) :
    sumFin (fun i => BPoly.add (f i) (g i)) = BPoly.add (sumFin f) (sumFin g) :=
  BPoly.sumList_map_add (List.finRange n) f g

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => BPoly.zero) = BPoly.zero :=
  BPoly.sumList_map_zero (List.finRange n)

theorem sumFin_congr {n : Nat} {f g : Fin n → BPoly} (h : ∀ i, f i = g i) : sumFin f = sumFin g := by
  unfold sumFin; congr 1; exact List.map_congr_left fun i _ => h i

theorem mul_sumFin {n : Nat} (a : BPoly) (f : Fin n → BPoly) :
    BPoly.mul a (sumFin f) = sumFin (fun i => BPoly.mul a (f i)) := by
  unfold sumFin; rw [BPoly.mul_sumList, List.map_map]; rfl

theorem sumFin_mul {n : Nat} (f : Fin n → BPoly) (a : BPoly) :
    BPoly.mul (sumFin f) a = sumFin (fun i => BPoly.mul (f i) a) := by
  unfold sumFin; rw [BPoly.sumList_mul, List.map_map]; rfl

theorem substBit_sumFin {n : Nat} (S σ : Nat) (f : Fin n → BPoly) :
    BPoly.substBit S σ (sumFin f) = sumFin (fun i => BPoly.substBit S σ (f i)) := by
  unfold sumFin; rw [substBit_sumList, List.map_map]; rfl

theorem sumList_single_ite {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (k : α) (hk : k ∈ l) (f : α → BPoly) :
    BPoly.sumList (l.map fun i => if i = k then f i else BPoly.zero) = f k := by
  induction l with
  | nil => cases hk
  | cons a rest ih =>
    have ha : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hr : rest.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, BPoly.sumList]
    by_cases hak : a = k
    · subst hak
      simp only [↓reduceIte]
      have hz : BPoly.sumList (rest.map fun i => if i = a then f i else BPoly.zero) = BPoly.zero := by
        have : rest.map (fun i => if i = a then f i else BPoly.zero) = rest.map (fun _ => BPoly.zero) := by
          apply List.map_congr_left; intro i hi
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          simp [hne]
        rw [this, BPoly.sumList_map_zero]
      rw [hz, BPoly.add_zero]
    · simp only [hak, ↓reduceIte, BPoly.zero_add]
      cases hk with
      | head => exact absurd rfl hak
      | tail _ hm => exact ih hr hm

theorem sumFin_single_ite {n : Nat} (k : Fin n) (f : Fin n → BPoly) :
    sumFin (fun i => if i = k then f i else BPoly.zero) = f k :=
  sumList_single_ite (List.finRange n) (List.nodup_finRange n) k (List.mem_finRange k) f

theorem sumFin_W {n D : Nat} {G : List Gen} {U : Nat} {f : Fin n → BPoly}
    (h : ∀ i, W D G U (f i)) : W D G U (sumFin f) := by
  apply W_sumList; intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact h i

theorem zip_sumList_fin (l1 : List Nat) (l2 : List BPoly) (n : Nat)
    (h1 : l1.length = n) (h2 : l2.length = n) (f : Nat → BPoly → BPoly) :
    BPoly.sumList ((l1.zip l2).map fun rg => f rg.1 rg.2) =
      sumFin (fun i : Fin n => f (l1[i.val]'(by rw [h1]; exact i.isLt)) (l2[i.val]'(by rw [h2]; exact i.isLt))) := by
  induction l1 generalizing l2 n with
  | nil =>
    cases n with
    | zero => rfl
    | succ _ => cases h1
  | cons a t ih =>
    cases l2 with
    | nil => cases h2; cases h1
    | cons b t2 =>
      cases n with
      | zero => cases h1
      | succ m =>
        simp only [List.zip_cons_cons, List.map_cons, BPoly.sumList]
        unfold sumFin
        rw [List.finRange_succ, List.map_cons, BPoly.sumList, List.map_map]
        congr 1
        exact ih t2 m (Nat.succ.inj h1) (Nat.succ.inj h2)

def parSum {n : Nat} (g : Fin n → BPoly) (r : Fin n → Nat)
    (a : Fin n → BPoly) (b : Fin n → Fin n → Bool) : BPoly :=
  sumFin fun i =>
    BPoly.mul (BPoly.add (a i) (sumFin fun k => BPoly.smulBool (b i k) (BPoly.Xv (r k))))
              (BPoly.mul (g i) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j))))

def Adm {n : Nat} (D : Nat) (g : Fin n → BPoly) (i : Fin n) : Prop := (g i).DegLE 1 ∧ 3 ≤ D

def ParOK {n : Nat} (U D : Nat) (g : Fin n → BPoly)
    (a : Fin n → BPoly) (b : Fin n → Fin n → Bool) : Prop :=
  (∀ i, (a i).VarsIn U ∧ (a i).DegLE (D - 3)) ∧
  (∀ i, ¬ Adm D g i → a i = BPoly.zero ∧ ∀ k, b i k = false)

theorem substBit_parSum {n : Nat} {U S : Nat} (hUS : disjMask U S = true) (σ : Nat)
    (g : Fin n → BPoly) (hg : ∀ i, (g i).VarsIn U) (r : Fin n → Nat)
    (a : Fin n → BPoly) (ha : ∀ i, (a i).VarsIn U) (b : Fin n → Fin n → Bool) :
    BPoly.substBit S σ (parSum g r a b) =
      sumFin fun i =>
        BPoly.mul (BPoly.add (a i) (sumFin fun k => BPoly.smulBool (b i k) (BPoly.substBit S σ (BPoly.Xv (r k)))))
                  (BPoly.mul (g i) (BPoly.add BPoly.one
                    (sumFin fun j => BPoly.mul (BPoly.substBit S σ (BPoly.Xv (r j))) (g j)))) := by
  unfold parSum
  rw [substBit_sumFin]
  apply sumFin_congr; intro i
  rw [substBit_mul, substBit_add, substBit_mul, substBit_add, substBit_one,
      substBit_sumFin, substBit_sumFin,
      substBit_varsIn_eq_self hUS σ (ha i), substBit_varsIn_eq_self hUS σ (hg i)]
  congr 1
  · congr 1; apply sumFin_congr; intro k; exact substBit_smulBool S σ (b i k) (BPoly.Xv (r k))
  · congr 1; congr 1; apply sumFin_congr; intro j
    rw [substBit_mul, substBit_varsIn_eq_self hUS σ (hg j)]

theorem bpoly_ring_pair_id (u vk vl gk gl : BPoly) :
    BPoly.add (BPoly.add u (BPoly.mul (BPoly.add u vk) (BPoly.add BPoly.one gk)))
              (BPoly.add (BPoly.mul (BPoly.add u vl) (BPoly.add BPoly.one gl))
                         (BPoly.mul (BPoly.add (BPoly.add u vk) vl) (BPoly.add BPoly.one (BPoly.add gk gl)))) =
    BPoly.add (BPoly.mul gl vk) (BPoly.mul gk vl) := by
  apply BPoly.eq_of_evalAt; intro x
  simp only [BPoly.evalAt_add, BPoly.evalAt_mul, BPoly.evalAt_one]
  cases BPoly.evalAt x u <;> cases BPoly.evalAt x vk <;> cases BPoly.evalAt x vl <;>
    cases BPoly.evalAt x gk <;> cases BPoly.evalAt x gl <;> rfl

theorem bpoly_ring_gk_u_id (u vk gk : BPoly) :
    BPoly.mul gk u =
      BPoly.add (BPoly.add u (BPoly.mul (BPoly.add u vk) (BPoly.add BPoly.one gk)))
                (BPoly.mul (BPoly.add BPoly.one gk) vk) := by
  apply BPoly.eq_of_evalAt; intro x
  simp only [BPoly.evalAt_add, BPoly.evalAt_mul, BPoly.evalAt_one]
  cases BPoly.evalAt x u <;> cases BPoly.evalAt x vk <;> cases BPoly.evalAt x gk <;> rfl

theorem oneBlock_core {n : Nat} {U S : Nat} (hUS : disjMask U S = true) {D : Nat} (hD : D ≤ 4)
    {G : List Gen} (hG : ∀ f ∈ G, f.poly.VarsIn U) (g : Fin n → BPoly) (hg : ∀ i, (g i).VarsIn U)
    (r : Fin n → Nat) (hr : ∀ i j, r i = r j → i = j) (hrS : ∀ i, S.testBit (r i) = true)
    (a : Fin n → BPoly) (b : Fin n → Fin n → Bool) (hab : ParOK U D g a b)
    {p P : BPoly} (hpU : p.VarsIn U) (hP : W D G (U ||| S) P) (hsum : p = BPoly.add P (parSum g r a b)) :
    W D G U p := by
  let Q := parSum g r a b
  have haU : ∀ i, (a i).VarsIn U := fun i => (hab.1 i).1
  have hQP : Q = BPoly.add p P := by
    rw [hsum, BPoly.add_comm P Q, BPoly.add_assoc, BPoly.add_self, BPoly.add_zero]
  have hcoef : ∀ T : Nat, T ≠ 0 → W (D - monoDeg T) G U (BPoly.coef S T Q) := by
    intro T hT
    rw [hQP, BPoly.coef_add, BPoly.coef_nonempty_of_varsIn hUS hT hpU, BPoly.zero_add]
    exact coef_mem_W hUS hG T hP
  let u : BPoly := sumFin fun i => BPoly.mul (a i) (g i)
  let v : Fin n → BPoly := fun k => sumFin fun i => BPoly.smulBool (b i k) (g i)
  have hs0 : ∀ j, BPoly.substBit S 0 (BPoly.Xv (r j)) = BPoly.zero := fun j => by
    rw [substBit_Xv_mem (hrS j), Nat.zero_testBit]; rfl
  have hs1 : ∀ k j, BPoly.substBit S (1 <<< r k) (BPoly.Xv (r j)) = if j = k then BPoly.one else BPoly.zero := by
    intro k j
    rw [substBit_Xv_mem (hrS j), testBit_one_shiftLeft]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : r k ≠ r j := fun h => hjk (hr k j h).symm
      simp [hjk, hne]
  have hs2 : ∀ k l, k ≠ l → ∀ j,
      BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) (BPoly.Xv (r j)) =
        BPoly.add (if j = k then BPoly.one else BPoly.zero) (if j = l then BPoly.one else BPoly.zero) := by
    intro k l hkl j
    rw [substBit_Xv_mem (hrS j), Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
    by_cases h1 : j = k
    · subst h1
      have hne : r j ≠ r l := fun h => hkl (hr j l h)
      simp [hkl, Ne.symm hne, BPoly.add_zero]
    · by_cases h2 : j = l
      · subst h2
        have hne : r k ≠ r j := fun h => hkl (hr k j h)
        simp [h1, hne, BPoly.zero_add]
      · have hne1 : r k ≠ r j := fun h => h1 (hr k j h).symm
        have hne2 : r l ≠ r j := fun h => h2 (hr l j h).symm
        simp [h1, h2, hne1, hne2, BPoly.add_zero]
  have E0 : BPoly.substBit S 0 Q = u := by
    change BPoly.substBit S 0 (parSum g r a b) = u
    rw [substBit_parSum hUS 0 g hg r a haU b]
    apply sumFin_congr; intro i
    have h1 : (sumFin fun k => BPoly.smulBool (b i k) (BPoly.substBit S 0 (BPoly.Xv (r k)))) = BPoly.zero := by
      have : (fun k => BPoly.smulBool (b i k) (BPoly.substBit S 0 (BPoly.Xv (r k)))) = fun _ => BPoly.zero :=
        funext fun k => by rw [hs0]; cases b i k <;> rfl
      rw [this, sumFin_zero]
    have h2 : (sumFin fun j => BPoly.mul (BPoly.substBit S 0 (BPoly.Xv (r j))) (g j)) = BPoly.zero := by
      have : (fun j => BPoly.mul (BPoly.substBit S 0 (BPoly.Xv (r j))) (g j)) = fun _ => BPoly.zero :=
        funext fun j => by rw [hs0, BPoly.zero_mul]
      rw [this, sumFin_zero]
    rw [h1, h2, BPoly.add_zero, BPoly.add_zero, BPoly.mul_one]
  have E1 : ∀ k, BPoly.substBit S (1 <<< r k) Q = BPoly.mul (BPoly.add u (v k)) (BPoly.add BPoly.one (g k)) := by
    intro k
    change BPoly.substBit S (1 <<< r k) (parSum g r a b) = _
    rw [substBit_parSum hUS (1 <<< r k) g hg r a haU b]
    have hsum_g : (sumFin fun j => BPoly.mul (BPoly.substBit S (1 <<< r k) (BPoly.Xv (r j))) (g j)) = g k := by
      have : (fun j => BPoly.mul (BPoly.substBit S (1 <<< r k) (BPoly.Xv (r j))) (g j)) =
          fun j => if j = k then g j else BPoly.zero := funext fun j => by
        rw [hs1 k j]; by_cases hjk : j = k <;> simp [hjk, BPoly.one_mul, BPoly.zero_mul]
      rw [this, sumFin_single_ite k g]
    have hsum_b : ∀ i, (sumFin fun j => BPoly.smulBool (b i j) (BPoly.substBit S (1 <<< r k) (BPoly.Xv (r j)))) =
        BPoly.smulBool (b i k) BPoly.one := fun i => by
      have : (fun j => BPoly.smulBool (b i j) (BPoly.substBit S (1 <<< r k) (BPoly.Xv (r j)))) =
          fun j => if j = k then BPoly.smulBool (b i j) BPoly.one else BPoly.zero := funext fun j => by
        rw [hs1 k j]
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ↓reduceIte]; cases b i j <;> rfl
      rw [this, sumFin_single_ite k (fun j => BPoly.smulBool (b i j) BPoly.one)]
    have hrew : (fun i => BPoly.mul (BPoly.add (a i) (sumFin fun j => BPoly.smulBool (b i j) (BPoly.substBit S (1 <<< r k) (BPoly.Xv (r j)))))
        (BPoly.mul (g i) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.substBit S (1 <<< r k) (BPoly.Xv (r j))) (g j))))) =
      fun i => BPoly.mul (BPoly.add (BPoly.mul (a i) (g i)) (BPoly.smulBool (b i k) (g i))) (BPoly.add BPoly.one (g k)) := by
      funext i; rw [hsum_g, hsum_b i, ← BPoly.mul_assoc]
      congr 1; rw [BPoly.add_mul, BPoly.smulBool_mul, BPoly.one_mul]
    rw [sumFin_congr (congrFun hrew), ← sumFin_mul, sumFin_add]
  have E2 : ∀ k l, k ≠ l →
      BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) Q =
        BPoly.mul (BPoly.add (BPoly.add u (v k)) (v l)) (BPoly.add BPoly.one (BPoly.add (g k) (g l))) := by
    intro k l hkl
    change BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) (parSum g r a b) = _
    rw [substBit_parSum hUS ((1 <<< r k) ||| (1 <<< r l)) g hg r a haU b]
    have hsum_g : (sumFin fun j => BPoly.mul (BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) (BPoly.Xv (r j))) (g j)) =
        BPoly.add (g k) (g l) := by
      have : (fun j => BPoly.mul (BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) (BPoly.Xv (r j))) (g j)) =
          fun j => BPoly.add (if j = k then g j else BPoly.zero) (if j = l then g j else BPoly.zero) := by
        funext j; rw [hs2 k l hkl j, BPoly.add_mul]
        congr 1
        · by_cases hjk : j = k <;> simp [hjk, BPoly.one_mul, BPoly.zero_mul]
        · by_cases hjl : j = l <;> simp [hjl, BPoly.one_mul, BPoly.zero_mul]
      rw [this, sumFin_add, sumFin_single_ite k g, sumFin_single_ite l g]
    have hsum_b : ∀ i,
        (sumFin fun j => BPoly.smulBool (b i j) (BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) (BPoly.Xv (r j)))) =
        BPoly.add (BPoly.smulBool (b i k) BPoly.one) (BPoly.smulBool (b i l) BPoly.one) := fun i => by
      have : (fun j => BPoly.smulBool (b i j) (BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) (BPoly.Xv (r j)))) =
          fun j => BPoly.add (if j = k then BPoly.smulBool (b i j) BPoly.one else BPoly.zero)
                             (if j = l then BPoly.smulBool (b i j) BPoly.one else BPoly.zero) := by
        funext j; rw [hs2 k l hkl j, BPoly.smulBool_add]
        congr 1
        · by_cases hjk : j = k
          · simp [hjk]
          · simp only [hjk, ↓reduceIte]; cases b i j <;> rfl
        · by_cases hjl : j = l
          · simp [hjl]
          · simp only [hjl, ↓reduceIte]; cases b i j <;> rfl
      rw [this, sumFin_add, sumFin_single_ite k (fun j => BPoly.smulBool (b i j) BPoly.one),
          sumFin_single_ite l (fun j => BPoly.smulBool (b i j) BPoly.one)]
    have hrew : ∀ i,
        BPoly.mul (BPoly.add (a i) (sumFin fun j => BPoly.smulBool (b i j) (BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) (BPoly.Xv (r j)))))
          (BPoly.mul (g i) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.substBit S ((1 <<< r k) ||| (1 <<< r l)) (BPoly.Xv (r j))) (g j)))) =
        BPoly.mul (BPoly.add (BPoly.add (BPoly.mul (a i) (g i)) (BPoly.smulBool (b i k) (g i))) (BPoly.smulBool (b i l) (g i)))
          (BPoly.add BPoly.one (BPoly.add (g k) (g l))) := fun i => by
      rw [hsum_g, hsum_b i, ← BPoly.mul_assoc]
      congr 1; rw [← BPoly.add_assoc, BPoly.add_mul, BPoly.add_mul, BPoly.smulBool_mul, BPoly.smulBool_mul, BPoly.one_mul]
    rw [sumFin_congr hrew, ← sumFin_mul, sumFin_add, sumFin_add]
  have hA : ∀ k, W (D - 1) G U (BPoly.add u (BPoly.mul (BPoly.add u (v k)) (BPoly.add BPoly.one (g k)))) := by
    intro k
    have hne : (1 <<< r k : Nat) ≠ 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.ne_of_gt (Nat.two_pow_pos (r k))
    have h := hcoef (1 <<< r k) hne
    rw [BPoly.coef_single_eq_substBit, E0, E1, monoDeg_bit_shift] at h
    exact h
  have hB : ∀ k l, k ≠ l → W (D - 2) G U (BPoly.add (BPoly.mul (g l) (v k)) (BPoly.mul (g k) (v l))) := by
    intro k l hkl
    have hrkl : r k ≠ r l := fun h => hkl (hr k l h)
    have hdisj : (1 <<< r k) &&& (1 <<< r l) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, testBit_one_shiftLeft, testBit_one_shiftLeft, Nat.zero_testBit]
      by_cases h1 : r k = i
      · subst h1; simp [Ne.symm hrkl]
      · simp [h1]
    have hdeg2 : monoDeg ((1 <<< r k) ||| (1 <<< r l)) = 2 := by
      rw [monoDeg_lor_of_disj hdisj, monoDeg_bit_shift, monoDeg_bit_shift]
    have hne : ((1 <<< r k) ||| (1 <<< r l) : Nat) ≠ 0 := by
      intro hz; rw [hz, monoDeg_zero] at hdeg2; cases hdeg2
    have h := hcoef ((1 <<< r k) ||| (1 <<< r l)) hne
    rw [BPoly.coef_pair_eq_substBit hrkl, E0, E1, E1, E2 k l hkl, hdeg2] at h
    rw [bpoly_ring_pair_id u (v k) (v l) (g k) (g l)] at h
    exact h
  have hgu : ∀ k, Adm D g k → W (D - 1) G U (BPoly.mul (g k) u) := by
    intro k hk
    have hgk1 : (BPoly.add BPoly.one (g k)).DegLE 1 := (BPoly.degLE_one 1).add hk.1
    have hgkU : (BPoly.add BPoly.one (g k)).VarsIn U := (BPoly.varsIn_one U).add (hg k)
    have hsumB : W (D - 2) G U (sumFin fun i => BPoly.smulBool (b i k) (BPoly.add (BPoly.mul (g i) (v k)) (BPoly.mul (g k) (v i)))) := by
      apply sumFin_W; intro i
      cases b i k
      · exact W.zero
      · dsimp only [BPoly.smulBool]
        by_cases hik : i = k
        · subst hik; rw [BPoly.add_self]; exact W.zero
        · exact hB k i (Ne.symm hik)
    have hH : W (D - 1) G U (BPoly.mul (BPoly.add BPoly.one (g k))
        (sumFin fun i => BPoly.smulBool (b i k) (BPoly.add (BPoly.mul (g i) (v k)) (BPoly.mul (g k) (v i))))) := by
      have h1 := mul_mem_W hgk1 hgkU hsumB
      have hD2 : D - 2 + 1 = D - 1 := by have := hk.2; omega
      rwa [hD2] at h1
    have hid : BPoly.mul (BPoly.add BPoly.one (g k))
        (sumFin fun i => BPoly.smulBool (b i k) (BPoly.add (BPoly.mul (g i) (v k)) (BPoly.mul (g k) (v i)))) =
        BPoly.mul (BPoly.add BPoly.one (g k)) (v k) := by
      have hs : (sumFin fun i => BPoly.smulBool (b i k) (BPoly.add (BPoly.mul (g i) (v k)) (BPoly.mul (g k) (v i)))) =
          BPoly.add (BPoly.mul (v k) (v k)) (BPoly.mul (g k) (sumFin fun i => BPoly.smulBool (b i k) (v i))) := by
        have h1 : (fun i => BPoly.smulBool (b i k) (BPoly.add (BPoly.mul (g i) (v k)) (BPoly.mul (g k) (v i)))) =
            fun i => BPoly.add (BPoly.mul (BPoly.smulBool (b i k) (g i)) (v k))
                               (BPoly.mul (g k) (BPoly.smulBool (b i k) (v i))) := by
          funext i; rw [BPoly.smulBool_add, BPoly.smulBool_mul, BPoly.mul_smulBool]
        rw [sumFin_congr (congrFun h1), sumFin_add, ← sumFin_mul, ← mul_sumFin]
      rw [hs, BPoly.mul_self, BPoly.mul_add, ← BPoly.mul_assoc, BPoly.one_add_mul_self,
          BPoly.zero_mul, BPoly.add_zero]
    rw [hid] at hH
    rw [bpoly_ring_gk_u_id u (v k) (g k)]
    exact W.add (hA k) hH
  have hu_mem : W D G U u := by
    have he : u = sumFin fun i => BPoly.mul (a i) (BPoly.mul (g i) u) := by
      calc u = BPoly.mul u u := (BPoly.mul_self u).symm
        _ = sumFin fun i => BPoly.mul (BPoly.mul (a i) (g i)) u := sumFin_mul _ u
        _ = sumFin fun i => BPoly.mul (a i) (BPoly.mul (g i) u) := sumFin_congr fun i => BPoly.mul_assoc _ _ _
    rw [he]
    apply sumFin_W; intro i
    by_cases hi : (g i).deg ≤ 1 ∧ 3 ≤ D
    · have hi' : Adm D g i := ⟨(BPoly.degLE_deg (g i)).mono hi.1, hi.2⟩
      have h1 := mul_mem_W (hab.1 i).2 (haU i) (hgu i hi')
      exact W_mono_D (by have := hi'.2; omega) h1
    · have hna : ¬ Adm D g i := fun h => hi ⟨BPoly.deg_le_of_degLE h.1, h.2⟩
      rw [(hab.2 i hna).1, BPoly.zero_mul]; exact W.zero
  have hp0 : p = BPoly.add (BPoly.coef S 0 P) (BPoly.coef S 0 Q) := by
    rw [← BPoly.coef_add, ← hsum, BPoly.coef_empty_of_varsIn hUS hpU]
  rw [hp0]
  refine W.add ?_ ?_
  · have h := coef_mem_W hUS hG 0 hP
    rw [monoDeg_zero, Nat.sub_zero] at h; exact h
  · rw [BPoly.coef_empty_eq_substBit, E0]; exact hu_mem

theorem monoDeg_le_one_cases {m : Nat} (h : monoDeg m ≤ 1) : m = 0 ∨ ∃ v, m = 1 <<< v := by
  induction m using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact Or.inl rfl
    | succ k =>
      let M := k + 1
      have hdeg := monoDeg_eq M
      change monoDeg M ≤ 1 at h
      by_cases hmod : M % 2 = 1
      · have hd0 : monoDeg (M / 2) = 0 := by omega
        have hm0 : M / 2 = 0 := by
          cases hq : M / 2 with
          | zero => rfl
          | succ r =>
            have hpos := monoDeg_pos_of_ne_zero (Nat.succ_ne_zero r)
            rw [hq] at hd0
            exact absurd (Nat.lt_of_lt_of_le hpos (Nat.le_of_eq hd0)) (Nat.lt_irrefl 0)
        have hM1 : M = 1 := by omega
        exact Or.inr ⟨0, hM1⟩
      · have hmod0 : M % 2 = 0 := by omega
        have hpos : M / 2 ≠ 0 := by omega
        have hlt : M / 2 < M := by omega
        have hd : monoDeg (M / 2) ≤ 1 := by omega
        rcases ih (M / 2) hlt hd with h0 | ⟨v, hv⟩
        · exact absurd h0 hpos
        · right; refine ⟨v + 1, ?_⟩
          have hsh : 1 <<< (v + 1) = (1 <<< v) * 2 := by
            simp only [Nat.shiftLeft_eq, Nat.pow_succ, Nat.one_mul]
          rw [hsh, ← hv]; omega

theorem oneBlock_one {U : Nat} {G : List Gen} (hG : ∀ f ∈ G, f.poly.VarsIn U) {B : Block}
    (hB : B.WF U) {L : List Gen} (hL : CompanionList B L) (h1 : BPoly.one ∉ B.args) (hh : B.h = 1)
    {D : Nat} (hD : D ≤ 4) {p : BPoly} (hp : W D (G ++ L) (U ||| B.selectors) p) (hpU : p.VarsIn U) :
    W D G U p := by
  cases B with
  | mk args sel =>
    obtain ⟨row0, rfl⟩ : ∃ row0, sel = [row0] := by
      cases sel with
      | nil => unfold Block.h at hh; cases hh
      | cons r0 rest =>
        cases rest with
        | nil => exact ⟨r0, rfl⟩
        | cons _ _ => unfold Block.h at hh; exact False.elim (Nat.succ_ne_zero _ (Nat.succ.inj hh))
    let B : Block := ⟨args, [row0]⟩
    let N := args.length
    have hlen : row0.length = N := hB.rows row0 (List.mem_singleton_self _)
    have hflat : B.sel.flatten = row0 := by simp [B]
    have hnd : row0.Nodup := by have := hB.nodup; rwa [hflat] at this
    let g : Fin N → BPoly := fun i => args[i.val]
    let r : Fin N → Nat := fun i => row0[i.val]'(by rw [hlen]; exact i.isLt)
    have hgU : ∀ i, (g i).VarsIn U := fun i => hB.args _ (List.getElem_mem _)
    have hr : ∀ i j, r i = r j → i = j := fun i j hij =>
      Fin.ext (nodup_getElem_inj hnd (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) hij)
    have hrS : ∀ i, B.selectors.testBit (r i) = true := fun i => by
      change (listMask B.sel.flatten).testBit (r i) = true
      rw [hflat, testBit_listMask_iff]; exact List.getElem_mem _
    have hfac : B.factor = BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j)) := by
      have hs : B.selSum 0 = sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j) := by
        simp only [Block.selSum, B, List.getD_cons_zero]
        exact zip_sumList_fin row0 args N hlen rfl (fun x y => BPoly.mul (BPoly.Xv x) y)
      simp only [Block.factor, show B.h = 1 from hh, List.range_one, List.map_cons, List.map_nil,
        BPoly.prodList, BPoly.mul_one, hs]
    have hpar_all : ∀ q, W D L (U ||| B.selectors) q → ∃ a b, ParOK U D g a b ∧ q = parSum g r a b := by
      intro q hq
      induction hq with
      | zero =>
        refine ⟨(fun _ => BPoly.zero), (fun _ _ => false),
          ⟨fun _ => ⟨BPoly.varsIn_zero U, BPoly.degLE_zero _⟩, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, ?_⟩
        unfold parSum
        have : (fun i : Fin N => BPoly.mul (BPoly.add BPoly.zero (sumFin fun k => BPoly.smulBool false (BPoly.Xv (r k))))
            (BPoly.mul (g i) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j))))) =
          fun _ => BPoly.zero := funext fun i => by
          simp [BPoly.smulBool, sumFin_zero, BPoly.zero_add, BPoly.zero_mul]
        rw [this, sumFin_zero]
      | add _ _ ih1 ih2 =>
        obtain ⟨a1, b1, hab1, rfl⟩ := ih1
        obtain ⟨a2, b2, hab2, rfl⟩ := ih2
        refine ⟨(fun i => BPoly.add (a1 i) (a2 i)), (fun i k => xor (b1 i k) (b2 i k)),
          ⟨fun i => ⟨(hab1.1 i).1.add (hab2.1 i).1, (hab1.1 i).2.add (hab2.1 i).2⟩,
           fun i hi => ⟨by dsimp only; rw [(hab1.2 i hi).1, (hab2.2 i hi).1, BPoly.add_zero],
                        fun k => by dsimp only; rw [(hab1.2 i hi).2 k, (hab2.2 i hi).2 k]; rfl⟩⟩, ?_⟩
        unfold parSum
        rw [← sumFin_add]
        apply sumFin_congr; intro i
        rw [← BPoly.add_mul]
        congr 1
        have hxb : (sumFin fun k => BPoly.smulBool (xor (b1 i k) (b2 i k)) (BPoly.Xv (r k))) =
            BPoly.add (sumFin fun k => BPoly.smulBool (b1 i k) (BPoly.Xv (r k)))
                      (sumFin fun k => BPoly.smulBool (b2 i k) (BPoly.Xv (r k))) := by
          rw [← sumFin_add]
          apply sumFin_congr; intro k
          cases b1 i k <;> cases b2 i k <;> simp [BPoly.smulBool, BPoly.add_zero, BPoly.zero_add, BPoly.add_self]
        rw [hxb]
        apply BPoly.eq_of_evalAt; intro x
        simp only [BPoly.evalAt_add]
        cases BPoly.evalAt x (a1 i) <;> cases BPoly.evalAt x (a2 i) <;>
          cases BPoly.evalAt x (sumFin fun k => BPoly.smulBool (b1 i k) (BPoly.Xv (r k))) <;>
          cases BPoly.evalAt x (sumFin fun k => BPoly.smulBool (b2 i k) (BPoly.Xv (r k))) <;> rfl
      | row e he m hm hd =>
        obtain ⟨g0, hg0, hpe, hg0'⟩ := companion_charge hL h1 he
        rcases hg0' with rfl | ⟨hgd, hce⟩
        · refine ⟨(fun _ => BPoly.zero), (fun _ _ => false),
            ⟨fun _ => ⟨BPoly.varsIn_zero U, BPoly.degLE_zero _⟩, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, ?_⟩
          rw [hpe, BPoly.zero_mul, BPoly.mul_zero]
          unfold parSum
          have : (fun i : Fin N => BPoly.mul (BPoly.add BPoly.zero (sumFin fun k => BPoly.smulBool false (BPoly.Xv (r k))))
              (BPoly.mul (g i) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j))))) =
            fun _ => BPoly.zero := funext fun i => by
            simp [BPoly.smulBool, sumFin_zero, BPoly.zero_add, BPoly.zero_mul]
          rw [this, sumFin_zero]
        · rw [show B.h = 1 from hh, Nat.one_mul] at hce
          have hm1 : monoDeg m + 3 ≤ D := by omega
          have hg1 : g0.deg ≤ 1 := by omega
          obtain ⟨i0, hi0, hgi0⟩ := List.mem_iff_getElem.mp hg0
          let j0 : Fin N := ⟨i0, hi0⟩
          have hgj0 : g j0 = g0 := hgi0
          have hadm : Adm D g j0 := ⟨hgj0 ▸ (BPoly.degLE_deg g0).mono hg1, by omega⟩
          have hE : e.poly = BPoly.mul (g j0) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j))) := by
            rw [hpe, hfac, hgj0]
          have hdeg_m : monoDeg m ≤ 1 := by omega
          rcases monoDeg_le_one_cases hdeg_m with rfl | ⟨v, rfl⟩
          · refine ⟨(fun i => if i = j0 then BPoly.one else BPoly.zero), (fun _ _ => false),
              ⟨fun i => by
                dsimp only; split
                · exact ⟨BPoly.varsIn_one U, BPoly.degLE_one _⟩
                · exact ⟨BPoly.varsIn_zero U, BPoly.degLE_zero _⟩,
               fun i hi => ⟨by have hne : i ≠ j0 := fun h => hi (h ▸ hadm); simp [hne], fun _ => rfl⟩⟩, ?_⟩
            unfold parSum
            have : (fun i : Fin N => BPoly.mul (BPoly.add (if i = j0 then BPoly.one else BPoly.zero)
                (sumFin fun k => BPoly.smulBool false (BPoly.Xv (r k))))
                (BPoly.mul (g i) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j))))) =
              fun i => if i = j0 then e.poly else BPoly.zero := funext fun i => by
              have hsf : (sumFin fun k => BPoly.smulBool false (BPoly.Xv (r k))) = BPoly.zero := sumFin_zero
              rw [hsf, BPoly.add_zero]
              by_cases hij : i = j0
              · subst hij; simp [BPoly.one_mul, hE]
              · simp [hij, BPoly.zero_mul]
            rw [this, sumFin_single_ite j0 (fun _ => e.poly), ← BPoly.one, BPoly.one_mul]
          · have hv_mem : (U ||| B.selectors).testBit v = true :=
              (subMask_iff_testBit _ _).mp hm v (by rw [testBit_one_shiftLeft]; simp)
            rw [Nat.testBit_or, Bool.or_eq_true] at hv_mem
            rcases hv_mem with hvU | hvS
            · refine ⟨(fun i => if i = j0 then BPoly.Xv v else BPoly.zero), (fun _ _ => false),
                ⟨fun i => by
                  dsimp only; split
                  · exact ⟨BPoly.varsIn_Xv hvU, (BPoly.degLE_Xv v).mono (by rw [monoDeg_bit_shift] at hm1; omega)⟩
                  · exact ⟨BPoly.varsIn_zero U, BPoly.degLE_zero _⟩,
                 fun i hi => ⟨by have hne : i ≠ j0 := fun h => hi (h ▸ hadm); simp [hne], fun _ => rfl⟩⟩, ?_⟩
              unfold parSum
              have : (fun i : Fin N => BPoly.mul (BPoly.add (if i = j0 then BPoly.Xv v else BPoly.zero)
                  (sumFin fun k => BPoly.smulBool false (BPoly.Xv (r k))))
                  (BPoly.mul (g i) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j))))) =
                fun i => if i = j0 then BPoly.mul (BPoly.Xv v) e.poly else BPoly.zero := funext fun i => by
                have hsf : (sumFin fun k => BPoly.smulBool false (BPoly.Xv (r k))) = BPoly.zero := sumFin_zero
                rw [hsf, BPoly.add_zero]
                by_cases hij : i = j0
                · subst hij; simp [hE]
                · simp [hij, BPoly.zero_mul]
              rw [this, sumFin_single_ite j0 (fun _ => BPoly.mul (BPoly.Xv v) e.poly)]; rfl
            · have hvrow : v ∈ row0 := by
                have : v ∈ B.sel.flatten := (testBit_listMask_iff _ _).mp hvS
                rwa [hflat] at this
              obtain ⟨k0, hk0, hvk⟩ := List.mem_iff_getElem.mp hvrow
              let k : Fin N := ⟨k0, hlen ▸ hk0⟩
              have hrk : r k = v := hvk
              refine ⟨(fun _ => BPoly.zero), (fun i k' => decide (i = j0 ∧ k' = k)),
                ⟨fun _ => ⟨BPoly.varsIn_zero U, BPoly.degLE_zero _⟩,
                 fun i hi => ⟨rfl, fun k' => by have hne : i ≠ j0 := fun h => hi (h ▸ hadm); simp [hne]⟩⟩, ?_⟩
              unfold parSum
              have hinner : ∀ i, (sumFin fun k' => BPoly.smulBool (decide (i = j0 ∧ k' = k)) (BPoly.Xv (r k'))) =
                  if i = j0 then BPoly.Xv v else BPoly.zero := fun i => by
                by_cases hij : i = j0
                · rw [hij]
                  have : (fun k' => BPoly.smulBool (decide (j0 = j0 ∧ k' = k)) (BPoly.Xv (r k'))) =
                      fun k' => if k' = k then BPoly.Xv (r k') else BPoly.zero := funext fun k' => by
                    by_cases hkk : k' = k <;> simp [hkk, BPoly.smulBool]
                  rw [this, sumFin_single_ite k (fun k' => BPoly.Xv (r k')), hrk]; simp
                · have : (fun k' => BPoly.smulBool (decide (i = j0 ∧ k' = k)) (BPoly.Xv (r k'))) =
                      fun _ => BPoly.zero := funext fun k' => by simp [hij, BPoly.smulBool]
                  rw [this, sumFin_zero]; simp [hij]
              have houter : (fun i : Fin N => BPoly.mul (BPoly.add BPoly.zero
                  (sumFin fun k' => BPoly.smulBool (decide (i = j0 ∧ k' = k)) (BPoly.Xv (r k'))))
                  (BPoly.mul (g i) (BPoly.add BPoly.one (sumFin fun j => BPoly.mul (BPoly.Xv (r j)) (g j))))) =
                fun i => if i = j0 then BPoly.mul (BPoly.Xv v) e.poly else BPoly.zero := funext fun i => by
                rw [hinner i, BPoly.zero_add]
                by_cases hij : i = j0
                · subst hij; simp [hE]
                · simp [hij, BPoly.zero_mul]
              rw [houter, sumFin_single_ite j0 (fun _ => BPoly.mul (BPoly.Xv v) e.poly)]; rfl
    obtain ⟨P, Q, hP, hQ, rfl⟩ := W_append_split hp
    obtain ⟨a, b, hab, hQeq⟩ := hpar_all Q hQ
    exact oneBlock_core hB.disjoint hD hG g hgU r hr hrS a b hab hpU hP (by rw [hQeq])

theorem oneBlock {U : Nat} {G : List Gen} (hG : ∀ f ∈ G, f.poly.VarsIn U) {B : Block}
    (hB : B.WF U) {L : List Gen} (hL : CompanionList B L) {D : Nat} (hD : D ≤ 4) {p : BPoly}
    (hp : W D (G ++ L) (U ||| B.selectors) p) (hpU : p.VarsIn U) : W D G U p := by
  by_cases h1 : BPoly.one ∈ B.args
  · exact oneBlock_const hG hB hL h1 hp hpU
  · by_cases hh : B.h = 1
    · exact oneBlock_one hG hB hL h1 hh hD hp hpU
    · exact oneBlock_acc hG hB hL h1 (by have := hB.acc; omega) hD hp hpU

/-! ### Leveled Packages, Krajíček Stratification, and Theorem A -/

def selOf (Bs : List Block) : Nat := listMask (Bs.flatMap fun B => B.sel.flatten)

theorem selOf_nil : selOf [] = 0 := rfl
theorem selOf_cons (B : Block) (Bs : List Block) : selOf (B :: Bs) = B.selectors ||| selOf Bs := by
  simp [selOf, Block.selectors, listMask_append]
theorem selOf_singleton (B : Block) : selOf [B] = B.selectors := by
  simp [selOf, Block.selectors]
theorem selOf_append (Bs Cs : List Block) : selOf (Bs ++ Cs) = selOf Bs ||| selOf Cs := by
  simp [selOf, List.flatMap_append, listMask_append]

def LeveledL : Nat → List (Block × List Gen) → Prop
  | _, [] => True
  | U, (B, L) :: rest => B.WF U ∧ CompanionList B L ∧ LeveledL (U ||| B.selectors) rest

def Leveled : Nat → List Block → Prop
  | _, [] => True
  | U, B :: Bs => B.WF U ∧ Leveled (U ||| B.selectors) Bs

theorem leveled_iff_leveledL : ∀ (U : Nat) (Bs : List Block),
    Leveled U Bs ↔ LeveledL U (Bs.map fun B => (B, B.companions))
  | _, [] => by simp [Leveled, LeveledL]
  | U, B :: Bs => by
    simp only [Leveled, LeveledL, List.map_cons, leveled_iff_leveledL (U ||| B.selectors) Bs]
    exact ⟨fun h => ⟨h.1, companionList_companions B, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem leveledL_append_single : ∀ (U : Nat) (ps : List (Block × List Gen)) (B : Block) (L : List Gen),
    LeveledL U (ps ++ [(B, L)]) ↔ LeveledL U ps ∧ B.WF (U ||| selOf (ps.map Prod.fst)) ∧ CompanionList B L
  | U, [], B, L => by simp [LeveledL, selOf_nil]
  | U, (B', L') :: ps, B, L => by
    simp only [List.cons_append, LeveledL, List.map_cons, selOf_cons,
      leveledL_append_single (U ||| B'.selectors) ps B L, Nat.or_assoc]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩,
           fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

theorem leveledL_varsIn : ∀ (U : Nat) (ps : List (Block × List Gen)), LeveledL U ps →
    ∀ e ∈ ps.flatMap Prod.snd, e.poly.VarsIn (U ||| selOf (ps.map Prod.fst))
  | _, [], _ => by simp
  | U, (B, L) :: ps, h => by
    intro e he
    rw [List.flatMap_cons, List.mem_append] at he
    simp only [List.map_cons, selOf_cons]
    rcases he with he | he
    · exact (CompanionList.varsIn h.1 h.2.1 e he).mono (by
        rw [subMask_iff_testBit]; intro i hi
        simp only [Nat.testBit_or, Bool.or_eq_true] at hi ⊢
        rcases hi with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2))
    · have := leveledL_varsIn (U ||| B.selectors) ps h.2.2 e he
      exact this.mono (by
        rw [subMask_iff_testBit]; intro i hi
        simp only [Nat.testBit_or, Bool.or_eq_true] at hi ⊢
        rcases hi with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3))

theorem theoremA_lists (old : Nat) {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old) {D : Nat}
    (hD : D ≤ 4) (ps : List (Block × List Gen)) (hps : LeveledL old ps) {p : BPoly}
    (hp : W D (F ++ ps.flatMap Prod.snd) (old ||| selOf (ps.map Prod.fst)) p) (hpU : p.VarsIn old) :
    R old D F p := by
  induction ps using list_rev_ind generalizing p with
  | hnil => simpa [R, selOf_nil] using hp
  | hsnoc ps x ih =>
    obtain ⟨B, L⟩ := x
    rw [leveledL_append_single] at hps
    obtain ⟨hps, hB, hL⟩ := hps
    let U := old ||| selOf (ps.map Prod.fst)
    have hG : ∀ f ∈ F ++ ps.flatMap Prod.snd, f.poly.VarsIn U := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact (hF f hf).mono (subMask_lor_left old _)
      · exact leveledL_varsIn old ps hps f hf
    have hp' : W D ((F ++ ps.flatMap Prod.snd) ++ L) (U ||| B.selectors) p := by
      simpa [List.flatMap_append, List.map_append, selOf_append, selOf_singleton,
        Nat.or_assoc, List.append_assoc, U] using hp
    exact ih hps (oneBlock hG hB hL hD hp' (hpU.mono (subMask_lor_left old _))) hpU

theorem theoremA (old : Nat) {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old) (E : Package)
    (hE : Leveled old E.blocks) {D : Nat} (hD : D ≤ 4) (p : BPoly) :
    C old D F E p ↔ R old D F p := by
  constructor
  · intro hp
    have hps := (leveled_iff_leveledL old E.blocks).mp hE
    refine theoremA_lists old hF hD _ hps ?_ hp.2
    have h1 : (E.blocks.map fun B => (B, B.companions)).flatMap Prod.snd = E.gens := by
      simp [Package.gens, List.flatMap_map]
    have h2 : (E.blocks.map fun B => (B, B.companions)).map Prod.fst = E.blocks := by
      simp [List.map_map, Function.comp_def]
    rw [h1, h2]
    exact hp.1
  · exact R_le_C hF E

theorem degree_floor_nat (old d D : Nat) {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hNS : ∀ D', R old D' F BPoly.one → d ≤ D') (E : Package) (hE : Leveled old E.blocks)
    (h : HasExtRefutation old D F E) : min d 5 ≤ D := by
  by_cases hD : D ≤ 4
  · have h1 : R old D F BPoly.one := (theoremA old hF E hE hD BPoly.one).mp h
    exact Nat.le_trans (Nat.min_le_left d 5) (hNS D h1)
  · exact Nat.le_trans (Nat.min_le_right d 5) (by omega)

structure LevelPackage where
  levels : List (List Block)

def levelSels (ls : List (List Block)) : List Nat := ls.flatten.flatMap fun B => B.sel.flatten

def LevelsOK : Nat → List (List Block) → Prop
  | _, [] => True
  | U, lvl :: rest =>
      (∀ B ∈ lvl, 1 ≤ B.h ∧ (∀ l ∈ B.sel, l.length = B.args.length) ∧ ∀ g ∈ B.args, g.VarsIn U) ∧
      LevelsOK (U ||| selOf lvl) rest

def LevelPackage.WF (old : Nat) (P : LevelPackage) : Prop :=
  LevelsOK old P.levels ∧ (levelSels P.levels).Nodup ∧ ∀ v ∈ levelSels P.levels, old.testBit v = false

def LevelPackage.toPackage (P : LevelPackage) : Package := ⟨P.levels.flatten⟩

theorem leveled_append : ∀ (U : Nat) (Bs Cs : List Block),
    Leveled U (Bs ++ Cs) ↔ Leveled U Bs ∧ Leveled (U ||| selOf Bs) Cs
  | U, [], Cs => by simp [Leveled, selOf_nil]
  | U, B :: Bs, Cs => by
    simp only [List.cons_append, Leveled, leveled_append (U ||| B.selectors) Bs Cs, selOf_cons,
      Nat.or_assoc, and_assoc]

theorem leveled_level : ∀ (V : Nat) (lvl : List Block),
    (∀ B ∈ lvl, 1 ≤ B.h ∧ (∀ l ∈ B.sel, l.length = B.args.length) ∧ ∀ g ∈ B.args, g.VarsIn V) →
    (lvl.flatMap fun B => B.sel.flatten).Nodup →
    (∀ v ∈ lvl.flatMap fun B => B.sel.flatten, V.testBit v = false) →
    Leveled V lvl
  | _, [], _, _, _ => trivial
  | V, B :: rest, hB, hnd, hfr => by
    rw [List.flatMap_cons] at hnd hfr
    have hnd' := List.nodup_append.mp hnd
    refine ⟨⟨(hB B (List.mem_cons_self ..)).1, (hB B (List.mem_cons_self ..)).2.1, hnd'.1,
      fun v hv => hfr v (List.mem_append_left _ hv), (hB B (List.mem_cons_self ..)).2.2⟩, ?_⟩
    refine leveled_level (V ||| B.selectors) rest (fun C hC => ?_) hnd'.2.1 (fun v hv => ?_)
    · obtain ⟨h1, h2, h3⟩ := hB C (List.mem_cons_of_mem _ hC)
      exact ⟨h1, h2, fun g hg => (h3 g hg).mono (subMask_lor_left V B.selectors)⟩
    · rw [Nat.testBit_or, hfr v (List.mem_append_right _ hv), Bool.false_or]
      cases hs : B.selectors.testBit v
      · rfl
      · exfalso
        have hvB : v ∈ B.sel.flatten := (testBit_listMask_iff _ _).mp hs
        exact hnd'.2.2 v hvB v hv rfl

theorem leveled_levels : ∀ (U : Nat) (ls : List (List Block)),
    LevelsOK U ls → (levelSels ls).Nodup → (∀ v ∈ levelSels ls, U.testBit v = false) → Leveled U ls.flatten
  | _, [], _, _, _ => trivial
  | U, lvl :: rest, hok, hnd, hfr => by
    simp only [levelSels, List.flatten_cons, List.flatMap_append] at hnd hfr
    have hnd' := List.nodup_append.mp hnd
    rw [List.flatten_cons, leveled_append]
    refine ⟨leveled_level U lvl hok.1 hnd'.1 (fun v hv => hfr v (List.mem_append_left _ hv)), ?_⟩
    refine leveled_levels (U ||| selOf lvl) rest hok.2 hnd'.2.1 (fun v hv => ?_)
    rw [Nat.testBit_or, hfr v (List.mem_append_right _ hv), Bool.false_or]
    cases hs : (selOf lvl).testBit v
    · rfl
    · exfalso
      have hvl : v ∈ lvl.flatMap fun B => B.sel.flatten := (testBit_listMask_iff _ _).mp hs
      exact hnd'.2.2 v hvl v hv rfl

theorem LevelPackage.WF.leveled {old : Nat} {P : LevelPackage} (h : P.WF old) :
    Leveled old P.toPackage.blocks :=
  leveled_levels old P.levels h.1 h.2.1 h.2.2

/-- Target 2: Theorem A (Degree-Five Floor) — degree-four preservation for leveled, sub-list, and
Krajíček stratified packages, plus the degree floor `min d_NS 5 ≤ D`. -/
theorem theorem_a_degree_five_floor :
    (∀ old F, (∀ f ∈ F, f.poly.VarsIn old) → ∀ E, Leveled old E.blocks → ∀ D ≤ 4, ∀ p,
      C old D F E p ↔ R old D F p) ∧
    (∀ old F, (∀ f ∈ F, f.poly.VarsIn old) → ∀ (P : LevelPackage), P.WF old → ∀ D ≤ 4, ∀ p,
      C old D F P.toPackage p ↔ R old D F p) ∧
    (∀ old d D F, (∀ f ∈ F, f.poly.VarsIn old) → (∀ D', R old D' F BPoly.one → d ≤ D') →
      ∀ E, Leveled old E.blocks → HasExtRefutation old D F E → min d 5 ≤ D) :=
  ⟨fun old _ hF E hE _ hD p => theoremA old hF E hE hD p,
   fun old _ hF P hP _ hD p => theoremA old hF P.toPackage hP.leveled hD p,
   fun old d D _ hF hNS E hE h => degree_floor_nat old d D hF hNS E hE h⟩

/-! ## Section 4: Theorem C2 (Two-Bit Preservation) & Three-Variable Sharpness -/

structure AffineCompletion (old : Nat) (E : Package) (σ : Nat → BPoly) : Prop where
  vars : ∀ v, E.sel.testBit v = true → (σ v).VarsIn old
  deg : ∀ v, E.sel.testBit v = true → (σ v).DegLE 1
  comp : ∀ g ∈ E.gens, BPoly.subst (BPoly.selSubst E.sel σ) g.poly = BPoly.zero

def aff2 (c : Bool × Bool × Bool) (β : Bool × Bool) : Bool :=
  xor (xor c.1 (c.2.1 && β.1)) (c.2.2 && β.2)

def allAff2 : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

def allSq : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def findAffInd (g : Bool × Bool → Bool) (p : Bool × Bool) : Bool × Bool × Bool :=
  match allAff2.find? fun c => allSq.all fun β => (aff2 c β && g β) == (β == p) with
  | some c => c
  | none => (false, false, false)

theorem twoPoint_core_constructive :
    ∀ (b00 b01 b10 b11 p1 p2 : Bool),
      let g : Bool × Bool → Bool := fun β =>
        if β.1 then (if β.2 then b11 else b10) else (if β.2 then b01 else b00)
      g (p1, p2) = true →
      (allSq.all (fun β => g β) = true) ∨
      (allSq.all (fun β => (aff2 (findAffInd g (p1, p2)) β && g β) == (β == (p1, p2))) = true) := by
  decide

theorem mem_allSq (β : Bool × Bool) : β ∈ allSq := by
  rcases β with ⟨x, y⟩; cases x <;> cases y <;> simp [allSq]

theorem twoPoint_core (g : Bool × Bool → Bool) (p : Bool × Bool) (hp : g p = true) :
    (∀ β, g β = true) ∨
    (∀ β, (aff2 (findAffInd g p) β && g β) = decide (β = p)) := by
  have hg : g = fun β => if β.1 then (if β.2 then g (true, true) else g (true, false))
                         else (if β.2 then g (false, true) else g (false, false)) := by
    funext ⟨x, y⟩; cases x <;> cases y <;> rfl
  rcases p with ⟨p1, p2⟩
  have h := twoPoint_core_constructive (g (false, false)) (g (false, true)) (g (true, false)) (g (true, true)) p1 p2
  rw [← hg] at h
  rcases h hp with hall | hind
  · exact Or.inl fun β => List.all_eq_true.mp hall β (mem_allSq β)
  · right; intro β
    have hb := beq_iff_eq.mp (List.all_eq_true.mp hind β (mem_allSq β))
    rw [hb]
    by_cases heq : β = (p1, p2)
    · subst heq; simp
    · simp [heq]

def addAff2 (c1 c2 : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor c1.1 c2.1, xor c1.2.1 c2.2.1, xor c1.2.2 c2.2.2)

theorem aff2_add (c1 c2 : Bool × Bool × Bool) (β : Bool × Bool) :
    aff2 (addAff2 c1 c2) β = xor (aff2 c1 β) (aff2 c2 β) := by
  rcases c1 with ⟨a1, b1, d1⟩; rcases c2 with ⟨a2, b2, d2⟩; rcases β with ⟨x, y⟩
  cases a1 <;> cases b1 <;> cases d1 <;> cases a2 <;> cases b2 <;> cases d2 <;> cases x <;> cases y <;> rfl

theorem aff2_zero (β : Bool × Bool) : aff2 (false, false, false) β = false := by
  rcases β with ⟨x, y⟩; cases x <;> cases y <;> rfl

def sumAff2 : List (Bool × Bool × Bool) → Bool × Bool × Bool
  | [] => (false, false, false)
  | c :: cs => addAff2 c (sumAff2 cs)

theorem aff2_sumAff2 (cs : List (Bool × Bool × Bool)) (β : Bool × Bool) :
    aff2 (sumAff2 cs) β = xorList (cs.map fun c => aff2 c β) := by
  induction cs with
  | nil => exact aff2_zero β
  | cons c rest ih => simp [sumAff2, aff2_add, xorList, ih]

theorem xorList_fin_single {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    xorList ((List.finRange n).map fun j => if j = k then f j else false) = f k := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → k ∈ l →
      xorList (l.map fun j => if j = k then f j else false) = f k := by
    intro l hnd hk
    induction l with
    | nil => cases hk
    | cons a rest ih =>
      have ha : a ∉ rest := (List.nodup_cons.mp hnd).1
      have hr : rest.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.map_cons, xorList]
      by_cases hak : a = k
      · subst hak
        have hfalse : rest.map (fun j => if j = a then f j else false) = rest.map (fun _ => false) := by
          apply List.map_congr_left; intro j hj
          have hne : j ≠ a := fun h => ha (h ▸ hj)
          simp [hne]
        rw [hfalse, xorList_map_false]; simp
      · simp only [hak, ↓reduceIte, Bool.false_xor]
        cases hk with
        | head => exact absurd rfl hak
        | tail _ hm => exact ih hr hm
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange k)

/-- Constructive Two-Point Lemma (Lemma 3 of Theorem C2) on `{0, 1}^2` with zero `Classical.choice`. -/
theorem lemma3_twoPoint {m : Nat} (G : Fin m → Bool × Bool → Bool) :
    ∃ c : Fin m → Bool × Bool × Bool, ∀ β : Bool × Bool,
      xorList ((List.finRange m).map fun j => aff2 (c j) β && G j β) =
        (List.finRange m).any fun j => G j β := by
  match hfind : (List.finRange m).find? (fun j => allSq.all (fun β => G j β)) with
  | some j0 =>
    have hj0_spec : allSq.all (fun β => G j0 β) = true :=
      List.find?_some (p := fun j => allSq.all (fun β => G j β)) hfind
    have hj0_all : ∀ β : Bool × Bool, G j0 β = true := fun β =>
      List.all_eq_true.mp hj0_spec β (mem_allSq β)
    refine ⟨fun j => if j = j0 then (true, false, false) else (false, false, false), fun β => ?_⟩
    have hany : ((List.finRange m).any fun j => G j β) = true :=
      List.any_eq_true.mpr ⟨j0, List.mem_finRange j0, hj0_all β⟩
    rw [hany]
    have hmap : ((List.finRange m).map fun j => aff2 (if j = j0 then (true, false, false) else (false, false, false)) β && G j β) =
        ((List.finRange m).map fun j => if j = j0 then G j β else false) := by
      apply List.map_congr_left; intro j _
      by_cases hjj : j = j0
      · subst hjj; simp [aff2]
      · simp [hjj, aff2_zero]
    rw [hmap, xorList_fin_single j0 (fun j => G j β), hj0_all β]
  | none =>
    have hno_all : ∀ j : Fin m, ¬ (∀ β, G j β = true) := by
      intro j hall
      have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      have hall_sq : allSq.all (fun β => G j β) = true := List.all_eq_true.mpr fun β _ => hall β
      exact hnone hall_sq
    let pickAt : Bool × Bool → Fin m → Bool × Bool × Bool := fun p =>
      match (List.finRange m).find? (fun j => G j p) with
      | some j => fun i => if i = j then findAffInd (G j) p else (false, false, false)
      | none => fun _ => (false, false, false)
    have hpick : ∀ (p β : Bool × Bool),
        xorList ((List.finRange m).map fun j => aff2 (pickAt p j) β && G j β) =
          (decide (β = p) && (List.finRange m).any fun j => G j p) := by
      intro p β
      unfold pickAt
      cases hf : (List.finRange m).find? (fun j => G j p) with
      | none =>
        have hany : ((List.finRange m).any fun j => G j p) = false := by
          cases ha : (List.finRange m).any fun j => G j p
          · rfl
          · exfalso
            obtain ⟨j, hj, hjp⟩ := List.any_eq_true.mp ha
            exact List.find?_eq_none.mp hf j hj hjp
        rw [hany, Bool.and_false]
        have : ((List.finRange m).map fun j => aff2 (false, false, false) β && G j β) =
            (List.finRange m).map fun _ => false :=
          List.map_congr_left fun j _ => by simp [aff2_zero]
        rw [this, xorList_map_false]
      | some j =>
        have hjp : G j p = true := List.find?_some (p := fun j => G j p) hf
        have hany : ((List.finRange m).any fun j => G j p) = true :=
          List.any_eq_true.mpr ⟨j, List.mem_finRange j, hjp⟩
        rw [hany, Bool.and_true]
        rcases twoPoint_core (G j) p hjp with hall | hind
        · exact absurd hall (hno_all j)
        · have hmap : ((List.finRange m).map fun i =>
              aff2 (if i = j then findAffInd (G j) p else (false, false, false)) β && G i β) =
              ((List.finRange m).map fun i => if i = j then aff2 (findAffInd (G j) p) β && G i β else false) := by
            apply List.map_congr_left; intro i _
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, aff2_zero]
          rw [hmap, xorList_fin_single j (fun i => aff2 (findAffInd (G j) p) β && G i β), hind β]
    refine ⟨fun j => sumAff2 (allSq.map fun p => pickAt p j), fun β => ?_⟩
    have hstep1 : ((List.finRange m).map fun j => aff2 (sumAff2 (allSq.map fun p => pickAt p j)) β && G j β) =
        ((List.finRange m).map fun j => xorList (allSq.map fun p => aff2 (pickAt p j) β && G j β)) := by
      apply List.map_congr_left; intro j _
      rw [aff2_sumAff2, List.map_map]
      have hcomm : (fun p => aff2 (pickAt p j) β && G j β) = fun p => G j β && aff2 (pickAt p j) β :=
        funext fun p => Bool.and_comm _ _
      rw [hcomm, xorList_map_and_left, Bool.and_comm]; rfl
    rw [hstep1, xorList_swap]
    have hstep2 : (allSq.map fun p => xorList ((List.finRange m).map fun j => aff2 (pickAt p j) β && G j β)) =
        (allSq.map fun p => decide (β = p) && (List.finRange m).any fun j => G j p) :=
      List.map_congr_left fun p _ => hpick p β
    rw [hstep2]
    rcases β with ⟨b1, b2⟩
    cases b1 <;> cases b2 <;> simp [allSq, xorList]

def TwoVarBlock (B : Block) : Prop :=
  ∃ a b : Nat, ∀ g ∈ B.args, g.VarsIn ((1 <<< a) ||| (1 <<< b))

theorem evalAt_BPoly_aff (A B' : BPoly) (c : Bool × Bool × Bool) (x : Nat → Bool) :
    BPoly.evalAt x (BPoly.add (BPoly.add (BPoly.smulBool c.1 BPoly.one) (BPoly.smulBool c.2.1 A))
                              (BPoly.smulBool c.2.2 B')) =
      aff2 c (BPoly.evalAt x A, BPoly.evalAt x B') := by
  simp only [BPoly.evalAt_add, aff2]
  cases c.1 <;> cases c.2.1 <;> cases c.2.2 <;> simp [BPoly.smulBool, BPoly.evalAt_one, BPoly.evalAt_zero]

def updateSel (rows : List (List Nat)) (vals : List BPoly) (τ : Nat → BPoly) (v : Nat) : BPoly :=
  match rows with
  | [] => τ v
  | row :: rest =>
    match (row.zip vals).find? (fun p => p.1 == v) with
    | some p => p.2
    | none => updateSel rest vals τ v

theorem updateSel_not_mem (rows : List (List Nat)) (vals : List BPoly) (τ : Nat → BPoly)
    {v : Nat} (hv : v ∉ rows.flatten) : updateSel rows vals τ v = τ v := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at hv
    unfold updateSel
    have hnone : (row.zip vals).find? (fun p => p.1 == v) = none := by
      rw [List.find?_eq_none]; intro p hp
      have hmem : p.1 ∈ row := (List.of_mem_zip hp).1
      have hne : p.1 ≠ v := fun h => hv.1 (h ▸ hmem)
      simp [hne]
    rw [hnone]
    exact ih hv.2

theorem updateSel_mem (rows : List (List Nat)) (vals : List BPoly) (τ : Nat → BPoly)
    (hnd : rows.flatten.Nodup) (hlen : ∀ r ∈ rows, r.length = vals.length)
    {row : List Nat} (hrow : row ∈ rows) {j : Nat} (hj : j < row.length) :
    updateSel rows vals τ (row[j]'hj) = vals[j]'(by rw [← hlen row hrow]; exact hj) := by
  induction rows with
  | nil => cases hrow
  | cons r0 rest ih =>
    rw [List.flatten_cons] at hnd
    have hnd' := List.nodup_append.mp hnd
    unfold updateSel
    cases hrow with
    | head =>
      have hjv : j < vals.length := by rw [← hlen row (List.mem_cons_self ..)]; exact hj
      have hzip_mem : (row[j]'hj, vals[j]'hjv) ∈ row.zip vals := by
        rw [List.mem_iff_getElem]
        have hzlen : j < (row.zip vals).length := by
          rw [List.length_zip, hlen row (List.mem_cons_self ..), Nat.min_self]; exact hjv
        exact ⟨j, hzlen, by simp⟩
      cases hf : (row.zip vals).find? (fun p => p.1 == row[j]'hj) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hf _ hzip_mem
        exact absurd (nat_beq_self _) this
      | some p =>
        have hpmem := List.mem_of_find?_eq_some hf
        have hpeq : p.1 = row[j]'hj :=
          beq_iff_eq.mp (List.find?_some (p := fun p : Nat × BPoly => p.1 == row[j]'hj) hf)
        obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hpmem
        have hk1 : k < row.length := (Nat.lt_min.mp (by rwa [List.length_zip] at hk)).1
        have hk2 : k < vals.length := (Nat.lt_min.mp (by rwa [List.length_zip] at hk)).2
        have hp1 : p.1 = row[k]'hk1 := by rw [← hpk]; simp
        have hp2 : p.2 = vals[k]'hk2 := by rw [← hpk]; simp
        have hkj : k = j := nodup_getElem_inj hnd'.1 hk1 hj (hp1.symm.trans hpeq)
        subst hkj
        exact hp2
    | tail _ hmem =>
      have hnot : (row[j]'hj) ∉ r0 := by
        intro hin
        have h2 : (row[j]'hj) ∈ rest.flatten := List.mem_flatten.mpr ⟨row, hmem, List.getElem_mem hj⟩
        exact hnd'.2.2 _ hin _ h2 rfl
      have hnone : (r0.zip vals).find? (fun p => p.1 == row[j]'hj) = none := by
        rw [List.find?_eq_none]; intro p hp
        have hne : p.1 ≠ row[j]'hj := fun h => hnot (h ▸ (List.of_mem_zip hp).1)
        simp [hne]
      rw [hnone]
      exact ih hnd'.2.1 (fun r hr => hlen r (List.mem_cons_of_mem _ hr)) hmem

theorem updateSel_prop {P : BPoly → Prop} (rows : List (List Nat)) (vals : List BPoly) (τ : Nat → BPoly)
    (hvals : ∀ q ∈ vals, P q) (hτ : ∀ v, P (τ v)) (v : Nat) : P (updateSel rows vals τ v) := by
  induction rows with
  | nil => exact hτ v
  | cons row rest ih =>
    unfold updateSel
    cases hf : (row.zip vals).find? (fun p => p.1 == v) with
    | none => exact ih
    | some p => exact hvals p.2 (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2

theorem twoVar_completion_aux (old : Nat) (Bs : List Block) (hlev : Leveled old Bs)
    (htwo : ∀ B ∈ Bs, TwoVarBlock B) :
    ∃ σ : Nat → BPoly,
      (∀ v, (σ v).VarsIn old ∧ (σ v).DegLE 1) ∧
      (∀ B ∈ Bs, ∀ g ∈ B.companions,
        BPoly.subst (BPoly.selSubst (selOf Bs) σ) g.poly = BPoly.zero) := by
  induction Bs using list_rev_ind with
  | hnil =>
    refine ⟨fun _ => BPoly.zero, fun _ => ⟨BPoly.varsIn_zero old, BPoly.degLE_zero 1⟩, ?_⟩
    intro _ h; cases h
  | hsnoc Bs B ih =>
    rw [leveled_append] at hlev
    obtain ⟨hlevBs, hB, _⟩ := hlev
    obtain ⟨σ, hσprop, hσkill⟩ := ih hlevBs (fun C hC => htwo C (List.mem_append_left _ hC))
    obtain ⟨a, b, hab⟩ := htwo B (List.mem_append_right _ (List.mem_singleton_self B))
    let U := old ||| selOf Bs
    let τ : Nat → BPoly := BPoly.selSubst (selOf Bs) σ
    have hτaff : ∀ v, U.testBit v = true → (τ v).VarsIn old ∧ (τ v).DegLE 1 := by
      intro v hv
      dsimp only [τ]
      by_cases hs : (selOf Bs).testBit v = true
      · rw [BPoly.selSubst_of_mem σ hs]; exact hσprop v
      · have hsf : (selOf Bs).testBit v = false := by cases hc : (selOf Bs).testBit v <;> simp_all
        rw [BPoly.selSubst_of_not_mem σ hsf]
        rw [Nat.testBit_or, hsf, Bool.or_false] at hv
        exact ⟨BPoly.varsIn_Xv hv, BPoly.degLE_Xv v⟩
    let A : BPoly := if U.testBit a then τ a else BPoly.zero
    let B' : BPoly := if U.testBit b then τ b else BPoly.zero
    have hA : A.VarsIn old ∧ A.DegLE 1 := by
      dsimp only [A]; split; exact hτaff a ‹_›; exact ⟨BPoly.varsIn_zero old, BPoly.degLE_zero 1⟩
    have hB' : B'.VarsIn old ∧ B'.DegLE 1 := by
      dsimp only [B']; split; exact hτaff b ‹_›; exact ⟨BPoly.varsIn_zero old, BPoly.degLE_zero 1⟩
    let M := B.args.length
    let G : Fin M → Bool × Bool → Bool := fun j β =>
      BPoly.evalAt (fun v => if v = a then β.1 else if v = b then β.2 else false) (B.args[j.val])
    obtain ⟨c, hc⟩ := lemma3_twoPoint G
    let mkAff : Bool × Bool × Bool → BPoly := fun t =>
      BPoly.add (BPoly.add (BPoly.smulBool t.1 BPoly.one) (BPoly.smulBool t.2.1 A)) (BPoly.smulBool t.2.2 B')
    let vals : List BPoly := (List.finRange M).map fun j => mkAff (c j)
    have hvals_len : vals.length = M := by simp [vals]
    have hvals_prop : ∀ q ∈ vals, q.VarsIn old ∧ q.DegLE 1 := by
      intro q hq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      have h1 : (BPoly.smulBool (c j).1 BPoly.one).VarsIn old ∧ (BPoly.smulBool (c j).1 BPoly.one).DegLE 1 := by
        cases (c j).1 <;> simp [BPoly.smulBool]
        · exact ⟨BPoly.varsIn_zero old, BPoly.degLE_zero 1⟩
        · exact ⟨BPoly.varsIn_one old, BPoly.degLE_one 1⟩
      have h2 : (BPoly.smulBool (c j).2.1 A).VarsIn old ∧ (BPoly.smulBool (c j).2.1 A).DegLE 1 := by
        cases (c j).2.1 <;> simp [BPoly.smulBool]
        · exact ⟨BPoly.varsIn_zero old, BPoly.degLE_zero 1⟩
        · exact hA
      have h3 : (BPoly.smulBool (c j).2.2 B').VarsIn old ∧ (BPoly.smulBool (c j).2.2 B').DegLE 1 := by
        cases (c j).2.2 <;> simp [BPoly.smulBool]
        · exact ⟨BPoly.varsIn_zero old, BPoly.degLE_zero 1⟩
        · exact hB'
      exact ⟨(h1.1.add h2.1).add h3.1, (h1.2.add h2.2).add h3.2⟩
    let σ' : Nat → BPoly := updateSel B.sel vals σ
    have hσ'prop : ∀ v, (σ' v).VarsIn old ∧ (σ' v).DegLE 1 :=
      updateSel_prop B.sel vals σ hvals_prop hσprop
    have hagree_U : ∀ v, U.testBit v = true →
        BPoly.selSubst (selOf (Bs ++ [B])) σ' v = τ v := by
      intro v hv
      have hnotB : v ∉ B.sel.flatten := fun hm => by
        rw [hB.fresh v hm] at hv; cases hv
      have hBf : B.selectors.testBit v = false := by
        cases hc' : B.selectors.testBit v
        · rfl
        · exact absurd ((testBit_listMask_iff _ _).mp hc') hnotB
      have hsel_eq : (selOf (Bs ++ [B])).testBit v = (selOf Bs).testBit v := by
        rw [selOf_append, selOf_singleton, Nat.testBit_or, hBf, Bool.or_false]
      dsimp only [τ, σ', BPoly.selSubst]
      rw [hsel_eq]
      split
      · exact updateSel_not_mem B.sel vals σ hnotB
      · rfl
    refine ⟨σ', hσ'prop, ?_⟩
    intro C hC g hg
    rcases List.mem_append.mp hC with hCBs | hCB
    · have hvars_C : g.poly.VarsIn U := by
        have hps := (leveled_iff_leveledL old Bs).mp hlevBs
        have hmem : g ∈ (Bs.map fun D => (D, D.companions)).flatMap Prod.snd := by
          rw [List.mem_flatMap]; exact ⟨(C, C.companions), List.mem_map_of_mem hCBs, hg⟩
        have hv := leveledL_varsIn old _ hps g hmem
        have hfst : (Bs.map fun D => (D, D.companions)).map Prod.fst = Bs := by simp [List.map_map, Function.comp_def]
        rwa [hfst] at hv
      rw [BPoly.subst_congr hvars_C hagree_U]
      exact hσkill C hCBs g hg
    · simp only [List.mem_singleton] at hCB; rw [hCB] at hg
      obtain ⟨arg, harg, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i0, hi0, hargi0⟩ := List.mem_iff_getElem.mp harg
      apply BPoly.eq_zero_of_evalAt_false; intro x
      rw [BPoly.evalAt_subst, BPoly.evalAt_mul]
      have harg_eval : ∀ j : Fin M,
          BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst (selOf (Bs ++ [B])) σ' v)) (B.args[j.val]) =
            G j (BPoly.evalAt x A, BPoly.evalAt x B') := by
        intro j
        have hvars1 : (B.args[j.val]).VarsIn U := hB.args _ (List.getElem_mem _)
        have hvars2 : (B.args[j.val]).VarsIn ((1 <<< a) ||| (1 <<< b)) := hab _ (List.getElem_mem _)
        have hvars_both : (B.args[j.val]).VarsIn (U &&& ((1 <<< a) ||| (1 <<< b))) := by
          intro m hm; rw [subMask_iff_testBit]; intro i hi
          rw [Nat.testBit_and, (subMask_iff_testBit _ _).mp (hvars1 m hm) i hi,
              (subMask_iff_testBit _ _).mp (hvars2 m hm) i hi]; rfl
        apply BPoly.evalAt_congr hvars_both; intro v hv
        rw [Nat.testBit_and, Bool.and_eq_true] at hv
        have hv2 := hv.2
        rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft,
            Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv2
        rw [hagree_U v hv.1]
        rcases hv2 with rfl | rfl
        · simp [A, hv.1]
        · by_cases hba : b = a
          · subst hba; simp [A, hv.1]
          · simp [B', hv.1, hba]
      by_cases hgi : G ⟨i0, hi0⟩ (BPoly.evalAt x A, BPoly.evalAt x B') = false
      · have : BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst (selOf (Bs ++ [B])) σ' v)) arg = false := by
          rw [← hargi0]; exact (harg_eval ⟨i0, hi0⟩).trans hgi
        rw [this, Bool.false_and]
      · have hgi_true : G ⟨i0, hi0⟩ (BPoly.evalAt x A, BPoly.evalAt x B') = true := by
          cases h : G ⟨i0, hi0⟩ (BPoly.evalAt x A, BPoly.evalAt x B')
          · exact absurd h hgi
          · rfl
        have hsel_fac : BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst (selOf (Bs ++ [B])) σ' v)) B.factor = false := by
          unfold Block.factor
          rw [BPoly.evalAt_prodList, my_all_eq_false]
          have h0 : 0 < B.h := hB.acc
          refine ⟨BPoly.add BPoly.one (B.selSum 0), List.mem_map_of_mem (List.mem_range.mpr h0), ?_⟩
          rw [BPoly.evalAt_add, BPoly.evalAt_one]
          let row0 := B.sel.getD 0 []
          have hrow0mem : row0 ∈ B.sel := by
            have hget : B.sel[0]? = some (B.sel[0]'h0) := List.getElem?_eq_getElem h0
            have : row0 = B.sel[0]'h0 := by simp [row0, hget]
            rw [this]; exact List.getElem_mem h0
          have hlen0 : row0.length = M := hB.rows row0 hrow0mem
          have hsum_eq : B.selSum 0 = sumFin fun j : Fin M =>
              BPoly.mul (BPoly.Xv (row0[j.val]'(by rw [hlen0]; exact j.isLt))) (B.args[j.val]) :=
            zip_sumList_fin row0 B.args M hlen0 rfl (fun r0 g0 => BPoly.mul (BPoly.Xv r0) g0)
          rw [hsum_eq, sumFin, BPoly.evalAt_sumList, List.map_map]
          have hmap_ev : ((List.finRange M).map (fun j : Fin M =>
              BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst (selOf (Bs ++ [B])) σ' v))
                (BPoly.mul (BPoly.Xv (row0[j.val]'(by rw [hlen0]; exact j.isLt))) (B.args[j.val])))) =
              ((List.finRange M).map fun j : Fin M => aff2 (c j) (BPoly.evalAt x A, BPoly.evalAt x B') &&
                G j (BPoly.evalAt x A, BPoly.evalAt x B')) := by
            apply List.map_congr_left; intro j _
            rw [BPoly.evalAt_mul, BPoly.evalAt_Xv, harg_eval j]
            have hmem_sel : (selOf (Bs ++ [B])).testBit (row0[j.val]'(by rw [hlen0]; exact j.isLt)) = true := by
              rw [selOf_append, selOf_singleton, Nat.testBit_or]
              have hrb : B.selectors.testBit (row0[j.val]'(by rw [hlen0]; exact j.isLt)) = true :=
                (testBit_listMask_iff _ _).mpr (List.mem_flatten.mpr ⟨row0, hrow0mem, List.getElem_mem _⟩)
              rw [hrb, Bool.or_true]
            rw [BPoly.selSubst_of_mem σ' hmem_sel]
            have hupd : σ' (row0[j.val]'(by rw [hlen0]; exact j.isLt)) = mkAff (c j) := by
              have hu := updateSel_mem B.sel vals σ hB.nodup (fun r hr => by rw [hvals_len]; exact hB.rows r hr) hrow0mem (by rw [hlen0]; exact j.isLt)
              have hvj : vals[j.val]'(by rw [hvals_len]; exact j.isLt) = mkAff (c j) := by simp [vals]
              exact hu.trans hvj
            rw [hupd, evalAt_BPoly_aff]
          have hcomp : List.map
              ((BPoly.evalAt fun v => BPoly.evalAt x (BPoly.selSubst (selOf (Bs ++ [B])) σ' v)) ∘
                fun j : Fin M => (BPoly.Xv (row0[j.val]'(by rw [hlen0]; exact j.isLt))).mul B.args[j.val])
              (List.finRange M) =
              ((List.finRange M).map fun j : Fin M => aff2 (c j) (BPoly.evalAt x A, BPoly.evalAt x B') &&
                G j (BPoly.evalAt x A, BPoly.evalAt x B')) := hmap_ev
          rw [hcomp, hc (BPoly.evalAt x A, BPoly.evalAt x B')]
          have hany : ((List.finRange M).any fun j => G j (BPoly.evalAt x A, BPoly.evalAt x B')) = true :=
            List.any_eq_true.mpr ⟨⟨i0, hi0⟩, List.mem_finRange _, hgi_true⟩
          rw [hany]; decide
        rw [hsel_fac, Bool.and_false]

theorem twoVar_completion (old : Nat) (E : Package) (hlev : Leveled old E.blocks)
    (htwo : ∀ B ∈ E.blocks, TwoVarBlock B) : ∃ σ, AffineCompletion old E σ := by
  obtain ⟨σ, hprop, hkill⟩ := twoVar_completion_aux old E.blocks hlev htwo
  refine ⟨σ, ⟨fun v _ => (hprop v).1, fun v _ => (hprop v).2, ?_⟩⟩
  intro g hg
  obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
  exact hkill B hB g hgB

theorem affineCompletion_C_eq_R {old D : Nat} {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E : Package} {σ : Nat → BPoly} (hdisj : disjMask old E.sel = true)
    (hσ : AffineCompletion old E σ) (p : BPoly) : C old D F E p ↔ R old D F p := by
  have hW : ∀ q, Wext old D F E q → R old D F (BPoly.subst (BPoly.selSubst E.sel σ) q) := by
    intro q hq
    induction hq with
    | zero => exact W.zero
    | add _ _ ih1 ih2 => rw [BPoly.subst_add]; exact W.add ih1 ih2
    | row f hf m hm hd =>
      rw [BPoly.subst_mul, BPoly.subst_selSubst_X]
      have hmd : subMask (maskDiff m E.sel) old = true := by
        rw [subMask_iff_testBit]; intro i hi
        simp only [maskDiff, Nat.testBit_xor, Nat.testBit_and] at hi
        have hmi : m.testBit i = true := by
          cases h1 : m.testBit i <;> cases h2 : E.sel.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
        have hSi : E.sel.testBit i = false := by
          cases h1 : m.testBit i <;> cases h2 : E.sel.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
        have hsub := (subMask_iff_testBit m (old ||| E.sel)).mp hm i hmi
        rw [Nat.testBit_or, hSi, Bool.or_false] at hsub; exact hsub
      have hσ_vars : (BPoly.substMono σ (m &&& E.sel)).VarsIn old := by
        apply BPoly.substMonoAux_varsIn 0 (m &&& E.sel); intro i hi
        simp only [Nat.zero_add, Nat.testBit_and, Bool.and_eq_true] at hi ⊢
        exact hσ.vars i hi.2
      have hσ_deg : (BPoly.substMono σ (m &&& E.sel)).DegLE (monoDeg (m &&& E.sel)) := by
        have h1 := BPoly.substMono_degLE_selective (τ := σ) (S := E.sel) (e := 1) (m := m &&& E.sel) (fun v hv => by
          rw [Nat.testBit_and, Bool.and_eq_true] at hv
          simp only [hv.2, ↓reduceIte]; exact hσ.deg v hv.2)
        have hmd0 : maskDiff (m &&& E.sel) E.sel = 0 :=
          maskDiff_eq_zero_of_subMask (by rw [subMask_iff_testBit]; intro i hi; rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2)
        have haa : (m &&& E.sel) &&& E.sel = m &&& E.sel := by
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases m.testBit i <;> cases E.sel.testBit i <;> rfl
        rw [hmd0, haa, monoDeg_zero, Nat.zero_add, Nat.one_mul] at h1
        exact h1
      rcases List.mem_append.mp hf with hfF | hfE
      · have hffix : BPoly.subst (BPoly.selSubst E.sel σ) f.poly = f.poly :=
          BPoly.subst_eq_self (hF f hfF) (fun v hv => BPoly.selSubst_of_not_mem σ ((disjMask_iff_testBit old E.sel).mp hdisj v hv))
        rw [hffix, BPoly.mul_comm (BPoly.X (maskDiff m E.sel)), BPoly.mul_assoc]
        have hbase : W (monoDeg (maskDiff m E.sel) + f.charge) F old (BPoly.mul (BPoly.X (maskDiff m E.sel)) f.poly) :=
          W.row f hfF (maskDiff m E.sel) hmd (Nat.le_refl _)
        have hmul := mul_mem_W hσ_deg hσ_vars hbase
        have hsp := monoDeg_split m E.sel
        exact W_mono_D (by omega) hmul
      · rw [hσ.comp f hfE, BPoly.mul_zero]; exact W.zero
  constructor
  · rintro ⟨hpW, hpA⟩
    have hfix : BPoly.subst (BPoly.selSubst E.sel σ) p = p :=
      BPoly.subst_eq_self hpA (fun v hv => BPoly.selSubst_of_not_mem σ ((disjMask_iff_testBit old E.sel).mp hdisj v hv))
    rw [← hfix]
    exact hW p hpW
  · exact R_le_C hF E

theorem leveled_disj_sel : ∀ (old : Nat) (Bs : List Block), Leveled old Bs → disjMask old (selOf Bs) = true
  | old, [], _ => by rw [selOf_nil, disjMask_iff_land, Nat.and_zero]
  | old, B :: Bs, ⟨hB, hBs⟩ => by
    rw [selOf_cons, disjMask_iff_testBit]; intro i hi
    rw [Nat.testBit_or]
    have h1 := (disjMask_iff_testBit old B.selectors).mp hB.disjoint i hi
    have h2 := (disjMask_iff_testBit (old ||| B.selectors) (selOf Bs)).mp (leveled_disj_sel _ Bs hBs) i
      (by rw [Nat.testBit_or, hi]; rfl)
    rw [h1, h2]; rfl

theorem theoremC2 (old D : Nat) {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (E : Package) (hlev : Leveled old E.blocks) (htwo : ∀ B ∈ E.blocks, TwoVarBlock B) (p : BPoly) :
    C old D F E p ↔ R old D F p := by
  obtain ⟨σ, hσ⟩ := twoVar_completion old E hlev htwo
  exact affineCompletion_C_eq_R hF (leveled_disj_sel old E.blocks hlev) hσ p

/-! ### Sharpness at Three Variables: No Affine Completion for `(x, y, z)` and `TwoBit.Three` (`q ∈ C_5 \ R_5`) -/

def aff3 (c0 c1 c2 c3 x y z : Bool) : Bool :=
  xor (xor (xor c0 (c1 && x)) (c2 && y)) (c3 && z)

theorem threeVar_no_affine_fun :
    ¬ ∃ (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool),
      ∀ x y z : Bool,
        let s := xor (xor (aff3 a0 a1 a2 a3 x y z && x) (aff3 b0 b1 b2 b3 x y z && y))
                     (aff3 c0 c1 c2 c3 x y z && z)
        (x && !s) = false ∧ (y && !s) = false ∧ (z && !s) = false := by
  decide

theorem threeVar_deg2_completion :
    ∀ x y z : Bool,
      let s := xor (xor (true && x) ((!x) && y)) (((!x) && (!y)) && z)
      (x && !s) = false ∧ (y && !s) = false ∧ (z && !s) = false := by
  decide

/-! #### Concrete `TwoBit.Three` Sharpness Witness (`n_old = 4, D = 5, C_5 ≠ R_5`) -/

def tbThreeOld : Nat := 15
def tbThreeBase : List Gen := [⟨BPoly.ofList [0, 11], 3⟩]
def tbThreeBlock : Block := ⟨[BPoly.Xv 0, BPoly.Xv 1, BPoly.Xv 2], [[4, 5, 6]]⟩
def tbThreePkg : Package := ⟨[tbThreeBlock]⟩
def tbThreeQ : BPoly := BPoly.ofList [2, 4, 5, 6, 7, 11]

def tbThreeCertRows : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 3),
   (3, 0), (3, 3), (9, 2), (17, 0), (34, 0), (68, 0)]

def checkCertList (nbits old D : Nat) (F : List Gen) (E : Package) (rows : List (Nat × Nat)) (target : BPoly) : Bool :=
  let gens := F ++ E.gensFast nbits
  let U := old ||| E.sel
  let ok := rows.all fun r =>
    match gens[r.2]? with
    | none => false
    | some g => decide (r.1 < 2 ^ nbits) && subMask r.1 U && decide (bitCount nbits r.1 + g.charge ≤ D)
  let s := BPoly.sumLog 10 (rows.map fun r =>
    match gens[r.2]? with
    | none => BPoly.zero
    | some g => BPoly.mul (BPoly.X r.1) g.poly)
  E.argsBounded nbits && ok && (s == target)

theorem checkCertList_sound {nbits old D : Nat} {F : List Gen} {E : Package}
    {rows : List (Nat × Nat)} {target : BPoly}
    (h : checkCertList nbits old D F E rows target = true) : Wext old D F E target := by
  unfold checkCertList at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hbnd, hok⟩, hsum⟩ := h
  have hgf := Package.gensFast_eq hbnd
  rw [hgf, BPoly.sumLog_eq] at hsum
  rw [hgf] at hok
  rw [← hsum]
  apply W_sumList; intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  have hrok := List.all_eq_true.mp hok r hr
  cases hget : (F ++ E.gens)[r.2]? with
  | none => rw [hget] at hrok; cases hrok
  | some g =>
    rw [hget] at hrok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrok
    have hdeg : monoDeg r.1 + g.charge ≤ D := by
      rw [← bitCount_eq_monoDeg nbits r.1 hrok.1.1]; exact hrok.2
    exact W.row g (List.mem_of_getElem? hget) r.1 hrok.1.2 hdeg

theorem tbThree_q_in_C5 : C tbThreeOld 5 tbThreeBase tbThreePkg tbThreeQ := by
  refine ⟨checkCertList_sound (nbits := 7) (by decide : checkCertList 7 tbThreeOld 5 tbThreeBase tbThreePkg tbThreeCertRows tbThreeQ = true), ?_⟩
  intro m hm
  have h1 : tbThreeQ.terms.all (fun n => subMask n tbThreeOld) = true := by decide
  exact List.all_eq_true.mp h1 m hm

theorem tbThree_q_not_in_R5 : ¬ R tbThreeOld 5 tbThreeBase tbThreeQ := by
  intro hR
  have h7_zero : ∀ p, R tbThreeOld 5 tbThreeBase p → p.has 7 = false := by
    intro p hp
    induction hp with
    | zero => rfl
    | add _ _ ih1 ih2 => rw [BPoly.has_add, ih1, ih2]; rfl
    | row f hf m _ hd =>
      simp only [tbThreeBase, List.mem_singleton] at hf
      subst hf
      have hmle : monoDeg m ≤ 2 := by dsimp only at hd; omega
      have hne7 : m ≠ 7 := by
        intro heq; subst heq
        have hdeg7 : monoDeg 7 = 3 := by
          rw [← bitCount_eq_monoDeg 4 7 (by decide)]; decide
        omega
      have hne11 : (m ||| 11) ≠ 7 := by
        intro heq
        have hb := congrArg (fun x => x.testBit 3) heq
        rw [Nat.testBit_or] at hb
        have h11 : (11 : Nat).testBit 3 = true := by decide
        have h7 : (7 : Nat).testBit 3 = false := by decide
        rw [h11, Bool.or_true, h7] at hb; cases hb
      have hpoly : BPoly.mul (BPoly.X m) (BPoly.ofList [0, 11]) =
          BPoly.add (BPoly.X m) (BPoly.X (m ||| 11)) := by
        simp [BPoly.ofList, BPoly.sumList, BPoly.add_zero, BPoly.mul_add, BPoly.mul_X_X, Nat.or_zero]
      rw [hpoly, BPoly.has_add, BPoly.has_X, BPoly.has_X,
          beq_eq_false_iff_ne.mpr hne7, beq_eq_false_iff_ne.mpr hne11]; rfl
  have h1 := h7_zero tbThreeQ hR
  have h2 : tbThreeQ.has 7 = true := by decide
  rw [h2] at h1; cases h1

/-- Target 3: Theorem C2 (Two-Bit Preservation at all degrees `D`), constructive Two-Point Lemma,
3-variable affine impossibility & deg-2 completion, and `TwoBit.Three` sharpness (`q ∈ C_5 \ R_5`). -/
theorem theorem_c2_two_bit_preservation :
    (∀ (m : Nat) (G : Fin m → Bool × Bool → Bool),
      ∃ c : Fin m → Bool × Bool × Bool, ∀ β : Bool × Bool,
        xorList ((List.finRange m).map fun j => aff2 (c j) β && G j β) =
          (List.finRange m).any fun j => G j β) ∧
    (∀ old D F, (∀ f ∈ F, f.poly.VarsIn old) → ∀ E, Leveled old E.blocks →
      (∀ B ∈ E.blocks, TwoVarBlock B) → ∀ p, C old D F E p ↔ R old D F p) ∧
    (¬ ∃ (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool),
      ∀ x y z : Bool,
        let s := xor (xor (aff3 a0 a1 a2 a3 x y z && x) (aff3 b0 b1 b2 b3 x y z && y))
                     (aff3 c0 c1 c2 c3 x y z && z)
        (x && !s) = false ∧ (y && !s) = false ∧ (z && !s) = false) ∧
    (C tbThreeOld 5 tbThreeBase tbThreePkg tbThreeQ ∧ ¬ R tbThreeOld 5 tbThreeBase tbThreeQ) :=
  ⟨fun _ G => lemma3_twoPoint G,
   fun old D _ hF E hlev htwo p => theoremC2 old D hF E hlev htwo p,
   threeVar_no_affine_fun,
   ⟨tbThree_q_in_C5, tbThree_q_not_in_R5⟩⟩

/-! ## Section 5: Linear Functionals, Pseudo-Completions, Theorem P, Corollary P1 & Corollary P2 -/

structure LinFun where
  f : Nat → Bool

namespace LinFun

def eval (ℓ : LinFun) (p : BPoly) : Bool := xorList (p.terms.map ℓ.f)

theorem eval_zero (ℓ : LinFun) : ℓ.eval BPoly.zero = false := rfl

theorem eval_X (ℓ : LinFun) (m : Nat) : ℓ.eval (BPoly.X m) = ℓ.f m := by
  simp [eval, BPoly.X, xorList]

theorem eval_one (ℓ : LinFun) : ℓ.eval BPoly.one = ℓ.f 0 := eval_X ℓ 0

theorem eval_add (ℓ : LinFun) (p q : BPoly) :
    ℓ.eval (BPoly.add p q) = xor (ℓ.eval p) (ℓ.eval q) :=
  xorList_addTerms ℓ.f p.terms q.terms

theorem eval_sumList (ℓ : LinFun) (ps : List BPoly) :
    ℓ.eval (BPoly.sumList ps) = xorList (ps.map ℓ.eval) := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [BPoly.sumList, eval_add, xorList, ih]

end LinFun

def IsBaseDesign (old : Nat) (ℓ : LinFun) (D : Nat) (F : List Gen) : Prop :=
  ℓ.eval BPoly.one = true ∧ ∀ p, R old D F p → ℓ.eval p = false

def IsDesign (old : Nat) (ℓ : LinFun) (D : Nat) (F : List Gen) (E : Package) : Prop :=
  ℓ.eval BPoly.one = true ∧ ∀ p, Wext old D F E p → ℓ.eval p = false

theorem not_hasExtRefutation_of_isDesign {old D : Nat} {ℓ : LinFun} {F : List Gen} {E : Package}
    (h : IsDesign old ℓ D F E) : ¬ HasExtRefutation old D F E := fun hr => by
  have h1 := h.2 BPoly.one hr.1
  rw [h.1] at h1; cases h1

theorem one_not_mem_R_of_isBaseDesign {old D : Nat} {ℓ : LinFun} {F : List Gen}
    (h : IsBaseDesign old ℓ D F) : ¬ R old D F BPoly.one := fun hr => by
  have h1 := h.2 BPoly.one hr
  rw [h.1] at h1; cases h1

/-- Linear map `Ψ_φ(X m) = φ(m \ old) · X (m ∩ old)`. -/
def Psi (old : Nat) (φ : Nat → BPoly) (p : BPoly) : BPoly :=
  BPoly.linMap (fun m => BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old))) p

theorem Psi_zero (old : Nat) (φ : Nat → BPoly) : Psi old φ BPoly.zero = BPoly.zero := rfl
theorem Psi_X (old : Nat) (φ : Nat → BPoly) (m : Nat) :
    Psi old φ (BPoly.X m) = BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old)) := BPoly.linMap_X _ m
theorem Psi_add (old : Nat) (φ : Nat → BPoly) (p q : BPoly) :
    Psi old φ (BPoly.add p q) = BPoly.add (Psi old φ p) (Psi old φ q) := BPoly.linMap_add _ p q
theorem Psi_sumList (old : Nat) (φ : Nat → BPoly) (ps : List BPoly) :
    Psi old φ (BPoly.sumList ps) = BPoly.sumList (ps.map (Psi old φ)) := BPoly.linMap_sumList _ ps

theorem Psi_eq_self_of_varsIn {old : Nat} {φ : Nat → BPoly} (h1 : φ 0 = BPoly.one)
    {p : BPoly} (hp : p.VarsIn old) : Psi old φ p = p := by
  calc Psi old φ p
      = BPoly.sumList (p.terms.map fun m => BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old))) := rfl
    _ = BPoly.sumList (p.terms.map BPoly.X) := by
          congr 1; apply List.map_congr_left; intro m hm
          have hsub := hp m hm
          rw [maskDiff_eq_zero_of_subMask hsub, (subMask_iff_land m old).mp hsub, h1, BPoly.one_mul]
    _ = p := (BPoly.eq_sumList_X p).symm

/-- Lifted functional `ℓ_φ(p) = ℓ(Ψ_φ(p))`. -/
def ellPhi (old : Nat) (ℓ : LinFun) (φ : Nat → BPoly) : LinFun :=
  ⟨fun m => ℓ.eval (BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old)))⟩

theorem ellPhi_eval (old : Nat) (ℓ : LinFun) (φ : Nat → BPoly) (p : BPoly) :
    (ellPhi old ℓ φ).eval p = ℓ.eval (Psi old φ p) := by
  change xorList (p.terms.map fun m => ℓ.eval (BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old)))) =
    ℓ.eval (BPoly.sumList (p.terms.map fun m => BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old))))
  rw [LinFun.eval_sumList, List.map_map]; rfl

theorem ellPhi_eq_on_A {old : Nat} {ℓ : LinFun} {φ : Nat → BPoly} (h1 : φ 0 = BPoly.one)
    {p : BPoly} (hp : p.VarsIn old) : (ellPhi old ℓ φ).eval p = ℓ.eval p := by
  rw [ellPhi_eval, Psi_eq_self_of_varsIn h1 hp]

structure IsPseudoCompletion (old : Nat) (ℓ : LinFun) (D : Nat) (F : List Gen) (E : Package)
    (φ : Nat → BPoly) : Prop where
  one : φ 0 = BPoly.one
  vars : ∀ s, (φ s).VarsIn old
  deg : ∀ s, (φ s).DegLE (monoDeg s)
  kills : ∀ p, Wext old D F E p → ℓ.eval (Psi old φ p) = false

def Passes (old : Nat) (ℓ : LinFun) (D : Nat) (F : List Gen) (E : Package) : Prop :=
  ∃ φ, IsPseudoCompletion old ℓ D F E φ

theorem IsPseudoCompletion.kills_C {old D : Nat} {ℓ : LinFun} {F : List Gen} {E : Package}
    {φ : Nat → BPoly} (h : IsPseudoCompletion old ℓ D F E φ) {p : BPoly} (hp : C old D F E p) :
    ℓ.eval p = false := by
  rw [← Psi_eq_self_of_varsIn h.one hp.2]
  exact h.kills p hp.1

theorem IsPseudoCompletion.kills_R {old D : Nat} {ℓ : LinFun} {F : List Gen}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package} {φ : Nat → BPoly}
    (h : IsPseudoCompletion old ℓ D F E φ) {p : BPoly} (hp : R old D F p) : ℓ.eval p = false :=
  h.kills_C (R_le_C hF E hp)

theorem IsPseudoCompletion.isDesign {old D : Nat} {ℓ : LinFun} {F : List Gen} {E : Package}
    {φ : Nat → BPoly} (h : IsPseudoCompletion old ℓ D F E φ) (h1 : ℓ.eval BPoly.one = true) :
    IsDesign old (ellPhi old ℓ φ) D F E :=
  ⟨by rw [ellPhi_eq_on_A h.one (BPoly.varsIn_one old), h1],
   fun p hp => by rw [ellPhi_eval]; exact h.kills p hp⟩

theorem isPseudoCompletion_empty_of_kills_R {old D : Nat} {ℓ : LinFun} {F : List Gen}
    (hR : ∀ p, R old D F p → ℓ.eval p = false) (hF : ∀ f ∈ F, f.poly.VarsIn old) :
    IsPseudoCompletion old ℓ D F Package.empty (fun _ => BPoly.one) := by
  refine ⟨rfl, fun _ => BPoly.varsIn_one old, fun _ => BPoly.degLE_one _, ?_⟩
  intro p hp
  rw [← R_eq_Wext_empty] at hp
  rw [Psi_eq_self_of_varsIn (φ := fun _ => BPoly.one) rfl (R_le_C hF Package.empty hp).2]
  exact hR p hp

theorem Psi_mul_old {old : Nat} {φ : Nat → BPoly} {a w : BPoly} (ha : a.VarsIn old) :
    Psi old φ (BPoly.mul a w) = BPoly.mul a (Psi old φ w) := by
  calc Psi old φ (BPoly.mul a w)
      = Psi old φ (BPoly.mul (BPoly.sumList (a.terms.map BPoly.X)) w) := by rw [← BPoly.eq_sumList_X a]
    _ = BPoly.sumList (a.terms.map fun n => Psi old φ (BPoly.mul (BPoly.X n) w)) := by
          simp only [BPoly.sumList_mul, Psi_sumList, List.map_map, Function.comp_def]
    _ = BPoly.sumList (a.terms.map fun n => BPoly.mul (BPoly.X n) (Psi old φ w)) := by
          congr 1; apply List.map_congr_left; intro n hn
          have hnsub := ha n hn
          calc Psi old φ (BPoly.mul (BPoly.X n) w)
              = Psi old φ (BPoly.mul (BPoly.X n) (BPoly.sumList (w.terms.map BPoly.X))) := by
                  rw [← BPoly.eq_sumList_X w]
            _ = BPoly.sumList (w.terms.map fun m => Psi old φ (BPoly.X (n ||| m))) := by
                  simp only [BPoly.mul_sumList, Psi_sumList, List.map_map, Function.comp_def, BPoly.mul_X_X]
            _ = BPoly.sumList (w.terms.map fun m => BPoly.mul (BPoly.X n) (BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old)))) := by
                  congr 1; apply List.map_congr_left; intro m _
                  rw [Psi_X, maskDiff_lor, maskDiff_eq_zero_of_subMask hnsub, Nat.zero_or]
                  have hland : (n ||| m) &&& old = n ||| (m &&& old) := by
                    apply Nat.eq_of_testBit_eq; intro i
                    have hni := (subMask_iff_testBit n old).mp hnsub i
                    simp only [Nat.testBit_and, Nat.testBit_or]
                    cases h1 : n.testBit i <;> cases h2 : m.testBit i <;> cases h3 : old.testBit i
                    all_goals first | rfl | (have := hni h1; rw [h3] at this; cases this)
                  rw [hland, ← BPoly.mul_X_X, BPoly.mul_comm (φ _), BPoly.mul_assoc,
                      BPoly.mul_comm (BPoly.X (m &&& old))]
            _ = BPoly.mul (BPoly.X n) (Psi old φ w) := by
                  simp only [Psi, BPoly.linMap, BPoly.mul_sumList, List.map_map, Function.comp_def]
    _ = BPoly.mul (BPoly.sumList (a.terms.map BPoly.X)) (Psi old φ w) := by
          simp only [BPoly.sumList_mul, List.map_map, Function.comp_def]
    _ = BPoly.mul a (Psi old φ w) := by rw [← BPoly.eq_sumList_X a]

def prodPhi (S1 S2 : Nat) (φ1 φ2 : Nat → BPoly) (s : Nat) : BPoly :=
  BPoly.mul (φ1 (s &&& S1)) (φ2 (s &&& S2))

theorem prodPhi_comm (S1 S2 : Nat) (φ1 φ2 : Nat → BPoly) (s : Nat) :
    prodPhi S1 S2 φ1 φ2 s = prodPhi S2 S1 φ2 φ1 s := BPoly.mul_comm _ _

theorem Psi_mul_disj {old S1 S2 : Nat} {φ1 φ2 : Nat → BPoly}
    (_hS1 : disjMask old S1 = true) (hS2 : disjMask old S2 = true) (h12 : disjMask S1 S2 = true)
    (s2 : Nat) (hs2 : subMask s2 S2 = true) {w : BPoly} (hw : w.VarsIn (old ||| S1)) :
    Psi old (prodPhi S1 S2 φ1 φ2) (BPoly.mul (BPoly.X s2) w) = BPoly.mul (φ2 s2) (Psi old φ1 w) := by
  calc Psi old (prodPhi S1 S2 φ1 φ2) (BPoly.mul (BPoly.X s2) w)
      = Psi old (prodPhi S1 S2 φ1 φ2) (BPoly.mul (BPoly.X s2) (BPoly.sumList (w.terms.map BPoly.X))) := by
          rw [← BPoly.eq_sumList_X w]
    _ = BPoly.sumList (w.terms.map fun n => Psi old (prodPhi S1 S2 φ1 φ2) (BPoly.X (s2 ||| n))) := by
          simp only [BPoly.mul_sumList, Psi_sumList, List.map_map, Function.comp_def, BPoly.mul_X_X]
    _ = BPoly.sumList (w.terms.map fun n => BPoly.mul (φ2 s2) (BPoly.mul (φ1 (maskDiff n old)) (BPoly.X (n &&& old)))) := by
          congr 1; apply List.map_congr_left; intro n hn
          rw [Psi_X, prodPhi]
          have hn_sub := hw n hn
          have hs2_old : s2 &&& old = 0 :=
            land_eq_zero_of_sub_disj hs2 (by rw [disjMask_iff_land, Nat.and_comm]; exact (disjMask_iff_land _ _).mp hS2)
          have hn_S2 : n &&& S2 = 0 := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_and, Nat.zero_testBit]
            cases hni : n.testBit i
            · rfl
            · have hsub := (subMask_iff_testBit _ _).mp hn_sub i hni
              rw [Nat.testBit_or, Bool.or_eq_true] at hsub
              rcases hsub with ho | h1
              · simp [(disjMask_iff_testBit old S2).mp hS2 i ho]
              · simp [(disjMask_iff_testBit S1 S2).mp h12 i h1]
          have h1 : maskDiff (s2 ||| n) old &&& S1 = maskDiff n old := by
            apply Nat.eq_of_testBit_eq; intro i
            have hni := (subMask_iff_testBit _ _).mp hn_sub i
            have hs2i := (subMask_iff_testBit _ _).mp hs2 i
            have hS2o := (disjMask_iff_testBit old S2).mp hS2 i
            have hS12 := (disjMask_iff_testBit S1 S2).mp h12 i
            simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or] at hni ⊢
            cases h_s2 : s2.testBit i <;> cases h_n : n.testBit i <;>
              cases h_o : old.testBit i <;> cases h_1 : S1.testBit i
            all_goals
              first
              | rfl
              | (have h_ := hni h_n; rw [h_o, h_1] at h_; exact Bool.noConfusion h_)
              | (have h2 := hs2i h_s2; have h_ := hS12 h_1; rw [h_] at h2; exact Bool.noConfusion h2)
              | (have h2 := hs2i h_s2; have h_ := hS2o h_o; rw [h_] at h2; exact Bool.noConfusion h2)
          have h2 : maskDiff (s2 ||| n) old &&& S2 = s2 := by
            apply Nat.eq_of_testBit_eq; intro i
            have hs2i := (subMask_iff_testBit _ _).mp hs2 i
            have hn2i := congrArg (fun x => x.testBit i) hn_S2
            have hS2o := (disjMask_iff_testBit old S2).mp hS2 i
            simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.zero_testBit] at hn2i ⊢
            cases h_s2 : s2.testBit i <;> cases h_n : n.testBit i <;>
              cases h_o : old.testBit i <;> cases h_2 : S2.testBit i
            all_goals
              first
              | rfl
              | (have h_ := hs2i h_s2; rw [h_2] at h_; exact Bool.noConfusion h_)
              | (rw [h_n, h_2] at hn2i; exact Bool.noConfusion hn2i)
              | (have h_ := hS2o h_o; rw [h_2] at h_; exact Bool.noConfusion h_)
          have h3 : (s2 ||| n) &&& old = n &&& old := by
            apply Nat.eq_of_testBit_eq; intro i
            have hso := congrArg (fun x => x.testBit i) hs2_old
            simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hso ⊢
            cases h_s2 : s2.testBit i <;> cases h_o : old.testBit i <;> rw [h_s2, h_o] at hso
            · simp
            · simp
            · simp
            · cases hso
          rw [h1, h2, h3, BPoly.mul_comm (φ1 _) (φ2 _), BPoly.mul_assoc]
    _ = BPoly.mul (φ2 s2) (Psi old φ1 w) := by
          simp only [Psi, BPoly.linMap, BPoly.mul_sumList, List.map_map, Function.comp_def]

theorem Wext_varsIn {old D : Nat} {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E : Package} (hE : E.GensIn old) {p : BPoly} (hp : Wext old D F E p) :
    p.VarsIn (old ||| E.sel) := by
  induction hp with
  | zero => exact BPoly.varsIn_zero _
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | row f hf m hm _ =>
    refine (BPoly.varsIn_X hm).mul ?_
    rcases List.mem_append.mp hf with h1 | h2
    · exact (hF f h1).mono (subMask_lor_left old E.sel)
    · exact hE f h2

theorem disjMask_symm {a b : Nat} (h : disjMask a b = true) : disjMask b a = true := by
  rw [disjMask_iff_land, Nat.and_comm]; exact (disjMask_iff_land a b).mp h

theorem IsPseudoCompletion.union {old D : Nat} {ℓ : LinFun} {F : List Gen}
    {E1 E2 : Package} {φ1 φ2 : Nat → BPoly}
    (h1 : IsPseudoCompletion old ℓ D F E1 φ1) (h2 : IsPseudoCompletion old ℓ D F E2 φ2)
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hE1 : E1.GensIn old) (hE2 : E2.GensIn old)
    (hS1 : disjMask old E1.sel = true) (hS2 : disjMask old E2.sel = true)
    (h12 : disjMask E1.sel E2.sel = true) :
    IsPseudoCompletion old ℓ D F (E1.union E2) (prodPhi E1.sel E2.sel φ1 φ2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [prodPhi, h1.one, h2.one, BPoly.mul_one]
  · intro s; exact (h1.vars _).mul (h2.vars _)
  · intro s
    have hdisj : (s &&& E1.sel) &&& (s &&& E2.sel) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have h12i := (disjMask_iff_testBit E1.sel E2.sel).mp h12 i
      simp only [Nat.testBit_and, Nat.zero_testBit]
      cases h_1 : E1.sel.testBit i <;> cases h_2 : E2.sel.testBit i
      · simp
      · simp
      · simp
      · rw [h12i h_1] at h_2; cases h_2
    have hsub : subMask ((s &&& E1.sel) ||| (s &&& E2.sel)) s = true := by
      apply subMask_lor <;> (rw [subMask_iff_testBit]; intro i hi; rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.1)
    have hle : monoDeg (s &&& E1.sel) + monoDeg (s &&& E2.sel) ≤ monoDeg s := by
      rw [← monoDeg_lor_of_disj hdisj]; exact monoDeg_le_of_subMask hsub
    exact ((h1.deg _).mul (h2.deg _)).mono hle
  · intro p hp
    obtain ⟨ts1, ts2, hts1, hts2, rfl⟩ := W_union_decomp hS1 hS2 h12 hp
    rw [Psi_add, LinFun.eval_add, Psi_sumList, Psi_sumList, LinFun.eval_sumList, LinFun.eval_sumList]
    have hz1 : xorList (((ts1.map fun t => BPoly.mul (BPoly.X t.1) t.2).map (Psi old (prodPhi E1.sel E2.sel φ1 φ2))).map ℓ.eval) = false := by
      rw [List.map_map, List.map_map]
      have hall : ∀ t ∈ ts1, ℓ.eval (Psi old (prodPhi E1.sel E2.sel φ1 φ2) (BPoly.mul (BPoly.X t.1) t.2)) = false := by
        intro t ht
        obtain ⟨hs2, hle, hw1⟩ := hts1 t ht
        rw [Psi_mul_disj hS1 hS2 h12 t.1 hs2 (Wext_varsIn hF hE1 hw1), ← Psi_mul_old (h2.vars t.1)]
        have hm := mul_mem_W (h2.deg t.1) ((h2.vars t.1).mono (subMask_lor_left old E1.sel)) hw1
        exact h1.kills _ (W_mono_D (by omega) hm)
      have hmap : List.map ((ℓ.eval ∘ Psi old (prodPhi E1.sel E2.sel φ1 φ2)) ∘ fun t : Nat × BPoly => BPoly.mul (BPoly.X t.1) t.2) ts1 =
          ts1.map fun _ => false := List.map_congr_left hall
      rw [hmap, xorList_map_false]
    have hz2 : xorList (((ts2.map fun t => BPoly.mul (BPoly.X t.1) t.2).map (Psi old (prodPhi E1.sel E2.sel φ1 φ2))).map ℓ.eval) = false := by
      rw [List.map_map, List.map_map]
      have hall : ∀ t ∈ ts2, ℓ.eval (Psi old (prodPhi E1.sel E2.sel φ1 φ2) (BPoly.mul (BPoly.X t.1) t.2)) = false := by
        intro t ht
        obtain ⟨hs1, hle, hw2⟩ := hts2 t ht
        have hpc : prodPhi E1.sel E2.sel φ1 φ2 = prodPhi E2.sel E1.sel φ2 φ1 := funext (prodPhi_comm _ _ _ _)
        rw [hpc, Psi_mul_disj hS2 hS1 (disjMask_symm h12) t.1 hs1 (Wext_varsIn hF hE2 hw2),
            ← Psi_mul_old (h1.vars t.1)]
        have hm := mul_mem_W (h1.deg t.1) ((h1.vars t.1).mono (subMask_lor_left old E2.sel)) hw2
        exact h2.kills _ (W_mono_D (by omega) hm)
      have hmap : List.map ((ℓ.eval ∘ Psi old (prodPhi E1.sel E2.sel φ1 φ2)) ∘ fun t : Nat × BPoly => BPoly.mul (BPoly.X t.1) t.2) ts2 =
          ts2.map fun _ => false := List.map_congr_left hall
      rw [hmap, xorList_map_false]
    rw [hz1, hz2]; rfl

theorem ellPhi_prodPhi_X (old : Nat) (ℓ : LinFun) {S1 S2 : Nat} (φ1 φ2 : Nat → BPoly)
    (hS1 : disjMask old S1 = true) (hS2 : disjMask old S2 = true) (h12 : disjMask S1 S2 = true)
    {m0 s1 s2 : Nat} (hm0 : subMask m0 old = true) (hs1 : subMask s1 S1 = true) (hs2 : subMask s2 S2 = true) :
    (ellPhi old ℓ (prodPhi S1 S2 φ1 φ2)).eval (BPoly.X (m0 ||| s1 ||| s2)) =
      ℓ.eval (BPoly.mul (BPoly.mul (φ1 s1) (φ2 s2)) (BPoly.X m0)) := by
  rw [ellPhi_eval, Psi_X, prodPhi]
  have h1 : maskDiff (m0 ||| s1 ||| s2) old &&& S1 = s1 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hm := (subMask_iff_testBit _ _).mp hm0 i
    have h1' := (subMask_iff_testBit _ _).mp hs1 i
    have h2' := (subMask_iff_testBit _ _).mp hs2 i
    have ho1 := (disjMask_iff_testBit old S1).mp hS1 i
    have ho2 := (disjMask_iff_testBit old S2).mp hS2 i
    have h12' := (disjMask_iff_testBit S1 S2).mp h12 i
    simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or]
    cases cm : m0.testBit i <;> cases c1 : s1.testBit i <;> cases c2 : s2.testBit i <;>
      cases co : old.testBit i <;> cases cs1 : S1.testBit i
    all_goals
      first
      | rfl
      | (have h_ := hm cm; rw [co] at h_; exact Bool.noConfusion h_)
      | (have h_ := h1' c1; rw [cs1] at h_; exact Bool.noConfusion h_)
      | (have a := ho1 co; rw [cs1] at a; exact Bool.noConfusion a)
      | (have a := h2' c2; have h_ := h12' cs1; rw [h_] at a; exact Bool.noConfusion a)
      | (have a := h2' c2; have h_ := ho2 co; rw [h_] at a; exact Bool.noConfusion a)
  have h2 : maskDiff (m0 ||| s1 ||| s2) old &&& S2 = s2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hm := (subMask_iff_testBit _ _).mp hm0 i
    have h1' := (subMask_iff_testBit _ _).mp hs1 i
    have h2' := (subMask_iff_testBit _ _).mp hs2 i
    have ho1 := (disjMask_iff_testBit old S1).mp hS1 i
    have ho2 := (disjMask_iff_testBit old S2).mp hS2 i
    have h12' := (disjMask_iff_testBit S1 S2).mp h12 i
    simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or]
    cases cm : m0.testBit i <;> cases c1 : s1.testBit i <;> cases c2 : s2.testBit i <;>
      cases co : old.testBit i <;> cases cs2 : S2.testBit i
    all_goals
      first
      | rfl
      | (have h_ := hm cm; rw [co] at h_; exact Bool.noConfusion h_)
      | (have h_ := h2' c2; rw [cs2] at h_; exact Bool.noConfusion h_)
      | (have a := ho2 co; rw [cs2] at a; exact Bool.noConfusion a)
      | (have a := h1' c1; have h_ := h12' a; rw [cs2] at h_; exact Bool.noConfusion h_)
      | (have a := h1' c1; have h_ := ho1 co; rw [h_] at a; exact Bool.noConfusion a)
  have h3 : (m0 ||| s1 ||| s2) &&& old = m0 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hm := (subMask_iff_testBit _ _).mp hm0 i
    have h1' := (subMask_iff_testBit _ _).mp hs1 i
    have h2' := (subMask_iff_testBit _ _).mp hs2 i
    have ho1 := (disjMask_iff_testBit old S1).mp hS1 i
    have ho2 := (disjMask_iff_testBit old S2).mp hS2 i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cm : m0.testBit i <;> cases c1 : s1.testBit i <;> cases c2 : s2.testBit i <;>
      cases co : old.testBit i
    all_goals
      first
      | rfl
      | (have h_ := hm cm; rw [co] at h_; exact Bool.noConfusion h_)
      | (have a := h1' c1; have h_ := ho1 co; rw [h_] at a; exact Bool.noConfusion a)
      | (have a := h2' c2; have h_ := ho2 co; rw [h_] at a; exact Bool.noConfusion a)
  rw [h1, h2, h3]

def prodPhiList : List (Package × (Nat → BPoly)) → Nat → BPoly
  | [] => fun _ => BPoly.one
  | (E, φ) :: rest => prodPhi E.sel (Package.unionList (rest.map Prod.fst)).sel φ (prodPhiList rest)

theorem Package.sel_unionList (Es : List Package) :
    (Package.unionList Es).sel = Es.foldr (fun E acc => E.sel ||| acc) 0 := by
  induction Es with
  | nil => rfl
  | cons E rest ih => simp [Package.unionList, Package.sel_union, ih]

theorem Package.gensIn_unionList {old : Nat} {Es : List Package} (h : ∀ E ∈ Es, E.GensIn old) :
    (Package.unionList Es).GensIn old := by
  induction Es with
  | nil => intro _ hg; cases hg
  | cons E rest ih =>
    intro g hg
    simp only [Package.unionList, Package.gens_union, List.mem_append, Package.sel_union] at hg ⊢
    rcases hg with h1 | h2
    · exact (h E (List.mem_cons_self ..) g h1).mono (by
        rw [subMask_iff_testBit]; intro i hi; simp only [Nat.testBit_or, Bool.or_eq_true] at hi ⊢
        rcases hi with a | b; exact Or.inl a; exact Or.inr (Or.inl b))
    · exact (ih (fun E' hE' => h E' (List.mem_cons_of_mem _ hE')) g h2).mono (by
        rw [subMask_iff_testBit]; intro i hi; simp only [Nat.testBit_or, Bool.or_eq_true] at hi ⊢
        rcases hi with a | b; exact Or.inl a; exact Or.inr (Or.inr b))

theorem Package.disj_unionList {S : Nat} {Es : List Package} (h : ∀ E ∈ Es, disjMask S E.sel = true) :
    disjMask S (Package.unionList Es).sel = true := by
  induction Es with
  | nil => rw [Package.unionList, Package.sel_empty, disjMask_iff_land, Nat.and_zero]
  | cons E rest ih =>
    rw [Package.unionList, Package.sel_union, disjMask_iff_testBit]; intro i hi
    rw [Nat.testBit_or, (disjMask_iff_testBit S E.sel).mp (h E (List.mem_cons_self ..)) i hi,
        (disjMask_iff_testBit S _).mp (ih fun E' hE' => h E' (List.mem_cons_of_mem _ hE')) i hi]; rfl

theorem theoremP_list {old D : Nat} {ℓ : LinFun} {F : List Gen}
    (hR : ∀ p, R old D F p → ℓ.eval p = false) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package × (Nat → BPoly)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, disjMask old x.1.sel = true)
    (hpair : (L.map fun x => x.1.sel).Pairwise fun a b => disjMask a b = true)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ D F x.1 x.2) :
    IsPseudoCompletion old ℓ D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) ∧
    (∀ p : BPoly, p.VarsIn old → (ellPhi old ℓ (prodPhiList L)).eval p = ℓ.eval p) ∧
    (∀ p, C old D F (Package.unionList (L.map Prod.fst)) p → ℓ.eval p = false) ∧
    (ℓ.eval BPoly.one = true → ¬ HasExtRefutation old D F (Package.unionList (L.map Prod.fst))) := by
  have hu : IsPseudoCompletion old ℓ D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) := by
    induction L with
    | nil => exact isPseudoCompletion_empty_of_kills_R hR hF
    | cons x rest ih =>
      rw [List.map_cons, List.pairwise_cons] at hpair
      have hrest := ih (fun y hy => hgens y (List.mem_cons_of_mem _ hy))
        (fun y hy => hold y (List.mem_cons_of_mem _ hy)) hpair.2
        (fun y hy => heach y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, Package.unionList, prodPhiList]
      refine (heach x (List.mem_cons_self ..)).union hrest hF (hgens x (List.mem_cons_self ..))
        (Package.gensIn_unionList fun E hE => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hE; exact hgens y (List.mem_cons_of_mem _ hy))
        (hold x (List.mem_cons_self ..))
        (Package.disj_unionList fun E hE => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hE; exact hold y (List.mem_cons_of_mem _ hy))
        (Package.disj_unionList fun E hE => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hE; exact hpair.1 _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
  exact ⟨hu, fun p hp => ellPhi_eq_on_A hu.one hp, fun p hp => hu.kills_C hp,
    fun h1 => not_hasExtRefutation_of_isDesign (hu.isDesign h1)⟩

/-! ### Base Completion, Corollary P2 (Inertness in Any Union), and `BaseCompletion.isPseudoCompletion` -/

structure BaseCompletion (old : Nat) (F : List Gen) (E' : Package) (σ : Nat → BPoly) : Prop where
  vars : ∀ v, E'.sel.testBit v = true → (σ v).VarsIn old
  deg : ∀ v, E'.sel.testBit v = true → (σ v).DegLE 1
  comp : ∀ g ∈ E'.gens, R old g.charge F (BPoly.subst (BPoly.selSubst E'.sel σ) g.poly)

theorem AffineCompletion.baseCompletion {old : Nat} {E' : Package} {σ : Nat → BPoly}
    (h : AffineCompletion old E' σ) (F : List Gen) : BaseCompletion old F E' σ :=
  ⟨h.vars, h.deg, fun g hg => by rw [h.comp g hg]; exact W.zero⟩

theorem subst_Wext_union {old D : Nat} {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E E' : Package} {σ : Nat → BPoly} (hσ : BaseCompletion old F E' σ) (hE : E.GensIn old)
    (hS' : disjMask old E'.sel = true) (hSS' : disjMask E.sel E'.sel = true)
    {p : BPoly} (hp : Wext old D F (E.union E') p) :
    Wext old D F E (BPoly.subst (BPoly.selSubst E'.sel σ) p) := by
  have hUS : disjMask (old ||| E.sel) E'.sel = true := by
    rw [disjMask_iff_testBit]; intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with h1 | h2
    · exact (disjMask_iff_testBit old E'.sel).mp hS' i h1
    · exact (disjMask_iff_testBit E.sel E'.sel).mp hSS' i h2
  induction hp with
  | zero => exact W.zero
  | add _ _ ih1 ih2 => rw [BPoly.subst_add]; exact W.add ih1 ih2
  | row f hf m hm hd =>
    rw [Package.gens_union, ← List.append_assoc] at hf
    rw [Package.sel_union] at hm
    rw [BPoly.subst_mul, BPoly.subst_selSubst_X]
    have hm1 : subMask (maskDiff m E'.sel) (old ||| E.sel) = true := by
      rw [subMask_iff_testBit]; intro i hi
      simp only [maskDiff, Nat.testBit_xor, Nat.testBit_and] at hi
      have hmi : m.testBit i = true := by
        cases h1 : m.testBit i <;> cases h2 : E'.sel.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
      have hSi : E'.sel.testBit i = false := by
        cases h1 : m.testBit i <;> cases h2 : E'.sel.testBit i <;> rw [h1, h2] at hi <;> first | rfl | cases hi
      have hsub := (subMask_iff_testBit _ _).mp hm i hmi
      simp only [Nat.testBit_or, hSi, Bool.or_false] at hsub ⊢; exact hsub
    have hσ_vars : (BPoly.substMono σ (m &&& E'.sel)).VarsIn old := by
      apply BPoly.substMonoAux_varsIn 0 (m &&& E'.sel); intro i hi
      simp only [Nat.zero_add, Nat.testBit_and, Bool.and_eq_true] at hi ⊢
      exact hσ.vars i hi.2
    have hσ_deg : (BPoly.substMono σ (m &&& E'.sel)).DegLE (monoDeg (m &&& E'.sel)) := by
      have h1 := BPoly.substMono_degLE_selective (τ := σ) (S := E'.sel) (e := 1) (m := m &&& E'.sel) (fun v hv => by
        rw [Nat.testBit_and, Bool.and_eq_true] at hv
        simp only [hv.2, ↓reduceIte]; exact hσ.deg v hv.2)
      have hmd0 : maskDiff (m &&& E'.sel) E'.sel = 0 :=
        maskDiff_eq_zero_of_subMask (by rw [subMask_iff_testBit]; intro i hi; rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2)
      have haa : (m &&& E'.sel) &&& E'.sel = m &&& E'.sel := by
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases m.testBit i <;> cases E'.sel.testBit i <;> rfl
      rw [hmd0, haa, monoDeg_zero, Nat.zero_add, Nat.one_mul] at h1; exact h1
    have hsp := monoDeg_split m E'.sel
    rcases List.mem_append.mp hf with hf1 | hf2
    · have hfv : f.poly.VarsIn (old ||| E.sel) := by
        rcases List.mem_append.mp hf1 with h | h
        · exact (hF f h).mono (subMask_lor_left old E.sel)
        · exact hE f h
      have hfix : BPoly.subst (BPoly.selSubst E'.sel σ) f.poly = f.poly :=
        BPoly.subst_eq_self hfv (fun v hv => BPoly.selSubst_of_not_mem σ ((disjMask_iff_testBit _ _).mp hUS v hv))
      rw [hfix, BPoly.mul_comm (BPoly.X (maskDiff m E'.sel)), BPoly.mul_assoc]
      have hrow : W (monoDeg (maskDiff m E'.sel) + f.charge) (F ++ E.gens) (old ||| E.sel)
          (BPoly.mul (BPoly.X (maskDiff m E'.sel)) f.poly) := W.row f hf1 (maskDiff m E'.sel) hm1 (Nat.le_refl _)
      exact W_mono_D (by omega) (mul_mem_W hσ_deg (hσ_vars.mono (subMask_lor_left old E.sel)) hrow)
    · have hb : (BPoly.mul (BPoly.X (maskDiff m E'.sel)) (BPoly.substMono σ (m &&& E'.sel))).DegLE (monoDeg m) :=
        ((BPoly.degLE_X (Nat.le_refl _)).mul hσ_deg).mono (by omega)
      have hbv : (BPoly.mul (BPoly.X (maskDiff m E'.sel)) (BPoly.substMono σ (m &&& E'.sel))).VarsIn (old ||| E.sel) :=
        (BPoly.varsIn_X hm1).mul (hσ_vars.mono (subMask_lor_left old E.sel))
      have hr : W f.charge F (old ||| E.sel) (BPoly.subst (BPoly.selSubst E'.sel σ) f.poly) :=
        W_mono_U (subMask_lor_left old E.sel) (hσ.comp f hf2)
      exact W_mono_G (fun g hg => List.mem_append_left _ hg) (W_mono_D (by omega) (mul_mem_W hb hbv hr))

theorem corollaryP2 {old D : Nat} {F : List Gen} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E E' : Package} {σ : Nat → BPoly} (hσ : BaseCompletion old F E' σ) (hE : E.GensIn old)
    (hS' : disjMask old E'.sel = true) (hSS' : disjMask E.sel E'.sel = true) (p : BPoly) :
    C old D F (E.union E') p ↔ C old D F E p := by
  constructor
  · rintro ⟨hpW, hpA⟩
    refine ⟨?_, hpA⟩
    have hfix : BPoly.subst (BPoly.selSubst E'.sel σ) p = p :=
      BPoly.subst_eq_self hpA (fun v hv => BPoly.selSubst_of_not_mem σ ((disjMask_iff_testBit old E'.sel).mp hS' v hv))
    rw [← hfix]
    exact subst_Wext_union hF hσ hE hS' hSS' hpW
  · exact C_mono (fun g hg => by rw [Package.gens_union]; exact List.mem_append_left _ hg)
      (by rw [Package.sel_union]; exact subMask_lor_left E.sel E'.sel)


theorem BaseCompletion.isPseudoCompletion {old D : Nat} {ℓ : LinFun} {F : List Gen}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hR : ∀ p, R old D F p → ℓ.eval p = false)
    {E : Package} (hE : E.GensIn old) {σ : Nat → BPoly} (hS : disjMask old E.sel = true)
    (hσ : BaseCompletion old F E σ) :
    IsPseudoCompletion old ℓ D F E (fun s => BPoly.substMono σ (s &&& E.sel)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [BPoly.substMono, BPoly.substMonoAux_zero]
  · intro s
    apply BPoly.substMonoAux_varsIn 0 (s &&& E.sel); intro i hi
    simp only [Nat.zero_add, Nat.testBit_and, Bool.and_eq_true] at hi ⊢
    exact hσ.vars i hi.2
  · intro s
    have h1 := BPoly.substMono_degLE_selective (τ := σ) (S := E.sel) (e := 1) (m := s &&& E.sel) (fun v hv => by
      rw [Nat.testBit_and, Bool.and_eq_true] at hv
      simp only [hv.2, ↓reduceIte]; exact hσ.deg v hv.2)
    have hmd0 : maskDiff (s &&& E.sel) E.sel = 0 :=
      maskDiff_eq_zero_of_subMask (by rw [subMask_iff_testBit]; intro i hi; rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2)
    have haa : (s &&& E.sel) &&& E.sel = s &&& E.sel := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]; cases s.testBit i <;> cases E.sel.testBit i <;> rfl
    rw [hmd0, haa, monoDeg_zero, Nat.zero_add, Nat.one_mul] at h1
    exact h1.mono (by have := monoDeg_split s E.sel; omega)
  · intro p hp
    have hpv := Wext_varsIn hF hE hp
    have heq : Psi old (fun s => BPoly.substMono σ (s &&& E.sel)) p = BPoly.subst (BPoly.selSubst E.sel σ) p := by
      unfold Psi BPoly.subst
      apply BPoly.linMap_congr; intro m hm
      rw [← BPoly.subst_X, BPoly.subst_selSubst_X, BPoly.mul_comm]
      have hsub := hpv m hm
      have h1 : maskDiff m old &&& E.sel = m &&& E.sel := by
        apply Nat.eq_of_testBit_eq; intro i
        have hoS := (disjMask_iff_testBit old E.sel).mp hS i
        simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor]
        cases cm : m.testBit i <;> cases co : old.testBit i <;> cases cs : E.sel.testBit i
        all_goals first | rfl | (have := hoS co; rw [cs] at this; cases this)
      have h2 : m &&& old = maskDiff m E.sel := by
        apply Nat.eq_of_testBit_eq; intro i
        have hm' := (subMask_iff_testBit _ _).mp hsub i
        have hoS := (disjMask_iff_testBit old E.sel).mp hS i
        simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or] at hm' ⊢
        cases cm : m.testBit i <;> cases co : old.testBit i <;> cases cs : E.sel.testBit i
        all_goals first | rfl | (have h_ := hm' cm; rw [co, cs] at h_; exact Bool.noConfusion h_) | (have h_ := hoS co; rw [cs] at h_; exact Bool.noConfusion h_)
      dsimp only
      rw [h1, h2]
    rw [heq]
    have hp' : Wext old D F (Package.empty.union E) p := by simpa [Package.union, Package.empty] using hp
    have hres := subst_Wext_union hF hσ (fun _ h => by cases h) hS
      (by rw [Package.sel_empty, disjMask_iff_land, Nat.zero_and]) hp'
    rw [← R_eq_Wext_empty] at hres
    exact hR _ hres

/-- Target 4: Theorem P (pair and list product survival), Corollary P2 (inertness of base/affine-completable
packages in any union), and embedding `BaseCompletion → IsPseudoCompletion`. -/
theorem theorem_p_product_survival_and_cor_p2_inert :
    (∀ old D ℓ F, (∀ f ∈ F, f.poly.VarsIn old) → ∀ E1 E2 φ1 φ2,
      IsPseudoCompletion old ℓ D F E1 φ1 → IsPseudoCompletion old ℓ D F E2 φ2 →
      E1.GensIn old → E2.GensIn old →
      disjMask old E1.sel = true → disjMask old E2.sel = true → disjMask E1.sel E2.sel = true →
      IsPseudoCompletion old ℓ D F (E1.union E2) (prodPhi E1.sel E2.sel φ1 φ2) ∧
      (∀ m0 s1 s2, subMask m0 old = true → subMask s1 E1.sel = true → subMask s2 E2.sel = true →
        (ellPhi old ℓ (prodPhi E1.sel E2.sel φ1 φ2)).eval (BPoly.X (m0 ||| s1 ||| s2)) =
          ℓ.eval (BPoly.mul (BPoly.mul (φ1 s1) (φ2 s2)) (BPoly.X m0))) ∧
      (∀ p, C old D F (E1.union E2) p → ℓ.eval p = false) ∧
      (ℓ.eval BPoly.one = true → ¬ HasExtRefutation old D F (E1.union E2))) ∧
    (∀ old D F, (∀ f ∈ F, f.poly.VarsIn old) → ∀ E E' σ,
      BaseCompletion old F E' σ → E.GensIn old →
      disjMask old E'.sel = true → disjMask E.sel E'.sel = true →
      ∀ p, C old D F (E.union E') p ↔ C old D F E p) ∧
    (∀ old D ℓ F, (∀ f ∈ F, f.poly.VarsIn old) → (∀ p, R old D F p → ℓ.eval p = false) →
      ∀ E σ, E.GensIn old → disjMask old E.sel = true → BaseCompletion old F E σ →
      IsPseudoCompletion old ℓ D F E (fun s => BPoly.substMono σ (s &&& E.sel))) := by
  refine ⟨?_, fun _ _ _ hF _ _ _ hσ hE hS' hSS' p => corollaryP2 hF hσ hE hS' hSS' p,
          fun _ _ _ _ hF hR _ _ hE hS hσ => hσ.isPseudoCompletion hF hR hE hS⟩
  intro old D ℓ F hF E1 E2 φ1 φ2 h1 h2 hE1 hE2 hS1 hS2 h12
  have hu := h1.union h2 hF hE1 hE2 hS1 hS2 h12
  exact ⟨hu,
    fun m0 s1 s2 hm0 hs1 hs2 => ellPhi_prodPhi_X old ℓ φ1 φ2 hS1 hS2 h12 hm0 hs1 hs2,
    fun p hp => hu.kills_C hp,
    fun hone => not_hasExtRefutation_of_isDesign (hu.isDesign hone)⟩

/-! ## Section 6: Theorem I (`I_D` at All Budgets), Lemma I.2_D, Prop I.5, and Theorem G (Completion Floor) -/

theorem theoremI_everyD (old D : Nat) {ℓ0 : LinFun} {F : List Gen}
    (hℓ : IsBaseDesign old ℓ0 D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package × (Nat → BPoly)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, disjMask old x.1.sel = true)
    (hpair : (L.map fun x => x.1.sel).Pairwise fun a b => disjMask a b = true)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ0 D F x.1 x.2) :
    IsPseudoCompletion old ℓ0 D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) ∧
    IsDesign old (ellPhi old ℓ0 (prodPhiList L)) D F (Package.unionList (L.map Prod.fst)) ∧
    ¬ HasExtRefutation old D F (Package.unionList (L.map Prod.fst)) := by
  obtain ⟨hu, _, _, hno⟩ := theoremP_list hℓ.2 hF L hgens hold hpair heach
  exact ⟨hu, hu.isDesign hℓ.1, hno hℓ.1⟩

/-! ### Lemma I.2_D (`|s| ≤ D - 2`) and Truncation / Agreement Equivalence -/

theorem row_selLE {old m k : Nat} {p : BPoly} (hp : p.SelLE old k) :
    (BPoly.mul (BPoly.X m) p).SelLE old (monoDeg m + k) := by
  have hm : (BPoly.X m).SelLE old (monoDeg m) :=
    BPoly.selLE_X (by have := monoDeg_split m old; omega)
  exact hm.mul hp

theorem Block.selSum_selLE (old : Nat) (B : Block) (hB : ∀ a ∈ B.args, a.VarsIn old) (u : Nat) :
    (B.selSum u).SelLE old 1 := by
  apply BPoly.SelLE.sumList; intro q hq
  obtain ⟨⟨r, g⟩, hrg, rfl⟩ := List.mem_map.mp hq
  have hg : g ∈ B.args := (List.of_mem_zip hrg).2
  have h1 : (BPoly.Xv r).SelLE old 1 :=
    BPoly.selLE_X (by have := monoDeg_split (1 <<< r) old; rw [monoDeg_bit_shift] at this; omega)
  exact (h1.mul (BPoly.SelLE.of_varsIn (hB g hg) 0)).mono (by omega)

theorem Block.factor_selLE (old : Nat) (B : Block) (hB : ∀ a ∈ B.args, a.VarsIn old) :
    B.factor.SelLE old B.h := by
  have h1 := BPoly.SelLE.prodList (old := old) (k := 1)
    (ps := (List.range B.h).map fun u => BPoly.add BPoly.one (B.selSum u)) (by
      intro p hp
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
      exact (BPoly.selLE_one old 1).add (B.selSum_selLE old hB u))
  simp only [List.length_map, List.length_range, Nat.mul_one] at h1
  exact h1

theorem Block.companion_selLE (old : Nat) (B : Block) (hB : ∀ a ∈ B.args, a.VarsIn old)
    {g : Gen} (hg : g ∈ B.companions) : g.poly.SelLE old B.h := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact ((BPoly.SelLE.of_varsIn (hB a ha) 0).mul (B.factor_selLE old hB)).mono (by omega)

theorem lemmaI2_general {old : Nat} {B : Block} (hB : ∀ a ∈ B.args, a.VarsIn old)
    {g : Gen} (hg : g ∈ B.companions) {D m : Nat} (hd : monoDeg m + g.charge ≤ D) :
    ∀ n ∈ (BPoly.mul (BPoly.X m) g.poly).terms, monoDeg (maskDiff n old) + g.charge ≤ D + B.h := by
  intro n hn
  have h := row_selLE (B.companion_selLE old hB hg) n hn
  omega

def Package.AffineL1 (old : Nat) (E : Package) : Prop :=
  ∀ B ∈ E.blocks, B.h = 1 ∧ ∀ a ∈ B.args, a.VarsIn old ∧ a.deg = 1

def RowSelBound (old D : Nat) (E : Package) (k : Nat) : Prop :=
  ∀ g ∈ E.gens, ∀ m : Nat, subMask m (old ||| E.sel) = true → monoDeg m + g.charge ≤ D →
    ∀ n ∈ (BPoly.mul (BPoly.X m) g.poly).terms, monoDeg (maskDiff n old) ≤ k

theorem foldr_max_eq_one : ∀ l : List Nat, l ≠ [] → (∀ x ∈ l, x = 1) → l.foldr max 0 = 1
  | [], h, _ => absurd rfl h
  | [x], _, h => by simp [h x (List.mem_cons_self ..)]
  | x :: y :: t, _, h => by
    rw [List.foldr_cons, foldr_max_eq_one (y :: t) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz)),
        h x (List.mem_cons_self ..)]; rfl

theorem Block.charge_eq_three {old : Nat} {B : Block}
    (hB : B.h = 1 ∧ ∀ a ∈ B.args, a.VarsIn old ∧ a.deg = 1) {g : Gen} (hg : g ∈ B.companions) :
    g.charge = 3 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  have hq : B.argDeg = 1 := by
    unfold Block.argDeg
    apply foldr_max_eq_one
    · intro hnil
      have hm : a.deg ∈ B.args.map BPoly.deg := List.mem_map_of_mem ha
      rw [hnil] at hm; cases hm
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact (hB.2 b hb).2
  simp only [hB.1, hq, (hB.2 a ha).2]

theorem lemmaI2_D {old : Nat} {E : Package} (hE : E.AffineL1 old) (D : Nat) :
    RowSelBound old D E (D - 2) := by
  intro g hg m _ hd n hn
  obtain ⟨B, hB, hgB⟩ := List.mem_flatMap.mp hg
  have h3 := Block.charge_eq_three (hE B hB) hgB
  have hgen := lemmaI2_general (fun a ha => ((hE B hB).2 a ha).1) hgB hd n hn
  rw [h3, (hE B hB).1] at hgen
  omega

theorem isPseudoCompletion_of_companions {old D : Nat} {ℓ0 : LinFun} {F : List Gen}
    (hℓ : IsBaseDesign old ℓ0 D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E : Package} {φ : Nat → BPoly}
    (h1 : φ 0 = BPoly.one) (hv : ∀ s, (φ s).VarsIn old) (hd : ∀ s, (φ s).DegLE (monoDeg s))
    (hcomp : ∀ g ∈ E.gens, ∀ m, subMask m (old ||| E.sel) = true → monoDeg m + g.charge ≤ D →
      ℓ0.eval (Psi old φ (BPoly.mul (BPoly.X m) g.poly)) = false) :
    IsPseudoCompletion old ℓ0 D F E φ := by
  refine ⟨h1, hv, hd, ?_⟩
  intro p hp
  induction hp with
  | zero => rfl
  | add _ _ ih1 ih2 => rw [Psi_add, LinFun.eval_add, ih1, ih2]; rfl
  | row f hf m hm hdeg =>
    rcases List.mem_append.mp hf with hfF | hfE
    · have hbase : BPoly.mul (BPoly.X m) f.poly =
          BPoly.mul (BPoly.X (maskDiff m old)) (BPoly.mul (BPoly.X (m &&& old)) f.poly) := by
        rw [← BPoly.mul_assoc, BPoly.mul_X_X, Nat.or_comm, land_lor_maskDiff]
      have hvars : (BPoly.mul (BPoly.X (m &&& old)) f.poly).VarsIn old :=
        (BPoly.varsIn_X (by rw [subMask_iff_testBit]; intro i hi; rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2)).mul (hF f hfF)
      rw [hbase, BPoly.mul_comm (BPoly.X (maskDiff m old)), Psi_mul_old hvars, Psi_X]
      have hd0 : maskDiff (maskDiff m old) old = maskDiff m old := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [maskDiff, Nat.testBit_xor, Nat.testBit_and]
        cases m.testBit i <;> cases old.testBit i <;> rfl
      have h0 : maskDiff m old &&& old = 0 := by
        rw [Nat.and_comm]; exact land_disj_maskDiff m old |> fun h => by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [maskDiff, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
          cases m.testBit i <;> cases old.testBit i <;> rfl
      rw [hd0, h0, ← BPoly.one, BPoly.mul_one, BPoly.mul_comm]
      have hrow : R old (monoDeg (m &&& old) + f.charge) F (BPoly.mul (BPoly.X (m &&& old)) f.poly) :=
        W.row f hfF (m &&& old) (by rw [subMask_iff_testBit]; intro i hi; rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2) (Nat.le_refl _)
      have hmul := mul_mem_W (hd (maskDiff m old)) (hv (maskDiff m old)) hrow
      have hsp := monoDeg_split m old
      exact hℓ.2 _ (W_mono_D (by omega) hmul)
    · exact hcomp f hfE m hm hdeg

theorem lemmaI2_D_transfer {old D : Nat} {ℓ0 : LinFun} {F : List Gen}
    (hℓ : IsBaseDesign old ℓ0 D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E : Package} (hE : E.AffineL1 old) {φ φ' : Nat → BPoly}
    (h1 : φ' 0 = BPoly.one) (hv : ∀ s, (φ' s).VarsIn old) (hd : ∀ s, (φ' s).DegLE (monoDeg s))
    (hagree : ∀ s, monoDeg s ≤ D - 2 → φ s = φ' s) (h : IsPseudoCompletion old ℓ0 D F E φ) :
    IsPseudoCompletion old ℓ0 D F E φ' := by
  refine isPseudoCompletion_of_companions hℓ hF h1 hv hd ?_
  intro g hg m hm hdeg
  have hPsi : Psi old φ' (BPoly.mul (BPoly.X m) g.poly) = Psi old φ (BPoly.mul (BPoly.X m) g.poly) := by
    apply BPoly.linMap_congr; intro n hn
    rw [hagree (maskDiff n old) (lemmaI2_D hE D g hg m hm hdeg n hn)]
  rw [hPsi]
  exact h.kills _ (W.row g (List.mem_append_right _ hg) m hm hdeg)

theorem lemmaI2_D_truncate {old D : Nat} {ℓ0 : LinFun} {F : List Gen}
    (hℓ : IsBaseDesign old ℓ0 D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E : Package} (hE : E.AffineL1 old) {φ : Nat → BPoly}
    (h : IsPseudoCompletion old ℓ0 D F E φ) :
    IsPseudoCompletion old ℓ0 D F E (fun s => if monoDeg s ≤ D - 2 then φ s else BPoly.zero) := by
  refine lemmaI2_D_transfer hℓ hF hE ?_ ?_ ?_ (fun s hs => by simp [hs]) h
  · simp [monoDeg_zero, h.one]
  · intro s; split; exact h.vars s; exact BPoly.varsIn_zero old
  · intro s; split; exact h.deg s; exact BPoly.degLE_zero _

/-- Proposition I.5 (Forced Refusal Step): if `1` is a sum of elements from `C_D(F, E_i)` (`E_i ∈ Es`)
and `C_D(F, E')`, then any base functional `ℓ` with `ℓ(1) = true` passing all `E_i ∈ Es` must refuse `E'`. -/
theorem forced_refusal_step {old D : Nat} {ℓ : LinFun} {F : List Gen}
    (h1 : ℓ.eval BPoly.one = true) (Es : List Package) (E' : Package)
    (hpass : ∀ E ∈ Es, Passes old ℓ D F E)
    (ps : List (Package × BPoly)) (q : BPoly)
    (hps : ∀ x ∈ ps, x.1 ∈ Es ∧ C old D F x.1 x.2)
    (hq : C old D F E' q)
    (hsum : BPoly.add (BPoly.sumList (ps.map Prod.snd)) q = BPoly.one) :
    ¬ Passes old ℓ D F E' := by
  rintro ⟨φ', hφ'⟩
  have hz_ps : ℓ.eval (BPoly.sumList (ps.map Prod.snd)) = false := by
    rw [LinFun.eval_sumList, List.map_map]
    have hall : ∀ x ∈ ps, ℓ.eval x.2 = false := by
      intro x hx
      obtain ⟨hxE, hxC⟩ := hps x hx
      obtain ⟨φ, hφ⟩ := hpass x.1 hxE
      exact hφ.kills_C hxC
    have hmap : List.map (ℓ.eval ∘ Prod.snd) ps = ps.map fun _ => false := List.map_congr_left hall
    rw [hmap, xorList_map_false]
  have hz_q : ℓ.eval q = false := hφ'.kills_C hq
  have h1f := congrArg ℓ.eval hsum
  rw [LinFun.eval_add, hz_ps, hz_q, h1] at h1f
  cases h1f

/-- Target 5: Theorem I / `I_D` (Column Theorem at all budgets `D`), Lemma I.2_D (`|s| ≤ D - 2`) & truncation,
and Proposition I.5 (`forced_refusal_step`). -/
theorem theorem_i_column_theorem_all_degrees :
    (∀ old D ℓ0 F, IsBaseDesign old ℓ0 D F → (∀ f ∈ F, f.poly.VarsIn old) →
      ∀ (L : List (Package × (Nat → BPoly))),
        (∀ x ∈ L, x.1.GensIn old) → (∀ x ∈ L, disjMask old x.1.sel = true) →
        (L.map fun x => x.1.sel).Pairwise (fun a b => disjMask a b = true) →
        (∀ x ∈ L, IsPseudoCompletion old ℓ0 D F x.1 x.2) →
        IsPseudoCompletion old ℓ0 D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) ∧
        IsDesign old (ellPhi old ℓ0 (prodPhiList L)) D F (Package.unionList (L.map Prod.fst)) ∧
        ¬ HasExtRefutation old D F (Package.unionList (L.map Prod.fst))) ∧
    (∀ old E, E.AffineL1 old → ∀ D, RowSelBound old D E (D - 2)) ∧
    (∀ old D ℓ0 F, IsBaseDesign old ℓ0 D F → (∀ f ∈ F, f.poly.VarsIn old) →
      ∀ E, E.AffineL1 old → ∀ φ, IsPseudoCompletion old ℓ0 D F E φ →
        IsPseudoCompletion old ℓ0 D F E (fun s => if monoDeg s ≤ D - 2 then φ s else BPoly.zero)) ∧
    (∀ old D ℓ F, ℓ.eval BPoly.one = true → ∀ (Es : List Package) (E' : Package),
      (∀ E ∈ Es, Passes old ℓ D F E) → ∀ (ps : List (Package × BPoly)) (q : BPoly),
      (∀ x ∈ ps, x.1 ∈ Es ∧ C old D F x.1 x.2) → C old D F E' q →
      BPoly.add (BPoly.sumList (ps.map Prod.snd)) q = BPoly.one → ¬ Passes old ℓ D F E') :=
  ⟨fun old D _ _ hℓ hF L hg ho hp he => theoremI_everyD old D hℓ hF L hg ho hp he,
   fun _ _ hE D => lemmaI2_D hE D,
   fun _ _ _ _ hℓ hF _ hE _ h => lemmaI2_D_truncate hℓ hF hE h,
   fun _ _ _ _ h1 Es E' hp ps q hps hq hs => forced_refusal_step h1 Es E' hp ps q hps hq hs⟩

/-! ### Theorem G (Completion Floor), Lemma G3 (Mixed Substitution), Lemma G2, and Corollary G4 -/

structure IsCompletion (old e : Nat) (E : Package) (σ : Nat → BPoly) : Prop where
  vars : ∀ r, E.sel.testBit r = true → (σ r).VarsIn old
  deg : ∀ r, E.sel.testBit r = true → (σ r).DegLE e
  kills : ∀ g ∈ E.gens, BPoly.subst (BPoly.selSubst E.sel σ) g.poly = BPoly.zero

theorem subst_W_le {τ : Nat → BPoly} {U U' S D e c : Nat} {G G' : List Gen}
    (hτ : ∀ v, U.testBit v = true → (τ v).VarsIn U' ∧ (τ v).DegLE (if S.testBit v then e else 1))
    (hG : ∀ f ∈ G, BPoly.subst τ f.poly = BPoly.zero ∨
      (c ≤ f.charge ∧ ∃ f' ∈ G', BPoly.subst τ f.poly = f'.poly ∧ f'.charge ≤ f.charge))
    {p : BPoly} (hp : W D G U p) :
    W (D + (e - 1) * (D - c)) G' U' (BPoly.subst τ p) := by
  induction hp with
  | zero => exact W.zero
  | add _ _ ih1 ih2 => rw [BPoly.subst_add]; exact W.add ih1 ih2
  | row f hf m hm hd =>
    rw [BPoly.subst_mul]
    rcases hG f hf with hzero | ⟨hcf, f', hf', hpoly, hch⟩
    · rw [hzero, BPoly.mul_zero]; exact W.zero
    · rw [hpoly]
      have hm_vars : (BPoly.subst τ (BPoly.X m)).VarsIn U' :=
        BPoly.subst_varsIn (BPoly.varsIn_X hm) (fun v hv => (hτ v hv).1)
      have hm_deg : (BPoly.subst τ (BPoly.X m)).DegLE (monoDeg (maskDiff m S) + e * monoDeg (m &&& S)) := by
        rw [BPoly.subst_X]
        exact BPoly.substMono_degLE_selective fun v hv =>
          (hτ v ((subMask_iff_testBit m U).mp hm v hv)).2
      have hsp := monoDeg_split m S
      have h1 : monoDeg (maskDiff m S) + e * monoDeg (m &&& S) ≤ monoDeg m + (e - 1) * monoDeg m := by
        cases e with
        | zero => omega
        | succ e' =>
          have hmul : (e' + 1) * monoDeg (m &&& S) = monoDeg (m &&& S) + e' * monoDeg (m &&& S) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hle : e' * monoDeg (m &&& S) ≤ e' * monoDeg m := Nat.mul_le_mul_left e' (by omega)
          simp only [Nat.add_sub_cancel]
          omega
      have h2 : (e - 1) * monoDeg m ≤ (e - 1) * (D - c) := Nat.mul_le_mul_left _ (by omega)
      have hbase : W f'.charge G' U' (BPoly.mul (BPoly.X 0) f'.poly) :=
        W.row f' hf' 0 (subMask_zero U') (by rw [monoDeg_zero, Nat.zero_add]; exact Nat.le_refl _)
      rw [← BPoly.one, BPoly.one_mul] at hbase
      have hmul := mul_mem_W (hm_deg.mono (Nat.le_trans h1 (Nat.add_le_add_left h2 _))) hm_vars hbase
      exact W_mono_D (by omega) hmul

/-- Lemma G3 (Mixed Substitution). -/
theorem mixedSubstitution {old D e c : Nat} {F : List Gen} {Ec Ep : Package} {σ : Nat → BPoly}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hEp : Ep.GensIn old)
    (hcF : ∀ f ∈ F, f.poly ≠ BPoly.zero → c ≤ f.charge)
    (hcEp : ∀ g ∈ Ep.gens, g.poly ≠ BPoly.zero → c ≤ g.charge)
    (hdo : disjMask old Ec.sel = true) (hdp : disjMask Ec.sel Ep.sel = true)
    (hσ : IsCompletion old e Ec σ) {p : BPoly} (hp : C old D F (Ec.union Ep) p) :
    C old (D + (e - 1) * (D - c)) F Ep p := by
  obtain ⟨hpW, hpA⟩ := hp
  have hfix : ∀ v, (old ||| Ep.sel).testBit v = true → BPoly.selSubst Ec.sel σ v = BPoly.Xv v := by
    intro v hv
    apply BPoly.selSubst_of_not_mem
    rw [Nat.testBit_or, Bool.or_eq_true] at hv
    rcases hv with h1 | h2
    · exact (disjMask_iff_testBit old Ec.sel).mp hdo v h1
    · exact (disjMask_iff_testBit Ep.sel Ec.sel).mp (disjMask_symm hdp) v h2
  have hpfix : BPoly.subst (BPoly.selSubst Ec.sel σ) p = p :=
    BPoly.subst_eq_self hpA (fun v hv => hfix v (by rw [Nat.testBit_or, hv]; rfl))
  have hres := subst_W_le (τ := BPoly.selSubst Ec.sel σ)
    (U := old ||| (Ec.union Ep).sel) (U' := old ||| Ep.sel) (S := Ec.sel) (e := e) (c := c)
    (G := F ++ (Ec.union Ep).gens) (G' := F ++ Ep.gens)
    (fun v hv => by
      by_cases hvc : Ec.sel.testBit v = true
      · rw [BPoly.selSubst_of_mem σ hvc]; simp only [hvc, ↓reduceIte]
        exact ⟨(hσ.vars v hvc).mono (subMask_lor_left old Ep.sel), hσ.deg v hvc⟩
      · have hcf : Ec.sel.testBit v = false := by cases hc : Ec.sel.testBit v <;> simp_all
        rw [BPoly.selSubst_of_not_mem σ hcf]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        rw [Package.sel_union, Nat.testBit_or, Nat.testBit_or, hcf, Bool.false_or] at hv
        exact ⟨BPoly.varsIn_Xv (by rw [Nat.testBit_or]; exact hv), BPoly.degLE_Xv v⟩)
    (fun f hf => by
      rw [Package.gens_union, List.mem_append, List.mem_append] at hf
      rcases hf with hf | hf | hf
      · by_cases h0 : f.poly = BPoly.zero
        · left; rw [h0]; rfl
        · right; refine ⟨hcF f hf h0, f, List.mem_append_left _ hf,
            BPoly.subst_eq_self ((hF f hf).mono (subMask_lor_left old Ep.sel)) hfix, Nat.le_refl _⟩
      · left; exact hσ.kills f hf
      · by_cases h0 : f.poly = BPoly.zero
        · left; rw [h0]; rfl
        · right; refine ⟨hcEp f hf h0, f, List.mem_append_right _ hf,
            BPoly.subst_eq_self (hEp f hf) hfix, Nat.le_refl _⟩)
    hpW
  rw [hpfix] at hres
  exact ⟨hres, hpA⟩

/-- Theorem G (Completion Floor): `C_D(F, E) ⊆ R_{D + (e - 1)(D - c_F)}(F)`. -/
theorem completionFloor {old D e cF : Nat} {F : List Gen} {E : Package} {σ : Nat → BPoly}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hcF : ∀ f ∈ F, f.poly ≠ BPoly.zero → cF ≤ f.charge)
    (hdo : disjMask old E.sel = true) (hσ : IsCompletion old e E σ)
    {p : BPoly} (hp : C old D F E p) : R old (D + (e - 1) * (D - cF)) F p := by
  have hu : E.union Package.empty = E := by simp [Package.union, Package.empty]
  have h := mixedSubstitution (Ep := Package.empty) (c := cF) hF (fun _ h => nomatch h) hcF
    (fun _ h => nomatch h) hdo (by rw [Package.sel_empty, disjMask_iff_land, Nat.and_zero]) hσ (hu ▸ hp)
  exact (R_eq_Wext_empty old _ F p).mpr h.1

theorem one_not_mem_R_zero {old : Nat} {F : List Gen}
    (hcF : ∀ f ∈ F, f.poly ≠ BPoly.zero → 1 ≤ f.charge) : ¬ R old 0 F BPoly.one := by
  intro h
  have hzero : ∀ p, R old 0 F p → p = BPoly.zero := by
    intro p hp
    induction hp with
    | zero => rfl
    | add _ _ ih1 ih2 => rw [ih1, ih2, BPoly.add_zero]
    | row f hf m _ hd =>
      by_cases h0 : f.poly = BPoly.zero
      · rw [h0, BPoly.mul_zero]
      · have := hcF f hf h0; omega
  exact BPoly.one_ne_zero (hzero BPoly.one h)

/-- Corollary G1: `⌈(d - 1)/e⌉ + 1 ≤ D` for every `e`-completable package (`e ≥ 1`). -/
theorem completionFloor_degree {old D e cF d : Nat} {F : List Gen} {E : Package} {σ : Nat → BPoly}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hcF : ∀ f ∈ F, f.poly ≠ BPoly.zero → cF ≤ f.charge)
    (hc1 : 1 ≤ cF) (he : 1 ≤ e) (hNS : ∀ D', R old D' F BPoly.one → d ≤ D')
    (hdo : disjMask old E.sel = true) (hσ : IsCompletion old e E σ)
    (h : HasExtRefutation old D F E) : (d - 1 + (e - 1)) / e + 1 ≤ D := by
  have h1 := completionFloor hF hcF hdo hσ h
  cases D with
  | zero =>
    simp only [Nat.zero_sub, Nat.mul_zero, Nat.add_zero] at h1
    exact absurd h1 (one_not_mem_R_zero fun f hf h0 => Nat.le_trans hc1 (hcF f hf h0))
  | succ D' =>
    have hd := hNS _ h1
    have hm1 : (e - 1) * (D' + 1 - cF) ≤ (e - 1) * D' := Nat.mul_le_mul_left _ (by omega)
    have hm2 : e * D' = D' + (e - 1) * D' := by
      cases e with
      | zero => omega
      | succ e' => simp only [Nat.add_sub_cancel]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hle : d - 1 ≤ e * D' := by omega
    have hdiv : (d - 1 + (e - 1)) / e ≤ D' := by
      have hle' : d - 1 + (e - 1) < e * (D' + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      by_cases hq : (d - 1 + (e - 1)) / e ≤ D'
      · exact hq
      · exfalso
        have hge : D' + 1 ≤ (d - 1 + (e - 1)) / e := by omega
        have hm := Nat.le_trans (Nat.mul_le_mul_left e hge) (Nat.mul_div_le (d - 1 + (e - 1)) e)
        omega
    omega

/-- Unconditional Unified Floor (Theorem A + Theorem G): for any leveled `e`-completable package,
`max (min d 5) (⌈(d - 1)/e⌉ + 1) ≤ D`. -/
theorem completionFloor_degree_with_theoremA {old D e cF d : Nat} {F : List Gen} {E : Package}
    {σ : Nat → BPoly} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hcF : ∀ f ∈ F, f.poly ≠ BPoly.zero → cF ≤ f.charge) (hc1 : 1 ≤ cF) (he : 1 ≤ e)
    (hNS : ∀ D', R old D' F BPoly.one → d ≤ D') (hlev : Leveled old E.blocks)
    (hσ : IsCompletion old e E σ) (h : HasExtRefutation old D F E) :
    max (min d 5) ((d - 1 + (e - 1)) / e + 1) ≤ D :=
  Nat.max_le.mpr ⟨degree_floor_nat old d D hF hNS E hlev h,
    completionFloor_degree hF hcF hc1 he hNS (leveled_disj_sel old E.blocks hlev) hσ h⟩

/-- Lemma G2(a)/(d): Telescoping completion of a single level-1 block with `m` arguments of degree `≤ d`
gives an `(m - 1) * d`-completion (in particular, arity-2 affine blocks have `e = 1` affine completions). -/
def teleVals : List BPoly → BPoly → List BPoly
  | [], _ => []
  | g :: rest, prefixProd => prefixProd :: teleVals rest (BPoly.mul prefixProd (BPoly.add BPoly.one g))

theorem teleVals_length (gs : List BPoly) (acc : BPoly) : (teleVals gs acc).length = gs.length := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih => simp [teleVals, ih]

theorem teleVals_eval (gs : List BPoly) (acc : BPoly) (x : Nat → Bool) :
    xorList ((teleVals gs acc).zip gs |>.map fun pg => BPoly.evalAt x pg.1 && BPoly.evalAt x pg.2) =
      (BPoly.evalAt x acc && gs.any (BPoly.evalAt x)) := by
  induction gs generalizing acc with
  | nil => simp [teleVals, xorList]
  | cons g rest ih =>
    simp only [teleVals, List.zip_cons_cons, List.map_cons, xorList, ih, BPoly.evalAt_mul, BPoly.evalAt_add,
      BPoly.evalAt_one, List.any_cons]
    cases BPoly.evalAt x acc <;> cases BPoly.evalAt x g <;> cases rest.any (BPoly.evalAt x) <;> rfl

theorem teleVals_varsIn {old : Nat} (gs : List BPoly) (acc : BPoly) (hacc : acc.VarsIn old)
    (hgs : ∀ g ∈ gs, g.VarsIn old) : ∀ q ∈ teleVals gs acc, q.VarsIn old := by
  induction gs generalizing acc with
  | nil => intro _ h; cases h
  | cons g rest ih =>
    intro q hq
    cases hq with
    | head => exact hacc
    | tail _ hm =>
      exact ih (BPoly.mul acc (BPoly.add BPoly.one g))
        (hacc.mul ((BPoly.varsIn_one old).add (hgs g (List.mem_cons_self ..))))
        (fun a ha => hgs a (List.mem_cons_of_mem _ ha)) q hm

theorem teleVals_degLE {d : Nat} (gs : List BPoly) (acc : BPoly) (k : Nat) (hacc : acc.DegLE k)
    (hgs : ∀ g ∈ gs, g.DegLE d) : ∀ q ∈ teleVals gs acc, q.DegLE (k + (gs.length - 1) * d) := by
  induction gs generalizing acc k with
  | nil => intro _ h; cases h
  | cons g rest ih =>
    intro q hq
    cases hq with
    | head => exact hacc.mono (by omega)
    | tail _ hm =>
      have hnext := ih (BPoly.mul acc (BPoly.add BPoly.one g)) (k + d)
        (hacc.mul ((BPoly.degLE_one d).add (hgs g (List.mem_cons_self ..))))
        (fun a ha => hgs a (List.mem_cons_of_mem _ ha)) q hm
      cases rest with
      | nil => cases hm
      | cons g2 rest2 =>
        simp only [List.length_cons, Nat.add_sub_cancel] at hnext ⊢
        exact hnext.mono (by rw [Nat.succ_mul]; omega)

theorem telescoping_completion {old d : Nat} (B : Block) (hB : B.WF old)
    (hdeg : ∀ g ∈ B.args, g.DegLE d) :
    ∃ σ, IsCompletion old ((B.args.length - 1) * d) ⟨[B]⟩ σ := by
  let vals := teleVals B.args BPoly.one
  let σ : Nat → BPoly := updateSel B.sel vals (fun _ => BPoly.zero)
  have hlen : vals.length = B.args.length := teleVals_length B.args BPoly.one
  have hv : ∀ q ∈ vals, q.VarsIn old := teleVals_varsIn B.args BPoly.one (BPoly.varsIn_one old) hB.args
  have hd : ∀ q ∈ vals, q.DegLE ((B.args.length - 1) * d) := by
    have h := teleVals_degLE B.args BPoly.one 0 (BPoly.degLE_one 0) hdeg
    simpa [Nat.zero_add] using h
  refine ⟨σ, fun v _ => updateSel_prop B.sel vals _ hv (fun _ => BPoly.varsIn_zero old) v,
          fun v _ => updateSel_prop B.sel vals _ hd (fun _ => BPoly.degLE_zero _) v, ?_⟩
  intro g hg
  have hgs : (⟨[B]⟩ : Package).gens = B.companions := by simp [Package.gens]
  have hsel_eq : (⟨[B]⟩ : Package).sel = B.selectors := by simp [Package.sel, Block.selectors]
  rw [hgs] at hg
  rw [hsel_eq]
  obtain ⟨arg, harg, rfl⟩ := List.mem_map.mp hg
  apply BPoly.eq_zero_of_evalAt_false; intro x
  rw [BPoly.evalAt_subst, BPoly.evalAt_mul]
  have harg_eval : BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst B.selectors σ v)) arg = BPoly.evalAt x arg := by
    apply BPoly.evalAt_congr (hB.args arg harg); intro v hv
    have hSf := (disjMask_iff_testBit old B.selectors).mp hB.disjoint v hv
    rw [BPoly.selSubst_of_not_mem σ hSf, BPoly.evalAt_Xv]
  cases ha : BPoly.evalAt x arg
  · rw [harg_eval, ha, Bool.false_and]
  · have hfac : BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst B.selectors σ v)) B.factor = false := by
      unfold Block.factor
      rw [BPoly.evalAt_prodList, my_all_eq_false]
      have h0 : 0 < B.h := hB.acc
      refine ⟨BPoly.add BPoly.one (B.selSum 0), List.mem_map_of_mem (List.mem_range.mpr h0), ?_⟩
      rw [BPoly.evalAt_add, BPoly.evalAt_one]
      let row0 := B.sel.getD 0 []
      have hrow0mem : row0 ∈ B.sel := by
        have hget : B.sel[0]? = some (B.sel[0]'h0) := List.getElem?_eq_getElem h0
        have : row0 = B.sel[0]'h0 := by simp [row0, hget]
        rw [this]; exact List.getElem_mem h0
      have hlen0 : row0.length = B.args.length := hB.rows row0 hrow0mem
      unfold Block.selSum
      rw [BPoly.evalAt_sumList, List.map_map]
      have hzip_eq : ((row0.zip B.args).map fun rg =>
          BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst B.selectors σ v)) (BPoly.mul (BPoly.Xv rg.1) rg.2)) =
          ((vals.zip B.args).map fun pg => BPoly.evalAt x pg.1 && BPoly.evalAt x pg.2) := by
        apply List.ext_getElem
        · simp [hlen0, hlen]
        · intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_zip]
          rw [BPoly.evalAt_mul, BPoly.evalAt_Xv]
          have hjr : j < row0.length := by simp [hlen0] at hj1; omega
          have hja : j < B.args.length := by simp [hlen0] at hj1; omega
          have hmem : B.selectors.testBit (row0[j]'hjr) = true :=
            (testBit_listMask_iff _ _).mpr (List.mem_flatten.mpr ⟨row0, hrow0mem, List.getElem_mem hjr⟩)
          rw [BPoly.selSubst_of_mem σ hmem]
          have hupd : σ (row0[j]'hjr) = vals[j]'(by rw [hlen]; exact hja) :=
            updateSel_mem B.sel vals (fun _ => BPoly.zero) hB.nodup
              (fun r hr => by rw [hlen]; exact hB.rows r hr) hrow0mem hjr
          have hargj : BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst B.selectors σ v)) (B.args[j]'hja) =
              BPoly.evalAt x (B.args[j]'hja) := by
            apply BPoly.evalAt_congr (hB.args _ (List.getElem_mem hja)); intro v hv
            rw [BPoly.selSubst_of_not_mem σ ((disjMask_iff_testBit old B.selectors).mp hB.disjoint v hv), BPoly.evalAt_Xv]
          rw [hupd, hargj]
      change xor true (xorList ((row0.zip B.args).map fun rg =>
          BPoly.evalAt (fun v => BPoly.evalAt x (BPoly.selSubst B.selectors σ v)) (BPoly.mul (BPoly.Xv rg.1) rg.2))) = false
      rw [hzip_eq, teleVals_eval B.args BPoly.one x, BPoly.evalAt_one, Bool.true_and,
          List.any_eq_true.mpr ⟨arg, harg, ha⟩]; rfl
    rw [hfac, Bool.and_false]

/-- Corollary G4 (Column Theorem + Completions): composes Lemma G3 (`mixedSubstitution`) with Theorem I. -/
theorem completionColumn {old D e c : Nat} {ℓ0 : LinFun} {F : List Gen} {Ec : Package} {σ : Nat → BPoly}
    (L : List (Package × (Nat → BPoly)))
    (hℓ : IsBaseDesign old ℓ0 (D + (e - 1) * (D - c)) F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hcF : ∀ f ∈ F, f.poly ≠ BPoly.zero → c ≤ f.charge) (hσ : IsCompletion old e Ec σ)
    (hdo : disjMask old Ec.sel = true) (hgens : ∀ x ∈ L, x.1.GensIn old)
    (hold : ∀ x ∈ L, disjMask old x.1.sel = true)
    (hpair : (L.map fun x => x.1.sel).Pairwise fun a b => disjMask a b = true)
    (hcE : ∀ x ∈ L, ∀ g ∈ x.1.gens, g.poly ≠ BPoly.zero → c ≤ g.charge)
    (hdc : ∀ x ∈ L, disjMask Ec.sel x.1.sel = true)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ0 (D + (e - 1) * (D - c)) F x.1 x.2) :
    ¬ HasExtRefutation old D F (Ec.union (Package.unionList (L.map Prod.fst))) := by
  intro h
  have hEp : (Package.unionList (L.map Prod.fst)).GensIn old :=
    Package.gensIn_unionList fun E hE => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hE; exact hgens x hx
  have hcEp : ∀ g ∈ (Package.unionList (L.map Prod.fst)).gens, g.poly ≠ BPoly.zero → c ≤ g.charge := by
    intro g hg h0
    have hmem : ∀ (Es : List Package), g ∈ (Package.unionList Es).gens → ∃ E ∈ Es, g ∈ E.gens := by
      intro Es
      induction Es with
      | nil => intro hx; cases hx
      | cons E rest ih =>
        intro hx
        rw [Package.unionList, Package.gens_union, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact ⟨E, List.mem_cons_self .., h1⟩
        · obtain ⟨E', hE', hg'⟩ := ih h2; exact ⟨E', List.mem_cons_of_mem _ hE', hg'⟩
    obtain ⟨E, hE, hgE⟩ := hmem _ hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hE
    exact hcE x hx g hgE h0
  have hdp : disjMask Ec.sel (Package.unionList (L.map Prod.fst)).sel = true :=
    Package.disj_unionList fun E hE => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hE; exact hdc x hx
  have h' := mixedSubstitution hF hEp hcF hcEp hdo hdp hσ h
  exact (theoremI_everyD old (D + (e - 1) * (D - c)) hℓ hF L hgens hold hpair heach).2.2 h'

/-- Target 6: Theorem G (Completion Floor), Lemma G3 (Mixed Substitution), Corollary G1 & Unconditional
Theorem A + G Floor `max (min d 5) (⌈(d - 1)/e⌉ + 1) ≤ D`, Lemma G2(a)/(d) telescoping completion,
and Corollary G4 (`completionColumn`). -/
theorem theorem_g_completion_floor_and_mixed_substitution :
    (∀ old D e c F Ec Ep σ, (∀ f ∈ F, f.poly.VarsIn old) → Ep.GensIn old →
      (∀ f ∈ F, f.poly ≠ BPoly.zero → c ≤ f.charge) → (∀ g ∈ Ep.gens, g.poly ≠ BPoly.zero → c ≤ g.charge) →
      disjMask old Ec.sel = true → disjMask Ec.sel Ep.sel = true → IsCompletion old e Ec σ →
      ∀ p, C old D F (Ec.union Ep) p → C old (D + (e - 1) * (D - c)) F Ep p) ∧
    (∀ old D e cF d F E σ, (∀ f ∈ F, f.poly.VarsIn old) → (∀ f ∈ F, f.poly ≠ BPoly.zero → cF ≤ f.charge) →
      1 ≤ cF → 1 ≤ e → (∀ D', R old D' F BPoly.one → d ≤ D') → Leveled old E.blocks →
      IsCompletion old e E σ → HasExtRefutation old D F E →
      max (min d 5) ((d - 1 + (e - 1)) / e + 1) ≤ D) ∧
    (∀ old d (B : Block), B.WF old → (∀ g ∈ B.args, g.DegLE d) →
      ∃ σ, IsCompletion old ((B.args.length - 1) * d) ⟨[B]⟩ σ) ∧
    (∀ old D e c ℓ0 F Ec σ (L : List (Package × (Nat → BPoly))),
      IsBaseDesign old ℓ0 (D + (e - 1) * (D - c)) F → (∀ f ∈ F, f.poly.VarsIn old) →
      (∀ f ∈ F, f.poly ≠ BPoly.zero → c ≤ f.charge) → IsCompletion old e Ec σ →
      disjMask old Ec.sel = true → (∀ x ∈ L, x.1.GensIn old) → (∀ x ∈ L, disjMask old x.1.sel = true) →
      (L.map fun x => x.1.sel).Pairwise (fun a b => disjMask a b = true) →
      (∀ x ∈ L, ∀ g ∈ x.1.gens, g.poly ≠ BPoly.zero → c ≤ g.charge) →
      (∀ x ∈ L, disjMask Ec.sel x.1.sel = true) →
      (∀ x ∈ L, IsPseudoCompletion old ℓ0 (D + (e - 1) * (D - c)) F x.1 x.2) →
      ¬ HasExtRefutation old D F (Ec.union (Package.unionList (L.map Prod.fst)))) :=
  ⟨fun _ _ _ _ _ _ _ _ hF hEp hcF hcEp hdo hdp hσ _ hp => mixedSubstitution hF hEp hcF hcEp hdo hdp hσ hp,
   fun _ _ _ _ _ _ _ _ hF hcF hc1 he hNS hlev hσ h => completionFloor_degree_with_theoremA hF hcF hc1 he hNS hlev hσ h,
   fun _ _ B hB hdeg => telescoping_completion B hB hdeg,
   fun _ _ _ _ _ _ _ _ L hℓ hF hcF hσ hdo hg ho hp hcE hdc he => completionColumn L hℓ hF hcF hσ hdo hg ho hp hcE hdc he⟩

/-! ## Section 7: Functional `¬PHP_n`, Lemma G5 (Restriction Monotonicity & Gateway), and Prop G6 (Parity Obstruction) -/

def phpVars (var : Nat × Nat → Nat) (P H : List Nat) : Nat :=
  listMask (P.flatMap fun i => H.map fun j => var (i, j))

def pigeonGen (var : Nat × Nat → Nat) (H : List Nat) (i : Nat) : Gen :=
  ⟨BPoly.add BPoly.one (BPoly.sumList (H.map fun j => BPoly.Xv (var (i, j)))), 1⟩

def pairGen (var : Nat × Nat → Nat) (a b : Nat × Nat) : Gen :=
  ⟨BPoly.mul (BPoly.Xv (var a)) (BPoly.Xv (var b)), 2⟩

def php (var : Nat × Nat → Nat) (P H : List Nat) : List Gen :=
  P.map (pigeonGen var H) ++
  (H.flatMap fun j => P.flatMap fun i => (P.filter fun i' => decide (i < i')).map fun i' =>
    pairGen var (i, j) (i', j)) ++
  (P.flatMap fun i => H.flatMap fun j => (H.filter fun j' => decide (j < j')).map fun j' =>
    pairGen var (i, j) (i, j'))

def phpN (var : Nat × Nat → Nat) (n : Nat) : List Gen :=
  php var (List.range (n + 1)) (List.range n)

def phpOldN (var : Nat × Nat → Nat) (n : Nat) : Nat :=
  phpVars var (List.range (n + 1)) (List.range n)

theorem testBit_phpVars_iff (var : Nat × Nat → Nat) (P H : List Nat) (v : Nat) :
    (phpVars var P H).testBit v = true ↔ ∃ i ∈ P, ∃ j ∈ H, var (i, j) = v := by
  unfold phpVars
  rw [testBit_listMask_iff, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hv⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩

theorem mem_php {var : Nat × Nat → Nat} {P H : List Nat} {f : Gen} :
    f ∈ php var P H ↔
      (∃ i ∈ P, f = pigeonGen var H i) ∨
      (∃ j ∈ H, ∃ i ∈ P, ∃ i' ∈ P, i < i' ∧ f = pairGen var (i, j) (i', j)) ∨
      (∃ i ∈ P, ∃ j ∈ H, ∃ j' ∈ H, j < j' ∧ f = pairGen var (i, j) (i, j')) := by
  simp only [php, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, i', ⟨hi', hlt⟩, rfl⟩) | ⟨i, hi, j, hj, j', ⟨hj', hlt⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, i, hi, i', hi', hlt, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, j, hj, j', hj', hlt, rfl⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, i', hi', hlt, rfl⟩ | ⟨i, hi, j, hj, j', hj', hlt, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, hj, i, hi, i', ⟨hi', hlt⟩, rfl⟩)
    · exact Or.inr ⟨i, hi, j, hj, j', ⟨hj', hlt⟩, rfl⟩

theorem php_varsIn {var : Nat × Nat → Nat} {P H : List Nat} :
    ∀ f ∈ php var P H, f.poly.VarsIn (phpVars var P H) := by
  intro f hf
  rcases mem_php.mp hf with ⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, i', hi', _, rfl⟩ | ⟨i, hi, j, hj, j', hj', _, rfl⟩
  · apply (BPoly.varsIn_one _).add
    apply BPoly.VarsIn.sumList; intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact BPoly.varsIn_Xv ((testBit_phpVars_iff var P H _).mpr ⟨i, hi, j, hj, rfl⟩)
  · exact (BPoly.varsIn_Xv ((testBit_phpVars_iff var P H _).mpr ⟨i, hi, j, hj, rfl⟩)).mul
      (BPoly.varsIn_Xv ((testBit_phpVars_iff var P H _).mpr ⟨i', hi', j, hj, rfl⟩))
  · exact (BPoly.varsIn_Xv ((testBit_phpVars_iff var P H _).mpr ⟨i, hi, j, hj, rfl⟩)).mul
      (BPoly.varsIn_Xv ((testBit_phpVars_iff var P H _).mpr ⟨i, hi, j', hj', rfl⟩))

theorem php_charge {var : Nat × Nat → Nat} {P H : List Nat} :
    ∀ f ∈ php var P H, 1 ≤ f.charge := by
  intro f hf
  rcases mem_php.mp hf with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;>
    simp [pigeonGen, pairGen]

theorem completionFloor_php {var : Nat × Nat → Nat} {n D e : Nat} {E : Package} {σ : Nat → BPoly}
    (he : 1 ≤ e) (hNS : ∀ D', R (phpOldN var n) D' (phpN var n) BPoly.one → n / 2 + 1 ≤ D')
    (hdo : disjMask (phpOldN var n) E.sel = true) (hσ : IsCompletion (phpOldN var n) e E σ)
    (h : HasExtRefutation (phpOldN var n) D (phpN var n) E) :
    (n / 2 + (e - 1)) / e + 1 ≤ D := by
  have h1 := completionFloor_degree (cF := 1) (d := n / 2 + 1) php_varsIn
    (fun f hf _ => php_charge f hf) (Nat.le_refl 1) he hNS hdo hσ h
  simpa using h1

theorem floor_e2_passes_five (n : Nat) : 6 ≤ (n / 2 + (2 - 1)) / 2 + 1 ↔ 18 ≤ n := by
  constructor <;> intro h <;> omega
theorem floor_e3_passes_five (n : Nat) : 6 ≤ (n / 2 + (3 - 1)) / 3 + 1 ↔ 26 ≤ n := by
  constructor <;> intro h <;> omega

/-! ### Lemma G5: Restriction Monotonicity & Gateway (`m ≤ n`) -/

def Block.mapArgs (τ : Nat → BPoly) (B : Block) : Block := ⟨B.args.map (BPoly.subst τ), B.sel⟩
def Package.mapArgs (τ : Nat → BPoly) (E : Package) : Package := ⟨E.blocks.map (Block.mapArgs τ)⟩

theorem Package.sel_mapArgs (τ : Nat → BPoly) (E : Package) : (E.mapArgs τ).sel = E.sel := by
  simp [Package.sel, Package.mapArgs, Block.mapArgs, List.flatMap_map]

theorem Block.selSum_mapArgs {τ : Nat → BPoly} {B : Block}
    (hτ : ∀ r, B.selectors.testBit r = true → τ r = BPoly.Xv r) (u : Nat) :
    BPoly.subst τ (B.selSum u) = (B.mapArgs τ).selSum u := by
  unfold Block.selSum Block.mapArgs
  rw [BPoly.subst_sumList, List.map_map, List.zip_map_right, List.map_map]
  congr 1; apply List.map_congr_left; intro rg hrg
  dsimp only [Function.comp_def, Prod.map, id]
  rw [BPoly.subst_mul, BPoly.subst_Xv]
  have hr : B.selectors.testBit rg.1 = true :=
    (testBit_listMask_iff _ _).mpr (B.mem_getD_sel_subset u rg.1 (List.of_mem_zip hrg).1)
  rw [hτ rg.1 hr]

theorem Block.factor_mapArgs {τ : Nat → BPoly} {B : Block}
    (hτ : ∀ r, B.selectors.testBit r = true → τ r = BPoly.Xv r) :
    BPoly.subst τ B.factor = (B.mapArgs τ).factor := by
  unfold Block.factor
  rw [BPoly.subst_prodList, List.map_map]
  have hh : (B.mapArgs τ).h = B.h := rfl
  rw [hh]
  congr 1; apply List.map_congr_left; intro u _
  dsimp only [Function.comp_def]
  rw [BPoly.subst_add, BPoly.subst_one, Block.selSum_mapArgs hτ u]

theorem subst_degLE_of_degLE_one {τ : Nat → BPoly} (hτ : ∀ v, (τ v).DegLE 1) (p : BPoly) :
    (BPoly.subst τ p).deg ≤ p.deg := by
  apply BPoly.deg_le_of_degLE
  apply BPoly.DegLE.sumList; intro q hq
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  have h1 := BPoly.substMono_degLE_selective (τ := τ) (S := 0) (e := 1) (m := m) (fun v _ => by
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]; exact hτ v)
  simp only [maskDiff, Nat.and_zero, Nat.xor_zero, monoDeg_zero, Nat.mul_zero, Nat.add_zero] at h1
  exact h1.mono (BPoly.degLE_deg p m hm)

theorem argDeg_map_le {τ : Nat → BPoly} (hτ : ∀ v, (τ v).DegLE 1) (l : List BPoly) :
    ((l.map (BPoly.subst τ)).map BPoly.deg).foldr max 0 ≤ (l.map BPoly.deg).foldr max 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨Nat.le_trans (subst_degLE_of_degLE_one hτ a) (Nat.le_max_left _ _),
      Nat.le_trans ih (Nat.le_max_right _ _)⟩

theorem Block.companion_mapArgs {τ : Nat → BPoly} {B : Block}
    (hτ : ∀ r, B.selectors.testBit r = true → τ r = BPoly.Xv r) (hdeg : ∀ v, (τ v).DegLE 1)
    {f : Gen} (hf : f ∈ B.companions) :
    ∃ f' ∈ (B.mapArgs τ).companions, BPoly.subst τ f.poly = f'.poly ∧ f'.charge ≤ f.charge := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  refine ⟨⟨BPoly.mul (BPoly.subst τ g) (B.mapArgs τ).factor,
           (BPoly.subst τ g).deg + (B.mapArgs τ).h * ((B.mapArgs τ).argDeg + 1)⟩, ?_, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨BPoly.subst τ g, List.mem_map_of_mem hg, rfl⟩
  · rw [BPoly.subst_mul, Block.factor_mapArgs hτ]
  · have h1 := subst_degLE_of_degLE_one hdeg g
    have h2 : (B.mapArgs τ).argDeg ≤ B.argDeg := argDeg_map_le hdeg B.args
    have hh : (B.mapArgs τ).h = B.h := rfl
    rw [hh]
    exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1))

theorem Package.selectors_sub_sel {E : Package} {B : Block} (hB : B ∈ E.blocks) :
    subMask B.selectors E.sel = true := by
  rw [subMask_iff_testBit]; intro i hi
  have hm := (testBit_listMask_iff _ _).mp hi
  exact (testBit_listMask_iff _ _).mpr (List.mem_flatMap.mpr ⟨B, hB, hm⟩)

theorem Package.companion_mapArgs {τ : Nat → BPoly} {E : Package}
    (hτ : ∀ r, E.sel.testBit r = true → τ r = BPoly.Xv r) (hdeg : ∀ v, (τ v).DegLE 1)
    {f : Gen} (hf : f ∈ E.gens) :
    ∃ f' ∈ (E.mapArgs τ).gens, BPoly.subst τ f.poly = f'.poly ∧ f'.charge ≤ f.charge := by
  obtain ⟨B, hB, hfB⟩ := List.mem_flatMap.mp hf
  obtain ⟨f', hf', h1, h2⟩ := Block.companion_mapArgs
    (fun r hr => hτ r ((subMask_iff_testBit _ _).mp (Package.selectors_sub_sel hB) r hr)) hdeg hfB
  exact ⟨f', List.mem_flatMap.mpr ⟨B.mapArgs τ, List.mem_map_of_mem hB, hf'⟩, h1, h2⟩

/-- Partial-matching restriction `ρ_{n}` setting `x_{n+1, n} ↦ 1`, killing row `n+1` and column `n`,
and fixing every variable of `¬PHP_n` and every fresh selector. -/
def rhoLast (var : Nat × Nat → Nat) (n : Nat) (v : Nat) : BPoly :=
  if v == var (n + 1, n) then BPoly.one
  else if ((List.range (n + 1)).any fun j => var (n + 1, j) == v) ||
          ((List.range (n + 2)).any fun i => var (i, n) == v) then BPoly.zero
  else BPoly.Xv v

theorem rhoLast_degLE (var : Nat × Nat → Nat) (n v : Nat) : (rhoLast var n v).DegLE 1 := by
  unfold rhoLast
  split
  · exact BPoly.degLE_one 1
  · split
    · exact BPoly.degLE_zero 1
    · exact BPoly.degLE_Xv v

theorem rhoLast_var {var : Nat × Nat → Nat} (hvar : ∀ a b, var a = var b → a = b) (n i j : Nat)
    (hi : i < n + 2) (hj : j < n + 1) :
    rhoLast var n (var (i, j)) =
      if i = n + 1 ∧ j = n then BPoly.one
      else if i = n + 1 ∨ j = n then BPoly.zero
      else BPoly.Xv (var (i, j)) := by
  unfold rhoLast
  by_cases h1 : i = n + 1 ∧ j = n
  · rcases h1 with ⟨rfl, rfl⟩
    rw [nat_beq_self]; simp only [and_self, ↓reduceIte]
  · have hne : var (i, j) ≠ var (n + 1, n) := fun h => by
      have := hvar _ _ h; cases this; exact h1 ⟨rfl, rfl⟩
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, h1]
    by_cases h2 : i = n + 1 ∨ j = n
    · have hany : (((List.range (n + 1)).any fun j' => var (n + 1, j') == var (i, j)) ||
                   ((List.range (n + 2)).any fun i' => var (i', n) == var (i, j))) = true := by
        rw [Bool.or_eq_true]
        rcases h2 with rfl | rfl
        · left; exact List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, nat_beq_self _⟩
        · right; exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, nat_beq_self _⟩
      simp [hany, h2]
    · have hany : (((List.range (n + 1)).any fun j' => var (n + 1, j') == var (i, j)) ||
                   ((List.range (n + 2)).any fun i' => var (i', n) == var (i, j))) = false := by
        cases hc : (((List.range (n + 1)).any fun j' => var (n + 1, j') == var (i, j)) ||
                    ((List.range (n + 2)).any fun i' => var (i', n) == var (i, j)))
        · rfl
        · exfalso
          rw [Bool.or_eq_true] at hc
          rcases hc with hl | hr
          · obtain ⟨j', _, heq⟩ := List.any_eq_true.mp hl
            have := hvar _ _ (beq_iff_eq.mp heq); cases this; exact h2 (Or.inl rfl)
          · obtain ⟨i', _, heq⟩ := List.any_eq_true.mp hr
            have := hvar _ _ (beq_iff_eq.mp heq); cases this; exact h2 (Or.inr rfl)
      simp [hany, h2]

theorem rhoLast_of_not_mem {var : Nat × Nat → Nat} (n v : Nat)
    (hv : (phpOldN var (n + 1)).testBit v = false) : rhoLast var n v = BPoly.Xv v := by
  have hnot : ∀ i < n + 2, ∀ j < n + 1, var (i, j) ≠ v := by
    intro i hi j hj heq
    have hm : (phpOldN var (n + 1)).testBit v = true :=
      (testBit_phpVars_iff var _ _ v).mpr ⟨i, List.mem_range.mpr hi, j, List.mem_range.mpr hj, heq⟩
    rw [hv] at hm; cases hm
  unfold rhoLast
  have h1 : (v == var (n + 1, n)) = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm (hnot (n + 1) (by omega) n (by omega)))
  have h2 : ((List.range (n + 1)).any fun j => var (n + 1, j) == v) = false := by
    cases hc : ((List.range (n + 1)).any fun j => var (n + 1, j) == v)
    · rfl
    · obtain ⟨j, hj, heq⟩ := List.any_eq_true.mp hc
      exact absurd (beq_iff_eq.mp heq) (hnot (n + 1) (by omega) j (List.mem_range.mp hj))
  have h3 : ((List.range (n + 2)).any fun i => var (i, n) == v) = false := by
    cases hc : ((List.range (n + 2)).any fun i => var (i, n) == v)
    · rfl
    · obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp hc
      exact absurd (beq_iff_eq.mp heq) (hnot i (List.mem_range.mp hi) n (by omega))
  simp [h1, h2, h3]

theorem rhoLast_php {var : Nat × Nat → Nat} (hvar : ∀ a b, var a = var b → a = b) (n : Nat)
    {f : Gen} (hf : f ∈ phpN var (n + 1)) :
    BPoly.subst (rhoLast var n) f.poly = BPoly.zero ∨
      ∃ f' ∈ phpN var n, BPoly.subst (rhoLast var n) f.poly = f'.poly ∧ f'.charge ≤ f.charge := by
  rcases mem_php.mp hf with ⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, i', hi', hlt, rfl⟩ | ⟨i, hi, j, hj, j', hj', hlt, rfl⟩
  · have hi' : i < n + 2 := List.mem_range.mp hi
    unfold pigeonGen
    rw [BPoly.subst_add, BPoly.subst_one, BPoly.subst_sumList, List.map_map]
    simp only [List.range_succ, List.map_append, BPoly.sumList_append, List.map_cons, List.map_nil,
        BPoly.sumList, BPoly.add_zero]
    dsimp only [Function.comp_def]
    rw [BPoly.subst_Xv, rhoLast_var hvar n i n hi' (by omega)]
    by_cases hin : i = n + 1
    · left
      subst hin
      simp only [and_self, ↓reduceIte]
      have hz : BPoly.sumList ((List.range n).map fun j => BPoly.subst (rhoLast var n) (BPoly.Xv (var (n + 1, j)))) = BPoly.zero := by
        have : ((List.range n).map fun j => BPoly.subst (rhoLast var n) (BPoly.Xv (var (n + 1, j)))) =
            (List.range n).map fun _ => BPoly.zero := by
          apply List.map_congr_left; intro j hj
          have hjn : j < n := List.mem_range.mp hj
          rw [BPoly.subst_Xv, rhoLast_var hvar n (n + 1) j (by omega) (by omega)]
          have hjne : j ≠ n := by omega
          simp [hjne]
        rw [this, BPoly.sumList_map_zero]
      rw [hz, BPoly.zero_add, BPoly.add_self]
    · right
      have hi_lt : i < n + 1 := by omega
      refine ⟨pigeonGen var (List.range n) i, mem_php.mpr (Or.inl ⟨i, List.mem_range.mpr hi_lt, rfl⟩), ?_, Nat.le_refl 1⟩
      simp only [hin, false_and, ↓reduceIte, or_true, BPoly.add_zero]
      unfold pigeonGen; dsimp only; congr 1; congr 1
      apply List.map_congr_left; intro j hj
      have hjn : j < n := List.mem_range.mp hj
      rw [BPoly.subst_Xv, rhoLast_var hvar n i j hi' (by omega)]
      have hc1 : ¬ (i = n + 1 ∧ j = n) := by omega
      have hc2 : ¬ (i = n + 1 ∨ j = n) := by omega
      simp [hc1, hc2]
  · have hi_lt := List.mem_range.mp hi
    have hi'_lt := List.mem_range.mp hi'
    have hj_lt := List.mem_range.mp hj
    unfold pairGen
    rw [BPoly.subst_mul, BPoly.subst_Xv, BPoly.subst_Xv,
        rhoLast_var hvar n i j hi_lt hj_lt, rhoLast_var hvar n i' j hi'_lt hj_lt]
    by_cases hkill : i = n + 1 ∨ i' = n + 1 ∨ j = n
    · left
      rcases hkill with hi_eq | hi'_eq | hj_eq
      · omega
      · have hi_ne : i ≠ n + 1 := by omega
        by_cases hjn : j = n
        · simp [hi'_eq, hjn, hi_ne, BPoly.zero_mul]
        · simp [hi'_eq, hjn, BPoly.mul_zero]
      · have hi_ne : i ≠ n + 1 := by omega
        simp [hj_eq, hi_ne, BPoly.zero_mul]
    · right
      have h1 : i < n + 1 := by omega
      have h2 : i' < n + 1 := by omega
      have h3 : j < n := by omega
      refine ⟨pairGen var (i, j) (i', j),
        mem_php.mpr (Or.inr (Or.inl ⟨j, List.mem_range.mpr h3, i, List.mem_range.mpr h1,
          i', List.mem_range.mpr h2, hlt, rfl⟩)), ?_, Nat.le_refl 2⟩
      have c1 : ¬ (i = n + 1 ∧ j = n) := by omega
      have c2 : ¬ (i = n + 1 ∨ j = n) := by omega
      have c3 : ¬ (i' = n + 1 ∧ j = n) := by omega
      have c4 : ¬ (i' = n + 1 ∨ j = n) := by omega
      simp [pairGen, c1, c2, c3, c4]
  · have hi_lt := List.mem_range.mp hi
    have hj_lt := List.mem_range.mp hj
    have hj'_lt := List.mem_range.mp hj'
    unfold pairGen
    rw [BPoly.subst_mul, BPoly.subst_Xv, BPoly.subst_Xv,
        rhoLast_var hvar n i j hi_lt hj_lt, rhoLast_var hvar n i j' hi_lt hj'_lt]
    by_cases hkill : i = n + 1 ∨ j = n ∨ j' = n
    · left
      rcases hkill with hi_eq | hj_eq | hj'_eq
      · have hj_ne : j ≠ n := by omega
        simp [hi_eq, hj_ne, BPoly.zero_mul]
      · omega
      · have hj_ne : j ≠ n := by omega
        by_cases hin : i = n + 1
        · simp [hj'_eq, hin, hj_ne, BPoly.zero_mul]
        · simp [hj'_eq, hin, BPoly.mul_zero]
    · right
      have h1 : i < n + 1 := by omega
      have h2 : j < n := by omega
      have h3 : j' < n := by omega
      refine ⟨pairGen var (i, j) (i, j'),
        mem_php.mpr (Or.inr (Or.inr ⟨i, List.mem_range.mpr h1, j, List.mem_range.mpr h2,
          j', List.mem_range.mpr h3, hlt, rfl⟩)), ?_, Nat.le_refl 2⟩
      have c1 : ¬ (i = n + 1 ∧ j = n) := by omega
      have c2 : ¬ (i = n + 1 ∨ j = n) := by omega
      have c3 : ¬ (i = n + 1 ∧ j' = n) := by omega
      have c4 : ¬ (i = n + 1 ∨ j' = n) := by omega
      simp [pairGen, c1, c2, c3, c4]

/-- Lemma G5 (Restriction Monotonicity, single step): an extended refutation of `¬PHP_{n+1}` at degree `D`
with fresh package `E` yields an extended refutation of `¬PHP_n` at degree `D` with `E.mapArgs (rhoLast var n)`. -/
theorem restrictionMonotonicity_step {var : Nat × Nat → Nat} (hvar : ∀ a b, var a = var b → a = b)
    {n D : Nat} {E : Package} (hdisj : disjMask (phpOldN var (n + 1)) E.sel = true)
    (hr : HasExtRefutation (phpOldN var (n + 1)) D (phpN var (n + 1)) E) :
    disjMask (phpOldN var n) (E.mapArgs (rhoLast var n)).sel = true ∧
    HasExtRefutation (phpOldN var n) D (phpN var n) (E.mapArgs (rhoLast var n)) := by
  have hsub_old : subMask (phpOldN var n) (phpOldN var (n + 1)) = true := by
    rw [subMask_iff_testBit]; intro v hv
    obtain ⟨i, hi, j, hj, rfl⟩ := (testBit_phpVars_iff var _ _ v).mp hv
    exact (testBit_phpVars_iff var _ _ _).mpr ⟨i, List.mem_range.mpr (by have := List.mem_range.mp hi; omega),
      j, List.mem_range.mpr (by have := List.mem_range.mp hj; omega), rfl⟩
  have hdisj' : disjMask (phpOldN var n) (E.mapArgs (rhoLast var n)).sel = true := by
    rw [Package.sel_mapArgs, disjMask_iff_testBit]; intro v hv
    exact (disjMask_iff_testBit _ _).mp hdisj v ((subMask_iff_testBit _ _).mp hsub_old v hv)
  refine ⟨hdisj', ?_, BPoly.varsIn_one _⟩
  have hsel_fix : ∀ r, E.sel.testBit r = true → rhoLast var n r = BPoly.Xv r := by
    intro r hrS
    apply rhoLast_of_not_mem n r
    cases hc : (phpOldN var (n + 1)).testBit r
    · rfl
    · have := (disjMask_iff_testBit _ _).mp hdisj r hc; rw [this] at hrS; cases hrS
  have hres := subst_W_le (τ := rhoLast var n) (U := phpOldN var (n + 1) ||| E.sel)
    (U' := phpOldN var n ||| (E.mapArgs (rhoLast var n)).sel) (S := 0) (D := D) (e := 1) (c := 0)
    (G := phpN var (n + 1) ++ E.gens) (G' := phpN var n ++ (E.mapArgs (rhoLast var n)).gens)
    (fun v hv => by
      simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, rhoLast_degLE var n v⟩
      rw [Nat.testBit_or, Bool.or_eq_true] at hv
      rcases hv with hvO | hvS
      · obtain ⟨i, hi, j, hj, rfl⟩ := (testBit_phpVars_iff var _ _ v).mp hvO
        have hi' := List.mem_range.mp hi
        have hj' := List.mem_range.mp hj
        rw [rhoLast_var hvar n i j hi' hj']
        split
        · exact BPoly.varsIn_one _
        · split
          · exact BPoly.varsIn_zero _
          · rename_i h1 h2
            have hi_lt : i < n + 1 := by omega
            have hj_lt : j < n := by omega
            exact BPoly.varsIn_Xv (by
              rw [Nat.testBit_or, phpOldN, (testBit_phpVars_iff var _ _ _).mpr ⟨i, List.mem_range.mpr hi_lt, j, List.mem_range.mpr hj_lt, rfl⟩]; rfl)
      · rw [hsel_fix v hvS]
        exact BPoly.varsIn_Xv (by rw [Package.sel_mapArgs, Nat.testBit_or, hvS, Bool.or_true]))
    (fun f hf => by
      rcases List.mem_append.mp hf with hfP | hfE
      · rcases rhoLast_php hvar n hfP with hz | ⟨f', hf', hpoly, hch⟩
        · exact Or.inl hz
        · exact Or.inr ⟨Nat.zero_le _, f', List.mem_append_left _ hf', hpoly, hch⟩
      · obtain ⟨f', hf', hpoly, hch⟩ := Package.companion_mapArgs hsel_fix (rhoLast_degLE var n) hfE
        exact Or.inr ⟨Nat.zero_le _, f', List.mem_append_right _ hf', hpoly, hch⟩)
    hr.1
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, BPoly.subst_one] at hres
  exact hres

/-- Lemma G5 Gateway (`m ≤ n`): if no fresh package refutes `¬PHP_m` at degree `D`,
then no fresh package refutes `¬PHP_n` at degree `D` for any `n ≥ m`. -/
theorem php_gateway {var : Nat × Nat → Nat} (hvar : ∀ a b, var a = var b → a = b)
    {m n D : Nat} (hmn : m ≤ n)
    (hno : ¬ ∃ E, disjMask (phpOldN var m) E.sel = true ∧ HasExtRefutation (phpOldN var m) D (phpN var m) E) :
    ¬ ∃ E, disjMask (phpOldN var n) E.sel = true ∧ HasExtRefutation (phpOldN var n) D (phpN var n) E := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact hno
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact hno
    · rintro ⟨E, hdisj, hr⟩
      have ⟨hdisj', hr'⟩ := restrictionMonotonicity_step hvar hdisj hr
      exact ih (by omega) ⟨E.mapArgs (rhoLast var k), hdisj', hr'⟩

/-! ### Proposition G6 (Parity Obstruction for Symmetric Base Designs of `¬PHP_n`) -/

def IsHoleSymmetric (var : Nat × Nat → Nat) (n : Nat) (ℓ : LinFun) : Prop :=
  (∀ i j, i < n + 1 → j < n → ℓ.eval (BPoly.Xv (var (i, j))) = ℓ.eval (BPoly.Xv (var (i, 0)))) ∧
  (∀ j, 1 ≤ j → j < n →
    ℓ.eval (BPoly.mul (BPoly.Xv (var (0, 0))) (BPoly.Xv (var (1, j)))) =
    ℓ.eval (BPoly.mul (BPoly.Xv (var (0, 0))) (BPoly.Xv (var (1, 1)))))

theorem xorList_const_range (k : Nat) (b : Bool) :
    xorList ((List.range k).map fun _ => b) = if k % 2 = 1 then b else false := by
  induction k with
  | zero => simp [xorList]
  | succ r ih =>
    simp only [List.range_succ, List.map_append, xorList_append, ih, List.map_cons, List.map_nil, xorList, Bool.xor_false]
    have hm : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hm with h0 | h1
    · have h1' : (r + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have h0' : (r + 1) % 2 = 0 := by omega
      simp [h1, h0']

theorem no_holeSymmetric_design {var : Nat × Nat → Nat} {n D : Nat} {ℓ : LinFun}
    (hD : 1 ≤ D) (hℓ : IsBaseDesign (phpOldN var n) ℓ D (phpN var n))
    (hs : IsHoleSymmetric var n ℓ) : D = 1 ∧ n % 2 = 1 := by
  have hrow0 : ℓ.eval (BPoly.mul (BPoly.X 0) (pigeonGen var (List.range n) 0).poly) = false :=
    hℓ.2 _ (W.row _ (mem_php.mpr (Or.inl ⟨0, List.mem_range.mpr (by omega), rfl⟩)) 0 (subMask_zero _)
      (by simp [pigeonGen, monoDeg_zero]; omega))
  rw [← BPoly.one, BPoly.one_mul] at hrow0
  unfold pigeonGen at hrow0
  dsimp only at hrow0
  rw [LinFun.eval_add, hℓ.1, LinFun.eval_sumList, List.map_map] at hrow0
  have hmap0 : ((List.range n).map (ℓ.eval ∘ fun j => BPoly.Xv (var (0, j)))) =
      (List.range n).map fun _ => ℓ.eval (BPoly.Xv (var (0, 0))) := by
    apply List.map_congr_left; intro j hj
    exact hs.1 0 j (by omega) (List.mem_range.mp hj)
  rw [hmap0, xorList_const_range] at hrow0
  have hodd : n % 2 = 1 := by
    cases hm : n % 2 with
    | zero => simp [hm] at hrow0
    | succ r =>
      have : n % 2 < 2 := Nat.mod_lt n (by decide)
      omega
  have hc1 : ℓ.eval (BPoly.Xv (var (0, 0))) = true := by
    simp only [hodd, ↓reduceIte] at hrow0
    cases hv : ℓ.eval (BPoly.Xv (var (0, 0)))
    · rw [hv] at hrow0; cases hrow0
    · rfl
  refine ⟨?_, hodd⟩
  by_cases hD1 : D = 1
  · exact hD1
  · exfalso
    have hD2 : 2 ≤ D := by omega
    have hn1 : 1 ≤ n := by omega
    have hrow1 : ℓ.eval (BPoly.mul (BPoly.Xv (var (0, 0))) (pigeonGen var (List.range n) 1).poly) = false := by
      have hv00 : subMask (1 <<< var (0, 0)) (phpOldN var n) = true := by
        rw [subMask_iff_testBit]; intro i hi
        rw [← testBit_one_shiftLeft_eq_true hi]
        exact (testBit_phpVars_iff var _ _ _).mpr ⟨0, List.mem_range.mpr (by omega), 0, List.mem_range.mpr (by omega), rfl⟩
      exact hℓ.2 _ (W.row _ (mem_php.mpr (Or.inl ⟨1, List.mem_range.mpr (by omega), rfl⟩))
        (1 <<< var (0, 0)) hv00 (by simp [pigeonGen, monoDeg_bit_shift]; omega))
    unfold pigeonGen at hrow1; dsimp only at hrow1
    rw [BPoly.mul_add, BPoly.mul_one, BPoly.mul_sumList, LinFun.eval_add, hc1, LinFun.eval_sumList, List.map_map, List.map_map] at hrow1
    have hcol : ℓ.eval (BPoly.mul (BPoly.Xv (var (0, 0))) (BPoly.Xv (var (1, 0)))) = false := by
      have h := hℓ.2 _ (W.row (pairGen var (0, 0) (1, 0))
        (mem_php.mpr (Or.inr (Or.inl ⟨0, List.mem_range.mpr (by omega), 0, List.mem_range.mpr (by omega),
          1, List.mem_range.mpr (by omega), by omega, rfl⟩)))
        0 (subMask_zero _) (by simp [pairGen, monoDeg_zero]; omega))
      rw [← BPoly.one, BPoly.one_mul] at h; exact h
    have hr_split : List.range n = 0 :: (List.range (n - 1)).map (· + 1) := by
      cases n with
      | zero => omega
      | succ k =>
        have : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := List.range_succ_eq_map (n := k)
        simpa using this
    rw [hr_split, List.map_cons, xorList] at hrow1
    dsimp only [Function.comp_def] at hrow1
    rw [hcol, Bool.false_xor, List.map_map] at hrow1
    have hmap1 : ((List.range (n - 1)).map fun x => ℓ.eval (BPoly.mul (BPoly.Xv (var (0, 0))) (BPoly.Xv (var (1, x + 1))))) =
        (List.range (n - 1)).map fun _ => ℓ.eval (BPoly.mul (BPoly.Xv (var (0, 0))) (BPoly.Xv (var (1, 1)))) := by
      apply List.map_congr_left; intro j hj
      have hjl : j + 1 < n := by have := List.mem_range.mp hj; omega
      exact hs.2 (j + 1) (by omega) hjl
    change xor true (xorList ((List.range (n - 1)).map fun x =>
      ℓ.eval (BPoly.mul (BPoly.Xv (var (0, 0))) (BPoly.Xv (var (1, x + 1)))))) = false at hrow1
    rw [hmap1, xorList_const_range] at hrow1
    have hev : (n - 1) % 2 = 0 := by omega
    simp [hev] at hrow1

def lowFun (k : Nat) : LinFun := ⟨fun m => decide (monoDeg m ≤ k)⟩

theorem parityObstruction {var : Nat × Nat → Nat} (hvar : ∀ a b, var a = var b → a = b) (n D : Nat) :
    (∃ ℓ, IsBaseDesign (phpOldN var n) ℓ D (phpN var n) ∧ IsHoleSymmetric var n ℓ) ↔
      (D = 0 ∨ (D = 1 ∧ n % 2 = 1)) := by
  constructor
  · rintro ⟨ℓ, hℓ, hs⟩
    cases D with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (no_holeSymmetric_design (by omega) hℓ hs)
  · intro hD
    refine ⟨lowFun D, ⟨by simp [lowFun, LinFun.eval_one, monoDeg_zero], ?_⟩, ?_⟩
    · intro p hp
      induction hp with
      | zero => rfl
      | add _ _ ih1 ih2 => rw [LinFun.eval_add, ih1, ih2]; rfl
      | row f hf m _ hd =>
        rcases mem_php.mp hf with ⟨i, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · simp only [pigeonGen] at hd
          rcases hD with rfl | ⟨rfl, hodd⟩
          · omega
          · have hm0 : m = 0 := by
              cases hm' : m with
              | zero => rfl
              | succ r =>
                have hpos := monoDeg_pos_of_ne_zero (Nat.succ_ne_zero r)
                rw [hm'] at hd
                have hle : monoDeg (r + 1) ≤ 0 := by omega
                exact absurd (Nat.lt_of_lt_of_le hpos hle) (Nat.lt_irrefl 0)
            subst hm0
            rw [← BPoly.one, BPoly.one_mul]
            unfold pigeonGen; dsimp only
            rw [LinFun.eval_add, LinFun.eval_one, LinFun.eval_sumList, List.map_map]
            have h0 : (lowFun 1).f 0 = true := by simp [lowFun, monoDeg_zero]
            have hmap : ((List.range n).map ((lowFun 1).eval ∘ fun j => BPoly.Xv (var (i, j)))) =
                (List.range n).map fun _ => true := by
              apply List.map_congr_left; intro j _
              dsimp only [Function.comp_def]
              rw [BPoly.Xv, LinFun.eval_X]
              simp [lowFun, monoDeg_bit_shift]
            rw [h0, hmap, xorList_const_range]; simp only [hodd, ↓reduceIte]; rfl
        · simp only [pairGen] at hd; rcases hD with rfl | ⟨rfl, _⟩ <;> omega
        · simp only [pairGen] at hd; rcases hD with rfl | ⟨rfl, _⟩ <;> omega
    · refine ⟨fun i j _ _ => ?_, fun j hj _ => ?_⟩
      · simp [lowFun, BPoly.Xv, LinFun.eval_X, monoDeg_bit_shift]
      · have hne1 : var (0, 0) ≠ var (1, j) := fun h => by have := hvar _ _ h; cases this
        have hne2 : var (0, 0) ≠ var (1, 1) := fun h => by have := hvar _ _ h; cases this
        have hdisj : ∀ a b, a ≠ b → monoDeg ((1 <<< a) ||| (1 <<< b)) = 2 := fun a b hab => by
          have hd0 : (1 <<< a) &&& (1 <<< b) = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, testBit_one_shiftLeft, testBit_one_shiftLeft, Nat.zero_testBit]
            by_cases hka : a = k
            · subst hka; simp [Ne.symm hab]
            · simp [hka]
          rw [monoDeg_lor_of_disj hd0, monoDeg_bit_shift, monoDeg_bit_shift]
        simp only [BPoly.Xv, BPoly.mul_X_X, LinFun.eval_X, lowFun, hdisj _ _ hne1, hdisj _ _ hne2]

/-- Target 7: Functional `¬PHP_n` — Corollary G1-PHP (`n ≥ 18` for `e=2`, `n ≥ 26` for `e=3`),
Lemma G5 Restriction Monotonicity & `m ≤ n` Gateway, and Proposition G6 Parity Obstruction. -/
theorem php_restriction_monotonicity_gateway_and_parity_obstruction :
    (∀ (var : Nat × Nat → Nat) n D e E σ, 1 ≤ e →
      (∀ D', R (phpOldN var n) D' (phpN var n) BPoly.one → n / 2 + 1 ≤ D') →
      disjMask (phpOldN var n) E.sel = true → IsCompletion (phpOldN var n) e E σ →
      HasExtRefutation (phpOldN var n) D (phpN var n) E → (n / 2 + (e - 1)) / e + 1 ≤ D) ∧
    (∀ n, (6 ≤ (n / 2 + (2 - 1)) / 2 + 1 ↔ 18 ≤ n) ∧ (6 ≤ (n / 2 + (3 - 1)) / 3 + 1 ↔ 26 ≤ n)) ∧
    (∀ (var : Nat × Nat → Nat), (∀ a b, var a = var b → a = b) → ∀ m n D, m ≤ n →
      (¬ ∃ E, disjMask (phpOldN var m) E.sel = true ∧ HasExtRefutation (phpOldN var m) D (phpN var m) E) →
      ¬ ∃ E, disjMask (phpOldN var n) E.sel = true ∧ HasExtRefutation (phpOldN var n) D (phpN var n) E) ∧
    (∀ (var : Nat × Nat → Nat), (∀ a b, var a = var b → a = b) → ∀ n D,
      (∃ ℓ, IsBaseDesign (phpOldN var n) ℓ D (phpN var n) ∧ IsHoleSymmetric var n ℓ) ↔
        (D = 0 ∨ (D = 1 ∧ n % 2 = 1))) :=
  ⟨fun _ _ _ _ _ _ he hNS hdo hσ h => completionFloor_php he hNS hdo hσ h,
   fun n => ⟨floor_e2_passes_five n, floor_e3_passes_five n⟩,
   fun _ hvar _ _ _ hmn hno => php_gateway hvar hmn hno,
   fun _ hvar n D => parityObstruction hvar n D⟩

/-! ## Section 8: `TableDesigns` — Gadget Sections, Stifling Lemmas, Channel Soundness & Retraction -/

def tdIdx (s a b : Bool) : Bool := if s then b else a
def tdMaj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def tdIp (a b c d : Bool) : Bool := xor (a && c) (b && d)

theorem td_index_section (x : Bool) : tdIdx false x false = x := by cases x <;> rfl
theorem td_majority_section (x : Bool) : tdMaj false true x = x := by cases x <;> rfl
theorem td_inner_section (x : Bool) : tdIp x false true false = x := by cases x <;> rfl

theorem td_index_stifle_selector :
    (∀ s : Bool, tdIdx s false false = false) ∧ (∀ s : Bool, tdIdx s true true = true) := by decide
theorem td_index_stifle_data_left :
    (∀ a : Bool, tdIdx true a false = false) ∧ (∀ a : Bool, tdIdx true a true = true) := by decide
theorem td_index_stifle_data_right :
    (∀ b : Bool, tdIdx false false b = false) ∧ (∀ b : Bool, tdIdx false true b = true) := by decide
theorem td_majority_stifle_first :
    (∀ a : Bool, tdMaj a false false = false) ∧ (∀ a : Bool, tdMaj a true true = true) := by decide

def tdChannel {I B : Type} (F : (I → Bool) → Prop) (g : B → Bool) (a : I → B) : Prop :=
  F (fun i => g (a i))

theorem td_section_retraction {I B : Type} (F : (I → Bool) → Prop)
    (g : B → Bool) (s : Bool → B) (hs : ∀ x, g (s x) = x) (a : I → Bool) :
    tdChannel F g (fun i => s (a i)) ↔ F a := by
  have h : (fun i => g (s (a i))) = a := funext fun i => hs (a i)
  unfold tdChannel; rw [h]

theorem td_channel_sound {I B : Type} (F : (I → Bool) → Prop) (g : B → Bool)
    (a : I → B) (h : tdChannel F g a) : F (fun i => g (a i)) := h

/-- Target 8: `TableDesigns` — gadget sections (`idx`, `maj`, `ip`), all four stifling laws,
channel soundness, and section retraction. -/
theorem table_designs_sections_stifling_and_retraction :
    (∀ x : Bool, tdIdx false x false = x ∧ tdMaj false true x = x ∧ tdIp x false true false = x) ∧
    ((∀ s : Bool, tdIdx s false false = false) ∧ (∀ s : Bool, tdIdx s true true = true)) ∧
    ((∀ a : Bool, tdIdx true a false = false) ∧ (∀ a : Bool, tdIdx true a true = true)) ∧
    ((∀ b : Bool, tdIdx false false b = false) ∧ (∀ b : Bool, tdIdx false true b = true)) ∧
    ((∀ a : Bool, tdMaj a false false = false) ∧ (∀ a : Bool, tdMaj a true true = true)) ∧
    (∀ (I B : Type) (F : (I → Bool) → Prop) (g : B → Bool) (s : Bool → B),
      (∀ x, g (s x) = x) → ∀ a : I → Bool, tdChannel F g (fun i => s (a i)) ↔ F a) :=
  ⟨fun x => ⟨td_index_section x, td_majority_section x, td_inner_section x⟩,
   td_index_stifle_selector, td_index_stifle_data_left, td_index_stifle_data_right,
   td_majority_stifle_first, fun _ _ F g s hs a => td_section_retraction F g s hs a⟩

/-! ## Section 9: `Pvnp` Exact Pair-Survival Counting Bounds over `F_2` and `F_p` -/

/-- Exact cleared-denominator fiber identity: if `f : F_p^n → F_p^m` has kernel size `K` and rank `R`
(`K * p^R = p^n`), then the number of orthogonal pairs `(u, v)` (`⟨f u, v⟩ = 0`) is
`N = K * p^m + (p^n - K) * p^(m-1)`, satisfying `N * p^(R+1) = p^(n+m) * (p^R + p - 1)`,
i.e., `N / p^(n+m) = 1/p + (1 - 1/p)/p^R`. -/
theorem pair_count_exact_identity {p n m R K : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hker : K * p ^ R = p ^ n) :
    (K * p ^ m + (p ^ n - K) * p ^ (m - 1)) * p ^ (R + 1) =
      p ^ (n + m) * (p ^ R + p - 1) := by
  have hm_pow : p ^ m = p ^ (m - 1) * p := by
    cases m with
    | zero => omega
    | succ m' => rw [Nat.add_sub_cancel, Nat.pow_succ]
  have hnm : p ^ (n + m) = p ^ n * p ^ m := Nat.pow_add p n m
  have hR1 : p ^ (R + 1) = p ^ R * p := Nat.pow_succ p R
  have hsub : (p ^ n - K) * p ^ R = p ^ n * p ^ R - p ^ n := by
    rw [Nat.sub_mul, hker]
  have h1 : (K * p ^ m + (p ^ n - K) * p ^ (m - 1)) * p ^ (R + 1) =
      K * p ^ R * (p ^ m * p) + (p ^ n - K) * p ^ R * (p ^ (m - 1) * p) := by
    rw [hR1, Nat.add_mul]
    congr 1
    · calc K * p ^ m * (p ^ R * p)
          = K * (p ^ m * (p ^ R * p)) := Nat.mul_assoc ..
        _ = K * (p ^ R * (p ^ m * p)) := by rw [← Nat.mul_assoc (p ^ m), Nat.mul_comm (p ^ m) (p ^ R), Nat.mul_assoc]
        _ = K * p ^ R * (p ^ m * p) := (Nat.mul_assoc ..).symm
    · calc (p ^ n - K) * p ^ (m - 1) * (p ^ R * p)
          = (p ^ n - K) * (p ^ (m - 1) * (p ^ R * p)) := Nat.mul_assoc ..
        _ = (p ^ n - K) * (p ^ R * (p ^ (m - 1) * p)) := by rw [← Nat.mul_assoc (p ^ (m - 1)), Nat.mul_comm (p ^ (m - 1)) (p ^ R), Nat.mul_assoc]
        _ = (p ^ n - K) * p ^ R * (p ^ (m - 1) * p) := (Nat.mul_assoc ..).symm
  rw [h1, hker, hsub, ← hm_pow, hnm]
  have hA : p ^ n * (p ^ m * p) = (p ^ n * p ^ m) * p := (Nat.mul_assoc _ _ _).symm
  have hB : (p ^ n * p ^ R - p ^ n) * p ^ m = (p ^ n * p ^ m) * p ^ R - (p ^ n * p ^ m) := by
    rw [Nat.sub_mul, Nat.mul_assoc (p ^ n) (p ^ R) (p ^ m), Nat.mul_comm (p ^ R) (p ^ m),
        ← Nat.mul_assoc (p ^ n) (p ^ m) (p ^ R)]
  rw [hA, hB]
  let A := p ^ n * p ^ m
  have hleA : A ≤ A * p ^ R := Nat.le_mul_of_pos_right A (Nat.pow_pos (by omega))
  have hle1 : 1 ≤ p ^ R + p := by
    have : 1 ≤ p ^ R := Nat.one_le_pow R p (by omega); omega
  change A * p + (A * p ^ R - A) = A * (p ^ R + p - 1)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_add]
  omega

/-- Over `F_2`, rank `R ≥ 2` forces orthogonal pair survival `≤ 5/8` (`8 * N ≤ 5 * 2^(n+m)`). -/
theorem f2_pair_survival_bound {n m R K : Nat} (hm : 1 ≤ m) (hR : 2 ≤ R)
    (hker : K * 2 ^ R = 2 ^ n) :
    8 * (K * 2 ^ m + (2 ^ n - K) * 2 ^ (m - 1)) ≤ 5 * 2 ^ (n + m) := by
  have hid := pair_count_exact_identity (p := 2) (n := n) (m := m) (R := R) (K := K) (by decide) hm hker
  have hpow4 : 4 ≤ 2 ^ R := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) hR
  have hmul : 8 * ((K * 2 ^ m + (2 ^ n - K) * 2 ^ (m - 1)) * 2 ^ (R + 1)) ≤
              (5 * 2 ^ (n + m)) * 2 ^ (R + 1) := by
    rw [hid]
    have hR1 : 2 ^ (R + 1) = 2 * 2 ^ R := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hR1]
    have h8 : 8 * (2 ^ (n + m) * (2 ^ R + 2 - 1)) = 2 ^ (n + m) * (8 * (2 ^ R + 1)) := by
      have : 2 ^ R + 2 - 1 = 2 ^ R + 1 := by omega
      rw [this, ← Nat.mul_assoc, Nat.mul_comm 8 (2 ^ (n + m)), Nat.mul_assoc]
    have h5 : 5 * 2 ^ (n + m) * (2 * 2 ^ R) = 2 ^ (n + m) * (10 * 2 ^ R) := by
      rw [Nat.mul_comm 5 (2 ^ (n + m)), Nat.mul_assoc, ← Nat.mul_assoc 5 2 (2 ^ R)]
    rw [h8, h5]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpos : 0 < 2 ^ (R + 1) := Nat.pow_pos (by decide)
  rw [← Nat.mul_assoc] at hmul
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Over `F_p` (`p ≥ 2`), rank `R ≥ 1` forces orthogonal pair survival `≤ (2p - 1)/p^2`
(`p^2 * N ≤ (2p - 1) * p^(n+m)`). -/
theorem prime_pair_survival_bound {p n m R K : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) (hR : 1 ≤ R)
    (hker : K * p ^ R = p ^ n) :
    p * p * (K * p ^ m + (p ^ n - K) * p ^ (m - 1)) ≤ (2 * p - 1) * p ^ (n + m) := by
  have hid := pair_count_exact_identity hp hm hker
  have hpowp : p ≤ p ^ R := by
    calc p = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ R := Nat.pow_le_pow_right (by omega) hR
  have hmul : (p * p * (K * p ^ m + (p ^ n - K) * p ^ (m - 1))) * p ^ (R + 1) ≤
              ((2 * p - 1) * p ^ (n + m)) * p ^ (R + 1) := by
    rw [Nat.mul_assoc (p * p), hid, Nat.pow_succ]
    have hL : p * p * (p ^ (n + m) * (p ^ R + p - 1)) = p ^ (n + m) * (p * (p * (p ^ R + p - 1))) := by
      rw [← Nat.mul_assoc (p * p), Nat.mul_comm (p * p) (p ^ (n + m)), Nat.mul_assoc, Nat.mul_assoc]
    have hR' : (2 * p - 1) * p ^ (n + m) * (p ^ R * p) = p ^ (n + m) * (p * ((2 * p - 1) * p ^ R)) := by
      rw [Nat.mul_comm (2 * p - 1) (p ^ (n + m)), Nat.mul_assoc,
          Nat.mul_comm (p ^ R) p, ← Nat.mul_assoc (2 * p - 1) p (p ^ R),
          Nat.mul_comm (2 * p - 1) p, Nat.mul_assoc p (2 * p - 1) (p ^ R)]
    rw [hL, hR']
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    have h1 : p * (p ^ R + p - 1) = p * p ^ R + p * (p - 1) := by
      have : p ^ R + p - 1 = p ^ R + (p - 1) := by omega
      rw [this, Nat.mul_add]
    have h2 : (2 * p - 1) * p ^ R = p * p ^ R + (p - 1) * p ^ R := by
      have : 2 * p - 1 = p + (p - 1) := by omega
      rw [this, Nat.add_mul]
    rw [h1, h2]
    apply Nat.add_le_add_left
    rw [Nat.mul_comm p (p - 1)]
    exact Nat.mul_le_mul_left (p - 1) hpowp
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))

def vecDigits (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => (x % p) :: vecDigits p k (x / p)

def dotMod (p : Nat) (a b : List Nat) : Nat :=
  ((a.zip b).foldr (fun xy acc => acc + xy.1 * xy.2) 0) % p

def matVecMod (p : Nat) (M : List (List Nat)) (u : List Nat) : List Nat :=
  M.map fun row => dotMod p row u

def countOrthPairs (p n m : Nat) (M : List (List Nat)) : Nat :=
  ((List.range (p ^ n)).map fun ui =>
    let fu := matVecMod p M (vecDigits p n ui)
    ((List.range (p ^ m)).filter fun vi => dotMod p fu (vecDigits p m vi) == 0).length).foldr (· + ·) 0

theorem concrete_pair_survival_witnesses :
    countOrthPairs 2 3 3 [[1, 0, 0], [0, 1, 0], [0, 0, 0]] = 40 ∧
    countOrthPairs 3 2 2 [[1, 0], [0, 0]] = 45 ∧
    countOrthPairs 3 2 2 [[1, 0], [0, 1]] = 33 := by
  decide

/-- Target 9: `Pvnp` exact pair-survival fiber identity, `≤ 5/8` bound over `F_2` (`R ≥ 2`),
`≤ (2p - 1)/p^2` bound over `F_p` (`p ≥ 2, R ≥ 1`), and concrete matrix orthogonal-pair checks. -/
theorem pair_survival_exact_counting_bounds :
    (∀ p n m R K, 2 ≤ p → 1 ≤ m → K * p ^ R = p ^ n →
      (K * p ^ m + (p ^ n - K) * p ^ (m - 1)) * p ^ (R + 1) = p ^ (n + m) * (p ^ R + p - 1)) ∧
    (∀ n m R K, 1 ≤ m → 2 ≤ R → K * 2 ^ R = 2 ^ n →
      8 * (K * 2 ^ m + (2 ^ n - K) * 2 ^ (m - 1)) ≤ 5 * 2 ^ (n + m)) ∧
    (∀ p n m R K, 2 ≤ p → 1 ≤ m → 1 ≤ R → K * p ^ R = p ^ n →
      p * p * (K * p ^ m + (p ^ n - K) * p ^ (m - 1)) ≤ (2 * p - 1) * p ^ (n + m)) ∧
    (countOrthPairs 2 3 3 [[1, 0, 0], [0, 1, 0], [0, 0, 0]] = 40 ∧
     countOrthPairs 3 2 2 [[1, 0], [0, 0]] = 45 ∧
     countOrthPairs 3 2 2 [[1, 0], [0, 1]] = 33) :=
  ⟨fun _ _ _ _ _ hp hm hker => pair_count_exact_identity hp hm hker,
   fun _ _ _ _ hm hR hker => f2_pair_survival_bound hm hR hker,
   fun _ _ _ _ _ hp hm hR hker => prime_pair_survival_bound hp hm hR hker,
   concrete_pair_survival_witnesses⟩

/-! ## Section 10: Sound Kernel-Checked Witness Certificates (`SmallData`, `H_4`, `H_5`) -/

structure MaskSet where
  bits : Nat

namespace MaskSet

def mem (S : MaskSet) (x : Nat) : Bool := S.bits.testBit x

def toLinFun (S : MaskSet) : LinFun := ⟨S.mem⟩

end MaskSet

def dedupNat : List Nat → List Nat
  | [] => []
  | a :: rest =>
    let d := dedupNat rest
    if d.contains a then d else a :: d

theorem mem_dedupNat (l : List Nat) (x : Nat) : x ∈ dedupNat l ↔ x ∈ l := by
  induction l generalizing x with
  | nil => simp [dedupNat]
  | cons a rest ih =>
    simp only [dedupNat]
    cases hc : (dedupNat rest).contains a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
    · simp only [↓reduceIte, List.mem_cons, ih]
      have ha : a ∈ rest := (ih a).mp ((contains_eq_true_iff _ _).mp hc)
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h); exact ha; exact h

theorem nodup_dedupNat (l : List Nat) : (dedupNat l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [dedupNat]
    cases hc : (dedupNat rest).contains a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      have := (contains_eq_true_iff _ _).mpr hm
      rw [this] at hc; cases hc
    · simp only [↓reduceIte]; exact ih

theorem LinFun.eval_mul_X (ℓ : LinFun) (μ : Nat) (p : BPoly) :
    ℓ.eval (BPoly.mul (BPoly.X μ) p) = xorList (p.terms.map fun c => ℓ.f (μ ||| c)) := by
  rw [← BPoly.mulMonoFast_eq, BPoly.mulMonoFast, BPoly.sumLog_eq, LinFun.eval_sumList, List.map_map]
  congr 1; apply List.map_congr_left; intro c _
  exact LinFun.eval_X ℓ (μ ||| c)

def allSubmasksAux : List Nat → Nat → Nat → (Nat → Bool) → Bool
  | [], _, acc, f => f acc
  | _ :: _, 0, acc, f => f acc
  | b :: bs, k + 1, acc, f =>
    allSubmasksAux bs (k + 1) acc f && allSubmasksAux bs k (acc ||| (1 <<< b)) f

theorem allSubmasksAux_sound :
    ∀ (bits : List Nat), bits.Nodup → ∀ (k acc : Nat) (f : Nat → Bool),
      allSubmasksAux bits k acc f = true →
      ∀ m, subMask m (listMask bits) = true → monoDeg m ≤ k → f (acc ||| m) = true
  | [], _, _, acc, f, h, m, hsub, _ => by
    have hm0 : m = 0 := by
      rw [listMask_nil, BPoly.subMask_zero_eq_beq] at hsub; exact beq_iff_eq.mp hsub
    subst hm0; simpa [allSubmasksAux] using h
  | b :: bs, _, 0, acc, f, h, m, _, hdeg => by
    have hm0 : m = 0 := by
      cases hm' : m with
      | zero => rfl
      | succ r =>
        have hpos := monoDeg_pos_of_ne_zero (Nat.succ_ne_zero r)
        rw [hm'] at hdeg
        exact absurd (Nat.lt_of_lt_of_le hpos hdeg) (Nat.lt_irrefl 0)
    subst hm0; simpa [allSubmasksAux] using h
  | b :: bs, hnd, k + 1, acc, f, h, m, hsub, hdeg => by
    have hb_not : b ∉ bs := (List.nodup_cons.mp hnd).1
    have hbs_nd : bs.Nodup := (List.nodup_cons.mp hnd).2
    rw [allSubmasksAux, Bool.and_eq_true] at h
    cases hmb : m.testBit b
    · apply allSubmasksAux_sound bs hbs_nd (k + 1) acc f h.1 m ?_ hdeg
      rw [subMask_iff_testBit]; intro i hi
      have h1 := (subMask_iff_testBit _ _).mp hsub i hi
      rw [listMask_cons, Nat.testBit_or, testBit_one_shiftLeft] at h1
      by_cases hbi : b = i
      · subst hbi; rw [hmb] at hi; cases hi
      · simp only [decide_eq_false hbi, Bool.or_false] at h1; exact h1
    · let m' := maskDiff m (1 <<< b)
      have hsplit : m' ||| (1 <<< b) = m := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [m', maskDiff, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_one_shiftLeft]
        by_cases hbi : b = i
        · subst hbi; simp [hmb]
        · simp [hbi]
      have hdisj : m' &&& (1 <<< b) = 0 := by
        rw [Nat.and_comm]
        have := land_disj_maskDiff m (1 <<< b)
        have hland : m &&& (1 <<< b) = 1 <<< b := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, testBit_one_shiftLeft]
          by_cases hbi : b = i
          · subst hbi; simp [hmb]
          · simp [hbi]
        rwa [hland] at this
      have hdeg' : monoDeg m' ≤ k := by
        have h1 := monoDeg_lor_of_disj hdisj
        rw [hsplit, monoDeg_bit_shift] at h1; omega
      have hsub' : subMask m' (listMask bs) = true := by
        rw [subMask_iff_testBit]; intro i hi
        simp only [m', maskDiff, Nat.testBit_xor, Nat.testBit_and, testBit_one_shiftLeft] at hi
        by_cases hbi : b = i
        · subst hbi; simp at hi
        · simp only [decide_eq_false hbi, Bool.and_false, Bool.xor_false] at hi
          have h1 := (subMask_iff_testBit _ _).mp hsub i hi
          rw [listMask_cons, Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false hbi, Bool.or_false] at h1
          exact h1
      have hres := allSubmasksAux_sound bs hbs_nd k (acc ||| (1 <<< b)) f h.2 m' hsub' hdeg'
      have hor : (acc ||| (1 <<< b)) ||| m' = acc ||| m := by
        rw [Nat.or_assoc, Nat.or_comm (1 <<< b) m', hsplit]
      rwa [hor] at hres

theorem allSubmasks_sound {bits : List Nat} (hnd : bits.Nodup) {k : Nat} {f : Nat → Bool}
    (h : allSubmasksAux bits k 0 f = true) :
    ∀ m, subMask m (listMask bits) = true → monoDeg m ≤ k → f m = true := by
  intro m hm hd
  have h1 := allSubmasksAux_sound bits hnd k 0 f h m hm hd
  simpa [Nat.zero_or] using h1

theorem listMask_range (n : Nat) : listMask (List.range n) = (1 <<< n) - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.shiftLeft_eq, Nat.one_mul, my_testBit_two_pow_sub_one]
  cases h : (listMask (List.range n)).testBit i
  · symm; rw [decide_eq_false_iff_not]; intro hin
    have ht := (testBit_listMask_iff (List.range n) i).mpr (List.mem_range.mpr hin)
    rw [ht] at h; cases h
  · symm; rw [decide_eq_true_eq]
    exact List.mem_range.mp ((testBit_listMask_iff (List.range n) i).mp h)

def checkBaseGenSet (nold D : Nat) (g : Gen) (S : MaskSet) : Bool :=
  if g.charge ≤ D then
    allSubmasksAux (List.range nold) (D - g.charge) 0 fun μ =>
      !(xorList (g.poly.terms.map fun c => S.mem (μ ||| c)))
  else true

def checkBaseDesignSet (nold D : Nat) (F : List Gen) (S : MaskSet) : Bool :=
  S.mem 0 && F.all fun g => checkBaseGenSet nold D g S

theorem checkBaseDesignSet_sound {nold D : Nat} {F : List Gen} {S : MaskSet}
    (h : checkBaseDesignSet nold D F S = true) :
    IsBaseDesign ((1 <<< nold) - 1) S.toLinFun D F := by
  unfold checkBaseDesignSet at h
  rw [Bool.and_eq_true] at h
  refine ⟨by rw [LinFun.eval_one]; exact h.1, ?_⟩
  intro p hp
  induction hp with
  | zero => rfl
  | add _ _ ih1 ih2 => rw [LinFun.eval_add, ih1, ih2]; rfl
  | row f hf m hm hd =>
    have hgf := List.all_eq_true.mp h.2 f hf
    unfold checkBaseGenSet at hgf
    have hch : f.charge ≤ D := by omega
    simp only [hch, ↓reduceIte] at hgf
    have hres := allSubmasks_sound (my_nodup_range _) hgf m (by rwa [listMask_range]) (by omega)
    rw [LinFun.eval_mul_X]
    cases he : xorList (f.poly.terms.map fun c => S.mem (m ||| c))
    · exact he
    · rw [he] at hres; cases hres

def phiOf (tbl : List (Nat × BPoly)) (s : Nat) : BPoly :=
  if s = 0 then BPoly.one
  else match tbl.find? (fun e => e.1 == s) with
    | some e => e.2
    | none => BPoly.zero

def checkPseudoSet (nbits nold D : Nat) (F : List Gen) (E : Package) (S : MaskSet)
    (tbl : List (Nat × BPoly)) : Bool :=
  let old := (1 <<< nold) - 1
  let sels := dedupNat (E.blocks.flatMap fun B => B.sel.flatten)
  let Ubits := List.range nold ++ sels
  let okF := F.all fun f => f.poly.terms.all fun m => subMask m old
  let okDisj := sels.all fun v => decide (nold ≤ v)
  let okTbl := tbl.all fun e =>
    decide (e.1 < 2 ^ nbits) &&
    e.2.terms.all fun m => decide (m < 2 ^ nbits) && subMask m old && decide (bitCount nbits m ≤ bitCount nbits e.1)
  let okComp := (E.gensFast nbits).all fun g =>
    if g.charge ≤ D then
      allSubmasksAux Ubits (D - g.charge) 0 fun μ =>
        !(S.toLinFun.eval (Psi old (phiOf tbl) (BPoly.mul (BPoly.X μ) g.poly)))
    else true
  E.argsBounded nbits && okF && okDisj && okTbl && checkBaseDesignSet nold D F S && okComp

theorem checkPseudoSet_sound {nbits nold D : Nat} {F : List Gen} {E : Package} {S : MaskSet}
    {tbl : List (Nat × BPoly)} (h : checkPseudoSet nbits nold D F E S tbl = true) :
    IsBaseDesign ((1 <<< nold) - 1) S.toLinFun D F ∧
    IsPseudoCompletion ((1 <<< nold) - 1) S.toLinFun D F E (phiOf tbl) := by
  unfold checkPseudoSet at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hbnd, hokF⟩, hokDisj⟩, hokTbl⟩, hbase⟩, hokComp⟩ := h
  rw [Package.gensFast_eq hbnd] at hokComp
  have hBD := checkBaseDesignSet_sound hbase
  refine ⟨hBD, ?_⟩
  have hF : ∀ f ∈ F, f.poly.VarsIn ((1 <<< nold) - 1) := fun f hf m hm =>
    List.all_eq_true.mp (List.all_eq_true.mp hokF f hf) m hm
  apply isPseudoCompletion_of_companions hBD hF
  · simp [phiOf]
  · intro s
    unfold phiOf
    split
    · exact BPoly.varsIn_one _
    · cases hf : tbl.find? (fun e => e.1 == s) with
      | none => exact BPoly.varsIn_zero _
      | some e =>
        have he := List.all_eq_true.mp hokTbl e (List.mem_of_find?_eq_some hf)
        simp only [Bool.and_eq_true] at he
        intro m hm
        have hm' := List.all_eq_true.mp he.2 m hm
        simp only [Bool.and_eq_true] at hm'
        exact hm'.1.2
  · intro s
    unfold phiOf
    split
    · exact BPoly.degLE_one _
    · cases hf : tbl.find? (fun e => e.1 == s) with
      | none => exact BPoly.degLE_zero _
      | some e =>
        have hseq : e.1 = s := beq_iff_eq.mp (List.find?_some (p := fun e : Nat × BPoly => e.1 == s) hf)
        have he := List.all_eq_true.mp hokTbl e (List.mem_of_find?_eq_some hf)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        intro m hm
        have hm' := List.all_eq_true.mp he.2 m hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
        rw [← hseq, ← bitCount_eq_monoDeg nbits e.1 he.1, ← bitCount_eq_monoDeg nbits m hm'.1.1]
        exact hm'.2
  · intro g hg m hm hdeg
    have hgc := List.all_eq_true.mp hokComp g hg
    have hch : g.charge ≤ D := by omega
    simp only [hch, ↓reduceIte] at hgc
    let sels := dedupNat (E.blocks.flatMap fun B => B.sel.flatten)
    have hndU : (List.range nold ++ sels).Nodup := by
      rw [List.nodup_append]
      refine ⟨(my_nodup_range _), nodup_dedupNat _, fun a ha b hb => ?_⟩
      have ha' : a < nold := List.mem_range.mp ha
      have hb' : nold ≤ b := decide_eq_true_eq.mp (List.all_eq_true.mp hokDisj b hb)
      omega
    have hmaskU : listMask (List.range nold ++ sels) = ((1 <<< nold) - 1) ||| E.sel := by
      rw [listMask_append, listMask_range]
      congr 1; apply Nat.eq_of_testBit_eq; intro i
      cases hl : (listMask sels).testBit i
      · cases hr : E.sel.testBit i
        · rfl
        · exfalso
          have hm1 := (testBit_listMask_iff _ i).mp hr
          have hm2 := (testBit_listMask_iff sels i).mpr ((mem_dedupNat _ i).mpr hm1)
          rw [hm2] at hl; cases hl
      · symm
        have hm1 := (mem_dedupNat _ i).mp ((testBit_listMask_iff sels i).mp hl)
        exact (testBit_listMask_iff _ i).mpr hm1
    have hres := allSubmasks_sound hndU hgc m (by rwa [hmaskU]) (by omega)
    cases he : S.toLinFun.eval (Psi ((1 <<< nold) - 1) (phiOf tbl) (BPoly.mul (BPoly.X m) g.poly))
    · rfl
    · rw [he] at hres; cases hres

/-- Sound refusal checker: verifies a list of companion rows `(gen_idx, mult)` of `E` at budget `D`
sums to a polynomial `p ∈ W_D(F, E)` whose old part has `ℓ(p_0) = true` while for every nonzero
selector part `s` occurring in `p` and every old monomial `μ'` with `|μ'| ≤ |s|`, `ℓ(μ' · [s]p) = false`.
Hence for EVERY admissible `φ`, `ℓ(Ψ_φ(p)) = true ≠ false`, proving `¬ Passes`. -/
def checkRefusalSet (nbits nold D : Nat) (E : Package) (eg : List Gen) (S : MaskSet) (cert : List (Nat × Nat)) : Bool :=
  let old := (1 <<< nold) - 1
  let U := old ||| E.sel
  let okRows := cert.all fun r =>
    match eg[r.1]? with
    | none => false
    | some g => decide (r.2 < 2 ^ nbits) && subMask r.2 U && decide (bitCount nbits r.2 + g.charge ≤ D)
  let p := BPoly.sumLog 10 (cert.map fun r =>
    match eg[r.1]? with
    | none => BPoly.zero
    | some g => BPoly.mulMonoFast r.2 g.poly)
  let p0 := BPoly.sumLog 10 ((p.terms.filter fun m => maskDiff m old == 0).map fun m => BPoly.X (m &&& old))
  let sels := dedupNat ((p.terms.map fun m => maskDiff m old).filter fun s => s != 0)
  let ok0 := S.toLinFun.eval p0
  let okSels := sels.all fun s =>
    decide (s < 2 ^ nbits) &&
    let cs := BPoly.sumLog 10 ((p.terms.filter fun m => maskDiff m old == s).map fun m => BPoly.X (m &&& old))
    allSubmasksAux (List.range nold) (bitCount nbits s) 0 fun μ =>
      !(xorList (cs.terms.map fun c => S.mem (μ ||| c)))
  E.argsBounded nbits && okRows && ok0 && okSels

theorem checkRefusalSet_sound {nbits nold D : Nat} {F : List Gen} {E : Package} {eg : List Gen} {S : MaskSet}
    {cert : List (Nat × Nat)} (heg : E.gensFast nbits = eg)
    (h : checkRefusalSet nbits nold D E eg S cert = true) :
    ¬ Passes ((1 <<< nold) - 1) S.toLinFun D F E := by
  unfold checkRefusalSet at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hbnd, hokRows⟩, hok0⟩, hokSels⟩ := h
  have hgf : eg = E.gens := heg.symm.trans (Package.gensFast_eq hbnd)
  simp only [hgf, BPoly.sumLog_eq, BPoly.mulMonoFast_eq] at hokRows hok0 hokSels
  let old := (1 <<< nold) - 1
  let p := BPoly.sumList (cert.map fun r =>
    match E.gens[r.1]? with
    | none => BPoly.zero
    | some g => BPoly.mul (BPoly.X r.2) g.poly)
  have hpW : Wext old D F E p := by
    apply W_sumList; intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    have hrok := List.all_eq_true.mp hokRows r hr
    cases hget : E.gens[r.1]? with
    | none => rw [hget] at hrok; cases hrok
    | some g =>
      rw [hget] at hrok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrok
      have hdeg : monoDeg r.2 + g.charge ≤ D := by
        rw [← bitCount_eq_monoDeg nbits r.2 hrok.1.1]; exact hrok.2
      exact W.row g (List.mem_append_right F (List.mem_of_getElem? hget)) r.2 hrok.1.2 hdeg
  rintro ⟨φ, hφ⟩
  have hkill : S.toLinFun.eval (Psi old φ p) = false := hφ.kills p hpW
  let sels := dedupNat ((p.terms.map fun m => maskDiff m old).filter fun s => s != 0)
  have hpart : ∀ (ts : List Nat) (ks : List Nat), ks.Nodup → (∀ m ∈ ts, maskDiff m old ∈ ks) →
      xorList (ts.map fun m => S.toLinFun.eval (BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old)))) =
      xorList (ks.map fun s =>
        xorList ((ts.filter fun m => maskDiff m old == s).map fun m =>
          S.toLinFun.eval (BPoly.mul (φ s) (BPoly.X (m &&& old))))) := by
    intro ts
    induction ts with
    | nil =>
      intro ks _ _
      simp only [List.map_nil, xorList, List.filter_nil]
      symm; exact xorList_map_false ks
    | cons a rest ih =>
      intro ks hnd hall
      simp only [List.map_cons, xorList]
      rw [ih ks hnd (fun m hm => hall m (List.mem_cons_of_mem _ hm))]
      have ha_in : maskDiff a old ∈ ks := hall a (List.mem_cons_self ..)
      have hstep : ∀ (l : List Nat), l.Nodup →
          xorList (l.map fun s =>
            xorList (((a :: rest).filter fun m => maskDiff m old == s).map fun m =>
              S.toLinFun.eval (BPoly.mul (φ s) (BPoly.X (m &&& old))))) =
          xor (if maskDiff a old ∈ l then S.toLinFun.eval (BPoly.mul (φ (maskDiff a old)) (BPoly.X (a &&& old))) else false)
              (xorList (l.map fun s =>
                xorList ((rest.filter fun m => maskDiff m old == s).map fun m =>
                  S.toLinFun.eval (BPoly.mul (φ s) (BPoly.X (m &&& old)))))) := by
        intro l hlnd
        induction l with
        | nil => simp [xorList]
        | cons s0 lrest ihl =>
          have hs0 : s0 ∉ lrest := (List.nodup_cons.mp hlnd).1
          have hlr : lrest.Nodup := (List.nodup_cons.mp hlnd).2
          simp only [List.map_cons, xorList]
          rw [ihl hlr, List.filter_cons]
          by_cases heq : maskDiff a old = s0
          · subst heq
            simp only [nat_beq_self, ↓reduceIte, List.map_cons, xorList, List.mem_cons_self, hs0, Bool.false_xor]
            rw [← xor_assoc_b]
          · have hbf : (maskDiff a old == s0) = false := beq_eq_false_iff_ne.mpr heq
            have hmem_iff : (maskDiff a old ∈ s0 :: lrest) ↔ (maskDiff a old ∈ lrest) := by
              simp [List.mem_cons, heq]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, hmem_iff]
            cases (if maskDiff a old ∈ lrest then S.toLinFun.eval (BPoly.mul (φ (maskDiff a old)) (BPoly.X (a &&& old))) else false) <;>
              cases xorList ((rest.filter fun m => maskDiff m old == s0).map fun m => S.toLinFun.eval (BPoly.mul (φ s0) (BPoly.X (m &&& old)))) <;>
              cases xorList (lrest.map fun s => xorList ((rest.filter fun m => maskDiff m old == s).map fun m => S.toLinFun.eval (BPoly.mul (φ s) (BPoly.X (m &&& old))))) <;> rfl
      rw [hstep ks hnd]; simp only [ha_in, ↓reduceIte]
  have h0_not : 0 ∉ sels := by
    intro hm
    have hm' := (mem_dedupNat _ 0).mp hm
    have hf := (List.mem_filter.mp hm').2
    simp at hf
  have hks_nd : (0 :: sels).Nodup := List.nodup_cons.mpr ⟨h0_not, nodup_dedupNat _⟩
  have hks_all : ∀ m ∈ p.terms, maskDiff m old ∈ 0 :: sels := by
    intro m hm
    by_cases h0 : maskDiff m old = 0
    · rw [h0]; exact List.mem_cons_self ..
    · right
      exact (mem_dedupNat _ _).mpr (List.mem_filter.mpr ⟨List.mem_map_of_mem hm, by simp [h0]⟩)
  have heval_p : S.toLinFun.eval (Psi old φ p) =
      xorList (p.terms.map fun m => S.toLinFun.eval (BPoly.mul (φ (maskDiff m old)) (BPoly.X (m &&& old)))) := by
    unfold Psi BPoly.linMap
    rw [LinFun.eval_sumList, List.map_map]; rfl
  rw [heval_p, hpart p.terms (0 :: sels) hks_nd hks_all, List.map_cons, xorList] at hkill
  have hpart0 : xorList ((p.terms.filter fun m => maskDiff m old == 0).map fun m =>
      S.toLinFun.eval (BPoly.mul (φ 0) (BPoly.X (m &&& old)))) = true := by
    have heq0 : ((p.terms.filter fun m => maskDiff m old == 0).map fun m =>
        S.toLinFun.eval (BPoly.mul (φ 0) (BPoly.X (m &&& old)))) =
        ((p.terms.filter fun m => maskDiff m old == 0).map fun m => S.toLinFun.eval (BPoly.X (m &&& old))) := by
      apply List.map_congr_left; intro m _; rw [hφ.one, BPoly.one_mul]
    rw [heq0]
    rw [LinFun.eval_sumList, List.map_map] at hok0
    exact hok0
  have hparts_zero : ∀ s ∈ sels,
      xorList ((p.terms.filter fun m => maskDiff m old == s).map fun m =>
        S.toLinFun.eval (BPoly.mul (φ s) (BPoly.X (m &&& old)))) = false := by
    intro s hs
    have hok_s := List.all_eq_true.mp hokSels s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_s
    let cs := BPoly.sumList ((p.terms.filter fun m => maskDiff m old == s).map fun m => BPoly.X (m &&& old))
    have hrew : xorList ((p.terms.filter fun m => maskDiff m old == s).map fun m =>
        S.toLinFun.eval (BPoly.mul (φ s) (BPoly.X (m &&& old)))) = S.toLinFun.eval (BPoly.mul (φ s) cs) := by
      rw [BPoly.mul_sumList, LinFun.eval_sumList, List.map_map, List.map_map]; rfl
    rw [hrew, BPoly.eq_sumList_X (φ s), BPoly.sumList_mul, LinFun.eval_sumList, List.map_map, List.map_map]
    have hall_f : ∀ μ ∈ (φ s).terms, S.toLinFun.eval (BPoly.mul (BPoly.X μ) cs) = false := by
      intro μ hμ
      have hμ_sub : subMask μ (listMask (List.range nold)) = true := by
        rw [listMask_range]; exact hφ.vars s μ hμ
      have hμ_deg : monoDeg μ ≤ bitCount nbits s := by
        rw [bitCount_eq_monoDeg nbits s hok_s.1]; exact hφ.deg s μ hμ
      have hres := allSubmasks_sound (my_nodup_range _) hok_s.2 μ hμ_sub hμ_deg
      rw [LinFun.eval_mul_X]
      cases he : xorList (cs.terms.map fun c => S.mem (μ ||| c))
      · exact he
      · rw [he] at hres; cases hres
    have hmap_f : ((φ s).terms.map ((S.toLinFun.eval ∘ fun p => BPoly.mul p cs) ∘ BPoly.X)) =
        (φ s).terms.map fun _ => false := List.map_congr_left hall_f
    rw [hmap_f, xorList_map_false]
  have htail_zero : xorList (sels.map fun s =>
      xorList ((p.terms.filter fun m => maskDiff m old == s).map fun m =>
        S.toLinFun.eval (BPoly.mul (φ s) (BPoly.X (m &&& old))))) = false := by
    have : (sels.map fun s => xorList ((p.terms.filter fun m => maskDiff m old == s).map fun m =>
        S.toLinFun.eval (BPoly.mul (φ s) (BPoly.X (m &&& old))))) = sels.map fun _ => false :=
      List.map_congr_left hparts_zero
    rw [this, xorList_map_false]
  rw [hpart0, htail_zero] at hkill
  cases hkill

/-- Sound sum-certificate checker for triples `(kind, gen_idx, mult)` per package against a target polynomial. -/
def evalPartRows (F eg : List Gen) (rows : List (Nat × Nat × Nat)) : BPoly :=
  BPoly.sumLog 10 (rows.map fun r =>
    match (if r.1 == 0 then F else eg)[r.2.1]? with
    | none => BPoly.zero
    | some g => BPoly.mulMonoFast r.2.2 g.poly)

def checkPartEq (nbits old D : Nat) (F : List Gen) (E : Package) (eg : List Gen)
    (rows : List (Nat × Nat × Nat)) (target : BPoly) : Bool :=
  let U := old ||| E.sel
  let okRows := rows.all fun r =>
    match (if r.1 == 0 then F else eg)[r.2.1]? with
    | none => false
    | some g => decide (r.2.2 < 2 ^ nbits) && subMask r.2.2 U && decide (bitCount nbits r.2.2 + g.charge ≤ D)
  let okTarget := target.terms.all fun m => subMask m old
  E.argsBounded nbits && okRows && okTarget && (evalPartRows F eg rows == target)

theorem checkPartEq_sound {nbits old D : Nat} {F : List Gen} {E : Package} {eg : List Gen}
    {rows : List (Nat × Nat × Nat)} {target : BPoly}
    (heg : E.gensFast nbits = eg)
    (h : checkPartEq nbits old D F E eg rows target = true) :
    C old D F E target := by
  unfold checkPartEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hbnd, hokRows⟩, hvars⟩, hsum⟩ := h
  have hgf : eg = E.gens := heg.symm.trans (Package.gensFast_eq hbnd)
  rw [hgf] at hokRows
  refine ⟨?_, fun m hm => List.all_eq_true.mp hvars m hm⟩
  rw [← hsum]
  unfold evalPartRows
  rw [hgf, BPoly.sumLog_eq]
  apply W_sumList; intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have hrok := List.all_eq_true.mp hokRows r hr
  cases hget : (if r.1 == 0 then F else E.gens)[r.2.1]? with
  | none =>
    have hget' : (if r.1 = 0 then F else E.gens)[r.2.1]? = none := by simpa [beq_iff_eq] using hget
    rw [hget'] at hrok; cases hrok
  | some g =>
    have hget' : (if r.1 = 0 then F else E.gens)[r.2.1]? = some g := by simpa [beq_iff_eq] using hget
    rw [hget'] at hrok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrok
    have hdeg : monoDeg r.2.2 + g.charge ≤ D := by
      rw [← bitCount_eq_monoDeg nbits r.2.2 hrok.1.1]; exact hrok.2
    have hmem : g ∈ F ++ E.gens := by
      have hm := List.mem_of_getElem? hget'
      by_cases hk : r.1 = 0
      · simp only [hk, ↓reduceIte] at hm; exact List.mem_append_left _ hm
      · simp only [hk, ↓reduceIte] at hm; exact List.mem_append_right _ hm
    simp only [BPoly.mulMonoFast_eq]
    exact W.row g hmem r.2.2 hrok.1.2 hdeg

theorem list_all_split {α : Type} (p : α → Bool) (l : List α) (k : Nat)
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl

/-- Sound `IsCompletion` checker for a concrete `σ` table `(sel_var, poly)` of degree `≤ e`. -/
def sigmaOf (tbl : List (Nat × BPoly)) (v : Nat) : BPoly :=
  match tbl.find? (fun e => e.1 == v) with
  | some e => e.2
  | none => BPoly.zero

def checkIsCompletion (nbits nold e : Nat) (E : Package) (tbl : List (Nat × BPoly)) : Bool :=
  let old := (1 <<< nold) - 1
  let okTbl := tbl.all fun p =>
    p.2.terms.all fun m => decide (m < 2 ^ nbits) && subMask m old && decide (bitCount nbits m ≤ e)
  let okKills := (E.gensFast nbits).all fun g =>
    (g.poly.terms.all fun m => decide (m < 2 ^ nbits)) &&
    (BPoly.substFast nbits (BPoly.selSubst E.sel (sigmaOf tbl)) g.poly == BPoly.zero)
  E.argsBounded nbits && okTbl && okKills

theorem checkIsCompletion_sound {nbits nold e : Nat} {E : Package} {tbl : List (Nat × BPoly)}
    (h : checkIsCompletion nbits nold e E tbl = true) :
    IsCompletion ((1 <<< nold) - 1) e E (sigmaOf tbl) := by
  unfold checkIsCompletion at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hbnd, hokTbl⟩, hokKills⟩ := h
  rw [Package.gensFast_eq hbnd] at hokKills
  refine ⟨?_, ?_, ?_⟩
  · intro r _
    unfold sigmaOf
    cases hf : tbl.find? (fun p => p.1 == r) with
    | none => exact BPoly.varsIn_zero _
    | some p =>
      have hp := List.all_eq_true.mp hokTbl p (List.mem_of_find?_eq_some hf)
      intro m hm
      have hm' := List.all_eq_true.mp hp m hm
      simp only [Bool.and_eq_true] at hm'
      exact hm'.1.2
  · intro r _
    unfold sigmaOf
    cases hf : tbl.find? (fun p => p.1 == r) with
    | none => exact BPoly.degLE_zero e
    | some p =>
      have hp := List.all_eq_true.mp hokTbl p (List.mem_of_find?_eq_some hf)
      intro m hm
      have hm' := List.all_eq_true.mp hp m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
      rw [← bitCount_eq_monoDeg nbits m hm'.1.1]; exact hm'.2
  · intro g hg
    have hgk := List.all_eq_true.mp hokKills g hg
    rw [Bool.and_eq_true] at hgk
    have heq := beq_iff_eq.mp hgk.2
    rwa [BPoly.substFast_eq hgk.1] at heq

theorem C_mem_unionList_of_mem {old D : Nat} {F : List Gen} {Es : List Package} {E : Package}
    (hE : E ∈ Es) {p : BPoly} (hp : C old D F E p) : C old D F (Package.unionList Es) p := by
  induction Es with
  | nil => cases hE
  | cons E0 rest ih =>
    rw [Package.unionList]
    cases hE with
    | head =>
      exact C_mono (fun g hg => by rw [Package.gens_union]; exact List.mem_append_left _ hg)
        (by rw [Package.sel_union]; exact subMask_lor_left _ _) hp
    | tail _ hm =>
      exact C_mono (fun g hg => by rw [Package.gens_union]; exact List.mem_append_right _ hg)
        (by rw [Package.sel_union]; exact subMask_lor_right _ _) (ih hm)

/-! ### Witness 1 (Target 10): Small Column Theorem Product Survival (`n_old = 6, D = 3`) -/

def smOld : Nat := (1 <<< 6) - 1
def smBase : List Gen := [
  ⟨(⟨[0, 1], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 2], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 4], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[3, 11], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[6, 22], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[24, 56], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[32], by decide⟩ : BPoly), 1⟩
]
def smEllSet : MaskSet := ⟨8355839⟩
def smP1 : Package := ⟨[⟨[(⟨[0, 4], by decide⟩ : BPoly), (⟨[8, 32], by decide⟩ : BPoly)], [[6, 7]]⟩]⟩
def smP2 : Package := ⟨[⟨[(⟨[0, 1, 8], by decide⟩ : BPoly), (⟨[0, 32], by decide⟩ : BPoly)], [[8, 9]]⟩]⟩
def smPhi1 : List (Nat × BPoly) := [(128, (⟨[8], by decide⟩ : BPoly))]
def smPhi2 : List (Nat × BPoly) := [(512, (⟨[8], by decide⟩ : BPoly))]

theorem sm_check1 : checkPseudoSet 10 6 3 smBase smP1 smEllSet smPhi1 = true := by decide
theorem sm_check2 : checkPseudoSet 10 6 3 smBase smP2 smEllSet smPhi2 = true := by decide

theorem small_column_theorem_product_survival_witness :
    IsBaseDesign smOld smEllSet.toLinFun 3 smBase ∧
    IsPseudoCompletion smOld smEllSet.toLinFun 3 smBase smP1 (phiOf smPhi1) ∧
    IsPseudoCompletion smOld smEllSet.toLinFun 3 smBase smP2 (phiOf smPhi2) ∧
    ¬ HasExtRefutation smOld 3 smBase (smP1.union smP2) := by
  have h1 := checkPseudoSet_sound sm_check1
  have h2 := checkPseudoSet_sound sm_check2
  have hF : ∀ f ∈ smBase, f.poly.VarsIn smOld := fun f hf m hm =>
    List.all_eq_true.mp (List.all_eq_true.mp (by decide : smBase.all (fun g => g.poly.terms.all fun n => subMask n smOld) = true) f hf) m hm
  have hE1 : smP1.GensIn smOld := by
    have hgf := Package.gensFast_eq (nbits := 10) (E := smP1) (by decide)
    intro g hg m hm
    rw [← hgf] at hg
    exact List.all_eq_true.mp (List.all_eq_true.mp (by decide : (smP1.gensFast 10).all (fun f => f.poly.terms.all fun n => subMask n (smOld ||| smP1.sel)) = true) g hg) m hm
  have hE2 : smP2.GensIn smOld := by
    have hgf := Package.gensFast_eq (nbits := 10) (E := smP2) (by decide)
    intro g hg m hm
    rw [← hgf] at hg
    exact List.all_eq_true.mp (List.all_eq_true.mp (by decide : (smP2.gensFast 10).all (fun f => f.poly.terms.all fun n => subMask n (smOld ||| smP2.sel)) = true) g hg) m hm
  have hu := h1.2.union h2.2 hF hE1 hE2 (by decide) (by decide) (by decide)
  exact ⟨h1.1, h1.2, h2.2, not_hasExtRefutation_of_isDesign (hu.isDesign h1.1.1)⟩

/-! ### Witness 2 (Target 11): Height-4 Horn Pyramid `H_4` (`n_old = 15, D = 5`) -/

def h4Old : Nat := (1 <<< 15) - 1
def h4Base : List Gen := [
  ⟨(⟨[0, 1], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 2], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 4], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 8], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 16], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[3, 35], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[6, 70], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[12, 140], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[24, 280], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[96, 608], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[192, 1216], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[384, 2432], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[1536, 5632], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[3072, 11264], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[12288, 28672], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[16384], by decide⟩ : BPoly), 1⟩
]
def h4EllSet : MaskSet := ⟨249683299079680189508537316847870263818907313971294687510505989633223719003988980437047055737497531903818421311689195551977187653103207605059631800147474755671864233182370532608251801775207269969105855315803707674490238425906674964053978961630985750729364704733522734293286471001041583645808433058311762859211257307365586176894246505646346722599498001482604772416240792813253047671905343337946109067764773761148962434313593141481900660751821183836825769196685485392979576811670058081561274353264686016050018494457495324723746858285364263027710638980315191334848628826320837496581745647616317223890761893919422388314251726824515385666521805400688027936578532135719159009646052053380522363813516210342680763307477409604658820778978185031393611461470788915402758015751106095783829963883997752874519545504001044537992019027724269686044557535744245862005529923854544365974665364004226134298144695865219763514407850239493217733603201486687450058006039744905047190364590972389327877466683189862336384834870644392969091974893808735912002158328971745229417801910620518459032927178734639544757564571818047187149530121963278955112648170266474732316313727793313210486648908116834274587648588840837770525563684525620474058990159466567295684315992099789336461070984573803320123074017063037602178309688670307099021127140086994414085059678230760749504843092130446823487689259316822505134028193141187660959233217554124498570813610184962708539960945634512270979864973834085722685290012037860057160376304773318753605572301163081514690323586694268124780207664405930626397283420072262745451318136281124608842304627281250492278381131569260001008018419119687954487856413811875463299275237948119493007826400298687893359197322891027476118272022901485884598077816585285882096585429271601954588614266533955977053880105094873272564315674794316940873807090839667472191736965444260078433046757779812962854963021673235771956669354611905175701727041308608229417996946708089040169194584968363005120904612933221158383004040179744193406319603259840960341362660580699952172331056475498461324283271960748559656656817382940221885964456088503484330835418934052810985432835882361038936050825203803013005540278133258590127198817211427366237843017237929116108855928652383840683001855941761516701808456013288236282354240503213784354580159690711950411742318066631118097046715259264139634408796696589049691647263909377954158791792308595460850119029036997454936110086915054977602023314001954932000550678061306554389688892037253477115094159210510476865298071732817258201305369186607121929427491704105793312860701617782367424126166280310557578006949038209274686622838798146356347120447999587505321420212490690401571655074051732621502616426189304051505870532237585410853345413487335167597697618939614291756999876696262349451057269149865129664674527059119479950520476009897364500796058660680098413324976897555026596555256730726942929797147557247539581380668081276230793696340842554069370032240955699983086211419332459580879177134928538792498854762828398714901284986223259923718610014666641930641213427993382095133084532865132430272109210555874455785998946104510546495190923244070756279277088682877107481381120710228660022826755206745102778753069141029663258936029096027071972028185172586076101226933104866679836899838305410905039271386663452024698397790778799063849201297221515833097277088138248717276735333680259843192082722674162551243786068474144776662888261826309262769444261887396528475040104374815560431133920749134694495754256693504193259753219031039⟩
def h4P1 : Package := ⟨[⟨[(⟨[64], by decide⟩ : BPoly), (⟨[8192], by decide⟩ : BPoly), (⟨[1, 512], by decide⟩ : BPoly)], [[15, 16, 17]]⟩, ⟨[(⟨[0, 2], by decide⟩ : BPoly), (⟨[0, 8], by decide⟩ : BPoly)], [[18, 19]]⟩]⟩
def h4P2 : Package := ⟨[⟨[(⟨[0, 256, 8192], by decide⟩ : BPoly), (⟨[256], by decide⟩ : BPoly), (⟨[0, 128, 8192], by decide⟩ : BPoly), (⟨[0, 128, 2048, 8192], by decide⟩ : BPoly)], [[20, 21, 22, 23]]⟩]⟩
def h4P3 : Package := ⟨[⟨[(⟨[0, 4, 128, 512], by decide⟩ : BPoly), (⟨[0, 16, 512, 8192], by decide⟩ : BPoly), (⟨[0, 64, 1024, 4096], by decide⟩ : BPoly)], [[24, 25, 26]]⟩, ⟨[(⟨[0, 1, 64, 16384], by decide⟩ : BPoly), (⟨[64], by decide⟩ : BPoly)], [[27, 28]]⟩]⟩
def h4P4 : Package := ⟨[⟨[(⟨[2, 64, 8192], by decide⟩ : BPoly), (⟨[0, 2048], by decide⟩ : BPoly), (⟨[0, 128, 8192], by decide⟩ : BPoly)], [[29, 30, 31]]⟩]⟩
def h4P1Gens : List Gen := [
  ⟨(⟨[64, 32832, 73792, 131137, 131648], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[8192, 41024, 73728, 139265, 139776], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[1, 512, 32833, 33344, 73729, 74240, 131073, 131584], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 2, 262144, 262146, 524288, 524290, 524296, 524298], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 8, 262144, 262146, 262152, 262154, 524288, 524296], by decide⟩ : BPoly), 3⟩
]
def h4P2Gens : List Gen := [
  ⟨(⟨[0, 256, 8192, 1048576, 1048832, 1056768, 2105600, 4194304, 4194432, 4194560, 4194688, 4202496, 4202624, 4202752, 8388608, 8388736, 8388864, 8388992, 8390656, 8390912, 8396800, 8396928, 8397056, 8398848], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[256, 1057024, 2097408, 4194560, 4194688, 4202752, 8388864, 8388992, 8390912, 8397056], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 128, 8192, 1048576, 1048704, 1048832, 1048960, 1056768, 1056896, 1057024, 2097408, 2097536, 2105600, 4194304, 4194432, 4202496, 8388608, 8388736, 8390656, 8390784, 8396800, 8398848], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 128, 2048, 8192, 1048576, 1048704, 1048832, 1048960, 1050624, 1050880, 1056768, 1056896, 1057024, 1058816, 2097408, 2097536, 2099456, 2105600, 4194304, 4194432, 4196352, 4196480, 4202496, 4204544, 8388608, 8388736, 8390656, 8396800], by decide⟩ : BPoly), 3⟩
]
def h4P3Gens : List Gen := [
  ⟨(⟨[0, 4, 128, 512, 16777216, 16777220, 16777344, 16777728, 33554432, 33554436, 33554448, 33554452, 33554560, 33554576, 33554944, 33554948, 33554960, 33555072, 33562624, 33562628, 33562752, 33563136, 67108864, 67108868, 67108928, 67108932, 67108992, 67109056, 67109376, 67109440, 67109888, 67109892, 67110016, 67110400, 67112960, 67112964, 67113088, 67113472], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 16, 512, 8192, 16777216, 16777220, 16777232, 16777236, 16777344, 16777360, 16777728, 16777732, 16777744, 16777856, 16785408, 16785412, 16785536, 16785920, 33554432, 33554448, 33554944, 33562624, 67108864, 67108880, 67108928, 67108944, 67109376, 67109440, 67109888, 67109904, 67110400, 67112960, 67112976, 67113472, 67117056, 67117120, 67118080, 67121152], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 64, 1024, 4096, 16777216, 16777220, 16777280, 16777284, 16777344, 16777408, 16777728, 16777792, 16778240, 16778244, 16778368, 16778752, 16781312, 16781316, 16781440, 16781824, 33554432, 33554448, 33554496, 33554512, 33554944, 33555008, 33555456, 33555472, 33555968, 33558528, 33558544, 33559040, 33562624, 33562688, 33563648, 33566720, 67108864, 67108928, 67109888, 67112960], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 1, 64, 16384, 134217728, 134217729, 134217792, 134234112, 268435521, 268451904], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[64, 134217793, 134234176, 268435520], by decide⟩ : BPoly), 3⟩
]
def h4P4Gens : List Gen := [
  ⟨(⟨[2, 64, 8192, 536870914, 536870976, 536879104, 1073741826, 1073741888, 1073743874, 1073743936, 1073750016, 1073752064, 2147483650, 2147483712, 2147483778, 2147483840, 2147491842, 2147491904, 2147491968], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 2048, 536870914, 536870976, 536872962, 536873024, 536879104, 536881152, 1073741824, 1073743872, 2147483648, 2147483776, 2147485696, 2147485824, 2147491840, 2147493888], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 128, 8192, 536870914, 536870976, 536871042, 536871104, 536879106, 536879168, 536879232, 1073741824, 1073741952, 1073743872, 1073744000, 1073750016, 1073752064, 2147483648, 2147483776, 2147491840], by decide⟩ : BPoly), 3⟩
]
def h4Poly1 : BPoly := (⟨[64, 66, 80, 192, 256, 384, 576, 640, 1024, 1028, 1040, 1152, 2048, 2050, 2176, 2304, 4100, 4224, 8192, 8256, 8448, 8704], by decide⟩ : BPoly)
def h4Poly2 : BPoly := (⟨[0, 256, 384, 2304, 8192, 8320, 8448, 10240], by decide⟩ : BPoly)
def h4Poly3 : BPoly := (⟨[0, 80, 128, 576, 640, 1024, 1028, 1040, 4100, 4224, 8256, 8320, 8704], by decide⟩ : BPoly)
def h4Poly4 : BPoly := (⟨[0, 64, 66, 128, 192, 1152, 2048, 2050, 2176, 10240], by decide⟩ : BPoly)
def h4Cert2 : List (Nat × Nat) := [(0, 32), (0, 512), (0, 1024), (0, 544), (0, 192), (0, 1152), (1, 512), (1, 160), (1, 192), (2, 64), (2, 1024)]
def h4Cert3 : List (Nat × Nat) := [(0, 0), (0, 32), (0, 64), (0, 1024), (0, 8192), (0, 2080), (0, 4128), (0, 1088), (1, 0), (2, 1024)]
def h4Cert4 : List (Nat × Nat) := [(0, 32), (0, 64), (0, 128), (0, 512), (0, 2048), (0, 4096), (0, 288), (0, 544), (0, 1056), (0, 2080), (0, 4128), (0, 192), (0, 2112), (0, 640), (0, 1280), (1, 512), (2, 32)]
def h4Sum1 : List (Nat × Nat × Nat) := [
  (0, 0, 2), (0, 0, 32), (0, 0, 34), (0, 0, 514), (0, 0, 546), (0, 0, 578), (0, 0, 610), (0, 1, 0),
  (0, 1, 32), (0, 1, 64), (0, 1, 512), (0, 1, 2048), (0, 1, 132), (0, 1, 544), (0, 1, 576), (0, 1, 196),
  (0, 1, 608), (0, 2, 8), (0, 2, 128), (0, 2, 1024), (0, 2, 4096), (0, 2, 136), (0, 2, 264), (0, 2, 520),
  (0, 2, 1032), (0, 2, 2056), (0, 2, 4104), (0, 2, 192), (0, 2, 392), (0, 2, 648), (0, 2, 1160), (0, 2, 2184),
  (0, 2, 4232), (0, 3, 0), (0, 3, 128), (0, 3, 256), (0, 3, 512), (0, 3, 1024), (0, 3, 2048), (0, 3, 4096),
  (0, 3, 2064), (0, 3, 8208), (0, 3, 384), (0, 3, 640), (0, 3, 1152), (0, 3, 2176), (0, 3, 4224), (0, 3, 2320),
  (0, 3, 8464), (0, 4, 64), (0, 4, 1024), (0, 4, 2048), (0, 4, 8192), (0, 4, 2304), (0, 4, 8448), (0, 5, 0),
  (0, 5, 512), (0, 5, 576), (0, 6, 128), (0, 7, 0), (0, 7, 256), (0, 7, 512), (0, 7, 1024), (0, 7, 2048),
  (0, 7, 4096), (0, 8, 2048), (0, 8, 8192), (0, 9, 0), (0, 0, 131074), (0, 0, 131104), (0, 0, 131136), (0, 0, 131106),
  (0, 0, 8258), (0, 0, 32834), (0, 0, 8706), (0, 0, 131586), (0, 0, 73730), (0, 0, 32864), (0, 0, 131168), (0, 0, 73760),
  (0, 0, 8290), (0, 0, 32866), (0, 0, 8738), (0, 0, 131618), (0, 0, 73762), (0, 0, 139360), (0, 0, 139808), (0, 1, 131072),
  (0, 1, 131076), (0, 1, 131104), (0, 1, 8256), (0, 1, 32832), (0, 1, 8704), (0, 1, 131584), (0, 1, 73728), (0, 1, 131140),
  (0, 1, 131588), (0, 1, 73732), (0, 1, 8288), (0, 1, 32864), (0, 1, 8736), (0, 1, 131616), (0, 1, 73760), (0, 1, 131652),
  (0, 1, 73796), (0, 2, 131072), (0, 2, 131136), (0, 2, 131584), (0, 2, 73728), (0, 2, 131648), (0, 2, 73792), (0, 5, 131072),
  (0, 5, 8256), (0, 5, 32832), (0, 5, 8704), (0, 5, 131584), (0, 5, 73728), (0, 6, 131072), (0, 6, 131584), (0, 6, 73728),
  (0, 9, 32768), (0, 9, 131072), (0, 9, 40960), (0, 9, 139264), (1, 0, 0), (1, 0, 32), (1, 0, 8224), (1, 1, 544),
  (1, 2, 32)
]
def h4Sum2 : List (Nat × Nat × Nat) := [
  (0, 2, 4194312), (0, 2, 8388616), (0, 2, 4194440), (0, 2, 8388744), (0, 2, 2312), (0, 2, 4194568), (0, 2, 8388872), (0, 2, 10248),
  (0, 2, 2440), (0, 2, 4194696), (0, 2, 8389000), (0, 2, 10376), (0, 3, 4194304), (0, 3, 8388608), (0, 3, 1048592), (0, 3, 4194432),
  (0, 3, 8388736), (0, 3, 2304), (0, 3, 4194560), (0, 3, 8388864), (0, 3, 10240), (0, 3, 1048848), (0, 3, 10256), (0, 3, 8390672),
  (0, 3, 1056784), (0, 3, 4202512), (0, 3, 8396816), (0, 3, 2432), (0, 3, 4194688), (0, 3, 8388992), (0, 3, 10368), (0, 3, 10512),
  (0, 3, 8390928), (0, 3, 1057040), (0, 3, 4202768), (0, 3, 8397072), (0, 4, 1048576), (0, 4, 1048832), (0, 4, 10240), (0, 4, 8390656),
  (0, 4, 1056768), (0, 4, 4202496), (0, 4, 8396800), (0, 4, 10496), (0, 4, 8390912), (0, 4, 1057024), (0, 4, 4202752), (0, 4, 8397056),
  (0, 7, 4194304), (0, 7, 8388608), (0, 7, 2304), (0, 7, 4194560), (0, 7, 8388864), (0, 7, 10240), (0, 8, 1048576), (0, 8, 10240),
  (0, 8, 8390656), (0, 8, 1056768), (0, 8, 4202496), (0, 8, 8396800), (0, 11, 2097152), (0, 11, 2105344), (1, 0, 128), (1, 0, 256),
  (1, 0, 2176), (1, 0, 2304), (1, 1, 0), (1, 2, 2048), (1, 3, 0)
]
def h4Sum3 : List (Nat × Nat × Nat) := [
  (0, 1, 67108868), (0, 1, 67108932), (0, 1, 644), (0, 1, 1156), (0, 1, 8324), (0, 1, 67108996), (0, 1, 8708), (0, 1, 708),
  (0, 1, 1220), (0, 1, 8388), (0, 1, 67109060), (0, 1, 8772), (0, 2, 16777216), (0, 2, 67108864), (0, 2, 192), (0, 2, 8256),
  (0, 2, 67108928), (0, 2, 640), (0, 2, 4224), (0, 2, 8320), (0, 2, 16777344), (0, 2, 67108992), (0, 2, 8704), (0, 2, 5120),
  (0, 2, 9216), (0, 2, 16778240), (0, 2, 33555456), (0, 2, 12288), (0, 2, 33558528), (0, 2, 1544), (0, 2, 4616), (0, 2, 16777736),
  (0, 2, 33554952), (0, 2, 9224), (0, 2, 67109896), (0, 2, 12296), (0, 2, 67112968), (0, 2, 33562632), (0, 2, 16777296), (0, 2, 16778256),
  (0, 2, 33555472), (0, 2, 33558544), (0, 2, 704), (0, 2, 1216), (0, 2, 8384), (0, 2, 33554624), (0, 2, 67109056), (0, 2, 8768),
  (0, 2, 16777792), (0, 2, 67109952), (0, 2, 67113024), (0, 2, 33555584), (0, 2, 33558656), (0, 2, 16778752), (0, 2, 33555968), (0, 2, 33559040),
  (0, 2, 16782336), (0, 2, 33559552), (0, 2, 67113984), (0, 2, 33563648), (0, 2, 16789504), (0, 2, 33566720), (0, 2, 1672), (0, 2, 4744),
  (0, 2, 16777864), (0, 2, 33555080), (0, 2, 9352), (0, 2, 67110024), (0, 2, 12424), (0, 2, 67113096), (0, 2, 33562760), (0, 2, 33554640),
  (0, 2, 33562704), (0, 2, 33555600), (0, 2, 33558672), (0, 2, 33559568), (0, 2, 33563664), (0, 2, 33566736), (0, 2, 33555136), (0, 2, 16778432),
  (0, 2, 33562816), (0, 2, 33563200), (0, 2, 67114048), (0, 2, 33556096), (0, 2, 33559168), (0, 2, 16782464), (0, 2, 33563776), (0, 2, 33566848),
  (0, 2, 33560064), (0, 2, 33564160), (0, 2, 33567232), (0, 2, 33567744), (0, 3, 1536), (0, 3, 4608), (0, 3, 16777728), (0, 3, 33554944),
  (0, 3, 9216), (0, 3, 67109888), (0, 3, 12288), (0, 3, 67112960), (0, 3, 33562624), (0, 3, 1664), (0, 3, 4736), (0, 3, 16777856),
  (0, 3, 33555072), (0, 3, 9344), (0, 3, 67110016), (0, 3, 12416), (0, 3, 67113088), (0, 3, 33562752), (0, 4, 33554432), (0, 4, 33554560),
  (0, 4, 33558528), (0, 4, 16777408), (0, 4, 16777792), (0, 4, 67113024), (0, 4, 16778368), (0, 4, 33555584), (0, 4, 33558656), (0, 4, 16778752),
  (0, 4, 33555968), (0, 4, 33559040), (0, 4, 67113984), (0, 4, 33555136), (0, 4, 33555648), (0, 4, 33562816), (0, 4, 33563200), (0, 4, 33556096),
  (0, 4, 33559168), (0, 4, 33563776), (0, 4, 33566848), (0, 4, 33560064), (0, 4, 33564160), (0, 4, 33567232), (0, 6, 67108864), (0, 6, 640),
  (0, 6, 1152), (0, 6, 8320), (0, 6, 67108992), (0, 6, 8704), (0, 7, 1536), (0, 7, 4608), (0, 7, 16777728), (0, 7, 33554944),
  (0, 7, 9216), (0, 7, 67109888), (0, 7, 12288), (0, 7, 67112960), (0, 7, 33562624), (0, 10, 16777216), (0, 10, 16777728), (0, 10, 33554944),
  (0, 10, 67112960), (0, 10, 33562624), (0, 12, 0), (0, 12, 8192), (0, 12, 16777216), (0, 12, 33554432), (0, 12, 67108928), (0, 12, 16777344),
  (0, 12, 24576), (0, 12, 33562624), (0, 14, 0), (0, 14, 512), (0, 14, 33554432), (0, 14, 67108928), (0, 14, 16777344), (0, 14, 1536),
  (0, 14, 16777728), (0, 14, 33554944), (0, 14, 67109888), (0, 15, 12288), (0, 15, 9728), (0, 15, 12800), (0, 15, 33566720), (0, 15, 67121216),
  (0, 15, 16789632), (0, 15, 16790016), (0, 15, 33567232), (0, 15, 67122176), (1, 0, 1024), (1, 0, 4096), (1, 0, 192), (1, 0, 8256),
  (1, 0, 1152), (1, 0, 4224), (1, 0, 5120), (1, 0, 9216), (1, 0, 12288), (1, 1, 64), (1, 1, 1024), (1, 2, 0),
  (1, 2, 128), (1, 2, 1152)
]
def h4Sum4 : List (Nat × Nat × Nat) := [
  (0, 1, 536870912), (0, 1, 536870916), (0, 1, 1088), (0, 1, 2112), (0, 1, 536870976), (0, 1, 1073741888), (0, 1, 2147483712), (0, 1, 2176),
  (0, 1, 536871040), (0, 1, 3072), (0, 1, 2147485696), (0, 1, 536870980), (0, 1, 1156), (0, 1, 2180), (0, 1, 536871044), (0, 1, 10244),
  (0, 1, 536871104), (0, 1, 2147483840), (0, 1, 536872000), (0, 1, 1073742912), (0, 1, 2147484736), (0, 1, 1073743936), (0, 1, 2147485760), (0, 1, 536879168),
  (0, 1, 2147491904), (0, 1, 2147485824), (0, 1, 536873984), (0, 1, 2147486720), (0, 1, 2147493888), (0, 1, 1220), (0, 1, 2244), (0, 1, 536871108),
  (0, 1, 10308), (0, 1, 536872128), (0, 1, 2147484864), (0, 1, 2147485888), (0, 1, 536874048), (0, 1, 1073744960), (0, 1, 536880192), (0, 1, 2147492928),
  (0, 1, 2147493952), (0, 1, 2147486848), (0, 1, 2147494016), (0, 1, 2147494912), (0, 2, 536870912), (0, 2, 1073741832), (0, 2, 2147483656), (0, 2, 536870976),
  (0, 2, 1152), (0, 2, 2176), (0, 2, 536871040), (0, 2, 10240), (0, 2, 1073741960), (0, 2, 2147483784), (0, 2, 10248), (0, 2, 1073743880),
  (0, 2, 536879112), (0, 2, 2147491848), (0, 2, 1216), (0, 2, 2240), (0, 2, 536871104), (0, 2, 10304), (0, 2, 10376), (0, 2, 1073744008),
  (0, 2, 536879240), (0, 2, 2147491976), (0, 3, 1073741824), (0, 3, 2147483648), (0, 3, 1073741952), (0, 3, 2147483776), (0, 3, 10240), (0, 3, 1073743872),
  (0, 3, 536879104), (0, 3, 2147491840), (0, 3, 10368), (0, 3, 1073744000), (0, 3, 536879232), (0, 3, 2147491968), (0, 6, 536870912), (0, 6, 1152),
  (0, 6, 2176), (0, 6, 536871040), (0, 6, 10240), (0, 7, 1073741824), (0, 7, 2147483648), (0, 7, 10240), (0, 7, 1073743872), (0, 7, 536879104),
  (0, 7, 2147491840), (0, 10, 1073741824), (0, 10, 1073743872), (0, 10, 536879104), (0, 10, 2147491840), (0, 13, 0), (0, 13, 536870912), (0, 13, 2147483648),
  (0, 13, 536870976), (0, 13, 2147483776), (1, 0, 64), (1, 0, 2048), (1, 0, 1088), (1, 0, 2112), (1, 0, 2176), (1, 0, 3072),
  (1, 1, 0), (1, 1, 64), (1, 1, 128), (1, 1, 1088), (1, 2, 64), (1, 2, 1088)
]

theorem h4_p1_gens_eq : h4P1.gensFast 32 = h4P1Gens := by decide
theorem h4_p2_gens_eq : h4P2.gensFast 32 = h4P2Gens := by decide
theorem h4_p3_gens_eq : h4P3.gensFast 32 = h4P3Gens := by decide
theorem h4_p4_gens_eq : h4P4.gensFast 32 = h4P4Gens := by decide

theorem h4_base_c1 : (h4Base.take 2).all (fun g => checkBaseGenSet 15 5 g h4EllSet) = true := by decide
theorem h4_base_c2 : ((h4Base.drop 2).take 2).all (fun g => checkBaseGenSet 15 5 g h4EllSet) = true := by decide
theorem h4_base_c3 : ((h4Base.drop 4).take 11).all (fun g => checkBaseGenSet 15 5 g h4EllSet) = true := by decide
theorem h4_base_c4 : (h4Base.drop 15).all (fun g => checkBaseGenSet 15 5 g h4EllSet) = true := by decide

theorem h4_base_ok : checkBaseDesignSet 15 5 h4Base h4EllSet = true := by
  unfold checkBaseDesignSet
  have h0 : h4EllSet.mem 0 = true := by decide
  rw [h0, Bool.true_and]
  apply list_all_split _ h4Base 2 h4_base_c1
  apply list_all_split _ (h4Base.drop 2) 2 h4_base_c2
  rw [List.drop_drop]
  apply list_all_split _ (h4Base.drop 4) 11 h4_base_c3
  rw [List.drop_drop]
  exact h4_base_c4

set_option maxRecDepth 8192 in
theorem h4_ref2_ok : checkRefusalSet 32 15 5 h4P2 h4P2Gens h4EllSet h4Cert2 = true := by decide
set_option maxRecDepth 8192 in
theorem h4_ref3_ok : checkRefusalSet 32 15 5 h4P3 h4P3Gens h4EllSet h4Cert3 = true := by decide
set_option maxRecDepth 8192 in
theorem h4_ref4_ok : checkRefusalSet 32 15 5 h4P4 h4P4Gens h4EllSet h4Cert4 = true := by decide

set_option maxRecDepth 8192 in
theorem h4_part1_ok : checkPartEq 32 h4Old 5 h4Base h4P1 h4P1Gens h4Sum1 h4Poly1 = true := by decide
set_option maxRecDepth 8192 in
theorem h4_part2_ok : checkPartEq 32 h4Old 5 h4Base h4P2 h4P2Gens h4Sum2 h4Poly2 = true := by decide
set_option maxRecDepth 8192 in
theorem h4_part3_ok : checkPartEq 32 h4Old 5 h4Base h4P3 h4P3Gens h4Sum3 h4Poly3 = true := by decide
set_option maxRecDepth 8192 in
theorem h4_part4_ok : checkPartEq 32 h4Old 5 h4Base h4P4 h4P4Gens h4Sum4 h4Poly4 = true := by decide
theorem h4_parts_sum_one :
    BPoly.add (BPoly.sumList [h4Poly1, h4Poly2, h4Poly3]) h4Poly4 = BPoly.one := by
  rw [← BPoly.addFast_eq, ← BPoly.sumLog_eq 10]
  decide

theorem horn_pyramid_h4_degree_five_drop_and_refusals :
    (IsBaseDesign h4Old h4EllSet.toLinFun 5 h4Base ∧ ¬ R h4Old 5 h4Base BPoly.one) ∧
    HasExtRefutation h4Old 5 h4Base (Package.unionList [h4P1, h4P2, h4P3, h4P4]) ∧
    (¬ Passes h4Old h4EllSet.toLinFun 5 h4Base h4P2 ∧
     ¬ Passes h4Old h4EllSet.toLinFun 5 h4Base h4P3 ∧
     ¬ Passes h4Old h4EllSet.toLinFun 5 h4Base h4P4) ∧
    (∀ ℓ : LinFun, ℓ.eval BPoly.one = true →
      (∀ E ∈ [h4P1, h4P2, h4P3], Passes h4Old ℓ 5 h4Base E) →
      ¬ Passes h4Old ℓ 5 h4Base h4P4) := by
  have hBD := checkBaseDesignSet_sound h4_base_ok
  have hc1 := checkPartEq_sound h4_p1_gens_eq h4_part1_ok
  have hc2 := checkPartEq_sound h4_p2_gens_eq h4_part2_ok
  have hc3 := checkPartEq_sound h4_p3_gens_eq h4_part3_ok
  have hc4 := checkPartEq_sound h4_p4_gens_eq h4_part4_ok
  let U4 := Package.unionList [h4P1, h4P2, h4P3, h4P4]
  have hu1 : C h4Old 5 h4Base U4 h4Poly1 := C_mem_unionList_of_mem (by simp) hc1
  have hu2 : C h4Old 5 h4Base U4 h4Poly2 := C_mem_unionList_of_mem (by simp) hc2
  have hu3 : C h4Old 5 h4Base U4 h4Poly3 := C_mem_unionList_of_mem (by simp) hc3
  have hu4 : C h4Old 5 h4Base U4 h4Poly4 := C_mem_unionList_of_mem (by simp) hc4
  have href : HasExtRefutation h4Old 5 h4Base U4 := by
    unfold HasExtRefutation
    rw [← h4_parts_sum_one]
    refine ⟨W.add (W.add hu1.1 (W.add hu2.1 (W.add hu3.1 W.zero))) hu4.1,
            (hu1.2.add (hu2.2.add (hu3.2.add (BPoly.varsIn_zero _)))).add hu4.2⟩
  refine ⟨⟨hBD, one_not_mem_R_of_isBaseDesign hBD⟩, href,
    ⟨checkRefusalSet_sound h4_p2_gens_eq h4_ref2_ok,
     checkRefusalSet_sound h4_p3_gens_eq h4_ref3_ok,
     checkRefusalSet_sound h4_p4_gens_eq h4_ref4_ok⟩, ?_⟩
  intro ℓ h1 hpass
  refine forced_refusal_step h1 [h4P1, h4P2, h4P3] h4P4 hpass
    [(h4P1, h4Poly1), (h4P2, h4Poly2), (h4P3, h4Poly3)] h4Poly4 ?_ hc4 ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by simp, hc1⟩
    · exact ⟨by simp, hc2⟩
    · exact ⟨by simp, hc3⟩
  · simpa [List.map_cons, List.map_nil] using h4_parts_sum_one

/-! ### Witness 3 (Target 12): Height-5 Horn Pyramid `H_5` (`n_old = 21`, Thm G `D=7, e=2 ⇒ D*=13`, direct `R_8`) -/

def h5Old : Nat := (1 <<< 21) - 1
def h5Base : List Gen := [
  ⟨(⟨[0, 1], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 2], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 4], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 8], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 16], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[0, 32], by decide⟩ : BPoly), 1⟩,
  ⟨(⟨[3, 67], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[6, 134], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[12, 268], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[24, 536], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[48, 1072], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[192, 2240], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[384, 4480], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[768, 8960], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[1536, 17920], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[6144, 38912], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[12288, 77824], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[24576, 155648], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[98304, 360448], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[196608, 720896], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[786432, 1835008], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[1048576], by decide⟩ : BPoly), 1⟩
]
def h5P25 : Package := ⟨[⟨[(⟨[0, 256, 2048, 65536], by decide⟩ : BPoly), (⟨[0, 256, 512, 8192], by decide⟩ : BPoly), (⟨[0, 256, 8192], by decide⟩ : BPoly)], [[21, 22, 23]]⟩]⟩
def h5P25Gens : List Gen := [
  ⟨(⟨[0, 256, 2048, 65536, 2097152, 2097408, 2099200, 2162688, 4194304, 4194560, 4194816, 4195072, 4196352, 4196608, 4196864, 4202496, 4202752, 4204544, 4259840, 4260096, 4260352, 4268032, 8388608, 8388864, 8390656, 8390912, 8396800, 8397056, 8398848, 8454144, 8454400, 8462336], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 256, 512, 8192, 2097152, 2097408, 2097664, 2097920, 2099200, 2099456, 2099712, 2105344, 2105600, 2107392, 2162688, 2162944, 2163200, 2170880, 4194304, 4194560, 4194816, 4202496, 8388608, 8388864, 8389120, 8389376, 8396800, 8397312], by decide⟩ : BPoly), 3⟩,
  ⟨(⟨[0, 256, 8192, 2097152, 2097408, 2099200, 2099456, 2105344, 2105600, 2107392, 2162688, 2162944, 2170880, 4194304, 4194560, 4194816, 4195072, 4202496, 4203008, 8388608, 8388864, 8396800], by decide⟩ : BPoly), 3⟩
]
def h5Sigma : List (Nat × BPoly) := [(21, (⟨[2304, 8192, 65792], by decide⟩ : BPoly)), (22, (⟨[768, 2560, 66048], by decide⟩ : BPoly)), (23, (⟨[0], by decide⟩ : BPoly))]
def h5Ext7 : List (Nat × Nat × Nat) := [
  (0, 6, 135296), (0, 6, 137344), (0, 7, 135168), (0, 7, 139520), (0, 7, 196864), (0, 7, 137216), (0, 7, 200960), (0, 7, 205056),
  (0, 8, 16896), (0, 8, 131584), (0, 8, 139264), (0, 8, 196608), (0, 8, 25088), (0, 8, 139776), (0, 8, 147968), (0, 8, 197120),
  (0, 8, 137216), (0, 8, 143360), (0, 8, 204800), (0, 8, 2232832), (0, 8, 8524288), (0, 8, 156160), (0, 8, 205312), (0, 8, 145408),
  (0, 8, 2234368), (0, 8, 208896), (0, 8, 4337664), (0, 8, 8531968), (0, 8, 2297856), (0, 9, 1024), (0, 9, 16384), (0, 9, 131072),
  (0, 9, 17408), (0, 9, 132096), (0, 9, 135168), (0, 9, 24576), (0, 9, 139264), (0, 9, 147456), (0, 9, 196608), (0, 9, 148480),
  (0, 9, 155648), (0, 9, 204800), (0, 9, 2234368), (0, 9, 4337664), (0, 9, 8531968), (0, 9, 2297856), (0, 10, 0), (0, 10, 16384),
  (0, 10, 131072), (0, 10, 147456), (0, 11, 135168), (0, 12, 139264), (0, 12, 196608), (0, 12, 204800), (0, 13, 16384), (0, 13, 131072),
  (0, 13, 147456), (0, 13, 196608), (0, 13, 4329472), (0, 13, 4331520), (0, 13, 4395008), (0, 14, 0), (0, 14, 131072), (0, 15, 204800),
  (0, 15, 466944), (0, 16, 131072), (0, 16, 133120), (0, 16, 131456), (0, 16, 919552), (0, 17, 0), (0, 18, 145408), (0, 19, 276480),
  (0, 20, 145408), (0, 21, 931840), (1, 0, 135424), (1, 0, 143616), (1, 1, 135168), (1, 2, 135168), (1, 2, 135424), (0, 0, 135362),
  (0, 0, 135298), (0, 0, 137410), (0, 0, 137346), (0, 1, 135296), (0, 1, 137344), (0, 1, 135360), (0, 1, 137408), (0, 1, 135300),
  (0, 1, 135172), (0, 1, 137220), (0, 1, 137348), (0, 1, 205060), (0, 1, 139524), (0, 1, 196868), (0, 1, 139652), (0, 1, 196996),
  (0, 1, 201092), (0, 1, 205188), (0, 1, 200964), (0, 2, 135168), (0, 2, 137216), (0, 2, 139520), (0, 2, 196864), (0, 2, 205056),
  (0, 2, 200960), (0, 2, 135296), (0, 2, 137344), (0, 2, 145416), (0, 2, 16904), (0, 2, 131592), (0, 2, 8531976), (0, 2, 196616),
  (0, 2, 208904), (0, 2, 204808), (0, 2, 4337672), (0, 2, 139272), (0, 2, 143368), (0, 2, 139648), (0, 2, 196992), (0, 2, 201088),
  (0, 2, 205184), (0, 2, 2297864), (0, 2, 139528), (0, 2, 205064), (0, 2, 196872), (0, 2, 4337928), (0, 2, 8532232), (0, 2, 143624),
  (0, 2, 209160), (0, 2, 2298120), (0, 2, 147976), (0, 2, 197128), (0, 2, 25096), (0, 2, 139784), (0, 2, 156168), (0, 2, 205320),
  (0, 2, 2232840), (0, 2, 8524296), (0, 2, 140040), (0, 2, 156424), (0, 2, 205576), (0, 2, 25352), (0, 2, 17160), (0, 2, 131848),
  (0, 2, 148232), (0, 2, 197384), (0, 2, 2233096), (0, 2, 8524552), (0, 2, 2234376), (0, 2, 137224), (0, 2, 137480), (0, 2, 2234632),
  (0, 2, 145672), (0, 3, 145408), (0, 3, 16896), (0, 3, 8531968), (0, 3, 196608), (0, 3, 131584), (0, 3, 208896), (0, 3, 204800),
  (0, 3, 4337664), (0, 3, 139264), (0, 3, 143360), (0, 3, 2297856), (0, 3, 132624), (0, 3, 139520), (0, 3, 205056), (0, 3, 196864),
  (0, 3, 4337920), (0, 3, 139792), (0, 3, 156176), (0, 3, 205328), (0, 3, 197136), (0, 3, 4338192), (0, 3, 8532496), (0, 3, 1552),
  (0, 3, 131600), (0, 3, 16912), (0, 3, 147968), (0, 3, 197120), (0, 3, 205568), (0, 3, 25344), (0, 3, 17936), (0, 3, 149008),
  (0, 3, 140032), (0, 3, 156416), (0, 3, 205312), (0, 3, 17152), (0, 3, 2234896), (0, 3, 8531984), (0, 3, 24592), (0, 3, 155664),
  (0, 3, 8532224), (0, 3, 143616), (0, 3, 197376), (0, 3, 2234368), (0, 3, 137216), (0, 3, 145664), (0, 3, 137472), (0, 3, 148224),
  (0, 3, 2234624), (0, 3, 2233088), (0, 3, 4337680), (0, 3, 16400), (0, 3, 131088), (0, 3, 196624), (0, 3, 147472), (0, 3, 2297872),
  (0, 3, 135184), (0, 3, 204816), (0, 3, 139280), (0, 3, 2232832), (0, 3, 8524288), (0, 3, 2234384), (0, 3, 8524544), (0, 3, 139776),
  (0, 3, 147984), (0, 3, 25104), (0, 3, 135696), (0, 3, 2298384), (0, 3, 25088), (0, 3, 156160), (0, 3, 1040), (0, 3, 17424),
  (0, 3, 148496), (0, 3, 132112), (0, 3, 2298112), (0, 3, 209152), (0, 3, 131840), (0, 4, 132608), (0, 4, 139776), (0, 4, 197120),
  (0, 4, 205312), (0, 4, 156160), (0, 4, 4338176), (0, 4, 8532480), (0, 4, 1536), (0, 4, 131584), (0, 4, 16896), (0, 4, 155648),
  (0, 4, 131072), (0, 4, 135168), (0, 4, 139264), (0, 4, 147968), (0, 4, 25088), (0, 4, 8531968), (0, 4, 4337664), (0, 4, 135680),
  (0, 4, 16384), (0, 4, 147456), (0, 4, 2298368), (0, 4, 24576), (0, 4, 17440), (0, 4, 132128), (0, 4, 32), (0, 4, 1056),
  (0, 4, 16416), (0, 4, 148512), (0, 4, 1024), (0, 4, 17408), (0, 4, 148480), (0, 4, 132096), (0, 4, 131104), (0, 4, 147488),
  (0, 4, 17920), (0, 4, 148992), (0, 4, 2234368), (0, 4, 196608), (0, 4, 2297856), (0, 4, 204800), (0, 4, 2234880), (0, 5, 17408),
  (0, 5, 132096), (0, 5, 16384), (0, 5, 0), (0, 5, 1024), (0, 5, 148480), (0, 5, 131072), (0, 5, 147456)
]
def h5Ns8 : List (Nat × Nat × Nat) := [
  (0, 10, 0), (0, 10, 16384), (0, 10, 131072), (0, 10, 147456), (0, 11, 135168), (0, 12, 139264), (0, 12, 196608), (0, 12, 204800),
  (0, 13, 16384), (0, 13, 131072), (0, 13, 135936), (0, 13, 137984), (0, 13, 147456), (0, 13, 196608), (0, 13, 201472), (0, 14, 0),
  (0, 14, 131072), (0, 15, 204800), (0, 15, 466944), (0, 16, 131072), (0, 16, 131456), (0, 16, 133120), (0, 16, 919552), (0, 17, 0),
  (0, 18, 145408), (0, 19, 276480), (0, 20, 145408), (0, 6, 135296), (0, 6, 137344), (0, 7, 135168), (0, 7, 137216), (0, 7, 139520),
  (0, 7, 196864), (0, 7, 200960), (0, 7, 205056), (0, 8, 16896), (0, 8, 25088), (0, 8, 131584), (0, 8, 135680), (0, 8, 137216),
  (0, 8, 137472), (0, 8, 137984), (0, 8, 139264), (0, 8, 139776), (0, 8, 143872), (0, 8, 144128), (0, 8, 145920), (0, 8, 147968),
  (0, 8, 156160), (0, 8, 196608), (0, 8, 197120), (0, 8, 200960), (0, 8, 201472), (0, 8, 204800), (0, 8, 205312), (0, 8, 209408),
  (0, 9, 1024), (0, 9, 16384), (0, 9, 17408), (0, 9, 24576), (0, 9, 131072), (0, 9, 132096), (0, 9, 135168), (0, 9, 137472),
  (0, 9, 139264), (0, 9, 143360), (0, 9, 144128), (0, 9, 145408), (0, 9, 145920), (0, 9, 147456), (0, 9, 148480), (0, 9, 155648),
  (0, 9, 196608), (0, 9, 200960), (0, 9, 204800), (0, 9, 208896), (0, 9, 209408), (0, 21, 931840), (0, 0, 135298), (0, 0, 135362),
  (0, 0, 137346), (0, 0, 137410), (0, 1, 135172), (0, 1, 135296), (0, 1, 135300), (0, 1, 135360), (0, 1, 137220), (0, 1, 137344),
  (0, 1, 137348), (0, 1, 137408), (0, 1, 139524), (0, 1, 139652), (0, 1, 196868), (0, 1, 196996), (0, 1, 200964), (0, 1, 201092),
  (0, 1, 205060), (0, 1, 205188), (0, 2, 16904), (0, 2, 17160), (0, 2, 25096), (0, 2, 25352), (0, 2, 131592), (0, 2, 131848),
  (0, 2, 135168), (0, 2, 135296), (0, 2, 135688), (0, 2, 135944), (0, 2, 137216), (0, 2, 137224), (0, 2, 137344), (0, 2, 137480),
  (0, 2, 139272), (0, 2, 139520), (0, 2, 139528), (0, 2, 139648), (0, 2, 139784), (0, 2, 140040), (0, 2, 143880), (0, 2, 144136),
  (0, 2, 145928), (0, 2, 146184), (0, 2, 147976), (0, 2, 148232), (0, 2, 156168), (0, 2, 156424), (0, 2, 196616), (0, 2, 196864),
  (0, 2, 196872), (0, 2, 196992), (0, 2, 197128), (0, 2, 197384), (0, 2, 200960), (0, 2, 201088), (0, 2, 204808), (0, 2, 205056),
  (0, 2, 205064), (0, 2, 205184), (0, 2, 205320), (0, 2, 205576), (0, 2, 209416), (0, 2, 209672), (0, 3, 1040), (0, 3, 1552),
  (0, 3, 16400), (0, 3, 16896), (0, 3, 16912), (0, 3, 17152), (0, 3, 17424), (0, 3, 17936), (0, 3, 24592), (0, 3, 25088),
  (0, 3, 25104), (0, 3, 25344), (0, 3, 131088), (0, 3, 131584), (0, 3, 131600), (0, 3, 131840), (0, 3, 132112), (0, 3, 132624),
  (0, 3, 135184), (0, 3, 135680), (0, 3, 135696), (0, 3, 135936), (0, 3, 137216), (0, 3, 137472), (0, 3, 137488), (0, 3, 138000),
  (0, 3, 139264), (0, 3, 139280), (0, 3, 139520), (0, 3, 139776), (0, 3, 139792), (0, 3, 140032), (0, 3, 143376), (0, 3, 143872),
  (0, 3, 143888), (0, 3, 144128), (0, 3, 145424), (0, 3, 145920), (0, 3, 145936), (0, 3, 146176), (0, 3, 147472), (0, 3, 147968),
  (0, 3, 147984), (0, 3, 148224), (0, 3, 148496), (0, 3, 149008), (0, 3, 155664), (0, 3, 156160), (0, 3, 156176), (0, 3, 156416),
  (0, 3, 196608), (0, 3, 196624), (0, 3, 196864), (0, 3, 197120), (0, 3, 197136), (0, 3, 197376), (0, 3, 200976), (0, 3, 201488),
  (0, 3, 204800), (0, 3, 204816), (0, 3, 205056), (0, 3, 205312), (0, 3, 205328), (0, 3, 205568), (0, 3, 208912), (0, 3, 209408),
  (0, 3, 209424), (0, 3, 209664), (0, 4, 32), (0, 4, 1024), (0, 4, 1056), (0, 4, 1536), (0, 4, 16384), (0, 4, 16416),
  (0, 4, 16896), (0, 4, 17408), (0, 4, 17440), (0, 4, 17920), (0, 4, 24576), (0, 4, 25088), (0, 4, 131072), (0, 4, 131104),
  (0, 4, 131584), (0, 4, 132096), (0, 4, 132128), (0, 4, 132608), (0, 4, 135168), (0, 4, 135680), (0, 4, 137472), (0, 4, 137984),
  (0, 4, 139264), (0, 4, 139776), (0, 4, 143360), (0, 4, 143872), (0, 4, 145408), (0, 4, 145920), (0, 4, 147456), (0, 4, 147488),
  (0, 4, 147968), (0, 4, 148480), (0, 4, 148512), (0, 4, 148992), (0, 4, 155648), (0, 4, 156160), (0, 4, 196608), (0, 4, 197120),
  (0, 4, 200960), (0, 4, 201472), (0, 4, 204800), (0, 4, 205312), (0, 4, 208896), (0, 4, 209408), (0, 5, 0), (0, 5, 1024),
  (0, 5, 16384), (0, 5, 17408), (0, 5, 131072), (0, 5, 132096), (0, 5, 147456), (0, 5, 148480)
]

theorem h5_p25_gens_eq : h5P25.gensFast 24 = h5P25Gens := by decide
set_option maxRecDepth 2048 in
theorem h5_ext7_ok : checkPartEq 24 h5Old 7 h5Base h5P25 h5P25Gens h5Ext7 BPoly.one = true := by decide
theorem h5_sigma_ok : checkIsCompletion 24 21 2 h5P25 h5Sigma = true := by decide
set_option maxRecDepth 2048 in
theorem h5_ns8_ok : checkPartEq 24 h5Old 8 h5Base Package.empty [] h5Ns8 BPoly.one = true := by decide

theorem horn_pyramid_h5_completion_floor_certificate :
    HasExtRefutation h5Old 7 h5Base h5P25 ∧
    IsCompletion h5Old 2 h5P25 (sigmaOf h5Sigma) ∧
    R h5Old 13 h5Base BPoly.one ∧
    R h5Old 8 h5Base BPoly.one := by
  have hext : HasExtRefutation h5Old 7 h5Base h5P25 := checkPartEq_sound h5_p25_gens_eq h5_ext7_ok
  have hsig : IsCompletion h5Old 2 h5P25 (sigmaOf h5Sigma) := checkIsCompletion_sound h5_sigma_ok
  have hF : ∀ f ∈ h5Base, f.poly.VarsIn h5Old := fun f hf m hm =>
    List.all_eq_true.mp (List.all_eq_true.mp (by decide : h5Base.all (fun g => g.poly.terms.all fun n => subMask n h5Old) = true) f hf) m hm
  have hcF : ∀ f ∈ h5Base, f.poly ≠ BPoly.zero → 1 ≤ f.charge := fun f hf _ =>
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : h5Base.all (fun g => decide (1 ≤ g.charge)) = true) f hf)
  have hR13 : R h5Old 13 h5Base BPoly.one := completionFloor (cF := 1) hF hcF (by decide) hsig hext
  have hR8 : R h5Old 8 h5Base BPoly.one := by
    have h := checkPartEq_sound (E := Package.empty) (eg := []) rfl h5_ns8_ok
    exact (R_eq_Wext_empty h5Old 8 h5Base BPoly.one).mpr h.1
  exact ⟨hext, hsig, hR13, hR8⟩

end EnsFoundationsF2Certified
