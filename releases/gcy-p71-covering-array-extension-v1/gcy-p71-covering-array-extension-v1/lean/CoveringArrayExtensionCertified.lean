/-
  CoveringArrayExtensionCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 formal core for `gcy-p71-covering-array-extension-v1`.
  Author: Sonny

  Zero Mathlib imports (Lean 4.34.1 Init only), `-DwarningAsError=true`, `0 sorry`, `0 admit`,
  `0 native_decide`, `0` custom axioms, `trustLevel = 0` kernel replay.
  Axiom summary (verified live by CheckReplay.lean and verify_bundle.py):
  Zero `Classical.choice`; 12 targets `[propext, Quot.sound]` (0 targets `[]`, 0 targets `[propext]`).
-/

set_option autoImplicit false

namespace CoveringArrayExtensionCertified

-- ============================================================================
-- Section 0: Constructive Finite-Mask & Combinatorial Primitives on `Fin n`
-- ============================================================================

abbrev Mask (n : Nat) := Fin n → Bool

def SameMask {n : Nat} (A B : Mask n) : Prop :=
  ∀ i : Fin n, A i = B i

def SubMask {n : Nat} (A B : Mask n) : Prop :=
  ∀ i : Fin n, A i = true → B i = true

def NonemptyMask {n : Nat} (A : Mask n) : Prop :=
  ∃ i : Fin n, A i = true

def emptyMask (n : Nat) : Mask n := fun _ => false

def complMask {n : Nat} (A : Mask n) : Mask n := fun i => !A i

def insertMask {n : Nat} (A : Mask n) (j : Fin n) : Mask n :=
  fun i => if i = j then true else A i

def eraseMask {n : Nat} (A : Mask n) (j : Fin n) : Mask n :=
  fun i => if i = j then false else A i

def singleMask {n : Nat} (j : Fin n) : Mask n :=
  fun i => decide (i = j)

def pairMask {n : Nat} (a b : Fin n) : Mask n :=
  fun i => decide (i = a) || decide (i = b)

def tripleMask {n : Nat} (a b c : Fin n) : Mask n :=
  fun i => decide (i = a) || decide (i = b) || decide (i = c)

def unionMask {n : Nat} (A B : Mask n) : Mask n :=
  fun i => A i || B i

theorem fin_beq_self {n : Nat} (a : Fin n) : (a == a) = true :=
  decide_eq_true rfl

theorem fin_beq_iff {n : Nat} (a b : Fin n) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem nat_beq_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, decide_eq_true⟩

def finAllAux : (m : Nat) → (∀ i : Nat, i < m → Bool) → Bool
  | 0, _ => true
  | m + 1, f => finAllAux m (fun i hi => f i (Nat.lt_succ_of_lt hi)) && f m (Nat.lt_succ_self m)

def finAll {n : Nat} (p : Fin n → Bool) : Bool :=
  finAllAux n (fun i hi => p ⟨i, hi⟩)

def finAnyAux : (m : Nat) → (∀ i : Nat, i < m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => finAnyAux m (fun i hi => f i (Nat.lt_succ_of_lt hi)) || f m (Nat.lt_succ_self m)

def finAny {n : Nat} (p : Fin n → Bool) : Bool :=
  finAnyAux n (fun i hi => p ⟨i, hi⟩)

theorem finAllAux_eq_true (m : Nat) (f : ∀ i : Nat, i < m → Bool) :
    finAllAux m f = true ↔ ∀ i (hi : i < m), f i hi = true := by
  induction m with
  | zero =>
    constructor
    · intro _ i hi; exact False.elim (Nat.not_lt_zero i hi)
    · intro _; rfl
  | succ m ih =>
    simp only [finAllAux, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hlt : i < m
      · exact h1 i hlt
      · have heq : i = m := by omega
        subst heq; exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩

theorem finAll_eq_true {n : Nat} (p : Fin n → Bool) :
    finAll p = true ↔ ∀ i : Fin n, p i = true := by
  unfold finAll
  rw [finAllAux_eq_true]
  constructor
  · intro h ⟨i, hi⟩; exact h i hi
  · intro h i hi; exact h ⟨i, hi⟩

theorem finAnyAux_eq_true (m : Nat) (f : ∀ i : Nat, i < m → Bool) :
    finAnyAux m f = true ↔ ∃ i, ∃ hi : i < m, f i hi = true := by
  induction m with
  | zero =>
    constructor
    · intro h; simp [finAnyAux] at h
    · rintro ⟨i, hi, _⟩; exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    simp only [finAnyAux, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨m, Nat.lt_succ_self m, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hlt : i < m
      · exact Or.inl ⟨i, hlt, h⟩
      · have heq : i = m := by omega
        subst heq; exact Or.inr h

theorem finAny_eq_true {n : Nat} (p : Fin n → Bool) :
    finAny p = true ↔ ∃ i : Fin n, p i = true := by
  unfold finAny
  rw [finAnyAux_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨⟨i, hi⟩, h⟩
  · rintro ⟨⟨i, hi⟩, h⟩; exact ⟨i, hi, h⟩

theorem finAny_eq_false {n : Nat} (p : Fin n → Bool) :
    finAny p = false ↔ ∀ i : Fin n, p i = false := by
  constructor
  · intro h i
    cases hp : p i
    · rfl
    · have : finAny p = true := (finAny_eq_true p).mpr ⟨i, hp⟩
      rw [h] at this; cases this
  · intro h
    cases ha : finAny p
    · rfl
    · obtain ⟨i, hi⟩ := (finAny_eq_true p).mp ha
      rw [h i] at hi; cases hi

theorem exists_of_not_forall_fin {n : Nat} (p : Fin n → Bool)
    (h : ¬ ∀ i : Fin n, p i = true) : ∃ i : Fin n, p i = false := by
  cases ha : finAll p
  · cases h2 : finAny (fun i => !p i)
    · have hfalse := (finAny_eq_false _).mp h2
      have hall : ∀ i, p i = true := by
        intro i
        have hi := hfalse i
        cases hp : p i <;> simp_all
      exact False.elim (h hall)
    · obtain ⟨i, hi⟩ := (finAny_eq_true _).mp h2
      cases hp : p i
      · exact ⟨i, hp⟩
      · rw [hp] at hi; cases hi
  · exact False.elim (h ((finAll_eq_true p).mp ha))

def sameMaskBool {n : Nat} (A B : Mask n) : Bool :=
  finAll (fun i => A i == B i)

theorem sameMaskBool_eq_true {n : Nat} (A B : Mask n) :
    sameMaskBool A B = true ↔ SameMask A B := by
  unfold sameMaskBool SameMask
  rw [finAll_eq_true]
  constructor
  · intro h i; exact beq_iff_eq.mp (h i)
  · intro h i; exact beq_iff_eq.mpr (h i)

def subMaskBool {n : Nat} (A B : Mask n) : Bool :=
  finAll (fun i => !A i || B i)

theorem subMaskBool_eq_true {n : Nat} (A B : Mask n) :
    subMaskBool A B = true ↔ SubMask A B := by
  unfold subMaskBool SubMask
  rw [finAll_eq_true]
  constructor
  · intro h i ha
    have hi := h i
    rw [ha] at hi; simpa using hi
  · intro h i
    cases ha : A i
    · rfl
    · simp [h i ha]

theorem exists_not_subMask {n : Nat} (A B : Mask n) (h : ¬ SubMask A B) :
    ∃ i : Fin n, A i = true ∧ B i = false := by
  have h1 : ¬ ∀ i : Fin n, (!A i || B i) = true := by
    intro hall
    apply h
    intro i ha
    have hi := hall i
    rw [ha] at hi; simpa using hi
  obtain ⟨i, hi⟩ := exists_of_not_forall_fin (fun i => !A i || B i) h1
  cases ha : A i <;> cases hb : B i
  · rw [ha] at hi; cases hi
  · rw [ha] at hi; cases hi
  · exact ⟨i, ha, hb⟩
  · rw [ha, hb] at hi; cases hi

def countAux : (m : Nat) → (∀ i : Nat, i < m → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => countAux m (fun i hi => f i (Nat.lt_succ_of_lt hi)) + if f m (Nat.lt_succ_self m) then 1 else 0

def cardMask {n : Nat} (S : Mask n) : Nat :=
  countAux n (fun i hi => S ⟨i, hi⟩)

theorem countAux_le (m : Nat) (f : ∀ i : Nat, i < m → Bool) :
    countAux m f ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [countAux]
    have h1 := ih (fun i hi => f i (Nat.lt_succ_of_lt hi))
    cases f m (Nat.lt_succ_self m) <;> simp <;> omega

theorem cardMask_le {n : Nat} (S : Mask n) : cardMask S ≤ n :=
  countAux_le n _

theorem countAux_congr (m : Nat) (f g : ∀ i : Nat, i < m → Bool)
    (h : ∀ i hi, f i hi = g i hi) : countAux m f = countAux m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [countAux]
    rw [ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) (fun i hi => g i (Nat.lt_succ_of_lt hi))
      (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem cardMask_congr {n : Nat} {A B : Mask n} (h : SameMask A B) :
    cardMask A = cardMask B :=
  countAux_congr n _ _ (fun i hi => h ⟨i, hi⟩)

theorem countAux_mono (m : Nat) (f g : ∀ i : Nat, i < m → Bool)
    (h : ∀ i hi, f i hi = true → g i hi = true) : countAux m f ≤ countAux m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [countAux]
    have h1 := ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) (fun i hi => g i (Nat.lt_succ_of_lt hi))
      (fun i hi hf => h i (Nat.lt_succ_of_lt hi) hf)
    cases hfm : f m (Nat.lt_succ_self m)
    · cases g m (Nat.lt_succ_self m) <;> simp <;> omega
    · have hgm := h m (Nat.lt_succ_self m) hfm
      rw [hgm]; simp; omega

theorem cardMask_mono {n : Nat} {A B : Mask n} (h : SubMask A B) :
    cardMask A ≤ cardMask B :=
  countAux_mono n _ _ (fun i hi ha => h ⟨i, hi⟩ ha)

theorem countAux_lt_of_witness (m : Nat) (f g : ∀ i : Nat, i < m → Bool)
    (h : ∀ i hi, f i hi = true → g i hi = true)
    (w : Nat) (hw : w < m) (hfw : f w hw = false) (hgw : g w hw = true) :
    countAux m f < countAux m g := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero w hw)
  | succ m ih =>
    simp only [countAux]
    by_cases hlt : w < m
    · have h1 := ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) (fun i hi => g i (Nat.lt_succ_of_lt hi))
        (fun i hi hf => h i (Nat.lt_succ_of_lt hi) hf) hlt hfw hgw
      cases hfm : f m (Nat.lt_succ_self m)
      · cases g m (Nat.lt_succ_self m) <;> simp <;> omega
      · have hgm := h m (Nat.lt_succ_self m) hfm
        rw [hgm]; simp; omega
    · have heq : w = m := by omega
      subst heq
      have h1 := countAux_mono w (fun i hi => f i (Nat.lt_succ_of_lt hi))
        (fun i hi => g i (Nat.lt_succ_of_lt hi)) (fun i hi hf => h i (Nat.lt_succ_of_lt hi) hf)
      rw [hfw, hgw]; simp; omega

theorem cardMask_lt_of_witness {n : Nat} {A B : Mask n} (h : SubMask A B)
    (w : Fin n) (hAw : A w = false) (hBw : B w = true) :
    cardMask A < cardMask B :=
  countAux_lt_of_witness n _ _ (fun i hi ha => h ⟨i, hi⟩ ha) w.val w.isLt hAw hBw

theorem countAux_add_update (m : Nat) (f : ∀ i : Nat, i < m → Bool)
    (j : Nat) (hj : j < m) (hfj : f j hj = false) :
    countAux m (fun i hi => if i = j then true else f i hi) = countAux m f + 1 := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    simp only [countAux]
    by_cases hlt : j < m
    · have hne : ¬ (m = j) := by omega
      simp only [hne, ↓reduceIte]
      have h1 := ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) hlt hfj
      omega
    · have heq : j = m := by omega
      subst heq
      simp only [↓reduceIte, hfj]
      have hcongr : countAux j (fun i hi => if i = j then true else f i (Nat.lt_succ_of_lt hi)) =
          countAux j (fun i hi => f i (Nat.lt_succ_of_lt hi)) := by
        apply countAux_congr
        intro i hi
        have hne : i ≠ j := by omega
        simp [hne]
      rw [hcongr]; simp

theorem cardMask_insert_of_false {n : Nat} (A : Mask n) (j : Fin n) (h : A j = false) :
    cardMask (insertMask A j) = cardMask A + 1 := by
  have heq : cardMask (insertMask A j) =
      countAux n (fun i hi => if i = j.val then true else A ⟨i, hi⟩) := by
    apply countAux_congr
    intro i hi
    unfold insertMask
    by_cases h1 : (⟨i, hi⟩ : Fin n) = j
    · have h2 : i = j.val := congrArg Fin.val h1
      simp [h2]
    · have h2 : i ≠ j.val := fun he => h1 (Fin.ext he)
      simp [h1, h2]
  rw [heq]
  exact countAux_add_update n (fun i hi => A ⟨i, hi⟩) j.val j.isLt h

theorem cardMask_erase_of_true {n : Nat} (A : Mask n) (j : Fin n) (h : A j = true) :
    cardMask (eraseMask A j) + 1 = cardMask A := by
  have h1 : SameMask (insertMask (eraseMask A j) j) A := by
    intro i
    unfold insertMask eraseMask
    by_cases hij : i = j
    · subst hij; simp [h]
    · simp [hij]
  have h2 : eraseMask A j j = false := by simp [eraseMask]
  rw [← cardMask_insert_of_false (eraseMask A j) j h2]
  exact cardMask_congr h1

theorem cardMask_empty (n : Nat) : cardMask (emptyMask n) = 0 := by
  have aux : ∀ m : Nat, countAux m (fun _ _ => false) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [countAux, ih]
  exact aux n

theorem cardMask_single {n : Nat} (j : Fin n) : cardMask (singleMask j) = 1 := by
  have h1 : SameMask (singleMask j) (insertMask (emptyMask n) j) := by
    intro i
    unfold singleMask insertMask emptyMask
    by_cases hij : i = j <;> simp [hij]
  rw [cardMask_congr h1, cardMask_insert_of_false (emptyMask n) j rfl, cardMask_empty]

theorem cardMask_pair {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    cardMask (pairMask a b) = 2 := by
  have h1 : SameMask (pairMask a b) (insertMask (singleMask b) a) := by
    intro i
    unfold pairMask insertMask singleMask
    by_cases hia : i = a <;> by_cases hib : i = b <;> simp_all
  have h2 : singleMask b a = false := by
    unfold singleMask; simp [hab]
  rw [cardMask_congr h1, cardMask_insert_of_false _ a h2, cardMask_single]

theorem cardMask_triple {n : Nat} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cardMask (tripleMask a b c) = 3 := by
  have h1 : SameMask (tripleMask a b c) (insertMask (pairMask b c) a) := by
    intro i
    unfold tripleMask insertMask pairMask
    by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hic : i = c <;> simp_all
  have h2 : pairMask b c a = false := by
    unfold pairMask; simp [hab, hac]
  rw [cardMask_congr h1, cardMask_insert_of_false _ a h2, cardMask_pair b c hbc]

theorem cardMask_union_le {n : Nat} (A B : Mask n) :
    cardMask (unionMask A B) ≤ cardMask A + cardMask B := by
  have aux : ∀ (m : Nat) (f g : ∀ i : Nat, i < m → Bool),
      countAux m (fun i hi => f i hi || g i hi) ≤ countAux m f + countAux m g := by
    intro m f g
    induction m with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      simp only [countAux]
      have h1 := ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) (fun i hi => g i (Nat.lt_succ_of_lt hi))
      have hbit : ∀ a b : Bool, (if (a || b) then 1 else 0) ≤ (if a then 1 else 0) + (if b then 1 else 0) := by
        decide
      have h2 := hbit (f m (Nat.lt_succ_self m)) (g m (Nat.lt_succ_self m))
      omega
  exact aux n (fun i hi => A ⟨i, hi⟩) (fun i hi => B ⟨i, hi⟩)

theorem cardMask_pos_iff {n : Nat} (S : Mask n) :
    0 < cardMask S ↔ NonemptyMask S := by
  constructor
  · intro hpos
    cases ha : finAny S
    · have h0 : SameMask S (emptyMask n) := (finAny_eq_false S).mp ha
      have hc : cardMask S = 0 := (cardMask_congr h0).trans (cardMask_empty n)
      exact False.elim (by omega)
    · exact (finAny_eq_true S).mp ha
  · rintro ⟨w, hw⟩
    have hlt := cardMask_lt_of_witness (A := emptyMask n) (B := S)
      (fun i h => by cases h) w rfl hw
    rw [cardMask_empty] at hlt
    exact hlt

theorem exists_false_of_cardMask_lt {n : Nat} (S : Mask n) (h : cardMask S < n) :
    ∃ j : Fin n, S j = false := by
  apply exists_of_not_forall_fin S
  intro hall
  have hfull : ∀ m (f : ∀ i : Nat, i < m → Bool), (∀ i hi, f i hi = true) → countAux m f = m := by
    intro m f hf
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [countAux]
      rw [ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) (fun i hi => hf i (Nat.lt_succ_of_lt hi)),
          hf m (Nat.lt_succ_self m)]
      rfl
  have hc : cardMask S = n := hfull n _ (fun i hi => hall ⟨i, hi⟩)
  omega

theorem exists_superset_cardMask {n : Nat} (S : Mask n) {t : Nat}
    (hSt : cardMask S ≤ t) (htn : t ≤ n) :
    ∃ T : Mask n, SubMask S T ∧ cardMask T = t := by
  have step : ∀ d : Nat, ∀ A : Mask n, cardMask A + d = t →
      ∃ T : Mask n, SubMask A T ∧ cardMask T = t := by
    intro d
    induction d with
    | zero =>
      intro A hA
      exact ⟨A, fun _ h => h, by omega⟩
    | succ d ih =>
      intro A hA
      have hlt : cardMask A < n := by omega
      obtain ⟨j, hj⟩ := exists_false_of_cardMask_lt A hlt
      let A' := insertMask A j
      have hcard' : cardMask A' = cardMask A + 1 := cardMask_insert_of_false A j hj
      obtain ⟨T, hAT, hT⟩ := ih A' (by omega)
      refine ⟨T, ?_, hT⟩
      intro i hi
      apply hAT i
      unfold A' insertMask
      by_cases hij : i = j <;> simp [hij, hi]
  exact step (t - cardMask S) S (by omega)

-- Constructive universal quantifier over all masks `Fin n → Bool` (zero Classical.choice)
def forallMask : (n : Nat) → (Mask n → Bool) → Bool
  | 0, P => P (fun i => Fin.elim0 i)
  | n + 1, P =>
    forallMask n (fun f => P (fun i => if h : i.val < n then f ⟨i.val, h⟩ else false)) &&
    forallMask n (fun f => P (fun i => if h : i.val < n then f ⟨i.val, h⟩ else true))

theorem forallMask_eq_true (n : Nat) (P : Mask n → Bool) :
    forallMask n P = true ↔ ∀ f : Mask n, P f = true := by
  induction n with
  | zero =>
    constructor
    · intro h f
      have heq : f = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
      rw [heq]; exact h
    · intro h; exact h _
  | succ n ih =>
    simp only [forallMask, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hf, ht⟩ f
      let g : Mask n := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      cases hlast : f ⟨n, Nat.lt_succ_self n⟩
      · have hfeq : f = (fun i : Fin (n + 1) => if h : i.val < n then g ⟨i.val, h⟩ else false) := by
          funext ⟨i, hi⟩
          by_cases hlt : i < n
          · simp [g, hlt]
          · have heq : i = n := by omega
            subst heq; simp [hlast]
        rw [hfeq]; exact hf g
      · have hfeq : f = (fun i : Fin (n + 1) => if h : i.val < n then g ⟨i.val, h⟩ else true) := by
          funext ⟨i, hi⟩
          by_cases hlt : i < n
          · simp [g, hlt]
          · have heq : i = n := by omega
            subst heq; simp [hlast]
        rw [hfeq]; exact ht g
    · intro h
      exact ⟨fun g => h _, fun g => h _⟩

theorem existsMask_of_not_forall (n : Nat) (P : Mask n → Bool)
    (h : ¬ ∀ f : Mask n, P f = true) : ∃ f : Mask n, P f = false := by
  induction n with
  | zero =>
    cases h0 : P (fun i => Fin.elim0 i)
    · exact ⟨fun i => Fin.elim0 i, h0⟩
    · apply False.elim (h _)
      intro f
      have heq : f = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
      rw [heq]; exact h0
  | succ n ih =>
    let Pf : Mask n → Bool := fun g => P (fun i => if h : i.val < n then g ⟨i.val, h⟩ else false)
    let Pt : Mask n → Bool := fun g => P (fun i => if h : i.val < n then g ⟨i.val, h⟩ else true)
    cases hbf : forallMask n Pf
    · have hnf : ¬ ∀ g, Pf g = true := fun ha => by
        rw [(forallMask_eq_true n Pf).mpr ha] at hbf; cases hbf
      obtain ⟨g, hg⟩ := ih Pf hnf
      exact ⟨_, hg⟩
    · cases hbt : forallMask n Pt
      · have hnt : ¬ ∀ g, Pt g = true := fun ha => by
          rw [(forallMask_eq_true n Pt).mpr ha] at hbt; cases hbt
        obtain ⟨g, hg⟩ := ih Pt hnt
        exact ⟨_, hg⟩
      · have hall : forallMask (n + 1) P = true := by simp [forallMask, Pf, Pt, hbf, hbt]
        exact False.elim (h ((forallMask_eq_true (n + 1) P).mp hall))

-- Constructive encoding of `Mask n` into `Nat < 2^n` (for width bound `k ≤ 2^(N-1)`)
def maskToNatAux : (m : Nat) → (∀ i : Nat, i < m → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => 2 * maskToNatAux m (fun i hi => f i (Nat.lt_succ_of_lt hi)) +
      if f m (Nat.lt_succ_self m) then 1 else 0

def maskToNat {n : Nat} (f : Mask n) : Nat :=
  maskToNatAux n (fun i hi => f ⟨i, hi⟩)

theorem maskToNatAux_lt (m : Nat) (f : ∀ i : Nat, i < m → Bool) :
    maskToNatAux m f < 2 ^ m := by
  induction m with
  | zero => simp [maskToNatAux]
  | succ m ih =>
    simp only [maskToNatAux, Nat.pow_succ]
    have h1 := ih (fun i hi => f i (Nat.lt_succ_of_lt hi))
    cases f m (Nat.lt_succ_self m) <;> simp <;> omega

theorem maskToNat_lt {n : Nat} (f : Mask n) : maskToNat f < 2 ^ n :=
  maskToNatAux_lt n _

theorem maskToNatAux_inj (m : Nat) (f g : ∀ i : Nat, i < m → Bool)
    (heq : maskToNatAux m f = maskToNatAux m g) : ∀ i hi, f i hi = g i hi := by
  induction m with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    simp only [maskToNatAux] at heq
    have hlast : f m (Nat.lt_succ_self m) = g m (Nat.lt_succ_self m) := by
      cases hf : f m (Nat.lt_succ_self m) <;> cases hg : g m (Nat.lt_succ_self m) <;>
        simp [hf, hg] at heq <;> first | rfl | omega
    have hpre : maskToNatAux m (fun i hi => f i (Nat.lt_succ_of_lt hi)) =
        maskToNatAux m (fun i hi => g i (Nat.lt_succ_of_lt hi)) := by
      rw [hlast] at heq; omega
    have ih' := ih _ _ hpre
    intro i hi
    by_cases hlt : i < m
    · exact ih' i hlt
    · have h1 : i = m := by omega
      subst h1; exact hlast

theorem maskToNat_inj {n : Nat} {f g : Mask n} (h : maskToNat f = maskToNat g) :
    SameMask f g :=
  fun ⟨i, hi⟩ => maskToNatAux_inj n _ _ h i hi

-- Constructive pigeonhole: injective map `Fin k → Fin m` implies `k ≤ m`
theorem fin_card_le_of_inj {k m : Nat} (f : Fin k → Fin m)
    (hinj : ∀ a b, f a = f b → a = b) : k ≤ m := by
  induction k generalizing m with
  | zero => exact Nat.zero_le m
  | succ k ih =>
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ k⟩)
    | succ m =>
      let lastVal := f ⟨k, Nat.lt_succ_self k⟩
      let g : Fin k → Fin m := fun i =>
        let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : fi.val < lastVal.val then
          ⟨fi.val, by omega⟩
        else if hgt : lastVal.val < fi.val then
          ⟨fi.val - 1, by omega⟩
        else
          ⟨0, by
            have heq : fi = lastVal := Fin.ext (by omega)
            have hcontra := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨k, Nat.lt_succ_self k⟩ heq
            have : i.val = k := congrArg Fin.val hcontra
            omega⟩
      have hne : ∀ i : Fin k, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ lastVal := by
        intro i heq
        have h1 := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨k, Nat.lt_succ_self k⟩ heq
        have h2 : i.val = k := congrArg Fin.val h1
        omega
      have hginj : ∀ a b : Fin k, g a = g b → a = b := by
        intro a b hab
        have hval : (g a).val = (g b).val := congrArg Fin.val hab
        have hna := hne a
        have hnb := hne b
        let fa := f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
        let fb := f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
        have hfa_ne : fa.val ≠ lastVal.val := fun he => hna (Fin.ext he)
        have hfb_ne : fb.val ≠ lastVal.val := fun he => hnb (Fin.ext he)
        have hfab : fa.val = fb.val := by
          have hgval : ∀ i : Fin k,
              (g i).val = if (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < lastVal.val then
                (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
              else
                (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 := by
            intro i
            have hni : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ lastVal.val :=
              fun he => hne i (Fin.ext he)
            dsimp [g]
            split
            · rfl
            · split
              · rfl
              · omega
          have hva := hgval a
          have hvb := hgval b
          change (g a).val = (g b).val at hval
          rw [hva, hvb] at hval
          change fa.val = fb.val
          dsimp [fa, fb] at hfa_ne hfb_ne ⊢
          split at hval <;> split at hval <;> omega
        have heq : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (k + 1)) = ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ :=
          hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (Fin.ext hfab)
        exact Fin.ext (by have := congrArg Fin.val heq; exact this)
      exact Nat.succ_le_succ (ih g hginj)

-- Constructive binomial coefficients and sums
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def sumChoose (n : Nat) : Nat → Nat
  | 0 => chooseNat n 0
  | r + 1 => sumChoose n r + chooseNat n (r + 1)

theorem chooseNat_one (n : Nat) : chooseNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chooseNat, ih]; omega

theorem nat_sq_succ (k : Nat) : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega

theorem nat_cube_succ (k : Nat) :
    (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
  rw [nat_sq_succ, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have h1 : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
  omega

theorem nat_pow4_succ (k : Nat) :
    (k + 1) * (k + 1) * (k + 1) * (k + 1) =
      k * k * k * k + 4 * (k * k * k) + 6 * (k * k) + 4 * k + 1 := by
  rw [nat_cube_succ, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have h1 : 3 * (k * k) * k = 3 * (k * k * k) := Nat.mul_assoc 3 (k * k) k
  have h2 : 3 * k * k = 3 * (k * k) := Nat.mul_assoc 3 k k
  omega

theorem choose_two_scaled (k : Nat) : 2 * chooseNat k 2 + k = k * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc : chooseNat (k + 1) 2 = chooseNat k 1 + chooseNat k 2 := rfl
    rw [hc, chooseNat_one, nat_sq_succ]; omega

theorem sumChoose_three_expand (k : Nat) :
    sumChoose k 3 = 1 + k + chooseNat k 2 + chooseNat k 3 := by
  change ((chooseNat k 0 + chooseNat k 1) + chooseNat k 2) + chooseNat k 3 = _
  have h0 : chooseNat k 0 = 1 := by cases k <;> rfl
  rw [h0, chooseNat_one]

theorem binomial_sum_scaled (k : Nat) :
    6 * sumChoose k 3 = k * k * k + 5 * k + 6 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs := sumChoose_three_expand (k + 1)
    have hsi := sumChoose_three_expand k
    have hc2 : chooseNat (k + 1) 2 = k + chooseNat k 2 := by
      change chooseNat k 1 + chooseNat k 2 = k + chooseNat k 2; rw [chooseNat_one]
    have hc3 : chooseNat (k + 1) 3 = chooseNat k 2 + chooseNat k 3 := rfl
    have h2 := choose_two_scaled k
    have hcube := nat_cube_succ k
    omega

theorem choose_three_scaled (k : Nat) :
    6 * chooseNat k 3 + 3 * (k * k) = k * k * k + 2 * k := by
  have h3 := binomial_sum_scaled k
  have h2 := choose_two_scaled k
  have hs := sumChoose_three_expand k
  omega

theorem sumChoose_four_scaled (k : Nat) :
    24 * sumChoose k 4 + 2 * (k * k * k) = k * k * k * k + 11 * (k * k) + 14 * k + 24 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs : sumChoose (k + 1) 4 = sumChoose (k + 1) 3 + chooseNat (k + 1) 4 := rfl
    have hsi : sumChoose k 4 = sumChoose k 3 + chooseNat k 4 := rfl
    have hc4 : chooseNat (k + 1) 4 = chooseNat k 3 + chooseNat k 4 := rfl
    have hb0 := binomial_sum_scaled k
    have hb1 := binomial_sum_scaled (k + 1)
    have h3 := choose_three_scaled k
    have h4 := nat_pow4_succ k
    have h3p := nat_cube_succ k
    have h2p := nat_sq_succ k
    omega

-- ============================================================================
-- Section 1: Covering Array Strength, Class Lemma, Width Bound & Strength-4 Bridge
-- ============================================================================

def Covers {R : Type} {k : Nat} (M : R → Fin k → Bool) (S : Mask k) (x : Fin k → Bool) : Prop :=
  ∃ r, ∀ j : Fin k, S j = true → M r j = x j

def Strength {R : Type} {k : Nat} (M : R → Fin k → Bool) (t : Nat) : Prop :=
  ∀ S : Mask k, cardMask S = t → ∀ x : Fin k → Bool, Covers M S x

def StrengthLe {R : Type} {k : Nat} (M : R → Fin k → Bool) (t : Nat) : Prop :=
  ∀ S : Mask k, cardMask S ≤ t → ∀ x : Fin k → Bool, Covers M S x

def CA4 {R : Type} {k : Nat} (M : R → Fin k → Bool) : Prop :=
  ∀ cols : Fin 4 → Fin k, (∀ a b, cols a = cols b → a = b) →
    ∀ w : Fin 4 → Bool, ∃ r, ∀ i : Fin 4, M r (cols i) = w i

def appendCol {R : Type} {k : Nat} (M : R → Fin k → Bool) (c : R → Bool) :
    R → Fin (k + 1) → Bool :=
  fun r j => if h : j.val < k then M r ⟨j.val, h⟩ else c r

def Splits {R : Type} {k : Nat} (M : R → Fin k → Bool) (c : R → Bool) (s : Nat) : Prop :=
  ∀ S : Mask k, cardMask S = s → ∀ x : Fin k → Bool, ∀ b : Bool,
    ∃ r, (∀ j : Fin k, S j = true → M r j = x j) ∧ c r = b

def Extends {R : Type} {k : Nat} (M : R → Fin k → Bool) (t : Nat) : Prop :=
  ∃ c : R → Bool, Strength (appendCol M c) t

def dropLastMask {k : Nat} (S : Mask (k + 1)) : Mask k :=
  fun j => S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

def extendMask {k : Nat} (S : Mask k) (b : Bool) : Mask (k + 1) :=
  fun j => if h : j.val < k then S ⟨j.val, h⟩ else b

theorem cardMask_split_last {k : Nat} (S : Mask (k + 1)) :
    cardMask S = cardMask (dropLastMask S) + if S ⟨k, Nat.lt_succ_self k⟩ then 1 else 0 := by
  rfl

theorem cardMask_extendMask {k : Nat} (S : Mask k) (b : Bool) :
    cardMask (extendMask S b) = cardMask S + if b then 1 else 0 := by
  rw [cardMask_split_last]
  have h1 : SameMask (dropLastMask (extendMask S b)) S := by
    intro j; simp [dropLastMask, extendMask, j.isLt]
  have h2 : extendMask S b ⟨k, Nat.lt_succ_self k⟩ = b := by
    simp [extendMask]
  rw [cardMask_congr h1, h2]

theorem class_lemma {R : Type} {k : Nat} (M : R → Fin k → Bool) (c : R → Bool) (s : Nat)
    (hM : Strength M (s + 1)) : Strength (appendCol M c) (s + 1) ↔ Splits M c s := by
  constructor
  · intro h S hS x b
    let T : Mask (k + 1) := extendMask S true
    have hT : cardMask T = s + 1 := by
      rw [cardMask_extendMask, hS]; rfl
    let y : Fin (k + 1) → Bool := fun j => if hj : j.val < k then x ⟨j.val, hj⟩ else b
    obtain ⟨r, hr⟩ := h T hT y
    refine ⟨r, ?_, ?_⟩
    · intro j hj
      have h1 := hr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (by simp [T, extendMask, j.isLt, hj])
      simpa [appendCol, y, j.isLt] using h1
    · have h2 := hr ⟨k, Nat.lt_succ_self k⟩ (by simp [T, extendMask])
      simpa [appendCol, y] using h2
  · intro h T hT y
    let S := dropLastMask T
    have hsplit := cardMask_split_last T
    cases hlast : T ⟨k, Nat.lt_succ_self k⟩
    · have hS : cardMask S = s + 1 := by
        change cardMask (dropLastMask T) = s + 1
        rw [hlast] at hsplit; simp at hsplit; omega
      obtain ⟨r, hr⟩ := hM S hS (fun j => y ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      refine ⟨r, ?_⟩
      intro j hj
      by_cases hlt : j.val < k
      · simpa [appendCol, hlt] using hr ⟨j.val, hlt⟩ hj
      · have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [heq, hlast] at hj; cases hj
    · have hS : cardMask S = s := by
        change cardMask (dropLastMask T) = s
        rw [hlast] at hsplit; simp at hsplit; omega
      obtain ⟨r, hr, hb⟩ := h S hS (fun j => y ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (y ⟨k, Nat.lt_succ_self k⟩)
      refine ⟨r, ?_⟩
      intro j hj
      by_cases hlt : j.val < k
      · simpa [appendCol, hlt] using hr ⟨j.val, hlt⟩ hj
      · have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        subst heq; simpa [appendCol] using hb

theorem strength_mono {R : Type} {k : Nat} (M : R → Fin k → Bool)
    {s t : Nat} (hst : s ≤ t) (htk : t ≤ k) (hM : Strength M t) : Strength M s := by
  intro S hS x
  obtain ⟨T, hST, hT⟩ := exists_superset_cardMask S (by omega) htk
  obtain ⟨r, hr⟩ := hM T hT x
  exact ⟨r, fun j hj => hr j (hST j hj)⟩

/-- Target 1: Class lemma, extension-to-2-coloring equivalence, t = 4 support criterion,
    and strength monotonicity (ArraysLean/Core.lean). -/
theorem class_lemma_and_extension_iff :
    (∀ {R : Type} {k : Nat} (M : R → Fin k → Bool) (c : R → Bool) (s : Nat),
      Strength M (s + 1) → (Strength (appendCol M c) (s + 1) ↔ Splits M c s)) ∧
    (∀ {R : Type} {k : Nat} (M : R → Fin k → Bool) (s : Nat),
      Strength M (s + 1) → (Extends M (s + 1) ↔ ∃ c, Splits M c s)) ∧
    (∀ {R : Type} {k : Nat} (M : R → Fin k → Bool) (c : R → Bool),
      Strength M 4 →
        (Strength (appendCol M c) 4 ↔
          ∀ S : Mask k, cardMask S = 3 → ∀ x : Fin k → Bool,
            (∃ r, (∀ j : Fin k, S j = true → M r j = x j) ∧ c r = false) ∧
            (∃ r, (∀ j : Fin k, S j = true → M r j = x j) ∧ c r = true))) ∧
    (∀ {R : Type} {k : Nat} (M : R → Fin k → Bool) {s t : Nat},
      s ≤ t → t ≤ k → Strength M t → Strength M s) := by
  refine ⟨fun M c s hM => class_lemma M c s hM, ?_, ?_, fun M _ _ hst htk hM => strength_mono M hst htk hM⟩
  · intro R k M s hM
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, (class_lemma M c s hM).mp hc⟩
    · rintro ⟨c, hc⟩; exact ⟨c, (class_lemma M c s hM).mpr hc⟩
  · intro R k M c hM
    rw [class_lemma M c 3 hM]
    constructor
    · intro h S hS x; exact ⟨h S hS x false, h S hS x true⟩
    · intro h S hS x b
      cases b
      · exact (h S hS x).1
      · exact (h S hS x).2

-- Helper: extract the exact `cardMask S` elements of `S : Mask k` as an ordered list
def maskElemsAux {k : Nat} (S : Mask k) : (m : Nat) → m ≤ k → List (Fin k)
  | 0, _ => []
  | m + 1, hm =>
    let rest := maskElemsAux S m (Nat.le_of_succ_le hm)
    if S ⟨m, hm⟩ then ⟨m, hm⟩ :: rest else rest

def maskElems {k : Nat} (S : Mask k) : List (Fin k) :=
  maskElemsAux S k (Nat.le_refl k)

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => cases hi
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, htl⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < tl.length := Nat.lt_of_succ_lt_succ hj
        have ha : a = tl[j]'hj' := heq
        have hmem : a ∈ tl := ha ▸ List.getElem_mem hj'
        exact False.elim (hnot hmem)
    | succ i =>
      cases j with
      | zero =>
        have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
        have ha : a = tl[i]'hi' := heq.symm
        have hmem : a ∈ tl := ha ▸ List.getElem_mem hi'
        exact False.elim (hnot hmem)
      | succ j =>
        exact congrArg Nat.succ (ih htl (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem maskElemsAux_length {k : Nat} (S : Mask k) (m : Nat) (hm : m ≤ k) :
    (maskElemsAux S m hm).length = countAux m (fun i hi => S ⟨i, Nat.lt_of_lt_of_le hi hm⟩) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [maskElemsAux, countAux]
    have hih := ih (Nat.le_of_succ_le hm)
    split
    next _ => simp [hih]
    next _ => simp [hih]

theorem maskElems_length {k : Nat} (S : Mask k) :
    (maskElems S).length = cardMask S :=
  maskElemsAux_length S k (Nat.le_refl k)

theorem maskElemsAux_mem {k : Nat} (S : Mask k) (m : Nat) (hm : m ≤ k) (j : Fin k) :
    j ∈ maskElemsAux S m hm ↔ j.val < m ∧ S j = true := by
  induction m with
  | zero =>
    simp [maskElemsAux]
  | succ m ih =>
    simp only [maskElemsAux]
    cases hsm : S ⟨m, hm⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, ih (Nat.le_of_succ_le hm)]
      constructor
      · rintro ⟨hlt, hs⟩; exact ⟨Nat.lt_succ_of_lt hlt, hs⟩
      · rintro ⟨hlt, hs⟩
        by_cases hlt' : j.val < m
        · exact ⟨hlt', hs⟩
        · have heq : j = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hsm] at hs; cases hs
    · simp only [↓reduceIte, List.mem_cons, ih (Nat.le_of_succ_le hm)]
      constructor
      · rintro (rfl | ⟨hlt, hs⟩)
        · exact ⟨Nat.lt_succ_self m, hsm⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hs⟩
      · rintro ⟨hlt, hs⟩
        by_cases hlt' : j.val < m
        · exact Or.inr ⟨hlt', hs⟩
        · exact Or.inl (Fin.ext (by dsimp; omega))

theorem maskElems_mem {k : Nat} (S : Mask k) (j : Fin k) :
    j ∈ maskElems S ↔ S j = true := by
  rw [maskElems, maskElemsAux_mem]
  exact ⟨fun h => h.2, fun h => ⟨j.isLt, h⟩⟩

theorem maskElemsAux_nodup {k : Nat} (S : Mask k) (m : Nat) (hm : m ≤ k) :
    (maskElemsAux S m hm).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    simp only [maskElemsAux]
    cases S ⟨m, hm⟩
    · exact ih (Nat.le_of_succ_le hm)
    · refine List.nodup_cons.mpr ⟨?_, ih (Nat.le_of_succ_le hm)⟩
      intro hmem
      have hlt : m < m := ((maskElemsAux_mem S m (Nat.le_of_succ_le hm) ⟨m, hm⟩).mp hmem).1
      omega

theorem maskElems_nodup {k : Nat} (S : Mask k) : (maskElems S).Nodup :=
  maskElemsAux_nodup S k (Nat.le_refl k)

theorem ca4_iff_strength_four {R : Type} {k : Nat} (M : R → Fin k → Bool) :
    CA4 M ↔ Strength M 4 := by
  constructor
  · intro h S hS x
    let elems := maskElems S
    have hlen : elems.length = 4 := (maskElems_length S).trans hS
    have hnd : elems.Nodup := maskElems_nodup S
    let cols : Fin 4 → Fin k := fun i => elems[i.val]'(by omega)
    have hinj : ∀ a b : Fin 4, cols a = cols b → a = b := by
      intro a b hab
      exact Fin.ext (nodup_getElem_inj hnd (by omega) (by omega) hab)
    obtain ⟨r, hr⟩ := h cols hinj (fun i => x (cols i))
    refine ⟨r, ?_⟩
    intro j hj
    have hmem : j ∈ elems := (maskElems_mem S j).mpr hj
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have h4 : idx < 4 := by omega
    have hci : cols ⟨idx, h4⟩ = j := hget
    simpa [hci] using hr ⟨idx, h4⟩
  · intro h cols hinj w
    let S : Mask k := fun c =>
      decide (c = cols 0) || decide (c = cols 1) || decide (c = cols 2) || decide (c = cols 3)
    have hne : ∀ a b : Fin 4, a ≠ b → cols a ≠ cols b := fun a b hab he => hab (hinj a b he)
    have hS : cardMask S = 4 := by
      have h1 : SameMask S (insertMask (tripleMask (cols 1) (cols 2) (cols 3)) (cols 0)) := by
        intro c
        unfold S insertMask tripleMask
        by_cases h0 : c = cols 0 <;> by_cases h1 : c = cols 1 <;>
          by_cases h2 : c = cols 2 <;> by_cases h3 : c = cols 3 <;> simp_all
      have h0f : tripleMask (cols 1) (cols 2) (cols 3) (cols 0) = false := by
        unfold tripleMask
        simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]
      rw [cardMask_congr h1, cardMask_insert_of_false _ (cols 0) h0f,
          cardMask_triple (cols 1) (cols 2) (cols 3) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))]
    let x : Fin k → Bool := fun c =>
      if c = cols 0 then w 0
      else if c = cols 1 then w 1
      else if c = cols 2 then w 2
      else w 3
    obtain ⟨r, hr⟩ := h S hS x
    refine ⟨r, ?_⟩
    intro i
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      have hri := hr (cols 0) (by simp [S])
      simpa [x] using hri
    | 1 =>
      have hri := hr (cols 1) (by simp [S])
      simpa [x, hne 1 0 (by decide)] using hri
    | 2 =>
      have hri := hr (cols 2) (by simp [S])
      simpa [x, hne 2 0 (by decide), hne 2 1 (by decide)] using hri
    | 3 =>
      have hri := hr (cols 3) (by simp [S])
      simpa [x, hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)] using hri
    | _ + 4 => omega

-- Width bound `k ≤ 2^(N-1)` for strength 2 (and hence strength 4 when `4 ≤ k`)
def normCol {N k : Nat} (M : Fin N → Fin k → Bool) (hN : 0 < N) (j : Fin k) : Mask (N - 1) :=
  fun i => Bool.xor (M ⟨i.val + 1, by omega⟩ j) (M ⟨0, hN⟩ j)

theorem width_bound_str2 {N k : Nat} (M : Fin N → Fin k → Bool) (hN : 0 < N)
    (hM : Strength M 2) : k ≤ 2 ^ (N - 1) := by
  let enc : Fin k → Fin (2 ^ (N - 1)) := fun j => ⟨maskToNat (normCol M hN j), maskToNat_lt _⟩
  apply fin_card_le_of_inj enc
  intro a b hab
  by_cases hne : a = b
  · exact hne
  · have hsame : SameMask (normCol M hN a) (normCol M hN b) :=
      maskToNat_inj (congrArg Fin.val hab)
    let x : Fin k → Bool := fun z => if z = b then !(M ⟨0, hN⟩ b) else M ⟨0, hN⟩ a
    obtain ⟨r, hr⟩ := hM (pairMask a b) (cardMask_pair a b hne) x
    have ha : M r a = M ⟨0, hN⟩ a := by
      have := hr a (by simp [pairMask])
      simpa [x, hne] using this
    have hb : M r b = !(M ⟨0, hN⟩ b) := by
      have := hr b (by simp [pairMask])
      simpa [x] using this
    have hr0 : r.val ≠ 0 := by
      intro h0
      have hreq : r = ⟨0, hN⟩ := Fin.ext h0
      rw [hreq] at hb
      cases hm : M ⟨0, hN⟩ b <;> simp [hm] at hb
    let idx : Fin (N - 1) := ⟨r.val - 1, by omega⟩
    have hidx_eq : (⟨idx.val + 1, by omega⟩ : Fin N) = r := Fin.ext (by dsimp [idx]; omega)
    have heq := hsame idx
    unfold normCol at heq
    rw [hidx_eq, ha, hb] at heq
    cases hma : M ⟨0, hN⟩ a <;> cases hmb : M ⟨0, hN⟩ b <;> simp [hma, hmb] at heq

-- Concrete strength-4 positive and negative controls (`ArraysBridge.lean`)
def paritySeed16x5 (r : Fin 16) (c : Fin 5) : Bool :=
  let b0 := (r.val / 8) % 2 == 1
  let b1 := (r.val / 4) % 2 == 1
  let b2 := (r.val / 2) % 2 == 1
  let b3 := r.val % 2 == 1
  match c.val with
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | _ => Bool.xor (Bool.xor (Bool.xor b0 b1) b2) b3

def tiny4x4 (r : Fin 4) (c : Fin 4) : Bool := decide (r = c)

theorem paritySeed16x5_ca4 : CA4 paritySeed16x5 := by
  intro cols hinj w
  have hb : ∀ (a b c d : Fin 5), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ (w0 w1 w2 w3 : Bool),
        ∃ r : Fin 16, paritySeed16x5 r a = w0 ∧ paritySeed16x5 r b = w1 ∧
          paritySeed16x5 r c = w2 ∧ paritySeed16x5 r d = w3 := by
    decide
  have hne : ∀ x y : Fin 4, x ≠ y → cols x ≠ cols y := fun x y hxy he => hxy (hinj x y he)
  obtain ⟨r, h0, h1, h2, h3⟩ := hb (cols 0) (cols 1) (cols 2) (cols 3)
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
    (w 0) (w 1) (w 2) (w 3)
  refine ⟨r, ?_⟩
  intro i
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

theorem tiny4x4_not_strength4 : ¬ Strength tiny4x4 4 := by
  intro h
  have hcard : cardMask (fun _ : Fin 4 => true) = 4 := by decide
  obtain ⟨r, hr⟩ := h (fun _ => true) hcard (fun _ => false)
  have hrr := hr r rfl
  simp [tiny4x4] at hrr

/-- Target 2: Equivalence of exact-4, at-most-4, and injective-4-tuple strength-4 definitions,
    exponential width bound `k ≤ 2^(N-1)`, and concrete strength-4 controls (ArraysBridge + Width). -/
theorem strength_four_defs_equiv_and_width_bound :
    (∀ {R : Type} {k : Nat} (M : R → Fin k → Bool),
      4 ≤ k → (Strength M 4 ↔ StrengthLe M 4) ∧ (Strength M 4 ↔ CA4 M)) ∧
    (∀ {N k : Nat} (M : Fin N → Fin k → Bool), 0 < N → Strength M 2 → k ≤ 2 ^ (N - 1)) ∧
    (∀ {N k : Nat} (M : Fin N → Fin k → Bool), 0 < N → 4 ≤ k → Strength M 4 → k ≤ 2 ^ (N - 1)) ∧
    (Strength paritySeed16x5 4 ∧ ¬ Strength tiny4x4 4) := by
  refine ⟨?_, fun M hN hM => width_bound_str2 M hN hM, ?_, ⟨(ca4_iff_strength_four paritySeed16x5).mp paritySeed16x5_ca4, tiny4x4_not_strength4⟩⟩
  · intro R k M hk
    refine ⟨⟨?_, fun h S hS x => h S (Nat.le_of_eq hS) x⟩, (ca4_iff_strength_four M).symm⟩
    intro h S hS x
    exact strength_mono M hS hk h S rfl x
  · intro N k M hN hk hM
    exact width_bound_str2 M hN (strength_mono M (by decide : 2 ≤ 4) hk hM)

-- ============================================================================
-- Section 2: Repeated-Row Lemma & Uncolorable-Class Cover (FiniteConsequences)
-- ============================================================================

theorem sum_cardMask_ge_union {k m : Nat} (S : Fin m → Mask k)
    (hcover : ∀ j : Fin k, ∃ i : Fin m, S i j = true)
    (s : Nat) (hS : ∀ i : Fin m, cardMask (S i) = s) : k ≤ s * m := by
  have aux : ∀ r : Nat, ∀ (hr : r ≤ m), ∀ A : Mask k,
      (∀ j : Fin k, A j = true → ∃ i : Fin r, S ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ j = true) →
      cardMask A ≤ s * r := by
    intro r
    induction r with
    | zero =>
      intro hr A hA
      have h0 : SameMask A (emptyMask k) := by
        intro j
        cases hj : A j
        · rfl
        · obtain ⟨i, _⟩ := hA j hj
          exact Fin.elim0 i
      rw [cardMask_congr h0, cardMask_empty]; omega
    | succ r ih =>
      intro hr A hA
      let last : Fin m := ⟨r, hr⟩
      let B : Mask k := fun j => A j && !S last j
      have hB : ∀ j : Fin k, B j = true →
          ∃ i : Fin r, S ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hr)⟩ j = true := by
        intro j hj
        simp only [B, Bool.and_eq_true, Bool.not_eq_true'] at hj
        obtain ⟨i, hi⟩ := hA j hj.1
        by_cases hlt : i.val < r
        · exact ⟨⟨i.val, hlt⟩, hi⟩
        · have heq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ : Fin m) = last :=
            Fin.ext (by have := i.isLt; dsimp [last]; omega)
          rw [heq] at hi
          rw [hi] at hj; cases hj.2
      have hsub : SubMask A (unionMask B (S last)) := by
        intro j hj
        unfold unionMask B
        cases S last j <;> simp [hj]
      have h1 := cardMask_mono hsub
      have h2 := cardMask_union_le B (S last)
      have h3 := ih (Nat.le_of_succ_le hr) B hB
      have h4 := hS last
      have hmul : s * (r + 1) = s * r + s := Nat.mul_succ s r
      omega
  have hfull : cardMask (fun _ : Fin k => true) = k := by
    have hf : ∀ n : Nat, countAux n (fun _ _ => true) = n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [countAux, ih]
    exact hf k
  have hle := aux m (Nat.le_refl m) (fun _ => true) (fun j _ => hcover j)
  rw [hfull] at hle
  exact hle

/-- Target 3: Repeated-row splitting freedom, outside-column transfer, and uncolorable-class
    cover bound `k ≤ s * m` (ArraysLean/FiniteConsequences.lean). -/
theorem repeated_row_and_uncolorable_class_cover :
    (∀ {R : Type} [DecidableEq R] {k : Nat} (M : R → Fin k → Bool) (s : Nat),
      Strength M (s + 1) → ∀ r0 r1 : R, r0 ≠ r1 → (∀ j, M r0 j = M r1 j) →
        (Extends M (s + 1) ↔ ∃ c, Strength (appendCol M c) (s + 1) ∧ c r0 = false ∧ c r1 = true)) ∧
    (∀ {R : Type} {k : Nat} (M : R → Fin k → Bool) (s : Nat),
      Strength M (s + 1) → ∀ (S : Mask k), cardMask S = s → ∀ (x : Fin k → Bool) (j : Fin k),
        S j = false → ∀ b : Bool, ∃ r, (∀ z, S z = true → M r z = x z) ∧ M r j = b) ∧
    (∀ {R : Type} {k m : Nat} (M : R → Fin k → Bool) (s : Nat),
      Strength M (s + 1) → ∀ (S : Fin m → Mask k), (∀ i, cardMask (S i) = s) →
        ∀ (x : Fin m → Fin k → Bool),
          (¬ ∃ c : R → Bool, ∀ i b, ∃ r, (∀ z, S i z = true → M r z = x i z) ∧ c r = b) →
          (∀ j : Fin k, ∃ i : Fin m, S i j = true) ∧ k ≤ s * m) := by
  have htransfer : ∀ {R : Type} {k : Nat} (M : R → Fin k → Bool) (s : Nat),
      Strength M (s + 1) → ∀ (S : Mask k), cardMask S = s → ∀ (x : Fin k → Bool) (j : Fin k),
        S j = false → ∀ b : Bool, ∃ r, (∀ z, S z = true → M r z = x z) ∧ M r j = b := by
    intro R k M s hM S hS x j hj b
    let T := insertMask S j
    have hT : cardMask T = s + 1 := by rw [cardMask_insert_of_false S j hj, hS]
    let y : Fin k → Bool := fun z => if z = j then b else x z
    obtain ⟨r, hr⟩ := hM T hT y
    refine ⟨r, ?_, ?_⟩
    · intro z hz
      have hne : z ≠ j := fun he => by subst he; rw [hj] at hz; cases hz
      have := hr z (by simp [T, insertMask, hne, hz])
      simpa [y, hne] using this
    · have := hr j (by simp [T, insertMask])
      simpa [y] using this
  refine ⟨?_, htransfer, ?_⟩
  · intro R _ k M s hM r0 r1 hne heq
    constructor
    · rintro ⟨c, hc⟩
      let d : R → Bool := fun r => if r = r0 then false else if r = r1 then true else c r
      refine ⟨d, (class_lemma M d s hM).mpr ?_, by simp [d], by simp [d, Ne.symm hne]⟩
      intro S hS x b
      cases h0b : finAll (fun j => !S j || (M r0 j == x j))
      · obtain ⟨r, hr, hb⟩ := (class_lemma M c s hM).mp hc S hS x b
        have hnot0 : ¬ ∀ j, S j = true → M r0 j = x j := by
          intro hall
          have ht : finAll (fun j => !S j || (M r0 j == x j)) = true := by
            rw [finAll_eq_true]
            intro j
            cases hsj : S j
            · rfl
            · simp [hall j hsj]
          rw [ht] at h0b; cases h0b
        have hnr0 : r ≠ r0 := fun he => hnot0 (he ▸ hr)
        have hnr1 : r ≠ r1 := fun he => hnot0 (fun j hj => (heq j).trans (he ▸ hr j hj))
        exact ⟨r, hr, by simpa [d, hnr0, hnr1] using hb⟩
      · have h0 : ∀ j, S j = true → M r0 j = x j := by
          have hall := (finAll_eq_true _).mp h0b
          intro j hj
          have := hall j; rw [hj] at this; simpa using this
        cases b
        · exact ⟨r0, h0, by simp [d]⟩
        · exact ⟨r1, fun j hj => (heq j).symm.trans (h0 j hj), by simp [d, Ne.symm hne]⟩
    · rintro ⟨c, hc, _, _⟩; exact ⟨c, hc⟩
  · intro R k m M s hM S hS x hno
    have hcov : ∀ j : Fin k, ∃ i : Fin m, S i j = true := by
      intro j
      cases ha : finAny (fun i => S i j)
      · have hfalse := (finAny_eq_false _).mp ha
        apply False.elim (hno _)
        exact ⟨fun r => M r j, fun i b => htransfer M s hM (S i) (hS i) (x i) j (hfalse i) b⟩
      · exact (finAny_eq_true _).mp ha
    exact ⟨hcov, sum_cardMask_ge_union S hcov s hS⟩

-- ============================================================================
-- Section 3: Minimal Hitting-Set Cores & Strength-2 Hypergraph Duality
-- ============================================================================

def Hits {n : Nat} (G : List (Mask n)) (X : Mask n) : Prop :=
  ∀ T, T ∈ G → ∃ v : Fin n, X v = true ∧ T v = true

def hitsBool {n : Nat} (G : List (Mask n)) (X : Mask n) : Bool :=
  G.all (fun T => finAny (fun v => X v && T v))

theorem hitsBool_eq_true {n : Nat} (G : List (Mask n)) (X : Mask n) :
    hitsBool G X = true ↔ Hits G X := by
  unfold hitsBool Hits
  rw [List.all_eq_true]
  constructor
  · intro h T hT
    obtain ⟨v, hv⟩ := (finAny_eq_true _).mp (h T hT)
    simp only [Bool.and_eq_true] at hv
    exact ⟨v, hv⟩
  · intro h T hT
    rw [finAny_eq_true]
    obtain ⟨v, hvX, hvT⟩ := h T hT
    exact ⟨v, by simp [hvX, hvT]⟩

def MinHit {n : Nat} (G : List (Mask n)) (X : Mask n) : Prop :=
  Hits G X ∧ ∀ Y : Mask n, SubMask Y X → Hits G Y → SubMask X Y

def MinHitPred {n : Nat} (P : Mask n → Prop) (X : Mask n) : Prop :=
  (∀ T : Mask n, P T → ∃ v : Fin n, X v = true ∧ T v = true) ∧
  ∀ Y : Mask n, SubMask Y X → (∀ T : Mask n, P T → ∃ v : Fin n, Y v = true ∧ T v = true) → SubMask X Y

def minHitBool {n : Nat} (G : List (Mask n)) (X : Mask n) : Bool :=
  hitsBool G X && finAll (fun v => !X v || !hitsBool G (eraseMask X v))

theorem minHitBool_eq_true {n : Nat} (G : List (Mask n)) (X : Mask n) :
    minHitBool G X = true ↔ MinHit G X := by
  unfold minHitBool MinHit
  rw [Bool.and_eq_true, hitsBool_eq_true, finAll_eq_true]
  constructor
  · rintro ⟨hHit, hMin⟩
    refine ⟨hHit, ?_⟩
    intro Y hYX hY v hvX
    cases hYv : Y v
    · have hsub : SubMask Y (eraseMask X v) := by
        intro w hwY
        unfold eraseMask
        have hne : w ≠ v := fun he => by subst he; rw [hYv] at hwY; cases hwY
        simp [hne, hYX w hwY]
      have hhitE : Hits G (eraseMask X v) := by
        intro T hT
        obtain ⟨w, hwY, hwT⟩ := hY T hT
        exact ⟨w, hsub w hwY, hwT⟩
      have h1 := hMin v
      rw [hvX, (hitsBool_eq_true G _).mpr hhitE] at h1
      cases h1
    · rfl
  · rintro ⟨hHit, hMin⟩
    refine ⟨hHit, ?_⟩
    intro v
    cases hvX : X v
    · rfl
    · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
      cases he : hitsBool G (eraseMask X v)
      · rfl
      · have hhitE := (hitsBool_eq_true G _).mp he
        have hsub : SubMask (eraseMask X v) X := by
          intro w hw
          unfold eraseMask at hw
          by_cases hne : w = v
          · simp [hne] at hw
          · simpa [hne] using hw
        have hback := hMin (eraseMask X v) hsub hhitE v hvX
        simp [eraseMask] at hback

theorem minimal_hit_subset {n : Nat} (G : List (Mask n)) (X : Mask n) (hX : Hits G X) :
    ∃ Y : Mask n, SubMask Y X ∧ MinHit G Y := by
  have aux : ∀ fuel : Nat, ∀ A : Mask n, cardMask A ≤ fuel → Hits G A →
      ∃ Y : Mask n, SubMask Y A ∧ MinHit G Y := by
    intro fuel
    induction fuel with
    | zero =>
      intro A hle hA
      refine ⟨A, fun _ h => h, hA, ?_⟩
      intro Y _ _ v hvA
      have hpos := (cardMask_pos_iff A).mpr ⟨v, hvA⟩
      omega
    | succ fuel ih =>
      intro A hle hA
      cases ha : finAny (fun v => A v && hitsBool G (eraseMask A v))
      · have hnone := (finAny_eq_false _).mp ha
        refine ⟨A, fun _ h => h, (minHitBool_eq_true G A).mp ?_⟩
        unfold minHitBool
        rw [Bool.and_eq_true, hitsBool_eq_true, finAll_eq_true]
        refine ⟨hA, fun v => ?_⟩
        have hv := hnone v
        cases hAv : A v <;> cases he : hitsBool G (eraseMask A v) <;> simp_all
      · obtain ⟨v, hv⟩ := (finAny_eq_true _).mp ha
        simp only [Bool.and_eq_true] at hv
        have hcard := cardMask_erase_of_true A v hv.1
        obtain ⟨Y, hYA', hY⟩ := ih (eraseMask A v) (by omega) ((hitsBool_eq_true G _).mp hv.2)
        refine ⟨Y, ?_, hY⟩
        intro w hw
        have h1 := hYA' w hw
        unfold eraseMask at h1
        by_cases hwv : w = v
        · simp [hwv] at h1
        · simpa [hwv] using h1
  exact aux (cardMask X) X (Nat.le_refl _) hX

def Clutter {n : Nat} (G : List (Mask n)) : Prop :=
  ∀ A, A ∈ G → ∀ B, B ∈ G → SubMask A B → SubMask B A

def minimize {n : Nat} (G : List (Mask n)) : List (Mask n) :=
  G.filter (fun A => G.all (fun B => !subMaskBool B A || subMaskBool A B))

theorem minimize_correct {n : Nat} (G : List (Mask n)) :
    Clutter (minimize G) ∧ (minimize G).length ≤ G.length ∧
    ∀ X : Mask n, Hits (minimize G) X ↔ Hits G X := by
  refine ⟨?_, List.length_filter_le _ _, ?_⟩
  · intro A hA B hB hAB
    rw [minimize, List.mem_filter] at hA hB
    have hall := List.all_eq_true.mp hB.2 A hA.1
    rw [(subMaskBool_eq_true A B).mpr hAB] at hall
    simp only [Bool.not_true, Bool.false_or] at hall
    exact (subMaskBool_eq_true B A).mp hall
  · intro X
    constructor
    · intro h A hA
      have minInG : ∀ fuel : Nat, ∀ B : Mask n, B ∈ G → cardMask B ≤ fuel →
          ∃ C : Mask n, C ∈ minimize G ∧ SubMask C B := by
        intro fuel
        induction fuel with
        | zero =>
          intro B hBG hle
          refine ⟨B, ?_, fun _ hh => hh⟩
          rw [minimize, List.mem_filter]
          refine ⟨hBG, List.all_eq_true.mpr (fun C _ => ?_)⟩
          cases hCB : subMaskBool C B
          · rfl
          · simp only [Bool.not_true, Bool.false_or]
            rw [subMaskBool_eq_true]
            intro v hvB
            have hpos := (cardMask_pos_iff B).mpr ⟨v, hvB⟩
            omega
        | succ fuel ih =>
          intro B hBG hle
          cases hminB : G.all (fun C => !subMaskBool C B || subMaskBool B C)
          · have hex : ∃ C, C ∈ G ∧ subMaskBool C B = true ∧ subMaskBool B C = false := by
              have auxL : ∀ L : List (Mask n), L.all (fun C => !subMaskBool C B || subMaskBool B C) = false →
                  ∃ C, C ∈ L ∧ subMaskBool C B = true ∧ subMaskBool B C = false := by
                intro L
                induction L with
                | nil => intro hf; cases hf
                | cons hd tl iht =>
                  simp only [List.all_cons, Bool.and_eq_false_iff]
                  rintro (h1 | h2)
                  · cases hcb : subMaskBool hd B <;> cases hbc : subMaskBool B hd <;> simp_all
                  · obtain ⟨C, hCm, h1, h2⟩ := iht h2
                    exact ⟨C, List.mem_cons_of_mem hd hCm, h1, h2⟩
              exact auxL G hminB
            obtain ⟨C, hCG, hCB, hBC⟩ := hex
            have hsubCB := (subMaskBool_eq_true C B).mp hCB
            have hnotBC : ¬ SubMask B C := fun hs => by
              rw [(subMaskBool_eq_true B C).mpr hs] at hBC; cases hBC
            obtain ⟨w, hwB, hwC⟩ := exists_not_subMask B C hnotBC
            have hlt := cardMask_lt_of_witness hsubCB w hwC hwB
            obtain ⟨D, hDm, hDC⟩ := ih C hCG (by omega)
            exact ⟨D, hDm, fun v hv => hsubCB v (hDC v hv)⟩
          · refine ⟨B, ?_, fun _ hh => hh⟩
            rw [minimize, List.mem_filter]
            exact ⟨hBG, hminB⟩
      obtain ⟨C, hCm, hCA⟩ := minInG (cardMask A) A hA (Nat.le_refl _)
      obtain ⟨v, hvX, hvC⟩ := h C hCm
      exact ⟨v, hvX, hCA v hvC⟩
    · intro h A hA
      rw [minimize, List.mem_filter] at hA
      exact h A hA.1

theorem minimal_transversal_local_test {n : Nat} (G : List (Mask n)) (X : Mask n) :
    MinHit G X ↔ Hits G X ∧ ∀ x : Fin n, X x = true →
      ∃ T, T ∈ G ∧ ∀ v : Fin n, (X v = true ∧ T v = true) ↔ v = x := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro x hx
    have hnot : hitsBool G (eraseMask X x) = false := by
      have hm := ((minHitBool_eq_true G X).mpr h)
      unfold minHitBool at hm
      rw [Bool.and_eq_true, finAll_eq_true] at hm
      have hx' := hm.2 x
      rw [hx] at hx'
      simpa using hx'
    have auxL : ∀ L : List (Mask n), L.all (fun T => finAny (fun v => eraseMask X x v && T v)) = false →
        ∃ T, T ∈ L ∧ ∀ v : Fin n, eraseMask X x v = true → T v = false := by
      intro L
      induction L with
      | nil => intro hf; cases hf
      | cons hd tl iht =>
        simp only [List.all_cons, Bool.and_eq_false_iff]
        rintro (h1 | h2)
        · have hf := (finAny_eq_false _).mp h1
          refine ⟨hd, List.mem_cons_self, fun v hv => ?_⟩
          have := hf v; rw [hv] at this; simpa using this
        · obtain ⟨T, hTm, hT⟩ := iht h2
          exact ⟨T, List.mem_cons_of_mem hd hTm, hT⟩
    obtain ⟨T, hTG, hT⟩ := auxL G hnot
    have only : ∀ v : Fin n, X v = true → T v = true → v = x := by
      intro v hvX hvT
      by_cases hvx : v = x
      · exact hvx
      · have he : eraseMask X x v = true := by simp [eraseMask, hvx, hvX]
        have hf := hT v he
        rw [hf] at hvT; cases hvT
    obtain ⟨w, hwX, hwT⟩ := h.1 T hTG
    have hwx : w = x := only w hwX hwT
    have hxT : T x = true := hwx ▸ hwT
    exact ⟨T, hTG, fun v => ⟨fun ⟨hvX, hvT⟩ => only v hvX hvT, fun hve => hve ▸ ⟨hx, hxT⟩⟩⟩
  · rintro ⟨hHit, hLocal⟩
    refine ⟨hHit, ?_⟩
    intro Y hYX hY x hx
    obtain ⟨T, hTG, hT⟩ := hLocal x hx
    obtain ⟨v, hvY, hvT⟩ := hY T hTG
    have hvx : v = x := (hT v).mp ⟨hYX v hvY, hvT⟩
    exact hvx ▸ hvY

theorem hits_transversals_iff {n : Nat} (G : List (Mask n)) (X : Mask n) :
    (∀ Y : Mask n, MinHit G Y → ∃ v : Fin n, X v = true ∧ Y v = true) ↔
    ∃ A, A ∈ G ∧ SubMask A X := by
  constructor
  · intro h
    cases hex : G.any (fun A => subMaskBool A X)
    · have hc : Hits G (complMask X) := by
        intro A hA
        have hns : subMaskBool A X = false := by
          have hall : ∀ L : List (Mask n), L.any (fun B => subMaskBool B X) = false →
              ∀ B, B ∈ L → subMaskBool B X = false := by
            intro L
            induction L with
            | nil => intro _ _ hm; cases hm
            | cons hd tl iht =>
              simp only [List.any_cons, Bool.or_eq_false_iff]
              rintro ⟨h1, h2⟩ B hm
              cases hm with
              | head => exact h1
              | tail _ htl => exact iht h2 B htl
          exact hall G hex A hA
        have hnotSub : ¬ SubMask A X := fun hs => by
          rw [(subMaskBool_eq_true A X).mpr hs] at hns; cases hns
        obtain ⟨v, hvA, hvX⟩ := exists_not_subMask A X hnotSub
        exact ⟨v, by simp [complMask, hvX], hvA⟩
      obtain ⟨Y, hYX, hY⟩ := minimal_hit_subset G (complMask X) hc
      obtain ⟨v, hvX, hvY⟩ := h Y hY
      have hvC := hYX v hvY
      simp [complMask, hvX] at hvC
    · have auxAny : ∀ L : List (Mask n), L.any (fun A => subMaskBool A X) = true →
          ∃ A, A ∈ L ∧ SubMask A X := by
        intro L
        induction L with
        | nil => intro ht; cases ht
        | cons hd tl iht =>
          simp only [List.any_cons, Bool.or_eq_true]
          rintro (h1 | h2)
          · exact ⟨hd, List.mem_cons_self, (subMaskBool_eq_true hd X).mp h1⟩
          · obtain ⟨A, hAm, hAX⟩ := iht h2
            exact ⟨A, List.mem_cons_of_mem hd hAm, hAX⟩
      exact auxAny G hex
  · rintro ⟨A, hAG, hAX⟩ Y hY
    obtain ⟨v, hvY, hvA⟩ := hY.1 A hAG
    exact ⟨v, hAX v hvA, hvY⟩

theorem transversals_involution {n : Nat} (G : List (Mask n)) (hG : Clutter G) (X : Mask n) :
    MinHitPred (MinHit G) X ↔ ∃ A, A ∈ G ∧ SameMask A X := by
  constructor
  · intro hX
    obtain ⟨A, hAG, hAX⟩ := (hits_transversals_iff G X).mp hX.1
    have hhitA : ∀ Y, MinHit G Y → ∃ v, A v = true ∧ Y v = true :=
      (hits_transversals_iff G A).mpr ⟨A, hAG, fun _ h => h⟩
    have hXA := hX.2 A hAX hhitA
    refine ⟨A, hAG, fun v => ?_⟩
    cases hAv : A v
    · cases hXv : X v
      · rfl
      · have := hXA v hXv; rw [hAv] at this; cases this
    · exact (hAX v hAv).symm
  · rintro ⟨A, hAG, hAX⟩
    have hhit : ∀ Y, MinHit G Y → ∃ v, X v = true ∧ Y v = true :=
      (hits_transversals_iff G X).mpr ⟨A, hAG, fun v hv => (hAX v) ▸ hv⟩
    refine ⟨hhit, ?_⟩
    intro Y hYX hY
    obtain ⟨B, hBG, hBY⟩ := (hits_transversals_iff G Y).mp hY
    have hBA : SubMask B A := fun v hv => (hAX v).symm ▸ hYX v (hBY v hv)
    have hAB := hG B hBG A hAG hBA
    exact fun v hv => hBY v (hAB v ((hAX v).symm ▸ hv))

/-- Target 4: Minimal hitting-set core existence, local transversal test, hitting-transversal
    duality, clutter involution, and clutter minimization (Hypergraph + LocalTests + Clutters). -/
theorem minimal_hitting_set_and_duality_foundations :
    (∀ {n : Nat} (G : List (Mask n)) (X : Mask n), Hits G X → ∃ Y, SubMask Y X ∧ MinHit G Y) ∧
    (∀ {n : Nat} (G : List (Mask n)) (X : Mask n),
      MinHit G X ↔ Hits G X ∧ ∀ x : Fin n, X x = true →
        ∃ T, T ∈ G ∧ ∀ v : Fin n, (X v = true ∧ T v = true) ↔ v = x) ∧
    (∀ {n : Nat} (G : List (Mask n)) (X : Mask n),
      (∀ Y : Mask n, MinHit G Y → ∃ v : Fin n, X v = true ∧ Y v = true) ↔ ∃ A, A ∈ G ∧ SubMask A X) ∧
    (∀ {n : Nat} (G : List (Mask n)), Clutter G → ∀ X : Mask n,
      MinHitPred (MinHit G) X ↔ ∃ A, A ∈ G ∧ SameMask A X) ∧
    (∀ {n : Nat} (G : List (Mask n)),
      Clutter (minimize G) ∧ (minimize G).length ≤ G.length ∧ ∀ X, Hits (minimize G) X ↔ Hits G X) :=
  ⟨fun G X h => minimal_hit_subset G X h,
   fun G X => minimal_transversal_local_test G X,
   fun G X => hits_transversals_iff G X,
   fun G hG X => transversals_involution G hG X,
   fun G => minimize_correct G⟩

-- ============================================================================
-- Section 4: Strength-2 Forward & Total Reverse Duality Reductions
-- ============================================================================

def NonDuality {n : Nat} (G H : List (Mask n)) : Prop :=
  ¬ (∀ X : Mask n, MinHit G X ↔ ∃ B, B ∈ H ∧ SameMask B X)

def ValidSupport {m k : Nat} (F : Fin k → Mask m) (X : Mask m) : Prop :=
  ∀ j : Fin k, (∃ v, X v = true ∧ F j v = true) ∧
    (∃ v, F j v = true ∧ X v = false) ∧ (∃ v, X v = true ∧ F j v = false)

def finList : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => ⟨k, Nat.lt_succ_self k⟩ :: (finList k).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem finList_length (k : Nat) : (finList k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finList, ih]

theorem finList_mem {k : Nat} (j : Fin k) : j ∈ finList k := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finList, List.mem_cons, List.mem_map]
    by_cases hlt : j.val < k
    · exact Or.inr ⟨⟨j.val, hlt⟩, ih ⟨j.val, hlt⟩, rfl⟩
    · exact Or.inl (Fin.ext (by have := j.isLt; dsimp; omega))

def primalList {m k : Nat} (F : Fin k → Mask m) : List (Mask m) :=
  (finList k).map F ++ (finList k).map (fun j => complMask (F j))

def badCandidatesList {m k : Nat} (F : Fin k → Mask m) : List (Mask m) :=
  (finList k).flatMap (fun j =>
    ((finList m).filter (fun v => !F j v)).map (fun v => insertMask (F j) v))

def badListOf {m k : Nat} (F : Fin k → Mask m) : List (Mask m) :=
  (badCandidatesList F).filter (minHitBool (primalList F))

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hf : ∀ a, a ∈ l → (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf hd List.mem_cons_self
    have h2 := ih (fun a ha => hf a (List.mem_cons_of_mem hd ha))
    have hmul : (tl.length + 1) * B = tl.length * B + B := Nat.succ_mul tl.length B
    omega

theorem primal_bad_lengths {m k : Nat} (F : Fin k → Mask m) :
    (primalList F).length = 2 * k ∧ (badListOf F).length ≤ k * m := by
  constructor
  · simp [primalList, finList_length]; omega
  · refine Nat.le_trans (List.length_filter_le _ _) ?_
    have h := length_flatMap_le (finList k)
      (fun j => ((finList m).filter (fun v => !F j v)).map (fun v => insertMask (F j) v)) m
      (fun j _ => by
        rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [finList_length]; exact Nat.le_refl m))
    simpa [badCandidatesList, finList_length] using h

theorem hits_primalList {m k : Nat} (F : Fin k → Mask m) (X : Mask m) :
    Hits (primalList F) X ↔
      ∀ j : Fin k, (∃ v, X v = true ∧ F j v = true) ∧ (∃ v, X v = true ∧ F j v = false) := by
  constructor
  · intro h j
    have h1 := h (F j) (List.mem_append_left _ (List.mem_map_of_mem (finList_mem j)))
    have h2 := h (complMask (F j)) (List.mem_append_right _ (List.mem_map_of_mem (finList_mem j)))
    refine ⟨h1, ?_⟩
    obtain ⟨v, hvX, hvC⟩ := h2
    exact ⟨v, hvX, by simpa [complMask] using hvC⟩
  · intro h T hT
    simp only [primalList, List.mem_append, List.mem_map] at hT
    rcases hT with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact (h j).1
    · obtain ⟨v, hvX, hvF⟩ := (h j).2
      exact ⟨v, hvX, by simp [complMask, hvF]⟩

def anchoredArr {m k : Nat} (F : Fin k → Mask m) : Fin (m + 1) → Fin k → Bool :=
  fun r j => if h : r.val = 0 then false else F j ⟨r.val - 1, by omega⟩

theorem anchored_strength2_iff {m k : Nat} (F : Fin k → Mask m) :
    Strength (anchoredArr F) 2 ↔
      ∀ i j : Fin k, i ≠ j →
        (∃ v : Fin m, F i v = true ∧ F j v = true) ∧
        (∃ v : Fin m, F i v = true ∧ F j v = false) := by
  constructor
  · intro h i j hne
    constructor
    · obtain ⟨r, hr⟩ := h (pairMask i j) (cardMask_pair i j hne) (fun _ => true)
      have hi := hr i (by simp [pairMask])
      have hj := hr j (by simp [pairMask])
      by_cases hr0 : r.val = 0
      · simp [anchoredArr, hr0] at hi
      · exact ⟨⟨r.val - 1, by omega⟩, by simpa [anchoredArr, hr0] using hi,
          by simpa [anchoredArr, hr0] using hj⟩
    · obtain ⟨r, hr⟩ := h (pairMask i j) (cardMask_pair i j hne) (fun z => decide (z = i))
      have hi := hr i (by simp [pairMask])
      have hj := hr j (by simp [pairMask])
      by_cases hr0 : r.val = 0
      · simp [anchoredArr, hr0] at hi
      · exact ⟨⟨r.val - 1, by omega⟩, by simpa [anchoredArr, hr0] using hi,
          by simpa [anchoredArr, hr0, Ne.symm hne] using hj⟩
  · intro h S hS x
    let elems := maskElems S
    have hlen : elems.length = 2 := (maskElems_length S).trans hS
    have hnd : elems.Nodup := maskElems_nodup S
    cases he : elems with
    | nil => rw [he] at hlen; cases hlen
    | cons a tl =>
      cases htl : tl with
      | nil => rw [he, htl] at hlen; cases hlen
      | cons b tl2 =>
        cases htl2 : tl2 with
        | cons _ _ => rw [he, htl, htl2] at hlen; simp at hlen
        | nil =>
          have hab : a ≠ b := by
            rw [he, htl, htl2] at hnd
            intro hEq
            have h1 := (List.nodup_cons.mp hnd).1
            rw [hEq] at h1; exact h1 List.mem_cons_self
          have hmem : ∀ z : Fin k, S z = true → z = a ∨ z = b := by
            intro z hz
            have hm : z ∈ elems := (maskElems_mem S z).mpr hz
            rw [he, htl, htl2] at hm
            simpa using hm
          cases hxa : x a <;> cases hxb : x b
          · refine ⟨⟨0, Nat.zero_lt_succ m⟩, fun z hz => ?_⟩
            rcases hmem z hz with rfl | rfl <;> simp [anchoredArr, hxa, hxb]
          · obtain ⟨v, hvb, hva⟩ := (h b a (Ne.symm hab)).2
            refine ⟨⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩, fun z hz => ?_⟩
            rcases hmem z hz with rfl | rfl <;> simp [anchoredArr, hva, hvb, hxa, hxb]
          · obtain ⟨v, hva, hvb⟩ := (h a b hab).2
            refine ⟨⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩, fun z hz => ?_⟩
            rcases hmem z hz with rfl | rfl <;> simp [anchoredArr, hva, hvb, hxa, hxb]
          · obtain ⟨v, hva, hvb⟩ := (h a b hab).1
            refine ⟨⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩, fun z hz => ?_⟩
            rcases hmem z hz with rfl | rfl <;> simp [anchoredArr, hva, hvb, hxa, hxb]

theorem anchored_extension_iff {m k : Nat} (F : Fin k → Mask m)
    (hM : Strength (anchoredArr F) 2) :
    Extends (anchoredArr F) 2 ↔ ∃ X : Mask m, ValidSupport F X := by
  rw [(class_lemma_and_extension_iff.2.1 (anchoredArr F) 1 hM)]
  constructor
  · rintro ⟨c, hc⟩
    let c0 := c ⟨0, Nat.zero_lt_succ m⟩
    let X : Mask m := fun v => decide (c ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ ≠ c0)
    have get (j : Fin k) (a b : Bool) : ∃ r, anchoredArr F r j = a ∧ c r = b := by
      obtain ⟨r, hr, hb⟩ := hc (singleMask j) (cardMask_single j) (fun _ => a) b
      exact ⟨r, hr j (by simp [singleMask]), hb⟩
    refine ⟨X, fun j => ?_⟩
    have hi : ∃ v, X v = true ∧ F j v = true := by
      obtain ⟨r, hr, hb⟩ := get j true (!c0)
      by_cases hr0 : r.val = 0
      · simp [anchoredArr, hr0] at hr
      · let v : Fin m := ⟨r.val - 1, by omega⟩
        have hreq : (⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ : Fin (m + 1)) = r := Fin.ext (by dsimp [v]; omega)
        refine ⟨v, ?_, by simpa [anchoredArr, hr0, v] using hr⟩
        simp only [X, hreq, hb, decide_eq_true_eq]
        cases c0 <;> decide
    have ho : ∃ v, F j v = true ∧ X v = false := by
      obtain ⟨r, hr, hb⟩ := get j true c0
      by_cases hr0 : r.val = 0
      · simp [anchoredArr, hr0] at hr
      · let v : Fin m := ⟨r.val - 1, by omega⟩
        have hreq : (⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ : Fin (m + 1)) = r := Fin.ext (by dsimp [v]; omega)
        refine ⟨v, by simpa [anchoredArr, hr0, v] using hr, ?_⟩
        simp [X, hreq, hb]
    have he : ∃ v, X v = true ∧ F j v = false := by
      obtain ⟨r, hr, hb⟩ := get j false (!c0)
      by_cases hr0 : r.val = 0
      · have hreq : r = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hr0
        rw [hreq] at hb
        change c0 = !c0 at hb
        cases hcc : c0 <;> simp [hcc] at hb
      · let v : Fin m := ⟨r.val - 1, by omega⟩
        have hreq : (⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ : Fin (m + 1)) = r := Fin.ext (by dsimp [v]; omega)
        refine ⟨v, ?_, by simpa [anchoredArr, hr0, v] using hr⟩
        simp only [X, hreq, hb, decide_eq_true_eq]
        cases c0 <;> decide
    exact ⟨hi, ho, he⟩
  · rintro ⟨X, hX⟩
    let c : Fin (m + 1) → Bool := fun r => if h : r.val = 0 then false else X ⟨r.val - 1, by omega⟩
    refine ⟨c, ?_⟩
    intro S hS x b
    let elems := maskElems S
    have hlen : elems.length = 1 := (maskElems_length S).trans hS
    cases he : elems with
    | nil => rw [he] at hlen; cases hlen
    | cons j tl =>
      cases htl : tl with
      | cons _ _ => rw [he, htl] at hlen; simp only [List.length_cons] at hlen; omega
      | nil =>
        have hmem : ∀ z, S z = true → z = j := by
          intro z hz
          have hm : z ∈ elems := (maskElems_mem S z).mpr hz
          rw [he, htl] at hm; simpa using hm
        cases hxj : x j <;> cases b
        · refine ⟨⟨0, Nat.zero_lt_succ m⟩, fun z hz => ?_, rfl⟩
          rw [hmem z hz]; simp only [anchoredArr, ↓reduceDIte, hxj]
        · obtain ⟨v, hvX, hvF⟩ := (hX j).2.2
          refine ⟨⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩, fun z hz => ?_,
            by simp only [c, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hvX]⟩
          rw [hmem z hz]; simp only [anchoredArr, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hvF, hxj]
        · obtain ⟨v, hvF, hvX⟩ := (hX j).2.1
          refine ⟨⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩, fun z hz => ?_,
            by simp only [c, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hvX]⟩
          rw [hmem z hz]; simp only [anchoredArr, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hvF, hxj]
        · obtain ⟨v, hvX, hvF⟩ := (hX j).1
          refine ⟨⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩, fun z hz => ?_,
            by simp only [c, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hvX]⟩
          rw [hmem z hz]; simp only [anchoredArr, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hvF, hxj]

theorem forward_nondual_core {m k : Nat} (F : Fin k → Mask m)
    (hcross : ∀ i j : Fin k, i ≠ j →
      (∃ v, F i v = true ∧ F j v = true) ∧ (∃ v, F i v = true ∧ F j v = false))
    (hne : ∀ j : Fin k, NonemptyMask (F j)) :
    (∃ X : Mask m, ValidSupport F X) ↔ NonDuality (primalList F) (badListOf F) := by
  have candHit : ∀ j : Fin k, ∀ v : Fin m, F j v = false → Hits (primalList F) (insertMask (F j) v) := by
    intro j v hv
    rw [hits_primalList]
    intro i
    by_cases hji : j = i
    · subst hji
      obtain ⟨w, hw⟩ := hne j
      exact ⟨⟨w, by unfold insertMask; by_cases hwv : w = v <;> simp [hwv, hw], hw⟩,
             ⟨v, by simp [insertMask], hv⟩⟩
    · obtain ⟨⟨w, hwj, hwi⟩, ⟨z, hzj, hzi⟩⟩ := hcross j i hji
      exact ⟨⟨w, by unfold insertMask; by_cases h : w = v <;> simp [h, hwj], hwi⟩,
             ⟨z, by unfold insertMask; by_cases h : z = v <;> simp [h, hzj], hzi⟩⟩
  have bad_iff : ∀ X : Mask m, MinHit (primalList F) X →
      ((∃ B, B ∈ badListOf F ∧ SameMask B X) ↔ ∃ j : Fin k, SubMask (F j) X) := by
    intro X hX
    constructor
    · rintro ⟨B, hB, hBX⟩
      rw [badListOf, List.mem_filter] at hB
      simp only [badCandidatesList, List.mem_flatMap, List.mem_map, List.mem_filter] at hB
      obtain ⟨⟨j, _, v, ⟨_, _⟩, rfl⟩, _⟩ := hB
      refine ⟨j, fun w hw => ?_⟩
      rw [← hBX w]; unfold insertMask; by_cases hwv : w = v <;> simp [hwv, hw]
    · rintro ⟨j, hj⟩
      obtain ⟨v, hvX, hvF⟩ := ((hits_primalList F X).mp hX.1 j).2
      have hsub : SubMask (insertMask (F j) v) X := by
        intro w hw
        unfold insertMask at hw
        by_cases hwv : w = v
        · subst hwv; exact hvX
        · simp only [hwv, ↓reduceIte] at hw; exact hj w hw
      have hback := hX.2 (insertMask (F j) v) hsub (candHit j v hvF)
      have hsame : SameMask (insertMask (F j) v) X := by
        intro w
        cases h1 : insertMask (F j) v w
        · cases h2 : X w
          · rfl
          · have := hback w h2; rw [h1] at this; cases this
        · exact (hsub w h1).symm
      have hminB : MinHit (primalList F) (insertMask (F j) v) := by
        refine ⟨candHit j v hvF, ?_⟩
        intro Y hYB hY w hw
        have hYX : SubMask Y X := fun z hz => hsub z (hYB z hz)
        exact hX.2 Y hYX hY w (hsub w hw)
      refine ⟨insertMask (F j) v, ?_, hsame⟩
      rw [badListOf, List.mem_filter]
      refine ⟨?_, (minHitBool_eq_true _ _).mpr hminB⟩
      simp only [badCandidatesList, List.mem_flatMap, List.mem_map, List.mem_filter]
      exact ⟨j, finList_mem j, v, ⟨finList_mem v, by simp [hvF]⟩, rfl⟩
  constructor
  · rintro ⟨X, hX⟩ heq
    have hh : Hits (primalList F) X := (hits_primalList F X).mpr (fun j => ⟨(hX j).1, (hX j).2.2⟩)
    obtain ⟨Y, hYX, hY⟩ := minimal_hit_subset (primalList F) X hh
    have hb := (heq Y).mp hY
    obtain ⟨j, hj⟩ := (bad_iff Y hY).mp hb
    obtain ⟨v, hvF, hvX⟩ := (hX j).2.1
    have := hYX v (hj v hvF)
    rw [hvX] at this; cases this
  · intro hneq
    let P : Mask m → Bool := fun X => !minHitBool (primalList F) X || (badListOf F).any (sameMaskBool X)
    have hnotAll : ¬ ∀ X : Mask m, P X = true := by
      intro hall
      apply hneq
      intro X
      constructor
      · intro hX
        have hPX := hall X
        simp only [P, (minHitBool_eq_true _ _).mpr hX, Bool.not_true, Bool.false_or] at hPX
        have aux : ∀ L : List (Mask m), L.any (sameMaskBool X) = true → ∃ B, B ∈ L ∧ SameMask B X := by
          intro L; induction L with
          | nil => intro ht; cases ht
          | cons hd tl iht =>
            simp only [List.any_cons, Bool.or_eq_true]
            rintro (h1 | h2)
            · exact ⟨hd, List.mem_cons_self, fun v => ((sameMaskBool_eq_true X hd).mp h1 v).symm⟩
            · obtain ⟨B, hBm, hBX⟩ := iht h2
              exact ⟨B, List.mem_cons_of_mem hd hBm, hBX⟩
        exact aux (badListOf F) hPX
      · rintro ⟨B, hB, hBX⟩
        rw [badListOf, List.mem_filter] at hB
        have hminB := (minHitBool_eq_true _ _).mp hB.2
        refine ⟨fun T hT => ?_, fun Y hYX hY v hvX => ?_⟩
        · obtain ⟨v, hvB, hvT⟩ := hminB.1 T hT
          exact ⟨v, (hBX v) ▸ hvB, hvT⟩
        · have hYB : SubMask Y B := fun z hz => (hBX z).symm ▸ hYX z hz
          exact hminB.2 Y hYB hY v ((hBX v).symm ▸ hvX)
    obtain ⟨X, hXfalse⟩ := existsMask_of_not_forall m P hnotAll
    simp only [P, Bool.or_eq_false_iff, Bool.not_eq_false'] at hXfalse
    have hminX := (minHitBool_eq_true _ _).mp hXfalse.1
    have hnotBad : ¬ ∃ B, B ∈ badListOf F ∧ SameMask B X := by
      rintro ⟨B, hB, hBX⟩
      have h1 : (badListOf F).any (sameMaskBool X) = true := by
        rw [List.any_eq_true]
        exact ⟨B, hB, (sameMaskBool_eq_true X B).mpr (fun v => (hBX v).symm)⟩
      rw [h1] at hXfalse; cases hXfalse.2
    refine ⟨X, fun j => ?_⟩
    have hh := (hits_primalList F X).mp hminX.1 j
    have hnsub : ¬ SubMask (F j) X := fun hsub => hnotBad ((bad_iff X hminX).mpr ⟨j, hsub⟩)
    obtain ⟨v, hvF, hvX⟩ := exists_not_subMask (F j) X hnsub
    exact ⟨hh.1, ⟨v, hvF, hvX⟩, hh.2⟩

-- Normalization (column flip at row 0)
def flipArr {R : Type} {k : Nat} (M : R → Fin k → Bool) (mask : Fin k → Bool) : R → Fin k → Bool :=
  fun r j => Bool.xor (M r j) (mask j)

theorem strength_flip_iff {R : Type} {k : Nat} (M : R → Fin k → Bool) (mask : Fin k → Bool) (t : Nat) :
    Strength (flipArr M mask) t ↔ Strength M t := by
  have invol : ∀ a b : Bool, Bool.xor (Bool.xor a b) b = a := by decide
  have fwd : ∀ (A : R → Fin k → Bool), Strength A t → Strength (flipArr A mask) t := by
    intro A hA S hS x
    obtain ⟨r, hr⟩ := hA S hS (fun j => Bool.xor (x j) (mask j))
    exact ⟨r, fun j hj => by rw [flipArr, hr j hj, invol]⟩
  constructor
  · intro h
    have heq : flipArr (flipArr M mask) mask = M := by
      funext r j; exact invol _ _
    exact heq ▸ fwd _ h
  · exact fwd M

theorem extends_flip_iff {R : Type} {k : Nat} (M : R → Fin k → Bool) (mask : Fin k → Bool) (t : Nat) :
    Extends (flipArr M mask) t ↔ Extends M t := by
  let mask' : Fin (k + 1) → Bool := fun j => if h : j.val < k then mask ⟨j.val, h⟩ else false
  have heq : ∀ c : R → Bool, appendCol (flipArr M mask) c = flipArr (appendCol M c) mask' := by
    intro c; funext r j
    unfold appendCol flipArr mask'
    by_cases h : j.val < k <;> simp [h]
  constructor
  · rintro ⟨c, hc⟩; rw [heq c, strength_flip_iff] at hc; exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; rw [heq c, strength_flip_iff]; exact hc

def normalizedFam {m k : Nat} (M : Fin (m + 1) → Fin k → Bool) : Fin k → Mask m :=
  fun j v => Bool.xor (M ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ j) (M ⟨0, Nat.zero_lt_succ m⟩ j)

theorem anchored_normalizedFam_eq {m k : Nat} (M : Fin (m + 1) → Fin k → Bool) :
    anchoredArr (normalizedFam M) = flipArr M (M ⟨0, Nat.zero_lt_succ m⟩) := by
  funext r j
  unfold anchoredArr normalizedFam flipArr
  by_cases hr0 : r.val = 0
  · have hreq : r = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hr0
    subst hreq; simp
  · have hreq : (⟨(r.val - 1) + 1, by omega⟩ : Fin (m + 1)) = r := Fin.ext (by dsimp; omega)
    simp [hr0, hreq]

/-- Target 5: Strength-2 forward clutter reduction (flip invariance, anchored normalization,
    clutter minimality, non-empty edges, and exact size bounds `≤ 2k` and `≤ k*m`). -/
theorem strength2_forward_clutter_reduction :
    (∀ {R : Type} {k : Nat} (M : R → Fin k → Bool) (mask : Fin k → Bool) (t : Nat),
      (Strength (flipArr M mask) t ↔ Strength M t) ∧ (Extends (flipArr M mask) t ↔ Extends M t)) ∧
    (∀ {m k : Nat} (M : Fin (m + 1) → Fin k → Bool), 2 ≤ k → Strength M 2 →
      let F := normalizedFam M
      let G := minimize (primalList F)
      let H := badListOf F
      Clutter G ∧ Clutter H ∧
      (Extends M 2 ↔ NonDuality G H) ∧
      G.length ≤ 2 * k ∧ H.length ≤ k * m ∧
      (∀ T, T ∈ G → NonemptyMask T) ∧ (∀ X, X ∈ H → NonemptyMask X)) := by
  refine ⟨fun M mask t => ⟨strength_flip_iff M mask t, extends_flip_iff M mask t⟩, ?_⟩
  intro m k M hk hM
  let F := normalizedFam M
  have hnorm : Strength (anchoredArr F) 2 := by
    change Strength (anchoredArr (normalizedFam M)) 2
    rw [anchored_normalizedFam_eq, strength_flip_iff]
    exact hM
  have hext : Extends (anchoredArr F) 2 ↔ Extends M 2 := by
    change Extends (anchoredArr (normalizedFam M)) 2 ↔ Extends M 2
    rw [anchored_normalizedFam_eq, extends_flip_iff]
  have hcross := (anchored_strength2_iff F).mp hnorm
  have hother : ∀ j : Fin k, ∃ i : Fin k, i ≠ j := by
    intro j
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun he => by have hval : 1 = j.val := congrArg Fin.val he; omega⟩
    · exact ⟨⟨0, by omega⟩, fun he => by have hval : 0 = j.val := congrArg Fin.val he; omega⟩
  have hne : ∀ j : Fin k, NonemptyMask (F j) := by
    intro j
    obtain ⟨i, hij⟩ := hother j
    obtain ⟨v, hv, _⟩ := (hcross j i (Ne.symm hij)).1
    exact ⟨v, hv⟩
  have hmin := minimize_correct (primalList F)
  have hlen := primal_bad_lengths F
  refine ⟨hmin.1, ?_, ?_, Nat.le_trans hmin.2.1 (Nat.le_of_eq hlen.1), hlen.2, ?_, ?_⟩
  · intro A hA B hB hAB
    rw [badListOf, List.mem_filter] at hA hB
    exact ((minHitBool_eq_true _ _).mp hB.2).2 A hAB ((minHitBool_eq_true _ _).mp hA.2).1
  · have hnd_eq : NonDuality (minimize (primalList F)) (badListOf F) ↔
        NonDuality (primalList F) (badListOf F) := by
      unfold NonDuality
      have hmh : ∀ X, MinHit (minimize (primalList F)) X ↔ MinHit (primalList F) X := by
        intro X; unfold MinHit
        simp only [hmin.2.2]
      constructor
      · intro h hall; exact h (fun X => (hmh X).trans (hall X))
      · intro h hall; exact h (fun X => (hmh X).symm.trans (hall X))
    exact hext.symm.trans ((anchored_extension_iff F hnorm).trans
      ((forward_nondual_core F hcross hne).trans hnd_eq.symm))
  · intro T hT
    rw [minimize, List.mem_filter] at hT
    simp only [primalList, List.mem_append, List.mem_map] at hT
    rcases hT.1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact hne j
    · obtain ⟨i, hij⟩ := hother j
      obtain ⟨v, _, hv⟩ := (hcross i j hij).2
      exact ⟨v, by change (!F j v) = true; rw [hv]; rfl⟩
  · intro X hX
    rw [badListOf, List.mem_filter] at hX
    have hm := (minHitBool_eq_true _ _).mp hX.2
    obtain ⟨v, hvX, _⟩ := hm.1 (F ⟨0, by omega⟩) (List.mem_append_left _ (List.mem_map_of_mem (finList_mem _)))
    exact ⟨v, hvX⟩

-- Reverse reduction (Eiter & Gottlob 1995 / Seymour; ArraysLean/Reverse.lean + TotalReverse.lean)
def LocalPair {n : Nat} (G H : List (Mask n)) : Prop :=
  G ≠ [] ∧ H ≠ [] ∧ (∀ A, A ∈ G → MinHit H A) ∧ (∀ B, B ∈ H → MinHit G B)

def localPairBool {n : Nat} (G H : List (Mask n)) : Bool :=
  !G.isEmpty && !H.isEmpty && G.all (minHitBool H) && H.all (minHitBool G)

theorem localPairBool_eq_true {n : Nat} (G H : List (Mask n)) :
    localPairBool G H = true ↔ LocalPair G H := by
  unfold localPairBool LocalPair
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
             List.all_eq_true, minHitBool_eq_true]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

def symFam {n : Nat} (G H : List (Mask n)) : Fin (G.length + H.length + 1) → Mask (n + 2) :=
  fun col v =>
    if hc0 : col.val = 0 then
      decide (v.val = n ∨ v.val = n + 1)
    else if hcg : col.val - 1 < G.length then
      let A := G[col.val - 1]'hcg
      if hv : v.val < n then A ⟨v.val, hv⟩ else decide (v.val = n)
    else
      let B := H[col.val - 1 - G.length]'(by omega)
      if hv : v.val < n then B ⟨v.val, hv⟩ else decide (v.val = n + 1)

theorem reverse_support_iff {n : Nat} (G H : List (Mask n))
    (hGn : G ≠ []) (hH : ∀ B, B ∈ H → MinHit G B) :
    (∃ X : Mask (n + 2), ValidSupport (symFam G H) X) ↔ NonDuality G H := by
  let vn : Fin (n + 2) := ⟨n, by omega⟩
  let vn1 : Fin (n + 2) := ⟨n + 1, by omega⟩
  let col0 : Fin (G.length + H.length + 1) := ⟨0, by omega⟩
  constructor
  · rintro ⟨X, hX⟩ heq
    let Y : Mask n := fun v => X ⟨v.val, by omega⟩
    have hsplit := hX col0
    have hyz : X vn = true ∨ X vn1 = true := by
      obtain ⟨v, hvX, hvF⟩ := hsplit.1
      simp only [symFam, col0, ↓reduceDIte, decide_eq_true_eq] at hvF
      rcases hvF with hv | hv
      · exact Or.inl ((Fin.ext hv : v = vn) ▸ hvX)
      · exact Or.inr ((Fin.ext hv : v = vn1) ▸ hvX)
    have hnotboth : ¬ (X vn = true ∧ X vn1 = true) := by
      rintro ⟨h1, h2⟩
      obtain ⟨v, hvF, hvX⟩ := hsplit.2.1
      simp only [symFam, col0, ↓reduceDIte, decide_eq_true_eq] at hvF
      rcases hvF with hv | hv
      · have : v = vn := Fin.ext hv; rw [this, h1] at hvX; cases hvX
      · have : v = vn1 := Fin.ext hv; rw [this, h2] at hvX; cases hvX
    rcases hyz with hy | hz
    · have hnz : X vn1 = false := by
        cases hx : X vn1
        · rfl
        · exact False.elim (hnotboth ⟨hy, hx⟩)
      have hitH : Hits H Y := by
        intro B hB
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hB
        let colB : Fin (G.length + H.length + 1) := ⟨1 + G.length + idx, by omega⟩
        obtain ⟨v, hvX, hvF⟩ := (hX colB).1
        by_cases hvn : v.val < n
        · have hne0 : colB.val ≠ 0 := by dsimp [colB]; omega
          have hng : ¬ (colB.val - 1 < G.length) := by dsimp [colB]; omega
          have hidx' : colB.val - 1 - G.length = idx := by dsimp [colB]; omega
          simp only [symFam, hne0, hng, ↓reduceDIte, hvn] at hvF
          have hget2 : H[colB.val - 1 - G.length]'(by omega) = B := by
            rw [← hget]; congr 1
          rw [hget2] at hvF
          exact ⟨⟨v.val, hvn⟩, hvX, hvF⟩
        · have hne0 : colB.val ≠ 0 := by dsimp [colB]; omega
          have hng : ¬ (colB.val - 1 < G.length) := by dsimp [colB]; omega
          simp only [symFam, hne0, hng, ↓reduceDIte, hvn, decide_eq_true_eq] at hvF
          have : v = vn1 := Fin.ext hvF
          rw [this, hnz] at hvX; cases hvX
      have hitTr : ∀ Z, MinHit G Z → ∃ v, Y v = true ∧ Z v = true := by
        intro Z hZ
        obtain ⟨B, hB, hBZ⟩ := (heq Z).mp hZ
        obtain ⟨v, hvY, hvB⟩ := hitH B hB
        exact ⟨v, hvY, (hBZ v) ▸ hvB⟩
      obtain ⟨A, hAG, hAY⟩ := (hits_transversals_iff G Y).mp hitTr
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hAG
      let colA : Fin (G.length + H.length + 1) := ⟨1 + idx, by omega⟩
      obtain ⟨v, hvF, hvX⟩ := (hX colA).2.1
      have hne0 : colA.val ≠ 0 := by dsimp [colA]; omega
      have hcg : colA.val - 1 < G.length := by dsimp [colA]; omega
      have hidx' : colA.val - 1 = idx := by dsimp [colA]; omega
      by_cases hvn : v.val < n
      · simp only [symFam, hne0, hcg, ↓reduceDIte, hvn] at hvF
        have hget2 : G[colA.val - 1]'hcg = A := by rw [← hget]; congr 1
        rw [hget2] at hvF
        have hYv := hAY ⟨v.val, hvn⟩ hvF
        have hYv' : X v = true := hYv
        rw [hvX] at hYv'; cases hYv'
      · simp only [symFam, hne0, hcg, ↓reduceDIte, hvn, decide_eq_true_eq] at hvF
        have : v = vn := Fin.ext hvF
        rw [this, hy] at hvX; cases hvX
    · have hny : X vn = false := by
        cases hx : X vn
        · rfl
        · exact False.elim (hnotboth ⟨hx, hz⟩)
      have hitG : Hits G Y := by
        intro A hA
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hA
        let colA : Fin (G.length + H.length + 1) := ⟨1 + idx, by omega⟩
        obtain ⟨v, hvX, hvF⟩ := (hX colA).1
        have hne0 : colA.val ≠ 0 := by dsimp [colA]; omega
        have hcg : colA.val - 1 < G.length := by dsimp [colA]; omega
        have hidx' : colA.val - 1 = idx := by dsimp [colA]; omega
        by_cases hvn : v.val < n
        · simp only [symFam, hne0, hcg, ↓reduceDIte, hvn] at hvF
          have hget2 : G[colA.val - 1]'hcg = A := by rw [← hget]; congr 1
          rw [hget2] at hvF
          exact ⟨⟨v.val, hvn⟩, hvX, hvF⟩
        · simp only [symFam, hne0, hcg, ↓reduceDIte, hvn, decide_eq_true_eq] at hvF
          have : v = vn := Fin.ext hvF
          rw [this, hny] at hvX; cases hvX
      obtain ⟨Z, hZY, hZ⟩ := minimal_hit_subset G Y hitG
      obtain ⟨B, hBH, hBZ⟩ := (heq Z).mp hZ
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hBH
      let colB : Fin (G.length + H.length + 1) := ⟨1 + G.length + idx, by omega⟩
      obtain ⟨v, hvF, hvX⟩ := (hX colB).2.1
      have hne0 : colB.val ≠ 0 := by dsimp [colB]; omega
      have hng : ¬ (colB.val - 1 < G.length) := by dsimp [colB]; omega
      have hidx' : colB.val - 1 - G.length = idx := by dsimp [colB]; omega
      by_cases hvn : v.val < n
      · simp only [symFam, hne0, hng, ↓reduceDIte, hvn] at hvF
        have hget2 : H[colB.val - 1 - G.length]'(by omega) = B := by rw [← hget]; congr 1
        rw [hget2] at hvF
        have hZv : Z ⟨v.val, hvn⟩ = true := (hBZ ⟨v.val, hvn⟩) ▸ hvF
        have hYv := hZY ⟨v.val, hvn⟩ hZv
        have hYv' : X v = true := hYv
        rw [hvX] at hYv'; cases hYv'
      · simp only [symFam, hne0, hng, ↓reduceDIte, hvn, decide_eq_true_eq] at hvF
        have : v = vn1 := Fin.ext hvF
        rw [this, hz] at hvX; cases hvX
  · intro hneq
    let P : Mask n → Bool := fun Y => !minHitBool G Y || H.any (sameMaskBool Y)
    have hnotAll : ¬ ∀ Y : Mask n, P Y = true := by
      intro hall
      apply hneq
      intro Y
      constructor
      · intro hY
        have hPY := hall Y
        simp only [P, (minHitBool_eq_true G Y).mpr hY, Bool.not_true, Bool.false_or] at hPY
        have aux : ∀ L : List (Mask n), L.any (sameMaskBool Y) = true → ∃ B, B ∈ L ∧ SameMask B Y := by
          intro L; induction L with
          | nil => intro ht; cases ht
          | cons hd tl iht =>
            simp only [List.any_cons, Bool.or_eq_true]
            rintro (h1 | h2)
            · exact ⟨hd, List.mem_cons_self, fun v => ((sameMaskBool_eq_true Y hd).mp h1 v).symm⟩
            · obtain ⟨B, hBm, hBY⟩ := iht h2
              exact ⟨B, List.mem_cons_of_mem hd hBm, hBY⟩
        exact aux H hPY
      · rintro ⟨B, hBH, hBY⟩
        have hminB := hH B hBH
        refine ⟨fun A hA => ?_, fun Z hZY hZ v hvY => ?_⟩
        · obtain ⟨v, hvB, hvA⟩ := hminB.1 A hA
          exact ⟨v, (hBY v) ▸ hvB, hvA⟩
        · exact hminB.2 Z (fun z hz => (hBY z).symm ▸ hZY z hz) hZ v ((hBY v).symm ▸ hvY)
    obtain ⟨Y, hYf⟩ := existsMask_of_not_forall n P hnotAll
    simp only [P, Bool.or_eq_false_iff, Bool.not_eq_false'] at hYf
    have hY := (minHitBool_eq_true G Y).mp hYf.1
    have hYnotH : ∀ B, B ∈ H → ¬ SameMask B Y := by
      intro B hBH hBY
      have h1 : H.any (sameMaskBool Y) = true := by
        rw [List.any_eq_true]
        exact ⟨B, hBH, (sameMaskBool_eq_true Y B).mpr (fun v => (hBY v).symm)⟩
      rw [h1] at hYf; cases hYf.2
    have hYne : NonemptyMask Y := by
      cases hG : G with
      | nil => exact False.elim (hGn hG)
      | cons A _ =>
        obtain ⟨v, hvY, _⟩ := hY.1 A (by rw [hG]; exact List.mem_cons_self)
        exact ⟨v, hvY⟩
    let X : Mask (n + 2) := fun v => if hv : v.val < n then Y ⟨v.val, hv⟩ else decide (v.val = n + 1)
    have hvn_not : ¬ (vn.val < n) := by dsimp [vn]; omega
    have hvn1_not : ¬ (vn1.val < n) := by dsimp [vn1]; omega
    have hvn1_ne : vn1.val ≠ n := by dsimp [vn1]; omega
    have hvn_ne1 : vn.val ≠ n + 1 := by dsimp [vn]; omega
    have hXvn1 : X vn1 = true := by simp only [X, hvn1_not, ↓reduceDIte, vn1, decide_true]
    have hXvn : X vn = false := by simp only [X, hvn_not, ↓reduceDIte, decide_eq_false hvn_ne1]
    refine ⟨X, fun col => ?_⟩
    by_cases hc0 : col.val = 0
    · obtain ⟨v, hvY⟩ := hYne
      refine ⟨⟨vn1, hXvn1, by simp only [symFam, hc0, ↓reduceDIte, vn1]; exact decide_eq_true (Or.inr trivial)⟩,
              ⟨vn, by simp only [symFam, hc0, ↓reduceDIte, vn]; exact decide_eq_true (Or.inl trivial), hXvn⟩,
              ⟨⟨v.val, by omega⟩, by simp only [X, v.isLt, ↓reduceDIte, hvY], by
                simp only [symFam, hc0, ↓reduceDIte]
                exact decide_eq_false (fun h => by rcases h with h | h <;> omega)⟩⟩
    · by_cases hcg : col.val - 1 < G.length
      · let A := G[col.val - 1]'hcg
        obtain ⟨v, hvY, hvA⟩ := hY.1 A (List.getElem_mem hcg)
        refine ⟨⟨⟨v.val, by omega⟩, by simp only [X, v.isLt, ↓reduceDIte, hvY],
                  by simp only [symFam, hc0, hcg, ↓reduceDIte, v.isLt]; exact hvA⟩,
                ⟨vn, by simp only [symFam, hc0, hcg, ↓reduceDIte, hvn_not, vn, decide_true], hXvn⟩,
                ⟨vn1, hXvn1, by simp only [symFam, hc0, hcg, ↓reduceDIte, hvn1_not, decide_eq_false hvn1_ne]⟩⟩
      · have hch : col.val - 1 - G.length < H.length := by omega
        let B := H[col.val - 1 - G.length]'hch
        have hBm : B ∈ H := List.getElem_mem hch
        have hBmin := hH B hBm
        have hnotBY : ¬ SubMask B Y := by
          intro hsub
          have hback := hY.2 B hsub hBmin.1
          apply hYnotH B hBm
          intro v
          cases hBv : B v
          · cases hYv : Y v
            · rfl
            · have := hback v hYv; rw [hBv] at this; cases this
          · exact (hsub v hBv).symm
        have hnotYB : ¬ SubMask Y B := by
          intro hsub
          have hback := hBmin.2 Y hsub hY.1
          apply hYnotH B hBm
          intro v
          cases hYv : Y v
          · cases hBv : B v
            · rfl
            · have := hback v hBv; rw [hYv] at this; cases this
          · exact hsub v hYv
        obtain ⟨v, hvB, hvY⟩ := exists_not_subMask B Y hnotBY
        obtain ⟨w, hwY, hwB⟩ := exists_not_subMask Y B hnotYB
        refine ⟨⟨vn1, hXvn1, by simp only [symFam, hc0, hcg, ↓reduceDIte, hvn1_not, vn1, decide_true]⟩,
                ⟨⟨v.val, by omega⟩, by simp only [symFam, hc0, hcg, ↓reduceDIte, v.isLt]; exact hvB,
                  by simp only [X, v.isLt, ↓reduceDIte, hvY]⟩,
                ⟨⟨w.val, by omega⟩, by simp only [X, w.isLt, ↓reduceDIte, hwY],
                  by simp only [symFam, hc0, hcg, ↓reduceDIte, w.isLt]; exact hwB⟩⟩

theorem symFam_strength2 {n : Nat} (G H : List (Mask n))
    (hGnd : ∀ i j (hi : i < G.length) (hj : j < G.length), i ≠ j → ¬ SameMask (G[i]'hi) (G[j]'hj))
    (hHnd : ∀ i j (hi : i < H.length) (hj : j < H.length), i ≠ j → ¬ SameMask (H[i]'hi) (H[j]'hj))
    (hGn : G ≠ []) (hHn : H ≠ [])
    (hG : ∀ A, A ∈ G → MinHit H A) (hH : ∀ B, B ∈ H → MinHit G B) :
    Strength (anchoredArr (symFam G H)) 2 := by
  let vn : Fin (n + 2) := ⟨n, by omega⟩
  let vn1 : Fin (n + 2) := ⟨n + 1, by omega⟩
  have gne : ∀ A, A ∈ G → NonemptyMask A := by
    intro A hA
    cases hH' : H with
    | nil => exact False.elim (hHn hH')
    | cons B _ =>
      obtain ⟨v, hv, _⟩ := (hG A hA).1 B (by rw [hH']; exact List.mem_cons_self)
      exact ⟨v, hv⟩
  have hne : ∀ B, B ∈ H → NonemptyMask B := by
    intro B hB
    cases hG' : G with
    | nil => exact False.elim (hGn hG')
    | cons A _ =>
      obtain ⟨v, hv, _⟩ := (hH B hB).1 A (by rw [hG']; exact List.mem_cons_self)
      exact ⟨v, hv⟩
  have diffG : ∀ i j (hi : i < G.length) (hj : j < G.length), i ≠ j →
      ∃ v, (G[i]'hi) v = true ∧ (G[j]'hj) v = false := by
    intro i j hi hj hij
    apply exists_not_subMask
    intro hsub
    have hback := (hG _ (List.getElem_mem hj)).2 _ hsub (hG _ (List.getElem_mem hi)).1
    apply hGnd i j hi hj hij
    intro v
    cases h1 : (G[i]'hi) v
    · cases h2 : (G[j]'hj) v
      · rfl
      · have := hback v h2; rw [h1] at this; cases this
    · exact (hsub v h1).symm
  have diffH : ∀ i j (hi : i < H.length) (hj : j < H.length), i ≠ j →
      ∃ v, (H[i]'hi) v = true ∧ (H[j]'hj) v = false := by
    intro i j hi hj hij
    apply exists_not_subMask
    intro hsub
    have hback := (hH _ (List.getElem_mem hj)).2 _ hsub (hH _ (List.getElem_mem hi)).1
    apply hHnd i j hi hj hij
    intro v
    cases h1 : (H[i]'hi) v
    · cases h2 : (H[j]'hj) v
      · rfl
      · have := hback v h2; rw [h1] at this; cases this
    · exact (hsub v h1).symm
  have hvn_not : ¬ (vn.val < n) := by dsimp [vn]; omega
  have hvn1_not : ¬ (vn1.val < n) := by dsimp [vn1]; omega
  have hvn1_ne : vn1.val ≠ n := by dsimp [vn1]; omega
  have hvn_ne1 : vn.val ≠ n + 1 := by dsimp [vn]; omega
  rw [anchored_strength2_iff]
  intro i j hij
  by_cases hi0 : i.val = 0
  · have hj0 : j.val ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
    by_cases hjg : j.val - 1 < G.length
    · exact ⟨⟨vn, by simp only [symFam, hi0, ↓reduceDIte, vn]; exact decide_eq_true (Or.inl trivial),
                  by simp only [symFam, hj0, hjg, ↓reduceDIte, hvn_not, vn, decide_true]⟩,
             ⟨vn1, by simp only [symFam, hi0, ↓reduceDIte, vn1]; exact decide_eq_true (Or.inr trivial),
                   by simp only [symFam, hj0, hjg, ↓reduceDIte, hvn1_not, decide_eq_false hvn1_ne]⟩⟩
    · exact ⟨⟨vn1, by simp only [symFam, hi0, ↓reduceDIte, vn1]; exact decide_eq_true (Or.inr trivial),
                   by simp only [symFam, hj0, hjg, ↓reduceDIte, hvn1_not, vn1, decide_true]⟩,
             ⟨vn, by simp only [symFam, hi0, ↓reduceDIte, vn]; exact decide_eq_true (Or.inl trivial),
                  by simp only [symFam, hj0, hjg, ↓reduceDIte, hvn_not, decide_eq_false hvn_ne1]⟩⟩
  · by_cases hig : i.val - 1 < G.length
    · by_cases hj0 : j.val = 0
      · obtain ⟨v, hv⟩ := gne _ (List.getElem_mem hig)
        exact ⟨⟨vn, by simp only [symFam, hi0, hig, ↓reduceDIte, hvn_not, vn, decide_true],
                    by simp only [symFam, hj0, ↓reduceDIte, vn]; exact decide_eq_true (Or.inl trivial)⟩,
               ⟨⟨v.val, by omega⟩, by simp only [symFam, hi0, hig, ↓reduceDIte, v.isLt]; exact hv, by
                 simp only [symFam, hj0, ↓reduceDIte]
                 exact decide_eq_false (fun h => by rcases h with h | h <;> omega)⟩⟩
      · by_cases hjg : j.val - 1 < G.length
        · have hneIdx : i.val - 1 ≠ j.val - 1 := fun he => hij (Fin.ext (by omega))
          obtain ⟨v, hvi, hvj⟩ := diffG (i.val - 1) (j.val - 1) hig hjg hneIdx
          exact ⟨⟨vn, by simp only [symFam, hi0, hig, ↓reduceDIte, hvn_not, vn, decide_true],
                      by simp only [symFam, hj0, hjg, ↓reduceDIte, hvn_not, vn, decide_true]⟩,
                 ⟨⟨v.val, by omega⟩, by simp only [symFam, hi0, hig, ↓reduceDIte, v.isLt]; exact hvi,
                                     by simp only [symFam, hj0, hjg, ↓reduceDIte, v.isLt]; exact hvj⟩⟩
        · have hjh : j.val - 1 - G.length < H.length := by omega
          obtain ⟨v, hvB, hvA⟩ := (hH _ (List.getElem_mem hjh)).1 _ (List.getElem_mem hig)
          exact ⟨⟨⟨v.val, by omega⟩, by simp only [symFam, hi0, hig, ↓reduceDIte, v.isLt]; exact hvA,
                                      by simp only [symFam, hj0, hjg, ↓reduceDIte, v.isLt]; exact hvB⟩,
                 ⟨vn, by simp only [symFam, hi0, hig, ↓reduceDIte, hvn_not, vn, decide_true],
                      by simp only [symFam, hj0, hjg, ↓reduceDIte, hvn_not, decide_eq_false hvn_ne1]⟩⟩
    · have hih : i.val - 1 - G.length < H.length := by omega
      by_cases hj0 : j.val = 0
      · obtain ⟨v, hv⟩ := hne _ (List.getElem_mem hih)
        exact ⟨⟨vn1, by simp only [symFam, hi0, hig, ↓reduceDIte, hvn1_not, vn1, decide_true],
                     by simp only [symFam, hj0, ↓reduceDIte, vn1]; exact decide_eq_true (Or.inr trivial)⟩,
               ⟨⟨v.val, by omega⟩, by simp only [symFam, hi0, hig, ↓reduceDIte, v.isLt]; exact hv, by
                 simp only [symFam, hj0, ↓reduceDIte]
                 exact decide_eq_false (fun h => by rcases h with h | h <;> omega)⟩⟩
      · by_cases hjg : j.val - 1 < G.length
        · obtain ⟨v, hvA, hvB⟩ := (hH _ (List.getElem_mem hih)).1 _ (List.getElem_mem hjg)
          exact ⟨⟨⟨v.val, by omega⟩, by simp only [symFam, hi0, hig, ↓reduceDIte, v.isLt]; exact hvA,
                                      by simp only [symFam, hj0, hjg, ↓reduceDIte, v.isLt]; exact hvB⟩,
                 ⟨vn1, by simp only [symFam, hi0, hig, ↓reduceDIte, hvn1_not, vn1, decide_true],
                       by simp only [symFam, hj0, hjg, ↓reduceDIte, hvn1_not, decide_eq_false hvn1_ne]⟩⟩
        · have hjh : j.val - 1 - G.length < H.length := by omega
          have hneIdx : i.val - 1 - G.length ≠ j.val - 1 - G.length := fun he => hij (Fin.ext (by omega))
          obtain ⟨v, hvi, hvj⟩ := diffH (i.val - 1 - G.length) (j.val - 1 - G.length) hih hjh hneIdx
          exact ⟨⟨vn1, by simp only [symFam, hi0, hig, ↓reduceDIte, hvn1_not, vn1, decide_true],
                       by simp only [symFam, hj0, hjg, ↓reduceDIte, hvn1_not, vn1, decide_true]⟩,
                 ⟨⟨v.val, by omega⟩, by simp only [symFam, hi0, hig, ↓reduceDIte, v.isLt]; exact hvi,
                                     by simp only [symFam, hj0, hjg, ↓reduceDIte, v.isLt]; exact hvj⟩⟩

-- Deduplicate masks up to SameMask
def dedupMasks {n : Nat} : List (Mask n) → List (Mask n)
  | [] => []
  | a :: rest =>
    let d := dedupMasks rest
    if d.any (sameMaskBool a) then d else a :: d

theorem dedupMasks_length_le {n : Nat} (L : List (Mask n)) : (dedupMasks L).length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [dedupMasks]
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem dedupMasks_mem_iff {n : Nat} (L : List (Mask n)) (X : Mask n) :
    (∃ A, A ∈ dedupMasks L ∧ SameMask A X) ↔ (∃ A, A ∈ L ∧ SameMask A X) := by
  induction L with
  | nil => exact Iff.rfl
  | cons a rest ih =>
    simp only [dedupMasks]
    split
    next h =>
      rw [ih]
      constructor
      · rintro ⟨A, hA, hAX⟩; exact ⟨A, List.mem_cons_of_mem a hA, hAX⟩
      · rintro ⟨A, hA, hAX⟩
        cases hA with
        | head =>
          have ⟨B, hB, hBa⟩ := List.any_eq_true.mp h
          have hsame : SameMask B X := fun v => ((sameMaskBool_eq_true a B).mp hBa v).symm.trans (hAX v)
          exact ih.mp ⟨B, hB, hsame⟩
        | tail _ htl => exact ⟨A, htl, hAX⟩
    next =>
      constructor
      · rintro ⟨A, hA, hAX⟩
        cases hA with
        | head => exact ⟨a, List.mem_cons_self, hAX⟩
        | tail _ htl =>
          obtain ⟨B, hB, hBX⟩ := ih.mp ⟨A, htl, hAX⟩
          exact ⟨B, List.mem_cons_of_mem a hB, hBX⟩
      · rintro ⟨A, hA, hAX⟩
        cases hA with
        | head => exact ⟨a, List.mem_cons_self, hAX⟩
        | tail _ htl =>
          obtain ⟨B, hB, hBX⟩ := ih.mpr ⟨A, htl, hAX⟩
          exact ⟨B, List.mem_cons_of_mem a hB, hBX⟩

theorem dedupMasks_subset {n : Nat} (L : List (Mask n)) : ∀ A, A ∈ dedupMasks L → A ∈ L := by
  induction L with
  | nil => intro A h; cases h
  | cons a rest ih =>
    intro A hA
    simp only [dedupMasks] at hA
    split at hA
    · exact List.mem_cons_of_mem a (ih A hA)
    · cases hA with
      | head => exact List.mem_cons_self
      | tail _ htl => exact List.mem_cons_of_mem a (ih A htl)

theorem dedupMasks_pairwise_distinct {n : Nat} (L : List (Mask n)) :
    ∀ i j (hi : i < (dedupMasks L).length) (hj : j < (dedupMasks L).length),
      i ≠ j → ¬ SameMask ((dedupMasks L)[i]'hi) ((dedupMasks L)[j]'hj) := by
  induction L with
  | nil => intro i _ hi; cases hi
  | cons a rest ih =>
    simp only [dedupMasks]
    split
    next => exact ih
    next hnot =>
      intro i j hi hj hij hsame
      cases i with
      | zero =>
        cases j with
        | zero => exact hij rfl
        | succ j =>
          have hj' : j < (dedupMasks rest).length := Nat.lt_of_succ_lt_succ hj
          have h1 : (dedupMasks rest).any (sameMaskBool a) = true := by
            rw [List.any_eq_true]
            exact ⟨(dedupMasks rest)[j]'hj', List.getElem_mem hj', (sameMaskBool_eq_true _ _).mpr hsame⟩
          exact hnot h1
      | succ i =>
        cases j with
        | zero =>
          have hi' : i < (dedupMasks rest).length := Nat.lt_of_succ_lt_succ hi
          have h1 : (dedupMasks rest).any (sameMaskBool a) = true := by
            rw [List.any_eq_true]
            exact ⟨(dedupMasks rest)[i]'hi', List.getElem_mem hi',
              (sameMaskBool_eq_true _ _).mpr (fun v => (hsame v).symm)⟩
          exact hnot h1
        | succ j =>
          exact ih i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (fun h => hij (congrArg Nat.succ h)) hsame

def fixedYesArr : Fin 4 → Fin 2 → Bool := fun r j =>
  if j.val = 0 then r.val / 2 == 1 else r.val % 2 == 1

theorem fixedYes_correct : Strength fixedYesArr 2 ∧ Extends fixedYesArr 2 := by
  have hs : Strength fixedYesArr 2 := by
    intro S hS x
    have hfull : ∀ j : Fin 2, S j = true := by
      intro j
      cases hj : S j
      · have hlt : cardMask S < 2 := by
          have := cardMask_lt_of_witness (A := S) (B := fun _ => true) (fun _ _ => rfl) j hj rfl
          have h2 : cardMask (fun _ : Fin 2 => true) = 2 := by decide
          omega
        omega
      · rfl
    let rv : Nat := (if x 0 then 2 else 0) + (if x 1 then 1 else 0)
    have hrv : rv < 4 := by dsimp [rv]; cases x 0 <;> cases x 1 <;> decide
    refine ⟨⟨rv, hrv⟩, fun j _ => ?_⟩
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 => dsimp [fixedYesArr, rv]; cases x 0 <;> cases x 1 <;> decide
    | 1 => dsimp [fixedYesArr, rv]; cases x 0 <;> cases x 1 <;> decide
    | _ + 2 => omega
  refine ⟨hs, ⟨fun r => Bool.xor (fixedYesArr r 0) (fixedYesArr r 1), (class_lemma _ _ 1 hs).mpr ?_⟩⟩
  intro S hS x b
  have hex : ∃ j : Fin 2, S j = true := (cardMask_pos_iff S).mp (by omega)
  obtain ⟨j, hj⟩ := hex
  have huniq : ∀ z : Fin 2, S z = true → z = j := by
    intro z hz
    by_cases hzj : z = j
    · exact hzj
    · have hge : 2 ≤ cardMask S := by
        have hsub : SubMask (pairMask z j) S := by
          intro w hw
          unfold pairMask at hw
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
          rcases hw with rfl | rfl <;> assumption
        have := cardMask_mono hsub
        rw [cardMask_pair z j hzj] at this; exact this
      omega
  have hcheck : ∀ (j : Fin 2) (a b : Bool), ∃ r : Fin 4,
      fixedYesArr r j = a ∧ Bool.xor (fixedYesArr r 0) (fixedYesArr r 1) = b := by decide
  obtain ⟨r, hrj, hrb⟩ := hcheck j (x j) b
  exact ⟨r, fun z hz => (huniq z hz) ▸ hrj, hrb⟩

structure FiniteBinTable where
  rows : Nat
  cols : Nat
  entry : Fin rows → Fin cols → Bool

def reverseTable {n : Nat} (G H : List (Mask n)) : FiniteBinTable :=
  let Gd := dedupMasks G
  let Hd := dedupMasks H
  if localPairBool Gd Hd then
    ⟨n + 3, Gd.length + Hd.length + 1, anchoredArr (symFam Gd Hd)⟩
  else
    ⟨4, 2, fixedYesArr⟩

theorem dual_implies_localPair {n : Nat} (G H : List (Mask n))
    (hGC : Clutter G) (hGE : ∀ A, A ∈ G → NonemptyMask A) (hHE : ∀ B, B ∈ H → NonemptyMask B)
    (heq : ∀ X : Mask n, MinHit G X ↔ ∃ B, B ∈ H ∧ SameMask B X) : LocalPair G H := by
  have hGn : G ≠ [] := by
    intro h0
    have hm : MinHit G (emptyMask n) :=
      ⟨(fun T hT => by rw [h0] at hT; cases hT), (fun _ _ _ v hv => by cases hv)⟩
    obtain ⟨B, hBH, hBe⟩ := (heq (emptyMask n)).mp hm
    obtain ⟨v, hv⟩ := hHE B hBH
    have := hBe v; rw [hv] at this; cases this
  have hHn : H ≠ [] := by
    have hu : Hits G (fun _ => true) := fun A hA => by
      obtain ⟨v, hv⟩ := hGE A hA; exact ⟨v, rfl, hv⟩
    obtain ⟨Y, _, hY⟩ := minimal_hit_subset G (fun _ => true) hu
    obtain ⟨B, hBH, _⟩ := (heq Y).mp hY
    intro h0; rw [h0] at hBH; cases hBH
  refine ⟨hGn, hHn, ?_, ?_⟩
  · intro A hAG
    have hmp : MinHitPred (MinHit G) A := (transversals_involution G hGC A).mpr ⟨A, hAG, fun _ => rfl⟩
    refine ⟨fun B hBH => ?_, fun Y hYA hY => ?_⟩
    · have hminB : MinHit G B := (heq B).mpr ⟨B, hBH, fun _ => rfl⟩
      exact hmp.1 B hminB
    · apply hmp.2 Y hYA
      intro Z hZ
      obtain ⟨B, hBH, hBZ⟩ := (heq Z).mp hZ
      obtain ⟨v, hvY, hvB⟩ := hY B hBH
      exact ⟨v, hvY, (hBZ v) ▸ hvB⟩
  · intro B hBH
    exact (heq B).mpr ⟨B, hBH, fun _ => rfl⟩

/-- Target 6: Total reverse reduction from monotone hypergraph non-duality to binary
    strength-2 one-column extension with exact row/column bounds (Reverse + TotalReverse). -/
theorem strength2_total_reverse_reduction {n : Nat} (G H : List (Mask n))
    (hGC : Clutter G) (hGE : ∀ A, A ∈ G → NonemptyMask A) (hHE : ∀ B, B ∈ H → NonemptyMask B) :
    let T := reverseTable G H
    Strength T.entry 2 ∧ (Extends T.entry 2 ↔ NonDuality G H) ∧
    T.rows ≤ n + 4 ∧ T.cols ≤ G.length + H.length + 2 ∧ 4 ≤ T.rows ∧ 2 ≤ T.cols := by
  let Gd := dedupMasks G
  let Hd := dedupMasks H
  have hHitsEq : ∀ X, Hits Gd X ↔ Hits G X := by
    intro X; constructor
    · intro h A hA
      obtain ⟨B, hB, hBA⟩ := (dedupMasks_mem_iff G A).mpr ⟨A, hA, fun _ => rfl⟩
      obtain ⟨v, hvX, hvB⟩ := h B hB
      exact ⟨v, hvX, (hBA v) ▸ hvB⟩
    · intro h A hA; exact h A (dedupMasks_subset G A hA)
  have hMinEq : ∀ X, MinHit Gd X ↔ MinHit G X := by
    intro X; unfold MinHit; simp only [hHitsEq]
  have hNonDualEq : NonDuality Gd Hd ↔ NonDuality G H := by
    unfold NonDuality
    constructor
    · intro h hall
      apply h; intro X
      rw [hMinEq X, hall X]
      exact (dedupMasks_mem_iff H X).symm
    · intro h hall
      apply h; intro X
      rw [← hMinEq X, hall X]
      exact dedupMasks_mem_iff H X
  have hGCd : Clutter Gd := fun A hA B hB =>
    hGC A (dedupMasks_subset G A hA) B (dedupMasks_subset G B hB)
  have hGEd : ∀ A, A ∈ Gd → NonemptyMask A := fun A hA => hGE A (dedupMasks_subset G A hA)
  have hHEd : ∀ B, B ∈ Hd → NonemptyMask B := fun B hB => hHE B (dedupMasks_subset H B hB)
  dsimp only [reverseTable]
  cases hlp : localPairBool Gd Hd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnotLP : ¬ LocalPair Gd Hd := fun h => by
      rw [(localPairBool_eq_true Gd Hd).mpr h] at hlp; cases hlp
    have hnd : NonDuality G H := by
      intro heq
      have heqd : ∀ X, MinHit Gd X ↔ ∃ B, B ∈ Hd ∧ SameMask B X := by
        intro X; rw [hMinEq X, heq X]; exact (dedupMasks_mem_iff H X).symm
      exact hnotLP (dual_implies_localPair Gd Hd hGCd hGEd hHEd heqd)
    refine ⟨fixedYes_correct.1, ⟨fun _ => hnd, fun _ => fixedYes_correct.2⟩,
      by omega, by omega, Nat.le_refl 4, Nat.le_refl 2⟩
  · simp only [↓reduceIte]
    have hLP := (localPairBool_eq_true Gd Hd).mp hlp
    have hstr := symFam_strength2 Gd Hd (dedupMasks_pairwise_distinct G)
      (dedupMasks_pairwise_distinct H) hLP.1 hLP.2.1 hLP.2.2.1 hLP.2.2.2
    have hext : Extends (anchoredArr (symFam Gd Hd)) 2 ↔ NonDuality G H :=
      (anchored_extension_iff _ hstr).trans ((reverse_support_iff Gd Hd hLP.1 hLP.2.2.2).trans hNonDualEq)
    have hlenG : Gd.length ≤ G.length := dedupMasks_length_le G
    have hlenH : Hd.length ≤ H.length := dedupMasks_length_le H
    have hposG : 0 < Gd.length := by cases h : Gd with | nil => exact (hLP.1 h).elim | cons _ _ => simp
    have hposH : 0 < Hd.length := by cases h : Hd with | nil => exact (hLP.2.1 h).elim | cons _ _ => simp
    have hposN : 0 < n := by
      cases hG1 : Gd with
      | nil => exact (hLP.1 hG1).elim
      | cons A _ =>
        obtain ⟨v, _⟩ := hGEd A (by rw [hG1]; exact List.mem_cons_self)
        exact Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
    exact ⟨hstr, hext,
      by change n + 3 ≤ n + 4; omega,
      by change Gd.length + Hd.length + 1 ≤ G.length + H.length + 2; omega,
      by change 4 ≤ n + 3; omega,
      by change 2 ≤ Gd.length + Hd.length + 1; omega⟩

-- ============================================================================
-- Section 5: Strength-Raising Reduction t -> t + 1 & Exact Binomial Bounds
-- ============================================================================

-- Enumerate all masks of `Fin k` with cardinality ≤ r explicitly, without duplicates
def padMasks : (k r : Nat) → List (Mask k)
  | 0, _ => [fun i => Fin.elim0 i]
  | k + 1, 0 => [emptyMask (k + 1)]
  | k + 1, r + 1 =>
    (padMasks k (r + 1)).map (fun Z => extendMask Z false) ++
    (padMasks k r).map (fun Z => extendMask Z true)

theorem padMasks_length (k r : Nat) : (padMasks k r).length = sumChoose k r := by
  induction k generalizing r with
  | zero =>
    induction r with
    | zero => rfl
    | succ r ih => simp [padMasks, sumChoose, chooseNat] at ih ⊢; exact ih
  | succ k ih =>
    cases r with
    | zero => simp [padMasks, sumChoose, chooseNat]
    | succ r =>
      have aux : ∀ a b : Nat, sumChoose (a + 1) (b + 1) = sumChoose a (b + 1) + sumChoose a b := by
        intro a b
        induction b with
        | zero => simp [sumChoose, chooseNat]; omega
        | succ b ihb =>
          simp only [sumChoose, chooseNat] at ihb ⊢
          omega
      simp only [padMasks, List.length_append, List.length_map, ih, aux]

theorem padMasks_mem_of_card_le {k r : Nat} (Z : Mask k) (hZ : cardMask Z ≤ r) :
    ∃ W, W ∈ padMasks k r ∧ SameMask W Z := by
  induction k generalizing r with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, List.mem_cons_self, fun i => Fin.elim0 i⟩
  | succ k ih =>
    cases r with
    | zero =>
      refine ⟨emptyMask (k + 1), List.mem_cons_self, fun i => ?_⟩
      cases hZi : Z i
      · rfl
      · have hpos := (cardMask_pos_iff Z).mpr ⟨i, hZi⟩; omega
    | succ r =>
      have hsplit := cardMask_split_last Z
      cases hlast : Z ⟨k, Nat.lt_succ_self k⟩
      · have hle' : cardMask (dropLastMask Z) ≤ r + 1 := by
          rw [hlast] at hsplit; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsplit; omega
        obtain ⟨W, hWm, hWs⟩ := ih (dropLastMask Z) hle'
        refine ⟨extendMask W false, List.mem_append_left _ (List.mem_map_of_mem hWm), fun i => ?_⟩
        by_cases hlt : i.val < k
        · unfold extendMask; simp only [hlt, ↓reduceDIte]; exact hWs ⟨i.val, hlt⟩
        · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst heq; simp [extendMask, hlast]
      · have hle' : cardMask (dropLastMask Z) ≤ r := by
          rw [hlast] at hsplit; simp only [↓reduceIte] at hsplit; omega
        obtain ⟨W, hWm, hWs⟩ := ih (dropLastMask Z) hle'
        refine ⟨extendMask W true, List.mem_append_right _ (List.mem_map_of_mem hWm), fun i => ?_⟩
        by_cases hlt : i.val < k
        · unfold extendMask; simp only [hlt, ↓reduceDIte]; exact hWs ⟨i.val, hlt⟩
        · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst heq; simp [extendMask, hlast]

theorem sumChoose_le_pow (k r : Nat) : sumChoose k r ≤ (k + 1) ^ r := by
  induction r generalizing k with
  | zero => simp [sumChoose, chooseNat]
  | succ r ih =>
    induction k with
    | zero =>
      have aux0 : ∀ m : Nat, sumChoose 0 m = 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp [sumChoose, chooseNat, ihm]
      rw [aux0]; simp
    | succ k ihk =>
      have hrec : sumChoose (k + 1) (r + 1) = sumChoose k (r + 1) + sumChoose k r := by
        clear ih ihk
        induction r with
        | zero => simp [sumChoose, chooseNat]; omega
        | succ r ihr => simp only [sumChoose, chooseNat] at ihr ⊢; omega
      rw [hrec]
      have h1 := ih k
      have h2 := ihk
      have hmono : ∀ a b e : Nat, a ≤ b → a ^ e ≤ b ^ e := by
        intro a b e hab
        induction e with
        | zero => exact Nat.le_refl 1
        | succ e ihe =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_le_mul ihe hab
      -- Binomial step: (k + 1)^(r + 1) + (k + 1)^r ≤ (k + 2)^(r + 1)
      have hpow : (k + 1) ^ (r + 1) + (k + 1) ^ r ≤ (k + 2) ^ (r + 1) := by
        have hstep : ∀ x e : Nat, (x + 1) ^ (e + 1) ≥ x ^ (e + 1) + x ^ e := by
          intro x e
          induction e with
          | zero => simp
          | succ e ihe =>
            rw [Nat.pow_succ (x + 1), Nat.pow_succ x (e + 1), Nat.pow_succ x e]
            have hge := Nat.mul_le_mul_right x ihe
            have hmul : (x + 1) ^ (e + 1) * (x + 1) = (x + 1) ^ (e + 1) * x + (x + 1) ^ (e + 1) :=
              Nat.mul_succ _ _
            have hdist : (x ^ (e + 1) + x ^ e) * x = x ^ (e + 1) * x + x ^ e * x :=
              Nat.add_mul _ _ _
            have hge2 : x ^ (e + 1) * x + x ^ e * x ≤ (x + 1) ^ (e + 1) * x := hdist ▸ hge
            rw [hmul]
            exact Nat.le_trans hge2 (Nat.le_add_right _ _)
        exact hstep (k + 1) r
      exact Nat.le_trans (Nat.add_le_add h2 h1) hpow

def raisedArr {N k : Nat} (M : Fin N → Fin k → Bool) (t : Nat) :
    Fin (N + 2 * (padMasks k (t + 1)).length) → Fin (k + 1) → Bool :=
  fun r j =>
    if hr : r.val < N then
      if hj : j.val < k then M ⟨r.val, hr⟩ ⟨j.val, hj⟩ else false
    else
      let idx := (r.val - N) / 2
      have hidx : idx < (padMasks k (t + 1)).length := by omega
      let Z := (padMasks k (t + 1))[idx]'hidx
      if hj : j.val < k then !Z ⟨j.val, hj⟩ else true

theorem raised_strength {N k : Nat} (M : Fin N → Fin k → Bool) (t : Nat)
    (hM : Strength M t) : Strength (raisedArr M t) (t + 1) := by
  intro S hS x
  let S' := dropLastMask S
  have hsplit := cardMask_split_last S
  by_cases hold : S ⟨k, Nat.lt_succ_self k⟩ = true ∧ x ⟨k, Nat.lt_succ_self k⟩ = false
  · have hS' : cardMask S' = t := by
      change cardMask (dropLastMask S) = t
      rw [hold.1] at hsplit; simp only [↓reduceIte] at hsplit; omega
    obtain ⟨r, hr⟩ := hM S' hS' (fun j => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    refine ⟨⟨r.val, by omega⟩, fun j hj => ?_⟩
    by_cases hlt : j.val < k
    · simpa [raisedArr, r.isLt, hlt] using hr ⟨j.val, hlt⟩ hj
    · have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      subst heq; simp [raisedArr, r.isLt, hold.2]
  · let Z : Mask k := fun j => S' j && !x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hZsub : SubMask Z S' := fun j hj => by simp [Z] at hj; exact hj.1
    have hZle : cardMask Z ≤ t + 1 := by
      have h1 := cardMask_mono hZsub
      have h2 : cardMask (dropLastMask S) ≤ cardMask S := by
        cases hlast : S ⟨k, Nat.lt_succ_self k⟩ <;> rw [hlast] at hsplit <;> simp at hsplit <;> omega
      change cardMask Z ≤ cardMask (dropLastMask S) at h1
      omega
    obtain ⟨W, hWm, hWs⟩ := padMasks_mem_of_card_le Z hZle
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hWm
    let r : Fin (N + 2 * (padMasks k (t + 1)).length) := ⟨N + 2 * idx, by omega⟩
    refine ⟨r, fun j hj => ?_⟩
    have hnr : ¬ (r.val < N) := by dsimp [r]; omega
    have hdiv : (r.val - N) / 2 = idx := by dsimp [r]; omega
    by_cases hlt : j.val < k
    · simp only [raisedArr, hnr, ↓reduceDIte, hlt]
      have hget2 : (padMasks k (t + 1))[(r.val - N) / 2]'(by omega) = W := by
        rw [← hget]; congr 1
      rw [hget2, hWs ⟨j.val, hlt⟩]
      have hS'j : S' ⟨j.val, hlt⟩ = true := hj
      cases hxj : x j
      · have hxj' : x ⟨j.val, Nat.lt_succ_of_lt hlt⟩ = false := hxj
        simp [Z, hS'j, hxj']
      · have hxj' : x ⟨j.val, Nat.lt_succ_of_lt hlt⟩ = true := hxj
        simp [Z, hS'j, hxj']
    · have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      subst heq
      have hxk : x ⟨k, Nat.lt_succ_self k⟩ = true := by
        cases hx : x ⟨k, Nat.lt_succ_self k⟩
        · exact False.elim (hold ⟨hj, hx⟩)
        · rfl
      simp [raisedArr, hnr, hxk]

theorem raised_extends_iff {N k : Nat} (M : Fin N → Fin k → Bool) (s : Nat)
    (hM : Strength M (s + 1)) :
    Extends (raisedArr M (s + 1)) (s + 2) ↔ Extends M (s + 1) := by
  have hraise := raised_strength M (s + 1) hM
  constructor
  · rintro ⟨d, hd⟩
    have hs := (class_lemma (raisedArr M (s + 1)) d (s + 1) hraise).mp hd
    refine ⟨fun r => d ⟨r.val, by omega⟩, (class_lemma M _ s hM).mpr ?_⟩
    intro S hS x b
    let T : Mask (k + 1) := extendMask S true
    have hT : cardMask T = s + 1 := by rw [cardMask_extendMask, hS]; rfl
    let y : Fin (k + 1) → Bool := fun j => if hj : j.val < k then x ⟨j.val, hj⟩ else false
    obtain ⟨r, hr, hb⟩ := hs T hT y b
    by_cases hrN : r.val < N
    · refine ⟨⟨r.val, hrN⟩, fun j hj => ?_, hb⟩
      have h1 := hr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (by simp [T, extendMask, j.isLt, hj])
      simpa [raisedArr, hrN, y, j.isLt] using h1
    · have hlast := hr ⟨k, Nat.lt_succ_self k⟩ (by simp [T, extendMask])
      simp [raisedArr, hrN, y] at hlast
  · rintro ⟨c, hc⟩
    have hs := (class_lemma M c s hM).mp hc
    let d : Fin (N + 2 * (padMasks k (s + 2)).length) → Bool := fun r =>
      if hr : r.val < N then c ⟨r.val, hr⟩ else (r.val - N) % 2 == 1
    refine ⟨d, (class_lemma (raisedArr M (s + 1)) d (s + 1) hraise).mpr ?_⟩
    intro S hS x b
    let S' := dropLastMask S
    have hsplit := cardMask_split_last S
    by_cases hold : S ⟨k, Nat.lt_succ_self k⟩ = true ∧ x ⟨k, Nat.lt_succ_self k⟩ = false
    · have hS' : cardMask S' = s := by
        change cardMask (dropLastMask S) = s
        rw [hold.1] at hsplit; simp only [↓reduceIte] at hsplit; omega
      obtain ⟨r, hr, hb⟩ := hs S' hS' (fun j => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) b
      refine ⟨⟨r.val, by omega⟩, fun j hj => ?_, by simpa [d, r.isLt] using hb⟩
      by_cases hlt : j.val < k
      · simpa [raisedArr, r.isLt, hlt] using hr ⟨j.val, hlt⟩ hj
      · have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        subst heq; simp [raisedArr, r.isLt, hold.2]
    · let Z : Mask k := fun j => S' j && !x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hZle : cardMask Z ≤ s + 2 := by
        have h1 := cardMask_mono (A := Z) (B := S') (fun j hj => by simp [Z] at hj; exact hj.1)
        have h2 : cardMask (dropLastMask S) ≤ cardMask S := by
          cases hlast : S ⟨k, Nat.lt_succ_self k⟩ <;> rw [hlast] at hsplit <;> simp at hsplit <;> omega
        change cardMask Z ≤ cardMask (dropLastMask S) at h1
        omega
      obtain ⟨W, hWm, hWs⟩ := padMasks_mem_of_card_le Z hZle
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hWm
      let off : Nat := if b then 1 else 0
      let r : Fin (N + 2 * (padMasks k (s + 2)).length) := ⟨N + 2 * idx + off, by cases b <;> dsimp [off] <;> omega⟩
      have hnr : ¬ (r.val < N) := by dsimp [r]; omega
      have hdiv : (r.val - N) / 2 = idx := by
        have hsub : r.val - N = 2 * idx + off := by dsimp [r]; omega
        rw [hsub]; cases b <;> dsimp [off] <;> omega
      have hmod : ((r.val - N) % 2 == 1) = b := by
        have hsub : r.val - N = 2 * idx + off := by dsimp [r]; omega
        rw [hsub]; cases b <;> dsimp [off]
        · have h0 : (2 * idx) % 2 = 0 := by omega
          rw [h0]; rfl
        · have h1 : (2 * idx + 1) % 2 = 1 := by omega
          rw [h1]; rfl
      refine ⟨r, fun j hj => ?_, by simp [d, hnr, hmod]⟩
      by_cases hlt : j.val < k
      · simp only [raisedArr, hnr, ↓reduceDIte, hlt]
        have hget2 : (padMasks k (s + 2))[(r.val - N) / 2]'(by omega) = W := by
          rw [← hget]; congr 1
        rw [hget2, hWs ⟨j.val, hlt⟩]
        have hS'j : S' ⟨j.val, hlt⟩ = true := hj
        cases hxj : x j
        · have hxj' : x ⟨j.val, Nat.lt_succ_of_lt hlt⟩ = false := hxj
          simp [Z, hS'j, hxj']
        · have hxj' : x ⟨j.val, Nat.lt_succ_of_lt hlt⟩ = true := hxj
          simp [Z, hS'j, hxj']
      · have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        subst heq
        have hxk : x ⟨k, Nat.lt_succ_self k⟩ = true := by
          cases hx : x ⟨k, Nat.lt_succ_self k⟩
          · exact False.elim (hold ⟨hj, hx⟩)
          · rfl
        simp [raisedArr, hnr, hxk]

/-- Target 7: Strength-raising reduction `t → t + 1` preserving extension equivalence,
    exact binomial row counts `N + 2 * sumChoose k (t + 1) ≤ N + 2 * (k + 1)^(t + 1)`,
    and exact closed-form identities for `t = 2 → 3` and `t = 3 → 4` (Raising + RaisingSize). -/
theorem raising_reduction_and_size_bound :
    (∀ {N k : Nat} (M : Fin N → Fin k → Bool) (t : Nat),
      Strength M t → Strength (raisedArr M t) (t + 1)) ∧
    (∀ {N k : Nat} (M : Fin N → Fin k → Bool) (s : Nat),
      Strength M (s + 1) → (Extends (raisedArr M (s + 1)) (s + 2) ↔ Extends M (s + 1))) ∧
    (∀ (N k t : Nat),
      N + 2 * (padMasks k (t + 1)).length = N + 2 * sumChoose k (t + 1) ∧
      N + 2 * (padMasks k (t + 1)).length ≤ N + 2 * (k + 1) ^ (t + 1)) ∧
    (∀ k : Nat,
      6 * sumChoose k 3 = k * k * k + 5 * k + 6 ∧
      24 * sumChoose k 4 + 2 * (k * k * k) = k * k * k * k + 11 * (k * k) + 14 * k + 24) := by
  refine ⟨fun M t h => raised_strength M t h,
          fun M s h => raised_extends_iff M s h, ?_,
          fun k => ⟨binomial_sum_scaled k, sumChoose_four_scaled k⟩⟩
  intro N k t
  rw [padMasks_length]
  have hle := sumChoose_le_pow k (t + 1)
  exact ⟨rfl, by omega⟩

-- ============================================================================
-- Section 6: Hub-Row Strength-3 Reduction (OneColumnExtension.lean)
-- ============================================================================

def Strength3 {R C : Type} (A : R → C → Bool) : Prop :=
  ∀ c d g : C, c ≠ d → c ≠ g → d ≠ g → ∀ x y z : Bool,
    ∃ r, A r c = x ∧ A r d = y ∧ A r g = z

def AppendCol3 {R C : Type} (A : R → C → Bool) (t : R → Bool) : R → Option C → Bool :=
  fun r c => match c with
  | none => t r
  | some c => A r c

def Extends3 {R C : Type} (A : R → C → Bool) : Prop :=
  ∃ t : R → Bool, Strength3 (AppendCol3 A t)

def SplitsPairs {R C : Type} (A : R → C → Bool) (t : R → Bool) : Prop :=
  ∀ c d : C, c ≠ d → ∀ x y z : Bool, ∃ r, A r c = x ∧ A r d = y ∧ t r = z

theorem strength3_append_iff {R C : Type} (A : R → C → Bool) (t : R → Bool) :
    Strength3 (AppendCol3 A t) ↔ Strength3 A ∧ SplitsPairs A t := by
  constructor
  · intro h
    refine ⟨fun c d g hcd hcg hdg x y z =>
      h (some c) (some d) (some g) (fun e => hcd (Option.some.inj e))
        (fun e => hcg (Option.some.inj e)) (fun e => hdg (Option.some.inj e)) x y z, ?_⟩
    intro c d hcd x y z
    exact h (some c) (some d) none (fun e => hcd (Option.some.inj e)) (by simp) (by simp) x y z
  · rintro ⟨hold, hpair⟩ a b c hab hac hbc x y z
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b =>
        cases c with
        | none => exact (hac rfl).elim
        | some c =>
          obtain ⟨r, hb, hc, ht⟩ := hpair b c (fun e => hbc (congrArg some e)) y z x
          exact ⟨r, ht, hb, hc⟩
    | some a =>
      cases b with
      | none =>
        cases c with
        | none => exact (hbc rfl).elim
        | some c =>
          obtain ⟨r, ha, hc, ht⟩ := hpair a c (fun e => hac (congrArg some e)) x z y
          exact ⟨r, ha, ht, hc⟩
      | some b =>
        cases c with
        | none => exact hpair a b (fun e => hab (congrArg some e)) x y z
        | some c =>
          exact hold a b c (fun e => hab (congrArg some e)) (fun e => hac (congrArg some e))
            (fun e => hbc (congrArg some e)) x y z

theorem extends3_iff_splits {R C : Type} (A : R → C → Bool) :
    Extends3 A ↔ Strength3 A ∧ ∃ t, SplitsPairs A t := by
  constructor
  · rintro ⟨t, ht⟩
    have h := (strength3_append_iff A t).mp ht
    exact ⟨h.1, t, h.2⟩
  · rintro ⟨hs, t, ht⟩
    exact ⟨t, (strength3_append_iff A t).mpr ⟨hs, ht⟩⟩

inductive HubCol (m : Nat)
  | root : Bool → HubCol m
  | owned : Bool → Fin m → Bool → HubCol m
  deriving DecidableEq

namespace HubCol
def side {m : Nat} : HubCol m → Bool
  | root s => s
  | owned s _ _ => s

def owner {m : Nat} : HubCol m → Option (Fin m)
  | root _ => none
  | owned _ j _ => some j

def toFin {m : Nat} : HubCol m → Fin (4 * m + 2)
  | root false => ⟨0, by omega⟩
  | root true => ⟨1, by omega⟩
  | owned false j false => ⟨2 + 4 * j.val, by omega⟩
  | owned false j true => ⟨2 + 4 * j.val + 1, by omega⟩
  | owned true j false => ⟨2 + 4 * j.val + 2, by omega⟩
  | owned true j true => ⟨2 + 4 * j.val + 3, by omega⟩

def ofFin {m : Nat} (idx : Fin (4 * m + 2)) : HubCol m :=
  if h0 : idx.val = 0 then root false
  else if h1 : idx.val = 1 then root true
  else
    let q := (idx.val - 2) / 4
    let r := (idx.val - 2) % 4
    have hq : q < m := by omega
    match r with
    | 0 => owned false ⟨q, hq⟩ false
    | 1 => owned false ⟨q, hq⟩ true
    | 2 => owned true ⟨q, hq⟩ false
    | _ => owned true ⟨q, hq⟩ true

theorem ofFin_toFin {m : Nat} (c : HubCol m) : ofFin (toFin c) = c := by
  cases c with
  | root s => cases s <;> rfl
  | owned s j b =>
    cases s <;> cases b
    · unfold toFin ofFin
      have h0 : ¬ (2 + 4 * j.val = 0) := by omega
      have h1 : ¬ (2 + 4 * j.val = 1) := by omega
      have hq : (2 + 4 * j.val - 2) / 4 = j.val := by omega
      have hr : (2 + 4 * j.val - 2) % 4 = 0 := by omega
      simp only [h0, h1, ↓reduceDIte, hr]
      exact congrArg (fun x => owned false x false) (Fin.ext hq)
    · unfold toFin ofFin
      have h0 : ¬ (2 + 4 * j.val + 1 = 0) := by omega
      have h1 : ¬ (2 + 4 * j.val + 1 = 1) := by omega
      have hq : (2 + 4 * j.val + 1 - 2) / 4 = j.val := by omega
      have hr : (2 + 4 * j.val + 1 - 2) % 4 = 1 := by omega
      simp only [h0, h1, ↓reduceDIte, hr]
      exact congrArg (fun x => owned false x true) (Fin.ext hq)
    · unfold toFin ofFin
      have h0 : ¬ (2 + 4 * j.val + 2 = 0) := by omega
      have h1 : ¬ (2 + 4 * j.val + 2 = 1) := by omega
      have hq : (2 + 4 * j.val + 2 - 2) / 4 = j.val := by omega
      have hr : (2 + 4 * j.val + 2 - 2) % 4 = 2 := by omega
      simp only [h0, h1, ↓reduceDIte, hr]
      exact congrArg (fun x => owned true x false) (Fin.ext hq)
    · unfold toFin ofFin
      have h0 : ¬ (2 + 4 * j.val + 3 = 0) := by omega
      have h1 : ¬ (2 + 4 * j.val + 3 = 1) := by omega
      have hq : (2 + 4 * j.val + 3 - 2) / 4 = j.val := by omega
      have hr : (2 + 4 * j.val + 3 - 2) % 4 = 3 := by omega
      simp only [h0, h1, ↓reduceDIte, hr]
      exact congrArg (fun x => owned true x true) (Fin.ext hq)

theorem toFin_ofFin {m : Nat} (idx : Fin (4 * m + 2)) : toFin (ofFin idx) = idx := by
  unfold ofFin
  split
  next h0 => exact Fin.ext (by simp [toFin, h0])
  next h0 =>
    split
    next h1 => exact Fin.ext (by simp [toFin, h1])
    next h1 =>
      have hrm : (idx.val - 2) % 4 = 0 ∨ (idx.val - 2) % 4 = 1 ∨
                 (idx.val - 2) % 4 = 2 ∨ (idx.val - 2) % 4 = 3 := by omega
      rcases hrm with h | h | h | h <;> simp [h, toFin] <;> exact Fin.ext (by dsimp; omega)

end HubCol

def allHubCols (m : Nat) : List (HubCol m) :=
  (finList (4 * m + 2)).map HubCol.ofFin

theorem allHubCols_length (m : Nat) : (allHubCols m).length = 4 * m + 2 := by
  simp [allHubCols, finList_length]

def designatedBool {m : Nat} (c d : HubCol m) : Bool :=
  match c, d with
  | .owned s1 j1 b1, .owned s2 j2 b2 => (s1 == s2) && (j1 == j2) && (b1 != b2)
  | c, d => (c.side != d.side) && (c.owner.isNone || d.owner.isNone)

def Designated {m : Nat} (c d : HubCol m) : Prop :=
  designatedBool c d = true

instance {m : Nat} (c d : HubCol m) : Decidable (Designated c d) :=
  inferInstanceAs (Decidable (designatedBool c d = true))

theorem designated_symm {m : Nat} {c d : HubCol m} (h : Designated c d) : Designated d c := by
  unfold Designated designatedBool at h ⊢
  cases c <;> cases d <;> simp [HubCol.side, HubCol.owner] at h ⊢
  all_goals first
    | exact Ne.symm h
    | (rcases h with ⟨⟨rfl, rfl⟩, hb⟩; exact ⟨⟨rfl, rfl⟩, Ne.symm hb⟩)

theorem designated_ne {m : Nat} {c d : HubCol m} (h : Designated c d) : c ≠ d := by
  intro he; subst he
  unfold Designated designatedBool at h
  cases c with
  | root s =>
    simp only [HubCol.side, bne_self_eq_false, Bool.false_and] at h; cases h
  | owned s j b =>
    simp only [Bool.and_eq_true, bne_self_eq_false] at h; cases h.2

def hubPadIndepBool {m : Nat} (Z : Mask (4 * m + 2)) : Bool :=
  finAll (fun i => finAll (fun j => !Z i || !Z j || !designatedBool (HubCol.ofFin i) (HubCol.ofFin j)))

theorem hubPadIndepBool_eq_true {m : Nat} (Z : Mask (4 * m + 2)) :
    hubPadIndepBool Z = true ↔
      ∀ c d : HubCol m, Z (HubCol.toFin c) = true → Z (HubCol.toFin d) = true → ¬ Designated c d := by
  unfold hubPadIndepBool Designated
  simp only [finAll_eq_true]
  constructor
  · intro h c d hc hd hdes
    have hi := h (HubCol.toFin c) (HubCol.toFin d)
    rw [hc, hd, HubCol.ofFin_toFin, HubCol.ofFin_toFin, hdes] at hi
    cases hi
  · intro h i j
    cases hzi : Z i
    · rfl
    · cases hzj : Z j
      · rfl
      · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
        cases hd : designatedBool (HubCol.ofFin i) (HubCol.ofFin j)
        · rfl
        · exact False.elim (h (HubCol.ofFin i) (HubCol.ofFin j)
            (by rw [HubCol.toFin_ofFin]; exact hzi)
            (by rw [HubCol.toFin_ofFin]; exact hzj) hd)

def hubPadList (m : Nat) : List (Mask (4 * m + 2)) :=
  (padMasks (4 * m + 2) 3).filter hubPadIndepBool

inductive HubRow (n m : Nat)
  | hub : HubCol m → HubRow n m
  | vertex : Fin n → HubRow n m
  | padding : Fin (hubPadList m).length → Bool → HubRow n m

def hubZero {n m : Nat} (clauses : Fin m → Mask n) : HubRow n m → HubCol m → Bool
  | .hub g, c => (g.side != c.side) || decide (g = c)
  | .vertex v, c => match c.owner with
    | none => false
    | some j => clauses j v
  | .padding p _, c => ((hubPadList m)[p.val]'p.isLt) (HubCol.toFin c)

def HubArray {n m : Nat} (clauses : Fin m → Mask n) : HubRow n m → HubCol m → Bool :=
  fun r c => !hubZero clauses r c

def NAESatisfiable {n m : Nat} (clauses : Fin m → Mask n) : Prop :=
  ∃ s : Fin n → Bool, ∀ j : Fin m,
    (∃ v, clauses j v = true ∧ s v = false) ∧ (∃ v, clauses j v = true ∧ s v = true)

theorem hubPad_excluded {n m : Nat} (clauses : Fin m → Mask n) (c d : HubCol m)
    (h : Designated c d) (p : Fin (hubPadList m).length) (b : Bool) :
    ¬ (hubZero clauses (.padding p b) c = true ∧ hubZero clauses (.padding p b) d = true) := by
  rintro ⟨hc, hd⟩
  have hmem : (hubPadList m)[p.val]'p.isLt ∈ hubPadList m := List.getElem_mem p.isLt
  unfold hubPadList at hmem
  rw [List.mem_filter] at hmem
  exact (hubPadIndepBool_eq_true _).mp hmem.2 c d hc hd h

theorem hub_clause_class {n m : Nat} (clauses : Fin m → Mask n) (s b : Bool) (j : Fin m) (r : HubRow n m) :
    (hubZero clauses r (.owned s j b) = true ∧ hubZero clauses r (.owned s j (!b)) = true) ↔
      (∃ v, r = .vertex v ∧ clauses j v = true) ∨ (∃ g, r = .hub g ∧ g.side ≠ s) := by
  cases r with
  | hub g =>
    simp only [hubZero, HubCol.side, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      apply Or.inr; refine ⟨g, rfl, ?_⟩
      rcases h1 with hs | rfl
      · exact hs
      · rcases h2 with hs | he
        · exact hs
        · cases b <;> simp at he
    · rintro (⟨_, hv, _⟩ | ⟨g', hg', hs⟩)
      · cases hv
      · cases hg'; exact ⟨Or.inl hs, Or.inl hs⟩
  | vertex v =>
    simp only [hubZero, HubCol.owner]
    constructor
    · rintro ⟨h1, _⟩; exact Or.inl ⟨v, rfl, h1⟩
    · rintro (⟨v', hv', h1⟩ | ⟨_, hg, _⟩)
      · cases hv'; exact ⟨h1, h1⟩
      · cases hg
  | padding p q =>
    constructor
    · intro h
      have hdes : Designated (HubCol.owned s j b) (HubCol.owned s j (!b)) := by
        unfold Designated designatedBool
        dsimp only
        rw [fin_beq_self j]
        cases s <;> cases b <;> rfl
      exact False.elim (hubPad_excluded clauses _ _ hdes p q h)
    · rintro (⟨_, hv, _⟩ | ⟨_, hg, _⟩)
      · cases hv
      · cases hg

theorem hub_link_class {n m : Nat} (clauses : Fin m → Mask n) (c d : HubCol m)
    (hs : c.side ≠ d.side) (ho : c.owner.isNone = true ∨ d.owner.isNone = true) (r : HubRow n m) :
    (hubZero clauses r c = true ∧ hubZero clauses r d = true) ↔ r = .hub c ∨ r = .hub d := by
  cases r with
  | hub g =>
    simp only [hubZero, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
    constructor
    · rintro ⟨hc, hd⟩
      rcases hc with hc | rfl
      · rcases hd with hd | rfl
        · have : c.side = d.side := by
            cases h1 : g.side <;> cases h2 : c.side <;> cases h3 : d.side <;> simp_all
          exact False.elim (hs this)
        · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (h | h)
      · cases h; exact ⟨Or.inr rfl, Or.inl hs⟩
      · cases h; exact ⟨Or.inl (Ne.symm hs), Or.inr rfl⟩
  | vertex v =>
    constructor
    · rintro ⟨hc, hd⟩
      rcases ho with ho | ho
      · cases hoc : c.owner with
        | none => simp [hubZero, hoc] at hc
        | some _ => simp [hoc] at ho
      · cases hod : d.owner with
        | none => simp [hubZero, hod] at hd
        | some _ => simp [hod] at ho
    · rintro (h | h) <;> cases h
  | padding p q =>
    constructor
    · intro h
      have hdes : Designated c d := by
        unfold Designated designatedBool
        cases c <;> cases d <;> simp [HubCol.side, HubCol.owner] at hs ho ⊢
        all_goals exact hs
      exact False.elim (hubPad_excluded clauses c d hdes p q h)
    · rintro (h | h) <;> cases h

theorem hub_padding_row_exists {n m : Nat} (clauses : Fin m → Mask n) (Z : Mask (4 * m + 2))
    (hcard : cardMask Z ≤ 3)
    (hind : ∀ c d : HubCol m, Z (HubCol.toFin c) = true → Z (HubCol.toFin d) = true → ¬ Designated c d) :
    ∃ p : Fin (hubPadList m).length, ∀ b c, HubArray clauses (.padding p b) c = !Z (HubCol.toFin c) := by
  obtain ⟨W, hWm, hWs⟩ := padMasks_mem_of_card_le Z hcard
  have hWind : hubPadIndepBool W = true := by
    rw [hubPadIndepBool_eq_true]
    intro c d hc hd
    exact hind c d ((hWs _).symm.trans hc) ((hWs _).symm.trans hd)
  have hmem : W ∈ hubPadList m := by
    unfold hubPadList; rw [List.mem_filter]; exact ⟨hWm, hWind⟩
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  refine ⟨⟨idx, hidx⟩, fun b c => ?_⟩
  simp only [HubArray, hubZero, hget]
  rw [hWs]

theorem bool_bne_of_ne : ∀ a b : Bool, a ≠ b → (a != b) = true := by decide

theorem bool_ne_not : ∀ a : Bool, a ≠ !a := by decide

theorem hub_designated_outside {n m : Nat} (hm : 0 < m) (clauses : Fin m → Mask n)
    (three : ∀ j, cardMask (clauses j) = 3)
    (distinct : ∀ i j, SameMask (clauses i) (clauses j) → i = j)
    (c d g : HubCol m) (hdes : Designated c d) (hc : g ≠ c) (hd : g ≠ d) (z : Bool) :
    ∃ r : HubRow n m, hubZero clauses r c = true ∧ hubZero clauses r d = true ∧ HubArray clauses r g = z := by
  have clause_case : ∀ (s b : Bool) (j : Fin m) (g : HubCol m),
      g ≠ .owned s j b → g ≠ .owned s j (!b) →
      ∃ r : HubRow n m, hubZero clauses r (.owned s j b) = true ∧
        hubZero clauses r (.owned s j (!b)) = true ∧ HubArray clauses r g = z := by
    intro s b j g hgc hgd
    by_cases hs : g.side = s
    · cases z
      · refine ⟨.hub (.root (!s)), ?_, ?_, ?_⟩
        · unfold hubZero; simp only [HubCol.side, bool_bne_of_ne (!s) s (Ne.symm (bool_ne_not s)), Bool.true_or]
        · unfold hubZero; simp only [HubCol.side, bool_bne_of_ne (!s) s (Ne.symm (bool_ne_not s)), Bool.true_or]
        · unfold HubArray hubZero
          dsimp only
          rw [hs]
          simp [HubCol.side, bool_bne_of_ne (!s) s (Ne.symm (bool_ne_not s))]
      · cases g with
        | root t =>
          obtain ⟨v, hv⟩ := (cardMask_pos_iff (clauses j)).mp (by rw [three j]; decide)
          exact ⟨.vertex v, by simp [hubZero, HubCol.owner, hv],
            by simp [hubZero, HubCol.owner, hv], by simp [HubArray, hubZero, HubCol.owner]⟩
        | owned t i a =>
          have hne : i ≠ j := by
            intro he; subst he
            have ht : t = s := hs; subst ht
            cases a <;> cases b <;> simp_all
          have hnotSub : ¬ SubMask (clauses j) (clauses i) := by
            intro hsub
            have hsame : SameMask (clauses j) (clauses i) := by
              intro v
              cases hvj : clauses j v
              · cases hvi : clauses i v
                · rfl
                · have hlt := cardMask_lt_of_witness hsub v hvj hvi
                  rw [three j, three i] at hlt; omega
              · exact (hsub v hvj).symm
            exact hne (distinct j i hsame).symm
          obtain ⟨v, hvj, hvi⟩ := exists_not_subMask (clauses j) (clauses i) hnotSub
          exact ⟨.vertex v, by simp [hubZero, HubCol.owner, hvj],
            by simp [hubZero, HubCol.owner, hvj], by simp [HubArray, hubZero, HubCol.owner, hvi]⟩
    · cases z
      · refine ⟨.hub g, ?_, ?_, ?_⟩
        · change ((g.side != s) || decide (g = HubCol.owned s j b)) = true
          rw [bool_bne_of_ne g.side s hs]; rfl
        · change ((g.side != s) || decide (g = HubCol.owned s j (!b))) = true
          rw [bool_bne_of_ne g.side s hs]; rfl
        · unfold HubArray hubZero; simp
      · let j0 : Fin m := ⟨0, hm⟩
        let hcol : HubCol m := if g = .owned g.side j0 false then .owned g.side j0 true else .owned g.side j0 false
        have hhside : hcol.side = g.side := by dsimp [hcol]; split <;> rfl
        have hhne : hcol ≠ g := by
          dsimp [hcol]; split
          next he => rw [he]; simp
          next hne => exact Ne.symm hne
        have hhs_ne : hcol.side ≠ s := hhside ▸ hs
        refine ⟨.hub hcol, ?_, ?_, ?_⟩
        · change ((hcol.side != s) || decide (hcol = HubCol.owned s j b)) = true
          rw [bool_bne_of_ne hcol.side s hhs_ne]; rfl
        · change ((hcol.side != s) || decide (hcol = HubCol.owned s j (!b))) = true
          rw [bool_bne_of_ne hcol.side s hhs_ne]; rfl
        · unfold HubArray hubZero; simp [hhside, hhne]
  have link_case : ∀ (c d g : HubCol m), c.side ≠ d.side →
      (c.owner.isNone = true ∨ d.owner.isNone = true) → g ≠ c → g ≠ d →
      ∃ r : HubRow n m, hubZero clauses r c = true ∧ hubZero clauses r d = true ∧ HubArray clauses r g = z := by
    intro c d g hs ho hgc hgd
    have hc0 := (hub_link_class clauses c d hs ho (.hub c)).mpr (Or.inl rfl)
    have hd0 := (hub_link_class clauses c d hs ho (.hub d)).mpr (Or.inr rfl)
    have hcg_ne : c ≠ g := Ne.symm hgc
    have hdg_ne : d ≠ g := Ne.symm hgd
    by_cases hcs : c.side = g.side
    · have hds : d.side ≠ g.side := fun h => hs (hcs.trans h.symm)
      cases z
      · refine ⟨.hub d, hd0.1, hd0.2, ?_⟩
        unfold HubArray hubZero; simp only [bool_bne_of_ne d.side g.side hds, Bool.true_or, Bool.not_true]
      · refine ⟨.hub c, hc0.1, hc0.2, ?_⟩
        unfold HubArray hubZero; simp [hcs, hcg_ne]
    · have hds : d.side = g.side := by
        cases h1 : c.side <;> cases h2 : d.side <;> cases h3 : g.side <;> simp_all
      cases z
      · refine ⟨.hub c, hc0.1, hc0.2, ?_⟩
        unfold HubArray hubZero; simp only [bool_bne_of_ne c.side g.side hcs, Bool.true_or, Bool.not_true]
      · refine ⟨.hub d, hd0.1, hd0.2, ?_⟩
        unfold HubArray hubZero; simp [hds, hdg_ne]
  cases c with
  | root s1 =>
    cases d with
    | root s2 =>
      unfold Designated designatedBool at hdes; simp [HubCol.side, HubCol.owner] at hdes
      exact link_case _ _ g hdes (Or.inl rfl) hc hd
    | owned s2 j2 b2 =>
      unfold Designated designatedBool at hdes; simp [HubCol.side, HubCol.owner] at hdes
      exact link_case _ _ g hdes (Or.inl rfl) hc hd
  | owned s1 j1 b1 =>
    cases d with
    | root s2 =>
      unfold Designated designatedBool at hdes; simp [HubCol.side, HubCol.owner] at hdes
      exact link_case _ _ g hdes (Or.inr rfl) hc hd
    | owned s2 j2 b2 =>
      unfold Designated designatedBool at hdes
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hdes
      rcases hdes with ⟨⟨rfl, rfl⟩, hbb⟩
      have hb2 : b2 = !b1 := by cases b1 <;> cases b2 <;> first | rfl | exact (hbb rfl).elim
      subst hb2
      exact clause_case s1 b1 j1 g hc hd

theorem hub_strength3 {n m : Nat} (hm : 0 < m) (clauses : Fin m → Mask n)
    (three : ∀ j, cardMask (clauses j) = 3)
    (distinct : ∀ i j, SameMask (clauses i) (clauses j) → i = j) :
    Strength3 (HubArray clauses) := by
  intro c d g hcd hcg hdg x y z
  by_cases cd : x = false ∧ y = false ∧ Designated c d
  · obtain ⟨r, hc, hd, hg⟩ := hub_designated_outside hm clauses three distinct c d g cd.2.2 (Ne.symm hcg) (Ne.symm hdg) z
    exact ⟨r, by rw [cd.1]; simp [HubArray, hc], by rw [cd.2.1]; simp [HubArray, hd], hg⟩
  by_cases cg : x = false ∧ z = false ∧ Designated c g
  · obtain ⟨r, hc, hg, hd⟩ := hub_designated_outside hm clauses three distinct c g d cg.2.2 (Ne.symm hcd) hdg y
    exact ⟨r, by rw [cg.1]; simp [HubArray, hc], hd, by rw [cg.2.1]; simp [HubArray, hg]⟩
  by_cases dg : y = false ∧ z = false ∧ Designated d g
  · obtain ⟨r, hd, hg, hc⟩ := hub_designated_outside hm clauses three distinct d g c dg.2.2 hcd hcg x
    exact ⟨r, hc, by rw [dg.1]; simp [HubArray, hd], by rw [dg.2.1]; simp [HubArray, hg]⟩
  let fc := HubCol.toFin c
  let fd := HubCol.toFin d
  let fg := HubCol.toFin g
  have hfc_d : fc ≠ fd := fun h => hcd (by
    have h1 := congrArg HubCol.ofFin h
    dsimp [fc, fd] at h1
    rw [HubCol.ofFin_toFin, HubCol.ofFin_toFin] at h1; exact h1)
  have hfc_g : fc ≠ fg := fun h => hcg (by
    have h1 := congrArg HubCol.ofFin h
    dsimp [fc, fg] at h1
    rw [HubCol.ofFin_toFin, HubCol.ofFin_toFin] at h1; exact h1)
  have hfd_g : fd ≠ fg := fun h => hdg (by
    have h1 := congrArg HubCol.ofFin h
    dsimp [fd, fg] at h1
    rw [HubCol.ofFin_toFin, HubCol.ofFin_toFin] at h1; exact h1)
  let Z : Mask (4 * m + 2) := fun i =>
    (decide (i = fc) && !x) || (decide (i = fd) && !y) || (decide (i = fg) && !z)
  have hZcard : cardMask Z ≤ 3 := by
    have hsub : SubMask Z (tripleMask fc fd fg) := by
      intro i hi
      unfold Z at hi; unfold tripleMask
      by_cases h1 : i = fc <;> by_cases h2 : i = fd <;> by_cases h3 : i = fg <;> simp_all
    have h1 := cardMask_mono hsub
    rw [cardMask_triple fc fd fg hfc_d hfc_g hfd_g] at h1; exact h1
  have hZind : ∀ a b : HubCol m, Z (HubCol.toFin a) = true → Z (HubCol.toFin b) = true → ¬ Designated a b := by
    intro a b ha hb hab
    have hmem : ∀ u : HubCol m, Z (HubCol.toFin u) = true →
        (u = c ∧ x = false) ∨ (u = d ∧ y = false) ∨ (u = g ∧ z = false) := by
      intro u hu
      unfold Z at hu
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hu
      rcases hu with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [← HubCol.ofFin_toFin u, ← HubCol.ofFin_toFin c]; exact congrArg HubCol.ofFin h1, h2⟩
      · exact Or.inr (Or.inl ⟨by rw [← HubCol.ofFin_toFin u, ← HubCol.ofFin_toFin d]; exact congrArg HubCol.ofFin h1, h2⟩)
      · exact Or.inr (Or.inr ⟨by rw [← HubCol.ofFin_toFin u, ← HubCol.ofFin_toFin g]; exact congrArg HubCol.ofFin h1, h2⟩)
    rcases hmem a ha with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hz⟩ <;>
      rcases hmem b hb with ⟨rfl, hx'⟩ | ⟨rfl, hy'⟩ | ⟨rfl, hz'⟩
    all_goals first
      | exact designated_ne hab rfl
      | exact cd ⟨hx, hy', hab⟩
      | exact cd ⟨hx', hy, designated_symm hab⟩
      | exact cg ⟨hx, hz', hab⟩
      | exact cg ⟨hx', hz, designated_symm hab⟩
      | exact dg ⟨hy, hz', hab⟩
      | exact dg ⟨hy', hz, designated_symm hab⟩
  obtain ⟨p, hp⟩ := hub_padding_row_exists clauses Z hZcard hZind
  refine ⟨.padding p false, ?_, ?_, ?_⟩
  · rw [hp false c]; simp [Z, fc, hfc_d, hfc_g]
  · rw [hp false d]; simp [Z, fd, Ne.symm hfc_d, hfd_g]
  · rw [hp false g]; simp [Z, fg, Ne.symm hfc_g, Ne.symm hfd_g]

def HubExtColour {n m : Nat} (s : Fin n → Bool) : HubRow n m → Bool
  | .hub g => g.side
  | .vertex v => s v
  | .padding _ b => b

theorem hub_sat_splits {n m : Nat} (clauses : Fin m → Mask n) (s : Fin n → Bool)
    (hsat : ∀ j, (∃ v, clauses j v = true ∧ s v = false) ∧ (∃ v, clauses j v = true ∧ s v = true)) :
    SplitsPairs (HubArray clauses) (HubExtColour s) := by
  intro c d hcd x y z
  by_cases hdes : x = false ∧ y = false ∧ Designated c d
  · rcases hdes with ⟨rfl, rfl, hD⟩
    have link_split : ∀ (a b : HubCol m), a.side ≠ b.side →
        ∃ r : HubRow n m, HubArray clauses r a = false ∧ HubArray clauses r b = false ∧ HubExtColour s r = z := by
      intro a b hab
      by_cases haz : a.side = z
      · refine ⟨.hub a, ?_, ?_, by simp [HubExtColour, haz]⟩
        · unfold HubArray hubZero; simp
        · unfold HubArray hubZero; simp only [bool_bne_of_ne a.side b.side hab, Bool.true_or, Bool.not_true]
      · have hbz : b.side = z := by
          cases h1 : a.side <;> cases h2 : b.side <;> cases z <;> simp_all
        refine ⟨.hub b, ?_, ?_, by simp [HubExtColour, hbz]⟩
        · unfold HubArray hubZero; simp only [bool_bne_of_ne b.side a.side (Ne.symm hab), Bool.true_or, Bool.not_true]
        · unfold HubArray hubZero; simp
    cases c with
    | root s1 =>
      cases d with
      | root s2 =>
        unfold Designated designatedBool at hD; simp [HubCol.side, HubCol.owner] at hD
        exact link_split _ _ hD
      | owned s2 j2 b2 =>
        unfold Designated designatedBool at hD; simp [HubCol.side, HubCol.owner] at hD
        exact link_split _ _ hD
    | owned s1 j1 b1 =>
      cases d with
      | root s2 =>
        unfold Designated designatedBool at hD; simp [HubCol.side, HubCol.owner] at hD
        exact link_split _ _ hD
      | owned s2 j2 b2 =>
        unfold Designated designatedBool at hD
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hD
        rcases hD with ⟨⟨rfl, rfl⟩, _⟩
        have hz : ∃ v, clauses j1 v = true ∧ s v = z := by
          cases z
          · exact (hsat j1).1
          · exact (hsat j1).2
        obtain ⟨v, hv, hsv⟩ := hz
        exact ⟨.vertex v, by simp [HubArray, hubZero, HubCol.owner, hv],
          by simp [HubArray, hubZero, HubCol.owner, hv], hsv⟩
  · let fc := HubCol.toFin c
    let fd := HubCol.toFin d
    have hfc_d : fc ≠ fd := fun h => hcd (by
      have h1 := congrArg HubCol.ofFin h
      dsimp [fc, fd] at h1
      rw [HubCol.ofFin_toFin, HubCol.ofFin_toFin] at h1; exact h1)
    let Z : Mask (4 * m + 2) := fun i => (decide (i = fc) && !x) || (decide (i = fd) && !y)
    have hZcard : cardMask Z ≤ 3 := by
      have hsub : SubMask Z (pairMask fc fd) := by
        intro i hi; unfold Z at hi; unfold pairMask
        by_cases h1 : i = fc <;> by_cases h2 : i = fd <;> simp_all
      have h1 := cardMask_mono hsub
      rw [cardMask_pair fc fd hfc_d] at h1; omega
    have hZind : ∀ a b : HubCol m, Z (HubCol.toFin a) = true → Z (HubCol.toFin b) = true → ¬ Designated a b := by
      intro a b ha hb hab
      have hmem : ∀ u : HubCol m, Z (HubCol.toFin u) = true → (u = c ∧ x = false) ∨ (u = d ∧ y = false) := by
        intro u hu; unfold Z at hu
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [← HubCol.ofFin_toFin u, ← HubCol.ofFin_toFin c]; exact congrArg HubCol.ofFin h1, h2⟩
        · exact Or.inr ⟨by rw [← HubCol.ofFin_toFin u, ← HubCol.ofFin_toFin d]; exact congrArg HubCol.ofFin h1, h2⟩
      rcases hmem a ha with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> rcases hmem b hb with ⟨rfl, hx'⟩ | ⟨rfl, hy'⟩
      all_goals first
        | exact designated_ne hab rfl
        | exact hdes ⟨hx, hy', hab⟩
        | exact hdes ⟨hx', hy, designated_symm hab⟩
    obtain ⟨p, hp⟩ := hub_padding_row_exists clauses Z hZcard hZind
    refine ⟨.padding p z, ?_, ?_, rfl⟩
    · rw [hp z c]; simp [Z, fc, hfc_d]
    · rw [hp z d]; simp [Z, fd, Ne.symm hfc_d]

theorem hub_splits_sat {n m : Nat} (clauses : Fin m → Mask n) (t : HubRow n m → Bool)
    (hsp : SplitsPairs (HubArray clauses) t) : NAESatisfiable clauses := by
  have link_diff : ∀ c d : HubCol m, c.side ≠ d.side →
      (c.owner.isNone = true ∨ d.owner.isNone = true) → t (.hub c) ≠ t (.hub d) := by
    intro c d hs ho he
    have hne : c ≠ d := fun h => hs (congrArg HubCol.side h)
    obtain ⟨r, hc, hd, ht⟩ := hsp c d hne false false (!(t (.hub c)))
    have h0 : hubZero clauses r c = true ∧ hubZero clauses r d = true := by
      simp [HubArray] at hc hd; exact ⟨hc, hd⟩
    rcases (hub_link_class clauses c d hs ho r).mp h0 with rfl | rfl
    · cases htc : t (.hub c) <;> simp [htc] at ht
    · rw [← he] at ht; cases htc : t (.hub c) <;> simp [htc] at ht
  have hub_frame : ∀ g : HubCol m, t (.hub g) = if g.side then !(t (.hub (.root false))) else t (.hub (.root false)) := by
    intro g
    have hroots := link_diff (.root false) (.root true) (by simp [HubCol.side]) (Or.inl rfl)
    have hlink := link_diff g (.root (!g.side)) (by simp [HubCol.side]) (Or.inr rfl)
    cases hgs : g.side <;> cases h0 : t (.hub (.root false)) <;>
      cases h1 : t (.hub (.root true)) <;> cases hg : t (.hub g) <;> simp_all
  refine ⟨fun v => t (.vertex v), fun j => ?_⟩
  let a := t (.hub (.root false))
  have find : ∀ (side colour : Bool), colour ≠ (if side then a else !a) →
      ∃ v, clauses j v = true ∧ t (.vertex v) = colour := by
    intro side colour hne
    obtain ⟨r, hc, hd, ht⟩ := hsp (.owned side j false) (.owned side j true) (by simp) false false colour
    have h0 : hubZero clauses r (.owned side j false) = true ∧ hubZero clauses r (.owned side j true) = true := by
      simp [HubArray] at hc hd; exact ⟨hc, hd⟩
    rcases (hub_clause_class clauses side false j r).mp h0 with ⟨v, rfl, hv⟩ | ⟨g, rfl, hgs⟩
    · exact ⟨v, hv, ht⟩
    · have hf := hub_frame g
      have hside : g.side = !side := by
        cases h1 : g.side <;> cases side
        · exact False.elim (hgs h1)
        · rfl
        · rfl
        · exact False.elim (hgs h1)
      rw [hside] at hf
      have hcontra : colour = if side then a else !a := by
        change t (.hub g) = if !side then !a else a at hf
        rw [← ht, hf]
        cases side <;> rfl
      exact False.elim (hne hcontra)
  cases ha : a
  · exact ⟨find false false (by simp [ha]), find true true (by simp [ha])⟩
  · exact ⟨find true false (by simp [ha]), find false true (by simp [ha])⟩

/-- Target 8: Hub-row strength-3 unconditionally and exact extension equivalence with
    Positive NAE-3SAT (OneColumnExtension.lean core). -/
theorem hub_strength_and_extension_iff_nae3sat {n m : Nat} (hm : 0 < m)
    (clauses : Fin m → Mask n) (three : ∀ j, cardMask (clauses j) = 3)
    (distinct : ∀ i j, SameMask (clauses i) (clauses j) → i = j) :
    Strength3 (HubArray clauses) ∧ (Extends3 (HubArray clauses) ↔ NAESatisfiable clauses) := by
  have hstr := hub_strength3 hm clauses three distinct
  refine ⟨hstr, (extends3_iff_splits _).trans ?_⟩
  constructor
  · rintro ⟨_, t, ht⟩; exact hub_splits_sat clauses t ht
  · rintro ⟨s, hs⟩; exact ⟨hstr, HubExtColour s, hub_sat_splits clauses s hs⟩

-- Fixed outputs (Cube 8x3 YES and OddParity 8x4 NO) & Totalized ListedInput reduction
def CubeArr (r : Fin 8) (c : Fin 3) : Bool :=
  match c.val with
  | 0 => (r.val / 4) % 2 == 1
  | 1 => (r.val / 2) % 2 == 1
  | _ => r.val % 2 == 1

def CubeParity (r : Fin 8) : Bool :=
  Bool.xor (Bool.xor (CubeArr r 0) (CubeArr r 1)) (CubeArr r 2)

def OddParityArr (r : Fin 8) (c : Fin 4) : Bool :=
  if h : c.val < 3 then CubeArr r ⟨c.val, h⟩ else !(CubeParity r)

def strength3Bool {N k : Nat} (A : Fin N → Fin k → Bool) : Bool :=
  finAll (fun c : Fin k => finAll (fun d : Fin k => finAll (fun g : Fin k =>
    (c == d) || (c == g) || (d == g) ||
    [false, true].all (fun x => [false, true].all (fun y => [false, true].all (fun z =>
      finAny (fun r : Fin N => (A r c == x) && (A r d == y) && (A r g == z))))))))

theorem strength3_of_bool {N k : Nat} (A : Fin N → Fin k → Bool)
    (h : strength3Bool A = true) : Strength3 A := by
  unfold strength3Bool at h
  simp only [finAll_eq_true] at h
  intro c d g hcd hcg hdg x y z
  have h1 := h c d g
  have e1 : (c == d) = false := beq_false_of_ne hcd
  have e2 : (c == g) = false := beq_false_of_ne hcg
  have e3 : (d == g) = false := beq_false_of_ne hdg
  simp only [e1, e2, e3, Bool.false_or] at h1
  have hx := List.all_eq_true.mp h1 x (by cases x <;> simp)
  have hy := List.all_eq_true.mp hx y (by cases y <;> simp)
  have hz := List.all_eq_true.mp hy z (by cases z <;> simp)
  obtain ⟨r, hr⟩ := (finAny_eq_true _).mp hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  exact ⟨r, hr.1.1, hr.1.2, hr.2⟩

theorem cube_strength3 : Strength3 CubeArr :=
  strength3_of_bool CubeArr (by decide)

theorem cube_extends3 : Extends3 CubeArr := by
  rw [extends3_iff_splits]
  refine ⟨cube_strength3, CubeParity, ?_⟩
  have h : finAll (fun c : Fin 3 => finAll (fun d : Fin 3 =>
      (c == d) || [false, true].all (fun x => [false, true].all (fun y => [false, true].all (fun z =>
        finAny (fun r : Fin 8 => (CubeArr r c == x) && (CubeArr r d == y) && (CubeParity r == z))))))) = true := by
    decide
  simp only [finAll_eq_true] at h
  intro c d hcd x y z
  have h1 := h c d
  rw [beq_false_of_ne hcd] at h1; simp only [Bool.false_or] at h1
  have hx := List.all_eq_true.mp h1 x (by cases x <;> simp)
  have hy := List.all_eq_true.mp hx y (by cases y <;> simp)
  have hz := List.all_eq_true.mp hy z (by cases z <;> simp)
  obtain ⟨r, hr⟩ := (finAny_eq_true _).mp hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  exact ⟨r, hr.1.1, hr.1.2, hr.2⟩

theorem oddParity_strength3 : Strength3 OddParityArr :=
  strength3_of_bool OddParityArr (by decide)

theorem two_row_class_diff {R C : Type} (A : R → C → Bool) (t : R → Bool)
    (hsp : SplitsPairs A t) (c d : C) (hcd : c ≠ d) (p q : R)
    (hcov : ∀ r, A r c = false → A r d = false → r = p ∨ r = q) : t p ≠ t q := by
  intro he
  obtain ⟨r, hc, hd, ht⟩ := hsp c d hcd false false (!(t p))
  rcases hcov r hc hd with hrp | hrq
  · rw [hrp] at ht; cases htp : t p <;> rw [htp] at ht <;> cases ht
  · rw [hrq, ← he] at ht; cases htp : t p <;> rw [htp] at ht <;> cases ht

theorem oddParity_not_extends3 : ¬ Extends3 OddParityArr := by
  intro h
  obtain ⟨_, t, ht⟩ := (extends3_iff_splits OddParityArr).mp h
  -- Rows 1 (0010), 2 (0100), 4 (1000) form a 2-row-pair-class triangle on pairs (0,1), (0,2), (0,3)
  -- Wait: check exact indices: r=0 is 0001, r=1 is 0010, r=2 is 0100!
  -- On (0,1): (0,0) rows are r=0 (0001) and r=1 (0010).
  -- On (0,2): (0,0) rows are r=0 (0001) and r=2 (0100).
  -- On (0,3): (0,0) rows are r=1 (0010) and r=2 (0100).
  have h01 : t 0 ≠ t 1 := two_row_class_diff OddParityArr t ht 0 1 (by decide) 0 1 (by decide)
  have h02 : t 0 ≠ t 2 := two_row_class_diff OddParityArr t ht 0 2 (by decide) 0 2 (by decide)
  have h12 : t 1 ≠ t 2 := two_row_class_diff OddParityArr t ht 0 3 (by decide) 1 2 (by decide)
  have tri : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by decide
  exact tri (t 0) (t 1) (t 2) h01 h02 h12

structure ListedInput where
  varCount : Nat
  clauses : List (List (Fin varCount))

def clauseListToMask {n : Nat} (c : List (Fin n)) : Mask n :=
  fun v => c.any (fun w => w == v)

def ListedInput.WellFormed (H : ListedInput) : Prop :=
  ∀ c, c ∈ H.clauses → c.length = 3 ∧ c.Nodup

def ListedInput.wellFormedBool (H : ListedInput) : Bool :=
  H.clauses.all (fun c => (c.length == 3) && (cardMask (clauseListToMask c) == 3))

theorem cardMask_clauseListToMask_eq_length_iff {n : Nat} (c : List (Fin n)) :
    (c.length = 3 ∧ cardMask (clauseListToMask c) = 3) ↔ (c.length = 3 ∧ c.Nodup) := by
  have hnodup_card : ∀ l : List (Fin n), l.Nodup → cardMask (clauseListToMask l) = l.length := by
    intro l
    induction l with
    | nil => intro _; exact cardMask_empty n
    | cons a tl ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, htl⟩
      have hsame : SameMask (clauseListToMask (a :: tl)) (insertMask (clauseListToMask tl) a) := by
        intro v
        unfold clauseListToMask insertMask
        simp only [List.any_cons]
        by_cases hva : v = a
        · subst hva; rw [fin_beq_self]; simp
        · have hne : (a == v) = false := beq_false_of_ne (Ne.symm hva)
          simp [hva, hne]
      have haf : clauseListToMask tl a = false := by
        unfold clauseListToMask
        cases ha : tl.any (fun w => w == a)
        · rfl
        · obtain ⟨w, hwm, hwa⟩ := List.any_eq_true.mp ha
          exact False.elim (hnotmem (((fin_beq_iff w a).mp hwa) ▸ hwm))
      rw [cardMask_congr hsame, cardMask_insert_of_false _ a haf, ih htl]; rfl
  have hcard_le : ∀ l : List (Fin n), cardMask (clauseListToMask l) ≤ l.length := by
    intro l
    induction l with
    | nil => rw [show clauseListToMask ([] : List (Fin n)) = emptyMask n from rfl, cardMask_empty]; exact Nat.le_refl 0
    | cons a tl ih =>
      have hsame : SameMask (clauseListToMask (a :: tl)) (insertMask (clauseListToMask tl) a) := by
        intro v; unfold clauseListToMask insertMask; simp only [List.any_cons]
        by_cases hva : v = a
        · subst hva; rw [fin_beq_self]; simp
        · have hne : (a == v) = false := beq_false_of_ne (Ne.symm hva); simp [hva, hne]
      rw [cardMask_congr hsame]
      cases haf : clauseListToMask tl a
      · rw [cardMask_insert_of_false _ a haf]; exact Nat.succ_le_succ ih
      · have hsame2 : SameMask (insertMask (clauseListToMask tl) a) (clauseListToMask tl) := by
          intro v; unfold insertMask; by_cases hva : v = a
          · subst hva; simp [haf]
          · simp [hva]
        rw [cardMask_congr hsame2]; exact Nat.le_trans ih (Nat.le_succ _)
  have hdup_lt : ∀ l : List (Fin n), ¬ l.Nodup → cardMask (clauseListToMask l) < l.length := by
    intro l
    induction l with
    | nil => intro h; exact False.elim (h List.nodup_nil)
    | cons a tl ih =>
      intro hnot
      by_cases hmem : a ∈ tl
      · have haf : clauseListToMask tl a = true := by
          unfold clauseListToMask; rw [List.any_eq_true]; exact ⟨a, hmem, fin_beq_self a⟩
        have hsame : SameMask (clauseListToMask (a :: tl)) (clauseListToMask tl) := by
          intro v; unfold clauseListToMask; simp only [List.any_cons]
          by_cases hva : v = a
          · subst hva; change (v == v || clauseListToMask tl v) = clauseListToMask tl v; rw [fin_beq_self, haf]; rfl
          · have hne : (a == v) = false := beq_false_of_ne (Ne.symm hva); simp [hne]
        rw [cardMask_congr hsame]
        exact Nat.lt_succ_of_le (hcard_le tl)
      · have hnt : ¬ tl.Nodup := fun ht => hnot (List.nodup_cons.mpr ⟨hmem, ht⟩)
        have hsame : SameMask (clauseListToMask (a :: tl)) (insertMask (clauseListToMask tl) a) := by
          intro v; unfold clauseListToMask insertMask; simp only [List.any_cons]
          by_cases hva : v = a
          · subst hva; rw [fin_beq_self]; simp
          · have hne : (a == v) = false := beq_false_of_ne (Ne.symm hva); simp [hva, hne]
        have haf : clauseListToMask tl a = false := by
          unfold clauseListToMask
          cases ha : tl.any (fun w => w == a)
          · rfl
          · obtain ⟨w, hwm, hwa⟩ := List.any_eq_true.mp ha
            exact False.elim (hmem (((fin_beq_iff w a).mp hwa) ▸ hwm))
        rw [cardMask_congr hsame, cardMask_insert_of_false _ a haf]
        exact Nat.succ_lt_succ (ih hnt)
  constructor
  · rintro ⟨hlen, hcard⟩
    refine ⟨hlen, ?_⟩
    by_cases hnd : c.Nodup
    · exact hnd
    · have hlt := hdup_lt c hnd; exact False.elim (by omega)
  · rintro ⟨hlen, hnd⟩
    exact ⟨hlen, (hnodup_card c hnd).trans hlen⟩

theorem ListedInput.wellFormedBool_eq_true (H : ListedInput) :
    H.wellFormedBool = true ↔ H.WellFormed := by
  unfold ListedInput.wellFormedBool ListedInput.WellFormed
  rw [List.all_eq_true]
  constructor
  · intro h c hc
    have h1 := h c hc
    simp only [Bool.and_eq_true, nat_beq_iff] at h1
    exact (cardMask_clauseListToMask_eq_length_iff c).mp h1
  · intro h c hc
    have h1 := (cardMask_clauseListToMask_eq_length_iff c).mpr (h c hc)
    rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff]
    exact h1

def ListedInput.HasColouring (H : ListedInput) : Prop :=
  ∃ s : Fin H.varCount → Bool, ∀ c, c ∈ H.clauses →
    (∃ v, v ∈ c ∧ s v = false) ∧ (∃ v, v ∈ c ∧ s v = true)

def ListedInput.SourceSatisfiable (H : ListedInput) : Prop :=
  H.WellFormed ∧ H.HasColouring

structure FiniteStr3Array where
  RowT : Type
  ColT : Type
  entry : RowT → ColT → Bool

def ListedInput.dedupClauses (H : ListedInput) : List (Mask H.varCount) :=
  dedupMasks (H.clauses.map clauseListToMask)

def ListedInput.Output (H : ListedInput) : FiniteStr3Array :=
  if H.wellFormedBool then
    let ds := H.dedupClauses
    if ds.isEmpty then
      ⟨Fin 8, Fin 3, CubeArr⟩
    else
      ⟨HubRow H.varCount ds.length, HubCol ds.length,
       HubArray (fun j => ds[j.val]'j.isLt)⟩
  else
    ⟨Fin 8, Fin 4, OddParityArr⟩

/-- Target 9: Fixed-output Cube (YES) and OddParity (NO) witnesses and totalized
    `ListedInput.Output` reduction preserving strength-3 and NAE-3SAT equivalence
    on every input (OneColumnExtension.lean total reduction). -/
theorem hub_total_output_reduction :
    (Strength3 CubeArr ∧ Extends3 CubeArr ∧ Strength3 OddParityArr ∧ ¬ Extends3 OddParityArr) ∧
    (∀ H : ListedInput, Strength3 H.Output.entry ∧ (Extends3 H.Output.entry ↔ H.SourceSatisfiable)) := by
  refine ⟨⟨cube_strength3, cube_extends3, oddParity_strength3, oddParity_not_extends3⟩, ?_⟩
  intro H
  unfold ListedInput.Output
  cases hwf : H.wellFormedBool
  · have hnotWF : ¬ H.WellFormed := fun h => by
      rw [(ListedInput.wellFormedBool_eq_true H).mpr h] at hwf; cases hwf
    exact ⟨oddParity_strength3, ⟨fun he => (oddParity_not_extends3 he).elim, fun hs => (hnotWF hs.1).elim⟩⟩
  · dsimp only
    have hWF := (ListedInput.wellFormedBool_eq_true H).mp hwf
    cases hempty : H.dedupClauses.isEmpty
    · have hne : H.dedupClauses ≠ [] := List.isEmpty_eq_false_iff.mp hempty
      have hpos : 0 < H.dedupClauses.length := by
        cases h : H.dedupClauses with
        | nil => exact (hne h).elim
        | cons _ _ => simp
      let cl : Fin H.dedupClauses.length → Mask H.varCount := fun j => H.dedupClauses[j.val]'j.isLt
      have hthree : ∀ j, cardMask (cl j) = 3 := by
        intro j
        have hm : cl j ∈ H.clauses.map clauseListToMask :=
          dedupMasks_subset _ _ (List.getElem_mem j.isLt)
        obtain ⟨c, hcm, hceq⟩ := List.mem_map.mp hm
        rw [← hceq]
        exact ((cardMask_clauseListToMask_eq_length_iff c).mpr (hWF c hcm)).2
      have hdist : ∀ i j, SameMask (cl i) (cl j) → i = j := by
        intro i j hsame
        by_cases hij : i = j
        · exact hij
        · have hneV : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          exact False.elim (dedupMasks_pairwise_distinct _ i.val j.val i.isLt j.isLt hneV hsame)
      have hmain := hub_strength_and_extension_iff_nae3sat hpos cl hthree hdist
      refine ⟨hmain.1, hmain.2.trans ?_⟩
      constructor
      · rintro ⟨s, hs⟩
        refine ⟨hWF, s, fun c hc => ?_⟩
        obtain ⟨A, hAd, hAsame⟩ := (dedupMasks_mem_iff (H.clauses.map clauseListToMask) (clauseListToMask c)).mpr
          ⟨clauseListToMask c, List.mem_map_of_mem hc, fun _ => rfl⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hAd
        have hcl := hs ⟨idx, hidx⟩
        have hmem_iff : ∀ v : Fin H.varCount, cl ⟨idx, hidx⟩ v = true ↔ v ∈ c := by
          intro v
          have h1 : cl ⟨idx, hidx⟩ v = clauseListToMask c v := by
            change ((dedupMasks (H.clauses.map clauseListToMask))[idx]'hidx) v = clauseListToMask c v
            rw [hget]; exact hAsame v
          rw [h1]; unfold clauseListToMask
          simp only [List.any_eq_true, beq_iff_eq]
          exact ⟨fun ⟨w, hw, hwe⟩ => hwe ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
        exact ⟨by obtain ⟨v, hv1, hv2⟩ := hcl.1; exact ⟨v, (hmem_iff v).mp hv1, hv2⟩,
               by obtain ⟨v, hv1, hv2⟩ := hcl.2; exact ⟨v, (hmem_iff v).mp hv1, hv2⟩⟩
      · rintro ⟨_, s, hs⟩
        refine ⟨s, fun j => ?_⟩
        have hm : cl j ∈ H.clauses.map clauseListToMask :=
          dedupMasks_subset _ _ (List.getElem_mem j.isLt)
        obtain ⟨c, hcm, hceq⟩ := List.mem_map.mp hm
        have hmem_iff : ∀ v : Fin H.varCount, v ∈ c ↔ cl j v = true := by
          intro v; rw [← hceq]; unfold clauseListToMask
          simp only [List.any_eq_true, beq_iff_eq]
          exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, hwe⟩ => hwe ▸ hw⟩
        exact ⟨by obtain ⟨v, hv1, hv2⟩ := (hs c hcm).1; exact ⟨v, (hmem_iff v).mp hv1, hv2⟩,
               by obtain ⟨v, hv1, hv2⟩ := (hs c hcm).2; exact ⟨v, (hmem_iff v).mp hv1, hv2⟩⟩
    · have henil : H.dedupClauses = [] := by
        cases h : H.dedupClauses with
        | nil => rfl
        | cons _ _ => rw [h] at hempty; cases hempty
      have hcnil : H.clauses = [] := by
        cases h : H.clauses with
        | nil => rfl
        | cons c _ =>
          obtain ⟨A, hA, _⟩ := (dedupMasks_mem_iff (H.clauses.map clauseListToMask) (clauseListToMask c)).mpr
            ⟨clauseListToMask c, by rw [h]; exact List.mem_cons_self, fun _ => rfl⟩
          change A ∈ H.dedupClauses at hA
          rw [henil] at hA; cases hA
      exact ⟨cube_strength3, ⟨fun _ => ⟨hWF, fun _ => false, fun c hc => by rw [hcnil] at hc; cases hc⟩,
        fun _ => cube_extends3⟩⟩

-- ============================================================================
-- Section 7: Exact Hub-Row Count, Cubic Padding Bound & PaddingFour Tightness
-- ============================================================================

/-- Target 10: Exact hub-row column count `k = 4m + 2`, row count `R = n + k + 2P`,
    exact binomial/divisibility identities, cleared-denominator equivalence, and
    exact upper bounds `P ≤ (k^3 + 5k + 6)/6` and `R ≤ n + (k^3 + 8k + 6)/3`
    (RowCount.lean + PaddingBound.lean). -/
theorem hub_row_count_and_padding_cubic_bound (n m : Nat) :
    let k := 4 * m + 2
    let P := (hubPadList m).length
    let R := n + k + 2 * P
    (allHubCols m).length = k ∧
    2 * chooseNat k 2 + k = k * k ∧
    6 * (1 + k + chooseNat k 2 + chooseNat k 3) = k * k * k + 5 * k + 6 ∧
    6 * ((k * k * k + 5 * k + 6) / 6) = k * k * k + 5 * k + 6 ∧
    3 * ((k * k * k + 8 * k + 6) / 3) = k * k * k + 8 * k + 6 ∧
    (R ≤ n + (k * k * k + 8 * k + 6) / 3 ↔ 3 * R ≤ 3 * n + k * k * k + 8 * k + 6) ∧
    P ≤ 1 + k + chooseNat k 2 + chooseNat k 3 ∧
    P ≤ (k * k * k + 5 * k + 6) / 6 ∧
    R = n + k + 2 * P ∧
    R ≤ n + (k * k * k + 8 * k + 6) / 3 := by
  dsimp only
  have hcol : (allHubCols m).length = 4 * m + 2 := allHubCols_length m
  have h2 := choose_two_scaled (4 * m + 2)
  have h6 : 6 * (1 + (4 * m + 2) + chooseNat (4 * m + 2) 2 + chooseNat (4 * m + 2) 3) =
      (4 * m + 2) * (4 * m + 2) * (4 * m + 2) + 5 * (4 * m + 2) + 6 := by
    rw [← sumChoose_three_expand (4 * m + 2)]; exact binomial_sum_scaled (4 * m + 2)
  have hPle : (hubPadList m).length ≤ 1 + (4 * m + 2) + chooseNat (4 * m + 2) 2 + chooseNat (4 * m + 2) 3 := by
    have h1 : (hubPadList m).length ≤ (padMasks (4 * m + 2) 3).length := List.length_filter_le _ _
    rw [padMasks_length, sumChoose_three_expand] at h1
    exact h1
  refine ⟨hcol, h2, h6, by omega, by omega, ⟨by omega, by omega⟩, hPle, by omega, rfl, by omega⟩

-- PaddingFour tightness control at m = 4, k = 18 (`PaddingFourWitness.lean`)
-- Symbolic constructive injection of all C(8,4) * 2^4 = 1120 independent size-4 subsets
-- into any complete list P4 of valid size-4 independent masks on `Fin 18` (`HubCol 4`)!
def validPad4At4 (Z : Mask 18) : Bool :=
  (cardMask Z ≤ 4) && hubPadIndepBool (m := 4) Z

def fourSlotList : List (List (Fin 8)) :=
  (finList 8).flatMap (fun a =>
    ((finList 8).filter (fun b => a.val < b.val)).flatMap (fun b =>
      ((finList 8).filter (fun c => b.val < c.val)).flatMap (fun c =>
        ((finList 8).filter (fun d => c.val < d.val)).map (fun d => [a, b, c, d]))))

def pad4SelectionCount : Nat := fourSlotList.length * 16

def slotToHubCol4 (slot : Fin 8) (choice : Bool) : HubCol 4 :=
  let side := slot.val >= 4
  let j : Fin 4 := ⟨slot.val % 4, by omega⟩
  HubCol.owned side j choice

theorem slotToHubCol4_inj {s1 s2 : Fin 8} {b1 b2 : Bool}
    (h : slotToHubCol4 s1 b1 = slotToHubCol4 s2 b2) : s1 = s2 ∧ b1 = b2 := by
  unfold slotToHubCol4 at h
  injection h with hside hj hchoice
  have hq : s1.val / 4 = s2.val / 4 := by
    have hs1 : s1.val < 8 := s1.isLt
    have hs2 : s2.val < 8 := s2.isLt
    have hge : (s1.val ≥ 4) ↔ (s2.val ≥ 4) := by
      constructor
      · intro h1; have hd : decide (s1.val ≥ 4) = true := decide_eq_true h1
        rw [hside] at hd; exact of_decide_eq_true hd
      · intro h2; have hd : decide (s2.val ≥ 4) = true := decide_eq_true h2
        rw [← hside] at hd; exact of_decide_eq_true hd
    by_cases h1 : s1.val ≥ 4
    · have h2 := hge.mp h1; omega
    · have h2 : ¬ (s2.val ≥ 4) := fun h => h1 (hge.mpr h); omega
  have hr : s1.val % 4 = s2.val % 4 := congrArg Fin.val hj
  exact ⟨Fin.ext (by omega), hchoice⟩

theorem slotToHubCol4_not_desig {s1 s2 : Fin 8} (hne : s1 ≠ s2) (b1 b2 : Bool) :
    ¬ Designated (slotToHubCol4 s1 b1) (slotToHubCol4 s2 b2) := by
  intro hdes
  unfold slotToHubCol4 Designated designatedBool at hdes
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hdes
  rcases hdes with ⟨⟨hside, hj⟩, _⟩
  have h1 : slotToHubCol4 s1 false = slotToHubCol4 s2 false := by
    unfold slotToHubCol4; dsimp only; rw [hside, hj]
  exact hne (slotToHubCol4_inj h1).1

def bitAt (bits : Fin 16) (pos : Nat) : Bool :=
  match pos with
  | 0 => (bits.val / 8) % 2 == 1
  | 1 => (bits.val / 4) % 2 == 1
  | 2 => (bits.val / 2) % 2 == 1
  | _ => bits.val % 2 == 1

theorem bitAt_ext (a b : Fin 16)
    (h0 : bitAt a 0 = bitAt b 0) (h1 : bitAt a 1 = bitAt b 1)
    (h2 : bitAt a 2 = bitAt b 2) (h3 : bitAt a 3 = bitAt b 3) : a = b := by
  have hall : finAll (fun x : Fin 16 => finAll (fun y : Fin 16 =>
      !(bitAt x 0 == bitAt y 0) || !(bitAt x 1 == bitAt y 1) ||
      !(bitAt x 2 == bitAt y 2) || !(bitAt x 3 == bitAt y 3) || (x == y))) = true := by
    decide
  simp only [finAll_eq_true] at hall
  have hxy := hall a b
  simp only [h0, h1, h2, h3, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hxy
  exact hxy

def selectionMask4 (slots : List (Fin 8)) (bits : Fin 16) : Mask 18 :=
  match slots with
  | [s0, s1, s2, s3] =>
    let c0 := HubCol.toFin (slotToHubCol4 s0 (bitAt bits 0))
    let c1 := HubCol.toFin (slotToHubCol4 s1 (bitAt bits 1))
    let c2 := HubCol.toFin (slotToHubCol4 s2 (bitAt bits 2))
    let c3 := HubCol.toFin (slotToHubCol4 s3 (bitAt bits 3))
    fun i => decide (i = c0) || decide (i = c1) || decide (i = c2) || decide (i = c3)
  | _ => emptyMask 18

def isFourStrictInc : List (Fin 8) → Bool
  | [s0, s1, s2, s3] => decide (s0.val < s1.val) && decide (s1.val < s2.val) && decide (s2.val < s3.val)
  | _ => false

theorem fourSlotList_len : fourSlotList.length = 70 := by decide

theorem fourSlotList_strict : fourSlotList.all isFourStrictInc = true := by decide

theorem fourSlotList_nodup_check :
    finAll (fun i : Fin fourSlotList.length => finAll (fun j : Fin fourSlotList.length =>
      (i == j) || !(fourSlotList[i.val] == fourSlotList[j.val]))) = true := by
  decide

theorem selectionMask4_valid (s0 s1 s2 s3 : Fin 8)
    (h01 : s0.val < s1.val) (h12 : s1.val < s2.val) (h23 : s2.val < s3.val) (bits : Fin 16) :
    validPad4At4 (selectionMask4 [s0, s1, s2, s3] bits) = true := by
  let c0 := HubCol.toFin (slotToHubCol4 s0 (bitAt bits 0))
  let c1 := HubCol.toFin (slotToHubCol4 s1 (bitAt bits 1))
  let c2 := HubCol.toFin (slotToHubCol4 s2 (bitAt bits 2))
  let c3 := HubCol.toFin (slotToHubCol4 s3 (bitAt bits 3))
  have hcol_ne : ∀ (x y : Fin 8) (bx by_ : Bool), x.val < y.val →
      HubCol.toFin (slotToHubCol4 x bx) ≠ HubCol.toFin (slotToHubCol4 y by_) := by
    intro x y bx by_ hlt hEq
    have hc : slotToHubCol4 x bx = slotToHubCol4 y by_ := by
      have := congrArg HubCol.ofFin hEq
      rw [HubCol.ofFin_toFin, HubCol.ofFin_toFin] at this; exact this
    have hx := (slotToHubCol4_inj hc).1
    have : x.val = y.val := congrArg Fin.val hx
    omega
  have hc01 : c0 ≠ c1 := hcol_ne s0 s1 _ _ h01
  have hc02 : c0 ≠ c2 := hcol_ne s0 s2 _ _ (by omega)
  have hc03 : c0 ≠ c3 := hcol_ne s0 s3 _ _ (by omega)
  have hc12 : c1 ≠ c2 := hcol_ne s1 s2 _ _ h12
  have hc13 : c1 ≠ c3 := hcol_ne s1 s3 _ _ (by omega)
  have hc23 : c2 ≠ c3 := hcol_ne s2 s3 _ _ h23
  unfold validPad4At4
  rw [Bool.and_eq_true, decide_eq_true_eq, hubPadIndepBool_eq_true]
  constructor
  · have hsame : SameMask (selectionMask4 [s0, s1, s2, s3] bits) (insertMask (tripleMask c1 c2 c3) c0) := by
      intro i
      change (decide (i = c0) || decide (i = c1) || decide (i = c2) || decide (i = c3)) =
        (if i = c0 then true else decide (i = c1) || decide (i = c2) || decide (i = c3))
      by_cases e0 : i = c0 <;> simp [e0]
    have hf0 : tripleMask c1 c2 c3 c0 = false := by
      unfold tripleMask; simp [hc01, hc02, hc03]
    rw [cardMask_congr hsame, cardMask_insert_of_false _ c0 hf0, cardMask_triple c1 c2 c3 hc12 hc13 hc23]
    exact Nat.le_refl 4
  · intro u v hu hv
    have hmem : ∀ w : HubCol 4, selectionMask4 [s0, s1, s2, s3] bits (HubCol.toFin w) = true →
        w = slotToHubCol4 s0 (bitAt bits 0) ∨ w = slotToHubCol4 s1 (bitAt bits 1) ∨
        w = slotToHubCol4 s2 (bitAt bits 2) ∨ w = slotToHubCol4 s3 (bitAt bits 3) := by
      intro w hw
      unfold selectionMask4 at hw
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
      have injF : ∀ x y : HubCol 4, HubCol.toFin x = HubCol.toFin y → x = y := by
        intro x y hEq; have := congrArg HubCol.ofFin hEq
        rw [HubCol.ofFin_toFin, HubCol.ofFin_toFin] at this; exact this
      rcases hw with ((h | h) | h) | h
      · exact Or.inl (injF _ _ h)
      · exact Or.inr (Or.inl (injF _ _ h))
      · exact Or.inr (Or.inr (Or.inl (injF _ _ h)))
      · exact Or.inr (Or.inr (Or.inr (injF _ _ h)))
    rcases hmem u hu with rfl | rfl | rfl | rfl <;> rcases hmem v hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact fun h => designated_ne h rfl
      | exact slotToHubCol4_not_desig (fun e => by have := congrArg Fin.val e; omega) _ _

theorem selectionMask4_inj (s0 s1 s2 s3 t0 t1 t2 t3 : Fin 8)
    (hs01 : s0.val < s1.val) (hs12 : s1.val < s2.val) (hs23 : s2.val < s3.val)
    (ht01 : t0.val < t1.val) (ht12 : t1.val < t2.val) (ht23 : t2.val < t3.val)
    (ba bb : Fin 16)
    (heq : SameMask (selectionMask4 [s0, s1, s2, s3] ba) (selectionMask4 [t0, t1, t2, t3] bb)) :
    [s0, s1, s2, s3] = [t0, t1, t2, t3] ∧ ba = bb := by
  have injC : ∀ (x y : Fin 8) (bx by_ : Bool),
      HubCol.toFin (slotToHubCol4 x bx) = HubCol.toFin (slotToHubCol4 y by_) → x = y ∧ bx = by_ := by
    intro x y bx by_ h
    have h1 := congrArg HubCol.ofFin h
    rw [HubCol.ofFin_toFin, HubCol.ofFin_toFin] at h1
    exact slotToHubCol4_inj h1
  have fwd : ∀ (x : Fin 8) (bx : Bool),
      selectionMask4 [s0, s1, s2, s3] ba (HubCol.toFin (slotToHubCol4 x bx)) = true →
      (x = t0 ∧ bx = bitAt bb 0) ∨ (x = t1 ∧ bx = bitAt bb 1) ∨
      (x = t2 ∧ bx = bitAt bb 2) ∨ (x = t3 ∧ bx = bitAt bb 3) := by
    intro x bx hx
    rw [heq] at hx
    unfold selectionMask4 at hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with ((h | h) | h) | h
    · exact Or.inl (injC _ _ _ _ h)
    · exact Or.inr (Or.inl (injC _ _ _ _ h))
    · exact Or.inr (Or.inr (Or.inl (injC _ _ _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (injC _ _ _ _ h)))
  have h0 := fwd s0 (bitAt ba 0) (by unfold selectionMask4; simp)
  have h1 := fwd s1 (bitAt ba 1) (by unfold selectionMask4; simp)
  have h2 := fwd s2 (bitAt ba 2) (by unfold selectionMask4; simp)
  have h3 := fwd s3 (bitAt ba 3) (by unfold selectionMask4; simp)
  -- Since s0 < s1 < s2 < s3 and t0 < t1 < t2 < t3 and each s_i ∈ {t0, t1, t2, t3},
  -- strictly increasing order forces s_i = t_i and bitAt ba i = bitAt bb i!
  have hs_eq : s0 = t0 ∧ s1 = t1 ∧ s2 = t2 ∧ s3 = t3 ∧
      bitAt ba 0 = bitAt bb 0 ∧ bitAt ba 1 = bitAt bb 1 ∧
      bitAt ba 2 = bitAt bb 2 ∧ bitAt ba 3 = bitAt bb 3 := by
    rcases h0 with ⟨e0, b0⟩ | ⟨e0, b0⟩ | ⟨e0, b0⟩ | ⟨e0, b0⟩ <;>
    rcases h1 with ⟨e1, b1⟩ | ⟨e1, b1⟩ | ⟨e1, b1⟩ | ⟨e1, b1⟩ <;>
    rcases h2 with ⟨e2, b2⟩ | ⟨e2, b2⟩ | ⟨e2, b2⟩ | ⟨e2, b2⟩ <;>
    rcases h3 with ⟨e3, b3⟩ | ⟨e3, b3⟩ | ⟨e3, b3⟩ | ⟨e3, b3⟩
    all_goals
      try (exact ⟨e0, e1, e2, e3, b0, b1, b2, b3⟩)
      try (have v0 := congrArg Fin.val e0; have v1 := congrArg Fin.val e1;
           have v2 := congrArg Fin.val e2; have v3 := congrArg Fin.val e3; omega)
  rcases hs_eq with ⟨rfl, rfl, rfl, rfl, b0, b1, b2, b3⟩
  exact ⟨rfl, bitAt_ext ba bb b0 b1 b2 b3⟩

def selectionMaskOfIdx (idx : Fin 1120) : Mask 18 :=
  let sIdx := idx.val / 16
  let bits : Fin 16 := ⟨idx.val % 16, by omega⟩
  let slots := fourSlotList[sIdx]'(by rw [fourSlotList_len]; omega)
  selectionMask4 slots bits

theorem findIdx_lt_of_exists {α : Type} (l : List α) (p : α → Bool)
    (h : ∃ x, x ∈ l ∧ p x = true) : l.findIdx p < l.length := by
  induction l with
  | nil => rcases h with ⟨_, hm, _⟩; cases hm
  | cons a tl ih =>
    simp only [List.findIdx_cons, List.length_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases h with ⟨x, hm, hx⟩
      cases hm with
      | head => rw [hpa] at hx; cases hx
      | tail _ htl => exact Nat.succ_lt_succ (ih ⟨x, htl, hx⟩)
    · simp

theorem findIdx_getElem_of_exists {α : Type} (l : List α) (p : α → Bool)
    (hlt : l.findIdx p < l.length) : p (l[l.findIdx p]'hlt) = true := by
  induction l with
  | nil => simp at hlt
  | cons a tl ih =>
    by_cases hpa : p a = true
    · have h0 : (a :: tl).findIdx p = 0 := by simp [List.findIdx_cons, hpa]
      simp [h0, hpa]
    · have hf : p a = false := Bool.eq_false_iff.mpr hpa
      have hs : (a :: tl).findIdx p = tl.findIdx p + 1 := by simp [List.findIdx_cons, hf]
      have hlt' : tl.findIdx p < tl.length := by rw [hs, List.length_cons] at hlt; omega
      have hget : (a :: tl)[(a :: tl).findIdx p]'hlt = tl[tl.findIdx p]'hlt' := by
        simp [hs]
      rw [hget]
      exact ih hlt'

theorem selectionMask4_valid_list (l : List (Fin 8)) (hst : isFourStrictInc l = true) (bits : Fin 16) :
    validPad4At4 (selectionMask4 l bits) = true := by
  match l with
  | [s0, s1, s2, s3] =>
    simp only [isFourStrictInc, Bool.and_eq_true, decide_eq_true_eq] at hst
    exact selectionMask4_valid s0 s1 s2 s3 hst.1.1 hst.1.2 hst.2 bits
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [isFourStrictInc] at hst

theorem selectionMask4_inj_list (la lb : List (Fin 8))
    (ha : isFourStrictInc la = true) (hb : isFourStrictInc lb = true) (ba bb : Fin 16)
    (heq : SameMask (selectionMask4 la ba) (selectionMask4 lb bb)) :
    la = lb ∧ ba = bb := by
  match la, lb with
  | [s0, s1, s2, s3], [r0, r1, r2, r3] =>
    simp only [isFourStrictInc, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    exact selectionMask4_inj s0 s1 s2 s3 r0 r1 r2 r3 ha.1.1 ha.1.2 ha.2 hb.1.1 hb.1.2 hb.2 ba bb heq
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
    simp [isFourStrictInc] at ha
  | [_, _, _, _], [] | [_, _, _, _], [_] | [_, _, _, _], [_, _]
  | [_, _, _, _], [_, _, _] | [_, _, _, _], _ :: _ :: _ :: _ :: _ :: _ =>
    simp [isFourStrictInc] at hb

theorem selectionMaskOfIdx_valid (idx : Fin 1120) :
    validPad4At4 (selectionMaskOfIdx idx) = true := by
  unfold selectionMaskOfIdx
  have hsi : idx.val / 16 < fourSlotList.length := by rw [fourSlotList_len]; omega
  exact selectionMask4_valid_list _ (List.all_eq_true.mp fourSlotList_strict _ (List.getElem_mem hsi)) _

theorem paddingFour_lower_of_list (P4 : List (Mask 18))
    (hcomplete : ∀ Z : Mask 18, validPad4At4 Z = true → ∃ W, W ∈ P4 ∧ SameMask W Z) :
    1120 ≤ P4.length := by
  have hexP4 : ∀ idx : Fin 1120, ∃ W, W ∈ P4 ∧ sameMaskBool (selectionMaskOfIdx idx) W = true := by
    intro idx
    obtain ⟨W, hWm, hWs⟩ := hcomplete (selectionMaskOfIdx idx) (selectionMaskOfIdx_valid idx)
    exact ⟨W, hWm, (sameMaskBool_eq_true _ _).mpr (fun i => (hWs i).symm)⟩
  let f : Fin 1120 → Fin P4.length := fun idx =>
    ⟨P4.findIdx (sameMaskBool (selectionMaskOfIdx idx)), findIdx_lt_of_exists P4 _ (hexP4 idx)⟩
  apply fin_card_le_of_inj f
  intro a b hab
  have haLt : P4.findIdx (sameMaskBool (selectionMaskOfIdx a)) < P4.length :=
    findIdx_lt_of_exists P4 _ (hexP4 a)
  have hbLt : P4.findIdx (sameMaskBool (selectionMaskOfIdx b)) < P4.length :=
    findIdx_lt_of_exists P4 _ (hexP4 b)
  have haM := (sameMaskBool_eq_true _ _).mp (findIdx_getElem_of_exists P4 _ haLt)
  have hbM := (sameMaskBool_eq_true _ _).mp (findIdx_getElem_of_exists P4 _ hbLt)
  have hidxEq : P4.findIdx (sameMaskBool (selectionMaskOfIdx a)) =
      P4.findIdx (sameMaskBool (selectionMaskOfIdx b)) := congrArg Fin.val hab
  have hsame : SameMask (selectionMaskOfIdx a) (selectionMaskOfIdx b) := by
    intro i
    have h1 := haM i
    have h2 := hbM i
    have hW : P4[P4.findIdx (sameMaskBool (selectionMaskOfIdx a))]'haLt =
              P4[P4.findIdx (sameMaskBool (selectionMaskOfIdx b))]'hbLt := by
      congr 1
    rw [h1, hW, ← h2]
  unfold selectionMaskOfIdx at hsame
  have hsa : a.val / 16 < fourSlotList.length := by rw [fourSlotList_len]; omega
  have hsb : b.val / 16 < fourSlotList.length := by rw [fourSlotList_len]; omega
  have hsta := List.all_eq_true.mp fourSlotList_strict _ (List.getElem_mem hsa)
  have hstb := List.all_eq_true.mp fourSlotList_strict _ (List.getElem_mem hsb)
  obtain ⟨hslotEq, hbEq⟩ := selectionMask4_inj_list _ _ hsta hstb _ _ hsame
  have hnd := (finAll_eq_true _).mp fourSlotList_nodup_check ⟨a.val / 16, hsa⟩
  have hnd2 := (finAll_eq_true _).mp hnd ⟨b.val / 16, hsb⟩
  have hlistRefl : ∀ l : List (Fin 8), (l == l) = true := by
    intro l; induction l with
    | nil => rfl
    | cons x tl ih => change (x == x && tl == tl) = true; rw [fin_beq_self, ih]; rfl
  rw [hslotEq, hlistRefl] at hnd2
  simp only [Bool.not_true, Bool.or_false] at hnd2
  have hdivEq : a.val / 16 = b.val / 16 := congrArg Fin.val ((fin_beq_iff _ _).mp hnd2)
  have hmodEq : a.val % 16 = b.val % 16 := congrArg Fin.val hbEq
  exact Fin.ext (by omega)

/-- Target 11: Sharpness / tightness counterexample for `PaddingFour` at `m = 4, k = 18`
    (`C(8,4) * 2^4 = 1120` independent size-4 subsets > cubic ceiling `988`, and row count
    `18 + 2 * P4 ≥ 2258 > 1994`; port of `PaddingFourWitness.lean`). -/
theorem padding_four_tightness_witness_and_counterexample :
    fourSlotList.length = 70 ∧
    pad4SelectionCount = 1120 ∧
    (∀ idx : Fin 1120, validPad4At4 (selectionMaskOfIdx idx) = true) ∧
    (∀ P4 : List (Mask 18),
      (∀ Z : Mask 18, validPad4At4 Z = true → ∃ W, W ∈ P4 ∧ SameMask W Z) →
      1120 ≤ P4.length ∧
      ¬ (P4.length ≤ (18 * 18 * 18 + 5 * 18 + 6) / 6) ∧
      ¬ (18 + 2 * P4.length ≤ (18 * 18 * 18 + 8 * 18 + 6) / 3)) := by
  refine ⟨fourSlotList_len, by unfold pad4SelectionCount; rw [fourSlotList_len],
    selectionMaskOfIdx_valid, ?_⟩
  intro P4 hcomp
  have hge := paddingFour_lower_of_list P4 hcomp
  exact ⟨hge, by omega, by omega⟩

-- ============================================================================
-- Section 8: Small-Parameter Non-Extendible & Exact Benchmark Witnesses
-- ============================================================================

-- CA(12; 3, 6, 2) non-extendible representative 7 (Colbourn, Keri, Rivas Soriano, Schlage-Puchta 2010)
def ca12Rows : List (List Bool) :=
  [ [false, false, false, false, false, false]
  , [false, false, true,  true,  true,  false]
  , [false, true,  false, true,  true,  true ]
  , [false, true,  true,  false, true,  false]
  , [true,  false, false, true,  true,  false]
  , [true,  false, true,  true,  false, true ]
  , [true,  true,  false, false, true,  true ]
  , [true,  true,  true,  true,  false, false]
  , [false, false, false, true,  false, true ]
  , [false, true,  true,  false, false, true ]
  , [true,  false, true,  false, true,  true ]
  , [true,  true,  false, false, false, false]
  ]

def ca12x6 (r : Fin 12) (c : Fin 6) : Bool :=
  ((ca12Rows[r.val]?.getD [])[c.val]?.getD false)

theorem ca12x6_strength3 : Strength3 ca12x6 :=
  strength3_of_bool ca12x6 (by decide)

-- Fast constructive backtracking refutation for `¬ Extends3 ca12x6`:
-- Every pair class is a list of row indices (as `Nat < 12`).
def ca12PairClasses : List (List (Fin 12)) :=
  (finList 6).flatMap (fun c =>
    ((finList 6).filter (fun d => c.val < d.val)).flatMap (fun d =>
      [false, true].flatMap (fun x =>
        [false, true].map (fun y =>
          (finList 12).filter (fun r => (ca12x6 r c == x) && (ca12x6 r d == y))))))

-- Check whether a partial coloring `assign : List Bool` (of length `k`) already makes
-- some pair class (whose rows are all `< k`) monochromatic.
def ca12HasMonoClass (assign : List Bool) : Bool :=
  ca12PairClasses.any (fun cls =>
    cls.all (fun r => r.val < assign.length) &&
    (cls.all (fun r => assign[r.val]?.getD false == false) ||
     cls.all (fun r => assign[r.val]?.getD false == true)))

def ca12NoValidFrom : (rem : Nat) → (assign : List Bool) → Bool
  | 0, assign => ca12HasMonoClass assign
  | rem + 1, assign =>
    if ca12HasMonoClass assign then true
    else
      ca12NoValidFrom rem (assign ++ [false]) &&
      ca12NoValidFrom rem (assign ++ [true])

theorem ca12_backtrack_sound (rem : Nat) (assign : List Bool) (hk : assign.length + rem = 12)
    (t : Fin 12 → Bool)
    (hagree : ∀ r : Fin 12, r.val < assign.length → assign[r.val]?.getD false = t r)
    (hvalid : ∀ cls, cls ∈ ca12PairClasses →
      (∃ r, r ∈ cls ∧ t r = false) ∧ (∃ r, r ∈ cls ∧ t r = true)) :
    ca12NoValidFrom rem assign = false := by
  have hnotMono : ∀ (a : List Bool),
      (∀ r : Fin 12, r.val < a.length → a[r.val]?.getD false = t r) →
      ca12HasMonoClass a = false := by
    intro a hag
    unfold ca12HasMonoClass
    cases hm : ca12PairClasses.any (fun cls =>
        cls.all (fun r => r.val < a.length) &&
        (cls.all (fun r => a[r.val]?.getD false == false) ||
         cls.all (fun r => a[r.val]?.getD false == true)))
    · rfl
    · obtain ⟨cls, hcls, hcond⟩ := List.any_eq_true.mp hm
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨hlt, h0 | h1⟩
      · obtain ⟨r, hrm, hrt⟩ := (hvalid cls hcls).2
        have hEq := hag r (hlt r hrm)
        rw [h0 r hrm] at hEq; rw [hrt] at hEq; cases hEq
      · obtain ⟨r, hrm, hrt⟩ := (hvalid cls hcls).1
        have hEq := hag r (hlt r hrm)
        rw [h1 r hrm] at hEq; rw [hrt] at hEq; cases hEq
  induction rem generalizing assign with
  | zero => exact hnotMono assign hagree
  | succ rem ih =>
    simp only [ca12NoValidFrom, hnotMono assign hagree, Bool.false_eq_true, ↓reduceIte]
    have hstep : ∀ b : Bool, t ⟨assign.length, by omega⟩ = b →
        ∀ r : Fin 12, r.val < (assign ++ [b]).length → (assign ++ [b])[r.val]?.getD false = t r := by
      intro b hb r hr
      simp only [List.length_append, List.length_singleton] at hr
      by_cases hlt : r.val < assign.length
      · rw [List.getElem?_append_left hlt]
        exact hagree r hlt
      · have hreq : r.val = assign.length := by omega
        rw [List.getElem?_append_right (by omega), hreq, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        have hrfin : r = ⟨assign.length, by omega⟩ := Fin.ext hreq
        rw [hrfin, hb]
    cases htk : t ⟨assign.length, by omega⟩
    · have h0 := ih (assign ++ [false]) (by simp; omega) (hstep false htk)
      rw [h0]; rfl
    · have h1 := ih (assign ++ [true]) (by simp; omega) (hstep true htk)
      rw [h1, Bool.and_false]

theorem ca12x6_not_extends3 : ¬ Extends3 ca12x6 := by
  intro h
  obtain ⟨_, t, ht⟩ := (extends3_iff_splits ca12x6).mp h
  have hvalid : ∀ cls, cls ∈ ca12PairClasses →
      (∃ r, r ∈ cls ∧ t r = false) ∧ (∃ r, r ∈ cls ∧ t r = true) := by
    intro cls hcls
    simp only [ca12PairClasses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcls
    obtain ⟨c, _, d, ⟨_, hcd⟩, x, _, y, _, rfl⟩ := hcls
    have hne : c ≠ d := fun he => by
      have : c.val = d.val := congrArg Fin.val he
      simp only [decide_eq_true_eq] at hcd; omega
    constructor
    · obtain ⟨r, hrc, hrd, hrt⟩ := ht c d hne x y false
      refine ⟨r, ?_, hrt⟩
      rw [List.mem_filter]
      exact ⟨finList_mem r, by simp [hrc, hrd]⟩
    · obtain ⟨r, hrc, hrd, hrt⟩ := ht c d hne x y true
      refine ⟨r, ?_, hrt⟩
      rw [List.mem_filter]
      exact ⟨finList_mem r, by simp [hrc, hrd]⟩
  have hfalse : ca12NoValidFrom 12 [] = false :=
    ca12_backtrack_sound 12 [] rfl t (fun r hr => by simp at hr) hvalid
  have htrue : ca12NoValidFrom 12 [] = true := by decide
  rw [htrue] at hfalse; cases hfalse

-- Fano plane (7 points, 7 lines) NO vs Fano minus one line (7 points, 6 lines) YES
def fanoLines : List (List (Fin 7)) :=
  [ [0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2] ]

def fanoClauses (j : Fin 7) : Mask 7 :=
  clauseListToMask (fanoLines[j.val]'(by have := j.isLt; exact this))

def fanoMinusOneClauses (j : Fin 6) : Mask 7 :=
  clauseListToMask (fanoLines[j.val + 1]'(by have := j.isLt; exact Nat.succ_lt_succ this))

theorem fano_not_nae_sat : ¬ NAESatisfiable fanoClauses := by
  rintro ⟨s, hs⟩
  have hcode : ∀ mask : Nat, mask < 128 →
      ∃ j : Fin 7,
        (∀ v : Fin 7, fanoClauses j v = true → ((mask / (2 ^ v.val)) % 2 == 1) = false) ∨
        (∀ v : Fin 7, fanoClauses j v = true → ((mask / (2 ^ v.val)) % 2 == 1) = true) := by
    have hall : (List.range 128).all (fun mask =>
        finAny (fun j : Fin 7 =>
          finAll (fun v : Fin 7 => !fanoClauses j v || !((mask / (2 ^ v.val)) % 2 == 1)) ||
          finAll (fun v : Fin 7 => !fanoClauses j v || ((mask / (2 ^ v.val)) % 2 == 1)))) = true := by
      decide
    intro mask hlt
    have hm := List.all_eq_true.mp hall mask (List.mem_range.mpr hlt)
    obtain ⟨j, hj⟩ := (finAny_eq_true _).mp hm
    simp only [Bool.or_eq_true, finAll_eq_true] at hj
    refine ⟨j, ?_⟩
    rcases hj with h0 | h1
    · left; intro v hv; have := h0 v; rw [hv] at this; simpa using this
    · right; intro v hv; have := h1 v; rw [hv] at this; simpa using this
  let b0 : Nat := if s 0 then 1 else 0
  let b1 : Nat := if s 1 then 1 else 0
  let b2 : Nat := if s 2 then 1 else 0
  let b3 : Nat := if s 3 then 1 else 0
  let b4 : Nat := if s 4 then 1 else 0
  let b5 : Nat := if s 5 then 1 else 0
  let b6 : Nat := if s 6 then 1 else 0
  have hb0 : b0 ≤ 1 := by dsimp [b0]; cases s 0 <;> decide
  have hb1 : b1 ≤ 1 := by dsimp [b1]; cases s 1 <;> decide
  have hb2 : b2 ≤ 1 := by dsimp [b2]; cases s 2 <;> decide
  have hb3 : b3 ≤ 1 := by dsimp [b3]; cases s 3 <;> decide
  have hb4 : b4 ≤ 1 := by dsimp [b4]; cases s 4 <;> decide
  have hb5 : b5 ≤ 1 := by dsimp [b5]; cases s 5 <;> decide
  have hb6 : b6 ≤ 1 := by dsimp [b6]; cases s 6 <;> decide
  let mask : Nat := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6
  have hlt : mask < 128 := by dsimp [mask]; omega
  have hbit : ∀ v : Fin 7, ((mask / (2 ^ v.val)) % 2 == 1) = s v := by
    intro v
    rcases v with ⟨vv, hvv⟩
    match vv with
    | 0 =>
      have hdiv : (mask / 1) % 2 = b0 := by dsimp [mask]; omega
      change ((mask / 1) % 2 == 1) = s 0; rw [hdiv]; dsimp [b0]; cases s 0 <;> rfl
    | 1 =>
      have hdiv : (mask / 2) % 2 = b1 := by dsimp [mask]; omega
      change ((mask / 2) % 2 == 1) = s 1; rw [hdiv]; dsimp [b1]; cases s 1 <;> rfl
    | 2 =>
      have hdiv : (mask / 4) % 2 = b2 := by dsimp [mask]; omega
      change ((mask / 4) % 2 == 1) = s 2; rw [hdiv]; dsimp [b2]; cases s 2 <;> rfl
    | 3 =>
      have hdiv : (mask / 8) % 2 = b3 := by dsimp [mask]; omega
      change ((mask / 8) % 2 == 1) = s 3; rw [hdiv]; dsimp [b3]; cases s 3 <;> rfl
    | 4 =>
      have hdiv : (mask / 16) % 2 = b4 := by dsimp [mask]; omega
      change ((mask / 16) % 2 == 1) = s 4; rw [hdiv]; dsimp [b4]; cases s 4 <;> rfl
    | 5 =>
      have hdiv : (mask / 32) % 2 = b5 := by dsimp [mask]; omega
      change ((mask / 32) % 2 == 1) = s 5; rw [hdiv]; dsimp [b5]; cases s 5 <;> rfl
    | 6 =>
      have hdiv : (mask / 64) % 2 = b6 := by dsimp [mask]; omega
      change ((mask / 64) % 2 == 1) = s 6; rw [hdiv]; dsimp [b6]; cases s 6 <;> rfl
    | _ + 7 => omega
  obtain ⟨j, hmono⟩ := hcode mask hlt
  rcases hmono with h0 | h1
  · obtain ⟨v, hv, hsv⟩ := (hs j).2
    have := h0 v hv; rw [hbit v, hsv] at this; cases this
  · obtain ⟨v, hv, hsv⟩ := (hs j).1
    have := h1 v hv; rw [hbit v, hsv] at this; cases this

theorem fanoMinusOne_nae_sat : NAESatisfiable fanoMinusOneClauses := by
  let s : Fin 7 → Bool := fun v => decide (v.val = 0 ∨ v.val = 1 ∨ v.val = 3)
  refine ⟨s, ?_⟩
  have h : ∀ j : Fin 6,
      (∃ v : Fin 7, fanoMinusOneClauses j v = true ∧ s v = false) ∧
      (∃ v : Fin 7, fanoMinusOneClauses j v = true ∧ s v = true) := by decide
  exact h

def exactSmallTableCheck : Bool :=
  ((hubPadList 1).length == 15) &&
  ((hubPadList 2).length == 83) &&
  (sumChoose 6 3 == 42) && ((6 * 6 * 6 + 8 * 6 + 6) / 3 == 90) &&
  (sumChoose 10 3 == 176) && ((10 * 10 * 10 + 8 * 10 + 6) / 3 == 362) &&
  (sumChoose 14 3 == 470) && ((14 * 14 * 14 + 8 * 14 + 6) / 3 == 954) &&
  (sumChoose 18 3 == 988) && ((18 * 18 * 18 + 8 * 18 + 6) / 3 == 1994) &&
  (sumChoose 22 3 == 1794) && ((22 * 22 * 22 + 8 * 22 + 6) / 3 == 3610) &&
  (sumChoose 26 3 == 2952) && ((26 * 26 * 26 + 8 * 26 + 6) / 3 == 5930) &&
  (sumChoose 6 4 == 57) && (sumChoose 10 4 == 386) && (sumChoose 18 4 == 4048)

/-- Target 12: Concrete small-parameter non-extendibility and exactness witnesses:
    `CA(12; 3, 6, 2)` strength-3 non-extendible, `Fano` NO vs `Fano - 1 line` YES,
    and exact hub-row & raising arithmetic table (`m = 1, 2` padding sets `15, 83`). -/
theorem small_parameter_nonextendible_and_exact_witnesses :
    Strength3 ca12x6 ∧ ¬ Extends3 ca12x6 ∧
    ¬ NAESatisfiable fanoClauses ∧ NAESatisfiable fanoMinusOneClauses ∧
    exactSmallTableCheck = true :=
  ⟨ca12x6_strength3, ca12x6_not_extends3, fano_not_nae_sat, fanoMinusOne_nae_sat, by decide⟩

end CoveringArrayExtensionCertified

