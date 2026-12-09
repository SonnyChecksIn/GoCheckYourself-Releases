module

public import Erdos128.Core

@[expose] public section

namespace Erdos128

/-!
# Census Core: Radix Trees, Extension Verification, and Inductive Step Lemma

Supports the `1 → 1 → 2 → 3 → 7 → 14 → 38 → 107 → 410` canonical triangle-free graph
classification using balanced binary radix trees (`NatTree`, `MaskTree`, `StepTree`) so
kernel `decide` avoids `List.getD` blowups.
-/

/- ========================================================================= -/
/- 1. Bit-Packed Graph Adjacency (`hostAdj8`) & TriFree Soundness            -/
/- ========================================================================= -/

def hostAdj8 (c : Nat) : Fin 8 → Fin 8 → Bool :=
  fun i j => adjBit c i.val j.val

theorem pairBit_comm (i j : Nat) : pairBit i j = pairBit j i := by
  unfold pairBit
  by_cases hij : i < j
  · have hji : ¬ (j < i) := by omega
    simp [hij, hji]
  · by_cases hji : j < i
    · simp [hij, hji]
    · have heq : i = j := by omega
      subst heq
      simp

theorem adjBit_irrefl (c i : Nat) : adjBit c i i = false := by
  simp [adjBit]

theorem adjBit_symm (c i j : Nat) : adjBit c i j = adjBit c j i := by
  unfold adjBit
  rw [pairBit_comm i j]
  by_cases h : i = j
  · subst h; simp
  · have h1 : (i != j) = true := bne_iff_ne.mpr h
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

theorem hostAdj8_irrefl (c : Nat) : IsIrrefl 8 (hostAdj8 c) :=
  fun i => adjBit_irrefl c i.val

theorem hostAdj8_symm (c : Nat) : IsSymm 8 (hostAdj8 c) :=
  fun i j => adjBit_symm c i.val j.val

def allFin8 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7

theorem allFin8_sound (f : Nat → Bool) (h : allFin8 f = true) :
    ∀ i, i < 8 → f i = true := by
  unfold allFin8 at h
  have h0123456 := (Bool.and_eq_true _ _ |>.mp h)
  have h012345 := (Bool.and_eq_true _ _ |>.mp h0123456.1)
  have h01234 := (Bool.and_eq_true _ _ |>.mp h012345.1)
  have h0123 := (Bool.and_eq_true _ _ |>.mp h01234.1)
  have h012 := (Bool.and_eq_true _ _ |>.mp h0123.1)
  have h01 := (Bool.and_eq_true _ _ |>.mp h012.1)
  have h0 := (Bool.and_eq_true _ _ |>.mp h01.1)
  intro i hi
  match i with
  | 0 => exact h0.1
  | 1 => exact h0.2
  | 2 => exact h01.2
  | 3 => exact h012.2
  | 4 => exact h0123.2
  | 5 => exact h01234.2
  | 6 => exact h012345.2
  | 7 => exact h0123456.2
  | _ + 8 => omega

def triFreeFull8 (c : Nat) : Bool :=
  allFin8 fun i =>
    allFin8 fun j =>
      if adjBit c i j then
        allFin8 fun k => !(adjBit c j k && adjBit c i k)
      else true

theorem triFreeFull8_sound (c : Nat) (h : triFreeFull8 c = true) :
    IsTriFree 8 (hostAdj8 c) := by
  intro i j k hij hjk
  unfold triFreeFull8 at h
  have hi := allFin8_sound _ h i.val i.isLt
  have hj := allFin8_sound _ hi j.val j.isLt
  have hij' : adjBit c i.val j.val = true := hij
  simp only [hij', ↓reduceIte] at hj
  have hk := allFin8_sound _ hj k.val k.isLt
  have hjk' : adjBit c j.val k.val = true := hjk
  simp only [hjk', Bool.true_and, Bool.not_eq_true'] at hk
  exact hk

def allRangeAux : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, len, f => if len == 0 then true else f lo
  | _, _, 0, _ => true
  | _, lo, 1, f => f lo
  | fuel + 1, lo, len, f =>
    let half := len / 2
    allRangeAux fuel lo half f && allRangeAux fuel (lo + half) (len - half) f

theorem allRangeAux_sound :
    ∀ (fuel lo len : Nat) (f : Nat → Bool),
      len ≤ 2 ^ fuel →
      allRangeAux fuel lo len f = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, f, hle, hall, x, hx1, hx2 => by
    have hpow : 2 ^ 0 = 1 := rfl
    rw [hpow] at hle
    have hlen1 : len = 1 := by omega
    subst hlen1
    have hxlo : x = lo := by omega
    subst hxlo
    simpa [allRangeAux] using hall
  | fuel + 1, lo, 0, _, _, _, _, hx1, hx2 => by omega
  | fuel + 1, lo, 1, f, _, hall, x, hx1, hx2 => by
    have hxlo : x = lo := by omega
    subst hxlo
    simpa [allRangeAux] using hall
  | fuel + 1, lo, n + 2, f, hle, hall, x, hx1, hx2 => by
    simp only [allRangeAux] at hall
    have hpair := Bool.and_eq_true _ _ |>.mp hall
    have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ]; omega
    have h1 : (n + 2) / 2 ≤ 2 ^ fuel := by omega
    have h2 : (n + 2) - (n + 2) / 2 ≤ 2 ^ fuel := by omega
    by_cases hx : x < lo + (n + 2) / 2
    · exact allRangeAux_sound fuel lo ((n + 2) / 2) f h1 hpair.1 x hx1 hx
    · have hx' : lo + (n + 2) / 2 ≤ x := by omega
      have hx'' : x < lo + (n + 2) / 2 + ((n + 2) - (n + 2) / 2) := by omega
      exact allRangeAux_sound fuel (lo + (n + 2) / 2) ((n + 2) - (n + 2) / 2) f h2 hpair.2 x hx' hx''

/- ========================================================================= -/
/- 2. Binary Radix Trees (`NatTree`, `MaskTree`, `StepTree`)                 -/
/- ========================================================================= -/

inductive NatTree where
  | empty
  | leaf (val : Nat)
  | node (lo hi : NatTree)
  deriving Repr, DecidableEq

def NatTree.getD (default : Nat) : NatTree → Nat → Nat
  | .empty, _ => default
  | .leaf v, _ => v
  | .node lo hi, idx =>
    if (idx &&& 1) == 0 then lo.getD default (idx >>> 1) else hi.getD default (idx >>> 1)

inductive MaskTree where
  | empty
  | leaf (val : Nat)
  | node (lo hi : MaskTree)
  deriving Repr, DecidableEq

def MaskTree.get? : MaskTree → Nat → Option Nat
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node lo hi, mask =>
    if (mask &&& 1) == 0 then lo.get? (mask >>> 1) else hi.get? (mask >>> 1)

inductive StepTree where
  | empty
  | leaf (masks : MaskTree)
  | node (lo hi : StepTree)
  deriving Repr, DecidableEq

def StepTree.get? : StepTree → Nat → Nat → Option Nat
  | .empty, _, _ => none
  | .leaf m, _, mask => m.get? mask
  | .node lo hi, i, mask =>
    if (i &&& 1) == 0 then lo.get? (i >>> 1) mask else hi.get? (i >>> 1) mask

def allLt (m : Nat) (f : Nat → Bool) : Bool :=
  match m with
  | 0 => true
  | n + 1 => f n && allLt n f

theorem allLt_of_forall : ∀ (m : Nat) (f : Nat → Bool), (∀ x, x < m → f x = true) → allLt m f = true
  | 0, _, _ => rfl
  | n + 1, f, h => by
    simp only [allLt, Bool.and_eq_true]
    exact ⟨h n (by omega), allLt_of_forall n f (fun x hx => h x (by omega))⟩

theorem allLt_sound : ∀ (m : Nat) (f : Nat → Bool), allLt m f = true → ∀ x, x < m → f x = true
  | 0, _, _, _, hx => by omega
  | n + 1, f, h, x, hx => by
    have hp := Bool.and_eq_true _ _ |>.mp h
    by_cases hxn : x = n
    · subst hxn; exact hp.1
    · exact allLt_sound n f hp.2 x (by omega)

def anyLt (m : Nat) (f : Nat → Bool) : Bool :=
  match m with
  | 0 => false
  | n + 1 => f n || anyLt n f

theorem anyLt_sound : ∀ (m : Nat) (f : Nat → Bool), anyLt m f = true → ∃ x, x < m ∧ f x = true
  | 0, _, h => by simp [anyLt] at h
  | n + 1, f, h => by
    simp only [anyLt] at h
    rcases Bool.or_eq_true _ _ |>.mp h with hn | hrest
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨x, hx, hfx⟩ := anyLt_sound n f hrest
      exact ⟨x, by omega, hfx⟩

def StepTree.getRow? : StepTree → Nat → Option MaskTree
  | .empty, _ => none
  | .leaf m, _ => some m
  | .node lo hi, i =>
    if (i &&& 1) == 0 then lo.getRow? (i >>> 1) else hi.getRow? (i >>> 1)

theorem StepTree.getRow?_get? :
    ∀ (st : StepTree) (i mask : Nat) (mt : MaskTree),
      st.getRow? i = some mt → st.get? i mask = mt.get? mask
  | .empty, _, _, _, h => by simp [StepTree.getRow?] at h
  | .leaf m, _, mask, mt, h => by
    simp only [StepTree.getRow?, Option.some.injEq] at h
    subst h; rfl
  | .node lo hi, i, mask, mt, h => by
    simp only [StepTree.getRow?, StepTree.get?] at h ⊢
    split at h <;> rename_i hb <;> simp only [hb, ↓reduceIte]
    · exact StepTree.getRow?_get? lo (i >>> 1) mask mt h
    · exact StepTree.getRow?_get? hi (i >>> 1) mask mt h

def checkAllTriFreeFull (n : Nat) (codes : NatTree) : Bool :=
  (n ≤ 1024) && allRangeAux 10 0 n (fun idx => triFreeFull8 (codes.getD 0 idx))

theorem checkAllTriFreeFull_sound (n : Nat) (codes : NatTree)
    (h : checkAllTriFreeFull n codes = true) :
    ∀ idx, idx < n → IsTriFree 8 (hostAdj8 (codes.getD 0 idx)) := by
  intro idx hlt
  unfold checkAllTriFreeFull at h
  have hp := Bool.and_eq_true _ _ |>.mp h
  have hn : n ≤ 2 ^ 10 := of_decide_eq_true hp.1
  exact triFreeFull8_sound _ (allRangeAux_sound 10 0 n _ hn hp.2 idx (Nat.zero_le idx) (by omega))

/- ========================================================================= -/
/- 3. Extension Predicates & `checkStepRange` Soundness                      -/
/- ========================================================================= -/

def adjExt (k c mask a b : Nat) : Bool :=
  if a == b then false
  else if a == k then mask.testBit b
  else if b == k then mask.testBit a
  else adjBit c a b

theorem adjExt_irrefl (k c mask a : Nat) : adjExt k c mask a a = false := by
  simp [adjExt]

theorem adjExt_symm (k c mask a b : Nat) : adjExt k c mask a b = adjExt k c mask b a := by
  unfold adjExt
  by_cases hab : a = b
  · subst hab; simp
  · have h1 : (a == b) = false := beq_false_of_ne hab
    have h2 : (b == a) = false := beq_false_of_ne (Ne.symm hab)
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
    by_cases hak : a = k
    · subst hak
      have hbk : (b == a) = false := h2
      simp [hbk]
    · by_cases hbk : b = k
      · subst hbk
        have hak' : (a == b) = false := h1
        simp [hak']
      · have hak' : (a == k) = false := beq_false_of_ne hak
        have hbk' : (b == k) = false := beq_false_of_ne hbk
        simp only [hak', hbk', Bool.false_eq_true, ↓reduceIte]
        exact adjBit_symm c a b

def maskIndep (k c mask : Nat) : Bool :=
  allLt k fun v =>
    if mask.testBit v then
      allLt v fun u =>
        if mask.testBit u then !adjBit c u v else true
    else true

def unpackJ (packed : Nat) : Nat := packed &&& 511

def unpackPerm (packed a : Nat) : Nat := ((packed >>> 9) >>> (3 * a)) &&& 7

def checkStepEntry (k nNext : Nat) (nextCodes : NatTree) (c mask packed : Nat) : Bool :=
  let j := unpackJ packed
  let cNext := nextCodes.getD 0 j
  (j < nNext) &&
  (allLt (k + 1) fun a => unpackPerm packed a < k + 1) &&
  (allLt (k + 1) fun a' =>
    allLt a' fun a => !(unpackPerm packed a == unpackPerm packed a')) &&
  (allLt (k + 1) fun b =>
    anyLt (k + 1) fun a => unpackPerm packed a == b) &&
  (allLt (k + 1) fun b =>
    allLt b fun a =>
      adjExt k c mask a b == adjBit cNext (unpackPerm packed a) (unpackPerm packed b))

def checkStepRange (k lo hi nNext : Nat) (curCodes nextCodes : NatTree) (st : StepTree) : Bool :=
  ((hi - lo) ≤ 1024) && ((1 <<< k) ≤ 256) &&
  allRangeAux 10 lo (hi - lo) fun i =>
    let c := curCodes.getD 0 i
    match st.getRow? i with
    | none => false
    | some mt =>
      allRangeAux 8 0 (1 <<< k) fun mask =>
        if maskIndep k c mask then
          match mt.get? mask with
          | none => false
          | some packed => checkStepEntry k nNext nextCodes c mask packed
        else true

theorem checkStepRange_sound (k lo hi nNext : Nat) (curCodes nextCodes : NatTree) (st : StepTree)
    (h : checkStepRange k lo hi nNext curCodes nextCodes st = true) :
    ∀ i, lo ≤ i → i < hi → ∀ mask, mask < 1 <<< k →
      maskIndep k (curCodes.getD 0 i) mask = true →
      ∃ packed, st.get? i mask = some packed ∧
        checkStepEntry k nNext nextCodes (curCodes.getD 0 i) mask packed = true := by
  intro i hlo hhi mask hmask hind
  unfold checkStepRange at h
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h0 := Bool.and_eq_true _ _ |>.mp h1.1
  have hlen : hi - lo ≤ 2 ^ 10 := of_decide_eq_true h0.1
  have hmk : 1 <<< k ≤ 2 ^ 8 := of_decide_eq_true h0.2
  have hi_bound : i < lo + (hi - lo) := by omega
  have hrow := allRangeAux_sound 10 lo (hi - lo) _ hlen h1.2 i hlo hi_bound
  dsimp only at hrow
  cases hgr : st.getRow? i with
  | none => simp [hgr] at hrow
  | some mt =>
    simp only [hgr] at hrow
    have hcell := allRangeAux_sound 8 0 (1 <<< k) _ hmk hrow mask (Nat.zero_le mask) (by omega)
    simp only [hind, ↓reduceIte] at hcell
    cases hget : mt.get? mask with
    | none => simp [hget] at hcell
    | some packed =>
      simp [hget] at hcell
      exact ⟨packed, (StepTree.getRow?_get? st i mask mt hgr).trans hget, hcell⟩

/- ========================================================================= -/
/- 4. Inductive Level Invariant & Polymorphic `stepLevel` Theorem            -/
/- ========================================================================= -/

def LevelIso (k : Nat) (g : Fin 8 → Fin 8 → Bool) (code : Nat) (π : Fin 8 → Fin 8) : Prop :=
  (∀ a : Fin 8, a.val < k → (π a).val < k) ∧
  (∀ a b : Fin 8, a.val < k → b.val < k → (π a = π b ↔ a = b)) ∧
  (∀ b : Fin 8, b.val < k → ∃ a : Fin 8, a.val < k ∧ π a = b) ∧
  (∀ a b : Fin 8, a.val < k → b.val < k → g a b = adjBit code (π a).val (π b).val)

def invUnder (k : Nat) (π : Fin 8 → Fin 8) (u : Nat) : Fin 8 :=
  ((List.finRange 8).find? (fun a => decide (a.val < k) && (π a).val == u)).getD ⟨0, by decide⟩

theorem invUnder_spec {k : Nat} {g : Fin 8 → Fin 8 → Bool} {code : Nat} {π : Fin 8 → Fin 8}
    (hiso : LevelIso k g code π) (u : Nat) (hu : u < k) (hk : k ≤ 8) :
    (invUnder k π u).val < k ∧ (π (invUnder k π u)).val = u := by
  have hu8 : u < 8 := by omega
  obtain ⟨a, hak, hap⟩ := hiso.2.2.1 ⟨u, hu8⟩ hu
  have hpred : (decide (a.val < k) && (π a).val == u) = true := by
    simp [hak, hap]
  have hsome : ∃ x, (List.finRange 8).find? (fun a => decide (a.val < k) && (π a).val == u) = some x := by
    cases hf : (List.finRange 8).find? (fun a => decide (a.val < k) && (π a).val == u) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf a (List.mem_finRange a)
      simp [hpred] at hfalse
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hsome
  have hsat := List.find?_some hx
  have hinv : invUnder k π u = x := by simp [invUnder, hx]
  rw [hinv]
  have h1 : decide (x.val < k) = true := (Bool.and_eq_true _ _ |>.mp hsat).1
  have h2 : ((π x).val == u) = true := (Bool.and_eq_true _ _ |>.mp hsat).2
  exact ⟨of_decide_eq_true h1, by simpa using h2⟩

def buildMaskAux (g : Fin 8 → Fin 8 → Bool) (invπ : Nat → Fin 8) (k : Nat) (hk : k < 8) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let rest := buildMaskAux g invπ k hk m
    if g (invπ m) ⟨k, hk⟩ then rest + 2 ^ m else rest

theorem buildMaskAux_lt (g : Fin 8 → Fin 8 → Bool) (invπ : Nat → Fin 8) (k : Nat) (hk : k < 8) :
    ∀ m, buildMaskAux g invπ k hk m < 2 ^ m
  | 0 => by simp [buildMaskAux]
  | m + 1 => by
    have ih := buildMaskAux_lt g invπ k hk m
    simp only [buildMaskAux]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    split <;> omega

theorem testBit_add_two_pow_lt (a m u : Nat) (_ha : a < 2 ^ m) (hum : u < m) :
    (a + 2 ^ m).testBit u = a.testBit u := by
  have hm_eq : m = u + 1 + (m - u - 1) := by omega
  have hpow : 2 ^ m = 2 ^ u * (2 * 2 ^ (m - u - 1)) := by
    have h1 : 2 ^ m = 2 ^ (u + 1 + (m - u - 1)) := congrArg (2 ^ ·) hm_eq
    rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [hpow]
  have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
  have hdiv : (a + 2 ^ u * (2 * 2 ^ (m - u - 1))) / 2 ^ u = a / 2 ^ u + 2 * 2 ^ (m - u - 1) := by
    exact Nat.add_mul_div_left a (2 * 2 ^ (m - u - 1)) hpos
  rw [hdiv, Nat.add_mul_mod_self_left]

theorem testBit_add_two_pow_eq (a m : Nat) (ha : a < 2 ^ m) :
    (a + 2 ^ m).testBit m = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hdiv : (a + 2 ^ m) / 2 ^ m = 1 := by
    have h1 : (a + 1 * 2 ^ m) / 2 ^ m = a / 2 ^ m + 1 := Nat.add_mul_div_right a 1 hpos
    rw [Nat.one_mul] at h1
    rw [h1, Nat.div_eq_of_lt ha]
  rw [hdiv]
  decide

theorem buildMaskAux_testBit (g : Fin 8 → Fin 8 → Bool) (invπ : Nat → Fin 8) (k : Nat) (hk : k < 8) :
    ∀ m u, u < m → (buildMaskAux g invπ k hk m).testBit u = g (invπ u) ⟨k, hk⟩
  | 0, _, hu => by omega
  | m + 1, u, hu => by
    simp only [buildMaskAux]
    have hlt := buildMaskAux_lt g invπ k hk m
    by_cases hum : u < m
    · have ih := buildMaskAux_testBit g invπ k hk m u hum
      split
      · rw [testBit_add_two_pow_lt _ m u hlt hum, ih]
      · exact ih
    · have hueq : u = m := by omega
      subst hueq
      split
      · rename_i htrue
        rw [testBit_add_two_pow_eq _ u hlt, htrue]
      · rename_i hfalse
        have hfalse' : g (invπ u) ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hfalse
        rw [hfalse']
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
        decide

theorem stepLevel (k : Nat) (hk : k < 8) (nCur nNext : Nat)
    (curCodes nextCodes : NatTree)
    (stepLookup : Nat → Nat → Option Nat)
    (hstep : ∀ i, i < nCur → ∀ mask, mask < 1 <<< k →
      maskIndep k (curCodes.getD 0 i) mask = true →
      ∃ packed, stepLookup i mask = some packed ∧
        checkStepEntry k nNext nextCodes (curCodes.getD 0 i) mask packed = true)
    (g : Fin 8 → Fin 8 → Bool)
    (h_irrefl : IsIrrefl 8 g) (h_symm : IsSymm 8 g) (h_tf : IsTriFree 8 g)
    (i : Nat) (hi : i < nCur) (π : Fin 8 → Fin 8)
    (hiso : LevelIso k g (curCodes.getD 0 i) π) :
    ∃ (j : Nat) (π' : Fin 8 → Fin 8),
      j < nNext ∧ LevelIso (k + 1) g (nextCodes.getD 0 j) π' := by
  let c := curCodes.getD 0 i
  let invπ := invUnder k π
  let mask := buildMaskAux g invπ k hk k
  have hmask_lt : mask < 1 <<< k := by
    have hpow : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    rw [hpow]
    exact buildMaskAux_lt g invπ k hk k
  have hind : maskIndep k c mask = true := by
    unfold maskIndep
    apply allLt_of_forall; intro v hvk
    by_cases hmv : mask.testBit v = true
    · simp only [hmv, ↓reduceIte]
      apply allLt_of_forall; intro u huv
      have huk : u < k := by omega
      by_cases hmu : mask.testBit u = true
      · simp only [hmu, ↓reduceIte, Bool.not_eq_true']
        have hgu : g (invπ u) ⟨k, hk⟩ = true := by
          rw [← buildMaskAux_testBit g invπ k hk k u huk]; exact hmu
        have hgv : g (invπ v) ⟨k, hk⟩ = true := by
          rw [← buildMaskAux_testBit g invπ k hk k v hvk]; exact hmv
        have hnoedge : g (invπ u) (invπ v) = false :=
          neigh_indep_of_triFree h_tf ⟨k, hk⟩ (invπ u) (invπ v)
            (by rw [h_symm]; exact hgu) (by rw [h_symm]; exact hgv)
        have hsu := invUnder_spec hiso u huk (by omega)
        have hsv := invUnder_spec hiso v hvk (by omega)
        have hadj := hiso.2.2.2 (invπ u) (invπ v) hsu.1 hsv.1
        rw [hsu.2, hsv.2, hnoedge] at hadj
        exact hadj.symm
      · have hmuf : mask.testBit u = false := Bool.eq_false_iff.mpr hmu
        simp [hmuf]
    · have hmvf : mask.testBit v = false := Bool.eq_false_iff.mpr hmv
      simp [hmvf]
  obtain ⟨packed, _, hchk⟩ := hstep i hi mask hmask_lt hind
  unfold checkStepEntry at hchk
  have hchk1 := Bool.and_eq_true _ _ |>.mp hchk
  have hchk2 := Bool.and_eq_true _ _ |>.mp hchk1.1
  have hchk3 := Bool.and_eq_true _ _ |>.mp hchk2.1
  have hchk4 := Bool.and_eq_true _ _ |>.mp hchk3.1
  have hj : unpackJ packed < nNext := of_decide_eq_true hchk4.1
  have hrange : ∀ x, x < k + 1 → unpackPerm packed x < k + 1 := fun x hx =>
    of_decide_eq_true (allLt_sound (k + 1) _ hchk4.2 x hx)
  have hinj_lt : ∀ a a', a < a' → a' < k + 1 → unpackPerm packed a ≠ unpackPerm packed a' := by
    intro a a' ha ha' heq
    have h1 := allLt_sound (k + 1) _ hchk3.2 a' ha'
    have h2 := allLt_sound a' _ h1 a ha
    simp [heq] at h2
  have hinj_nat : ∀ x x', x < k + 1 → x' < k + 1 →
      (x == x') = (unpackPerm packed x == unpackPerm packed x') := by
    intro x x' hx hx'
    by_cases hxx : x = x'
    · subst hxx; simp
    · have hne_l : (x == x') = false := beq_false_of_ne hxx
      have hne_p : unpackPerm packed x ≠ unpackPerm packed x' := by
        by_cases hlt : x < x'
        · exact hinj_lt x x' hlt hx'
        · exact Ne.symm (hinj_lt x' x (by omega) hx)
      have hne_r : (unpackPerm packed x == unpackPerm packed x') = false := beq_false_of_ne hne_p
      rw [hne_l, hne_r]
  have hsurj_nat : ∀ y, y < k + 1 → ∃ x, x < k + 1 ∧ unpackPerm packed x = y := by
    intro y hy
    have h1 := allLt_sound (k + 1) _ hchk2.2 y hy
    obtain ⟨x, hx, hxeq⟩ := anyLt_sound (k + 1) _ h1
    exact ⟨x, hx, by simpa using hxeq⟩
  have hadj_lt : ∀ a b, a < b → b < k + 1 →
      adjExt k c mask a b = adjBit (nextCodes.getD 0 (unpackJ packed)) (unpackPerm packed a) (unpackPerm packed b) := by
    intro a b hab hb
    have h1 := allLt_sound (k + 1) _ hchk1.2 b hb
    have h2 := allLt_sound b _ h1 a hab
    exact of_decide_eq_true (by simpa using h2)
  have hadj_nat : ∀ x y, x < k + 1 → y < k + 1 →
      adjExt k c mask x y = adjBit (nextCodes.getD 0 (unpackJ packed)) (unpackPerm packed x) (unpackPerm packed y) := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy; rw [adjExt_irrefl, adjBit_irrefl]
    · by_cases hlt : x < y
      · exact hadj_lt x y hlt hy
      · rw [adjExt_symm k c mask x y, adjBit_symm _ (unpackPerm packed x) (unpackPerm packed y)]
        exact hadj_lt y x (by omega) hx
  let τ : Fin 8 → Fin 8 := fun x =>
    if hx : x.val < k + 1 then ⟨unpackPerm packed x.val, by have := hrange x.val hx; omega⟩
    else x
  let π0 : Fin 8 → Fin 8 := fun a =>
    if a.val < k then π a else a
  let π' : Fin 8 → Fin 8 := fun a => τ (π0 a)
  have hπ0_lt : ∀ a : Fin 8, a.val < k + 1 → (π0 a).val < k + 1 := by
    intro a ha
    by_cases hak : a.val < k
    · simp only [π0, hak, ↓reduceIte]
      have := hiso.1 a hak; omega
    · simp only [π0, hak, ↓reduceIte]; exact ha
  have hπ0_inj : ∀ a b : Fin 8, a.val < k + 1 → b.val < k + 1 → (π0 a = π0 b ↔ a = b) := by
    intro a b ha hb
    constructor
    · intro hpeq
      by_cases hak : a.val < k <;> by_cases hbk : b.val < k
      · simp only [π0, hak, hbk, ↓reduceIte] at hpeq
        exact (hiso.2.1 a b hak hbk).mp hpeq
      · simp only [π0, hak, hbk, ↓reduceIte] at hpeq
        have h1 := hiso.1 a hak
        have h2 : (π a).val = b.val := congrArg Fin.val hpeq
        omega
      · simp only [π0, hak, hbk, ↓reduceIte] at hpeq
        have h1 := hiso.1 b hbk
        have h2 : a.val = (π b).val := congrArg Fin.val hpeq
        omega
      · simp only [π0, hak, hbk, ↓reduceIte] at hpeq
        exact hpeq
    · intro hab; subst hab; rfl
  have hπ0_surj : ∀ y : Fin 8, y.val < k + 1 → ∃ a : Fin 8, a.val < k + 1 ∧ π0 a = y := by
    intro y hy
    by_cases hyk : y.val < k
    · obtain ⟨a, hak, haeq⟩ := hiso.2.2.1 y hyk
      refine ⟨a, by omega, ?_⟩
      simp [π0, hak, haeq]
    · have hy_eq : y.val = k := by omega
      refine ⟨y, hy, ?_⟩
      simp [π0, hyk]
  refine ⟨unpackJ packed, π', hj, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have h0 := hπ0_lt a ha
    simp [π', τ, h0]
    exact hrange (π0 a).val h0
  · intro a b ha hb
    have h0a := hπ0_lt a ha
    have h0b := hπ0_lt b hb
    constructor
    · intro hpeq
      have hval : (τ (π0 a)).val = (τ (π0 b)).val := congrArg Fin.val hpeq
      simp only [τ, h0a, h0b, ↓reduceDIte] at hval
      have heq_b := hinj_nat (π0 a).val (π0 b).val h0a h0b
      have hbeq : (unpackPerm packed (π0 a).val == unpackPerm packed (π0 b).val) = true := by
        simp [hval]
      rw [hbeq] at heq_b
      have h0eq : (π0 a).val = (π0 b).val := by simpa using heq_b.symm
      exact (hπ0_inj a b ha hb).mp (Fin.ext h0eq)
    · intro hab; subst hab; rfl
  · intro b hb
    obtain ⟨x, hxk, hxeq⟩ := hsurj_nat b.val hb
    have hx8 : x < 8 := by omega
    obtain ⟨a, hak, haeq⟩ := hπ0_surj ⟨x, hx8⟩ hxk
    refine ⟨a, hak, ?_⟩
    have h0a := hπ0_lt a hak
    apply Fin.ext
    have hτv : (π' a).val = unpackPerm packed (π0 a).val := by simp [π', τ, h0a]
    rw [hτv, haeq, hxeq]
  · intro a b ha hb
    have h0a := hπ0_lt a ha
    have h0b := hπ0_lt b hb
    have hτa : (π' a).val = unpackPerm packed (π0 a).val := by simp [π', τ, h0a]
    have hτb : (π' b).val = unpackPerm packed (π0 b).val := by simp [π', τ, h0b]
    rw [hτa, hτb, ← hadj_nat (π0 a).val (π0 b).val h0a h0b]
    by_cases hak : a.val < k <;> by_cases hbk : b.val < k
    · have h0ak : (π0 a).val < k := by simp [π0, hak]; exact hiso.1 a hak
      have h0bk : (π0 b).val < k := by simp [π0, hbk]; exact hiso.1 b hbk
      by_cases hab : a = b
      · subst hab; simp [h_irrefl a, adjExt]
      · have hne : π0 a ≠ π0 b := fun h => hab ((hπ0_inj a b ha hb).mp h)
        have hne_val : (π0 a).val ≠ (π0 b).val := fun h => hne (Fin.ext h)
        have hne_b : ((π0 a).val == (π0 b).val) = false := beq_false_of_ne hne_val
        have hne_ak : ((π0 a).val == k) = false := beq_false_of_ne (by omega)
        have hne_bk : ((π0 b).val == k) = false := beq_false_of_ne (by omega)
        simp only [adjExt, hne_b, hne_ak, hne_bk, Bool.false_eq_true, ↓reduceIte]
        simp only [π0, hak, hbk, ↓reduceIte]
        exact hiso.2.2.2 a b hak hbk
    · have hbk_eq : b.val = k := by omega
      have hb_fin : b = ⟨k, hk⟩ := Fin.ext hbk_eq
      subst hb_fin
      have h0ak : (π0 a).val < k := by simp [π0, hak]; exact hiso.1 a hak
      have h0b_eq : (π0 ⟨k, hk⟩).val = k := by simp [π0, hbk]
      have hne_b : ((π0 a).val == (π0 ⟨k, hk⟩).val) = false := beq_false_of_ne (by omega)
      have hne_ak : ((π0 a).val == k) = false := beq_false_of_ne (by omega)
      simp only [adjExt, hne_ak, h0b_eq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have hπ0a_eq : (π0 a).val = (π a).val := by simp [π0, hak]
      rw [hπ0a_eq, buildMaskAux_testBit g invπ k hk k (π a).val (hiso.1 a hak)]
      have hinv_a : invπ (π a).val = a := by
        have hspec := invUnder_spec hiso (π a).val (hiso.1 a hak) (by omega)
        exact (hiso.2.1 (invπ (π a).val) a hspec.1 hak).mp (Fin.ext hspec.2)
      rw [hinv_a]
    · have hak_eq : a.val = k := by omega
      have ha_fin : a = ⟨k, hk⟩ := Fin.ext hak_eq
      subst ha_fin
      have h0bk : (π0 b).val < k := by simp [π0, hbk]; exact hiso.1 b hbk
      have h0a_eq : (π0 ⟨k, hk⟩).val = k := by simp [π0, hak]
      have hne_kb : (k == (π0 b).val) = false := beq_false_of_ne (by omega)
      simp only [adjExt, h0a_eq, hne_kb, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have hπ0b_eq : (π0 b).val = (π b).val := by simp [π0, hbk]
      rw [hπ0b_eq, buildMaskAux_testBit g invπ k hk k (π b).val (hiso.1 b hbk)]
      have hinv_b : invπ (π b).val = b := by
        have hspec := invUnder_spec hiso (π b).val (hiso.1 b hbk) (by omega)
        exact (hiso.2.1 (invπ (π b).val) b hspec.1 hbk).mp (Fin.ext hspec.2)
      rw [hinv_b, h_symm]
    · have hak_eq : a.val = k := by omega
      have hbk_eq : b.val = k := by omega
      have ha_fin : a = ⟨k, hk⟩ := Fin.ext hak_eq
      have hb_fin : b = ⟨k, hk⟩ := Fin.ext hbk_eq
      subst ha_fin; subst hb_fin
      simp [h_irrefl _, adjExt]

end Erdos128

end
