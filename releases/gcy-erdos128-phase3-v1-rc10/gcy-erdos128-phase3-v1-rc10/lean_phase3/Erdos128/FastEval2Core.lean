module

public import Erdos128.FastEval
public import Erdos128.Cert0253

@[expose] public section

namespace Erdos128

/-!
# Fast Algebraic Core (`FastEval2Core`) for Literal `Q_avg` & Coset-Averaged Evaluation
-/

/- ========================================================================= -/
/- 1. Precomputed `8 × 8` Adjacency Matrix (`GMat`)                          -/
/- ========================================================================= -/

structure GRow where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool

def GRow.get (r : GRow) : Nat → Bool
  | 0 => r.b0
  | 1 => r.b1
  | 2 => r.b2
  | 3 => r.b3
  | 4 => r.b4
  | 5 => r.b5
  | 6 => r.b6
  | 7 => r.b7
  | _ => false

structure GMat where
  r0 : GRow
  r1 : GRow
  r2 : GRow
  r3 : GRow
  r4 : GRow
  r5 : GRow
  r6 : GRow
  r7 : GRow

def GMat.get (m : GMat) (u v : Nat) : Bool :=
  match u with
  | 0 => m.r0.get v
  | 1 => m.r1.get v
  | 2 => m.r2.get v
  | 3 => m.r3.get v
  | 4 => m.r4.get v
  | 5 => m.r5.get v
  | 6 => m.r6.get v
  | 7 => m.r7.get v
  | _ => false

def mkGMat (code : Nat) : GMat :=
  let mkR (u : Nat) : GRow :=
    { b0 := adjBit code u 0, b1 := adjBit code u 1, b2 := adjBit code u 2, b3 := adjBit code u 3,
      b4 := adjBit code u 4, b5 := adjBit code u 5, b6 := adjBit code u 6, b7 := adjBit code u 7 }
  { r0 := mkR 0, r1 := mkR 1, r2 := mkR 2, r3 := mkR 3, r4 := mkR 4, r5 := mkR 5, r6 := mkR 6, r7 := mkR 7 }

theorem GRow_mk_get (code u v : Nat) (hv : v < 8) :
    ({ b0 := adjBit code u 0, b1 := adjBit code u 1, b2 := adjBit code u 2, b3 := adjBit code u 3,
       b4 := adjBit code u 4, b5 := adjBit code u 5, b6 := adjBit code u 6, b7 := adjBit code u 7 } : GRow).get v =
      adjBit code u v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v <;> first | rfl | omega

theorem mkGMat_get (code u v : Nat) (hu : u < 8) (hv : v < 8) :
    (mkGMat code).get u v = adjBit code u v := by
  unfold mkGMat GMat.get
  rcases u with _ | _ | _ | _ | _ | _ | _ | _ | u
  · exact GRow_mk_get code 0 v hv
  · exact GRow_mk_get code 1 v hv
  · exact GRow_mk_get code 2 v hv
  · exact GRow_mk_get code 3 v hv
  · exact GRow_mk_get code 4 v hv
  · exact GRow_mk_get code 5 v hv
  · exact GRow_mk_get code 6 v hv
  · exact GRow_mk_get code 7 v hv
  · omega

/- ========================================================================= -/
/- 2. `qGetSym`, `QMat` Well-Formedness, & Finite Exhaustive Checkers        -/
/- ========================================================================= -/

def qGetSym (q : QMat) (fy fz : Nat) : Int :=
  if fy ≤ fz then QMat.getRaw q fy fz else QMat.getRaw q fz fy

theorem qGetSym_symm (q : QMat) (fy fz : Nat) : qGetSym q fy fz = qGetSym q fz fy := by
  unfold qGetSym
  by_cases h1 : fy ≤ fz <;> by_cases h2 : fz ≤ fy
  · have heq : fy = fz := by omega
    subst heq; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

def isWFIntTrie : Nat → TrieMap Int → Bool
  | 0, .empty => true
  | _ + 1, .empty => true
  | 0, .leaf _ => true
  | _ + 1, .leaf _ => false
  | 0, .node _ _ => false
  | d + 1, .node lo hi => isWFIntTrie d lo && isWFIntTrie d hi

theorem isWFIntTrie_sound : ∀ (d : Nat) (t : TrieMap Int),
    isWFIntTrie d t = true → WellFormedIntTrie d t
  | 0, .empty, _ => trivial
  | _ + 1, .empty, _ => trivial
  | 0, .leaf _, _ => trivial
  | _ + 1, .leaf _, h => by simp [isWFIntTrie] at h
  | 0, .node _ _, h => by simp [isWFIntTrie] at h
  | d + 1, .node lo hi, h => by
    simp only [isWFIntTrie, Bool.and_eq_true] at h
    exact ⟨isWFIntTrie_sound d lo h.1, isWFIntTrie_sound d hi h.2⟩

def isWFQMat (dfz : Nat) : Nat → QMat → Bool
  | 0, .empty => true
  | _ + 1, .empty => true
  | 0, .leaf t => isWFIntTrie dfz t
  | _ + 1, .leaf _ => false
  | 0, .node _ _ => false
  | d + 1, .node lo hi => isWFQMat dfz d lo && isWFQMat dfz d hi

theorem isWFQMat_sound (dfz : Nat) : ∀ (d : Nat) (q : QMat),
    isWFQMat dfz d q = true → WellFormedQMat dfz d q
  | 0, .empty, _ => trivial
  | _ + 1, .empty, _ => trivial
  | 0, .leaf t, h => isWFIntTrie_sound dfz t h
  | _ + 1, .leaf _, h => by simp [isWFQMat] at h
  | 0, .node _ _, h => by simp [isWFQMat] at h
  | d + 1, .node lo hi, h => by
    simp only [isWFQMat, Bool.and_eq_true] at h
    exact ⟨isWFQMat_sound dfz d lo h.1, isWFQMat_sound dfz d hi h.2⟩

def allNatLt (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | n' + 1 => allNatLt n' f && f n'

theorem allNatLt_sound (n : Nat) (f : Nat → Bool) (h : allNatLt n f = true) :
    ∀ i : Nat, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n' ih =>
    intro i hi
    simp only [allNatLt, Bool.and_eq_true] at h
    by_cases he : i = n'
    · subst he; exact h.2
    · exact ih h.1 i (by omega)

def allPairLt (n : Nat) (f : Nat → Nat → Bool) : Bool :=
  allNatLt n (fun fy => allNatLt n (fun fz => f fy fz))

theorem allPairLt_sound (n : Nat) (f : Nat → Nat → Bool) (h : allPairLt n f = true) :
    ∀ fy fz : Nat, fy < n → fz < n → f fy fz = true := by
  intro fy fz hfy hfz
  exact allNatLt_sound n _ (allNatLt_sound n _ h fy hfy) fz hfz

def allUpperRem (fy fz : Nat) : Nat → (Nat → Nat → Bool) → Bool
  | 0, _ => true
  | rem + 1, f => f fy fz && allUpperRem fy (fz + 1) rem f

theorem allUpperRem_sound (fy : Nat) (f : Nat → Nat → Bool) :
    ∀ (rem fz : Nat), allUpperRem fy fz rem f = true →
      ∀ z : Nat, fz ≤ z → z < fz + rem → f fy z = true
  | 0, fz, _, z, hz1, hz2 => by omega
  | rem + 1, fz, ha, z, hz1, hz2 => by
    simp only [allUpperRem, Bool.and_eq_true] at ha
    by_cases heq : z = fz
    · subst heq; exact ha.1
    · exact allUpperRem_sound fy f rem (fz + 1) ha.2 z (by omega) (by omega)

def allUpperLt (n : Nat) (f : Nat → Nat → Bool) : Bool :=
  allNatLt n (fun fy => allUpperRem fy fy (n - fy) f)

theorem allUpperLt_sound (n : Nat) (f : Nat → Nat → Bool) (h : allUpperLt n f = true) :
    ∀ fy fz : Nat, fy < n → fz < n → fy ≤ fz → f fy fz = true := by
  intro fy fz hfy hfz hle
  have h1 := allUpperRem_sound fy f (n - fy) fy (allNatLt_sound n _ h fy hfy) fz hle (by omega)
  exact h1

/- ========================================================================= -/
/- 3. Literal `QMat` Verification Against Upper-Triangular Row Slices        -/
/- ========================================================================= -/

def checkRowEqQMat (fy fz : Nat) (q : QMat) : List Int → Bool
  | [] => true
  | v :: vs => (QMat.getRaw q fy fz == v) && checkRowEqQMat fy (fz + 1) q vs

theorem checkRowEqQMat_sound (fy : Nat) (q : QMat) :
    ∀ (fz0 : Nat) (row : List Int),
      checkRowEqQMat fy fz0 q row = true →
      ∀ dc : Nat, dc < row.length →
        QMat.getRaw q fy (fz0 + dc) = nthDef 0 row dc
  | _, [], _, dc, hdc => by simp at hdc
  | fz0, v :: vs, h, 0, _ => by
    simp only [checkRowEqQMat, Bool.and_eq_true, beq_iff_eq] at h
    simpa [nthDef] using h.1
  | fz0, v :: vs, h, dc + 1, hdc => by
    simp only [checkRowEqQMat, Bool.and_eq_true] at h
    simp only [List.length_cons] at hdc
    rw [show fz0 + (dc + 1) = (fz0 + 1) + dc by omega]
    exact checkRowEqQMat_sound fy q (fz0 + 1) vs h.2 dc (by omega)

def checkRowsEqQMat (fy : Nat) (q : QMat) : List (List Int) → Bool
  | [] => true
  | r :: rs => checkRowEqQMat fy fy q r && checkRowsEqQMat (fy + 1) q rs

theorem checkRowsEqQMat_sound (q : QMat) :
    ∀ (fy0 : Nat) (rows : List (List Int)),
      checkRowsEqQMat fy0 q rows = true →
      ∀ dr dc : Nat, dr < rows.length → dc < (nthDef [] rows dr).length →
        QMat.getRaw q (fy0 + dr) (fy0 + dr + dc) = nthDef 0 (nthDef [] rows dr) dc
  | _, [], _, dr, _, hdr, _ => by simp at hdr
  | fy0, r :: rs, h, 0, dc, _, hdc => by
    simp only [checkRowsEqQMat, Bool.and_eq_true] at h
    exact checkRowEqQMat_sound fy0 q fy0 r h.1 dc hdc
  | fy0, r :: rs, h, dr + 1, dc, hdr, hdc => by
    simp only [checkRowsEqQMat, Bool.and_eq_true] at h
    simp only [List.length_cons] at hdr
    rw [show fy0 + (dr + 1) = (fy0 + 1) + dr by omega]
    exact checkRowsEqQMat_sound q (fy0 + 1) rs h.2 dr dc (by omega) hdc

def checkRowsShape (nf : Nat) : List (List Int) → Nat → Bool
  | [], fy => fy == nf
  | r :: rs, fy => (fy < nf) && (r.length == nf - fy) && checkRowsShape nf rs (fy + 1)

theorem checkRowsShape_sound (nf : Nat) :
    ∀ (fy0 : Nat) (rows : List (List Int)),
      checkRowsShape nf rows fy0 = true → fy0 ≤ nf →
      fy0 + rows.length = nf ∧
      (∀ dr : Nat, dr < rows.length → (nthDef [] rows dr).length = nf - (fy0 + dr)) := by
  intro fy0 rows
  induction rows generalizing fy0 with
  | nil =>
    intro h _
    simp only [checkRowsShape, beq_iff_eq] at h
    exact ⟨by simp [h], fun _ hdr => by simp at hdr⟩
  | cons r rs ih =>
    intro h _
    simp only [checkRowsShape, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hrec := ih (fy0 + 1) h.2 (by omega)
    constructor
    · simp [List.length_cons]; omega
    · intro dr hdr
      cases dr with
      | zero => simpa [nthDef] using h.1.2
      | succ dr' =>
        simp only [List.length_cons] at hdr
        rw [show fy0 + (dr' + 1) = (fy0 + 1) + dr' by omega]
        exact hrec.2 dr' (by omega)

theorem qLit_eq_ofUpperRows (nf : Nat) (hnf : nf ≤ 256) (rows : List (List Int))
    (qLit : QMat)
    (hshape : checkRowsShape nf rows 0 = true)
    (heq : checkRowsEqQMat 0 qLit rows = true) :
    ∀ fy fz : Nat, fy < nf → fz < nf → fy ≤ fz →
      QMat.getRaw qLit fy fz = QMat.getRaw (QMat.ofUpperRows rows) fy fz := by
  have hsh := checkRowsShape_sound nf 0 rows hshape (Nat.zero_le nf)
  have hlen : rows.length = nf := by omega
  have hrow_len : ∀ fy, fy < rows.length → fy + (nthDef [] rows fy).length ≤ 256 := by
    intro fy hfy
    have h1 := hsh.2 fy hfy
    omega
  intro fy fz hfy hfz hle
  have hfy' : fy < rows.length := by omega
  have hfz' : fz - fy < (nthDef [] rows fy).length := by
    have h1 := hsh.2 fy hfy'
    omega
  have h1 := checkRowsEqQMat_sound qLit 0 rows heq fy (fz - fy) hfy' hfz'
  simp only [Nat.zero_add] at h1
  rw [show fy + (fz - fy) = fz by omega] at h1
  have h2 := QMat.ofUpperRows_getRaw rows (by omega) hrow_len fy fz hfy' hle hfz'
  rw [h1, h2]

theorem qLit_getSym_eq_ofUpperRows (nf : Nat) (hnf : nf ≤ 256) (rows : List (List Int))
    (qLit : QMat)
    (hshape : checkRowsShape nf rows 0 = true)
    (heq : checkRowsEqQMat 0 qLit rows = true) :
    ∀ fy fz : Nat, fy < nf → fz < nf →
      qGetSym qLit fy fz = qGetSym (QMat.ofUpperRows rows) fy fz := by
  have hraw := qLit_eq_ofUpperRows nf hnf rows qLit hshape heq
  intro fy fz hfy hfz
  unfold qGetSym
  by_cases hle : fy ≤ fz
  · simp only [hle, ↓reduceIte]
    exact hraw fy fz hfy hfz hle
  · simp only [hle, ↓reduceIte]
    exact hraw fz fy hfz hfy (by omega)

/- ========================================================================= -/
/- 4. `List.Perm`, Permutation Sum Helpers, and `QAvg` Coset Step Checkers    -/
/- ========================================================================= -/

theorem sumList_eq_of_perm {α : Type} :
    ∀ {xs ys : List α}, xs.Perm ys → ∀ (f : α → Int), sumList xs f = sumList ys f
  | _, _, .nil, _ => rfl
  | _, _, .cons x h, f => by
    simp only [sumList, sumList_eq_of_perm h f]
  | _, _, .swap x y l, f => by
    simp only [sumList]; omega
  | _, _, .trans h1 h2, f =>
    (sumList_eq_of_perm h1 f).trans (sumList_eq_of_perm h2 f)

theorem perm_of_nodup_subset_len {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs ys : List α), xs.Nodup → ys.Nodup → xs.length = ys.length →
      (∀ x ∈ xs, x ∈ ys) → xs.Perm ys
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | x :: xs, ys, hnodx, hnody, hlen, hsub => by
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnodx).1
    have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnodx).2
    have hxy : x ∈ ys := hsub x (by simp)
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hzx : z ≠ x := fun heq => hx_not (heq ▸ hz)
      exact List.mem_erase_of_ne hzx |>.mpr (hsub z (by simp [hz]))
    have hperm_ys : (x :: ys.erase x).Perm ys := (List.perm_cons_erase hxy).symm
    have hy_erase_nod : (ys.erase x).Nodup := hnody.erase x
    have hlen_er : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hxy
    have hlen' : xs.length = (ys.erase x).length := by
      simp only [List.length_cons] at hlen
      omega
    have hrec := perm_of_nodup_subset_len xs (ys.erase x) hxs_nod hy_erase_nod hlen' hsub'
    exact (hrec.cons x).trans hperm_ys

def act6 (p : List Nat) (m : Nat) : Nat :=
  (if ((m >>> nthDef 0 p 0) &&& 1) == 1 then 1 else 0) +
  (if ((m >>> nthDef 0 p 1) &&& 1) == 1 then 2 else 0) +
  (if ((m >>> nthDef 0 p 2) &&& 1) == 1 then 4 else 0) +
  (if ((m >>> nthDef 0 p 3) &&& 1) == 1 then 8 else 0) +
  (if ((m >>> nthDef 0 p 4) &&& 1) == 1 then 16 else 0) +
  (if ((m >>> nthDef 0 p 5) &&& 1) == 1 then 32 else 0)

theorem act6_lt_64 (p : List Nat) (m : Nat) : act6 p m < 64 := by
  unfold act6
  split <;> split <;> split <;> split <;> split <;> split <;> omega

def perm6Comp (p q : List Nat) : List Nat :=
  [nthDef 0 p (nthDef 0 q 0), nthDef 0 p (nthDef 0 q 1), nthDef 0 p (nthDef 0 q 2),
   nthDef 0 p (nthDef 0 q 3), nthDef 0 p (nthDef 0 q 4), nthDef 0 p (nthDef 0 q 5)]

private theorem act6_bit_eq (p : List Nat) (m s : Nat) (hs : s < 6) :
    ((act6 p m >>> s) &&& 1 == 1) = ((m >>> nthDef 0 p s) &&& 1 == 1) := by
  unfold act6
  have : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      let n := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
               (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
      ((n >>> s) &&& 1 == 1) =
        match s with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false := by
    intro b0 b1 b2 b3 b4 b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
      (rcases s with _ | _ | _ | _ | _ | _ | s <;> first | rfl | omega)
  rw [this]
  rcases s with _ | _ | _ | _ | _ | _ | s <;> first | rfl | omega

theorem act6_comp (p q : List Nat) (hq : ∀ s < 6, nthDef 0 q s < 6) (m : Nat) :
    act6 (perm6Comp p q) m = act6 q (act6 p m) := by
  have h0 := act6_bit_eq p m (nthDef 0 q 0) (hq 0 (by decide))
  have h1 := act6_bit_eq p m (nthDef 0 q 1) (hq 1 (by decide))
  have h2 := act6_bit_eq p m (nthDef 0 q 2) (hq 2 (by decide))
  have h3 := act6_bit_eq p m (nthDef 0 q 3) (hq 3 (by decide))
  have h4 := act6_bit_eq p m (nthDef 0 q 4) (hq 4 (by decide))
  have h5 := act6_bit_eq p m (nthDef 0 q 5) (hq 5 (by decide))
  change (if ((m >>> nthDef 0 p (nthDef 0 q 0)) &&& 1) == 1 then 1 else 0) +
         (if ((m >>> nthDef 0 p (nthDef 0 q 1)) &&& 1) == 1 then 2 else 0) +
         (if ((m >>> nthDef 0 p (nthDef 0 q 2)) &&& 1) == 1 then 4 else 0) +
         (if ((m >>> nthDef 0 p (nthDef 0 q 3)) &&& 1) == 1 then 8 else 0) +
         (if ((m >>> nthDef 0 p (nthDef 0 q 4)) &&& 1) == 1 then 16 else 0) +
         (if ((m >>> nthDef 0 p (nthDef 0 q 5)) &&& 1) == 1 then 32 else 0) =
         (if ((act6 p m >>> nthDef 0 q 0) &&& 1) == 1 then 1 else 0) +
         (if ((act6 p m >>> nthDef 0 q 1) &&& 1) == 1 then 2 else 0) +
         (if ((act6 p m >>> nthDef 0 q 2) &&& 1) == 1 then 4 else 0) +
         (if ((act6 p m >>> nthDef 0 q 3) &&& 1) == 1 then 8 else 0) +
         (if ((act6 p m >>> nthDef 0 q 4) &&& 1) == 1 then 16 else 0) +
         (if ((act6 p m >>> nthDef 0 q 5) &&& 1) == 1 then 32 else 0)
  rw [h0, h1, h2, h3, h4, h5]

def perm2Code1 (c : Nat) : Nat :=
  (c &&& 1) * 2 + ((c >>> 1) &&& 1)

def perm2Code2 (c : Nat) : Nat :=
  (c &&& 1) * 2 + ((c >>> 1) &&& 1) +
  ((c >>> 2) &&& 1) * 8 + ((c >>> 3) &&& 1) * 4 + (c &&& 16)

def perm2Code3 (c : Nat) : Nat :=
  (c &&& 1) * 2 + ((c >>> 1) &&& 1) +
  ((c >>> 2) &&& 1) * 8 + ((c >>> 3) &&& 1) * 4 + (c &&& 16) +
  ((c >>> 5) &&& 1) * 64 + ((c >>> 6) &&& 1) * 32 + (c &&& 384)

def checkQFullEq (nf : Nat) (qNew qOld : QMat) : Bool :=
  allPairLt nf (fun fy fz => QMat.getRaw qNew fy fz == qGetSym qOld fy fz)

theorem checkQFullEq_sound (nf : Nat) (qNew qOld : QMat)
    (h : checkQFullEq nf qNew qOld = true) :
    ∀ fy fz : Nat, fy < nf → fz < nf → QMat.getRaw qNew fy fz = qGetSym qOld fy fz := by
  intro fy fz hfy hfz
  exact beq_iff_eq.mp (allPairLt_sound nf _ h fy fz hfy hfz)

def checkQFullPairAvg (nf : Nat) (qNew qA qB : QMat) (sig : List Nat) : Bool :=
  allPairLt nf (fun fy fz =>
    QMat.getRaw qNew fy fz == qGetSym qA fy fz + qGetSym qB (nthDef 0 sig fy) (nthDef 0 sig fz))

theorem checkQFullPairAvg_sound (nf : Nat) (qNew qA qB : QMat) (sig : List Nat)
    (h : checkQFullPairAvg nf qNew qA qB sig = true) :
    ∀ fy fz : Nat, fy < nf → fz < nf →
      QMat.getRaw qNew fy fz = qGetSym qA fy fz + qGetSym qB (nthDef 0 sig fy) (nthDef 0 sig fz) := by
  intro fy fz hfy hfz
  exact beq_iff_eq.mp (allPairLt_sound nf _ h fy fz hfy hfz)

def checkQUpperPairAvg (nf : Nat) (qNew qOld : QMat) (sig : List Nat) : Bool :=
  allUpperLt nf (fun fy fz =>
    QMat.getRaw qNew fy fz == qGetSym qOld fy fz + qGetSym qOld (nthDef 0 sig fy) (nthDef 0 sig fz))

theorem checkQUpperPairAvg_sound (nf : Nat) (qNew qOld : QMat) (sig : List Nat)
    (h : checkQUpperPairAvg nf qNew qOld sig = true) :
    ∀ fy fz : Nat, fy < nf → fz < nf →
      qGetSym qNew fy fz = qGetSym qOld fy fz + qGetSym qOld (nthDef 0 sig fy) (nthDef 0 sig fz) := by
  intro fy fz hfy hfz
  change (if fy ≤ fz then QMat.getRaw qNew fy fz else QMat.getRaw qNew fz fy) = _
  by_cases hle : fy ≤ fz
  · simp only [hle, ↓reduceIte]
    exact beq_iff_eq.mp (allUpperLt_sound nf _ h fy fz hfy hfz hle)
  · simp only [hle, ↓reduceIte]
    have h1 := beq_iff_eq.mp (allUpperLt_sound nf _ h fz fy hfz hfy (by omega))
    rw [h1, qGetSym_symm qOld fz fy, qGetSym_symm qOld (nthDef 0 sig fz) (nthDef 0 sig fy)]

def checkQ4Step (nf : Nat) (qNew qOld : QMat) (sigs : List (List Nat)) : Bool :=
  allUpperLt nf (fun fy fz =>
    QMat.getRaw qNew fy fz == sumList sigs (fun sig => qGetSym qOld (nthDef 0 sig fy) (nthDef 0 sig fz)))

theorem checkQ4Step_sound (nf : Nat) (qNew qOld : QMat) (sigs : List (List Nat))
    (h : checkQ4Step nf qNew qOld sigs = true) :
    ∀ fy fz : Nat, fy < nf → fz < nf →
      qGetSym qNew fy fz = sumList sigs (fun sig => qGetSym qOld (nthDef 0 sig fy) (nthDef 0 sig fz)) := by
  intro fy fz hfy hfz
  change (if fy ≤ fz then QMat.getRaw qNew fy fz else QMat.getRaw qNew fz fy) = _
  by_cases hle : fy ≤ fz
  · simp only [hle, ↓reduceIte]
    exact beq_iff_eq.mp (allUpperLt_sound nf _ h fy fz hfy hfz hle)
  · simp only [hle, ↓reduceIte]
    have h1 := beq_iff_eq.mp (allUpperLt_sound nf _ h fz fy hfz hfy (by omega))
    rw [h1]
    apply sumList_congr
    intro sig _
    exact qGetSym_symm qOld (nthDef 0 sig fz) (nthDef 0 sig fy)

def checkQ6Base (qNew qOld : QMat) (fam : NatTree) (auts : List (List Nat)) : Bool :=
  allUpperLt 64 (fun mu mv =>
    QMat.getRaw qNew mu mv ==
      sumList auts (fun α => qGetSym qOld (fam.getD 0 (act6 α mu)) (fam.getD 0 (act6 α mv))))

theorem checkQ6Base_sound (qNew qOld : QMat) (fam : NatTree) (auts : List (List Nat))
    (h : checkQ6Base qNew qOld fam auts = true) :
    ∀ mu mv : Nat, mu < 64 → mv < 64 →
      qGetSym qNew mu mv =
        sumList auts (fun α => qGetSym qOld (fam.getD 0 (act6 α mu)) (fam.getD 0 (act6 α mv))) := by
  intro mu mv hmu hmv
  change (if mu ≤ mv then QMat.getRaw qNew mu mv else QMat.getRaw qNew mv mu) = _
  by_cases hle : mu ≤ mv
  · simp only [hle, ↓reduceIte]
    exact beq_iff_eq.mp (allUpperLt_sound 64 _ h mu mv hmu hmv hle)
  · simp only [hle, ↓reduceIte]
    have h1 := beq_iff_eq.mp (allUpperLt_sound 64 _ h mv mu hmv hmu (by omega))
    rw [h1]
    apply sumList_congr
    intro α _
    exact qGetSym_symm qOld _ _

def checkQ6Step (qNew qPrev : QMat) (step : List (List Nat)) : Bool :=
  allUpperLt 64 (fun mu mv =>
    QMat.getRaw qNew mu mv == sumList step (fun α => qGetSym qPrev (act6 α mu) (act6 α mv)))

theorem checkQ6Step_sound (qNew qPrev : QMat) (step : List (List Nat))
    (h : checkQ6Step qNew qPrev step = true) :
    ∀ mu mv : Nat, mu < 64 → mv < 64 →
      qGetSym qNew mu mv = sumList step (fun α => qGetSym qPrev (act6 α mu) (act6 α mv)) := by
  intro mu mv hmu hmv
  change (if mu ≤ mv then QMat.getRaw qNew mu mv else QMat.getRaw qNew mv mu) = _
  by_cases hle : mu ≤ mv
  · simp only [hle, ↓reduceIte]
    exact beq_iff_eq.mp (allUpperLt_sound 64 _ h mu mv hmu hmv hle)
  · simp only [hle, ↓reduceIte]
    have h1 := beq_iff_eq.mp (allUpperLt_sound 64 _ h mv mu hmv hmu (by omega))
    rw [h1]
    apply sumList_congr
    intro α _
    exact qGetSym_symm qPrev (act6 α mv) (act6 α mu)

theorem sumList_concatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Int) :
    sumList (xs.flatMap f) g = sumList xs (fun a => sumList (f a) g) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.flatMap_cons, sumList_append, sumList]
    rw [ih]

theorem checkQ6_factor_step {auts1 step1 step2 : List (List Nat)}
    {q1 q2 : QMat} {f : Nat → Nat → Int}
    (hq1 : ∀ mu mv : Nat, mu < 64 → mv < 64 →
      qGetSym q1 mu mv = sumList step1 (fun α => f (act6 α mu) (act6 α mv)))
    (hq2 : ∀ mu mv : Nat, mu < 64 → mv < 64 →
      qGetSym q2 mu mv = sumList step2 (fun β => qGetSym q1 (act6 β mu) (act6 β mv)))
    (hsub : ∀ α ∈ step1, ∀ s < 6, nthDef 0 α s < 6)
    (hperm : (step2.flatMap (fun β => step1.map (fun α => perm6Comp β α))).Perm auts1) :
    ∀ mu mv : Nat, mu < 64 → mv < 64 →
      qGetSym q2 mu mv = sumList auts1 (fun γ => f (act6 γ mu) (act6 γ mv)) := by
  intro mu mv hmu hmv
  rw [hq2 mu mv hmu hmv, ← sumList_eq_of_perm hperm, sumList_concatMap]
  apply sumList_congr
  intro β _
  rw [hq1 (act6 β mu) (act6 β mv) (act6_lt_64 β mu) (act6_lt_64 β mv)]
  clear q1 q2 hq1 hq2 hperm
  induction step1 with
  | nil => simp [sumList]
  | cons α αs ih =>
    simp only [List.map_cons, sumList]
    rw [act6_comp β α (hsub α (by simp)) mu, act6_comp β α (hsub α (by simp)) mv]
    have ih' := ih (fun x hx => hsub x (by simp [hx]))
    rw [ih']

/- ========================================================================= -/
/- 5. Degree Pruning, `matchFirstRootRev`, & `Aut(tc)` Orbit Averaging       -/
/- ========================================================================= -/

def packDegs : List Nat → Nat
  | [] => 0
  | d :: ds => d + 8 * packDegs ds

def subDegsNat (g : Nat → Nat → Bool) (s : List Nat) : List (Nat × Nat) :=
  s.map fun u => (u, s.foldl (fun acc v => if g u v then acc + 1 else acc) 0)

def revMatchOk (g : Nat → Nat → Bool) (v : Nat) (reqMask : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | r :: rs, bit => (g r v == (((reqMask >>> bit) &&& 1) == 1)) && revMatchOk g v reqMask rs (bit - 1)

def matchFirstGo (g : Nat → Nat → Bool) (td reqMask : Nat)
    (remDegs : List (Nat × Nat)) (revRoots : List Nat) (j : Nat)
    (recFn : List (Nat × Nat) → List Nat → Nat → Option (List Nat)) :
    List (Nat × Nat) → Option (List Nat)
  | [] => none
  | (v, dv) :: vs =>
    if dv == td then
      if revMatchOk g v reqMask revRoots (j - 1) then
        match recFn (remDegs.filter (fun p => p.1 != v)) (v :: revRoots) (j + 1) with
        | some ans => some ans
        | none => matchFirstGo g td reqMask remDegs revRoots j recFn vs
      else matchFirstGo g td reqMask remDegs revRoots j recFn vs
    else matchFirstGo g td reqMask remDegs revRoots j recFn vs

def matchFirstRootRev (g : Nat → Nat → Bool) :
    List (Nat × Nat) → List (Nat × Nat) → List Nat → Nat → Option (List Nat)
  | [], _, revRoots, _ => some revRoots
  | (td, reqMask) :: rest, remDegs, revRoots, j =>
    matchFirstGo g td reqMask remDegs revRoots j (matchFirstRootRev g rest) remDegs

def extMask4Rev (g : Nat → Nat → Bool) (revRoots : List Nat) (u : Nat) : Nat :=
  match revRoots with
  | [r3, r2, r1, r0] =>
    (if g r0 u then 1 else 0) + (if g r1 u then 2 else 0) +
    (if g r2 u then 4 else 0) + (if g r3 u then 8 else 0)
  | _ => 0

def extMask6Rev (g : Nat → Nat → Bool) (revRoots : List Nat) (u : Nat) : Nat :=
  match revRoots with
  | [r5, r4, r3, r2, r1, r0] =>
    (if g r0 u then 1 else 0) + (if g r1 u then 2 else 0) +
    (if g r2 u then 4 else 0) + (if g r3 u then 8 else 0) +
    (if g r4 u then 16 else 0) + (if g r5 u then 32 else 0)
  | _ => 0

/- ========================================================================= -/
/- 6. Unrolled `codeExt*`, `sigKey*`, and `gap*` Functions                   -/
/- ========================================================================= -/

def codeExt1 (g : Nat → Nat → Bool) (r0 r1 y0 : Nat) : Nat :=
  (if g r0 y0 then 1 else 0) + (if g r1 y0 then 2 else 0)

def codeExt2 (g : Nat → Nat → Bool) (r0 r1 y0 y1 : Nat) : Nat :=
  (if g r0 y0 then 1 else 0) + (if g r1 y0 then 2 else 0) +
  (if g r0 y1 then 4 else 0) + (if g r1 y1 then 8 else 0) + (if g y0 y1 then 16 else 0)

def codeExt3 (g : Nat → Nat → Bool) (r0 r1 y0 y1 y2 : Nat) : Nat :=
  (if g r0 y0 then 1 else 0) + (if g r1 y0 then 2 else 0) +
  (if g r0 y1 then 4 else 0) + (if g r1 y1 then 8 else 0) + (if g y0 y1 then 16 else 0) +
  (if g r0 y2 then 32 else 0) + (if g r1 y2 then 64 else 0) + (if g y0 y2 then 128 else 0) + (if g y1 y2 then 256 else 0)

def codeK1Ext3 (g : Nat → Nat → Bool) (r0 y0 y1 y2 : Nat) : Nat :=
  (if g r0 y0 then 1 else 0) + (if g r0 y1 then 2 else 0) + (if g y0 y1 then 4 else 0) +
  (if g r0 y2 then 8 else 0) + (if g y0 y2 then 16 else 0) + (if g y1 y2 then 32 else 0)

def boolInt (b : Bool) : Int := if b then 1 else 0
def boolNat (b : Bool) : Nat := if b then 1 else 0

def sigKey1_7 (g : Nat → Nat → Bool) (r0 v1 v2 v3 v4 v5 v6 : Nat) : Nat :=
  let rm1 := boolNat (g v1 r0); let rm2 := boolNat (g v2 r0); let rm3 := boolNat (g v3 r0)
  let rm4 := boolNat (g v4 r0); let rm5 := boolNat (g v5 r0); let rm6 := boolNat (g v6 r0)
  let e12 := g v1 v2; let e13 := g v1 v3; let e14 := g v1 v4; let e15 := g v1 v5; let e16 := g v1 v6
  let e23 := g v2 v3; let e24 := g v2 v4; let e25 := g v2 v5; let e26 := g v2 v6
  let e34 := g v3 v4; let e35 := g v3 v5; let e36 := g v3 v6
  let e45 := g v4 v5; let e46 := g v4 v6; let e56 := g v5 v6
  let d1 := rm1 + boolNat e12 + boolNat e13 + boolNat e14 + boolNat e15 + boolNat e16
  let d2 := rm2 + boolNat e12 + boolNat e23 + boolNat e24 + boolNat e25 + boolNat e26
  let d3 := rm3 + boolNat e13 + boolNat e23 + boolNat e34 + boolNat e35 + boolNat e36
  let d4 := rm4 + boolNat e14 + boolNat e24 + boolNat e34 + boolNat e45 + boolNat e46
  let d5 := rm5 + boolNat e15 + boolNat e25 + boolNat e35 + boolNat e45 + boolNat e56
  let d6 := rm6 + boolNat e16 + boolNat e26 + boolNat e36 + boolNat e46 + boolNat e56
  let s1_1 := (if e12 then d2 else 0) + (if e13 then d3 else 0) + (if e14 then d4 else 0) + (if e15 then d5 else 0) + (if e16 then d6 else 0)
  let s1_2 := (if e12 then d1 else 0) + (if e23 then d3 else 0) + (if e24 then d4 else 0) + (if e25 then d5 else 0) + (if e26 then d6 else 0)
  let s1_3 := (if e13 then d1 else 0) + (if e23 then d2 else 0) + (if e34 then d4 else 0) + (if e35 then d5 else 0) + (if e36 then d6 else 0)
  let s1_4 := (if e14 then d1 else 0) + (if e24 then d2 else 0) + (if e34 then d3 else 0) + (if e45 then d5 else 0) + (if e46 then d6 else 0)
  let s1_5 := (if e15 then d1 else 0) + (if e25 then d2 else 0) + (if e35 then d3 else 0) + (if e45 then d4 else 0) + (if e56 then d6 else 0)
  let s1_6 := (if e16 then d1 else 0) + (if e26 then d2 else 0) + (if e36 then d3 else 0) + (if e46 then d4 else 0) + (if e56 then d5 else 0)
  let s3_1 := (if e12 then rm2 else 0) + (if e13 then rm3 else 0) + (if e14 then rm4 else 0) + (if e15 then rm5 else 0) + (if e16 then rm6 else 0)
  let s3_2 := (if e12 then rm1 else 0) + (if e23 then rm3 else 0) + (if e24 then rm4 else 0) + (if e25 then rm5 else 0) + (if e26 then rm6 else 0)
  let s3_3 := (if e13 then rm1 else 0) + (if e23 then rm2 else 0) + (if e34 then rm4 else 0) + (if e35 then rm5 else 0) + (if e36 then rm6 else 0)
  let s3_4 := (if e14 then rm1 else 0) + (if e24 then rm2 else 0) + (if e34 then rm3 else 0) + (if e45 then rm5 else 0) + (if e46 then rm6 else 0)
  let s3_5 := (if e15 then rm1 else 0) + (if e25 then rm2 else 0) + (if e35 then rm3 else 0) + (if e45 then rm4 else 0) + (if e56 then rm6 else 0)
  let s3_6 := (if e16 then rm1 else 0) + (if e26 then rm2 else 0) + (if e36 then rm3 else 0) + (if e46 then rm4 else 0) + (if e56 then rm5 else 0)
  let mk (rm dg s1 s3 : Nat) : Nat := (((rm * 8 + dg) * 32 + s1) * 16 + s3)
  (sortNatList [mk rm1 d1 s1_1 s3_1, mk rm2 d2 s1_2 s3_2, mk rm3 d3 s1_3 s3_3,
                mk rm4 d4 s1_4 s3_4, mk rm5 d5 s1_5 s3_5, mk rm6 d6 s1_6 s3_6]).foldl (fun acc x => acc * 16384 + x) 0

def sigKey2_6 (g : Nat → Nat → Bool) (r0 r1 v2 v3 v4 v5 : Nat) : Nat :=
  let b2r0 := boolNat (g v2 r0); let b2r1 := boolNat (g v2 r1); let rm2 := b2r0 + 2 * b2r1
  let b3r0 := boolNat (g v3 r0); let b3r1 := boolNat (g v3 r1); let rm3 := b3r0 + 2 * b3r1
  let b4r0 := boolNat (g v4 r0); let b4r1 := boolNat (g v4 r1); let rm4 := b4r0 + 2 * b4r1
  let b5r0 := boolNat (g v5 r0); let b5r1 := boolNat (g v5 r1); let rm5 := b5r0 + 2 * b5r1
  let e23 := g v2 v3; let e24 := g v2 v4; let e25 := g v2 v5
  let e34 := g v3 v4; let e35 := g v3 v5; let e45 := g v4 v5
  let d2 := b2r0 + b2r1 + boolNat e23 + boolNat e24 + boolNat e25
  let d3 := b3r0 + b3r1 + boolNat e23 + boolNat e34 + boolNat e35
  let d4 := b4r0 + b4r1 + boolNat e24 + boolNat e34 + boolNat e45
  let d5 := b5r0 + b5r1 + boolNat e25 + boolNat e35 + boolNat e45
  let s1_2 := (if e23 then d3 else 0) + (if e24 then d4 else 0) + (if e25 then d5 else 0)
  let s1_3 := (if e23 then d2 else 0) + (if e34 then d4 else 0) + (if e35 then d5 else 0)
  let s1_4 := (if e24 then d2 else 0) + (if e34 then d3 else 0) + (if e45 then d5 else 0)
  let s1_5 := (if e25 then d2 else 0) + (if e35 then d3 else 0) + (if e45 then d4 else 0)
  let s3_2 := (if e23 then rm3 else 0) + (if e24 then rm4 else 0) + (if e25 then rm5 else 0)
  let s3_3 := (if e23 then rm2 else 0) + (if e34 then rm4 else 0) + (if e35 then rm5 else 0)
  let s3_4 := (if e24 then rm2 else 0) + (if e34 then rm3 else 0) + (if e45 then rm5 else 0)
  let s3_5 := (if e25 then rm2 else 0) + (if e35 then rm3 else 0) + (if e45 then rm4 else 0)
  let mk (rm dg s1 s3 : Nat) : Nat := (((rm * 8 + dg) * 32 + s1) * 16 + s3)
  (sortNatList [mk rm2 d2 s1_2 s3_2, mk rm3 d3 s1_3 s3_3, mk rm4 d4 s1_4 s3_4, mk rm5 d5 s1_5 s3_5]).foldl (fun acc x => acc * 16384 + x) 0

def sigKey2_7 (g : Nat → Nat → Bool) (r0 r1 v2 v3 v4 v5 v6 : Nat) : Nat :=
  let b2r0 := boolNat (g v2 r0); let b2r1 := boolNat (g v2 r1); let rm2 := b2r0 + 2 * b2r1
  let b3r0 := boolNat (g v3 r0); let b3r1 := boolNat (g v3 r1); let rm3 := b3r0 + 2 * b3r1
  let b4r0 := boolNat (g v4 r0); let b4r1 := boolNat (g v4 r1); let rm4 := b4r0 + 2 * b4r1
  let b5r0 := boolNat (g v5 r0); let b5r1 := boolNat (g v5 r1); let rm5 := b5r0 + 2 * b5r1
  let b6r0 := boolNat (g v6 r0); let b6r1 := boolNat (g v6 r1); let rm6 := b6r0 + 2 * b6r1
  let e23 := g v2 v3; let e24 := g v2 v4; let e25 := g v2 v5; let e26 := g v2 v6
  let e34 := g v3 v4; let e35 := g v3 v5; let e36 := g v3 v6
  let e45 := g v4 v5; let e46 := g v4 v6; let e56 := g v5 v6
  let d2 := b2r0 + b2r1 + boolNat e23 + boolNat e24 + boolNat e25 + boolNat e26
  let d3 := b3r0 + b3r1 + boolNat e23 + boolNat e34 + boolNat e35 + boolNat e36
  let d4 := b4r0 + b4r1 + boolNat e24 + boolNat e34 + boolNat e45 + boolNat e46
  let d5 := b5r0 + b5r1 + boolNat e25 + boolNat e35 + boolNat e45 + boolNat e56
  let d6 := b6r0 + b6r1 + boolNat e26 + boolNat e36 + boolNat e46 + boolNat e56
  let s1_2 := (if e23 then d3 else 0) + (if e24 then d4 else 0) + (if e25 then d5 else 0) + (if e26 then d6 else 0)
  let s1_3 := (if e23 then d2 else 0) + (if e34 then d4 else 0) + (if e35 then d5 else 0) + (if e36 then d6 else 0)
  let s1_4 := (if e24 then d2 else 0) + (if e34 then d3 else 0) + (if e45 then d5 else 0) + (if e46 then d6 else 0)
  let s1_5 := (if e25 then d2 else 0) + (if e35 then d3 else 0) + (if e45 then d4 else 0) + (if e56 then d6 else 0)
  let s1_6 := (if e26 then d2 else 0) + (if e36 then d3 else 0) + (if e46 then d4 else 0) + (if e56 then d5 else 0)
  let s3_2 := (if e23 then rm3 else 0) + (if e24 then rm4 else 0) + (if e25 then rm5 else 0) + (if e26 then rm6 else 0)
  let s3_3 := (if e23 then rm2 else 0) + (if e34 then rm4 else 0) + (if e35 then rm5 else 0) + (if e36 then rm6 else 0)
  let s3_4 := (if e24 then rm2 else 0) + (if e34 then rm3 else 0) + (if e45 then rm5 else 0) + (if e46 then rm6 else 0)
  let s3_5 := (if e25 then rm2 else 0) + (if e35 then rm3 else 0) + (if e45 then rm4 else 0) + (if e56 then rm6 else 0)
  let s3_6 := (if e26 then rm2 else 0) + (if e36 then rm3 else 0) + (if e46 then rm4 else 0) + (if e56 then rm5 else 0)
  let mk (rm dg s1 s3 : Nat) : Nat := (((rm * 8 + dg) * 32 + s1) * 16 + s3)
  (sortNatList [mk rm2 d2 s1_2 s3_2, mk rm3 d3 s1_3 s3_3, mk rm4 d4 s1_4 s3_4, mk rm5 d5 s1_5 s3_5, mk rm6 d6 s1_6 s3_6]).foldl (fun acc x => acc * 16384 + x) 0

def gapD1 (isC : Bool) (g : Nat → Nat → Bool) (r0 r1 x0 : Nat) : Int :=
  let v := 10000 * (1 - 2 * boolInt (g r0 x0 || g r1 x0))
  if isC then -v else v

def gapC_hom (g : Nat → Nat → Bool) (r0 r1 x0 x1 : Nat) : Int :=
  let s0 := boolInt (g r0 x0 || g r1 x0); let s1 := boolInt (g r0 x1 || g r1 x1)
  5000 * (if g x0 x1 then 8 * s0 * s1 else 0) - 253 * (32 * s0 * s1)

def gapC_shr_u (g : Nat → Nat → Bool) (r0 r1 x0 x1 x2 : Nat) : Int :=
  let u0 := boolInt (g r0 x0); let u1 := boolInt (g r0 x1); let u2 := boolInt (g r0 x2)
  let b0 := boolInt (g r1 x0 && !(g r0 x0)); let b1 := boolInt (g r1 x1 && !(g r0 x1)); let b2 := boolInt (g r1 x2 && !(g r0 x2))
  let n4 := (if g x0 x1 then 4 * (1 - 2 * u2) * (u0 * b1 + u1 * b0) else 0) +
            (if g x0 x2 then 4 * (1 - 2 * u1) * (u0 * b2 + u2 * b0) else 0) +
            (if g x1 x2 then 4 * (1 - 2 * u0) * (u1 * b2 + u2 * b1) else 0)
  5000 * n4 - 253 * (8 * (b0 + b1 + b2))

def gap4PairSum (gN : Nat → Nat → Nat → Nat → Int) (d4 : Int) (x0 x1 x2 x3 : Nat) : Int :=
  5000 * (gN x0 x1 x2 x3 + gN x0 x2 x1 x3 + gN x0 x3 x1 x2 + gN x1 x2 x0 x3 + gN x1 x3 x0 x2 + gN x2 x3 x0 x1) - 253 * d4

def gapC_shr_sym (g : Nat → Nat → Bool) (r0 r1 x0 x1 x2 x3 : Nat) : Int :=
  let aa x := boolInt (g r0 x && !(g r1 x)); let ba x := boolInt (g r1 x && !(g r0 x))
  let hc x := 1 - 2 * boolInt (g r0 x && g r1 x)
  let s := boolInt (g r0 x0 != g r1 x0) + boolInt (g r0 x1 != g r1 x1) + boolInt (g r0 x2 != g r1 x2) + boolInt (g r0 x3 != g r1 x3)
  gap4PairSum (fun a b c d => if g a b then 4 * hc c * hc d * (aa a * ba b + aa b * ba a) else 0) (8 * (s * (s - 1))) x0 x1 x2 x3

def gapN_pad (g : Nat → Nat → Bool) (r0 r1 x0 x1 x2 x3 : Nat) : Int :=
  let sv x := boolInt (g r0 x || g r1 x); let rv x := 1 - sv x; let hs x := 1 - 2 * sv x
  let s := rv x0 + rv x1 + rv x2 + rv x3
  gap4PairSum (fun a b c d => if g a b then
    16 * rv c * rv d * sv a * sv b + 4 * (hs c * rv d + hs d * rv c) * (sv a * rv b + sv b * rv a) + 4 * hs c * hs d * rv a * rv b
    else 0) (8 * (s * (s - 1))) x0 x1 x2 x3

def gapE_mu (is1 : Bool) (g : Nat → Nat → Bool) (r0 r1 x0 x1 x2 x3 : Nat) : Int :=
  let p := if is1 then r0 else r1
  let uv x := boolInt (g p x); let rv x := 1 - boolInt (g r0 x || g r1 x); let hu x := 1 - 2 * uv x
  let s := rv x0 + rv x1 + rv x2 + rv x3
  gap4PairSum (fun a b c d => if g a b then
    4 * (hu c * rv d + hu d * rv c) * (uv a * rv b + uv b * rv a) + 4 * hu c * hu d * rv a * rv b
    else 0) (8 * (s * (s - 1))) x0 x1 x2 x3

def gapV_pad (g : Nat → Nat → Bool) (r0 x0 x1 x2 x3 : Nat) : Int :=
  let uv x := boolInt (g r0 x); let ruv x := 1 - uv x; let hu x := 1 - 2 * uv x
  let s := ruv x0 + ruv x1 + ruv x2 + ruv x3
  gap4PairSum (fun a b c d => if g a b then
    4 * (hu c * ruv d + hu d * ruv c) * (uv a * ruv b + uv b * ruv a) + 4 * hu c * hu d * ruv a * ruv b
    else 0) (8 * (s * (s - 1))) x0 x1 x2 x3

/- ========================================================================= -/
/- 7. Fast `O(n log n)` Permutation & Row-Chunked `Q4` Checkers              -/
/- ========================================================================= -/

def perm6Key (p : List Nat) : Nat :=
  ((((nthDef 0 p 0 * 8 + nthDef 0 p 1) * 8 + nthDef 0 p 2) * 8 + nthDef 0 p 3) * 8 + nthDef 0 p 4) * 8 + nthDef 0 p 5

def strictIncNat : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => (x < y) && strictIncNat (y :: xs)

private theorem strictIncNat_lt_all :
    ∀ (x : Nat) (xs : List Nat), strictIncNat (x :: xs) = true → ∀ z ∈ xs, x < z
  | _, [], _, _, hz => by simp at hz
  | x, y :: xs, h, z, hz => by
    simp only [strictIncNat, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact h.1
    · exact Nat.lt_trans h.1 (strictIncNat_lt_all y xs h.2 z hz')

theorem strictIncNat_nodup : ∀ xs : List Nat, strictIncNat xs = true → xs.Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: xs, h => by
    have hlt := strictIncNat_lt_all x (y :: xs) h
    have hx_not : x ∉ (y :: xs) := fun hm => Nat.lt_irrefl x (hlt x hm)
    simp only [strictIncNat, Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨hx_not, strictIncNat_nodup (y :: xs) h.2⟩

theorem nodup_of_map_nodup {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).Nodup → xs.Nodup
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map.mpr ⟨x, hm, rfl⟩), nodup_of_map_nodup f xs h.2⟩

def checkPosBST {α : Type} (key : α → Nat) (pos : NatBST Nat) : Nat → List α → Bool
  | _, [] => true
  | idx, x :: xs => (pos.find? (key x) == some idx) && checkPosBST key pos (idx + 1) xs

private theorem checkPosBST_mem {α : Type} (key : α → Nat) (pos : NatBST Nat) :
    ∀ (idx : Nat) (xs : List α), checkPosBST key pos idx xs = true →
      ∀ x ∈ xs, ∃ j, idx ≤ j ∧ pos.find? (key x) = some j
  | _, [], _, _, hx => by simp at hx
  | idx, y :: ys, h, x, hx => by
    simp only [checkPosBST, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨idx, Nat.le_refl idx, h.1⟩
    · obtain ⟨j, hj1, hj2⟩ := checkPosBST_mem key pos (idx + 1) ys h.2 x hx'
      exact ⟨j, by omega, hj2⟩

theorem nodup_of_checkPosBST {α : Type} (key : α → Nat) (pos : NatBST Nat) :
    ∀ (idx : Nat) (xs : List α), checkPosBST key pos idx xs = true → xs.Nodup
  | _, [], _ => by simp
  | idx, x :: xs, h => by
    simp only [checkPosBST, Bool.and_eq_true, beq_iff_eq] at h
    have hx_not : x ∉ xs := by
      intro hm
      obtain ⟨j, hj1, hj2⟩ := checkPosBST_mem key pos (idx + 1) xs h.2 x hm
      rw [h.1] at hj2
      injection hj2 with heq
      omega
    exact List.nodup_cons.mpr ⟨hx_not, nodup_of_checkPosBST key pos (idx + 1) xs h.2⟩

def NatBST.toListAux {α : Type} (acc : List (Nat × α)) : NatBST α → List (Nat × α)
  | .empty => acc
  | .node k v lo hi => lo.toListAux ((k, v) :: hi.toListAux acc)

private theorem NatBST.mem_toListAux_acc {α : Type} :
    ∀ (t : NatBST α) (acc : List (Nat × α)) (p : Nat × α), p ∈ acc → p ∈ t.toListAux acc
  | .empty, _, _, hp => hp
  | .node k v lo hi, acc, p, hp =>
    NatBST.mem_toListAux_acc lo _ p (List.mem_cons_of_mem (k, v) (NatBST.mem_toListAux_acc hi acc p hp))

theorem NatBST.find?_mem_toListAux {α : Type} :
    ∀ (t : NatBST α) (acc : List (Nat × α)) (k : Nat) (v : α),
      t.find? k = some v → (k, v) ∈ t.toListAux acc
  | .empty, _, _, _, h => by simp [NatBST.find?] at h
  | .node kt vt lo hi, acc, k, v, h => by
    simp only [NatBST.find?] at h
    by_cases heq : (k == kt) = true
    · simp only [heq, ↓reduceIte] at h
      injection h with hv
      have hkt : k = kt := beq_iff_eq.mp heq
      subst hkt; subst hv
      exact NatBST.mem_toListAux_acc lo _ (k, vt) (by simp)
    · have heqf : (k == kt) = false := Bool.eq_false_iff.mpr heq
      simp only [heqf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : k < kt
      · simp only [hlt, ↓reduceIte] at h
        exact NatBST.find?_mem_toListAux lo ((kt, vt) :: hi.toListAux acc) k v h
      · simp only [hlt, ↓reduceIte] at h
        exact NatBST.mem_toListAux_acc lo _ (k, v)
          (List.mem_cons_of_mem (kt, vt) (NatBST.find?_mem_toListAux hi acc k v h))

theorem perm_of_bst_check {α : Type} [BEq α] [LawfulBEq α]
    (key : α → Nat) (xs ys : List α) (posX : NatBST Nat) (mapY : NatBST α)
    (hxs : checkPosBST key posX 0 xs = true)
    (hy_inc : strictIncNat (ys.map key) = true)
    (hmapY : mapY.toListAux [] = ys.map (fun y => (key y, y)))
    (hsub : xs.all (fun x => mapY.find? (key x) == some x) = true)
    (hlen : xs.length = ys.length) : xs.Perm ys := by
  apply perm_of_nodup_subset_len xs ys
    (nodup_of_checkPosBST key posX 0 xs hxs)
    (nodup_of_map_nodup key ys (strictIncNat_nodup (ys.map key) hy_inc))
    hlen
  intro x hx
  have h1 : mapY.find? (key x) = some x := beq_iff_eq.mp (List.all_eq_true.mp hsub x hx)
  have hmem := NatBST.find?_mem_toListAux mapY [] (key x) x h1
  rw [hmapY] at hmem
  obtain ⟨y, hy, hpair⟩ := List.mem_map.mp hmem
  injection hpair with _ hyx
  exact hyx ▸ hy

def allUpperRange (nf fy0 rem : Nat) (f : Nat → Nat → Bool) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 => allUpperRem fy0 fy0 (nf - fy0) f && allUpperRange nf (fy0 + 1) rem' f

theorem allUpperRange_sound (nf : Nat) (f : Nat → Nat → Bool) :
    ∀ (rem fy0 : Nat), allUpperRange nf fy0 rem f = true →
      ∀ fy fz : Nat, fy0 ≤ fy → fy < fy0 + rem → fy < nf → fz < nf → fy ≤ fz → f fy fz = true
  | 0, _, _, _, _, h1, h2, _, _, _ => by omega
  | rem' + 1, fy0, h, fy, fz, h1, h2, hfy, hfz, hle => by
    simp only [allUpperRange, Bool.and_eq_true] at h
    by_cases heq : fy = fy0
    · subst heq
      exact allUpperRem_sound fy f (nf - fy) fy h.1 fz hle (by omega)
    · exact allUpperRange_sound nf f rem' (fy0 + 1) h.2 fy fz (by omega) (by omega) hfy hfz hle

def checkQ4StepTreeRange (nf fy0 rem : Nat) (qNew qOld : QMat) (sigs : List NatTree) : Bool :=
  allUpperRange nf fy0 rem (fun fy fz =>
    QMat.getRaw qNew fy fz == sumList sigs (fun sig => qGetSym qOld (sig.getD 0 fy) (sig.getD 0 fz)))

theorem checkQ4StepTreeRange_sound (nf fy0 rem : Nat) (qNew qOld : QMat) (sigs : List NatTree)
    (h : checkQ4StepTreeRange nf fy0 rem qNew qOld sigs = true) :
    ∀ fy fz : Nat, fy0 ≤ fy → fy < fy0 + rem → fy < nf → fz < nf → fy ≤ fz →
      QMat.getRaw qNew fy fz = sumList sigs (fun sig => qGetSym qOld (sig.getD 0 fy) (sig.getD 0 fz)) := by
  intro fy fz h1 h2 hfy hfz hle
  exact beq_iff_eq.mp (allUpperRange_sound nf _ rem fy0 h fy fz h1 h2 hfy hfz hle)

theorem qGetSym_of_upperRows_range (nf : Nat) (qNew : QMat) (rhs : Nat → Nat → Int)
    (hrhs_symm : ∀ a b, a < nf → b < nf → rhs a b = rhs b a)
    (hupper : ∀ fy fz : Nat, fy < nf → fz < nf → fy ≤ fz → QMat.getRaw qNew fy fz = rhs fy fz) :
    ∀ fy fz : Nat, fy < nf → fz < nf → qGetSym qNew fy fz = rhs fy fz := by
  intro fy fz hfy hfz
  unfold qGetSym
  by_cases hle : fy ≤ fz
  · simp only [hle, ↓reduceIte]; exact hupper fy fz hfy hfz hle
  · simp only [hle, ↓reduceIte]; rw [hupper fz fy hfz hfy (by omega), hrhs_symm fz fy hfz hfy]

end Erdos128

end
