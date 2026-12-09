module

public import Erdos128.FastEval2Core

@[expose] public section

namespace Erdos128

/-!
# Flat Fixed-Depth Vector Matrices (`V8`, `V64`, `V192`) for Kernel-Fast `QAvg`

Replaces random `TrieMap` (`QMat`) + bitwise `>>>`/`&&&` lookups inside `by decide`
with depth-2 (`V64 := V8 (V8 α)`) and depth-3 (`V192 := V3 (V8 (V8 α))`)
constructor-matched tables and sequential upper-triangular list verification.
-/

/- ========================================================================= -/
/- 1. `V3` and `V8` Primitives                                               -/
/- ========================================================================= -/

structure V3 (α : Type) where
  x0 : α
  x1 : α
  x2 : α

instance {α : Type} [BEq α] : BEq (V3 α) where
  beq a b := a.x0 == b.x0 && a.x1 == b.x1 && a.x2 == b.x2

def V3.get {α : Type} (v : V3 α) : Nat → α
  | 0 => v.x0
  | 1 => v.x1
  | _ => v.x2

def V3.map {α β : Type} (f : α → β) (v : V3 α) : V3 β :=
  V3.mk (f v.x0) (f v.x1) (f v.x2)

def V3.zipWith {α β γ : Type} (f : α → β → γ) (a : V3 α) (b : V3 β) : V3 γ :=
  V3.mk (f a.x0 b.x0) (f a.x1 b.x1) (f a.x2 b.x2)

def V3.toList {α : Type} (v : V3 α) : List α :=
  [v.x0, v.x1, v.x2]

theorem V3.get_map {α β : Type} (f : α → β) (v : V3 α) (i : Nat) :
    (v.map f).get i = f (v.get i) := by
  cases i with
  | zero => rfl
  | succ i' =>
    cases i' <;> rfl

theorem V3.get_zipWith {α β γ : Type} (f : α → β → γ) (a : V3 α) (b : V3 β) (i : Nat) :
    (V3.zipWith f a b).get i = f (a.get i) (b.get i) := by
  cases i with
  | zero => rfl
  | succ i' =>
    cases i' <;> rfl

theorem V3.get_eq_nthDef {α : Type} (d : α) (v : V3 α) (i : Nat) (hi : i < 3) :
    v.get i = nthDef d v.toList i := by
  rcases i with _ | _ | _ | i <;> first | rfl | omega

theorem V3.toList_length {α : Type} (v : V3 α) : v.toList.length = 3 := rfl

theorem V3.beq_true_iff {α : Type} [BEq α] [LawfulBEq α] (a b : V3 α) :
    (a == b) = true ↔ a = b := by
  constructor
  · intro h
    cases a; cases b
    change (_ && _ && _) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    rw [h0, h1, h2]
  · intro h; subst h
    cases a
    simp only [BEq.beq, Bool.and_eq_true, beq_iff_eq, and_self]

structure V8 (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  x5 : α
  x6 : α
  x7 : α

instance {α : Type} [BEq α] : BEq (V8 α) where
  beq a b :=
    a.x0 == b.x0 && a.x1 == b.x1 && a.x2 == b.x2 && a.x3 == b.x3 &&
    a.x4 == b.x4 && a.x5 == b.x5 && a.x6 == b.x6 && a.x7 == b.x7

def V8.get {α : Type} (v : V8 α) : Nat → α
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | 3 => v.x3
  | 4 => v.x4
  | 5 => v.x5
  | 6 => v.x6
  | _ => v.x7

def V8.map {α β : Type} (f : α → β) (v : V8 α) : V8 β :=
  V8.mk (f v.x0) (f v.x1) (f v.x2) (f v.x3) (f v.x4) (f v.x5) (f v.x6) (f v.x7)

def V8.zipWith {α β γ : Type} (f : α → β → γ) (a : V8 α) (b : V8 β) : V8 γ :=
  V8.mk (f a.x0 b.x0) (f a.x1 b.x1) (f a.x2 b.x2) (f a.x3 b.x3)
        (f a.x4 b.x4) (f a.x5 b.x5) (f a.x6 b.x6) (f a.x7 b.x7)

def V8.toList {α : Type} (v : V8 α) : List α :=
  [v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7]

theorem V8.get_map {α β : Type} (f : α → β) (v : V8 α) (i : Nat) :
    (v.map f).get i = f (v.get i) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem V8.get_zipWith {α β γ : Type} (f : α → β → γ) (a : V8 α) (b : V8 β) (i : Nat) :
    (V8.zipWith f a b).get i = f (a.get i) (b.get i) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem V8.get_eq_nthDef {α : Type} (d : α) (v : V8 α) (i : Nat) (hi : i < 8) :
    v.get i = nthDef d v.toList i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem V8.toList_length {α : Type} (v : V8 α) : v.toList.length = 8 := rfl

theorem V8.beq_true_iff {α : Type} [BEq α] [LawfulBEq α] (a b : V8 α) :
    (a == b) = true ↔ a = b := by
  constructor
  · intro h
    cases a; cases b
    change (_ && _ && _ && _ && _ && _ && _ && _) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  · intro h; subst h
    cases a
    simp only [BEq.beq, Bool.and_eq_true, beq_iff_eq, and_self]

instance {α : Type} [BEq α] [LawfulBEq α] : LawfulBEq (V8 α) where
  eq_of_beq {a b} h := (V8.beq_true_iff a b).mp h
  rfl {a} := (V8.beq_true_iff a a).mpr rfl

instance {α : Type} [BEq α] [LawfulBEq α] : LawfulBEq (V3 α) where
  eq_of_beq {a b} h := (V3.beq_true_iff a b).mp h
  rfl {a} := (V3.beq_true_iff a a).mpr rfl

/- ========================================================================= -/
/- 2. `V64` (`8 × 8`) and `V192` (`3 × 8 × 8`)                               -/
/- ========================================================================= -/

abbrev V64 (α : Type) := V8 (V8 α)
abbrev Idx64 := Nat × Nat

def V64.getQR {α : Type} (v : V64 α) (q r : Nat) : α :=
  (v.get q).get r

def V64.getIdx {α : Type} (v : V64 α) (p : Idx64) : α :=
  (v.get p.1).get p.2

def V64.getNat {α : Type} (v : V64 α) (i : Nat) : α :=
  (v.get (i / 8)).get (i % 8)

def V64.map {α β : Type} (f : α → β) (v : V64 α) : V64 β :=
  V8.map (V8.map f) v

def V64.zipWith {α β γ : Type} (f : α → β → γ) (a : V64 α) (b : V64 β) : V64 γ :=
  V8.zipWith (V8.zipWith f) a b

def V64.toList {α : Type} (v : V64 α) : List α :=
  v.x0.toList ++ v.x1.toList ++ v.x2.toList ++ v.x3.toList ++
  v.x4.toList ++ v.x5.toList ++ v.x6.toList ++ v.x7.toList

theorem V64.toList_length {α : Type} (v : V64 α) : v.toList.length = 64 := by
  simp [V64.toList, V8.toList]

theorem V64.getIdx_eq_getNat {α : Type} (v : V64 α) (p : Idx64)
    (_hp1 : p.1 < 8) (hp2 : p.2 < 8) :
    V64.getIdx v p = V64.getNat v (8 * p.1 + p.2) := by
  unfold V64.getIdx V64.getNat
  rw [show (8 * p.1 + p.2) / 8 = p.1 by omega, show (8 * p.1 + p.2) % 8 = p.2 by omega]

theorem V64.getQR_eq_getNat {α : Type} (v : V64 α) (q r : Nat) (hq : q < 8) (hr : r < 8) :
    V64.getQR v q r = V64.getNat v (8 * q + r) :=
  V64.getIdx_eq_getNat v (q, r) hq hr

theorem V64.get_map {α β : Type} (f : α → β) (v : V64 α) (p : Idx64) :
    V64.getIdx (V64.map f v) p = f (V64.getIdx v p) := by
  unfold V64.getIdx V64.map
  rw [V8.get_map, V8.get_map]

theorem V64.get_zipWith {α β γ : Type} (f : α → β → γ) (a : V64 α) (b : V64 β) (p : Idx64) :
    V64.getIdx (V64.zipWith f a b) p = f (V64.getIdx a p) (V64.getIdx b p) := by
  unfold V64.getIdx V64.zipWith
  rw [V8.get_zipWith, V8.get_zipWith]

private theorem nthDef_v8_concat {α : Type} (d : α) (a0 a1 a2 a3 a4 a5 a6 a7 : V8 α)
    (q r : Nat) (hq : q < 8) (hr : r < 8) :
    nthDef d (a0.toList ++ a1.toList ++ a2.toList ++ a3.toList ++
              a4.toList ++ a5.toList ++ a6.toList ++ a7.toList) (8 * q + r) =
      ((V8.mk a0 a1 a2 a3 a4 a5 a6 a7).get q).get r := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
  all_goals
    first
    | (rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;>
        first | rfl | omega)
    | omega

theorem V64.getNat_eq_nthDef {α : Type} (d : α) (v : V64 α) (i : Nat) (hi : i < 64) :
    V64.getNat v i = nthDef d v.toList i := by
  cases v with
  | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    unfold V64.getNat V64.toList
    have hq : i / 8 < 8 := by omega
    have hr : i % 8 < 8 := by omega
    have h := nthDef_v8_concat d a0 a1 a2 a3 a4 a5 a6 a7 (i / 8) (i % 8) hq hr
    rw [show 8 * (i / 8) + i % 8 = i by omega] at h
    exact h.symm

abbrev V192 (α : Type) := V3 (V8 (V8 α))
abbrev Idx192 := Nat × Nat × Nat

def V192.getIdx {α : Type} (v : V192 α) (p : Idx192) : α :=
  ((v.get p.1).get p.2.1).get p.2.2

def V192.getNat {α : Type} (v : V192 α) (i : Nat) : α :=
  ((v.get (i / 64)).get ((i / 8) % 8)).get (i % 8)

def V192.map {α β : Type} (f : α → β) (v : V192 α) : V192 β :=
  V3.map (V8.map (V8.map f)) v

def V192.zipWith {α β γ : Type} (f : α → β → γ) (a : V192 α) (b : V192 β) : V192 γ :=
  V3.zipWith (V8.zipWith (V8.zipWith f)) a b

def V192.toList {α : Type} (v : V192 α) : List α :=
  V64.toList v.x0 ++ V64.toList v.x1 ++ V64.toList v.x2

theorem V192.toList_length {α : Type} (v : V192 α) : v.toList.length = 192 := by
  simp [V192.toList, V64.toList_length]

theorem V192.getIdx_eq_getNat {α : Type} (v : V192 α) (p : Idx192)
    (_hp1 : p.1 < 3) (hp2 : p.2.1 < 8) (hp3 : p.2.2 < 8) :
    V192.getIdx v p = V192.getNat v (64 * p.1 + 8 * p.2.1 + p.2.2) := by
  unfold V192.getIdx V192.getNat
  rw [show (64 * p.1 + 8 * p.2.1 + p.2.2) / 64 = p.1 by omega,
      show ((64 * p.1 + 8 * p.2.1 + p.2.2) / 8) % 8 = p.2.1 by omega,
      show (64 * p.1 + 8 * p.2.1 + p.2.2) % 8 = p.2.2 by omega]

theorem V192.get_map {α β : Type} (f : α → β) (v : V192 α) (p : Idx192) :
    V192.getIdx (V192.map f v) p = f (V192.getIdx v p) := by
  unfold V192.getIdx V192.map
  rw [V3.get_map, V8.get_map, V8.get_map]

theorem V192.get_zipWith {α β γ : Type} (f : α → β → γ) (a : V192 α) (b : V192 β) (p : Idx192) :
    V192.getIdx (V192.zipWith f a b) p = f (V192.getIdx a p) (V192.getIdx b p) := by
  unfold V192.getIdx V192.zipWith
  rw [V3.get_zipWith, V8.get_zipWith, V8.get_zipWith]

theorem V192.getNat_eq_nthDef {α : Type} (d : α) (v : V192 α) (i : Nat) (hi : i < 192) :
    V192.getNat v i = nthDef d v.toList i := by
  cases v with
  | mk b0 b1 b2 =>
    unfold V192.getNat V192.toList
    by_cases h0 : i < 64
    · have hq : i / 64 = 0 := by omega
      have hlen : (V64.toList b0 ++ V64.toList b1).length = 128 := by simp [V64.toList_length]
      rw [hq]; simp only [V3.get]
      rw [List.append_assoc, nthDef_append d (V64.toList b0) _ i]
      simp only [V64.toList_length, h0, ↓reduceIte]
      have h := V64.getNat_eq_nthDef d b0 i h0
      unfold V64.getNat at h
      rw [show i / 8 = (i / 8) % 8 by omega] at h
      exact h
    · by_cases h1 : i < 128
      · have hq : i / 64 = 1 := by omega
        rw [hq]; simp only [V3.get]
        rw [List.append_assoc, nthDef_append d (V64.toList b0) _ i]
        simp only [V64.toList_length, h0, ↓reduceIte]
        rw [nthDef_append d (V64.toList b1) _ (i - 64)]
        have hi1 : i - 64 < 64 := by omega
        simp only [V64.toList_length, hi1, ↓reduceIte]
        have h := V64.getNat_eq_nthDef d b1 (i - 64) hi1
        unfold V64.getNat at h
        rw [show (i - 64) / 8 = (i / 8) % 8 by omega, show (i - 64) % 8 = i % 8 by omega] at h
        exact h
      · have hq : i / 64 = 2 := by omega
        rw [hq]; simp only [V3.get]
        rw [List.append_assoc, nthDef_append d (V64.toList b0) _ i]
        simp only [V64.toList_length, h0, ↓reduceIte]
        rw [nthDef_append d (V64.toList b1) _ (i - 64)]
        have h1' : ¬ (i - 64 < 64) := by omega
        simp only [V64.toList_length, h1', ↓reduceIte]
        have hi2 : i - 64 - 64 < 64 := by omega
        have h := V64.getNat_eq_nthDef d b2 (i - 64 - 64) hi2
        unfold V64.getNat at h
        rw [show (i - 64 - 64) / 8 = (i / 8) % 8 by omega,
            show (i - 64 - 64) % 8 = i % 8 by omega] at h
        exact h

/- ========================================================================= -/
/- 3. Sequential Row-Slice Verification vs `QMat.ofUpperRows`               -/
/- ========================================================================= -/

def checkUpperSliceMatch (fy nf : Nat) : List (List Int) → List (List Int) → Bool
  | [], [] => fy == nf
  | _ :: _, [] => fy == nf
  | [], _ :: _ => false
  | r :: rs, u :: us =>
    (fy < nf) && ((r.drop fy).take (nf - fy) == u) && checkUpperSliceMatch (fy + 1) nf rs us

private theorem nthDef_take {α : Type} (d : α) (xs : List α) (n i : Nat) (hi : i < n) :
    nthDef d (xs.take n) i = nthDef d xs i := by
  induction xs generalizing n i with
  | nil => simp [nthDef]
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases i with
      | zero => simp [nthDef]
      | succ i' =>
        simp only [List.take_succ_cons, nthDef]
        exact ih n' i' (by omega)

private theorem nthDef_drop {α : Type} (d : α) (xs : List α) (k i : Nat) :
    nthDef d (xs.drop k) i = nthDef d xs (k + i) := by
  induction xs generalizing k with
  | nil => cases i <;> cases k <;> simp [nthDef]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.drop_succ_cons, Nat.succ_add]
      exact ih k'

theorem checkUpperSliceMatch_sound (nf : Nat) :
    ∀ (fy0 : Nat) (rows upper : List (List Int)),
      checkUpperSliceMatch fy0 nf rows upper = true →
      ∀ fy fz : Nat, fy0 ≤ fy → fy < nf → fy ≤ fz → fz < nf →
        (fz - fy < (nthDef [] upper (fy - fy0)).length) →
        nthDef 0 (nthDef [] rows (fy - fy0)) fz =
          nthDef 0 (nthDef [] upper (fy - fy0)) (fz - fy)
  | _, [], [], h, _, _, h1, h2, _, _ => by
    simp only [checkUpperSliceMatch, beq_iff_eq] at h
    omega
  | _, [], _ :: _, h, _, _, _, _, _, _ => by
    simp [checkUpperSliceMatch] at h
  | fy0, _ :: _, [], h, fy, _, h1, h2, _, _ => by
    simp only [checkUpperSliceMatch, beq_iff_eq] at h
    omega
  | fy0, r :: rs, u :: us, h, fy, fz, h1, h2, hle, hfz => by
    intro hlen
    simp only [checkUpperSliceMatch, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    by_cases heq : fy = fy0
    · subst heq
      simp only [Nat.sub_self, nthDef] at hlen ⊢
      have hdc : fz - fy < nf - fy := by omega
      have htake : nthDef 0 ((r.drop fy).take (nf - fy)) (fz - fy) = nthDef 0 u (fz - fy) := by
        rw [h.1.2]
      rw [nthDef_take 0 (r.drop fy) (nf - fy) (fz - fy) hdc, nthDef_drop 0 r fy (fz - fy),
          show fy + (fz - fy) = fz by omega] at htake
      exact htake
    · have ih := checkUpperSliceMatch_sound nf (fy0 + 1) rs us h.2 fy fz (by omega) h2 hle hfz
      have hsub : fy - fy0 = (fy - (fy0 + 1)) + 1 := by omega
      rw [hsub] at hlen ⊢
      simp only [nthDef] at hlen ⊢
      exact ih hlen

/- ========================================================================= -/
/- 4. Matrix Transpose & Symmetry (`V64` and `V192`)                         -/
/- ========================================================================= -/

private theorem nthDef_map_vmat {α : Type} (f : α → List Int) (xs : List α) (d : α) (i : Nat)
    (hi : i < xs.length) :
    nthDef [] (xs.map f) i = f (nthDef d xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.map_cons, nthDef]
      exact ih i' (by simp at hi; omega)

def V64.getAt {α : Type} (m : V64 (V64 α)) (qi ri qj rj : Nat) : α :=
  (((m.get qi).get ri).get qj).get rj

def V8.ofFn {α : Type} (f : Nat → α) : V8 α :=
  V8.mk (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

theorem V8.ofFn_get {α : Type} (f : Nat → α) (i : Nat) (hi : i < 8) :
    (V8.ofFn f).get i = f i := by
  unfold V8.ofFn
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

def V64.transposeFast {α : Type} (m : V64 (V64 α)) : V64 (V64 α) :=
  V8.ofFn (fun qi => V8.ofFn (fun ri => V8.ofFn (fun qj => V8.ofFn (fun rj => V64.getAt m qj rj qi ri))))

theorem V64.transposeFast_get {α : Type} (m : V64 (V64 α))
    (qi ri qj rj : Nat) (hqi : qi < 8) (hri : ri < 8) (hqj : qj < 8) (hrj : rj < 8) :
    V64.getIdx (V64.getIdx (V64.transposeFast m) (qi, ri)) (qj, rj) =
      V64.getIdx (V64.getIdx m (qj, rj)) (qi, ri) := by
  unfold V64.transposeFast V64.getIdx
  rw [V8.ofFn_get _ qi hqi, V8.ofFn_get _ ri hri, V8.ofFn_get _ qj hqj, V8.ofFn_get _ rj hrj]
  rfl

theorem V64.symm_of_transposeFast {α : Type} [BEq α] [LawfulBEq α]
    (m : V64 (V64 α)) (h : (V64.transposeFast m == m) = true) :
    ∀ a b : Nat, a < 64 → b < 64 →
      V64.getNat (V64.getNat m a) b = V64.getNat (V64.getNat m b) a := by
  have heq : V64.transposeFast m = m := beq_iff_eq.mp h
  intro a b ha hb
  have h1 := V64.transposeFast_get m (a / 8) (a % 8) (b / 8) (b % 8)
    (by omega) (by omega) (by omega) (by omega)
  rw [heq] at h1
  exact h1

def V3.ofFn {α : Type} (f : Nat → α) : V3 α :=
  V3.mk (f 0) (f 1) (f 2)

theorem V3.ofFn_get {α : Type} (f : Nat → α) (i : Nat) (hi : i < 3) :
    (V3.ofFn f).get i = f i := by
  unfold V3.ofFn
  rcases i with _ | _ | _ | i <;> first | rfl | omega

def V192.getAt {α : Type} (m : V192 (V192 α)) (p2 p1 p0 q2 q1 q0 : Nat) : α :=
  ((((((m.get p2).get p1).get p0).get q2).get q1).get q0)

def V192.transposeChunk {α : Type} (m : V192 (V192 α)) (q2 q1 : Nat) : V8 (V192 α) :=
  V8.ofFn (fun q0 =>
    V3.ofFn (fun p2 =>
      V8.ofFn (fun p1 =>
        V8.ofFn (fun p0 => V192.getAt m p2 p1 p0 q2 q1 q0))))

theorem V192.transposeChunk_get {α : Type} (m : V192 (V192 α))
    (q2 q1 q0 p2 p1 p0 : Nat)
    (_hq2 : q2 < 3) (_hq1 : q1 < 8) (hq0 : q0 < 8) (hp2 : p2 < 3) (hp1 : p1 < 8) (hp0 : p0 < 8) :
    V192.getIdx ((V192.transposeChunk m q2 q1).get q0) (p2, p1, p0) =
      V192.getIdx (V192.getIdx m (p2, p1, p0)) (q2, q1, q0) := by
  unfold V192.transposeChunk V192.getIdx
  rw [V8.ofFn_get _ q0 hq0]
  have hf : ∀ (a : Nat → V8 (V8 α)) (b : Nat → V8 α) (c : Nat → α), True := fun _ _ _ => trivial
  clear hf
  have h1 : (V3.ofFn (fun p2' => V8.ofFn (fun p1' => V8.ofFn (fun p0' => V192.getAt m p2' p1' p0' q2 q1 q0)))).get p2 =
      V8.ofFn (fun p1' => V8.ofFn (fun p0' => V192.getAt m p2 p1' p0' q2 q1 q0)) :=
    V3.ofFn_get _ p2 hp2
  rw [h1, V8.ofFn_get _ p1 hp1, V8.ofFn_get _ p0 hp0]
  rfl

def V192.checkAllTransposeChunks {α : Type} [BEq α] (m : V192 (V192 α)) : Bool :=
  allNatLt 3 (fun q2 => allNatLt 8 (fun q1 => ((m.get q2).get q1 == V192.transposeChunk m q2 q1)))

theorem V192.symm_of_chunks {α : Type} [BEq α] [LawfulBEq α] (m : V192 (V192 α))
    (hchunks : ∀ q2 q1 : Nat, q2 < 3 → q1 < 8 → ((m.get q2).get q1 == V192.transposeChunk m q2 q1) = true) :
    ∀ a b : Nat, a < 192 → b < 192 →
      V192.getNat (V192.getNat m a) b = V192.getNat (V192.getNat m b) a := by
  intro a b ha hb
  have heq : (m.get (a / 64)).get ((a / 8) % 8) = V192.transposeChunk m (a / 64) ((a / 8) % 8) :=
    beq_iff_eq.mp (hchunks (a / 64) ((a / 8) % 8) (by omega) (by omega))
  have ht := V192.transposeChunk_get m (a / 64) ((a / 8) % 8) (a % 8) (b / 64) ((b / 8) % 8) (b % 8)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← heq] at ht
  exact ht

theorem V64.qGetSym_of_upperRows (nf : Nat) (hnf : nf ≤ 64)
    (upper : List (List Int)) (m : V64 (V64 Int))
    (hupper_len : upper.length = nf)
    (hupper_rows : ∀ fy, fy < nf → (nthDef [] upper fy).length = nf - fy)
    (hmatch : checkUpperSliceMatch 0 nf (m.toList.map V64.toList) upper = true)
    (hsymm : (V64.transposeFast m == m) = true) :
    ∀ fy fz : Nat, fy < nf → fz < nf →
      V64.getNat (V64.getNat m fy) fz = qGetSym (QMat.ofUpperRows upper) fy fz := by
  have hrow_le : ∀ fy, fy < upper.length → fy + (nthDef [] upper fy).length ≤ 256 := by
    intro fy hfy; rw [hupper_len] at hfy; rw [hupper_rows fy hfy]; omega
  have hsym := V64.symm_of_transposeFast m hsymm
  let z8 : V8 Int := V8.mk 0 0 0 0 0 0 0 0
  let z64 : V64 Int := V8.mk z8 z8 z8 z8 z8 z8 z8 z8
  intro fy fz hfy hfz
  unfold qGetSym
  by_cases hle : fy ≤ fz
  · simp only [hle, ↓reduceIte]
    have hq := QMat.ofUpperRows_getRaw upper (by omega) hrow_le fy fz
      (by omega) hle (by rw [hupper_rows fy hfy]; omega)
    rw [hq]
    have hm := checkUpperSliceMatch_sound nf 0 (m.toList.map V64.toList) upper hmatch fy fz
      (Nat.zero_le fy) hfy hle hfz (by simp only [Nat.sub_zero]; rw [hupper_rows fy hfy]; omega)
    simp only [Nat.sub_zero] at hm
    rw [V64.getNat_eq_nthDef 0 (V64.getNat m fy) fz (by omega),
        V64.getNat_eq_nthDef z64 m fy (by omega),
        ← nthDef_map_vmat V64.toList m.toList z64 fy (by rw [V64.toList_length]; omega)]
    exact hm
  · simp only [hle, ↓reduceIte]
    rw [hsym fy fz (by omega) (by omega)]
    have hq := QMat.ofUpperRows_getRaw upper (by omega) hrow_le fz fy
      (by omega) (by omega) (by rw [hupper_rows fz hfz]; omega)
    rw [hq]
    have hm := checkUpperSliceMatch_sound nf 0 (m.toList.map V64.toList) upper hmatch fz fy
      (Nat.zero_le fz) hfz (by omega) hfy (by simp only [Nat.sub_zero]; rw [hupper_rows fz hfz]; omega)
    simp only [Nat.sub_zero] at hm
    rw [V64.getNat_eq_nthDef 0 (V64.getNat m fz) fy (by omega),
        V64.getNat_eq_nthDef z64 m fz (by omega),
        ← nthDef_map_vmat V64.toList m.toList z64 fz (by rw [V64.toList_length]; omega)]
    exact hm

def zeroV192Int : V192 Int :=
  let z8 : V8 Int := V8.mk 0 0 0 0 0 0 0 0
  let z64 : V64 Int := V8.mk z8 z8 z8 z8 z8 z8 z8 z8
  V3.mk z64 z64 z64

theorem V192.qGetSym_of_upperRows (nf : Nat) (hnf : nf ≤ 192)
    (upper : List (List Int)) (m : V192 (V192 Int))
    (hupper_len : upper.length = nf)
    (hupper_rows : ∀ fy, fy < nf → (nthDef [] upper fy).length = nf - fy)
    (hmatch : checkUpperSliceMatch 0 nf (m.toList.map V192.toList) upper = true)
    (hsym : ∀ fy fz : Nat, fy < nf → fz < fy →
      V192.getNat (V192.getNat m fy) fz = V192.getNat (V192.getNat m fz) fy) :
    ∀ fy fz : Nat, fy < nf → fz < nf →
      V192.getNat (V192.getNat m fy) fz = qGetSym (QMat.ofUpperRows upper) fy fz := by
  have hrow_le : ∀ fy, fy < upper.length → fy + (nthDef [] upper fy).length ≤ 256 := by
    intro fy hfy; rw [hupper_len] at hfy; rw [hupper_rows fy hfy]; omega
  intro fy fz hfy hfz
  unfold qGetSym
  by_cases hle : fy ≤ fz
  · simp only [hle, ↓reduceIte]
    have hq := QMat.ofUpperRows_getRaw upper (by omega) hrow_le fy fz
      (by omega) hle (by rw [hupper_rows fy hfy]; omega)
    rw [hq]
    have hm := checkUpperSliceMatch_sound nf 0 (m.toList.map V192.toList) upper hmatch fy fz
      (Nat.zero_le fy) hfy hle hfz (by simp only [Nat.sub_zero]; rw [hupper_rows fy hfy]; omega)
    simp only [Nat.sub_zero] at hm
    rw [V192.getNat_eq_nthDef 0 (V192.getNat m fy) fz (by omega),
        V192.getNat_eq_nthDef zeroV192Int m fy (by omega),
        ← nthDef_map_vmat V192.toList m.toList zeroV192Int fy (by rw [V192.toList_length]; omega)]
    exact hm
  · simp only [hle, ↓reduceIte]
    rw [hsym fy fz hfy (by omega)]
    have hq := QMat.ofUpperRows_getRaw upper (by omega) hrow_le fz fy
      (by omega) (by omega) (by rw [hupper_rows fz hfz]; omega)
    rw [hq]
    have hm := checkUpperSliceMatch_sound nf 0 (m.toList.map V192.toList) upper hmatch fz fy
      (Nat.zero_le fz) hfz (by omega) hfy (by simp only [Nat.sub_zero]; rw [hupper_rows fz hfz]; omega)
    simp only [Nat.sub_zero] at hm
    rw [V192.getNat_eq_nthDef 0 (V192.getNat m fz) fy (by omega),
        V192.getNat_eq_nthDef zeroV192Int m fz (by omega),
        ← nthDef_map_vmat V192.toList m.toList zeroV192Int fz (by rw [V192.toList_length]; omega)]
    exact hm

/- ========================================================================= -/
/- 5. Coset Averaging Checkers for `V64` (`k = 6`) & `V192` (`k = 4`)         -/
/- ========================================================================= -/

def zero64Mat : V64 (V64 Int) :=
  let z8 : V8 Int := V8.mk 0 0 0 0 0 0 0 0
  let z64 : V64 Int := V8.mk z8 z8 z8 z8 z8 z8 z8 z8
  let zr : V8 (V64 Int) := V8.mk z64 z64 z64 z64 z64 z64 z64 z64
  V8.mk zr zr zr zr zr zr zr zr

def addM64 (a b : V64 (V64 Int)) : V64 (V64 Int) :=
  V64.zipWith (V64.zipWith (· + ·)) a b

def permM64 (tab : V64 Idx64) (m : V64 (V64 Int)) : V64 (V64 Int) :=
  V64.map (fun p =>
    let row := V64.getIdx m p
    V64.map (fun q => V64.getIdx row q) tab) tab

def sumStepM64Aux (acc : V64 (V64 Int)) : List (V64 Idx64) → V64 (V64 Int) → V64 (V64 Int)
  | [], _ => acc
  | tab :: tabs, m => sumStepM64Aux (addM64 acc (permM64 tab m)) tabs m

def sumStepM64 (tabs : List (V64 Idx64)) (m : V64 (V64 Int)) : V64 (V64 Int) :=
  sumStepM64Aux zero64Mat tabs m

private theorem zero64Mat_get (p q : Idx64) (hp1 : p.1 < 8) (hp2 : p.2 < 8)
    (hq1 : q.1 < 8) (hq2 : q.2 < 8) :
    V64.getIdx (V64.getIdx zero64Mat p) q = 0 := by
  unfold zero64Mat V64.getIdx
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  dsimp at hp1 hp2 hq1 hq2 ⊢
  rcases p1 with _ | _ | _ | _ | _ | _ | _ | _ | p1 <;> first | omega |
    (rcases p2 with _ | _ | _ | _ | _ | _ | _ | _ | p2 <;> first | omega |
      (rcases q1 with _ | _ | _ | _ | _ | _ | _ | _ | q1 <;> first | omega |
        (rcases q2 with _ | _ | _ | _ | _ | _ | _ | _ | q2 <;> first | rfl | omega)))

private theorem sumStepM64Aux_get (m : V64 (V64 Int)) (p q : Idx64) :
    ∀ (tabs : List (V64 Idx64)) (acc : V64 (V64 Int)),
      V64.getIdx (V64.getIdx (sumStepM64Aux acc tabs m) p) q =
        V64.getIdx (V64.getIdx acc p) q +
          sumList tabs (fun tab => V64.getIdx (V64.getIdx m (V64.getIdx tab p)) (V64.getIdx tab q))
  | [], acc => by simp [sumStepM64Aux, sumList]
  | tab :: tabs, acc => by
    simp only [sumStepM64Aux, sumList]
    rw [sumStepM64Aux_get m p q tabs (addM64 acc (permM64 tab m))]
    unfold addM64 permM64
    rw [V64.get_zipWith, V64.get_zipWith, V64.get_map, V64.get_map]
    omega

theorem sumStepM64_get (tabs : List (V64 Idx64)) (m : V64 (V64 Int))
    (p q : Idx64) (hp1 : p.1 < 8) (hp2 : p.2 < 8) (hq1 : q.1 < 8) (hq2 : q.2 < 8) :
    V64.getIdx (V64.getIdx (sumStepM64 tabs m) p) q =
      sumList tabs (fun tab => V64.getIdx (V64.getIdx m (V64.getIdx tab p)) (V64.getIdx tab q)) := by
  unfold sumStepM64
  rw [sumStepM64Aux_get, zero64Mat_get p q hp1 hp2 hq1 hq2, Int.zero_add]

def tab64MatchesFnLt (nf : Nat) (tab : V64 Idx64) (fn : Nat → Nat) : Bool :=
  allNatLt 64 (fun mu =>
    let p := V64.getNat tab mu
    (p.1 < 8) && (p.2 < 8) && (8 * p.1 + p.2 < nf) && (8 * p.1 + p.2 == fn mu))

theorem tab64MatchesFnLt_sound (nf : Nat) (tab : V64 Idx64) (fn : Nat → Nat)
    (h : tab64MatchesFnLt nf tab fn = true) :
    ∀ mu : Nat, mu < 64 →
      let p := V64.getNat tab mu
      p.1 < 8 ∧ p.2 < 8 ∧ 8 * p.1 + p.2 < nf ∧ 8 * p.1 + p.2 = fn mu := by
  intro mu hmu
  have h1 := allNatLt_sound 64 _ h mu hmu
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem sumStepM64_sound_tabs (nf : Nat) (mNew mOld : V64 (V64 Int))
    (tabs : List (V64 Idx64)) (ps : List (List Nat))
    (hchk : (mNew == sumStepM64 tabs mOld) = true)
    (f : Nat → Nat → Int)
    (hmOld : ∀ a b : Nat, a < nf → b < nf → V64.getNat (V64.getNat mOld a) b = f a b)
    (mapIdx : List Nat → Nat → Nat)
    (hmap : (tabs.length == ps.length) = true)
    (htabs : (tabs.zip ps).all (fun (tab, α) => tab64MatchesFnLt nf tab (mapIdx α)) = true) :
    ∀ mu mv : Nat, mu < 64 → mv < 64 →
      V64.getNat (V64.getNat mNew mu) mv =
        sumList ps (fun α => f (mapIdx α mu) (mapIdx α mv)) := by
  have heq : mNew = sumStepM64 tabs mOld := beq_iff_eq.mp hchk
  have hlen : tabs.length = ps.length := beq_iff_eq.mp hmap
  intro mu mv hmu hmv
  have hqr1 := V64.getIdx_eq_getNat mNew (mu / 8, mu % 8) (by dsimp; omega) (by dsimp; omega)
  dsimp at hqr1
  rw [show 8 * (mu / 8) + mu % 8 = mu by omega] at hqr1
  have hqr2 := V64.getIdx_eq_getNat (V64.getIdx (sumStepM64 tabs mOld) (mu / 8, mu % 8))
    (mv / 8, mv % 8) (by dsimp; omega) (by dsimp; omega)
  dsimp at hqr2
  rw [show 8 * (mv / 8) + mv % 8 = mv by omega] at hqr2
  rw [← hqr1, heq, ← hqr2]
  have hsum := sumStepM64_get tabs mOld (mu / 8, mu % 8) (mv / 8, mv % 8)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  rw [hsum]
  have hzip : ∀ (ts : List (V64 Idx64)) (qs : List (List Nat)),
      ts.length = qs.length →
      (ts.zip qs).all (fun (tab, α) => tab64MatchesFnLt nf tab (mapIdx α)) = true →
      sumList ts (fun tab => V64.getIdx (V64.getIdx mOld (V64.getIdx tab (mu / 8, mu % 8)))
                                        (V64.getIdx tab (mv / 8, mv % 8))) =
        sumList qs (fun α => f (mapIdx α mu) (mapIdx α mv)) := by
    intro ts qs hl hz
    induction ts generalizing qs with
    | nil =>
      cases qs with
      | nil => simp [sumList]
      | cons _ _ => simp at hl
    | cons t ts ih =>
      cases qs with
      | nil => simp at hl
      | cons q qs =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz
        simp only [sumList]
        have hmu_t := tab64MatchesFnLt_sound nf t (mapIdx q) hz.1 mu hmu
        have hmv_t := tab64MatchesFnLt_sound nf t (mapIdx q) hz.1 mv hmv
        have htu : V64.getIdx t (mu / 8, mu % 8) = V64.getNat t mu := by
          rw [V64.getIdx_eq_getNat t (mu / 8, mu % 8) (by omega) (by omega),
              show 8 * (mu / 8) + mu % 8 = mu by omega]
        have htv : V64.getIdx t (mv / 8, mv % 8) = V64.getNat t mv := by
          rw [V64.getIdx_eq_getNat t (mv / 8, mv % 8) (by omega) (by omega),
              show 8 * (mv / 8) + mv % 8 = mv by omega]
        rw [htu, htv]
        have ht1 : (V64.getNat t mu).1 < 8 := hmu_t.1
        have ht2 : (V64.getNat t mu).2 < 8 := hmu_t.2.1
        have hv1 : (V64.getNat t mv).1 < 8 := hmv_t.1
        have hv2 : (V64.getNat t mv).2 < 8 := hmv_t.2.1
        rw [V64.getIdx_eq_getNat mOld (V64.getNat t mu) ht1 ht2,
            V64.getIdx_eq_getNat _ (V64.getNat t mv) hv1 hv2,
            hmu_t.2.2.2, hmv_t.2.2.2,
            hmOld (mapIdx q mu) (mapIdx q mv) (by rw [← hmu_t.2.2.2]; exact hmu_t.2.2.1) (by rw [← hmv_t.2.2.2]; exact hmv_t.2.2.1)]
        rw [ih qs (by simp at hl; exact hl) hz.2]
  exact hzip tabs ps hlen htabs

/-! `V192` (`k = 4`) row-chunked averaging helpers. -/

def zero192Row : V192 Int := zeroV192Int

def addRow192 (a b : V192 Int) : V192 Int :=
  V192.zipWith (· + ·) a b

def addChunk192 (a b : V8 (V192 Int)) : V8 (V192 Int) :=
  V8.zipWith addRow192 a b

def zero192Chunk : V8 (V192 Int) :=
  V8.mk zero192Row zero192Row zero192Row zero192Row
        zero192Row zero192Row zero192Row zero192Row

def permChunk192 (tab : V192 Idx192) (m : V192 (V192 Int)) (q2 q1 : Nat) : V8 (V192 Int) :=
  let tChunk : V8 Idx192 := (tab.get q2).get q1
  V8.map (fun p =>
    let row := V192.getIdx m p
    V192.map (fun q => V192.getIdx row q) tab) tChunk

def sumChunk192Aux (acc : V8 (V192 Int)) (q2 q1 : Nat) :
    List (V192 Idx192) → V192 (V192 Int) → V8 (V192 Int)
  | [], _ => acc
  | tab :: tabs, m => sumChunk192Aux (addChunk192 acc (permChunk192 tab m q2 q1)) q2 q1 tabs m

def sumChunk192 (tabs : List (V192 Idx192)) (m : V192 (V192 Int)) (q2 q1 : Nat) : V8 (V192 Int) :=
  sumChunk192Aux zero192Chunk q2 q1 tabs m

private theorem zero192Row_get (q : Idx192) (hq1 : q.1 < 3) (hq2 : q.2.1 < 8) (hq3 : q.2.2 < 8) :
    V192.getIdx zero192Row q = 0 := by
  unfold zero192Row zeroV192Int V192.getIdx
  rcases q with ⟨q2, q1, q0⟩
  dsimp at hq1 hq2 hq3 ⊢
  rcases q2 with _ | _ | _ | q2 <;> first | omega |
    (rcases q1 with _ | _ | _ | _ | _ | _ | _ | _ | q1 <;> first | omega |
      (rcases q0 with _ | _ | _ | _ | _ | _ | _ | _ | q0 <;> first | rfl | omega))

private theorem zero192Chunk_get (q0 : Nat) (hq0 : q0 < 8) (q : Idx192)
    (hq1 : q.1 < 3) (hq2 : q.2.1 < 8) (hq3 : q.2.2 < 8) :
    V192.getIdx (zero192Chunk.get q0) q = 0 := by
  have h1 : zero192Chunk.get q0 = zero192Row := by
    rcases q0 with _ | _ | _ | _ | _ | _ | _ | _ | q0 <;> first | rfl | omega
  rw [h1]
  exact zero192Row_get q hq1 hq2 hq3

private theorem sumChunk192Aux_get (m : V192 (V192 Int)) (q2 q1 q0 : Nat) (q : Idx192) :
    ∀ (tabs : List (V192 Idx192)) (acc : V8 (V192 Int)),
      V192.getIdx ((sumChunk192Aux acc q2 q1 tabs m).get q0) q =
        V192.getIdx (acc.get q0) q +
          sumList tabs (fun tab =>
            V192.getIdx (V192.getIdx m (V192.getIdx tab (q2, q1, q0))) (V192.getIdx tab q))
  | [], acc => by simp [sumChunk192Aux, sumList]
  | tab :: tabs, acc => by
    simp only [sumChunk192Aux, sumList]
    rw [sumChunk192Aux_get m q2 q1 q0 q tabs (addChunk192 acc (permChunk192 tab m q2 q1))]
    unfold addChunk192 addRow192 permChunk192
    rw [V8.get_zipWith, V192.get_zipWith, V8.get_map, V192.get_map]
    change V192.getIdx (acc.get q0) q +
        V192.getIdx (V192.getIdx m (((tab.get q2).get q1).get q0)) (V192.getIdx tab q) + _ = _
    have hidx : ((tab.get q2).get q1).get q0 = V192.getIdx tab (q2, q1, q0) := rfl
    rw [hidx]
    omega

theorem sumChunk192_get (tabs : List (V192 Idx192)) (m : V192 (V192 Int))
    (q2 q1 q0 : Nat) (hq0 : q0 < 8) (q : Idx192) (hq1 : q.1 < 3) (hq2 : q.2.1 < 8) (hq3 : q.2.2 < 8) :
    V192.getIdx ((sumChunk192 tabs m q2 q1).get q0) q =
      sumList tabs (fun tab =>
        V192.getIdx (V192.getIdx m (V192.getIdx tab (q2, q1, q0))) (V192.getIdx tab q)) := by
  unfold sumChunk192
  rw [sumChunk192Aux_get, zero192Chunk_get q0 hq0 q hq1 hq2 hq3, Int.zero_add]

def tab192MatchesTree (nf : Nat) (tab : V192 Idx192) (st : NatTree) : Bool :=
  allNatLt nf (fun fy =>
    let p := V192.getNat tab fy
    (p.1 < 3) && (p.2.1 < 8) && (p.2.2 < 8) && (64 * p.1 + 8 * p.2.1 + p.2.2 == st.getD 0 fy))

theorem tab192MatchesTree_sound (nf : Nat) (tab : V192 Idx192) (st : NatTree)
    (h : tab192MatchesTree nf tab st = true) :
    ∀ fy : Nat, fy < nf →
      let p := V192.getNat tab fy
      p.1 < 3 ∧ p.2.1 < 8 ∧ p.2.2 < 8 ∧ 64 * p.1 + 8 * p.2.1 + p.2.2 = st.getD 0 fy := by
  intro fy hfy
  have h1 := allNatLt_sound nf _ h fy hfy
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem sumStepM192_chunk_sound (nf : Nat) (hnf : nf ≤ 192) (q2 q1 : Nat)
    (hq2 : q2 < 3) (hq1 : q1 < 8)
    (mNew mOld : V192 (V192 Int))
    (tabs : List (V192 Idx192)) (sts : List NatTree)
    (hchk : (((mNew.get q2).get q1) == sumChunk192 tabs mOld q2 q1) = true)
    (f : Nat → Nat → Int)
    (hmOld : ∀ a b : Nat, a < nf → b < nf → V192.getNat (V192.getNat mOld a) b = f a b)
    (hmap : (tabs.length == sts.length) = true)
    (htabs : (tabs.zip sts).all (fun (tab, st) => tab192MatchesTree nf tab st) = true)
    (hst_lt : sts.all (fun st => allNatLt nf (fun fy => st.getD 0 fy < nf)) = true) :
    ∀ fy fz : Nat, fy < nf → fz < nf → fy / 64 = q2 → (fy / 8) % 8 = q1 →
      V192.getNat (V192.getNat mNew fy) fz =
        sumList sts (fun st => f (st.getD 0 fy) (st.getD 0 fz)) := by
  have heq : (mNew.get q2).get q1 = sumChunk192 tabs mOld q2 q1 := beq_iff_eq.mp hchk
  have hlen : tabs.length = sts.length := beq_iff_eq.mp hmap
  intro fy fz hfy hfz hq2' hq1'
  have hrow_eq : V192.getNat mNew fy = (sumChunk192 tabs mOld q2 q1).get (fy % 8) := by
    unfold V192.getNat
    rw [hq2', hq1', heq]
  rw [hrow_eq]
  have hfzg := V192.getIdx_eq_getNat ((sumChunk192 tabs mOld q2 q1).get (fy % 8))
    (fz / 64, (fz / 8) % 8, fz % 8) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  dsimp at hfzg
  rw [show 64 * (fz / 64) + 8 * ((fz / 8) % 8) + fz % 8 = fz by omega] at hfzg
  rw [← hfzg]
  have hsum := sumChunk192_get tabs mOld q2 q1 (fy % 8) (by omega) (fz / 64, (fz / 8) % 8, fz % 8)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  rw [hsum]
  have hzip : ∀ (ts : List (V192 Idx192)) (qs : List NatTree),
      ts.length = qs.length →
      (ts.zip qs).all (fun (tab, st) => tab192MatchesTree nf tab st) = true →
      qs.all (fun st => allNatLt nf (fun x => st.getD 0 x < nf)) = true →
      sumList ts (fun tab =>
        V192.getIdx (V192.getIdx mOld (V192.getIdx tab (q2, q1, fy % 8)))
                    (V192.getIdx tab (fz / 64, (fz / 8) % 8, fz % 8))) =
        sumList qs (fun st => f (st.getD 0 fy) (st.getD 0 fz)) := by
    intro ts qs hl hz hlt
    induction ts generalizing qs with
    | nil =>
      cases qs with
      | nil => simp [sumList]
      | cons _ _ => simp at hl
    | cons t ts ih =>
      cases qs with
      | nil => simp at hl
      | cons st sts' =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz hlt
        simp only [sumList]
        have hfy_t := tab192MatchesTree_sound nf t st hz.1 fy hfy
        have hfz_t := tab192MatchesTree_sound nf t st hz.1 fz hfz
        have hty : V192.getIdx t (q2, q1, fy % 8) = V192.getNat t fy := by
          rw [V192.getIdx_eq_getNat t (q2, q1, fy % 8) hq2 hq1 (by dsimp; omega)]
          dsimp
          rw [show 64 * q2 + 8 * q1 + fy % 8 = fy by omega]
        have htz : V192.getIdx t (fz / 64, (fz / 8) % 8, fz % 8) = V192.getNat t fz := by
          rw [V192.getIdx_eq_getNat t (fz / 64, (fz / 8) % 8, fz % 8)
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          dsimp
          rw [show 64 * (fz / 64) + 8 * ((fz / 8) % 8) + fz % 8 = fz by omega]
        rw [hty, htz]
        have hsty_lt : st.getD 0 fy < nf := of_decide_eq_true (allNatLt_sound nf _ hlt.1 fy hfy)
        have hstz_lt : st.getD 0 fz < nf := of_decide_eq_true (allNatLt_sound nf _ hlt.1 fz hfz)
        rw [V192.getIdx_eq_getNat mOld (V192.getNat t fy) hfy_t.1 hfy_t.2.1 hfy_t.2.2.1,
            V192.getIdx_eq_getNat _ (V192.getNat t fz) hfz_t.1 hfz_t.2.1 hfz_t.2.2.1,
            hfy_t.2.2.2, hfz_t.2.2.2,
            hmOld (st.getD 0 fy) (st.getD 0 fz) hsty_lt hstz_lt]
        rw [ih sts' (by simp at hl; exact hl) hz.2 hlt.2]
  exact hzip tabs sts hlen htabs hst_lt

theorem sumStepM64_sound_step (mNew mOld : V64 (V64 Int))
    (tabs : List (V64 Idx64)) (ps : List (List Nat))
    (hchk : (mNew == sumStepM64 tabs mOld) = true)
    (f : Nat → Nat → Int)
    (hmOld : ∀ a b : Nat, a < 64 → b < 64 → V64.getNat (V64.getNat mOld a) b = f a b)
    (hmap : (tabs.length == ps.length) = true)
    (htabs : (tabs.zip ps).all (fun (tab, α) => tab64MatchesFnLt 64 tab (act6 α)) = true) :
    ∀ mu mv : Nat, mu < 64 → mv < 64 →
      V64.getNat (V64.getNat mNew mu) mv =
        sumList ps (fun α => f (act6 α mu) (act6 α mv)) :=
  sumStepM64_sound_tabs 64 mNew mOld tabs ps hchk f hmOld act6 hmap htabs

theorem sumStepM64_factor_step {auts1 step1 step2 : List (List Nat)}
    {m1 m2 : V64 (V64 Int)} {f : Nat → Nat → Int}
    (hm1 : ∀ mu mv : Nat, mu < 64 → mv < 64 →
      V64.getNat (V64.getNat m1 mu) mv = sumList step1 (fun α => f (act6 α mu) (act6 α mv)))
    (hm2 : ∀ mu mv : Nat, mu < 64 → mv < 64 →
      V64.getNat (V64.getNat m2 mu) mv = sumList step2 (fun β => V64.getNat (V64.getNat m1 (act6 β mu)) (act6 β mv)))
    (hsub : ∀ α ∈ step1, ∀ s < 6, nthDef 0 α s < 6)
    (hperm : (step2.flatMap (fun β => step1.map (fun α => perm6Comp β α))).Perm auts1) :
    ∀ mu mv : Nat, mu < 64 → mv < 64 →
      V64.getNat (V64.getNat m2 mu) mv = sumList auts1 (fun γ => f (act6 γ mu) (act6 γ mv)) := by
  intro mu mv hmu hmv
  rw [hm2 mu mv hmu hmv, ← sumList_eq_of_perm hperm, sumList_concatMap]
  apply sumList_congr
  intro β _
  rw [hm1 (act6 β mu) (act6 β mv) (act6_lt_64 β mu) (act6_lt_64 β mv)]
  clear m1 m2 hm1 hm2 hperm
  induction step1 with
  | nil => simp [sumList]
  | cons α αs ih =>
    simp only [List.map_cons, sumList]
    rw [act6_comp β α (hsub α (by simp)) mu, act6_comp β α (hsub α (by simp)) mv]
    rw [ih (fun a ha s hs => hsub a (by simp [ha]) s hs)]

theorem sumList_sigTree_v192_aux (fam : NatTree) (m : V192 (V192 Int)) (nf : Nat)
    (_hfam : ∀ c, fam.getD 0 c < nf)
    (gPerm : List Nat → Nat → Nat)
    (ps : List (List Nat)) (sts : List NatTree)
    (hspec : (ps.zip sts).all (fun (p, st) => allNatLt 512 (fun c =>
      fam.getD 0 (gPerm p c) == st.getD 0 (fam.getD 0 c))) = true)
    (hlen : ps.length = sts.length) (c1 c2 : Nat) (hc1 : c1 < 512) (hc2 : c2 < 512) :
    sumList sts (fun st => V192.getNat (V192.getNat m (st.getD 0 (fam.getD 0 c1))) (st.getD 0 (fam.getD 0 c2))) =
      sumList ps (fun p => V192.getNat (V192.getNat m (fam.getD 0 (gPerm p c1))) (fam.getD 0 (gPerm p c2))) := by
  induction ps generalizing sts with
  | nil =>
    cases sts with
    | nil => simp [sumList]
    | cons _ _ => simp at hlen
  | cons p ps' ih =>
    cases sts with
    | nil => simp at hlen
    | cons st sts' =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hspec
      simp only [sumList]
      have h1 := beq_iff_eq.mp (allNatLt_sound 512 _ hspec.1 c1 hc1)
      have h2 := beq_iff_eq.mp (allNatLt_sound 512 _ hspec.1 c2 hc2)
      rw [← h1, ← h2]
      rw [ih sts' hspec.2 (by simp at hlen; exact hlen)]

end Erdos128

end
