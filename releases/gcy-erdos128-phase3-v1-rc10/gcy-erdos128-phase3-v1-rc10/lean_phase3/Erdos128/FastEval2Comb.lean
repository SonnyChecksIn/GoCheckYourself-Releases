module

public import Erdos128.FastEval2Core
public import Erdos128.Cert0253
public import Erdos128.CertQ

@[expose] public section

namespace Erdos128

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-!
# Combinatorial & Bit-Packing Bridges for `FastEval2`

Bridges precomputed `Nat` partition lists (`stPairsLt`, `stSub6`, `stSub4`, `stK1`),
subset-sum combinators, `inducedCodeLen` bit packing, `sigKey` fast evaluators,
`fastRoleGapSum` formulas, and structural soundness/completeness of `matchFirstRootRev`.
-/

/- ========================================================================= -/
/- 1. Precomputed Partition Tables & `Fin 8` ↔ `Nat` Bridges                 -/
/- ========================================================================= -/

def natList8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

def stPairsLt : List (Nat × Nat × List Nat) :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).drop (i + 1)).map fun j =>
      (i, j, (natList8.erase i).erase j)

def stSub6 : List (List Nat × List Nat) :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).drop (i + 1)).map fun j =>
      ([i, j], (natList8.erase i).erase j)

def sub4NatAux : Nat → List Nat → List (List Nat × List Nat)
  | 0, xs => [([], xs)]
  | _ + 1, [] => []
  | a + 1, x :: xs =>
    ((sub4NatAux a xs).map (fun (ys, rem) => (x :: ys, rem))) ++
    ((sub4NatAux (a + 1) xs).map (fun (ys, rem) => (ys, x :: rem)))

def stSub4 : List (List Nat × List Nat) := sub4NatAux 4 natList8

def stK1 : List (Nat × List Nat) :=
  (List.range 8).map fun r0 => (r0, natList8.erase r0)

theorem stPairsLt_eq_allPairs8 :
    stPairsLt.map (fun p => (p.1, p.2.1)) = allPairs8.map (fun p => (p.1.val, p.2.val)) := by
  decide

theorem stPairsLt_rem :
    ∀ p ∈ stPairsLt, p.1 < 8 ∧ p.2.1 < 8 ∧ p.1 ≠ p.2.1 ∧
      p.2.2 = (natList8.erase p.1).erase p.2.1 := by
  decide

theorem stSub4_eq_subsetsWithRem :
    stSub4 = (subsetsWithRem 4 (List.finRange 8)).map
      (fun (ys, rem) => (ys.map Fin.val, rem.map Fin.val)) := by
  decide

theorem stSub6_eq_subsetsWithRem :
    stSub6 = (subsetsWithRem 2 (List.finRange 8)).map
      (fun (ys, rem) => (ys.map Fin.val, rem.map Fin.val)) := by
  decide

theorem stK1_eq_finRange :
    stK1 = (List.finRange 8).map (fun r0 => (r0.val, ((List.finRange 8).erase r0).map Fin.val)) := by
  decide

theorem subsetsWithRem_self : ∀ (xs : List (Fin 8)), subsetsWithRem xs.length xs = [(xs, [])]
  | [] => rfl
  | x :: xs => by
    have ih := subsetsWithRem_self xs
    have hgt : subsetsWithRem (xs.length + 1) xs = [] := by
      clear ih
      suffices h : ∀ (k : Nat) (ys : List (Fin 8)), ys.length < k → subsetsWithRem k ys = [] by
        exact h (xs.length + 1) xs (Nat.lt_succ_self _)
      intro k ys hlt
      induction ys generalizing k with
      | nil => cases k with | zero => simp at hlt | succ k' => rfl
      | cons y ys' ihy =>
        cases k with
        | zero => simp at hlt
        | succ k' =>
          simp only [List.length_cons] at hlt
          simp only [subsetsWithRem, ihy k' (by omega), ihy (k' + 1) (by omega), List.map_nil, List.append_nil]
    simp only [List.length_cons, subsetsWithRem, ih, hgt, List.map_cons, List.map_nil, List.append_nil]

/- ========================================================================= -/
/- 2. Subset-Sum Combinators & `subsetsWithRem` Bridges                      -/
/- ========================================================================= -/

def sumSubs2_4 (s : List Nat) (f : Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d] => f a b c d + f a c b d + f a d b c + f b c a d + f b d a c + f c d a b
  | _ => 0

def sumUnordPairs2_4 (s : List Nat) (f : Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d] => f a b c d + f a c b d + f a d b c
  | _ => 0

def sumSubs1_6 (s : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d, e, g] =>
    f a b c d e g + f b a c d e g + f c a b d e g + f d a b c e g + f e a b c d g + f g a b c d e
  | _ => 0

def sumSubs2_6 (s : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d, e, g] =>
    f a b c d e g + f a c b d e g + f a d b c e g + f a e b c d g + f a g b c d e +
    f b c a d e g + f b d a c e g + f b e a c d g + f b g a c d e +
    f c d a b e g + f c e a b d g + f c g a b d e +
    f d e a b c g + f d g a b c e +
    f e g a b c d
  | _ => 0

def sumSubs3_6 (s : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d, e, g] =>
    f a b c d e g + f a b d c e g + f a b e c d g + f a b g c d e +
    f a c d b e g + f a c e b d g + f a c g b d e +
    f a d e b c g + f a d g b c e + f a e g b c d +
    f b c d a e g + f b c e a d g + f b c g a d e +
    f b d e a c g + f b d g a c e + f b e g a c d +
    f c d e a b g + f c d g a b e + f c e g a b d +
    f d e g a b c
  | _ => 0

def sumUnord3_6 (s : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d, e, g] =>
    f a b c d e g + f a b d c e g + f a b e c d g + f a b g c d e +
    f a c d b e g + f a c e b d g + f a c g b d e +
    f a d e b c g + f a d g b c e + f a e g b c d
  | _ => 0

def sumSubs1_7 (s : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d, e, g, h] =>
    f a b c d e g h + f b a c d e g h + f c a b d e g h + f d a b c e g h +
    f e a b c d g h + f g a b c d e h + f h a b c d e g
  | _ => 0

def sumSubs3_7 (s : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d, e, g, h] =>
    f a b c d e g h + f a b d c e g h + f a b e c d g h + f a b g c d e h + f a b h c d e g +
    f a c d b e g h + f a c e b d g h + f a c g b d e h + f a c h b d e g +
    f a d e b c g h + f a d g b c e h + f a d h b c e g +
    f a e g b c d h + f a e h b c d g + f a g h b c d e +
    f b c d a e g h + f b c e a d g h + f b c g a d e h + f b c h a d e g +
    f b d e a c g h + f b d g a c e h + f b d h a c e g +
    f b e g a c d h + f b e h a c d g + f b g h a c d e +
    f c d e a b g h + f c d g a b e h + f c d h a b e g +
    f c e g a b d h + f c e h a b d g + f c g h a b d e +
    f d e g a b c h + f d e h a b c g + f d g h a b c e +
    f e g h a b c d
  | _ => 0

theorem sumSubs2_4_eq_unord (s : List Nat) (f : Nat → Nat → Nat → Nat → Int)
    (hsymm : ∀ x0 x1 y0 y1, f x0 x1 y0 y1 = f y0 y1 x0 x1) :
    sumSubs2_4 s f = 2 * sumUnordPairs2_4 s f := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [sumSubs2_4, sumUnordPairs2_4]
    rw [hsymm b c a d, hsymm b d a c, hsymm c d a b]
    omega
  · rfl

theorem sumSubs3_6_eq_unord (s : List Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Int)
    (hsymm : ∀ x0 x1 x2 y0 y1 y2, f x0 x1 x2 y0 y1 y2 = f y0 y1 y2 x0 x1 x2) :
    sumSubs3_6 s f = 2 * sumUnord3_6 s f := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
  any_goals rfl
  simp only [sumSubs3_6, sumUnord3_6]
  rw [hsymm b c d a e g, hsymm b c e a d g, hsymm b c g a d e,
      hsymm b d e a c g, hsymm b d g a c e, hsymm b e g a c d,
      hsymm c d e a b g, hsymm c d g a b e, hsymm c e g a b d,
      hsymm d e g a b c]
  omega

theorem sumList_subsetsWithRem_2_4 (rem : List (Fin 8)) (hlen : rem.length = 4)
    (fn : Nat → Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 2 rem) (fun (ys, zs) =>
      match ys, zs with
      | [x0, x1], [y0, y1] => fn x0.val x1.val y0.val y1.val
      | _, _ => 0) = sumSubs2_4 (rem.map Fin.val) fn := by
  rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs2_4]; omega

theorem sumList_subsetsWithRem_1_6 (rem : List (Fin 8)) (hlen : rem.length = 6)
    (fn : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 1 rem) (fun (ds, r5) =>
      match ds, r5 with
      | [x0], [u0, u1, u2, u3, u4] => fn x0.val u0.val u1.val u2.val u3.val u4.val
      | _, _ => 0) = sumSubs1_6 (rem.map Fin.val) fn := by
  rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs1_6]; omega

theorem sumList_subsetsWithRem_2_6 (rem : List (Fin 8)) (hlen : rem.length = 6)
    (fn : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 2 rem) (fun (ys, r4) =>
      match ys, r4 with
      | [y0, y1], [x0, x1, x2, x3] => fn y0.val y1.val x0.val x1.val x2.val x3.val
      | _, _ => 0) = sumSubs2_6 (rem.map Fin.val) fn := by
  rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs2_6]; omega

theorem sumList_subsetsWithRem_3_6 (rem : List (Fin 8)) (hlen : rem.length = 6)
    (fn : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 3 rem) (fun (ys, r3) =>
      match ys, r3 with
      | [x0, x1, x2], [y0, y1, y2] => fn x0.val x1.val x2.val y0.val y1.val y2.val
      | _, _ => 0) = sumSubs3_6 (rem.map Fin.val) fn := by
  rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs3_6]; omega

theorem sumList_subsetsWithRem_1_7 (rem : List (Fin 8)) (hlen : rem.length = 7)
    (fn : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 1 rem) (fun (ds, r6) =>
      match ds, r6 with
      | [x0], [u0, u1, u2, u3, u4, u5] => fn x0.val u0.val u1.val u2.val u3.val u4.val u5.val
      | _, _ => 0) = sumSubs1_7 (rem.map Fin.val) fn := by
  rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨h, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs1_7]; omega

theorem sumList_subsetsWithRem_3_7 (rem : List (Fin 8)) (hlen : rem.length = 7)
    (fn : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumList (subsetsWithRem 3 rem) (fun (ys, r4) =>
      match ys, r4 with
      | [y0, y1, y2], [x0, x1, x2, x3] => fn y0.val y1.val y2.val x0.val x1.val x2.val x3.val
      | _, _ => 0) = sumSubs3_7 (rem.map Fin.val) fn := by
  rcases rem with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨h, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp [subsetsWithRem, sumList, sumSubs3_7]; omega

/- ========================================================================= -/
/- 3. `mkGMat` & `inducedCodeLen` / `sigKey` Bridges                         -/
/- ========================================================================= -/

def gMatFn (code : Nat) : Nat → Nat → Bool := (mkGMat code).get

theorem gMatFn_eq_hostAdj8 (code : Nat) (u v : Fin 8) :
    gMatFn code u.val v.val = hostAdj8 code u v := by
  exact mkGMat_get code u.val v.val u.isLt v.isLt

theorem addPairsLt_acc_add {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (verts : List (Fin n)) (j : Nat) :
    ∀ (k acc c : Nat),
      addPairsLt z0 adj verts j k (acc + c) = addPairsLt z0 adj verts j k acc + c
  | 0, _, _ => rfl
  | k + 1, acc, c => by
    simp only [addPairsLt]
    split
    · rw [Nat.add_right_comm, addPairsLt_acc_add z0 adj verts j k _ c]
    · exact addPairsLt_acc_add z0 adj verts j k acc c

theorem addPairsLt_step {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (verts : List (Fin n)) (j k acc : Nat) :
    addPairsLt z0 adj verts j (k + 1) acc =
      addPairsLt z0 adj verts j k acc +
        (if adj (nthDef z0 verts k) (nthDef z0 verts j) then 2 ^ pairBit k j else 0) := by
  simp only [addPairsLt]
  split
  · rfl
  · rfl

theorem addPairsLt_zero {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (verts : List (Fin n)) (j acc : Nat) :
    addPairsLt z0 adj verts j 0 acc = acc := rfl

private theorem addPairsLt_step_lt {n : Nat} (z0 : Fin n) (adj : Fin n → Fin n → Bool)
    (verts : List (Fin n)) {j k : Nat} (acc : Nat) (hkj : k < j) :
    addPairsLt z0 adj verts j (k + 1) acc =
      addPairsLt z0 adj verts j k acc +
        (if adj (nthDef z0 verts k) (nthDef z0 verts j) then 2 ^ (j * (j - 1) / 2 + k) else 0) := by
  rw [addPairsLt_step, pairBit_of_lt hkj]

private theorem div_two_pow_add_lt (a hi pow : Nat) (ha : a < 2 ^ pow) :
    (a + 2 ^ pow * hi) >>> pow = hi := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos pow),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem bool_ite_nat {b : Bool} {d : Decidable (b = true)} (k : Nat) :
    @ite Nat (b = true) d k 0 = k * b.toNat := by
  cases d with
  | isFalse h => cases b; simp; exact absurd rfl h
  | isTrue h => subst h; simp

private theorem addPairsLt_1 (z0 : Fin 8) (adj : Fin 8 → Fin 8 → Bool) (vs : List (Fin 8)) (acc : Nat) :
    addPairsLt z0 adj vs 1 1 acc = acc + (if adj (nthDef z0 vs 0) (nthDef z0 vs 1) then 1 else 0) := by
  rw [addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_zero]

private theorem addPairsLt_2 (z0 : Fin 8) (adj : Fin 8 → Fin 8 → Bool) (vs : List (Fin 8)) (acc : Nat) :
    addPairsLt z0 adj vs 2 2 acc =
      acc + (if adj (nthDef z0 vs 0) (nthDef z0 vs 2) then 2 else 0) +
        (if adj (nthDef z0 vs 1) (nthDef z0 vs 2) then 4 else 0) := by
  rw [addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_zero]

private theorem addPairsLt_3 (z0 : Fin 8) (adj : Fin 8 → Fin 8 → Bool) (vs : List (Fin 8)) (acc : Nat) :
    addPairsLt z0 adj vs 3 3 acc =
      acc + (if adj (nthDef z0 vs 0) (nthDef z0 vs 3) then 8 else 0) +
        (if adj (nthDef z0 vs 1) (nthDef z0 vs 3) then 16 else 0) +
        (if adj (nthDef z0 vs 2) (nthDef z0 vs 3) then 32 else 0) := by
  rw [addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide),
      addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_zero]

private theorem addPairsLt_4 (z0 : Fin 8) (adj : Fin 8 → Fin 8 → Bool) (vs : List (Fin 8)) (acc : Nat) :
    addPairsLt z0 adj vs 4 4 acc =
      acc + (if adj (nthDef z0 vs 0) (nthDef z0 vs 4) then 64 else 0) +
        (if adj (nthDef z0 vs 1) (nthDef z0 vs 4) then 128 else 0) +
        (if adj (nthDef z0 vs 2) (nthDef z0 vs 4) then 256 else 0) +
        (if adj (nthDef z0 vs 3) (nthDef z0 vs 4) then 512 else 0) := by
  rw [addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide),
      addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_zero]

private theorem addPairsLt_5 (z0 : Fin 8) (adj : Fin 8 → Fin 8 → Bool) (vs : List (Fin 8)) (acc : Nat) :
    addPairsLt z0 adj vs 5 5 acc =
      acc + (if adj (nthDef z0 vs 0) (nthDef z0 vs 5) then 1024 else 0) +
        (if adj (nthDef z0 vs 1) (nthDef z0 vs 5) then 2048 else 0) +
        (if adj (nthDef z0 vs 2) (nthDef z0 vs 5) then 4096 else 0) +
        (if adj (nthDef z0 vs 3) (nthDef z0 vs 5) then 8192 else 0) +
        (if adj (nthDef z0 vs 4) (nthDef z0 vs 5) then 16384 else 0) := by
  rw [addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide),
      addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide),
      addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_zero]

private theorem addPairsLt_6 (z0 : Fin 8) (adj : Fin 8 → Fin 8 → Bool) (vs : List (Fin 8)) (acc : Nat) :
    addPairsLt z0 adj vs 6 6 acc =
      acc + (if adj (nthDef z0 vs 0) (nthDef z0 vs 6) then 32768 else 0) +
        (if adj (nthDef z0 vs 1) (nthDef z0 vs 6) then 65536 else 0) +
        (if adj (nthDef z0 vs 2) (nthDef z0 vs 6) then 131072 else 0) +
        (if adj (nthDef z0 vs 3) (nthDef z0 vs 6) then 262144 else 0) +
        (if adj (nthDef z0 vs 4) (nthDef z0 vs 6) then 524288 else 0) +
        (if adj (nthDef z0 vs 5) (nthDef z0 vs 6) then 1048576 else 0) := by
  rw [addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide),
      addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide),
      addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_step_lt z0 adj vs acc (by decide), addPairsLt_zero]

theorem inducedCodeLen_2_eq (code : Nat) (r0 r1 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] 2 =
      (if gMatFn code r0.val r1.val then 1 else 0) := by
  change addPairsLt ⟨0, by decide⟩ (hostAdj8 code) [r0, r1] 1 1 0 = _
  rw [addPairsLt_1]
  simp only [bool_ite_nat]
  simp only [nthDef, gMatFn_eq_hostAdj8, Nat.zero_add]

theorem inducedCodeLen_3_shift1 (code : Nat) (r0 r1 y0 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, y0] 3 >>> 1 =
      codeExt1 (gMatFn code) r0.val r1.val y0.val := by
  have hind : inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, y0] 3 =
      (if hostAdj8 code r0 r1 then 1 else 0) +
      2 * codeExt1 (gMatFn code) r0.val r1.val y0.val := by
    change addPairsLt _ _ _ 2 2 (addPairsLt _ _ _ 1 1 0) = _
    rw [addPairsLt_1, addPairsLt_2]
    simp only [codeExt1, bool_ite_nat]
    simp only [nthDef, gMatFn_eq_hostAdj8]
    omega
  have hb0 : (if hostAdj8 code r0 r1 then 1 else 0) < 2 ^ 1 := by split <;> decide
  rw [hind, show (2 : Nat) = 2 ^ 1 by rfl, div_two_pow_add_lt _ _ 1 hb0]

theorem inducedCodeLen_4_shift1 (code : Nat) (r0 r1 y0 y1 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, y0, y1] 4 >>> 1 =
      codeExt2 (gMatFn code) r0.val r1.val y0.val y1.val := by
  have hind : inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, y0, y1] 4 =
      (if hostAdj8 code r0 r1 then 1 else 0) +
      2 * codeExt2 (gMatFn code) r0.val r1.val y0.val y1.val := by
    change addPairsLt _ _ _ 3 3 (addPairsLt _ _ _ 2 2 (addPairsLt _ _ _ 1 1 0)) = _
    rw [addPairsLt_1, addPairsLt_2, addPairsLt_3]
    simp only [codeExt2, bool_ite_nat]
    simp only [nthDef, gMatFn_eq_hostAdj8]
    omega
  have hb0 : (if hostAdj8 code r0 r1 then 1 else 0) < 2 ^ 1 := by split <;> decide
  rw [hind, show (2 : Nat) = 2 ^ 1 by rfl, div_two_pow_add_lt _ _ 1 hb0]

theorem inducedCodeLen_5_shift1 (code : Nat) (r0 r1 y0 y1 y2 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, y0, y1, y2] 5 >>> 1 =
      codeExt3 (gMatFn code) r0.val r1.val y0.val y1.val y2.val := by
  have hind : inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, y0, y1, y2] 5 =
      (if hostAdj8 code r0 r1 then 1 else 0) +
      2 * codeExt3 (gMatFn code) r0.val r1.val y0.val y1.val y2.val := by
    change addPairsLt _ _ _ 4 4 (addPairsLt _ _ _ 3 3 (addPairsLt _ _ _ 2 2 (addPairsLt _ _ _ 1 1 0))) = _
    rw [addPairsLt_1, addPairsLt_2, addPairsLt_3, addPairsLt_4]
    simp only [codeExt3, bool_ite_nat]
    simp only [nthDef, gMatFn_eq_hostAdj8]
    omega
  have hb0 : (if hostAdj8 code r0 r1 then 1 else 0) < 2 ^ 1 := by split <;> decide
  rw [hind, show (2 : Nat) = 2 ^ 1 by rfl, div_two_pow_add_lt _ _ 1 hb0]

theorem inducedCodeLen_k1_4_eq (code : Nat) (r0 y0 y1 y2 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, y0, y1, y2] 4 =
      codeK1Ext3 (gMatFn code) r0.val y0.val y1.val y2.val := by
  change addPairsLt _ _ _ 3 3 (addPairsLt _ _ _ 2 2 (addPairsLt _ _ _ 1 1 0)) = _
  rw [addPairsLt_1, addPairsLt_2, addPairsLt_3]
  simp only [codeK1Ext3, bool_ite_nat]
  simp only [nthDef, gMatFn_eq_hostAdj8]
  omega

theorem inducedCodeLen_6_shift6 (code : Nat) (r0 r1 r2 r3 y0 y1 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, y0, y1] 6 >>> 6 =
      extMask4Rev (gMatFn code) [r3.val, r2.val, r1.val, r0.val] y0.val +
      16 * extMask4Rev (gMatFn code) [r3.val, r2.val, r1.val, r0.val] y1.val +
      (if gMatFn code y0.val y1.val then 256 else 0) := by
  have hb0 : inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, y0, y1] 4 < 2 ^ 6 := by
    simpa [show 4 * (4 - 1) / 2 = 6 by decide] using
      inducedCodeLen_lt ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, y0, y1] 4
  have hind : inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, y0, y1] 6 =
      inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, y0, y1] 4 +
      2 ^ 6 * (extMask4Rev (gMatFn code) [r3.val, r2.val, r1.val, r0.val] y0.val +
               16 * extMask4Rev (gMatFn code) [r3.val, r2.val, r1.val, r0.val] y1.val +
               (if gMatFn code y0.val y1.val then 256 else 0)) := by
    change addPairsLt _ _ _ 5 5 (addPairsLt _ _ _ 4 4 (inducedCodeLen _ _ _ 4)) = _
    rw [addPairsLt_4, addPairsLt_5]
    simp only [extMask4Rev, bool_ite_nat]
    simp only [nthDef, gMatFn_eq_hostAdj8]
    omega
  rw [hind, div_two_pow_add_lt _ _ 6 hb0]

theorem inducedCodeLen_7_shift15 (code : Nat) (r0 r1 r2 r3 r4 r5 y0 : Fin 8) :
    inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, r4, r5, y0] 7 >>> 15 =
      extMask6Rev (gMatFn code) [r5.val, r4.val, r3.val, r2.val, r1.val, r0.val] y0.val := by
  have hb0 : inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, r4, r5, y0] 6 < 2 ^ 15 := by
    simpa [show 6 * (6 - 1) / 2 = 15 by decide] using
      inducedCodeLen_lt ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, r4, r5, y0] 6
  have hind : inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, r4, r5, y0] 7 =
      inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, r2, r3, r4, r5, y0] 6 +
      2 ^ 15 * extMask6Rev (gMatFn code) [r5.val, r4.val, r3.val, r2.val, r1.val, r0.val] y0.val := by
    change addPairsLt _ _ _ 6 6 (inducedCodeLen _ _ _ 6) = _
    rw [addPairsLt_6]
    simp only [extMask6Rev, bool_ite_nat]
    simp only [nthDef, gMatFn_eq_hostAdj8]
    omega
  rw [hind, div_two_pow_add_lt _ _ 15 hb0]

private theorem sumNatRange_1 (f : Nat → Nat) : sumNatRange 1 f = f 0 := by
  simp [sumNatRange, show List.range 1 = [0] by decide, Nat.zero_add]
private theorem sumNatRange_2 (f : Nat → Nat) : sumNatRange 2 f = f 0 + f 1 := by
  simp [sumNatRange, show List.range 2 = [0, 1] by decide, Nat.zero_add]
private theorem sumNatRange_6 (f : Nat → Nat) : sumNatRange 6 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [sumNatRange, show List.range 6 = [0, 1, 2, 3, 4, 5] by decide, Nat.zero_add]
private theorem sumNatRange_7 (f : Nat → Nat) : sumNatRange 7 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [sumNatRange, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide, Nat.zero_add]
private theorem sumNatRangeFrom_1_7 (f : Nat → Nat) :
    sumNatRangeFrom 1 7 f = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [sumNatRangeFrom, show List.range (7 - 1) = [0, 1, 2, 3, 4, 5] by decide, Nat.zero_add]
private theorem sumNatRangeFrom_2_6 (f : Nat → Nat) :
    sumNatRangeFrom 2 6 f = f 2 + f 3 + f 4 + f 5 := by
  simp [sumNatRangeFrom, show List.range (6 - 2) = [0, 1, 2, 3] by decide, Nat.zero_add]
private theorem sumNatRangeFrom_2_7 (f : Nat → Nat) :
    sumNatRangeFrom 2 7 f = f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [sumNatRangeFrom, show List.range (7 - 2) = [0, 1, 2, 3, 4] by decide, Nat.zero_add]

private theorem hsh0_eq {b : Bool} {d : Decidable (b = true)} :
    @ite Nat (b = true) d (1 <<< 0) 0 = b.toNat := by
  cases d with
  | isFalse h => cases b; simp; exact absurd rfl h
  | isTrue h => subst h; simp
private theorem hsh1_eq {b : Bool} {d : Decidable (b = true)} :
    @ite Nat (b = true) d (1 <<< 1) 0 = 2 * b.toNat := by
  cases d with
  | isFalse h => cases b; simp; exact absurd rfl h
  | isTrue h => subst h; simp
private theorem hbn_eq {b : Bool} {d : Decidable (b = true)} :
    @ite Nat (b = true) d 1 0 = b.toNat := by
  cases d with
  | isFalse h => cases b; simp; exact absurd rfl h
  | isTrue h => subst h; simp
private theorem boolNat_eq_toNat (b : Bool) : boolNat b = b.toNat := by
  cases b <;> rfl

theorem sigKey_1_7_eq (code : Nat) (r0 v1 v2 v3 v4 v5 v6 : Fin 8) :
    sigKey 1 7 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, v1, v2, v3, v4, v5, v6] 7) =
      sigKey1_7 (gMatFn code) r0.val v1.val v2.val v3.val v4.val v5.val v6.val := by
  have hab : ∀ a b, a < 7 → b < 7 →
      adjBit (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, v1, v2, v3, v4, v5, v6] 7) a b =
        hostAdj8 code (nthDef ⟨0, by decide⟩ [r0, v1, v2, v3, v4, v5, v6] a)
                      (nthDef ⟨0, by decide⟩ [r0, v1, v2, v3, v4, v5, v6] b) :=
    fun a b ha hb => adjBit_inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code)
      (hostAdj8_irrefl code) (hostAdj8_symm code) [r0, v1, v2, v3, v4, v5, v6] 7 a b ha hb
  have hir : ∀ u : Fin 8, hostAdj8 code u u = false := hostAdj8_irrefl code
  have hsy : ∀ u v : Fin 8, hostAdj8 code u v = hostAdj8 code v u := hostAdj8_symm code
  have hr6 : List.range (7 - 1) = [0, 1, 2, 3, 4, 5] := by decide
  simp only [sigKey, sigKey1_7]
  rw [hr6]
  simp only [List.map_cons, List.map_nil, Nat.add_zero]
  simp only [sumNatRange_1, sumNatRange_7, sumNatRangeFrom_1_7,
             hab 1 0 (by decide) (by decide), hab 2 0 (by decide) (by decide),
             hab 3 0 (by decide) (by decide), hab 4 0 (by decide) (by decide),
             hab 5 0 (by decide) (by decide), hab 6 0 (by decide) (by decide),
             hab 1 1 (by decide) (by decide), hab 1 2 (by decide) (by decide),
             hab 1 3 (by decide) (by decide), hab 1 4 (by decide) (by decide),
             hab 1 5 (by decide) (by decide), hab 1 6 (by decide) (by decide),
             hab 2 1 (by decide) (by decide), hab 2 2 (by decide) (by decide),
             hab 2 3 (by decide) (by decide), hab 2 4 (by decide) (by decide),
             hab 2 5 (by decide) (by decide), hab 2 6 (by decide) (by decide),
             hab 3 1 (by decide) (by decide), hab 3 2 (by decide) (by decide),
             hab 3 3 (by decide) (by decide), hab 3 4 (by decide) (by decide),
             hab 3 5 (by decide) (by decide), hab 3 6 (by decide) (by decide),
             hab 4 1 (by decide) (by decide), hab 4 2 (by decide) (by decide),
             hab 4 3 (by decide) (by decide), hab 4 4 (by decide) (by decide),
             hab 4 5 (by decide) (by decide), hab 4 6 (by decide) (by decide),
             hab 5 1 (by decide) (by decide), hab 5 2 (by decide) (by decide),
             hab 5 3 (by decide) (by decide), hab 5 4 (by decide) (by decide),
             hab 5 5 (by decide) (by decide), hab 5 6 (by decide) (by decide),
             hab 6 1 (by decide) (by decide), hab 6 2 (by decide) (by decide),
             hab 6 3 (by decide) (by decide), hab 6 4 (by decide) (by decide),
             hab 6 5 (by decide) (by decide), hab 6 6 (by decide) (by decide),
             nthDef, hir, Bool.false_eq_true, ↓reduceIte,
             hsh0_eq, hbn_eq, boolNat_eq_toNat, Bool.toNat_false, gMatFn_eq_hostAdj8,
             hsy v2 v1, hsy v3 v1, hsy v4 v1, hsy v5 v1, hsy v6 v1,
             hsy v3 v2, hsy v4 v2, hsy v5 v2, hsy v6 v2,
             hsy v4 v3, hsy v5 v3, hsy v6 v3,
             hsy v5 v4, hsy v6 v4, hsy v6 v5,
             Nat.add_zero, Nat.zero_add, Nat.add_assoc]

theorem sigKey_2_6_eq (code : Nat) (r0 r1 v2 v3 v4 v5 : Fin 8) :
    sigKey 2 6 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, v2, v3, v4, v5] 6) =
      sigKey2_6 (gMatFn code) r0.val r1.val v2.val v3.val v4.val v5.val := by
  have hab : ∀ a b, a < 6 → b < 6 →
      adjBit (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, v2, v3, v4, v5] 6) a b =
        hostAdj8 code (nthDef ⟨0, by decide⟩ [r0, r1, v2, v3, v4, v5] a)
                      (nthDef ⟨0, by decide⟩ [r0, r1, v2, v3, v4, v5] b) :=
    fun a b ha hb => adjBit_inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code)
      (hostAdj8_irrefl code) (hostAdj8_symm code) [r0, r1, v2, v3, v4, v5] 6 a b ha hb
  have hir : ∀ u : Fin 8, hostAdj8 code u u = false := hostAdj8_irrefl code
  have hsy : ∀ u v : Fin 8, hostAdj8 code u v = hostAdj8 code v u := hostAdj8_symm code
  have hr4 : List.range (6 - 2) = [0, 1, 2, 3] := by decide
  simp only [sigKey, sigKey2_6]
  rw [hr4]
  simp only [List.map_cons, List.map_nil]
  simp only [sumNatRange_2, sumNatRange_6, sumNatRangeFrom_2_6,
             hab 2 0 (by decide) (by decide), hab 2 1 (by decide) (by decide),
             hab 3 0 (by decide) (by decide), hab 3 1 (by decide) (by decide),
             hab 4 0 (by decide) (by decide), hab 4 1 (by decide) (by decide),
             hab 5 0 (by decide) (by decide), hab 5 1 (by decide) (by decide),
             hab 2 2 (by decide) (by decide), hab 2 3 (by decide) (by decide),
             hab 2 4 (by decide) (by decide), hab 2 5 (by decide) (by decide),
             hab 3 2 (by decide) (by decide), hab 3 3 (by decide) (by decide),
             hab 3 4 (by decide) (by decide), hab 3 5 (by decide) (by decide),
             hab 4 2 (by decide) (by decide), hab 4 3 (by decide) (by decide),
             hab 4 4 (by decide) (by decide), hab 4 5 (by decide) (by decide),
             hab 5 2 (by decide) (by decide), hab 5 3 (by decide) (by decide),
             hab 5 4 (by decide) (by decide), hab 5 5 (by decide) (by decide),
             nthDef, hir, Bool.false_eq_true, ↓reduceIte,
             hsh0_eq, hsh1_eq, hbn_eq, boolNat_eq_toNat, Bool.toNat_false, gMatFn_eq_hostAdj8,
             hsy v3 v2, hsy v4 v2, hsy v5 v2, hsy v4 v3, hsy v5 v3, hsy v5 v4,
             Nat.add_zero, Nat.zero_add, Nat.add_assoc]

theorem sigKey_2_7_eq (code : Nat) (r0 r1 v2 v3 v4 v5 v6 : Fin 8) :
    sigKey 2 7 (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, v2, v3, v4, v5, v6] 7) =
      sigKey2_7 (gMatFn code) r0.val r1.val v2.val v3.val v4.val v5.val v6.val := by
  have hab : ∀ a b, a < 7 → b < 7 →
      adjBit (inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code) [r0, r1, v2, v3, v4, v5, v6] 7) a b =
        hostAdj8 code (nthDef ⟨0, by decide⟩ [r0, r1, v2, v3, v4, v5, v6] a)
                      (nthDef ⟨0, by decide⟩ [r0, r1, v2, v3, v4, v5, v6] b) :=
    fun a b ha hb => adjBit_inducedCodeLen ⟨0, by decide⟩ (hostAdj8 code)
      (hostAdj8_irrefl code) (hostAdj8_symm code) [r0, r1, v2, v3, v4, v5, v6] 7 a b ha hb
  have hir : ∀ u : Fin 8, hostAdj8 code u u = false := hostAdj8_irrefl code
  have hsy : ∀ u v : Fin 8, hostAdj8 code u v = hostAdj8 code v u := hostAdj8_symm code
  have hr5 : List.range (7 - 2) = [0, 1, 2, 3, 4] := by decide
  simp only [sigKey, sigKey2_7]
  rw [hr5]
  simp only [List.map_cons, List.map_nil]
  simp only [sumNatRange_2, sumNatRange_7, sumNatRangeFrom_2_7,
             hab 2 0 (by decide) (by decide), hab 2 1 (by decide) (by decide),
             hab 3 0 (by decide) (by decide), hab 3 1 (by decide) (by decide),
             hab 4 0 (by decide) (by decide), hab 4 1 (by decide) (by decide),
             hab 5 0 (by decide) (by decide), hab 5 1 (by decide) (by decide),
             hab 6 0 (by decide) (by decide), hab 6 1 (by decide) (by decide),
             hab 2 2 (by decide) (by decide), hab 2 3 (by decide) (by decide),
             hab 2 4 (by decide) (by decide), hab 2 5 (by decide) (by decide),
             hab 2 6 (by decide) (by decide),
             hab 3 2 (by decide) (by decide), hab 3 3 (by decide) (by decide),
             hab 3 4 (by decide) (by decide), hab 3 5 (by decide) (by decide),
             hab 3 6 (by decide) (by decide),
             hab 4 2 (by decide) (by decide), hab 4 3 (by decide) (by decide),
             hab 4 4 (by decide) (by decide), hab 4 5 (by decide) (by decide),
             hab 4 6 (by decide) (by decide),
             hab 5 2 (by decide) (by decide), hab 5 3 (by decide) (by decide),
             hab 5 4 (by decide) (by decide), hab 5 5 (by decide) (by decide),
             hab 5 6 (by decide) (by decide),
             hab 6 2 (by decide) (by decide), hab 6 3 (by decide) (by decide),
             hab 6 4 (by decide) (by decide), hab 6 5 (by decide) (by decide),
             hab 6 6 (by decide) (by decide),
             nthDef, hir, Bool.false_eq_true, ↓reduceIte,
             hsh0_eq, hsh1_eq, hbn_eq, boolNat_eq_toNat, Bool.toNat_false, gMatFn_eq_hostAdj8,
             hsy v3 v2, hsy v4 v2, hsy v5 v2, hsy v6 v2,
             hsy v4 v3, hsy v5 v3, hsy v6 v3,
             hsy v5 v4, hsy v6 v4, hsy v6 v5,
             Nat.add_zero, Nat.zero_add, Nat.add_assoc]

/- ========================================================================= -/
/- 4. `fastRoleGapSum` ↔ `gap*` Bridges                                      -/
/- ========================================================================= -/

theorem gapD1_Vdeg_eq (code : Nat) (r0 x0 : Fin 8) :
    fastRoleGapSum .V_deg (hostAdj8 code) r0 r0 [x0] =
      gapD1 false (gMatFn code) r0.val r0.val x0.val := by
  simp only [fastRoleGapSum, gapD1, boolToInt, boolInt, Bool.or_self, gMatFn_eq_hostAdj8]
  split <;> simp

theorem gapD1_Creg_eq (code : Nat) (r0 r1 x0 : Fin 8) :
    fastRoleGapSum .C_reg (hostAdj8 code) r0 r1 [x0] =
      gapD1 true (gMatFn code) r0.val r1.val x0.val := by
  simp only [fastRoleGapSum, gapD1, boolToInt, boolInt, gMatFn_eq_hostAdj8]
  split <;> simp <;> omega

theorem gapD1_Nreg_eq (code : Nat) (r0 r1 x0 : Fin 8) :
    fastRoleGapSum .N_reg (hostAdj8 code) r0 r1 [x0] =
      gapD1 false (gMatFn code) r0.val r1.val x0.val := by
  simp only [fastRoleGapSum, gapD1, boolToInt, boolInt, gMatFn_eq_hostAdj8]
  split <;> simp

theorem gapC_hom_eq (code : Nat) (r0 r1 x0 x1 : Fin 8) :
    fastRoleGapSum .C_hom (hostAdj8 code) r0 r1 [x0, x1] =
      gapC_hom (gMatFn code) r0.val r1.val x0.val x1.val := by
  simp only [fastRoleGapSum, gapC_hom, boolToInt, boolInt, gMatFn_eq_hostAdj8]

theorem gapC_shr_u_eq (code : Nat) (r0 r1 x0 x1 x2 : Fin 8) :
    fastRoleGapSum .C_shr_u (hostAdj8 code) r0 r1 [x0, x1, x2] =
      gapC_shr_u (gMatFn code) r0.val r1.val x0.val x1.val x2.val := by
  simp only [fastRoleGapSum, gapC_shr_u, boolToInt, boolInt, gMatFn_eq_hostAdj8]

theorem gapC_shr_w_eq (code : Nat) (r0 r1 x0 x1 x2 : Fin 8) :
    fastRoleGapSum .C_shr_w (hostAdj8 code) r0 r1 [x0, x1, x2] =
      gapC_shr_u (gMatFn code) r1.val r0.val x0.val x1.val x2.val := by
  simp only [fastRoleGapSum, gapC_shr_u, boolToInt, boolInt, gMatFn_eq_hostAdj8]

private theorem int_mul_add6 (k a1 a2 a3 a4 a5 a6 : Int) :
    k * (a1 + a2 + a3 + a4 + a5 + a6) =
      k * a1 + k * a2 + k * a3 + k * a4 + k * a5 + k * a6 := by
  simp only [Int.mul_add]

theorem gapC_shr_sym_eq (code : Nat) (r0 r1 x0 x1 x2 x3 : Fin 8) :
    fastRoleGapSum .C_shr_sym (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
      gapC_shr_sym (gMatFn code) r0.val r1.val x0.val x1.val x2.val x3.val := by
  simp only [fastRoleGapSum, fastGapPair4, fast4DSum4, gapC_shr_sym, gap4PairSum,
             boolToInt, boolInt, gMatFn_eq_hostAdj8, int_mul_add6]

theorem gapN_pad_eq (code : Nat) (r0 r1 x0 x1 x2 x3 : Fin 8) :
    fastRoleGapSum .N_pad (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
      gapN_pad (gMatFn code) r0.val r1.val x0.val x1.val x2.val x3.val := by
  simp only [fastRoleGapSum, fastGapPair4, fast4DSum4, gapN_pad, gap4PairSum,
             boolToInt, boolInt, gMatFn_eq_hostAdj8, int_mul_add6]

theorem gapE_mu1_eq (code : Nat) (r0 r1 x0 x1 x2 x3 : Fin 8) :
    fastRoleGapSum .E_mu1 (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
      gapE_mu true (gMatFn code) r0.val r1.val x0.val x1.val x2.val x3.val := by
  simp only [fastRoleGapSum, fastGapPair4, fast4DSum4, gapE_mu, gap4PairSum,
             boolToInt, boolInt, gMatFn_eq_hostAdj8, int_mul_add6, ↓reduceIte]

theorem gapE_mu2_eq (code : Nat) (r0 r1 x0 x1 x2 x3 : Fin 8) :
    fastRoleGapSum .E_mu2 (hostAdj8 code) r0 r1 [x0, x1, x2, x3] =
      gapE_mu false (gMatFn code) r0.val r1.val x0.val x1.val x2.val x3.val := by
  simp only [fastRoleGapSum, fastGapPair4, fast4DSum4, gapE_mu, gap4PairSum,
             boolToInt, boolInt, gMatFn_eq_hostAdj8, int_mul_add6, Bool.false_eq_true, ↓reduceIte]

theorem gapV_pad_eq (code : Nat) (r0 x0 x1 x2 x3 : Fin 8) :
    fastRoleGapSum .V_pad (hostAdj8 code) r0 r0 [x0, x1, x2, x3] =
      gapV_pad (gMatFn code) r0.val x0.val x1.val x2.val x3.val := by
  simp only [fastRoleGapSum, fastGapPair4, fast4DSum4, gapV_pad, gap4PairSum,
             boolToInt, boolInt, gMatFn_eq_hostAdj8, int_mul_add6]

/- ========================================================================= -/
/- 5. Structural Soundness & Completeness of `matchFirstRootRev`             -/
/- ========================================================================= -/

private theorem revMatchOk_iff (g : Nat → Nat → Bool) (v reqMask : Nat) :
    ∀ (revRoots : List Nat),
      revMatchOk g v reqMask revRoots (revRoots.length - 1) = true ↔
        ∀ i < revRoots.length, g (nthDef 0 revRoots.reverse i) v = ((reqMask >>> i &&& 1) == 1)
  | [] => by
    simp [revMatchOk]
  | r :: rs => by
    have ih := revMatchOk_iff g v reqMask rs
    have hlen : (r :: rs).length - 1 = rs.length := by simp
    rw [hlen, revMatchOk.eq_2, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · intro ⟨hr, hrs⟩ i hi
      simp only [List.length_cons] at hi
      rw [List.reverse_cons, nthDef_append 0 rs.reverse [r] i, List.length_reverse]
      by_cases hilt : i < rs.length
      · simp only [hilt, ↓reduceIte]
        exact hrs i hilt
      · have hieq : i = rs.length := by omega
        subst hieq
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, nthDef]
        exact hr
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have h0 := h rs.length (by simp)
        rw [List.reverse_cons, nthDef_append 0 rs.reverse [r] rs.length, List.length_reverse] at h0
        simpa [nthDef] using h0
      · have h1 := h i (by simp only [List.length_cons]; omega)
        rw [List.reverse_cons, nthDef_append 0 rs.reverse [r] i, List.length_reverse] at h1
        simpa [hi] using h1

def MatchSeq (g : Nat → Nat → Bool) (remDegs : List (Nat × Nat)) :
    List (Nat × Nat) → List Nat → List Nat → Prop
  | [], _, [] => True
  | (td, reqMask) :: rest, revRoots, v :: vs =>
    (v, td) ∈ remDegs ∧
    (∀ i < revRoots.length, g (nthDef 0 revRoots.reverse i) v = ((reqMask >>> i &&& 1) == 1)) ∧
    MatchSeq g (remDegs.filter (fun p => p.1 != v)) rest (v :: revRoots) vs
  | _, _, _ => False

theorem matchFirstRootRev_sound (g : Nat → Nat → Bool) :
    ∀ (reqs : List (Nat × Nat)) (remDegs : List (Nat × Nat)) (revRoots ans : List Nat),
      matchFirstRootRev g reqs remDegs revRoots revRoots.length = some ans →
      ∃ chosen : List Nat,
        ans = chosen.reverse ++ revRoots ∧ MatchSeq g remDegs reqs revRoots chosen
  | [], remDegs, revRoots, ans, h => by
    rw [matchFirstRootRev.eq_1] at h
    injection h with h'
    exact ⟨[], by simp [h'], trivial⟩
  | (td, reqMask) :: rest, remDegs, revRoots, ans, h => by
    rw [matchFirstRootRev.eq_2] at h
    suffices hgo : ∀ (xs : List (Nat × Nat)),
        (∀ p ∈ xs, p ∈ remDegs) →
        matchFirstGo g td reqMask remDegs revRoots revRoots.length (matchFirstRootRev g rest) xs = some ans →
        ∃ chosen : List Nat,
          ans = chosen.reverse ++ revRoots ∧ MatchSeq g remDegs ((td, reqMask) :: rest) revRoots chosen from
      hgo remDegs (fun _ hp => hp) h
    intro xs hxs hgo
    induction xs with
    | nil =>
      rw [matchFirstGo.eq_1] at hgo
      contradiction
    | cons p xs' ihxs =>
      rcases p with ⟨v, dv⟩
      rw [matchFirstGo.eq_2] at hgo
      by_cases hdv : (dv == td) = true
      · simp only [hdv, ↓reduceIte] at hgo
        by_cases hrev : revMatchOk g v reqMask revRoots (revRoots.length - 1) = true
        · simp only [hrev, ↓reduceIte] at hgo
          cases hrec : matchFirstRootRev g rest (remDegs.filter (fun p => p.1 != v)) (v :: revRoots) (revRoots.length + 1) with
          | some ans' =>
            rw [hrec] at hgo
            injection hgo with hans
            subst hans
            have hrec' : matchFirstRootRev g rest (remDegs.filter (fun p => p.1 != v)) (v :: revRoots) (v :: revRoots).length = some ans' := by
              simpa [List.length_cons] using hrec
            obtain ⟨chosen', hca, hseq⟩ := matchFirstRootRev_sound g rest (remDegs.filter (fun p => p.1 != v)) (v :: revRoots) ans' hrec'
            have hvdv : (v, td) ∈ remDegs := by
              have h1 := beq_iff_eq.mp hdv
              subst h1
              exact hxs (v, dv) (List.Mem.head xs')
            have hrm := (revMatchOk_iff g v reqMask revRoots).mp hrev
            refine ⟨v :: chosen', ?_, hvdv, hrm, hseq⟩
            rw [hca, List.reverse_cons, List.append_assoc]
            rfl
          | none =>
            rw [hrec] at hgo
            exact ihxs (fun q hq => hxs q (List.Mem.tail (v, dv) hq)) hgo
        · simp only [hrev, Bool.false_eq_true, ↓reduceIte] at hgo
          exact ihxs (fun q hq => hxs q (List.Mem.tail (v, dv) hq)) hgo
      · simp only [hdv, Bool.false_eq_true, ↓reduceIte] at hgo
        exact ihxs (fun q hq => hxs q (List.Mem.tail (v, dv) hq)) hgo

theorem matchFirstRootRev_complete (g : Nat → Nat → Bool) :
    ∀ (reqs : List (Nat × Nat)) (remDegs : List (Nat × Nat)) (revRoots chosen : List Nat),
      MatchSeq g remDegs reqs revRoots chosen →
      ∃ ans : List Nat,
        matchFirstRootRev g reqs remDegs revRoots revRoots.length = some ans
  | [], remDegs, revRoots, [], _ => ⟨revRoots, by rw [matchFirstRootRev.eq_1]⟩
  | [], _, _, _ :: _, h => by simp [MatchSeq] at h
  | _ :: _, _, _, [], h => by simp [MatchSeq] at h
  | (td, reqMask) :: rest, remDegs, revRoots, v :: vs, ⟨hv_mem, hv_ok, hrest⟩ => by
    rw [matchFirstRootRev.eq_2]
    obtain ⟨ans', hans'⟩ := matchFirstRootRev_complete g rest (remDegs.filter (fun p => p.1 != v)) (v :: revRoots) vs hrest
    have hans'' : matchFirstRootRev g rest (remDegs.filter (fun p => p.1 != v)) (v :: revRoots) (revRoots.length + 1) = some ans' := by
      simpa [List.length_cons] using hans'
    suffices hgo : ∀ (xs : List (Nat × Nat)), (v, td) ∈ xs →
        ∃ ans, matchFirstGo g td reqMask remDegs revRoots revRoots.length (matchFirstRootRev g rest) xs = some ans from
      hgo remDegs hv_mem
    intro xs hmem
    induction xs with
    | nil => simp at hmem
    | cons p xs' ihxs =>
      rcases p with ⟨u, du⟩
      rw [matchFirstGo.eq_2]
      by_cases heq : (u, du) = (v, td)
      · injection heq with huv hdu
        subst huv; subst hdu
        have hok : revMatchOk g u reqMask revRoots (revRoots.length - 1) = true :=
          (revMatchOk_iff g u reqMask revRoots).mpr hv_ok
        simp [hok, hans'']
      · have hmem' : (v, td) ∈ xs' := (List.mem_cons.mp hmem).resolve_left (Ne.symm heq)
        obtain ⟨ans0, hans0⟩ := ihxs hmem'
        by_cases hdu : (du == td) = true
        · simp only [hdu, ↓reduceIte]
          by_cases hrev : revMatchOk g u reqMask revRoots (revRoots.length - 1) = true
          · simp only [hrev, ↓reduceIte]
            cases hrec : matchFirstRootRev g rest (remDegs.filter (fun p => p.1 != u)) (u :: revRoots) (revRoots.length + 1) with
            | some a => exact ⟨a, rfl⟩
            | none => exact ⟨ans0, hans0⟩
          · simp only [hrev, Bool.false_eq_true, ↓reduceIte]; exact ⟨ans0, hans0⟩
        · simp only [hdu, Bool.false_eq_true, ↓reduceIte]; exact ⟨ans0, hans0⟩

end Erdos128

end
