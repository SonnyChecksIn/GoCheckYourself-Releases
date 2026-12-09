import Php8.PTrie
import Php8.Perm

/-!
# Soundness of the pigeon-byte trie: a positive lookup is a listed code

Sonny, 23 October 2026. Private. lean-php8-instance-001.

`PTrie.lookup t c = true` (PTrie.lean) implies `c ∈ codesFrom t 0`, the list of codes stored in the trie
(`lookup_sound`), for tries whose leaf masks have no bit at a "digit 9" index (`noBad t = true`, a kernel check on
the data).  Nothing about `lookup` is changed: the running kernel checks keep their oracle.  This is what turns a
finite check over the stored codes into a statement about every code (`Inv.lean`).
-/

namespace ENS.Php8

open PTrie

/-! ## Bytes -/

def byteAt (c p : Nat) : Nat := (c >>> (8 * p)) &&& 255

def byteOfDigit (d : Nat) : Nat := if d = 0 then 0 else if d ≤ 8 then 1 <<< (d - 1) else 0

def leafIdx (c : Nat) : Nat := 100 * digit (byteAt c 6) + 10 * digit (byteAt c 7) + digit (byteAt c 8)

theorem byteAt_lt (c p : Nat) : byteAt c p < 256 := by
  unfold byteAt
  exact Nat.and_lt_two_pow _ (by norm_num : (255 : ℕ) < 2 ^ 8)

set_option maxRecDepth 100000 in
/-- the digit of a byte is at most 9 -/
theorem digit_le (b : Nat) (hb : b < 256) : digit b ≤ 9 := by
  revert b; decide +kernel

set_option maxRecDepth 100000 in
/-- a byte with digit `≤ 8` is recovered from its digit -/
theorem byteOfDigit_digit (b : Nat) (hb : b < 256) (h : digit b ≤ 8) : byteOfDigit (digit b) = b := by
  revert b; decide +kernel

/-- Splitting off byte `p`: the low `8(p+1)` bits are the low `8p` bits plus byte `p` shifted into place. -/
theorem byte_split (c p : Nat) :
    c &&& (2 ^ (8 * (p + 1)) - 1) = (c &&& (2 ^ (8 * p) - 1)) ||| (byteAt c p <<< (8 * p)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [byteAt, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, show (255 : ℕ) = 2 ^ 8 - 1 by norm_num]
  by_cases hj : j < 8 * p
  · have h1 : j < 8 * (p + 1) := by omega
    have h2 : ¬ j ≥ 8 * p := by omega
    simp [h1, hj, h2]
  · by_cases hj2 : j < 8 * (p + 1)
    · have h3 : j ≥ 8 * p := by omega
      have h4 : 8 * p + (j - 8 * p) = j := by omega
      have h5 : j - 8 * p < 8 := by omega
      simp [hj2, hj, h3, h4, h5]
    · have h3 : j ≥ 8 * p := by omega
      have h4 : 8 * p + (j - 8 * p) = j := by omega
      have h5 : ¬ j - 8 * p < 8 := by omega
      simp [hj2, hj, h3, h4, h5]

theorem and_two_pow_sub_one_self {c k : Nat} (hc : c < 2 ^ k) : c &&& (2 ^ k - 1) = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < k
  · simp [hj]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))]
    simp

/-! ## The codes stored in a trie -/

/-- indices of the leaf bitmask with a digit `9` -/
def badIdx (idx : Nat) : Bool := idx / 100 = 9 || idx / 10 % 10 = 9 || idx % 10 = 9

/-- the bits of the digit-9 indices -/
def badMask : Nat := 10715086071862673209484250490600013982347530974995510713281133611186990026487481782894928099706812003034615375558944122742417800546781002079157098361483304657317598819811875047694445911994354463106596281731041501301781465700693059004986643781775941717364323605451274265246457125728097655392387126002176

set_option maxRecDepth 100000 in
theorem badMask_testBit : ∀ i, i < 1000 → badIdx i = true → badMask.testBit i = true := by decide +kernel

/-- the full code of leaf index `(a, b, d)` (bytes of pigeons 6, 7, 8; low bytes zero) -/
def leafCode (a b d : Nat) : Nat := (byteOfDigit a <<< 48) ||| (byteOfDigit b <<< 56) ||| (byteOfDigit d <<< 64)

/-- the codes of a leaf mask, enumerated digit by digit, skipping empty blocks of the mask -/
def leafCodes (m : Nat) : List Nat :=
  (List.range 9).flatMap fun a => if (m >>> (100 * a)) &&& (2 ^ 89 - 1) = 0 then [] else
    (List.range 9).flatMap fun b => if (m >>> (100 * a + 10 * b)) &&& 511 = 0 then [] else
      ((List.range 9).filter fun d => m.testBit (100 * a + 10 * b + d)).map fun d => leafCode a b d

theorem ne_zero_of_testBit {x i : Nat} (h : x.testBit i = true) : x ≠ 0 := by
  rintro rfl; simp at h

theorem mem_leafCodes {m a b d : Nat} (ha : a ≤ 8) (hb : b ≤ 8) (hd : d ≤ 8)
    (h : m.testBit (100 * a + 10 * b + d) = true) : leafCode a b d ∈ leafCodes m := by
  unfold leafCodes
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.2 (by omega), ?_⟩
  have h1 : (m >>> (100 * a)) &&& (2 ^ 89 - 1) ≠ 0 := by
    apply ne_zero_of_testBit (i := 10 * b + d)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      show 100 * a + (10 * b + d) = 100 * a + 10 * b + d by omega, h]
    simp only [Bool.true_and, decide_eq_true_eq]; omega
  rw [if_neg h1, List.mem_flatMap]
  refine ⟨b, List.mem_range.2 (by omega), ?_⟩
  have h2 : (m >>> (100 * a + 10 * b)) &&& 511 ≠ 0 := by
    apply ne_zero_of_testBit (i := d)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h, show (511 : Nat) = 2 ^ 9 - 1 by norm_num,
      Nat.testBit_two_pow_sub_one]
    simp only [Bool.true_and, decide_eq_true_eq]; omega
  rw [if_neg h2]
  exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨List.mem_range.2 (by omega), h⟩, rfl⟩

/-- the leaf masks carry no digit-9 index -/
def noBad : PTrie → Bool
  | leaf m => m &&& badMask == 0
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
    noBad c0 && noBad c1 && noBad c2 && noBad c3 && noBad c4 && noBad c5 && noBad c6 && noBad c7 && noBad c8

/-- the byte values of the nine children -/
def byteVal (k : Nat) : Nat := if k = 0 then 0 else 1 <<< (k - 1)

/-- the codes below a subtree entered at depth `d` (bytes `d, …, 8` still to come), as full codes with zero low bytes -/
def codesFrom : PTrie → Nat → List Nat
  | leaf m, d => if d = 6 then leafCodes m else []
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8, d =>
    if d = 6 then [] else
      codesFrom c0 (d + 1) ++ (codesFrom c1 (d + 1)).map (· ||| (1 <<< (8 * d))) ++
      (codesFrom c2 (d + 1)).map (· ||| (2 <<< (8 * d))) ++ (codesFrom c3 (d + 1)).map (· ||| (4 <<< (8 * d))) ++
      (codesFrom c4 (d + 1)).map (· ||| (8 <<< (8 * d))) ++ (codesFrom c5 (d + 1)).map (· ||| (16 <<< (8 * d))) ++
      (codesFrom c6 (d + 1)).map (· ||| (32 <<< (8 * d))) ++ (codesFrom c7 (d + 1)).map (· ||| (64 <<< (8 * d))) ++
      (codesFrom c8 (d + 1)).map (· ||| (128 <<< (8 * d)))

/-- `lookup` as a recursion on the depth -/
def lookupFrom (t : PTrie) (d c : Nat) : Bool :=
  match t with
  | leaf m => if d = 6 then m.testBit (leafIdx c) else false
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
    if h : d < 6 then lookupFrom ((node c0 c1 c2 c3 c4 c5 c6 c7 c8).child (byteAt c d)) (d + 1) c else false
termination_by 6 - d

theorem lookupFrom_leaf (m d c : Nat) : lookupFrom (leaf m) d c = if d = 6 then m.testBit (leafIdx c) else false := by
  rw [lookupFrom]

theorem lookupFrom_node (c0 c1 c2 c3 c4 c5 c6 c7 c8 : PTrie) (d c : Nat) :
    lookupFrom (node c0 c1 c2 c3 c4 c5 c6 c7 c8) d c =
      if d < 6 then lookupFrom ((node c0 c1 c2 c3 c4 c5 c6 c7 c8).child (byteAt c d)) (d + 1) c else false := by
  rw [lookupFrom]
  split_ifs <;> rfl

theorem lookupFrom_leaf_zero (d c : Nat) : lookupFrom (leaf 0) d c = false := by
  rw [lookupFrom_leaf]
  split_ifs <;> simp [Nat.zero_testBit]

theorem lookupFrom_step (t : PTrie) (d c : Nat) (hd : d < 6) :
    lookupFrom t d c = lookupFrom (t.child (byteAt c d)) (d + 1) c := by
  cases t with
  | leaf m =>
    rw [lookupFrom_leaf, if_neg (by omega)]
    simp only [child]
    rw [lookupFrom_leaf_zero]
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
    rw [lookupFrom_node, if_pos hd]

theorem lookupFrom_six (t : PTrie) (c : Nat) : lookupFrom t 6 c = (leafMask t).testBit (leafIdx c) := by
  cases t with
  | leaf m => rw [lookupFrom_leaf, if_pos rfl]; rfl
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 => rw [lookupFrom_node, if_neg (by omega)]; simp [leafMask, Nat.zero_testBit]

/-- The oracle of PTrie.lean, through the depth recursion. -/
theorem lookup_eq_lookupFrom (t : PTrie) (c : Nat) : t.lookup c = lookupFrom t 0 c := by
  rw [lookupFrom_step t 0 c (by omega), lookupFrom_step _ 1 c (by omega), lookupFrom_step _ 2 c (by omega),
    lookupFrom_step _ 3 c (by omega), lookupFrom_step _ 4 c (by omega), lookupFrom_step _ 5 c (by omega),
    lookupFrom_six]
  simp only [lookup, byteAt, leafIdx, Nat.mul_zero, Nat.shiftRight_zero]

/-! ## Which child a byte selects -/

theorem child_node_byteVal (c0 c1 c2 c3 c4 c5 c6 c7 c8 : PTrie) :
    (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 0 = c0 ∧ (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 1 = c1 ∧
    (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 2 = c2 ∧ (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 4 = c3 ∧
    (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 8 = c4 ∧ (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 16 = c5 ∧
    (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 32 = c6 ∧ (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 64 = c7 ∧
    (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child 128 = c8 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- a byte that is none of the nine values makes every `Nat.beq` of the chain false, or trips the collision guard -/
theorem byte_other (b : Nat) (hb : b < 256) (h : ¬ (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64 ∨ b = 128)) :
    Nat.beq (b &&& (b - 1)) 0 = false ∨
    (Nat.beq b 0 = false ∧ Nat.beq b 1 = false ∧ Nat.beq b 2 = false ∧ Nat.beq b 4 = false ∧ Nat.beq b 8 = false ∧
      Nat.beq b 16 = false ∧ Nat.beq b 32 = false ∧ Nat.beq b 64 = false ∧ Nat.beq b 128 = false) := by
  revert b; decide +kernel

theorem child_node_other (c0 c1 c2 c3 c4 c5 c6 c7 c8 : PTrie) (b : Nat) (hb : b < 256)
    (h : ¬ (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16 ∨ b = 32 ∨ b = 64 ∨ b = 128)) :
    (node c0 c1 c2 c3 c4 c5 c6 c7 c8).child b = leaf 0 := by
  rcases byte_other b hb h with h0 | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · simp only [child, h0, cond_false]
  · simp only [child, h1, h2, h3, h4, h5, h6, h7, h8, h9, cond_false]
    cases Nat.beq (b &&& (b - 1)) 0 <;> rfl

/-! ## Soundness -/

theorem badIdx_of_digit (b6 b7 b8 : Nat) (h6 : b6 < 256) (h7 : b7 < 256) (h8 : b8 < 256)
    (h : digit b6 = 9 ∨ digit b7 = 9 ∨ digit b8 = 9) :
    badIdx (100 * digit b6 + 10 * digit b7 + digit b8) = true := by
  have := digit_le b6 h6; have := digit_le b7 h7; have := digit_le b8 h8
  simp only [badIdx, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem leafIdx_lt (c : Nat) : leafIdx c < 1000 := by
  unfold leafIdx
  have := digit_le _ (byteAt_lt c 6); have := digit_le _ (byteAt_lt c 7); have := digit_le _ (byteAt_lt c 8)
  omega

/-- the leaf case: a set bit at the index of `c` names the three top bytes of `c` -/
theorem leaf_sound (m c : Nat) (hc : c < 2 ^ 72) (hnb : noBad (leaf m) = true) (h : m.testBit (leafIdx c) = true) :
    ∃ s ∈ leafCodes m, c = (c &&& (2 ^ (8 * 6) - 1)) ||| s := by
  have h6 := byteAt_lt c 6; have h7 := byteAt_lt c 7; have h8 := byteAt_lt c 8
  have d6 := digit_le _ h6; have d7 := digit_le _ h7; have d8 := digit_le _ h8
  -- no digit is 9
  have hno : ¬ (digit (byteAt c 6) = 9 ∨ digit (byteAt c 7) = 9 ∨ digit (byteAt c 8) = 9) := by
    intro hbad
    simp only [noBad, beq_iff_eq] at hnb
    have hbm := badMask_testBit (leafIdx c) (leafIdx_lt c) (badIdx_of_digit _ _ _ h6 h7 h8 hbad)
    have : (m &&& badMask).testBit (leafIdx c) = true := by rw [Nat.testBit_and, h, hbm]; rfl
    rw [hnb] at this
    simp at this
  push_neg at hno
  refine ⟨_, mem_leafCodes (a := digit (byteAt c 6)) (b := digit (byteAt c 7)) (d := digit (byteAt c 8)) (by omega) (by omega) (by omega) h, ?_⟩
  unfold leafCode
  rw [byteOfDigit_digit _ h6 (by omega), byteOfDigit_digit _ h7 (by omega), byteOfDigit_digit _ h8 (by omega)]
  have s8 : c &&& (2 ^ 72 - 1) = (c &&& (2 ^ 64 - 1)) ||| (byteAt c 8 <<< 64) := byte_split c 8
  have s7 : c &&& (2 ^ 64 - 1) = (c &&& (2 ^ 56 - 1)) ||| (byteAt c 7 <<< 56) := byte_split c 7
  have s6 : c &&& (2 ^ 56 - 1) = (c &&& (2 ^ 48 - 1)) ||| (byteAt c 6 <<< 48) := byte_split c 6
  calc c = c &&& (2 ^ 72 - 1) := (and_two_pow_sub_one_self hc).symm
    _ = (c &&& (2 ^ 64 - 1)) ||| (byteAt c 8 <<< 64) := s8
    _ = ((c &&& (2 ^ 56 - 1)) ||| (byteAt c 7 <<< 56)) ||| (byteAt c 8 <<< 64) := by rw [s7]
    _ = (((c &&& (2 ^ 48 - 1)) ||| (byteAt c 6 <<< 48)) ||| (byteAt c 7 <<< 56)) ||| (byteAt c 8 <<< 64) := by rw [s6]
    _ = (c &&& (2 ^ (8 * 6) - 1)) ||| ((byteAt c 6 <<< 48) ||| (byteAt c 7 <<< 56) ||| (byteAt c 8 <<< 64)) := by
        rw [show (8 * 6 : ℕ) = 48 by norm_num]
        simp only [Nat.or_assoc]

theorem noBad_node (c0 c1 c2 c3 c4 c5 c6 c7 c8 : PTrie) (h : noBad (node c0 c1 c2 c3 c4 c5 c6 c7 c8) = true) :
    noBad c0 = true ∧ noBad c1 = true ∧ noBad c2 = true ∧ noBad c3 = true ∧ noBad c4 = true ∧ noBad c5 = true ∧
    noBad c6 = true ∧ noBad c7 = true ∧ noBad c8 = true := by
  simp only [noBad, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem assemble (c d s' v : Nat) (hcs : c = (c &&& (2 ^ (8 * (d + 1)) - 1)) ||| s') (hv : byteAt c d = v) :
    c = (c &&& (2 ^ (8 * d) - 1)) ||| (s' ||| (v <<< (8 * d))) := by
  have hb := byte_split c d
  rw [hv] at hb
  nth_rewrite 1 [hcs]
  rw [hb, Nat.or_assoc, Nat.or_comm (v <<< (8 * d)) s']

theorem mem_app9 {x : Nat} {A0 A1 A2 A3 A4 A5 A6 A7 A8 : List Nat}
    (h : x ∈ A0 ∨ x ∈ A1 ∨ x ∈ A2 ∨ x ∈ A3 ∨ x ∈ A4 ∨ x ∈ A5 ∨ x ∈ A6 ∨ x ∈ A7 ∨ x ∈ A8) :
    x ∈ A0 ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7 ++ A8 := by
  simp only [List.mem_append]
  tauto

/-- **Soundness of the trie lookup.** -/
theorem lookupFrom_sound (c : Nat) (hc : c < 2 ^ 72) :
    ∀ (t : PTrie) (d : Nat), d ≤ 6 → noBad t = true → lookupFrom t d c = true →
      ∃ s ∈ codesFrom t d, c = (c &&& (2 ^ (8 * d) - 1)) ||| s := by
  intro t
  induction t with
  | leaf m =>
    intro d hd hnb h
    rw [lookupFrom_leaf] at h
    split_ifs at h with h6
    · subst h6
      simp only [codesFrom, if_true]
      exact leaf_sound m c hc hnb h
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro d hd hnb h
    rw [lookupFrom_node] at h
    split_ifs at h with hd6
    · obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8⟩ := noBad_node _ _ _ _ _ _ _ _ _ hnb
      have hb := byteAt_lt c d
      have hsplit := byte_split c d
      simp only [codesFrom, if_neg (by omega : d ≠ 6)]
      obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := child_node_byteVal c0 c1 c2 c3 c4 c5 c6 c7 c8
      by_cases hv : byteAt c d = 0 ∨ byteAt c d = 1 ∨ byteAt c d = 2 ∨ byteAt c d = 4 ∨ byteAt c d = 8 ∨
          byteAt c d = 16 ∨ byteAt c d = 32 ∨ byteAt c d = 64 ∨ byteAt c d = 128
      · -- one of the nine children
        rcases hv with hv | hv | hv | hv | hv | hv | hv | hv | hv
        · rw [hv, e0] at h
          obtain ⟨s, hs, hcs⟩ := ih0 (d + 1) (by omega) n0 h
          refine ⟨s, mem_app9 (by left; exact hs), ?_⟩
          have := assemble c d s 0 hcs hv
          rwa [Nat.zero_shiftLeft, Nat.or_zero] at this

        · rw [hv, e1] at h
          obtain ⟨s, hs, hcs⟩ := ih1 (d + 1) (by omega) n1 h
          exact ⟨s ||| (1 <<< (8 * d)), mem_app9 (by right; left; exact List.mem_map.2 ⟨s, hs, rfl⟩), assemble c d s 1 hcs hv⟩

        · rw [hv, e2] at h
          obtain ⟨s, hs, hcs⟩ := ih2 (d + 1) (by omega) n2 h
          exact ⟨s ||| (2 <<< (8 * d)), mem_app9 (by right; right; left; exact List.mem_map.2 ⟨s, hs, rfl⟩), assemble c d s 2 hcs hv⟩

        · rw [hv, e3] at h
          obtain ⟨s, hs, hcs⟩ := ih3 (d + 1) (by omega) n3 h
          exact ⟨s ||| (4 <<< (8 * d)), mem_app9 (by right; right; right; left; exact List.mem_map.2 ⟨s, hs, rfl⟩), assemble c d s 4 hcs hv⟩

        · rw [hv, e4] at h
          obtain ⟨s, hs, hcs⟩ := ih4 (d + 1) (by omega) n4 h
          exact ⟨s ||| (8 <<< (8 * d)), mem_app9 (by right; right; right; right; left; exact List.mem_map.2 ⟨s, hs, rfl⟩), assemble c d s 8 hcs hv⟩

        · rw [hv, e5] at h
          obtain ⟨s, hs, hcs⟩ := ih5 (d + 1) (by omega) n5 h
          exact ⟨s ||| (16 <<< (8 * d)), mem_app9 (by right; right; right; right; right; left; exact List.mem_map.2 ⟨s, hs, rfl⟩), assemble c d s 16 hcs hv⟩

        · rw [hv, e6] at h
          obtain ⟨s, hs, hcs⟩ := ih6 (d + 1) (by omega) n6 h
          exact ⟨s ||| (32 <<< (8 * d)), mem_app9 (by right; right; right; right; right; right; left; exact List.mem_map.2 ⟨s, hs, rfl⟩), assemble c d s 32 hcs hv⟩

        · rw [hv, e7] at h
          obtain ⟨s, hs, hcs⟩ := ih7 (d + 1) (by omega) n7 h
          exact ⟨s ||| (64 <<< (8 * d)), mem_app9 (by right; right; right; right; right; right; right; left; exact List.mem_map.2 ⟨s, hs, rfl⟩), assemble c d s 64 hcs hv⟩

        · rw [hv, e8] at h
          obtain ⟨s, hs, hcs⟩ := ih8 (d + 1) (by omega) n8 h
          exact ⟨s ||| (128 <<< (8 * d)), mem_app9 (by right; right; right; right; right; right; right; right; exact List.mem_map.2 ⟨s, hs, rfl⟩), assemble c d s 128 hcs hv⟩
      · rw [child_node_other _ _ _ _ _ _ _ _ _ _ hb hv, lookupFrom_leaf_zero] at h
        exact absurd h (by decide)

end ENS.Php8
