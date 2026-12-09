import Php8.TrieSound

/-!
# The pigeon 9-cycle: the permutation, its action on codes, and the base from orbit representatives

Sonny, 23 October 2026. Private. lean-php8-instance-001.

* `gP : Equiv.Perm (Fin 747)` moves pigeon `p` to `p + 1 (mod 9)` on the old variables (`x_{p,h} = 8p + h`) and
  translate `t` of every package's selector block to translate `t + 1 (mod 9)`; `gP ^ 9 = 1` (`gP_pow_nine`).
* `rot c` is the same move on an old code (byte rotation); `permCode_gP_pow`: `permCode (gP ^ t) c = rot^[t] c`.
* Generic lemmas (any variable type): `permPoly_mul`, `Gen.perm_mul`, `gensIn_perm`, `disjoint_sel_perm`, and
  `isBaseDesign_of_reps`: a functional invariant under a family of permutations that kills the rows of a set of
  representatives kills the rows of every generator they cover.
* Trie pieces: `pieces t` lists the depth-2 subtries of a pigeon-byte trie with their two-byte prefixes;
  `noBad_of_pieces` and `mem_codesFrom_pieces` reduce a statement about every stored code to one per piece, so the
  kernel check of `ℓ₀`-invariance can be cut into files (Inv*.lean).
-/

open Finset

namespace ENS

/-! ## Generic: composition of permutations -/

section generic

variable {α : Type*} [DecidableEq α]

theorem permPoly_mul (a b : Equiv.Perm α) (p : Poly α) : permPoly (a * b) p = permPoly a (permPoly b p) := by
  have : (permPoly (a * b)).toLinearMap = (permPoly a).toLinearMap.comp (permPoly b).toLinearMap := by
    apply Poly.linearMap_ext
    intro m
    simp only [AlgEquiv.toLinearMap_apply, LinearMap.comp_apply, permPoly_X]
    congr 1
    ext1
    ext v
    simp only [Mono.perm_s, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨b w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
  simpa using LinearMap.congr_fun this p

theorem Gen.perm_mul (a b : Equiv.Perm α) (f : Gen α) : Gen.perm (a * b) f = Gen.perm a (Gen.perm b f) := by
  simp [Gen.perm, permPoly_mul]

theorem gensIn_perm (old : Finset α) (g : Equiv.Perm α) (hold : old.map g.toEmbedding = old) (E : Package α)
    (h : E.GensIn old) : (E.perm g).GensIn old := by
  intro f hf
  rw [Package.gens_perm] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
  have := permPoly_varsIn g (h f₀ hf₀)
  rw [Finset.map_union, hold, ← Package.sel_perm] at this
  exact this

theorem disjoint_sel_perm (old : Finset α) (g : Equiv.Perm α) (hold : old.map g.toEmbedding = old)
    (E : Package α) (h : Disjoint old E.sel) : Disjoint old (E.perm g).sel := by
  rw [Package.sel_perm, ← hold]
  exact (Finset.disjoint_map _).2 h

/-- **Base design from orbit representatives.** If `ℓ` kills the admitted rows of the representatives `Fr`, is
invariant (on `A`) under every permutation of `G`, each of which maps `old` onto itself, and every generator of `F`
is the image of a representative under some `g ∈ G`, then `ℓ` is a base design for `F`. -/
theorem isBaseDesign_of_reps (old : Finset α) {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F Fr : List (Gen α)}
    (G : List (Equiv.Perm α)) (h1 : ℓ 1 = 1) (hr : ∀ p ∈ R old D Fr, ℓ p = 0)
    (hFr : ∀ f ∈ Fr, f.poly.VarsIn old) (hold : ∀ g ∈ G, old.map g.toEmbedding = old)
    (hinv : ∀ g ∈ G, ∀ p : Poly α, p.VarsIn old → ℓ (permPoly g p) = ℓ p)
    (hcov : ∀ f ∈ F, ∃ g ∈ G, ∃ f' ∈ Fr, f = Gen.perm g f') : IsBaseDesign old ℓ D F := by
  refine ⟨h1, ?_⟩
  intro p hp
  have : R old D F ≤ LinearMap.ker ℓ := by
    rw [R, W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    obtain ⟨g, hg, f', hf', rfl⟩ := hcov f hf
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hold' : old.map g.symm.toEmbedding = old := by
      conv_lhs => rw [← hold g hg]
      rw [Finset.map_map]; simp
    set m' : Mono α := Mono.perm g.symm m with hm'
    have hrow : X m * (Gen.perm g f').poly = permPoly g (X m' * f'.poly) := by
      show X m * permPoly g f'.poly = _
      rw [map_mul, permPoly_X, hm']
      congr 2
      ext1; simp [Finset.map_map]
    have hm'old : m'.s ⊆ old := by
      rw [hm', Mono.perm_s, ← hold']
      exact Finset.map_subset_map.2 hm
    have hd' : m'.deg + f'.charge ≤ D := by
      simpa [hm', Mono.deg, Mono.perm_s, Finset.card_map, Gen.perm] using hd
    rw [hrow, hinv g hg _ ((Poly.varsIn_X hm'old).mul (hFr f' hf'))]
    exact hr _ (row_mem_W hf' hm'old hd')
  exact LinearMap.mem_ker.1 (this hp)

end generic

namespace Php8

/-! ## The permutation `gP` -/

/-- selector blocks: (first selector of translate 0 of package `k`, selectors per translate `S_k`). -/
def selBlocks : List (Nat × Nat) :=
  [(72, 4), (108, 3), (135, 2), (153, 2), (171, 4), (207, 3), (234, 3), (261, 4), (297, 2), (315, 2), (333, 4),
   (369, 3), (396, 4), (432, 4), (468, 3), (495, 2), (513, 4), (549, 3), (576, 3), (603, 2), (621, 4), (657, 3),
   (684, 4), (720, 3)]

/-- move a selector `s` translates forward inside its package block. -/
def blkShift (s : Nat) : List (Nat × Nat) → Nat → Nat
  | [], v => v
  | (b, S) :: l, v => if b ≤ v ∧ v < b + 9 * S then b + (v - b + s * S) % (9 * S) else blkShift s l v

def fNat (v : Nat) : Nat := if v < 72 then (v + 8) % 72 else blkShift 1 selBlocks v
def fInvNat (v : Nat) : Nat := if v < 72 then (v + 64) % 72 else blkShift 8 selBlocks v

theorem f_check : (List.range 747).all (fun v => decide (fNat v < 747) && decide (fInvNat v < 747) &&
    fInvNat (fNat v) == v && fNat (fInvNat v) == v && (decide (v < 72) || decide (72 ≤ fInvNat v)) &&
    (decide (v < 72) || decide (72 ≤ fNat v)) && fNat^[9] v == v) = true := by decide +kernel

theorem f_facts (v : Nat) (hv : v < 747) : fNat v < 747 ∧ fInvNat v < 747 ∧ fInvNat (fNat v) = v ∧
    fNat (fInvNat v) = v ∧ (v < 72 ∨ 72 ≤ fInvNat v) ∧ (v < 72 ∨ 72 ≤ fNat v) ∧ fNat^[9] v = v := by
  have h := List.all_eq_true.1 f_check v (List.mem_range.2 hv)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨a, b, c, d, e, f, g⟩

/-- **The pigeon 9-cycle** on the 747 variables of the lane (old variables and all 216 selector blocks). -/
def gP : Equiv.Perm (Fin 747) where
  toFun i := ⟨fNat i.val % 747, Nat.mod_lt _ (by norm_num)⟩
  invFun i := ⟨fInvNat i.val % 747, Nat.mod_lt _ (by norm_num)⟩
  left_inv i := by
    have h := f_facts i.val i.isLt
    apply Fin.ext
    show fInvNat (fNat i.val % 747) % 747 = i.val
    rw [Nat.mod_eq_of_lt h.1, h.2.2.1, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    have h := f_facts i.val i.isLt
    apply Fin.ext
    show fNat (fInvNat i.val % 747) % 747 = i.val
    rw [Nat.mod_eq_of_lt h.2.1, h.2.2.2.1, Nat.mod_eq_of_lt i.isLt]

theorem gP_val (i : Fin 747) : (gP i).val = fNat i.val := Nat.mod_eq_of_lt (f_facts i.val i.isLt).1

theorem gP_symm_val (i : Fin 747) : (gP.symm i).val = fInvNat i.val := Nat.mod_eq_of_lt (f_facts i.val i.isLt).2.1

theorem gP_pow_val (t : ℕ) (i : Fin 747) : ((gP ^ t) i).val = fNat^[t] i.val := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, gP_val, ih, Function.iterate_succ_apply']

theorem gP_pow_nine : gP ^ 9 = 1 := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [gP_pow_val, Equiv.Perm.one_apply]
  exact (f_facts i.val i.isLt).2.2.2.2.2.2

theorem fNat_iter_lt (t : ℕ) {v : ℕ} (hv : v < 747) : fNat^[t] v < 747 := by
  induction t with
  | zero => exact hv
  | succ t ih => rw [Function.iterate_succ_apply']; exact (f_facts _ ih).1

/-- `(gP ^ t)⁻¹ = gP ^ (8 t)`. -/
theorem gP_pow_symm (t : ℕ) : (gP ^ t).symm = gP ^ (8 * t) := by
  rw [← Equiv.Perm.inv_def]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, show t + 8 * t = 9 * t by ring, pow_mul, gP_pow_nine, one_pow]

/-! ## `gP` on the old variables -/

theorem old_map_gP : (oldSet 747 72).map gP.toEmbedding = oldSet 747 72 := by
  apply oldSet_map_of
  intro j
  rw [gP_symm_val]
  have h := (f_facts j.val j.isLt).2.2.2.2.1
  by_cases hj : j.val < 72
  · rw [show fInvNat j.val = (j.val + 64) % 72 from if_pos hj]
    exact ⟨fun _ => hj, fun _ => Nat.mod_lt _ (by norm_num)⟩
  · have := h.resolve_left hj
    constructor <;> intro h' <;> omega

theorem old_map_gP_pow (t : ℕ) : (oldSet 747 72).map (gP ^ t).toEmbedding = oldSet 747 72 := by
  induction t with
  | zero => rw [pow_zero]; ext j; rw [Finset.mem_map_equiv]; exact Iff.rfl
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_def, Equiv.trans_toEmbedding, ← Finset.map_map, ih, old_map_gP]

/-! ## The rotation of old codes -/

/-- pigeon byte `p` moves to byte `p + 1 (mod 9)`. -/
def rot (c : Nat) : Nat := ((c <<< 8) &&& (2 ^ 72 - 1)) ||| (c >>> 64)

theorem rot_lt {c : Nat} (hc : c < 2 ^ 72) : rot c < 2 ^ 72 := by
  unfold rot
  apply Nat.or_lt_two_pow
  · exact Nat.and_lt_two_pow _ (by norm_num)
  · rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hc

theorem testBit_rot {c : Nat} (hc : c < 2 ^ 72) (j : Nat) :
    (rot c).testBit j = if j < 72 then c.testBit ((j + 64) % 72) else false := by
  unfold rot
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h1 : j < 8
  · have e : (j + 64) % 72 = 64 + j := by omega
    simp [h1, show j < 72 by omega, e, show ¬ (8 ≤ j) by omega]
  · have hz : c.testBit (64 + j) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))
    by_cases h2 : j < 72
    · have e : (j + 64) % 72 = j - 8 := by omega
      simp [h2, e, hz, show 8 ≤ j by omega]
    · simp [h2, hz]

theorem permCode_gP {c : Nat} (hc : c < 2 ^ 72) : permCode gP c = rot c := by
  have h747 : rot c < 2 ^ 747 := lt_of_lt_of_le (rot_lt hc) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [permCode_eq_iff _ _ _ h747]
  intro j
  rw [testBit_rot hc, gP_symm_val]
  by_cases h : j.val < 72
  · rw [if_pos h]; simp [fInvNat, h]
  · rw [if_neg h]
    have : 72 ≤ fInvNat j.val := (f_facts j.val j.isLt).2.2.2.2.1.resolve_left h
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) this))).symm

theorem permCode_gP_pow (t : ℕ) {c : ℕ} (hc : c < 2 ^ 72) :
    permCode (gP ^ t) c = rot^[t] c ∧ rot^[t] c < 2 ^ 72 := by
  induction t with
  | zero =>
    refine ⟨?_, hc⟩
    rw [pow_zero]
    exact permCode_one c (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  | succ t ih =>
    rw [pow_succ', permCode_mul, ih.1, Function.iterate_succ_apply', permCode_gP ih.2]
    exact ⟨rfl, rot_lt ih.2⟩

theorem rot_iter_nine {c : ℕ} (hc : c < 2 ^ 72) : rot^[9] c = c := by
  rw [← (permCode_gP_pow 9 hc).1, gP_pow_nine]
  exact permCode_one c (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by norm_num)))

/-- One direction suffices: if the support is closed under `rot`, the oracle is `rot`-invariant. -/
theorem pred_rot_of_pos (pred : ℕ → Bool) (hpos : ∀ c, c < 2 ^ 72 → pred c = true → pred (rot c) = true)
    {c : ℕ} (hc : c < 2 ^ 72) : pred (rot c) = pred c := by
  have iter : ∀ t, ∀ c, c < 2 ^ 72 → pred c = true → pred (rot^[t] c) = true := by
    intro t
    induction t with
    | zero => intro c _ h; exact h
    | succ t ih =>
      intro c hc h
      rw [Function.iterate_succ_apply']
      exact hpos _ (permCode_gP_pow t hc).2 (ih c hc h)
  cases h : pred c
  · cases h' : pred (rot c)
    · rfl
    · have := iter 8 (rot c) (rot_lt hc) h'
      rw [← Function.iterate_succ_apply, rot_iter_nine hc, h] at this
      exact absurd this (by decide)
  · exact hpos c hc h

theorem pred_permCode_pow (pred : ℕ → Bool) (hrot : ∀ c, c < 2 ^ 72 → pred (rot c) = pred c) (t : ℕ) :
    ∀ c, c < 2 ^ 72 → pred (permCode (gP ^ t) c) = pred c := by
  intro c hc
  rw [(permCode_gP_pow t hc).1]
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', hrot _ (permCode_gP_pow t hc).2, ih]

/-! ## Pieces of a pigeon-byte trie -/

open PTrie

def kids : PTrie → List (Nat × PTrie)
  | leaf _ => []
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
    [(0, c0), (1, c1), (2, c2), (4, c3), (8, c4), (16, c5), (32, c6), (64, c7), (128, c8)]

/-- the depth-2 subtries with their two-byte prefixes -/
def pieces (t : PTrie) : List (Nat × PTrie) :=
  (kids t).flatMap fun x => (kids x.2).map fun y => (x.1 ||| (y.1 <<< 8), y.2)

/-- the root is a node and its leaf children are empty -/
def shapeOk : PTrie → Bool
  | leaf _ => false
  | t@(node ..) => (kids t).all fun x => match x.2 with
    | leaf m => m == 0
    | node .. => true

theorem codesFrom_node_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 : PTrie) {d : ℕ} (hd : d ≠ 6) :
    codesFrom (node c0 c1 c2 c3 c4 c5 c6 c7 c8) d =
      (kids (node c0 c1 c2 c3 c4 c5 c6 c7 c8)).flatMap fun x => (codesFrom x.2 (d + 1)).map (· ||| (x.1 <<< (8 * d))) := by
  simp [codesFrom, hd, kids, List.flatMap_cons, List.append_assoc]

theorem mem_codesFrom_kids {t : PTrie} {d s : ℕ} (hd : d ≠ 6) (h : s ∈ codesFrom t d) :
    ∃ x ∈ kids t, ∃ s' ∈ codesFrom x.2 (d + 1), s = s' ||| (x.1 <<< (8 * d)) := by
  cases t with
  | leaf m => simp [codesFrom, hd] at h
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
    rw [codesFrom_node_eq _ _ _ _ _ _ _ _ _ hd, List.mem_flatMap] at h
    obtain ⟨x, hx, hs⟩ := h
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact ⟨x, hx, s', hs', rfl⟩

theorem mem_codesFrom_pieces {t : PTrie} {s : ℕ} (h : s ∈ codesFrom t 0) :
    ∃ x ∈ pieces t, ∃ s' ∈ codesFrom x.2 2, s = s' ||| x.1 := by
  obtain ⟨x, hx, s1, hs1, rfl⟩ := mem_codesFrom_kids (by decide) h
  obtain ⟨y, hy, s', hs', rfl⟩ := mem_codesFrom_kids (by decide) hs1
  refine ⟨(x.1 ||| (y.1 <<< 8), y.2), ?_, s', hs', ?_⟩
  · exact List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩
  · simp only [Nat.mul_zero, Nat.shiftLeft_zero, Nat.mul_one]
    rw [Nat.or_assoc, Nat.or_comm (y.1 <<< 8)]

set_option maxRecDepth 100000 in
theorem noBad_leaf_zero : noBad (leaf 0) = true := by decide +kernel

theorem noBad_of_kids {t : PTrie} (hn : ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8, t = node c0 c1 c2 c3 c4 c5 c6 c7 c8)
    (h : ∀ x ∈ kids t, noBad x.2 = true) : noBad t = true := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩ := hn
  simp only [kids, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [noBad, Bool.and_eq_true]
  tauto

theorem noBad_of_pieces {t : PTrie} (hs : shapeOk t = true) (h : ∀ x ∈ pieces t, noBad x.2 = true) :
    noBad t = true := by
  cases t with
  | leaf m => simp [shapeOk] at hs
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
    apply noBad_of_kids ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩
    intro x hx
    have hsx := List.all_eq_true.1 hs x hx
    cases hx2 : x.2 with
    | leaf m =>
      rw [hx2] at hsx
      simp only [beq_iff_eq] at hsx
      rw [hsx]; exact noBad_leaf_zero
    | node d0 d1 d2 d3 d4 d5 d6 d7 d8 =>
      apply noBad_of_kids ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, rfl⟩
      intro y hy
      rw [← hx2] at hy
      exact h (x.1 ||| (y.1 <<< 8), y.2) (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩)

/-- **Closure of the trie's support under `rot`, from per-piece checks.** -/
theorem lookup_rot_pos (t : PTrie) (hs : shapeOk t = true) (hnb : ∀ x ∈ pieces t, noBad x.2 = true)
    (hok : ∀ x ∈ pieces t, ∀ s ∈ codesFrom x.2 2, t.lookup (rot (s ||| x.1)) = true)
    {c : ℕ} (hc : c < 2 ^ 72) (h : t.lookup c = true) : t.lookup (rot c) = true := by
  rw [lookup_eq_lookupFrom] at h
  obtain ⟨s, hs', hcs⟩ := lookupFrom_sound c hc t 0 (by norm_num) (noBad_of_pieces hs hnb) h
  have hcs' : c = s := by simpa using hcs
  obtain ⟨x, hx, s', hs'', rfl⟩ := mem_codesFrom_pieces hs'
  rw [hcs']
  exact hok x hx s' hs''

end Php8

end ENS
