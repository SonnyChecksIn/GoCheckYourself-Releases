import TheoremI.Checker

/-!
# Decoding the encoded objects into the abstract model, and the bit-level lemmas

23 October 2026.

* `decMono n c`   : the monomial with variables `{i : Fin n | c.testBit i}`;
* `decPoly n l`   : `Σ_{c ∈ l} X (decMono n c)` (multiplicity kept, so no well-formedness is needed for sums);
* `oldSet n nold` : the old variables `{i | i < nold}`;
* `decEll n supp` : the functional with `ℓ(X d) = 1` iff `d` is the decoding of a code in `supp`;
* `decPhi n φ`    : `φ_∅ = 1`, `φ_s = decPoly (entry with key decoding to s)`, `0` if there is none;
* `decGen`, `decBlock`, `decPackage` : the structural decodings (`Fin.ofNat` on selector indices).
-/

open Finset
open scoped Pointwise

namespace ENS

noncomputable section

variable (n : ℕ)

/-- The monomial encoded by the bitmask `c` (bits `≥ n` ignored). -/
def decMono (c : ℕ) : Mono (Fin n) := ⟨Finset.univ.filter fun i : Fin n => c.testBit i.val⟩

/-- The polynomial encoded by a list of monomial codes (F2 multiplicity). -/
def decPoly (l : List ℕ) : Poly (Fin n) := (l.map fun c => X (decMono n c)).sum

/-- The old variables `0, …, nold - 1`. -/
def oldSet (nold : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < nold

def decGen (g : EGen) : Gen (Fin n) := ⟨decPoly n g.poly, g.charge⟩

def decBlock [NeZero n] (B : EBlock) : Block (Fin n) :=
  ⟨B.args.map (decPoly n), B.sel.map fun row => row.map (Fin.ofNat n)⟩

def decPackage [NeZero n] (E : EPackage) : Package (Fin n) := ⟨E.blocks.map (decBlock n)⟩

/-- The functional whose support is the set of decoded codes of `supp`. -/
def decEll (supp : List ℕ) : Poly (Fin n) →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.linearCombination (ZMod 2) fun d : Mono (Fin n) =>
      if supp.any (fun c => decide (decMono n c = d)) then (1 : ZMod 2) else 0).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

/-- The family `φ` of a table: `φ_∅ = 1`; `φ_s` is the decoded entry whose key decodes to `s`, else `0`. -/
def decPhi (φ : List (ℕ × List ℕ)) : Finset (Fin n) → Poly (Fin n) := fun s =>
  if s = ∅ then 1 else
    match φ.find? (fun e => decide ((decMono n e.1).s = s)) with
    | some e => decPoly n e.2
    | none => 0

/-- `boolZ b = 1` if `b`, else `0`. -/
def boolZ (b : Bool) : ZMod 2 := if b then 1 else 0

end

/-! ## Bit-level lemmas -/

theorem mem_decMono {n : ℕ} (c : ℕ) (i : Fin n) : i ∈ (decMono n c).s ↔ c.testBit i.val = true := by
  simp [decMono]

theorem decMono_zero (n : ℕ) : decMono n 0 = ⟨∅⟩ := by
  apply Mono.ext; ext i; simp [decMono]

theorem decMono_or (n a b : ℕ) : decMono n (a ||| b) = decMono n a * decMono n b := by
  apply Mono.ext; ext i; simp [decMono, Nat.testBit_or]

theorem decMono_eq_of_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : decMono n a = decMono n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrArg (fun m : Mono (Fin n) => (⟨i, hi⟩ : Fin n) ∈ m.s) h
    simpa [mem_decMono] using this
  · have hn : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hn), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hn)]

theorem testBit_eq_false_of_lt {c n i : ℕ} (hc : c < 2 ^ n) (hi : n ≤ i) : c.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hi))

theorem lt_of_testBit {c n i : ℕ} (hc : c < 2 ^ n) (h : c.testBit i = true) : i < n := by
  by_contra hi
  rw [testBit_eq_false_of_lt hc (not_lt.1 hi)] at h
  exact Bool.false_ne_true h

theorem decMono_oldPart (n nold c : ℕ) : (decMono n (Enc.oldPart nold c)).s = (decMono n c).s ∩ oldSet n nold := by
  ext i
  simp only [decMono, oldSet, Enc.oldPart, Enc.oldMask, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]

theorem decMono_selPart (n nold c : ℕ) : (decMono n (Enc.selPart nold c)).s = (decMono n c).s \ oldSet n nold := by
  ext i
  simp only [decMono, oldSet, Enc.selPart, Enc.oldPart, Enc.oldMask, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  cases c.testBit i.val <;> simp

theorem oldPart_lt {n nold c : ℕ} (hc : c < 2 ^ n) : Enc.oldPart nold c < 2 ^ n :=
  lt_of_le_of_lt (Nat.and_le_left) hc

theorem selPart_lt {n nold c : ℕ} (hc : c < 2 ^ n) : Enc.selPart nold c < 2 ^ n :=
  Nat.xor_lt_two_pow hc (oldPart_lt hc)

/-- `Mono (Fin n)` is finite, with `2^n` elements. -/
instance (n : ℕ) : Fintype (Mono (Fin n)) :=
  Fintype.ofEquiv (Finset (Fin n)) ⟨Mono.mk, Mono.s, fun _ => rfl, fun _ => rfl⟩

theorem card_mono (n : ℕ) : Fintype.card (Mono (Fin n)) = 2 ^ n := by
  rw [Fintype.card_congr (⟨Mono.s, Mono.mk, fun _ => rfl, fun _ => rfl⟩ : Mono (Fin n) ≃ Finset (Fin n)),
    Fintype.card_finset, Fintype.card_fin]

/-- Every monomial has a code below `2^n`. -/
theorem exists_code {n : ℕ} (m : Mono (Fin n)) : ∃ c, c < 2 ^ n ∧ decMono n c = m := by
  let f : Fin (2 ^ n) → Mono (Fin n) := fun c => decMono n c.val
  have hinj : Function.Injective f := fun a b h => Fin.ext (decMono_eq_of_lt a.2 b.2 h)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by rw [Fintype.card_fin, card_mono]⟩
  obtain ⟨c, hc⟩ := hbij.2 m
  exact ⟨c.val, c.2, hc⟩

theorem card_decMono (n c : ℕ) : (decMono n c).s.card = Enc.bitCount n c := by
  unfold Enc.bitCount decMono
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if c.testBit i = true then 1 else 0) n]
  rw [← Finset.card_filter, ← List.toFinset_range, ← List.toFinset_filter, List.toFinset_card_of_nodup]
  exact (List.nodup_range).filter _

theorem deg_decMono (n c : ℕ) : (decMono n c).deg = Enc.bitCount n c := card_decMono n c

/-! ## `submasks` is complete -/

theorem bitCount_pos_of_testBit {n c b : ℕ} (hb : b < n) (h : c.testBit b = true) : 0 < Enc.bitCount n c := by
  unfold Enc.bitCount
  apply List.length_pos_of_mem (a := b)
  rw [List.mem_filter, List.mem_range]
  exact ⟨hb, h⟩

theorem bitCount_xor_bit {n c b : ℕ} (hb : b < n) (h : c.testBit b = true) :
    Enc.bitCount n (c ^^^ (1 <<< b)) + 1 = Enc.bitCount n c := by
  unfold Enc.bitCount
  have h1 : ((List.range n).filter fun i => (c ^^^ (1 <<< b)).testBit i) =
      ((List.range n).filter fun i => c.testBit i).erase b := by
    rw [List.Nodup.erase_eq_filter ((List.nodup_range).filter _), List.filter_filter]
    apply List.filter_congr
    intro i _
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    cases hci : c.testBit i
    · have hbi : b ≠ i := by
        intro hbi; subst hbi; rw [h] at hci; exact Bool.noConfusion hci
      simp [hbi, Ne.symm hbi]
    · by_cases hib : i = b
      · subst hib; simp
      · simp [Ne.symm hib, hib]
  rw [h1, List.length_erase_of_mem]
  · have : 0 < ((List.range n).filter fun i => c.testBit i).length := bitCount_pos_of_testBit hb h
    omega
  · rw [List.mem_filter, List.mem_range]; exact ⟨hb, h⟩

theorem or_xor_bit {c b : ℕ} (h : c.testBit b = true) : (c ^^^ (1 <<< b)) ||| (1 <<< b) = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases hib : b = i
  · subst hib; simp [h]
  · simp [hib]

theorem eq_zero_of_bitCount_eq_zero {n c : ℕ} (hc : c < 2 ^ n) (h : Enc.bitCount n c = 0) : c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < n
  · by_contra hne
    have : 0 < Enc.bitCount n c := bitCount_pos_of_testBit hi (by simpa using hne)
    omega
  · exact testBit_eq_false_of_lt hc (not_lt.1 hi)

/-- **Completeness of the enumeration.** Every code below `2^n` whose bits lie in `bits` and which has at most
`k` bits is listed by `submasks bits k`. -/
theorem mem_submasks {n : ℕ} : ∀ (bits : List ℕ) (k c : ℕ), c < 2 ^ n →
    (∀ i, c.testBit i = true → i ∈ bits) → Enc.bitCount n c ≤ k → c ∈ Enc.submasks bits k := by
  intro bits
  induction bits with
  | nil =>
    intro k c hc hbits _
    have : c = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_contra hne
      exact (List.not_mem_nil (a := i)) (hbits i (by simpa using hne))
    subst this
    cases k <;> simp [Enc.submasks]
  | cons b bs ih =>
    intro k c hc hbits hk
    by_cases hb : c.testBit b = true
    · -- bit `b` is set: strip it and recurse
      have hbn : b < n := lt_of_testBit hc hb
      have hpos : 0 < Enc.bitCount n c := bitCount_pos_of_testBit hbn hb
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hc' : c ^^^ (1 <<< b) < 2 ^ n :=
        Nat.xor_lt_two_pow hc (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hbn)
      have hbits' : ∀ i, (c ^^^ (1 <<< b)).testBit i = true → i ∈ bs := by
        intro i hi
        rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hi
        by_cases hib : b = i
        · subst hib; simp [hb] at hi
        · have : c.testBit i = true := by simpa [hib] using hi
          rcases List.mem_cons.1 (hbits i this) with h | h
          · exact absurd h.symm hib
          · exact h
      have hk' : Enc.bitCount n (c ^^^ (1 <<< b)) ≤ k' := by
        have := bitCount_xor_bit hbn hb; omega
      have := ih k' _ hc' hbits' hk'
      simp only [Enc.submasks, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, this, or_xor_bit hb⟩
    · -- bit `b` is clear: the bits lie in `bs`
      have hbits' : ∀ i, c.testBit i = true → i ∈ bs := by
        intro i hi
        rcases List.mem_cons.1 (hbits i hi) with h | h
        · subst h; exact absurd hi hb
        · exact h
      cases k with
      | zero =>
        have := eq_zero_of_bitCount_eq_zero hc (Nat.le_zero.1 hk)
        subst this; simp [Enc.submasks]
      | succ k' =>
        simp only [Enc.submasks, List.mem_append]
        exact Or.inl (ih (k' + 1) c hc hbits' hk)

/-! ## The support mask -/

theorem testBit_suppMask (supp : List ℕ) (t : ℕ) : (Enc.suppMask supp).testBit t = true ↔ t ∈ supp := by
  induction supp with
  | nil => simp [Enc.suppMask]
  | cons c l ih =>
    show ((l.foldr (fun c acc => acc ||| (1 <<< c)) 0) ||| (1 <<< c)).testBit t = true ↔ t ∈ c :: l
    rw [Nat.testBit_or, Bool.or_eq_true]
    unfold Enc.suppMask at ih
    rw [ih, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, or_comm, eq_comm]

/-! ## Parities -/

theorem boolZ_xor (a b : Bool) : boolZ (xor a b) = boolZ a + boolZ b := by
  cases a <;> cases b <;> decide

theorem boolZ_xorList (l : List Bool) : boolZ (Enc.xorList l) = (l.map boolZ).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [Enc.xorList, boolZ_xor, ih, List.map_cons, List.sum_cons]

theorem boolZ_eq_one_iff (b : Bool) : boolZ b = 1 ↔ b = true := by cases b <;> decide
theorem boolZ_eq_zero_iff (b : Bool) : boolZ b = 0 ↔ b = false := by cases b <;> decide

/-! ## `nodupB` -/

theorem nodupB_sound : ∀ l : List ℕ, Enc.nodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a l ih =>
    intro h
    simp only [Enc.nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    have := (List.contains_iff_mem).2 hmem
    rw [h.1] at this
    exact Bool.false_ne_true this

/-! ## Decoded polynomials -/

@[simp] theorem decPoly_nil (n : ℕ) : decPoly n [] = 0 := rfl

theorem decPoly_cons (n c : ℕ) (l : List ℕ) : decPoly n (c :: l) = X (decMono n c) + decPoly n l := by
  simp [decPoly]

theorem decPoly_append (n : ℕ) (a b : List ℕ) : decPoly n (a ++ b) = decPoly n a + decPoly n b := by
  simp [decPoly, List.sum_append]

theorem decPoly_flatten (n : ℕ) (ls : List (List ℕ)) : decPoly n ls.flatten = (ls.map (decPoly n)).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih => rw [List.flatten_cons, decPoly_append, ih, List.map_cons, List.sum_cons]

theorem decPoly_single_zero (n : ℕ) : decPoly n [0] = 1 := by
  rw [decPoly_cons, decPoly_nil, add_zero, decMono_zero, ← X_one]; rfl

theorem decPoly_map_or (n x : ℕ) (l : List ℕ) :
    decPoly n (l.map fun y => x ||| y) = X (decMono n x) * decPoly n l := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, decPoly_cons, decPoly_cons, ih, mul_add, decMono_or, X_mul_X]

theorem decPoly_pmul (n : ℕ) (a b : List ℕ) : decPoly n (Enc.pmul a b) = decPoly n a * decPoly n b := by
  induction a with
  | nil => simp [Enc.pmul]
  | cons x a ih =>
    rw [Enc.pmul, List.flatMap_cons, decPoly_append, decPoly_map_or, decPoly_cons, add_mul]
    congr 1

theorem decPoly_plistProd (n : ℕ) (ls : List (List ℕ)) :
    decPoly n (Enc.plistProd ls) = (ls.map (decPoly n)).prod := by
  induction ls with
  | nil => simp [Enc.plistProd, decPoly_single_zero]
  | cons a ls ih => rw [Enc.plistProd, decPoly_pmul, ih, List.map_cons, List.prod_cons]

theorem decMono_two_pow {n r : ℕ} (hr : r < n) : decMono n (1 <<< r) = ⟨{⟨r, hr⟩}⟩ := by
  apply Mono.ext
  ext i
  simp only [decMono, Finset.mem_filter, Finset.mem_univ, true_and, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Finset.mem_singleton, decide_eq_true_eq]
  constructor
  · intro h; exact Fin.ext h.symm
  · intro h; subst h; rfl

theorem decPoly_var {n r : ℕ} [NeZero n] (hr : r < n) : decPoly n [1 <<< r] = Xv (Fin.ofNat n r) := by
  rw [decPoly_cons, decPoly_nil, add_zero, decMono_two_pow hr, Xv]
  have : Fin.ofNat n r = ⟨r, hr⟩ := Fin.ext (by rw [Fin.val_ofNat]; exact Nat.mod_eq_of_lt hr)
  rw [this]

theorem varsIn_decPoly {n nold : ℕ} {l : List ℕ} (h : ∀ c ∈ l, c < 2 ^ nold) :
    (decPoly n l).VarsIn (oldSet n nold) := by
  induction l with
  | nil => simpa using Poly.varsIn_zero
  | cons c l ih =>
    rw [decPoly_cons]
    refine Poly.VarsIn.add (Poly.varsIn_X ?_) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    intro i hi
    rw [mem_decMono] at hi
    simp only [oldSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_testBit (h c (List.mem_cons_self ..)) hi

theorem degLE_decPoly {n d : ℕ} {l : List ℕ} (h : ∀ c ∈ l, Enc.bitCount n c ≤ d) : (decPoly n l).DegLE d := by
  induction l with
  | nil => simpa using Poly.degLE_zero
  | cons c l ih =>
    rw [decPoly_cons]
    refine Poly.DegLE.add (Poly.degLE_X ?_) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    rw [deg_decMono]; exact h c (List.mem_cons_self ..)

/-- The coefficient of a decoded polynomial with distinct codes. -/
theorem coeff_decPoly {n : ℕ} : ∀ (l : List ℕ), l.Nodup → (∀ c ∈ l, c < 2 ^ n) → ∀ d : Mono (Fin n),
    (decPoly n l).coeff d = if ∃ c ∈ l, decMono n c = d then 1 else 0 := by
  intro l
  induction l with
  | nil => intro _ _ d; simp
  | cons c l ih =>
    intro hnd hlt d
    rw [List.nodup_cons] at hnd
    rw [decPoly_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, Finsupp.single_apply,
      ih hnd.2 (fun c' hc' => hlt c' (List.mem_cons_of_mem _ hc')) d]
    by_cases hd : decMono n c = d
    · rw [ite_eq_left hd]
      have : ¬ ∃ c' ∈ l, decMono n c' = d := by
        rintro ⟨c', hc', hc'd⟩
        have := decMono_eq_of_lt (hlt c' (List.mem_cons_of_mem _ hc')) (hlt c (List.mem_cons_self ..))
          (hc'd.trans hd.symm)
        subst this
        exact hnd.1 hc'
      rw [ite_eq_right this, ite_eq_left ⟨c, List.mem_cons_self .., hd⟩, add_zero]
    · rw [ite_eq_right hd, zero_add]
      congr 1
      apply propext
      constructor
      · rintro ⟨c', hc', h⟩; exact ⟨c', List.mem_cons_of_mem _ hc', h⟩
      · rintro ⟨c', hc', h⟩
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact absurd h hd
        · exact ⟨c', hc', h⟩

theorem support_decPoly {n : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ c ∈ l, c < 2 ^ n) :
    (decPoly n l).coeff.support = (l.map (decMono n)).toFinset := by
  ext d
  rw [Finsupp.mem_support_iff, coeff_decPoly l hnd hlt d, List.mem_toFinset, List.mem_map]
  split_ifs with h
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]; exact h
  · simp only [ne_eq, not_true_eq_false, false_iff]; exact h

theorem sup_toFinset_map (l : List ℕ) (f : ℕ → Mono (Fin n)) (g : Mono (Fin n) → ℕ) :
    (l.map f).toFinset.sup g = (l.map (g ∘ f)).foldr max 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.toFinset_cons, Finset.sup_insert, ih, List.map_cons, List.foldr_cons]
    rfl

theorem deg_decPoly {n : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ c ∈ l, c < 2 ^ n) :
    (decPoly n l).deg = Enc.edeg n l := by
  rw [Poly.deg, support_decPoly l hnd hlt, sup_toFinset_map, Enc.edeg]
  congr 1
  apply List.map_congr_left
  intro c _
  exact deg_decMono n c

/-! ## The functional `decEll` -/

theorem decEll_X (n : ℕ) (supp : List ℕ) (d : Mono (Fin n)) :
    decEll n supp (X d) = if supp.any (fun c => decide (decMono n c = d)) then 1 else 0 := by
  simp [decEll, coeff_X, Finsupp.linearCombination_single]

theorem decEll_X_code {n : ℕ} {supp : List ℕ} (hsupp : ∀ c ∈ supp, c < 2 ^ n) {t : ℕ} (ht : t < 2 ^ n) :
    decEll n supp (X (decMono n t)) = boolZ (Enc.ellMono (Enc.suppMask supp) t) := by
  rw [decEll_X, Enc.ellMono, boolZ]
  congr 1
  apply propext
  rw [List.any_eq_true, testBit_suppMask]
  constructor
  · rintro ⟨c, hc, h⟩
    rw [decide_eq_true_eq] at h
    rw [← decMono_eq_of_lt (hsupp c hc) ht h]
    exact hc
  · intro h
    exact ⟨t, h, by simp⟩

theorem decEll_one {n : ℕ} (supp : List ℕ) (h : (Enc.suppMask supp).testBit 0 = true) : decEll n supp 1 = 1 := by
  have : (1 : Poly (Fin n)) = X (decMono n 0) := by rw [decMono_zero]; rfl
  rw [this, decEll_X]
  rw [ite_eq_left]
  rw [List.any_eq_true]
  exact ⟨0, (testBit_suppMask supp 0).1 h, by simp⟩

/-- `ℓ₀(X μ · p)` for a decoded `p`, as a parity. -/
theorem decEll_X_mul_decPoly {n : ℕ} {supp : List ℕ} (hsupp : ∀ c ∈ supp, c < 2 ^ n) {μ : ℕ} (hμ : μ < 2 ^ n)
    {l : List ℕ} (hl : ∀ c ∈ l, c < 2 ^ n) :
    decEll n supp (X (decMono n μ) * decPoly n l) = boolZ (Enc.ellRow (Enc.suppMask supp) μ l) := by
  rw [← decPoly_map_or, Enc.ellRow, boolZ_xorList, decPoly, map_list_sum]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp]
  exact decEll_X_code hsupp (Nat.or_lt_two_pow hμ (hl c hc))

end ENS
