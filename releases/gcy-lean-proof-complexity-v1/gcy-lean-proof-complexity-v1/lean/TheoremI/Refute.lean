import TheoremI.SoundRefusal

/-!
# A kernel-computable checker for a sum certificate `1 ∈ R_D + Σ_i C_D(F, E_i)`, with a soundness proof

23 October 2026.

A *sum certificate* lists, for each package `E_i` of a family, admitted rows of `(F, E_i)` (base rows and companion
rows, multipliers over the old variables and the selectors of `E_i`) such that every per-package row sum is an old
polynomial `c_i` (so `c_i ∈ C_D(F, E_i)`) and the total `Σ_i c_i` is `1`.  This is the hypothesis of Proposition I.5
(`forced_refusal_step`), and by Proposition 6 (`one_mem_C_unionList_of_mem_sup`) it is an extended refutation of the
union: the obstruction breaks.  The battery's 502-row certificate for the pyramid's four packages has this shape.

The multiset arithmetic is done on parity bitmasks (`Nat`, kernel-accelerated): the codes of a package's rows are
compacted (`Enc.compact`: old bits stay, the package's selector bits move down to `nold, …`), and the bitmask with
bit `compact c` set iff `c` has odd multiplicity is `Enc.xorMask`.  The per-package condition "`c_i` is old" is
`mask < 2^(2^nold)`, and the total condition is "the xor of all masks is `1`" (only the empty monomial survives).
Soundness goes through `maskPoly`, the polynomial read off a mask, which is additive in xor
(`maskPoly_xor`) and equals the decoded row sum (`maskPoly_xorMask`).

* `Enc.checkSum`     : the checker; soundness `checkSum_sound` (`1 ∈ ⨆ E ∈ Es, C_D(F, E)`) and
  `checkSum_hasExtRefutation` (`1 ∈ C_D(F, ∪ Es)`).
-/

open Finset
open scoped Pointwise

namespace ENS

namespace Enc

/-- Move the selector bits of a package whose selectors are all `≥ nold + off` down to the positions `nold, …`:
old bits stay, bit `nold + off + j` goes to `nold + j`. Injective on codes whose bits are old or `≥ nold + off`. -/
def compact (nold off c : Nat) : Nat := (c &&& (2 ^ nold - 1)) ||| ((c >>> (nold + off)) <<< nold)

/-- The parity mask of a code list under the index map `f`: bit `f c` is set iff `c` has odd multiplicity. -/
def xorMask (f : Nat → Nat) (l : List Nat) : Nat := l.foldl (fun acc c => acc ^^^ (1 <<< f c)) 0

/-- Every selector of `E` is `≥ nold + off`. -/
def selFrom (nold off : Nat) (E : EPackage) : Bool := (eselectors E).all fun v => nold + off ≤ v

/-- The generator of a certificate row `(kind, index, μ)`: kind `0` = base generator `F[index]`, otherwise the
companion `index` of `E`. -/
def sumRowGen (n : Nat) (F : List EGen) (E : EPackage) (r : Nat × Nat × Nat) : Option EGen :=
  if r.1 = 0 then F[r.2.1]? else (egens n E)[r.2.1]?

/-- The monomial codes of the row `X μ · g` (multiplicity kept). -/
def sumRowCodes (n : Nat) (F : List EGen) (E : EPackage) (r : Nat × Nat × Nat) : List Nat :=
  match sumRowGen n F E r with
  | some g => g.poly.map fun c => r.2.2 ||| c
  | none => []

/-- The row is admitted: the generator exists, `μ < 2^n`, the bits of `μ` are old variables or selectors of `E`,
and `|μ| + charge ≤ D`. -/
def sumRowOk (n nold D : Nat) (F : List EGen) (E : EPackage) (r : Nat × Nat × Nat) : Bool :=
  match sumRowGen n F E r with
  | some g => r.2.2 < 2 ^ n &&
      ((List.range n).all fun b => !r.2.2.testBit b || (List.range nold ++ eselectors E).contains b) &&
      bitCount n r.2.2 + g.charge ≤ D
  | none => false

/-- All codes of a package's rows. -/
def pkgCodes (n : Nat) (F : List EGen) (E : EPackage) (rows : List (Nat × Nat × Nat)) : List Nat :=
  rows.flatMap (sumRowCodes n F E)

/-- The parity mask of a package's row sum, in compacted coordinates. -/
def pkgMask (n nold off : Nat) (F : List EGen) (E : EPackage) (rows : List (Nat × Nat × Nat)) : Nat :=
  xorMask (compact nold off) (pkgCodes n F E rows)

/-- **The sum-certificate checker.** `Es` lists the packages with their selector offsets (all selectors of `E_i`
are `≥ nold + off_i`); `cert` has one row list per package.  Every row is admitted for its package, every
per-package row sum is an old polynomial (its mask is `< 2^(2^nold)`), and the xor of the masks is `1`, i.e. the
total is the polynomial `1`. -/
def checkSum (n nold D : Nat) (F : List EGen) (Es : List (EPackage × Nat))
    (cert : List (List (Nat × Nat × Nat))) : Bool :=
  nold ≤ n && F.all (wfGen nold) && Es.all (fun x => wfPackage n nold x.1 && selFrom nold x.2 x.1) &&
  (Es.length == cert.length) &&
  (Es.zip cert).all (fun x => x.2.all (sumRowOk n nold D F x.1.1) &&
    pkgMask n nold x.1.2 F x.1.1 x.2 < 2 ^ 2 ^ nold) &&
  ((Es.zip cert).foldl (fun acc x => acc ^^^ pkgMask n nold x.1.2 F x.1.1 x.2) 0 == 1)

end Enc

/-! ## Characteristic two -/

theorem Poly.add_self {α : Type*} [DecidableEq α] (p : Poly α) : p + p = 0 := by
  rw [← two_smul (ZMod 2) p]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_smul]

/-- `k • p = (k % 2) • p` in characteristic two. -/
theorem Poly.nsmul_mod_two {α : Type*} [DecidableEq α] (k : ℕ) (p : Poly α) : k • p = (k % 2) • p := by
  conv_lhs => rw [← Nat.div_add_mod k 2]
  rw [add_nsmul, two_mul, add_nsmul, Poly.add_self, zero_add]

/-- A decoded code multiset is the sum of its distinct codes with their multiplicities. -/
theorem decPoly_eq_sum_count (n : ℕ) (M : List ℕ) :
    decPoly n M = ∑ c ∈ M.toFinset, M.count c • X (decMono n c) := by
  unfold decPoly
  exact Finset.sum_list_map_count M _

/-! ## Bits of the companion codes -/

section bits

variable {n nold : ℕ} {U : List ℕ}

theorem pmul_bits {a b : List ℕ} (ha : ∀ c ∈ a, ∀ i, c.testBit i = true → i ∈ U)
    (hb : ∀ c ∈ b, ∀ i, c.testBit i = true → i ∈ U) : ∀ c ∈ Enc.pmul a b, ∀ i, c.testBit i = true → i ∈ U := by
  intro c hc i hi
  simp only [Enc.pmul, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨x, hx, y, hy, rfl⟩ := hc
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h | h
  · exact ha x hx i h
  · exact hb y hy i h

theorem plistProd_bits : ∀ ls : List (List ℕ), (∀ l ∈ ls, ∀ c ∈ l, ∀ i, c.testBit i = true → i ∈ U) →
    ∀ c ∈ Enc.plistProd ls, ∀ i, c.testBit i = true → i ∈ U
  | [], _ => by
    intro c hc i hi
    simp only [Enc.plistProd, List.mem_singleton] at hc
    subst hc
    rw [Nat.zero_testBit] at hi
    exact absurd hi (by decide)
  | a :: ls, h => pmul_bits (h a (List.mem_cons_self ..))
      (plistProd_bits ls fun l hl => h l (List.mem_cons_of_mem _ hl))

theorem eselSum_bits {E : EPackage} {B : EBlock} (hB : B ∈ E.blocks)
    (hargs : ∀ g ∈ B.args, ∀ c ∈ g, c < 2 ^ nold) (u : ℕ) :
    ∀ c ∈ Enc.eselSum B u, ∀ i, c.testBit i = true → i ∈ List.range nold ++ Enc.eselectors E := by
  intro c hc
  simp only [Enc.eselSum, List.mem_flatten, List.mem_map] at hc
  obtain ⟨l, ⟨⟨r, g⟩, hrg, rfl⟩, hcl⟩ := hc
  obtain ⟨row, hrow, hr⟩ := mem_getD_sel (List.of_mem_zip hrg).1
  have hg := (List.of_mem_zip hrg).2
  refine pmul_bits ?_ ?_ c hcl
  · intro c hc i hi
    simp only [List.mem_singleton] at hc
    subst hc
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst hi
    exact List.mem_append_right _ (mem_eselectors.2 ⟨B, hB, row, hrow, hr⟩)
  · intro c hc i hi
    exact List.mem_append_left _ (List.mem_range.2 (lt_of_testBit (hargs g hg c hc) hi))

theorem efactor_bits {E : EPackage} {B : EBlock} (hB : B ∈ E.blocks)
    (hargs : ∀ g ∈ B.args, ∀ c ∈ g, c < 2 ^ nold) :
    ∀ c ∈ Enc.efactor B, ∀ i, c.testBit i = true → i ∈ List.range nold ++ Enc.eselectors E := by
  apply plistProd_bits
  intro l hl
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hl
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · simp only [List.mem_singleton] at h
    subst h
    intro i hi
    rw [Nat.zero_testBit] at hi
    exact absurd hi (by decide)
  · exact eselSum_bits hB hargs u c h

/-- Every monomial code of a companion of `E` has its bits among the old variables and the selectors of `E`. -/
theorem egens_bits {E : EPackage} (hwf : Enc.wfPackage n nold E = true) :
    ∀ g ∈ Enc.egens n E, ∀ c ∈ g.poly, ∀ i, c.testBit i = true → i ∈ List.range nold ++ Enc.eselectors E := by
  intro g hg
  simp only [Enc.egens, List.mem_flatMap, Enc.ecompanions, List.mem_map] at hg
  obtain ⟨B, hB, a, ha, rfl⟩ := hg
  obtain ⟨h1, -⟩ := wfPackage_sound hwf B hB
  refine pmul_bits ?_ (efactor_bits hB fun g hg => (h1 g hg).2)
  intro c hc i hi
  exact List.mem_append_left _ (List.mem_range.2 (lt_of_testBit ((h1 a ha).2 c hc) hi))

end bits

/-! ## The compaction map -/

section compact

variable {nold off : ℕ}

/-- The bits of `c` are old (`< nold`) or `≥ nold + off`. -/
def Good (nold off c : ℕ) : Prop := ∀ i, c.testBit i = true → i < nold ∨ nold + off ≤ i

theorem compact_inj {a b : ℕ} (ha : Good nold off a) (hb : Good nold off b)
    (h : Enc.compact nold off a = Enc.compact nold off b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < nold
  · have := congrArg (fun x => x.testBit i) h
    simpa [Enc.compact, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hi, Nat.not_le.2 hi] using this
  · by_cases hW : nold + off ≤ i
    · have := congrArg (fun x => x.testBit (i - (nold + off) + nold)) h
      have hj : nold ≤ i - (nold + off) + nold := by omega
      have hji : nold + off + (i - (nold + off) + nold - nold) = i := by omega
      have hji' : nold + off + (i - (nold + off)) = i := by omega
      simpa [Enc.compact, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, hj, Nat.not_lt.2 hj, hji, hji'] using this
    · have h1 : a.testBit i = false := by
        by_contra hc
        rcases ha i (by simpa using hc) with h | h <;> omega
      have h2 : b.testBit i = false := by
        by_contra hc
        rcases hb i (by simpa using hc) with h | h <;> omega
      rw [h1, h2]

theorem compact_of_lt {c : ℕ} (hc : c < 2 ^ nold) : Enc.compact nold off c = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < nold
  · simp [Enc.compact, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hi, Nat.not_le.2 hi]
  · have h1 : c.testBit i = false := testBit_eq_false_of_lt hc (Nat.not_lt.1 hi)
    have h2 : c.testBit (nold + off + (i - nold)) = false := testBit_eq_false_of_lt hc (by omega)
    simp [Enc.compact, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hi, Nat.not_lt.1 hi, h1, h2]

theorem lt_of_compact_lt {c : ℕ} (hc : Good nold off c) (h : Enc.compact nold off c < 2 ^ nold) : c < 2 ^ nold := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra hne
  have ht : c.testBit i = true := by simpa using hne
  rcases hc i ht with h1 | h1
  · omega
  · have hj : nold ≤ i - (nold + off) + nold := by omega
    have hji : nold + off + (i - (nold + off) + nold - nold) = i := by omega
    have hji' : nold + off + (i - (nold + off)) = i := by omega
    have hbit := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hj))
    simp [Enc.compact, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hj, Nat.not_lt.2 hj, hji, hji', ht] at hbit

end compact

/-! ## The parity mask -/

theorem testBit_foldl_xor (f : ℕ → ℕ) : ∀ (l : List ℕ) (a b : ℕ),
    (l.foldl (fun acc c => acc ^^^ (1 <<< f c)) a).testBit b =
      xor (a.testBit b) ((l.countP fun c => f c == b) % 2 == 1)
  | [], a, b => by simp
  | c :: l, a, b => by
    rw [List.foldl_cons, testBit_foldl_xor f l, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow,
      List.countP_cons]
    by_cases h : f c = b
    · rcases Nat.mod_two_eq_zero_or_one (l.countP fun c => f c == b) with h0 | h1
      · have : (List.countP (fun c => f c == b) l + 1) % 2 = 1 := by omega
        simp only [h, beq_self_eq_true, if_true, this, decide_true, h0]
        cases a.testBit b <;> rfl
      · have : (List.countP (fun c => f c == b) l + 1) % 2 = 0 := by omega
        simp only [h, beq_self_eq_true, if_true, this, decide_true, h1]
        cases a.testBit b <;> rfl
    · have hne : (f c == b) = false := beq_eq_false_iff_ne.2 h
      simp only [hne, if_false, add_zero, decide_eq_false h]
      cases a.testBit b <;> rfl

theorem testBit_xorMask (f : ℕ → ℕ) (l : List ℕ) (b : ℕ) :
    (Enc.xorMask f l).testBit b = ((l.countP fun c => f c == b) % 2 == 1) := by
  unfold Enc.xorMask
  rw [testBit_foldl_xor, Nat.zero_testBit, Bool.false_xor]

/-- With `compact` injective on the codes, the parity of `compact c` is the parity of `c`'s multiplicity. -/
theorem countP_compact {nold off : ℕ} {M : List ℕ} (hg : ∀ c ∈ M, Good nold off c) {c : ℕ} (hc : c ∈ M) :
    (M.countP fun c' => Enc.compact nold off c' == Enc.compact nold off c) = M.count c := by
  rw [List.count_eq_countP]
  apply List.countP_congr
  intro x hx
  simp only [beq_iff_eq]
  constructor
  · intro h; exact compact_inj (hg x hx) (hg c hc) h
  · rintro rfl; rfl

/-! ## The polynomial of a mask -/

/-- The polynomial read off a mask: the sum of the old monomials `b < 2^nold` whose bit is set. -/
noncomputable def maskPoly (n nold : ℕ) (P : ℕ) : Poly (Fin n) :=
  ∑ b ∈ Finset.range (2 ^ nold), if P.testBit b then X (decMono n b) else 0

theorem maskPoly_xor (n nold P Q : ℕ) : maskPoly n nold (P ^^^ Q) = maskPoly n nold P + maskPoly n nold Q := by
  unfold maskPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.testBit_xor]
  cases P.testBit b <;> cases Q.testBit b <;> simp [Poly.add_self]

theorem maskPoly_zero (n nold : ℕ) : maskPoly n nold 0 = 0 := by
  unfold maskPoly
  simp [Nat.zero_testBit]

theorem maskPoly_one (n nold : ℕ) : maskPoly n nold 1 = 1 := by
  unfold maskPoly
  have h1 : ∀ b, (1 : ℕ).testBit b = decide (0 = b) := fun b => by
    simpa using Nat.testBit_two_pow (n := 0) (m := b)
  simp only [h1, decide_eq_true_eq]
  rw [Finset.sum_ite_eq]
  rw [ite_eq_left (Finset.mem_range.2 (Nat.two_pow_pos nold)), decMono_zero, ← X_one]
  rfl

theorem maskPoly_varsIn (n nold P : ℕ) : (maskPoly n nold P).VarsIn (oldSet n nold) := by
  unfold maskPoly
  refine Poly.VarsIn.sum _ _ fun b hb => ?_
  split_ifs
  · refine Poly.varsIn_X ?_
    intro i hi
    rw [mem_decMono] at hi
    simp only [oldSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_testBit (Finset.mem_range.1 hb) hi
  · exact Poly.varsIn_zero

theorem maskPoly_foldl {β : Type*} (n nold : ℕ) (g : β → ℕ) : ∀ (L : List β) (a : ℕ),
    maskPoly n nold (L.foldl (fun acc x => acc ^^^ g x) a) =
      maskPoly n nold a + (L.map fun x => maskPoly n nold (g x)).sum
  | [], a => by simp
  | x :: L, a => by
    rw [List.foldl_cons, maskPoly_foldl n nold g L, maskPoly_xor, List.map_cons, List.sum_cons, add_assoc]

/-- **The mask reads back the row sum.** If the codes of `M` are good for `(nold, off)` and the mask is below
`2^(2^nold)` (the reduced polynomial is old), then `maskPoly (xorMask M) = decPoly M`. -/
theorem maskPoly_xorMask {n nold off : ℕ} {M : List ℕ} (hg : ∀ c ∈ M, Good nold off c)
    (hlt : Enc.xorMask (Enc.compact nold off) M < 2 ^ 2 ^ nold) :
    maskPoly n nold (Enc.xorMask (Enc.compact nold off) M) = decPoly n M := by
  set P := Enc.xorMask (Enc.compact nold off) M with hP
  have hodd : ∀ c ∈ M, M.count c % 2 = 1 → c < 2 ^ nold := by
    intro c hc h1
    have hb : P.testBit (Enc.compact nold off c) = true := by
      rw [hP, testBit_xorMask, countP_compact hg hc, h1]; rfl
    have hlt' : Enc.compact nold off c < 2 ^ nold := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.not_lt.1 hge)))
      rw [hb] at this
      exact Bool.noConfusion this
    exact lt_of_compact_lt (hg c hc) hlt'
  rw [decPoly_eq_sum_count]
  have hrhs : ∑ c ∈ M.toFinset, M.count c • X (decMono n c) =
      ∑ c ∈ M.toFinset.filter (fun c => M.count c % 2 = 1), X (decMono n c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Poly.nsmul_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (M.count c) with h0 | h0 <;> simp [h0]
  rw [hrhs]
  unfold maskPoly
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨hb, hbit⟩
    rw [hP, testBit_xorMask, beq_iff_eq] at hbit
    have hpos : 0 < M.countP fun c => Enc.compact nold off c == b := by omega
    obtain ⟨c, hc, hcb⟩ := List.countP_pos_iff.1 hpos
    rw [beq_iff_eq] at hcb
    have hcnt : M.count c % 2 = 1 := by
      rw [← countP_compact hg hc, hcb]; exact hbit
    have hclt := hodd c hc hcnt
    rw [compact_of_lt hclt] at hcb
    subst hcb
    exact ⟨hc, hcnt⟩
  · rintro ⟨hc, hcnt⟩
    have hclt := hodd b hc hcnt
    refine ⟨hclt, ?_⟩
    rw [hP, testBit_xorMask, beq_iff_eq]
    have := countP_compact hg hc
    rw [compact_of_lt hclt] at this
    rw [this, hcnt]

/-! ## Soundness of the row checks -/

section sum

variable {n nold D : ℕ} [NeZero n] {F : List EGen} {E : EPackage}

omit [NeZero n] in
theorem sumRowOk_sound {r : ℕ × ℕ × ℕ} (hr : Enc.sumRowOk n nold D F E r = true) :
    ∃ g, Enc.sumRowGen n F E r = some g ∧ (g ∈ F ∨ g ∈ Enc.egens n E) ∧ r.2.2 < 2 ^ n ∧
      (∀ i, r.2.2.testBit i = true → i ∈ List.range nold ++ Enc.eselectors E) ∧
      Enc.bitCount n r.2.2 + g.charge ≤ D := by
  unfold Enc.sumRowOk at hr
  cases hg : Enc.sumRowGen n F E r with
  | none => rw [hg] at hr; simp at hr
  | some g =>
    rw [hg] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hr
    refine ⟨g, rfl, ?_, hr.1.1, ?_, hr.2⟩
    · unfold Enc.sumRowGen at hg
      split_ifs at hg
      · exact Or.inl (List.mem_of_getElem? hg)
      · exact Or.inr (List.mem_of_getElem? hg)
    · intro i hi
      have hin : i < n := lt_of_testBit hr.1.1 hi
      rcases hr.1.2 i (List.mem_range.2 hin) with h | h
      · rw [hi] at h; exact absurd h (by decide)
      · exact (List.contains_iff_mem).1 h

/-- An admitted certificate row decodes to an element of `W_D(F, E)`. -/
theorem sumRow_mem (hnn : nold ≤ n) (hwf : Enc.wfPackage n nold E = true) {r : ℕ × ℕ × ℕ}
    (hr : Enc.sumRowOk n nold D F E r = true) :
    decPoly n (Enc.sumRowCodes n F E r) ∈ Wext (oldSet n nold) D (F.map (decGen n)) (decPackage n E) := by
  obtain ⟨g, hg, hmem, hμ, hbits, hd⟩ := sumRowOk_sound hr
  have hgen : decGen n g ∈ F.map (decGen n) ++ (decPackage n E).gens := by
    rcases hmem with h | h
    · exact List.mem_append_left _ (List.mem_map.2 ⟨g, h, rfl⟩)
    · rw [decPackage_gens hnn hwf]
      exact List.mem_append_right _ (List.mem_map.2 ⟨g, h, rfl⟩)
  unfold Enc.sumRowCodes
  rw [hg, decPoly_map_or]
  exact row_mem_W hgen (subset_of_bits_subset_U hwf hμ hbits) (by rw [deg_decMono]; exact hd)

omit [NeZero n] in
/-- The codes of an admitted row have their bits among the old variables and the selectors of `E`. -/
theorem sumRowCodes_bits (hwf : Enc.wfPackage n nold E = true) (hF : ∀ g ∈ F, Enc.wfGen nold g = true)
    {r : ℕ × ℕ × ℕ} (hr : Enc.sumRowOk n nold D F E r = true) :
    ∀ c ∈ Enc.sumRowCodes n F E r, ∀ i, c.testBit i = true → i ∈ List.range nold ++ Enc.eselectors E := by
  obtain ⟨g, hg, hmem, -, hbits, -⟩ := sumRowOk_sound hr
  intro c hc i hi
  unfold Enc.sumRowCodes at hc
  rw [hg] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h | h
  · exact hbits i h
  · rcases hmem with hgF | hgE
    · exact List.mem_append_left _ (List.mem_range.2 (lt_of_testBit ((wfGen_sound (hF g hgF)).2 c₀ hc₀) h))
    · exact egens_bits hwf g hgE c₀ hc₀ i h

/-- The row sum of a package's certificate rows lies in `W_D(F, E)`. -/
theorem pkgCodes_mem (hnn : nold ≤ n) (hwf : Enc.wfPackage n nold E = true) {rows : List (ℕ × ℕ × ℕ)}
    (hrows : ∀ r ∈ rows, Enc.sumRowOk n nold D F E r = true) :
    decPoly n (Enc.pkgCodes n F E rows) ∈ Wext (oldSet n nold) D (F.map (decGen n)) (decPackage n E) := by
  unfold Enc.pkgCodes
  rw [decPoly_flatMap]
  refine listSum_mem _ _ ?_
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact sumRow_mem hnn hwf (hrows r hr)

omit [NeZero n] in
/-- With all selectors of `E` at positions `≥ nold + off`, the codes of the certificate rows are good. -/
theorem pkgCodes_good {off : ℕ} (hwf : Enc.wfPackage n nold E = true) (hF : ∀ g ∈ F, Enc.wfGen nold g = true)
    (hsel : Enc.selFrom nold off E = true) {rows : List (ℕ × ℕ × ℕ)}
    (hrows : ∀ r ∈ rows, Enc.sumRowOk n nold D F E r = true) :
    ∀ c ∈ Enc.pkgCodes n F E rows, Good nold off c := by
  simp only [Enc.selFrom, List.all_eq_true, decide_eq_true_eq] at hsel
  intro c hc i hi
  simp only [Enc.pkgCodes, List.mem_flatMap] at hc
  obtain ⟨r, hr, hcr⟩ := hc
  rcases List.mem_append.1 (sumRowCodes_bits hwf hF (hrows r hr) c hcr i hi) with h | h
  · exact Or.inl (List.mem_range.1 h)
  · exact Or.inr (hsel i h)

/-- If the mask of the row sum is below `2^(2^nold)`, the row sum lies in `C_D(F, E)` and equals the mask's
polynomial. -/
theorem pkgCodes_mem_C {off : ℕ} (hnn : nold ≤ n) (hwf : Enc.wfPackage n nold E = true)
    (hF : ∀ g ∈ F, Enc.wfGen nold g = true) (hsel : Enc.selFrom nold off E = true) {rows : List (ℕ × ℕ × ℕ)}
    (hrows : ∀ r ∈ rows, Enc.sumRowOk n nold D F E r = true)
    (hlt : Enc.pkgMask n nold off F E rows < 2 ^ 2 ^ nold) :
    decPoly n (Enc.pkgCodes n F E rows) ∈ C (oldSet n nold) D (F.map (decGen n)) (decPackage n E) ∧
    maskPoly n nold (Enc.pkgMask n nold off F E rows) = decPoly n (Enc.pkgCodes n F E rows) := by
  have hgood := pkgCodes_good hwf hF hsel hrows
  have heq : maskPoly n nold (Enc.pkgMask n nold off F E rows) = decPoly n (Enc.pkgCodes n F E rows) :=
    maskPoly_xorMask hgood hlt
  refine ⟨Submodule.mem_inf.2 ⟨pkgCodes_mem hnn hwf hrows, ?_⟩, heq⟩
  rw [mem_A, ← heq]
  exact maskPoly_varsIn n nold _

/-- **Soundness of the sum-certificate checker**: `1 ∈ Σ_i C_D(F, E_i)` (the hypothesis of Proposition I.5). -/
theorem checkSum_sound {Es : List (EPackage × ℕ)} {cert : List (List (ℕ × ℕ × ℕ))}
    (h : Enc.checkSum n nold D F Es cert = true) :
    (1 : Poly (Fin n)) ∈ ⨆ E ∈ Es.map (fun x => decPackage n x.1), C (oldSet n nold) D (F.map (decGen n)) E := by
  simp only [Enc.checkSum, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hnn, hF⟩, hEs⟩, -⟩, hzip⟩, hone⟩ := h
  have hparts : ∀ x ∈ Es.zip cert,
      decPoly n (Enc.pkgCodes n F x.1.1 x.2) ∈ C (oldSet n nold) D (F.map (decGen n)) (decPackage n x.1.1) ∧
      maskPoly n nold (Enc.pkgMask n nold x.1.2 F x.1.1 x.2) = decPoly n (Enc.pkgCodes n F x.1.1 x.2) := by
    intro x hx
    have hE := (List.of_mem_zip hx).1
    exact pkgCodes_mem_C hnn (hEs _ hE).1 hF (hEs _ hE).2 (hzip x hx).1 (hzip x hx).2
  have htot : (1 : Poly (Fin n)) = ((Es.zip cert).map fun x => decPoly n (Enc.pkgCodes n F x.1.1 x.2)).sum := by
    rw [← maskPoly_one n nold, ← hone, maskPoly_foldl, maskPoly_zero, zero_add]
    congr 1
    apply List.map_congr_left
    intro x hx
    exact (hparts x hx).2
  rw [htot]
  refine listSum_mem _ _ ?_
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  have hE : x.1 ∈ Es := (List.of_mem_zip hx).1
  exact Submodule.mem_iSup_of_mem (decPackage n x.1.1)
    (Submodule.mem_iSup_of_mem (List.mem_map.2 ⟨x.1, hE, rfl⟩) (hparts x hx).1)

/-- **The obstruction breaks**: by Proposition 6, a sum certificate is an extended refutation of the union. -/
theorem checkSum_hasExtRefutation {Es : List (EPackage × ℕ)} {cert : List (List (ℕ × ℕ × ℕ))}
    (h : Enc.checkSum n nold D F Es cert = true) :
    HasExtRefutation (oldSet n nold) D (F.map (decGen n))
      (Package.unionList (Es.map fun x => decPackage n x.1)) :=
  one_mem_C_unionList_of_mem_sup _ _ (checkSum_sound h)

end sum

end ENS
