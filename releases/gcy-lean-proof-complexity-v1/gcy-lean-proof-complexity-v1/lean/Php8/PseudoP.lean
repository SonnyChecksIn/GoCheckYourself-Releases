import TheoremI.DesignSplit

/-!
# The per-step certificate checker with an oracle base functional, and its soundness

Sonny, 23 October 2026. Private. lean-php8-instance-001.

`Enc.checkPseudo` (Checker.lean) stores `ℓ₀` as ONE bitmask over all monomial codes (`suppMask`); with 72 old
variables that mask would have `2^72` bits, so it cannot be used for PHP_8.  `Enc.checkPseudoP` below takes `ℓ₀`
as a support oracle `pred : Nat → Bool` instead (exactly as `checkDesign` does), and enumerates the admitted rows
through `rowsOk` (DesignSplit.lean), so that the enumeration can be cut into kernel-sized chunks with
`rowsOk_cons` and reassembled by `checkPseudoP_of_parts`.

Soundness: `checkPseudoP_sound` gives `IsBaseDesign … (decEllP n pred) …` and
`IsPseudoCompletion … (decEllP n pred) … (decPackage n E) (decPhi n φ)`, the hypotheses of Theorem I for that
package, exactly as `checkPseudo_sound` does for `decEll n supp`.  The proofs are those of Sound.lean with the
bitmask lemmas (`decEll_X_code`, `decEll_X_mul_decPoly`) replaced by the oracle lemmas of SoundDesign.lean
(`decEllP_X_code`, `decEllP_X_mul_decPoly`).

`pairwiseDisjointSel` checks that a list of encoded packages has pairwise disjoint selectors
(`pairwiseDisjointSel_sound`), the freshness hypothesis of Theorem I's list form.
-/

open Finset
open scoped Pointwise

namespace ENS

deriving instance DecidableEq for EGen

namespace Enc

/-- `ℓ_φ` on a monomial code `t = m₀ s`: `ℓ₀(φ_s m₀)`, with `ℓ₀` given by the oracle `pred`. -/
def ellPhiMonoP (nold : Nat) (pred : Nat → Bool) (φ : List (Nat × List Nat)) (t : Nat) : Bool :=
  let s := selPart nold t
  let m0 := oldPart nold t
  if s = 0 then pred m0 else xorList ((phiLookup φ s).map fun μ => pred (μ ||| m0))

/-- The admitted rows of one generator `(poly, charge)` with multipliers over `bits`, checked by the oracle `p`
(`rowsOk` with `fixed = 0`). -/
def genRowsOk (bits : List Nat) (D : Nat) (p : Nat → Bool) (poly : List Nat) (charge : Nat) : Bool :=
  if charge ≤ D then rowsOk p poly 0 bits (D - charge) else true

/-- Mod-2 reduction of a code list: codes of even multiplicity cancel (`decPoly_reduceList`). -/
def reduceList : List Nat → List Nat
  | [] => []
  | c :: l => if l.contains c then reduceList (l.erase c) else c :: reduceList l
termination_by l => l.length
decreasing_by all_goals simp_wf <;> first | exact List.length_erase_le | omega

/-- The companions with reduced polynomials (same charges). -/
def egensRed (n : Nat) (E : EPackage) : List EGen := (egens n E).map fun g => ⟨reduceList g.poly, g.charge⟩

/-- `p` holds on `fixed ||| μ` for every submask `μ` of `bits` with at most `k` bits, computed as a fold (no
intermediate list): the kernel-fast form of `(submasks bits k).all fun μ => p (fixed ||| μ)` (`allSub_eq`). -/
def allSub (p : Nat → Bool) (fixed : Nat) : List Nat → Nat → Bool
  | [], _ => p fixed
  | _ :: _, 0 => p fixed
  | b :: bs, k + 1 => allSub p fixed bs (k + 1) && allSub p (fixed ||| (1 <<< b)) bs k

/-- `rowsOk` in the fold form (`rowsOkF_eq`); the leaf theorems are evaluated in this form. -/
def rowsOkF (pred : Nat → Bool) (poly : List Nat) (fixed : Nat) (bits : List Nat) (k : Nat) : Bool :=
  allSub (fun μ => xorList (poly.map fun c => pred (μ ||| c)) = false) fixed bits k

/-- **The per-step certificate checker with an oracle `ℓ₀`.** Well-formedness, `ℓ₀ 1 = 1`, `ℓ₀` kills every
admitted base row with an old multiplier, `ℓ_φ` kills every admitted companion row (multipliers over the old
variables and the selectors of `E`). -/
def checkPseudoP (n nold D : Nat) (F : List EGen) (E : EPackage) (pred : Nat → Bool)
    (φ : List (Nat × List Nat)) : Bool :=
  wfCommon n nold F E [] && wfPhi n nold φ && pred 0 &&
    (F.all fun g => genRowsOk (List.range nold) D pred g.poly g.charge) &&
    ((egensRed n E).all fun g =>
      genRowsOk (List.range nold ++ eselectors E) D (ellPhiMonoP nold pred φ) g.poly g.charge)

/-- Pairwise disjoint selector lists. -/
def pairwiseDisjointSel : List EPackage → Bool
  | [] => true
  | E :: Es => Es.all (disjointSel E) && pairwiseDisjointSel Es

end Enc

/-! ## Mod-2 reduction of code lists -/

section reduce

variable {n : ℕ}

theorem mem_of_mem_reduceList : ∀ l : List ℕ, ∀ c ∈ Enc.reduceList l, c ∈ l
  | [], c, h => by simp [Enc.reduceList] at h
  | a :: l, c, h => by
    unfold Enc.reduceList at h
    split_ifs at h with ha
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_erase (mem_of_mem_reduceList _ c h))
    · rcases List.mem_cons.1 h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_mem_reduceList _ c h')
termination_by l => l.length
decreasing_by all_goals simp_wf <;> first | exact List.length_erase_le | omega

theorem decPoly_perm {l l' : List ℕ} (h : l.Perm l') : decPoly n l = decPoly n l' := by
  unfold decPoly
  exact (h.map _).sum_eq

theorem X_add_self (m : Mono (Fin n)) : (X m : Poly (Fin n)) + X m = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from by decide, zero_smul]

/-- Reduction mod 2 does not change the encoded polynomial. -/
theorem decPoly_reduceList : ∀ l : List ℕ, decPoly n (Enc.reduceList l) = decPoly n l
  | [] => by rw [Enc.reduceList]
  | a :: l => by
    unfold Enc.reduceList
    split_ifs with ha
    · rw [decPoly_reduceList (l.erase a), decPoly_cons,
        decPoly_perm (List.perm_cons_erase (List.contains_iff_mem.1 ha)), decPoly_cons, ← add_assoc,
        X_add_self, zero_add]
    · rw [decPoly_cons, decPoly_reduceList l, decPoly_cons]
termination_by l => l.length
decreasing_by all_goals simp_wf <;> first | exact List.length_erase_le | omega

end reduce

/-! ## Values of the oracle functional -/

section values

variable {n nold : ℕ} {pred : ℕ → Bool} {φ : List (ℕ × List ℕ)}

theorem decEllP_decPoly (pred : ℕ → Bool) {l : List ℕ} (hl : ∀ c ∈ l, c < 2 ^ n) :
    decEllP n pred (decPoly n l) = boolZ (Enc.xorList (l.map pred)) := by
  rw [boolZ_xorList, decPoly, map_list_sum]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact decEllP_X_code pred (hl c hc)

/-- `ℓ_φ` on a monomial code, computed by the oracle checker. -/
theorem ellPhiMonoP_eq (hwf : Enc.wfPhi n nold φ = true) (hnn : nold ≤ n) {t : ℕ} (ht : t < 2 ^ n) :
    boolZ (Enc.ellPhiMonoP nold pred φ t) =
      decEllP n pred (Psi (oldSet n nold) (decPhi n φ) (X (decMono n t))) := by
  rw [Psi_X, ← decMono_selPart, ← decMono_oldPart, Mono.eta]
  simp only [Enc.ellPhiMonoP]
  by_cases hs : Enc.selPart nold t = 0
  · rw [if_pos hs, hs, decMono_zero]
    simp only
    rw [decPhi_empty, one_mul, decEllP_X_code pred (oldPart_lt ht)]
  · rw [if_neg hs, decPhi_code hwf hs (selPart_lt ht), decPoly_mul_X_code, decEllP_decPoly pred]
    · simp only [List.map_map]; rfl
    · intro c hc
      rw [List.mem_map] at hc
      obtain ⟨μ, hμ, rfl⟩ := hc
      refine Nat.or_lt_two_pow ?_ (oldPart_lt ht)
      unfold Enc.phiLookup at hμ
      cases hf : φ.find? (fun e => e.1 == Enc.selPart nold t) with
      | none => rw [hf] at hμ; simp at hμ
      | some e =>
        rw [hf] at hμ
        have he := List.mem_of_find?_eq_some hf
        exact lt_of_lt_of_le (((wfPhi_sound hwf).2 e he).2.2 μ hμ).1 (two_pow_le_two_pow hnn)

/-- `ℓ_φ (X μ · p)` for a decoded `p`, computed by the oracle checker. -/
theorem ellPhiRowP_eq (hwf : Enc.wfPhi n nold φ = true) (hnn : nold ≤ n) {μ : ℕ} (hμ : μ < 2 ^ n)
    {l : List ℕ} (hl : ∀ c ∈ l, c < 2 ^ n) :
    boolZ (Enc.xorList (l.map fun c => Enc.ellPhiMonoP nold pred φ (μ ||| c))) =
      decEllP n pred (Psi (oldSet n nold) (decPhi n φ) (X (decMono n μ) * decPoly n l)) := by
  rw [← decPoly_map_or, boolZ_xorList, decPoly, map_list_sum, map_list_sum]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp]
  exact ellPhiMonoP_eq hwf hnn (Nat.or_lt_two_pow hμ (hl c hc))

end values

/-! ## Soundness of `checkPseudoP` -/

section pseudo

variable {n nold D : ℕ} [NeZero n] {F : List EGen} {E : EPackage} {pred : ℕ → Bool} {φ : List (ℕ × List ℕ)}

theorem checkBaseP_sound (hnn : nold ≤ n) (hF : ∀ g ∈ F, Enc.wfGen nold g = true) (h0 : pred 0 = true)
    (h : (F.all fun g => Enc.genRowsOk (List.range nold) D pred g.poly g.charge) = true) :
    IsBaseDesign (oldSet n nold) (decEllP n pred) D (F.map (decGen n)) := by
  simp only [List.all_eq_true] at h
  refine ⟨decEllP_one pred h0, ?_⟩
  intro p hp
  have : R (oldSet n nold) D (F.map (decGen n)) ≤ LinearMap.ker (decEllP n pred) := by
    rw [R, W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    obtain ⟨c, hc, rfl⟩ := exists_code m
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hcode := h g hg
    have hchg : g.charge ≤ D := by
      have := hd; simp only [decGen] at this; omega
    unfold Enc.genRowsOk Enc.rowsOk at hcode
    rw [if_pos hchg, List.all_eq_true] at hcode
    have hmem : c ∈ Enc.submasks (List.range nold) (D - g.charge) := by
      refine mem_submasks _ _ c hc (bits_subset_old hc hm) ?_
      rw [← deg_decMono]; simp only [decGen] at hd; omega
    have hrow := hcode c hmem
    rw [decide_eq_true_eq] at hrow
    simp only [Nat.zero_or] at hrow
    have hgl : ∀ c ∈ g.poly, c < 2 ^ n :=
      fun c hc => lt_of_lt_of_le ((wfGen_sound (hF g hg)).2 c hc) (two_pow_le_two_pow hnn)
    rw [decGen, decEllP_X_mul_decPoly pred hc hgl, hrow]
    rfl
  exact LinearMap.mem_ker.1 (this hp)

/-- **Soundness of the oracle per-step certificate checker.** -/
theorem checkPseudoP_sound (h : Enc.checkPseudoP n nold D F E pred φ = true) :
    IsBaseDesign (oldSet n nold) (decEllP n pred) D (F.map (decGen n)) ∧
    IsPseudoCompletion (oldSet n nold) (decEllP n pred) D (F.map (decGen n)) (decPackage n E) (decPhi n φ) := by
  simp only [Enc.checkPseudoP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hcommon, hphi⟩, h0⟩, hbase⟩, hcomp⟩ := h
  obtain ⟨hnn, -, hF, hwf⟩ := wfCommon_sound hcommon
  have hℓ := checkBaseP_sound (n := n) hnn hF h0 hbase
  refine ⟨hℓ, ?_⟩
  have hFv : ∀ f ∈ F.map (decGen n), f.poly.VarsIn (oldSet n nold) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact varsIn_decPoly (wfGen_sound (hF g hg)).2
  refine isPseudoCompletion_of_companions _ hℓ hFv (decPhi_empty φ) (decPhi_varsIn hphi) (decPhi_degLE hphi) ?_
  intro g' hg' m hm hd
  rw [decPackage_gens hnn hwf] at hg'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
  obtain ⟨c, hc, rfl⟩ := exists_code m
  simp only [List.all_eq_true] at hcomp
  have hcode := hcomp ⟨Enc.reduceList g.poly, g.charge⟩ (List.mem_map.2 ⟨g, hg, rfl⟩)
  have hchg : g.charge ≤ D := by
    have := hd; simp only [decGen] at this; omega
  unfold Enc.genRowsOk Enc.rowsOk at hcode
  try simp only at hcode
  rw [if_pos hchg, List.all_eq_true] at hcode
  have hmem : c ∈ Enc.submasks (List.range nold ++ Enc.eselectors E) (D - g.charge) := by
    refine mem_submasks _ _ c hc (bits_subset_U hwf hc hm) ?_
    rw [← deg_decMono]; simp only [decGen] at hd; omega
  have hrow := hcode c hmem
  rw [decide_eq_true_eq] at hrow
  simp only [Nat.zero_or] at hrow
  have hgl : ∀ c ∈ Enc.reduceList g.poly, c < 2 ^ n :=
    fun c hc => egens_codes_lt hnn hwf g hg c (mem_of_mem_reduceList _ c hc)
  rw [decGen]
  try simp only
  rw [← decPoly_reduceList g.poly, ← ellPhiRowP_eq hphi hnn hc hgl, hrow]
  rfl

/-- The well-formedness part of a positive verdict. -/
theorem checkPseudoP_wfCommon (h : Enc.checkPseudoP n nold D F E pred φ = true) :
    Enc.wfCommon n nold F E [] = true := by
  simp only [Enc.checkPseudoP, Bool.and_eq_true] at h
  exact h.1.1.1.1

end pseudo

/-! ## The fold form of the row enumeration, and the degree-one append split -/

section fold

theorem allSub_eq (p : ℕ → Bool) (fixed : ℕ) :
    ∀ (bits : List ℕ) (k : ℕ), Enc.allSub p fixed bits k = (Enc.submasks bits k).all fun μ => p (fixed ||| μ)
  | [], k => by
    cases k <;> simp [Enc.allSub, Enc.submasks, Nat.or_zero]
  | _ :: _, 0 => by simp [Enc.allSub, Enc.submasks, Nat.or_zero]
  | b :: bs, k + 1 => by
    rw [Enc.allSub, allSub_eq p fixed bs (k + 1), allSub_eq p (fixed ||| 1 <<< b) bs k, Enc.submasks,
      List.all_append, List.all_map]
    congr 1
    apply congrArg
    funext μ
    simp only [Function.comp]
    rw [show fixed ||| (μ ||| 1 <<< b) = fixed ||| 1 <<< b ||| μ by rw [Nat.or_comm μ, ← Nat.or_assoc]]

theorem rowsOkF_eq (pred : ℕ → Bool) (poly : List ℕ) (fixed : ℕ) (bits : List ℕ) (k : ℕ) :
    Enc.rowsOkF pred poly fixed bits k = Enc.rowsOk pred poly fixed bits k := by
  unfold Enc.rowsOkF Enc.rowsOk
  rw [allSub_eq]

theorem submasks_zero (l : List ℕ) : Enc.submasks l 0 = [0] := by
  cases l <;> rfl

theorem submasks_one_cons (a : ℕ) (l : List ℕ) :
    Enc.submasks (a :: l) 1 = Enc.submasks l 1 ++ [0 ||| 1 <<< a] := by
  rw [Enc.submasks, submasks_zero]
  rfl

theorem zero_mem_submasks_one : ∀ l : List ℕ, 0 ∈ Enc.submasks l 1
  | [] => by simp [Enc.submasks]
  | a :: l => by rw [submasks_one_cons]; exact List.mem_append_left _ (zero_mem_submasks_one l)

theorem all_submasks_one_append (f : ℕ → Bool) :
    ∀ (A B : List ℕ), (Enc.submasks (A ++ B) 1).all f = ((Enc.submasks A 1).all f && (Enc.submasks B 1).all f)
  | [], B => by
    simp only [List.nil_append, Enc.submasks, List.all_cons, List.all_nil, Bool.and_true]
    cases h : (Enc.submasks B 1).all f
    · simp
    · rw [List.all_eq_true] at h
      rw [h 0 (zero_mem_submasks_one B)]
      rfl
  | a :: A, B => by
    rw [List.cons_append, submasks_one_cons, submasks_one_cons, List.all_append, List.all_append,
      all_submasks_one_append f A B]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    cases f (0 ||| 1 <<< a) <;> cases (Enc.submasks A 1).all f <;> cases (Enc.submasks B 1).all f <;> rfl

/-- Degree-one rows split along a partition of the variable list. -/
theorem rowsOk_append_one (pred : ℕ → Bool) (poly : List ℕ) (fixed : ℕ) (A B : List ℕ) :
    Enc.rowsOk pred poly fixed (A ++ B) 1 =
      (Enc.rowsOk pred poly fixed A 1 && Enc.rowsOk pred poly fixed B 1) := by
  unfold Enc.rowsOk
  exact all_submasks_one_append _ A B

end fold

/-! ## Reassembling the verdict from parts -/

section parts

variable {n nold D : ℕ} {F : List EGen} {E : EPackage} {pred : ℕ → Bool} {φ : List (ℕ × List ℕ)}

/-- One generator's rows from the enumeration with `fixed = 0` (the root of a `rowsOk_cons` split tree). -/
theorem genRowsOk_of_rowsOk {bits : List ℕ} {p : ℕ → Bool} {poly : List ℕ} {charge : ℕ} (h : charge ≤ D)
    (hr : Enc.rowsOk p poly 0 bits (D - charge) = true) : Enc.genRowsOk bits D p poly charge = true := by
  unfold Enc.genRowsOk
  rw [if_pos h]
  exact hr

/-- The verdict of `checkPseudoP` from its five parts. -/
theorem checkPseudoP_of_parts (hc : Enc.wfCommon n nold F E [] = true) (hphi : Enc.wfPhi n nold φ = true)
    (h0 : pred 0 = true)
    (hF : (F.all fun g => Enc.genRowsOk (List.range nold) D pred g.poly g.charge) = true)
    (hE : ((Enc.egensRed n E).all fun g =>
      Enc.genRowsOk (List.range nold ++ Enc.eselectors E) D (Enc.ellPhiMonoP nold pred φ) g.poly g.charge) = true) :
    Enc.checkPseudoP n nold D F E pred φ = true := by
  unfold Enc.checkPseudoP
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨hc, hphi⟩, h0⟩, hF⟩, hE⟩

end parts

/-! ## Pairwise disjoint selectors -/

theorem pairwiseDisjointSel_sound {n nold : ℕ} [NeZero n] :
    ∀ Es : List EPackage, (∀ E ∈ Es, Enc.wfPackage n nold E = true) → Enc.pairwiseDisjointSel Es = true →
      (Es.map fun E => (decPackage n E).sel).Pairwise Disjoint
  | [], _, _ => List.Pairwise.nil
  | E :: Es, hwf, h => by
    simp only [Enc.pairwiseDisjointSel, Bool.and_eq_true, List.all_eq_true] at h
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, pairwiseDisjointSel_sound Es (fun E' hE' => hwf E' (List.mem_cons_of_mem _ hE')) h.2⟩
    intro s hs
    obtain ⟨E', hE', rfl⟩ := List.mem_map.1 hs
    exact disjointSel_sound (hwf E (List.mem_cons_self ..)) (hwf E' (List.mem_cons_of_mem _ hE')) (h.1 E' hE')

end ENS
