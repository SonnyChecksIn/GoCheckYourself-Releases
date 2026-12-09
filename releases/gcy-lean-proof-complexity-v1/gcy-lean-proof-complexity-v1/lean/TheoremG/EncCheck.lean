import TheoremI.Refute
import TheoremG.CompletionFloor

/-!
# Kernel checkers for an extended refutation and for an `e`-completion, with soundness proofs

24 October 2026.

Same encoding as `TheoremI.Checker` (variables `Fin n` ↔ bits, monomials ↔ bitmasks, polynomials ↔ code lists
with F2 multiplicity, old variables `0 … nold-1`).  Two new checkers, both decided by the kernel (`decide +kernel`):

* `Enc.checkExt n nold D F E rows` : every row is admitted (the row predicate `sumRowOk` of `Refute.lean`) and the
  rows sum to exactly `1`.  The sum is put in canonical form by bottom-up merging of sorted code lists with F2
  cancellation (`Enc.canon`); only "the decoded polynomial is unchanged" is used for soundness
  (`decPoly_canon`), never that the result is sorted.  Soundness `checkExt_sound`: `HasExtRefutation`.
  With the empty package it checks a plain Nullstellensatz refutation (`checkExt_sound_R`: `1 ∈ R_D(F)`).
* `Enc.checkCompletion n nold e E σ` : the table `σ` has exactly the selectors of `E` as keys, its entries are
  old polynomials of degree `≤ e`, and every companion of `E` becomes `0` after substituting (`Enc.esubst`).
  Soundness `checkCompletion_sound`: `IsCompletion (oldSet n nold) e (decPackage n E) (decSigma n σ)`.
-/

open Finset

namespace ENS

namespace Enc

/-- Merge two code lists, cancelling equal heads (the F2 sum of two sorted lists); `fuel` bounds the recursion. -/
def xmerge : Nat → List Nat → List Nat → List Nat
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, x :: a, [] => x :: a
  | k + 1, x :: a, y :: b =>
    if x < y then x :: xmerge k a (y :: b)
    else if y < x then y :: xmerge k (x :: a) b
    else xmerge k a b

/-- One round of pairwise merging. -/
def xpairs : List (List Nat) → List (List Nat)
  | a :: b :: rest => xmerge (a.length + b.length) a b :: xpairs rest
  | [a] => [a]
  | [] => []

def xrounds : Nat → List (List Nat) → List (List Nat)
  | 0, ls => ls
  | k + 1, ls => xrounds k (xpairs ls)

/-- The F2-canonical form of a code list (sorted, no repeats, for lists of fewer than `2^32` codes). -/
def canon (l : List Nat) : List Nat := (xrounds 32 (l.map fun c => [c])).flatten

/-- The extended-refutation checker: admitted rows, sum exactly `1`. -/
def checkExt (n nold D : Nat) (F : List EGen) (E : EPackage) (rows : List (Nat × Nat × Nat)) : Bool :=
  nold ≤ n && F.all (wfGen nold) && wfPackage n nold E && rows.all (sumRowOk n nold D F E) &&
  (canon (pkgCodes n F E rows) == [0])

/-- The factor substituted for the variable `b`: the table entry, or the variable itself. -/
def substFactor (σ : List (Nat × List Nat)) (b : Nat) : List Nat :=
  match σ.lookup b with
  | some p => p
  | none => [1 <<< b]

/-- The substituted monomial `Π_{b ∈ c} σ(b)`. -/
def esubstMono (n : Nat) (σ : List (Nat × List Nat)) (c : Nat) : List Nat :=
  plistProd (((List.range n).filter fun b => c.testBit b).map (substFactor σ))

def esubst (n : Nat) (σ : List (Nat × List Nat)) (l : List Nat) : List Nat := l.flatMap (esubstMono n σ)

/-- The completion checker. -/
def checkCompletion (n nold e : Nat) (E : EPackage) (σ : List (Nat × List Nat)) : Bool :=
  nold ≤ n && wfPackage n nold E &&
  ((eselectors E).all fun r => (σ.lookup r).isSome) &&
  (σ.all fun x => (eselectors E).contains x.1 && x.2.all fun c => c < 2 ^ nold && bitCount n c ≤ e) &&
  ((egens n E).all fun g => canon (esubst n σ g.poly) == [])

end Enc

noncomputable section

variable {n : ℕ}

/-! ## Soundness of the canonical form -/

theorem decPoly_xmerge : ∀ (k : ℕ) (a b : List ℕ), decPoly n (Enc.xmerge k a b) = decPoly n a + decPoly n b
  | 0, a, b => by simp [Enc.xmerge, decPoly_append]
  | _ + 1, [], b => by simp [Enc.xmerge, decPoly_nil]
  | _ + 1, x :: a, [] => by simp [Enc.xmerge, decPoly_nil]
  | k + 1, x :: a, y :: b => by
    unfold Enc.xmerge
    split_ifs with h1 h2
    · simp only [decPoly_cons, decPoly_xmerge k a (y :: b)]; ring
    · simp only [decPoly_cons, decPoly_xmerge k (x :: a) b]; ring
    · have hxy : x = y := by omega
      subst hxy
      rw [decPoly_xmerge k a b, decPoly_cons, decPoly_cons, add_add_add_comm, Poly.add_self, zero_add]

theorem decPoly_xpairs : ∀ ls : List (List ℕ), decPoly n (Enc.xpairs ls).flatten = decPoly n ls.flatten
  | a :: b :: rest => by
    simp only [Enc.xpairs, List.flatten_cons, decPoly_append, decPoly_xmerge, decPoly_xpairs rest]
    ring
  | [a] => rfl
  | [] => rfl

theorem decPoly_xrounds : ∀ (k : ℕ) (ls : List (List ℕ)),
    decPoly n (Enc.xrounds k ls).flatten = decPoly n ls.flatten
  | 0, ls => rfl
  | k + 1, ls => by rw [Enc.xrounds, decPoly_xrounds k, decPoly_xpairs]

theorem decPoly_canon (l : List ℕ) : decPoly n (Enc.canon l) = decPoly n l := by
  rw [Enc.canon, decPoly_xrounds]
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatten_cons, ih]

/-! ## Soundness of the extended-refutation checker -/

theorem checkExt_sound [NeZero n] {nold D : ℕ} {F : List EGen} {E : EPackage} {rows : List (ℕ × ℕ × ℕ)}
    (h : Enc.checkExt n nold D F E rows = true) :
    HasExtRefutation (oldSet n nold) D (F.map (decGen n)) (decPackage n E) := by
  simp only [Enc.checkExt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hnn, -⟩, hwf⟩, hrows⟩, hcanon⟩ := h
  rw [HasExtRefutation, one_mem_C_iff]
  have hmem := pkgCodes_mem hnn hwf hrows
  rw [← decPoly_canon, hcanon, decPoly_single_zero] at hmem
  exact hmem

theorem decPackage_nil [NeZero n] : decPackage n (⟨[]⟩ : EPackage) = Package.empty := rfl

/-- With the empty package the checker certifies a Nullstellensatz refutation: `1 ∈ R_D(F)`. -/
theorem checkExt_sound_R [NeZero n] {nold D : ℕ} {F : List EGen} {rows : List (ℕ × ℕ × ℕ)}
    (h : Enc.checkExt n nold D F ⟨[]⟩ rows = true) :
    (1 : Poly (Fin n)) ∈ R (oldSet n nold) D (F.map (decGen n)) := by
  have := checkExt_sound h
  rw [HasExtRefutation, decPackage_nil] at this
  have h1 := this.1
  rw [← R_eq_Wext_empty] at h1
  exact h1

/-! ## Soundness of the completion checker -/

/-- The decoded completion: the table entry, or the variable itself. -/
def decSigma (n : ℕ) (σ : List (ℕ × List ℕ)) : Fin n → Poly (Fin n) := fun i =>
  match σ.lookup i.val with
  | some p => decPoly n p
  | none => Xv i

theorem lookup_mem {σ : List (ℕ × List ℕ)} {b : ℕ} {p : List ℕ} (h : σ.lookup b = some p) : (b, p) ∈ σ := by
  induction σ with
  | nil => simp [List.lookup] at h
  | cons x σ ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : b = k
    · subst hk; simp [List.lookup] at h; subst h; exact List.mem_cons_self ..
    · have hne : (b == k) = false := by simpa using hk
      simp only [List.lookup, hne] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none {σ : List (ℕ × List ℕ)} {b : ℕ} (h : ∀ x ∈ σ, x.1 ≠ b) : σ.lookup b = none := by
  induction σ with
  | nil => rfl
  | cons x σ ih =>
    obtain ⟨k, v⟩ := x
    have hk : (b == k) = false := by simpa using (h (k, v) (List.mem_cons_self ..)).symm
    simp only [List.lookup, hk]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem prod_range_eq_list (m : ℕ) (g : ℕ → Poly (Fin n)) :
    ∏ b ∈ Finset.range m, g b = ((List.range m).map g).prod := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, List.range_succ, List.map_append, List.prod_append]; simp

theorem list_prod_filter (l : List ℕ) (p : ℕ → Bool) (f : ℕ → Poly (Fin n)) :
    ((l.filter p).map f).prod = (l.map fun b => if p b then f b else 1).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem prod_filter_range_fin (c : ℕ) (f : ℕ → Poly (Fin n)) :
    (((List.range n).filter fun b => c.testBit b).map f).prod = ∏ i ∈ (decMono n c).s, f i.val := by
  rw [list_prod_filter, ← prod_range_eq_list,
    ← Fin.prod_univ_eq_prod_range (fun b => if c.testBit b = true then f b else 1), decMono]
  simp only
  rw [Finset.prod_filter]

theorem checkCompletion_sound [NeZero n] {nold e : ℕ} {E : EPackage} {σ : List (ℕ × List ℕ)}
    (h : Enc.checkCompletion n nold e E σ = true) :
    IsCompletion (oldSet n nold) e (decPackage n E) (decSigma n σ) := by
  simp only [Enc.checkCompletion, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.contains_iff_mem, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨hnn, hwf⟩, hkeys⟩, htab⟩, hzero⟩ := h
  -- the entry of a selector
  have hentry : ∀ i ∈ (decPackage n E).sel, ∃ p, σ.lookup i.val = some p ∧ (i.val, p) ∈ σ := by
    intro i hi
    obtain ⟨p, hp⟩ := hkeys _ (val_mem_eselectors_of_mem_sel hwf hi)
    exact ⟨p, hp, lookup_mem hp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨p, hp, hmem⟩ := hentry i hi
    simp only [decSigma, hp]
    exact varsIn_decPoly fun c hc => ((htab _ hmem).2 c hc).1
  · intro i hi
    obtain ⟨p, hp, hmem⟩ := hentry i hi
    simp only [decSigma, hp]
    exact degLE_decPoly fun c hc => ((htab _ hmem).2 c hc).2
  · intro g hg
    rw [decPackage_gens hnn hwf] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    have hz := hzero g₀ hg₀
    -- the substituted factor of each variable
    have hfac : ∀ b (hb : b < n), decPoly n (Enc.substFactor σ b) =
        selSubst (decPackage n E).sel (decSigma n σ) ⟨b, hb⟩ := by
      intro b hb
      by_cases hs : (⟨b, hb⟩ : Fin n) ∈ (decPackage n E).sel
      · obtain ⟨p, hp, -⟩ := hentry _ hs
        rw [selSubst_of_mem hs]
        simp only [Enc.substFactor, decSigma, hp]
      · have hnone : σ.lookup b = none := by
          refine lookup_none fun x hx hxb => hs ?_
          subst hxb
          exact mem_sel_of_mem_eselectors hwf (htab x hx).1 hb
        rw [selSubst_of_not_mem hs]
        simp only [Enc.substFactor, hnone]
        rw [decPoly_var hb]
        have hfin : Fin.ofNat n b = ⟨b, hb⟩ := Fin.ext (by rw [Fin.val_ofNat]; exact Nat.mod_eq_of_lt hb)
        rw [hfin]
    have hmono : ∀ c, decPoly n (Enc.esubstMono n σ c) =
        subst (selSubst (decPackage n E).sel (decSigma n σ)) (X (decMono n c)) := by
      intro c
      rw [Enc.esubstMono, decPoly_plistProd, List.map_map, subst_X, prod_filter_range_fin]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Function.comp_apply]
      exact hfac i.val i.isLt
    have hsub : subst (selSubst (decPackage n E).sel (decSigma n σ)) (decPoly n g₀.poly) =
        decPoly n (Enc.esubst n σ g₀.poly) := by
      rw [Enc.esubst, decPoly_flatMap]
      conv_lhs => rw [decPoly, map_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
      rw [Function.comp_apply]
      exact (hmono c).symm
    rw [show (decGen n g₀).poly = decPoly n g₀.poly from rfl, hsub, ← decPoly_canon, hz]
    rfl

end

end ENS
