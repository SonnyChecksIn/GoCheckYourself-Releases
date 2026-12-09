import TheoremI.Transfer
import Php8.PseudoP

/-!
# Permutations of the variables on the encoded side

Sonny, 23 October 2026. Private. lean-php8-instance-001.

`permCode g c` moves the bits of a monomial code along a permutation `g` of the variables; `decMono_permCode`
identifies it with `Mono.perm g` of Transfer.lean, `permPoly_decPoly` with `permPoly g`, and `decPackage_perm`
with `Package.perm g` through the encoded `permEPackage g`.  `decEllP_perm_of_codes` turns a code-level invariance
`pred (permCode g c) = pred c` (for old codes) into the `ℓ₀`-invariance hypothesis of Lemma I.3, and
`F_perm_of_contains` turns a kernel-checked list membership into the base-invariance hypothesis.
`corollaryI4_prefix` is Corollary I.4 for every prefix of the list of translates.
-/

open Finset

namespace ENS

deriving instance DecidableEq for EBlock
deriving instance DecidableEq for EPackage

variable {n : ℕ}

/-! ## Bit permutations of codes -/

/-- `permCodeAux g c l`: the code with bit `g i` set for every `i ∈ l` whose bit is set in `c`. -/
def permCodeAux (g : Equiv.Perm (Fin n)) (c : ℕ) : List (Fin n) → ℕ
  | [] => 0
  | i :: l => if c.testBit i.val then permCodeAux g c l ||| (1 <<< (g i).val) else permCodeAux g c l

/-- The image of a code under a permutation of the variables. -/
def permCode (g : Equiv.Perm (Fin n)) (c : ℕ) : ℕ := permCodeAux g c (List.finRange n)

theorem testBit_permCodeAux (g : Equiv.Perm (Fin n)) (c : ℕ) :
    ∀ (l : List (Fin n)) (j : ℕ),
      (permCodeAux g c l).testBit j = true ↔ ∃ i ∈ l, c.testBit i.val = true ∧ (g i).val = j
  | [], j => by simp [permCodeAux, Nat.zero_testBit]
  | i :: l, j => by
    simp only [permCodeAux]
    split_ifs with hi
    · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
        testBit_permCodeAux g c l j, decide_eq_true_eq]
      constructor
      · rintro (⟨i', hi', hc, hj⟩ | hj)
        · exact ⟨i', List.mem_cons_of_mem _ hi', hc, hj⟩
        · exact ⟨i, List.mem_cons_self .., hi, hj⟩
      · rintro ⟨i', hi', hc, hj⟩
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact Or.inr hj
        · exact Or.inl ⟨i', hi', hc, hj⟩
    · rw [testBit_permCodeAux g c l j]
      constructor
      · rintro ⟨i', hi', hc, hj⟩
        exact ⟨i', List.mem_cons_of_mem _ hi', hc, hj⟩
      · rintro ⟨i', hi', hc, hj⟩
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact absurd hc hi
        · exact ⟨i', hi', hc, hj⟩

theorem testBit_permCode (g : Equiv.Perm (Fin n)) (c : ℕ) (j : Fin n) :
    (permCode g c).testBit j.val = true ↔ c.testBit (g.symm j).val = true := by
  rw [permCode, testBit_permCodeAux]
  constructor
  · rintro ⟨i, -, hc, hj⟩
    have : g i = j := Fin.ext hj
    rw [← this, Equiv.symm_apply_apply]
    exact hc
  · intro h
    exact ⟨g.symm j, List.mem_finRange _, h, by rw [Equiv.apply_symm_apply]⟩

theorem permCode_lt (g : Equiv.Perm (Fin n)) (c : ℕ) : permCode g c < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_contra h
  rw [Bool.not_eq_false, permCode, testBit_permCodeAux] at h
  obtain ⟨i, -, -, hij⟩ := h
  have := (g i).isLt
  omega

/-- The permuted code, through the characterisation of its bits (codes below `2^n`). -/
theorem permCode_eq_iff (g : Equiv.Perm (Fin n)) (c d : ℕ) (hd : d < 2 ^ n) :
    permCode g c = d ↔ ∀ j : Fin n, d.testBit j.val = c.testBit (g.symm j).val := by
  constructor
  · rintro rfl j
    rw [Bool.eq_iff_iff, testBit_permCode]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · rw [Bool.eq_iff_iff, testBit_permCode g c ⟨j, hj⟩, ← Bool.eq_iff_iff]
      exact (h ⟨j, hj⟩).symm
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (permCode_lt g c) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))]

theorem permCode_mul (g h : Equiv.Perm (Fin n)) (c : ℕ) :
    permCode (g * h) c = permCode g (permCode h c) := by
  rw [permCode_eq_iff _ _ _ (permCode_lt g _)]
  intro j
  rw [Bool.eq_iff_iff, testBit_permCode, testBit_permCode, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

theorem permCode_one (c : ℕ) (hc : c < 2 ^ n) : permCode (1 : Equiv.Perm (Fin n)) c = c := by
  rw [permCode_eq_iff _ _ _ hc]
  intro j
  rfl

theorem permCode_symm_permCode (g : Equiv.Perm (Fin n)) (c : ℕ) (hc : c < 2 ^ n) :
    permCode g.symm (permCode g c) = c := by
  rw [← permCode_mul, Equiv.Perm.mul_def, Equiv.self_trans_symm]
  exact permCode_one c hc

/-- Only the bits of `c` matter: two permutations agreeing on the variables of `c` give the same code. -/
theorem permCode_congr (g g' : Equiv.Perm (Fin n)) (c : ℕ) (h : ∀ i : Fin n, c.testBit i.val = true → g i = g' i) :
    permCode g c = permCode g' c := by
  rw [permCode_eq_iff _ _ _ (permCode_lt g' c)]
  intro j
  rw [Bool.eq_iff_iff, testBit_permCode]
  constructor
  · intro hc
    have := h _ hc
    rw [Equiv.apply_symm_apply] at this
    rw [← this, Equiv.symm_apply_apply]
    exact hc
  · intro hc
    have := h _ hc
    rw [Equiv.apply_symm_apply] at this
    rw [this, Equiv.symm_apply_apply]
    exact hc

/-- The fold over a sublist already covering the bits of `c` gives `permCode`. -/
theorem permCodeAux_eq_permCode (g : Equiv.Perm (Fin n)) (c : ℕ) (l : List (Fin n))
    (hl : ∀ i : Fin n, c.testBit i.val = true → i ∈ l) : permCodeAux g c l = permCode g c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_permCodeAux, permCode, testBit_permCodeAux]
  constructor
  · rintro ⟨i, -, hc, hj⟩; exact ⟨i, List.mem_finRange _, hc, hj⟩
  · rintro ⟨i, -, hc, hj⟩; exact ⟨i, hl i hc, hc, hj⟩

/-! ## The action on decoded objects -/

theorem decMono_permCode (g : Equiv.Perm (Fin n)) (c : ℕ) :
    Mono.perm g (decMono n c) = decMono n (permCode g c) := by
  ext j
  rw [Mono.perm_s, Finset.mem_map_equiv, mem_decMono, mem_decMono, testBit_permCode]

theorem permPoly_decPoly (g : Equiv.Perm (Fin n)) (l : List ℕ) :
    permPoly g (decPoly n l) = decPoly n (l.map (permCode g)) := by
  unfold decPoly
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp]
  rw [permPoly_X, decMono_permCode]

theorem Gen_perm_decGen (g : Equiv.Perm (Fin n)) (e : EGen) :
    Gen.perm g (decGen n e) = decGen n ⟨e.poly.map (permCode g), e.charge⟩ := by
  simp only [Gen.perm, decGen, permPoly_decPoly]

/-- The encoded translate: codes moved by `permCode g`, selector indices by `g`. -/
def permEBlock [NeZero n] (g : Equiv.Perm (Fin n)) (B : EBlock) : EBlock :=
  ⟨B.args.map (List.map (permCode g)), B.sel.map (List.map fun v => (g (Fin.ofNat n v)).val)⟩

def permEPackage [NeZero n] (g : Equiv.Perm (Fin n)) (E : EPackage) : EPackage := ⟨E.blocks.map (permEBlock g)⟩

theorem Fin.ofNat_val' [NeZero n] (i : Fin n) : Fin.ofNat n i.val = i := by
  ext
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt i.isLt]

theorem decBlock_perm [NeZero n] (g : Equiv.Perm (Fin n)) (B : EBlock) :
    (decBlock n B).perm g = decBlock n (permEBlock g B) := by
  simp only [Block.perm, decBlock, permEBlock, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro a _
    simp only [Function.comp, permPoly_decPoly]
  · apply List.map_congr_left
    intro row _
    simp only [Function.comp, List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp, Fin.ofNat_val']

theorem decPackage_perm [NeZero n] (g : Equiv.Perm (Fin n)) (E : EPackage) :
    (decPackage n E).perm g = decPackage n (permEPackage g E) := by
  simp only [Package.perm, decPackage, permEPackage, List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro B _
  simp only [Function.comp, decBlock_perm]

/-! ## The two invariance hypotheses of Lemma I.3 from code-level facts -/

/-- `ℓ₀ = decEllP n pred` is `g`-invariant on `A` once `pred (permCode g c) = pred c` for every old code. -/
theorem decEllP_perm_of_codes [NeZero n] {nold : ℕ} (g : Equiv.Perm (Fin n)) (pred : ℕ → Bool)
    (h : ∀ c, c < 2 ^ nold → pred (permCode g c) = pred c) :
    ∀ p : Poly (Fin n), p.VarsIn (oldSet n nold) → decEllP n pred (permPoly g p) = decEllP n pred p := by
  intro p hp
  have key : ∀ m : Mono (Fin n), m.s ⊆ oldSet n nold →
      ((decEllP n pred).comp (permPoly g).toLinearMap) (X m) = decEllP n pred (X m) := by
    intro m hm
    obtain ⟨c, hc, rfl⟩ := exists_code m
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, permPoly_X, decMono_permCode,
      decEllP_X_code pred (permCode_lt g c), decEllP_X_code pred hc]
    have hcold : c < 2 ^ nold := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      by_contra hb
      rw [Bool.not_eq_false] at hb
      have := List.mem_range.1 (bits_subset_old hc hm i hb)
      omega
    rw [h c hcold]
  have := Poly.linearMap_ext_support key hp
  rwa [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at this

/-- The old variables as a list of `Fin n`. -/
def oldFins (n nold : ℕ) : List (Fin n) := (List.finRange n).filter fun i => i.val < nold

theorem mem_oldFins {nold : ℕ} (i : Fin n) : i ∈ oldFins n nold ↔ i.val < nold := by
  simp [oldFins, List.mem_filter, List.mem_finRange]

/-- `permCode` of an old code through the fold over the old variables only (kernel-cheap). -/
theorem permCodeAux_oldFins {nold : ℕ} (g : Equiv.Perm (Fin n)) {c : ℕ} (hc : c < 2 ^ nold) :
    permCodeAux g c (oldFins n nold) = permCode g c := by
  apply permCodeAux_eq_permCode
  intro i hi
  rw [mem_oldFins]
  exact lt_of_testBit hc hi

/-- Base invariance from a kernel-checked membership (`F` closed under `g⁻¹`, codes moved by the old fold). -/
theorem F_perm_of_contains {nold : ℕ} (g : Equiv.Perm (Fin n)) (F : List EGen)
    (hF : ∀ e ∈ F, ∀ c ∈ e.poly, c < 2 ^ nold)
    (h : (F.all fun e => F.contains (⟨e.poly.map fun c => permCodeAux g.symm c (oldFins n nold), e.charge⟩ : EGen))
      = true) :
    ∀ f ∈ F.map (decGen n), Gen.perm g.symm f ∈ F.map (decGen n) := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
  rw [Gen_perm_decGen]
  rw [List.all_eq_true] at h
  have hmem := h e he
  rw [List.contains_iff_mem] at hmem
  have heq : e.poly.map (permCode g.symm) = e.poly.map fun c => permCodeAux g.symm c (oldFins n nold) := by
    apply List.map_congr_left
    intro c hc
    rw [permCodeAux_oldFins g.symm (hF e he c hc)]
  rw [heq]
  exact List.mem_map.2 ⟨_, hmem, rfl⟩

/-- `old` is mapped onto itself when `g` preserves the old/selector split (a finite check over `Fin n`). -/
theorem oldSet_map_of {nold : ℕ} (g : Equiv.Perm (Fin n))
    (h : ∀ j : Fin n, (g.symm j).val < nold ↔ j.val < nold) :
    (oldSet n nold).map g.toEmbedding = oldSet n nold := by
  ext j
  rw [Finset.mem_map_equiv]
  simp only [oldSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h j

/-! ## Corollary I.4 for every prefix -/

theorem corollaryI4_prefix {α : Type*} [DecidableEq α] (old : Finset α) {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ}
    {F : List (Gen α)} (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (T : List (Equiv.Perm α × Package α × (Finset α → Poly α)))
    (hold : ∀ x ∈ T, old.map x.1.toEmbedding = old)
    (hFinv : ∀ x ∈ T, ∀ f ∈ F, Gen.perm x.1.symm f ∈ F)
    (hinv : ∀ x ∈ T, ∀ p : Poly α, p.VarsIn old → ℓ₀ (permPoly x.1 p) = ℓ₀ p)
    (hpass : ∀ x ∈ T, IsPseudoCompletion old ℓ₀ D F x.2.1 x.2.2)
    (hgens : ∀ x ∈ T, (x.2.1.perm x.1).GensIn old)
    (holdsel : ∀ x ∈ T, Disjoint old (x.2.1.perm x.1).sel)
    (hpair : (T.map fun x => (x.2.1.perm x.1).sel).Pairwise Disjoint) (i : ℕ) :
    ¬ HasExtRefutation old D F (Package.unionList ((T.take i).map fun x => x.2.1.perm x.1)) := by
  have hsub : ∀ x ∈ T.take i, x ∈ T := fun x hx => List.mem_of_mem_take hx
  exact corollaryI4 old hℓ hF (T.take i) (fun x hx => hold x (hsub x hx)) (fun x hx => hFinv x (hsub x hx))
    (fun x hx => hinv x (hsub x hx)) (fun x hx => hpass x (hsub x hx)) (fun x hx => hgens x (hsub x hx))
    (fun x hx => holdsel x (hsub x hx))
    (List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist i T)) hpair)

end ENS
