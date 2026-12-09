import TwoBit.General

/-!
# Two-Bit Theorem (C2), part 4: two-variable packages

24 October 2026.

* `twoPoint_core` (kernel `decide`): the finite fact behind Lemma 3.
* `lemma3`: affine completion on two variables (the two-point lemma), for any number `m` of arguments.
* `lemma4`: an affine completion kills the block.
* `twoVar_completion`: every fresh, leveled two-variable package has an affine completion
  (built level by level, PROOF-v2.md §3 proof of the two-variable form).
* `theoremC2`: **The Two-Bit Theorem**: `C_D(F,E) = R_D(F)` for every base `F`, every complete leveled
  two-variable package `E` and every `D` (reduced form, polynomial form, and program form).
-/

open MvPolynomial

namespace TwoBit

/-! ### Lemma 3 and Lemma 4 on the Boolean square (functions `F2 × F2 → F2`) -/

/-- The affine function `c₀ + c_a a + c_b b` on the Boolean square. -/
def aff (c : F2 × F2 × F2) (β : F2 × F2) : F2 := c.1 + c.2.1 * β.1 + c.2.2 * β.2

lemma aff_zero (β : F2 × F2) : aff 0 β = 0 := by simp [aff]

lemma aff_add (c c' : F2 × F2 × F2) (β : F2 × F2) : aff (c + c') β = aff c β + aff c' β := by
  simp only [aff, Prod.fst_add, Prod.snd_add]; ring

lemma aff_sum {ι : Type*} (s : Finset ι) (c : ι → F2 × F2 × F2) (β : F2 × F2) :
    aff (∑ i ∈ s, c i) β = ∑ i ∈ s, aff (c i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aff_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, aff_add, ih]

/-- The finite core of the two-point lemma, checked exhaustively by the kernel: for every function
`g` on the Boolean square and every point `p` of its support, either `g ≡ 1`, or some affine `ℓ` has
`ℓ · g = e_p` (the indicator of `p`). -/
theorem twoPoint_core : ∀ g : F2 × F2 → F2, ∀ p : F2 × F2, g p = 1 →
    (∀ β, g β = 1) ∨ ∃ c : F2 × F2 × F2, ∀ β, aff c β * g β = if β = p then 1 else 0 := by
  decide +kernel

lemma F2_eq_zero_of_ne_one : ∀ y : F2, y ≠ 1 → y = 0 := by decide

/-- **Lemma 3 (two-point lemma).** For any functions `ĝ_1..ĝ_m` on the Boolean square there are affine
`ℓ_1..ℓ_m` with `Σ_j ℓ_j ĝ_j = 1_U`, `U` the union of the supports. -/
theorem lemma3 {m : ℕ} (G : Fin m → F2 × F2 → F2) :
    ∃ c : Fin m → F2 × F2 × F2, ∀ β,
      ∑ j, aff (c j) β * G j β = if ∃ j, G j β = 1 then 1 else 0 := by
  classical
  by_cases hall : ∃ j0, ∀ β, G j0 β = 1
  · obtain ⟨j0, hj0⟩ := hall
    refine ⟨fun j => if j = j0 then (1, 0, 0) else 0, fun β => ?_⟩
    rw [if_pos ⟨j0, hj0 β⟩, Finset.sum_eq_single j0]
    · simp [aff, hj0 β]
    · intro j _ hj; simp [hj, aff_zero]
    · simp
  · simp only [not_exists, not_forall] at hall
    have hp : ∀ p : F2 × F2, ∃ k : Fin m → F2 × F2 × F2, ∀ β,
        ∑ j, aff (k j) β * G j β = if β = p ∧ ∃ j, G j p = 1 then 1 else 0 := by
      intro p
      by_cases hex : ∃ j, G j p = 1
      · obtain ⟨j, hj⟩ := hex
        rcases twoPoint_core (G j) p hj with hconst | ⟨c, hc⟩
        · obtain ⟨β, hβ⟩ := hall j
          exact absurd (hconst β) hβ
        · refine ⟨fun i => if i = j then c else 0, fun β => ?_⟩
          rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi, aff_zero]) (by simp)]
          show aff (if j = j then c else 0) β * G j β = _
          rw [if_pos rfl, hc β]
          by_cases hβp : β = p
          · have hex' : ∃ j, G j p = 1 := ⟨j, hj⟩
            simp [hβp, hex']
          · simp [hβp]
      · refine ⟨0, fun β => ?_⟩
        simp only [Pi.zero_apply, aff_zero, zero_mul, Finset.sum_const_zero]
        rw [if_neg (fun h => hex h.2)]
    choose k hk using hp
    refine ⟨fun j => ∑ p, k p j, fun β => ?_⟩
    calc ∑ j, aff (∑ p, k p j) β * G j β = ∑ j, ∑ p, aff (k p j) β * G j β := by
          simp only [aff_sum, Finset.sum_mul]
      _ = ∑ p, ∑ j, aff (k p j) β * G j β := Finset.sum_comm
      _ = ∑ p, if β = p ∧ ∃ j, G j p = 1 then (1 : F2) else 0 :=
          Finset.sum_congr rfl fun p _ => hk p β
      _ = if ∃ j, G j β = 1 then 1 else 0 := by
          rw [Finset.sum_eq_single β (fun p _ hp => by rw [if_neg (fun h => hp h.1.symm)])
            (by simp)]
          simp

/-- **Lemma 4.** With `ℓ_j` from Lemma 3 substituted for every `r_{u,j}`, every companion
`ĝ_i ∏_u (1 + Σ_j ℓ_j ĝ_j)` vanishes on the Boolean square (uses `h ≥ 1`). -/
theorem lemma4 {m h : ℕ} (hh : 1 ≤ h) (G : Fin m → F2 × F2 → F2) (c : Fin m → F2 × F2 × F2)
    (hc : ∀ β, ∑ j, aff (c j) β * G j β = if ∃ j, G j β = 1 then 1 else 0) (i : Fin m)
    (β : F2 × F2) : G i β * ∏ _u : Fin h, (1 + ∑ j, aff (c j) β * G j β) = 0 := by
  rw [hc β]
  by_cases hex : ∃ j, G j β = 1
  · rw [if_pos hex, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hh⟩) (by decide), mul_zero]
  · rw [if_neg hex]
    simp only [not_exists] at hex
    rw [F2_eq_zero_of_ne_one _ (hex i), zero_mul]

/-! ### From polynomials to the Boolean square -/

variable {V S : Type*}

lemma finset_card_le_two {α : Type*} [DecidableEq α] (W : Finset α) (h : W.card ≤ 2) :
    W = ∅ ∨ ∃ a b, W ⊆ {a, b} := by
  rcases W.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · exact Or.inl h0
  · right
    have : Nonempty α := ⟨a⟩
    have h1 : (W.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.mp h1
    refine ⟨a, b, fun v hv => ?_⟩
    by_cases hva : v = a
    · simp [hva]
    · have := hb (Finset.mem_erase.mpr ⟨hva, hv⟩)
      rw [Finset.mem_singleton] at this
      simp [this]

/-- The images `σ̃(w)` of the variables, for the current selector values `τ`. -/
noncomputable def img (τ : S → P V S) : V ⊕ S → P V S := Sum.elim (fun v => X (Sum.inl v)) τ

lemma img_affine {τ : S → P V S} (hτ : ∀ s, IsAffine (τ s)) (w : V ⊕ S) : IsAffine (img τ w) := by
  rcases w with v | s
  · refine ⟨X_mem_supported.mpr ⟨v, rfl⟩, ?_⟩
    simp [img, totalDegree_X]
  · exact hτ s

lemma eval_subst (τ : S → P V S) (x : V ⊕ S → F2) (p : P V S) :
    eval x (subst τ p) = eval (fun w => eval x (img τ w)) p := eval_bind₁ x _ p

lemma isAffine_comb {A B : P V S} (hA : IsAffine A) (hB : IsAffine B) (c : F2 × F2 × F2) :
    IsAffine (C c.1 + C c.2.1 * A + C c.2.2 * B) := by
  refine ⟨?_, ?_⟩
  · refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hA.1))
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hB.1)
  · have h1 : (C c.2.1 * A).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; have := hA.2; omega)
    have h2 : (C c.2.2 * B).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; have := hB.2; omega)
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ h1)) h2)
    rw [totalDegree_C]; omega

/-- Block-level completion: given affine values `τ` for the earlier selectors, a two-variable block
gets affine values `val j` for its columns that make every companion vanish at every point. -/
theorem block_completable {τ : S → P V S} (hτ : ∀ s, IsAffine (τ s)) (B : Block V S)
    (hB : ∃ W : Finset (V ⊕ S), W.card ≤ 2 ∧ ∀ j, B.arg j ∈ supported F2 (↑W : Set (V ⊕ S))) :
    ∃ val : Fin B.m → P V S, (∀ j, IsAffine (val j)) ∧ ∀ (x : V ⊕ S → F2) (i : Fin B.m),
      eval x (subst τ (B.arg i)) *
        ∏ _u : Fin B.h, (1 + ∑ j, eval x (val j) * eval x (subst τ (B.arg j))) = 0 := by
  classical
  obtain ⟨W, hW, hargs⟩ := hB
  -- two affine coordinates `A, B'` and a decoder `e` with `ĝ_j(x) = g_j(e(A(x), B'(x)))`
  have hcoord : ∃ (A B' : P V S) (e : F2 × F2 → V ⊕ S → F2), IsAffine A ∧ IsAffine B' ∧
      ∀ x j, eval x (subst τ (B.arg j)) = eval (e (eval x A, eval x B')) (B.arg j) := by
    rcases finset_card_le_two W hW with h0 | ⟨a, b, hab⟩
    · refine ⟨0, 0, fun _ _ => 0, ⟨Subalgebra.zero_mem _, by simp⟩, ⟨Subalgebra.zero_mem _, by simp⟩,
        fun x j => ?_⟩
      rw [eval_subst]
      exact eval_congr (hargs j) (by simp [h0])
    · refine ⟨img τ a, img τ b, fun β v => if v = a then β.1 else β.2,
        img_affine hτ a, img_affine hτ b, fun x j => ?_⟩
      rw [eval_subst]
      refine eval_congr (hargs j) fun v hv => ?_
      by_cases hva : v = a
      · simp [hva]
      · have hvb : v = b := by
          have := hab (Finset.mem_coe.mp hv)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          tauto
        subst hvb
        simp [hva]
  obtain ⟨A, B', e, hA, hB', he⟩ := hcoord
  obtain ⟨c, hc⟩ := lemma3 (fun j β => eval (e β) (B.arg j))
  refine ⟨fun j => C (c j).1 + C (c j).2.1 * A + C (c j).2.2 * B', fun j => isAffine_comb hA hB' _,
    fun x i => ?_⟩
  have hval : ∀ j, eval x (C (c j).1 + C (c j).2.1 * A + C (c j).2.2 * B') =
      aff (c j) (eval x A, eval x B') := fun j => by simp [aff]
  simp only [hval, he x]
  exact lemma4 B.h_pos _ c hc i _

/-! ### The level-by-level construction -/

lemma subst_comp (τ : S → P V S) (B : Block V S) (i : Fin B.m) :
    subst τ (B.comp i) = subst τ (B.arg i) *
      ∏ u : Fin B.h, (1 + ∑ j, τ (B.sel u j) * subst τ (B.arg j)) := by
  simp [Block.comp, companionRaw, map_prod, map_sum, subst_X_inr]

/-- Every fresh, leveled two-variable package has an affine completion. -/
theorem twoVar_completion (E : Package V S) (hfresh : E.Fresh) (hlev : E.Leveled)
    (htwo : E.TwoVar) : ∃ τ : S → P V S, AffineCompletion E τ := by
  classical
  have stage : ∀ t : ℕ, ∃ τ : S → P V S, (∀ s, IsAffine (τ s)) ∧
      ∀ b, E.lvl b < t → ∀ i (x : V ⊕ S → F2), eval x (subst τ ((E.blk b).comp i)) = 0 := by
    intro t
    induction t with
    | zero =>
      exact ⟨fun _ => 0, fun _ => ⟨Subalgebra.zero_mem _, by simp⟩, fun b hb => absurd hb (by omega)⟩
    | succ t ih =>
      obtain ⟨τ, hτa, hτv⟩ := ih
      choose val hval hkill using fun b => block_completable hτa (E.blk b) (htwo b)
      let τ' : S → P V S := fun s =>
        if h : ∃ q : E.SelIdx, E.lvl q.1 = t ∧ E.selOf q = s then val h.choose.1 h.choose.2.2
        else τ s
      have hA : ∀ q : E.SelIdx, E.lvl q.1 = t → τ' (E.selOf q) = val q.1 q.2.2 := by
        intro q hq
        have h : ∃ q' : E.SelIdx, E.lvl q'.1 = t ∧ E.selOf q' = E.selOf q := ⟨q, hq, rfl⟩
        have hq' : h.choose = q := hfresh h.choose_spec.2
        simp only [τ', dif_pos h]
        rw [hq']
      have hB : ∀ q : E.SelIdx, E.lvl q.1 ≠ t → τ' (E.selOf q) = τ (E.selOf q) := by
        intro q hq
        have h : ¬ ∃ q' : E.SelIdx, E.lvl q'.1 = t ∧ E.selOf q' = E.selOf q := by
          rintro ⟨q', hq't, hq'q⟩
          exact hq (hfresh hq'q ▸ hq't)
        simp only [τ', dif_neg h]
      have hτ'a : ∀ s, IsAffine (τ' s) := by
        intro s
        simp only [τ']
        split_ifs with h
        · exact hval _ _
        · exact hτa s
      -- the arguments of a block of level `≤ t` see the same substitution
      have hargs : ∀ b, E.lvl b ≤ t → ∀ j,
          subst τ' ((E.blk b).arg j) = subst τ ((E.blk b).arg j) := by
        intro b hb j
        refine bind₁_congr (hlev b j) ?_
        rintro w (⟨v, rfl⟩ | ⟨q, hq, rfl⟩)
        · rfl
        · exact hB q (by omega)
      refine ⟨τ', hτ'a, fun b hb i x => ?_⟩
      rw [subst_comp]
      simp only [hargs b (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | heq
      · have hsel : ∀ u j, τ' ((E.blk b).sel u j) = τ ((E.blk b).sel u j) :=
          fun u j => hB ⟨b, u, j⟩ (by simp only; omega)
        simp only [hsel]
        rw [← subst_comp]
        exact hτv b hlt i x
      · have hsel : ∀ u j, τ' ((E.blk b).sel u j) = val b j := fun u j => hA ⟨b, u, j⟩ heq
        simp only [hsel, map_mul, map_prod, map_add, map_one, map_sum]
        exact hkill b x i
  obtain ⟨τ, hτa, hτv⟩ := stage (Finset.univ.sup E.lvl + 1)
  refine ⟨τ, hτa, ?_⟩
  rintro f ⟨b, i, rfl⟩ x
  exact hτv b (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b))) i _

/-! ### The Two-Bit Theorem -/

/-- **The Two-Bit Theorem (C2).** Over `F2`, for every base `F` (containing the Boolean axioms),
every complete leveled extended-Nullstellensatz package `E` with fresh selectors whose blocks each use
at most two variables, and every degree budget `D`:
`C_D(F,E) = R_D(F)` (reduced form, as defined), `C_D^poly(F,E) = R_D^poly(F)` (polynomial form), and
the same equality for the spaces the programs compute (multilinear multipliers). -/
theorem theoremC2 [Finite V] [Finite S] {F : Set (P V S)} (hF : IsBase F) (E : Package V S)
    (hfresh : E.Fresh) (hlev : E.Leveled) (htwo : E.TwoVar) (D : ℕ) :
    Cred F E D = Rred F D ∧ Cpoly F E D = Rpoly F D ∧ CredML F E D = RredML F D := by
  obtain ⟨τ, hτ⟩ := twoVar_completion E hfresh hlev htwo
  refine ⟨c2_general_red hF hτ D, c2_general_poly hF hτ D, ?_⟩
  rw [CredML, multiplier_bridge_C, multiplier_bridge_R]
  exact c2_general_red hF hτ D

/-- The least extended degree equals `d_NS`: at every budget, `1 ∈ C_D(F,E) ↔ 1 ∈ R_D(F)`. -/
theorem theoremC2_refutation [Finite V] [Finite S] {F : Set (P V S)} (hF : IsBase F)
    (E : Package V S) (hfresh : E.Fresh) (hlev : E.Leveled) (htwo : E.TwoVar) (D : ℕ) :
    (1 : P V S) ∈ Cred F E D ↔ (1 : P V S) ∈ Rred F D := by
  rw [(theoremC2 hF E hfresh hlev htwo D).1]

/-- The set of refuting budgets is the same, hence so is its least element (`d_NS(F)`). -/
theorem theoremC2_leastDegree [Finite V] [Finite S] {F : Set (P V S)} (hF : IsBase F)
    (E : Package V S) (hfresh : E.Fresh) (hlev : E.Leveled) (htwo : E.TwoVar) :
    {D | (1 : P V S) ∈ Cred F E D} = {D | (1 : P V S) ∈ Rred F D} ∧
    sInf {D | (1 : P V S) ∈ Cred F E D} = sInf {D | (1 : P V S) ∈ Rred F D} := by
  have h : {D | (1 : P V S) ∈ Cred F E D} = {D | (1 : P V S) ∈ Rred F D} :=
    Set.ext fun D => theoremC2_refutation hF E hfresh hlev htwo D
  exact ⟨h, by rw [h]⟩

end TwoBit
