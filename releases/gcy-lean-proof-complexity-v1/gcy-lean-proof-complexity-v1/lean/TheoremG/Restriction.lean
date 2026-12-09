import TheoremG.PHP

/-!
# Restriction Monotonicity (Lemma G5)

24 October 2026. Provisional name (provisional label): **Restriction
Monotonicity**.  Source: `outputs\2026-10-23-pvnp-rung2-001\THEOREM-G.md`, Section 4.

The restriction by the matched pair `(i₀, j₀)` (Krajíček 2023, Section 4) is the substitution `rho`:
`x_{i₀,j₀} ↦ 1`, every other variable of row `i₀` or column `j₀` `↦ 0`, every other variable (including every
selector) fixed.  It maps `¬PHP(P, H)` to `¬PHP(P \ {i₀}, H \ {j₀})` generator by generator (or to `0`), and a
package `E` to the package `E^ρ` with restricted arguments, whose companions are the restricted companions with
no larger charge.

* `restriction_step` : an extended refutation of `¬PHP(P, H)` of degree `D` with `E` gives one of
  `¬PHP(P \ {i₀}, H \ {j₀})` of degree `D` with `E^ρ`.
* `restrictionMonotonicity` (**Lemma G5**) : for every class `K` of packages closed under these restrictions,
  a `K`-refutation of `¬PHP_{n+1}` of degree `D` gives a `K`-refutation of `¬PHP_n` of degree `D`; iterated
  (`restrictionMonotonicity_le`): "no `K`-package refutes `¬PHP_{n₀}` at `D`" lifts to every `n ≥ n₀`.
* `completion_restrict` : the class of packages with an `e`-completion is closed under restriction, so
  `restrictionMonotonicity_completion` is the instance of G5 for that class.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α] {var : ℕ × ℕ → α}

/-! ## Mapping the arguments of a package -/

/-- The block with every argument mapped by `φ` (same selectors). -/
def Block.mapArgs (φ : Poly α →ₐ[ZMod 2] Poly α) (B : Block α) : Block α := ⟨B.args.map φ, B.sel⟩

/-- The package with every argument mapped by `φ` (same selectors). -/
def Package.mapArgs (φ : Poly α →ₐ[ZMod 2] Poly α) (E : Package α) : Package α :=
  ⟨E.blocks.map (Block.mapArgs φ)⟩

@[simp] theorem Package.sel_mapArgs (φ : Poly α →ₐ[ZMod 2] Poly α) (E : Package α) :
    (E.mapArgs φ).sel = E.sel := by
  simp [Package.sel, Package.mapArgs, Block.mapArgs, List.flatMap_map]

theorem Block.selSum_mapArgs {φ : Poly α →ₐ[ZMod 2] Poly α} {B : Block α}
    (hφ : ∀ r ∈ B.selectors, φ (Xv r) = Xv r) (u : ℕ) : φ (B.selSum u) = (B.mapArgs φ).selSum u := by
  simp only [Block.selSum, Block.mapArgs, map_list_sum, List.map_map, List.zip_map_right]
  congr 1
  refine List.map_congr_left fun rg hrg => ?_
  simp only [Function.comp, Prod.map, id, map_mul]
  rw [hφ rg.1 (List.mem_toFinset.2 (B.mem_getD_sel_subset u rg.1 (List.of_mem_zip hrg).1))]

theorem Block.factor_mapArgs {φ : Poly α →ₐ[ZMod 2] Poly α} {B : Block α}
    (hφ : ∀ r ∈ B.selectors, φ (Xv r) = Xv r) : φ B.factor = (B.mapArgs φ).factor := by
  simp only [Block.factor, map_list_prod, List.map_map]
  have hh : (B.mapArgs φ).h = B.h := rfl
  rw [hh]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp, map_add, map_one, Block.selSum_mapArgs hφ u]

theorem argDeg_map_le {φ : Poly α →ₐ[ZMod 2] Poly α} (hφ : ∀ p, (φ p).deg ≤ p.deg) (l : List (Poly α)) :
    ((l.map φ).map Poly.deg).foldr max 0 ≤ (l.map Poly.deg).foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons]; exact max_le_max (hφ a) ih

/-- Each companion of `B` is mapped by `φ` to a companion of `B^φ` of no larger charge. -/
theorem Block.companion_mapArgs {φ : Poly α →ₐ[ZMod 2] Poly α} {B : Block α}
    (hφ : ∀ r ∈ B.selectors, φ (Xv r) = Xv r) (hdeg : ∀ p, (φ p).deg ≤ p.deg) {f : Gen α}
    (hf : f ∈ B.companions) :
    ∃ f' ∈ (B.mapArgs φ).companions, φ f.poly = f'.poly ∧ f'.charge ≤ f.charge := by
  simp only [Block.companions, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  refine ⟨⟨φ g * (B.mapArgs φ).factor, (φ g).deg + (B.mapArgs φ).h * ((B.mapArgs φ).argDeg + 1)⟩, ?_, ?_, ?_⟩
  · simp only [Block.companions, List.mem_map]
    exact ⟨φ g, by simp [Block.mapArgs]; exact ⟨g, hg, rfl⟩, rfl⟩
  · simp only [map_mul, Block.factor_mapArgs hφ]
  · have h1 := hdeg g
    have h2 : (B.mapArgs φ).argDeg ≤ B.argDeg := argDeg_map_le hdeg B.args
    have hh : (B.mapArgs φ).h = B.h := rfl
    simp only [hh]
    exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1))

/-- Every companion of `B^φ` is the image of a companion of `B`. -/
theorem Block.companion_mapArgs_inv {φ : Poly α →ₐ[ZMod 2] Poly α} {B : Block α}
    (hφ : ∀ r ∈ B.selectors, φ (Xv r) = Xv r) {f' : Gen α} (hf' : f' ∈ (B.mapArgs φ).companions) :
    ∃ f ∈ B.companions, f'.poly = φ f.poly := by
  simp only [Block.companions, List.mem_map, Block.mapArgs] at hf'
  obtain ⟨g', hg', rfl⟩ := hf'
  obtain ⟨g, hg, rfl⟩ := hg'
  refine ⟨⟨g * B.factor, g.deg + B.h * (B.argDeg + 1)⟩, ?_, ?_⟩
  · simp only [Block.companions, List.mem_map]; exact ⟨g, hg, rfl⟩
  · simp only [map_mul, Block.factor_mapArgs hφ]; rfl

theorem Package.companion_mapArgs {φ : Poly α →ₐ[ZMod 2] Poly α} {E : Package α}
    (hφ : ∀ r ∈ E.sel, φ (Xv r) = Xv r) (hdeg : ∀ p, (φ p).deg ≤ p.deg) {f : Gen α} (hf : f ∈ E.gens) :
    ∃ f' ∈ (E.mapArgs φ).gens, φ f.poly = f'.poly ∧ f'.charge ≤ f.charge := by
  simp only [Package.gens, List.mem_flatMap] at hf
  obtain ⟨B, hB, hfB⟩ := hf
  obtain ⟨f', hf', h1, h2⟩ := Block.companion_mapArgs (fun r hr => hφ r (E.selectors_subset_sel hB hr)) hdeg hfB
  refine ⟨f', ?_, h1, h2⟩
  simp only [Package.gens, Package.mapArgs, List.mem_flatMap, List.mem_map]
  exact ⟨_, ⟨B, hB, rfl⟩, hf'⟩

theorem Package.companion_mapArgs_inv {φ : Poly α →ₐ[ZMod 2] Poly α} {E : Package α}
    (hφ : ∀ r ∈ E.sel, φ (Xv r) = Xv r) {f' : Gen α} (hf' : f' ∈ (E.mapArgs φ).gens) :
    ∃ f ∈ E.gens, f'.poly = φ f.poly := by
  simp only [Package.gens, Package.mapArgs, List.mem_flatMap, List.mem_map] at hf'
  obtain ⟨_, ⟨B, hB, rfl⟩, hfB⟩ := hf'
  obtain ⟨f, hf, h⟩ := Block.companion_mapArgs_inv (fun r hr => hφ r (E.selectors_subset_sel hB hr)) hfB
  refine ⟨f, ?_, h⟩
  simp only [Package.gens, List.mem_flatMap]
  exact ⟨B, hB, hf⟩

/-! ## Variables after a substitution -/

theorem subst_varsIn {τ : α → Poly α} {U U' : Finset α} (hτ : ∀ v ∈ U, (τ v).VarsIn U') {p : Poly α}
    (hp : p.VarsIn U) : (subst τ p).VarsIn U' := by
  rw [eq_sum_X p, map_sum]
  refine Poly.VarsIn.sum _ _ fun m hm => ?_
  rw [map_smul, subst_X]
  refine Poly.VarsIn.smul ?_ _
  have key : ∀ s : Finset α, s ⊆ U → (∏ v ∈ s, τ v).VarsIn U' := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using Poly.varsIn_one
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      exact (hτ a (hs (Finset.mem_insert_self _ _))).mul (ih ((Finset.subset_insert _ _).trans hs))
  exact key m.s (hp m hm)

/-! ## The restriction -/

/-- The restriction by the matched pair `(i₀, j₀)`. -/
def rho (var : ℕ × ℕ → α) (P H : Finset ℕ) (i₀ j₀ : ℕ) : α → Poly α := fun v =>
  if v ∈ phpVars var {i₀} H ∪ phpVars var P {j₀} then (if v = var (i₀, j₀) then 1 else 0)
  else Xv v

theorem rho_cases (P H : Finset ℕ) (i₀ j₀ : ℕ) (v : α) :
    rho var P H i₀ j₀ v = 0 ∨ rho var P H i₀ j₀ v = 1 ∨ rho var P H i₀ j₀ v = Xv v := by
  unfold rho; split_ifs <;> simp

theorem rho_degLE (P H : Finset ℕ) (i₀ j₀ : ℕ) (v : α) : (rho var P H i₀ j₀ v).DegLE 1 := by
  rcases rho_cases P H i₀ j₀ v with h | h | h <;> rw [h]
  · exact Poly.degLE_zero
  · exact Poly.degLE_one
  · exact Poly.degLE_Xv v

theorem rho_var (hvar : Function.Injective var) {P H : Finset ℕ} {i₀ j₀ i j : ℕ} (hi : i ∈ P) (hj : j ∈ H) :
    rho var P H i₀ j₀ (var (i, j)) =
      if i = i₀ ∧ j = j₀ then 1 else if i = i₀ ∨ j = j₀ then 0 else Xv (var (i, j)) := by
  unfold rho phpVars
  have hmem : var (i, j) ∈ Finset.image var ({i₀} ×ˢ H) ∪ Finset.image var (P ×ˢ {j₀}) ↔ i = i₀ ∨ j = j₀ := by
    rw [Finset.mem_union, hvar.mem_finset_image, hvar.mem_finset_image, Finset.mem_product,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨h, hj⟩
      · exact Or.inr ⟨hi, h⟩
  have heq : var (i, j) = var (i₀, j₀) ↔ i = i₀ ∧ j = j₀ := by
    rw [hvar.eq_iff, Prod.mk.injEq]
  by_cases h1 : i = i₀ ∧ j = j₀
  · rw [if_pos (hmem.2 (Or.inl h1.1)), if_pos (heq.2 h1), if_pos h1]
  · by_cases h2 : i = i₀ ∨ j = j₀
    · rw [if_pos (hmem.2 h2), if_neg (fun h => h1 (heq.1 h)), if_neg h1, if_pos h2]
    · rw [if_neg (fun h => h2 (hmem.1 h)), if_neg h1, if_neg h2]

theorem rho_of_not_mem {P H : Finset ℕ} {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H) {v : α}
    (hv : v ∉ phpVars var P H) : rho var P H i₀ j₀ v = Xv v := by
  unfold rho
  rw [if_neg]
  intro h
  apply hv
  unfold phpVars at h ⊢
  rcases Finset.mem_union.1 h with h | h <;> obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 h <;>
    rw [Finset.mem_product, Finset.mem_singleton] at hab <;> refine Finset.mem_image_of_mem _ ?_ <;>
    rw [Finset.mem_product]
  · exact ⟨hab.1 ▸ hi₀, hab.2⟩
  · exact ⟨hab.1, hab.2 ▸ hj₀⟩

theorem phpVars_mono {P P' H H' : Finset ℕ} (hP : P' ⊆ P) (hH : H' ⊆ H) :
    phpVars var P' H' ⊆ phpVars var P H :=
  Finset.image_subset_image (Finset.product_subset_product hP hH)

/-- `ρ` sends each original variable to `0`, `1` or a variable of the restricted system. -/
theorem rho_varsIn (hvar : Function.Injective var) {P H : Finset ℕ} {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ P)
    (hj₀ : j₀ ∈ H) {S : Finset α} (hdo : Disjoint (phpVars var P H) S) :
    ∀ v ∈ phpVars var P H ∪ S, (rho var P H i₀ j₀ v).VarsIn (phpVars var (P.erase i₀) (H.erase j₀) ∪ S) := by
  intro v hv
  rcases Finset.mem_union.1 hv with hv | hv
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_product] at hij
    rw [rho_var hvar hij.1 hij.2]
    split_ifs with h1 h2
    · exact Poly.varsIn_one
    · exact Poly.varsIn_zero
    · push_neg at h2
      exact Poly.varsIn_Xv (Finset.mem_union_left _ (var_mem_phpVars (Finset.mem_erase.2 ⟨h2.1, hij.1⟩)
        (Finset.mem_erase.2 ⟨h2.2, hij.2⟩)))
  · rw [rho_of_not_mem hi₀ hj₀ (Finset.disjoint_right.1 hdo hv)]
    exact Poly.varsIn_Xv (Finset.mem_union_right _ hv)

/-- `ρ` maps each generator of `¬PHP(P, H)` to `0` or to a generator of `¬PHP(P \ {i₀}, H \ {j₀})` with the
same charge. -/
theorem rho_php (hvar : Function.Injective var) {P H : Finset ℕ} {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H)
    {f : Gen α} (hf : f ∈ php var P H) :
    subst (rho var P H i₀ j₀) f.poly = 0 ∨
      ∃ f' ∈ php var (P.erase i₀) (H.erase j₀), subst (rho var P H i₀ j₀) f.poly = f'.poly ∧
        f'.charge ≤ f.charge := by
  rcases mem_php.1 hf with ⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, i', hi', hlt, rfl⟩ | ⟨i, hi, j, hj, j', hj', hlt, rfl⟩
  · -- a choice axiom
    simp only [pigeonGen, map_add, map_one, map_sum, subst_Xv]
    rw [Finset.sum_congr rfl fun j hj => rho_var hvar hi hj]
    by_cases hii : i = i₀
    · left
      simp only [hii, true_and, true_or, if_true]
      rw [Finset.sum_ite_eq' H j₀ (fun _ => (1 : Poly α)), if_pos hj₀]
      exact Poly.add_self_eq_zero 1
    · right
      refine ⟨pigeonGen var (H.erase j₀) i, mem_php.2 (Or.inl ⟨i, Finset.mem_erase.2 ⟨hii, hi⟩, rfl⟩), ?_, le_rfl⟩
      simp only [pigeonGen, hii, false_and, false_or, if_false]
      congr 1
      rw [← Finset.add_sum_erase _ _ hj₀, if_pos rfl, zero_add]
      exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
  · -- a hole collision
    simp only [pairGen, map_mul, subst_Xv]
    rw [rho_var hvar hi hj, rho_var hvar hi' hj]
    by_cases hc : i = i₀ ∨ i' = i₀ ∨ j = j₀
    · left
      by_cases hjj : j = j₀
      · simp only [hjj, and_true, or_true, if_true]
        split_ifs <;> (try simp) <;> omega
      · simp only [hjj, and_false, or_false, if_false]
        rcases hc with h | h | h
        · simp [h]
        · simp [h]
        · exact absurd h hjj
    · right
      push_neg at hc
      refine ⟨pairGen var (i, j) (i', j), mem_php.2 (Or.inr (Or.inl ⟨j, Finset.mem_erase.2 ⟨hc.2.2, hj⟩,
        i, Finset.mem_erase.2 ⟨hc.1, hi⟩, i', Finset.mem_erase.2 ⟨hc.2.1, hi'⟩, hlt, rfl⟩)), ?_, le_rfl⟩
      simp [pairGen, hc.1, hc.2.1, hc.2.2]
  · -- a functional axiom
    simp only [pairGen, map_mul, subst_Xv]
    rw [rho_var hvar hi hj, rho_var hvar hi hj']
    by_cases hc : i = i₀ ∨ j = j₀ ∨ j' = j₀
    · left
      by_cases hii : i = i₀
      · simp only [hii, true_and, true_or, if_true]
        split_ifs <;> (try simp) <;> omega
      · simp only [hii, false_and, false_or, if_false]
        rcases hc with h | h | h
        · exact absurd h hii
        · simp [h]
        · simp [h]
    · right
      push_neg at hc
      refine ⟨pairGen var (i, j) (i, j'), mem_php.2 (Or.inr (Or.inr ⟨i, Finset.mem_erase.2 ⟨hc.1, hi⟩,
        j, Finset.mem_erase.2 ⟨hc.2.1, hj⟩, j', Finset.mem_erase.2 ⟨hc.2.2, hj'⟩, hlt, rfl⟩)), ?_, le_rfl⟩
      simp [pairGen, hc.1, hc.2.1, hc.2.2]

/-! ## Lemma G5 -/

/-- Admissible package for the original variables `old`: fresh selectors, arguments over `old` and the
package's selectors (leveled packages are admissible; the level order itself is not needed). -/
def Admissible (old : Finset α) (E : Package α) : Prop := Disjoint old E.sel ∧ E.ArgsIn old

/-- The restricted package `E^ρ`. -/
def restrictPkg (var : ℕ × ℕ → α) (P H : Finset ℕ) (i₀ j₀ : ℕ) (E : Package α) : Package α :=
  E.mapArgs (subst (rho var P H i₀ j₀))

theorem rho_fixes_sel {P H : Finset ℕ} {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H) {E : Package α}
    (hdo : Disjoint (phpVars var P H) E.sel) :
    ∀ r ∈ E.sel, subst (rho var P H i₀ j₀) (Xv r) = Xv r := by
  intro r hr
  rw [subst_Xv, rho_of_not_mem hi₀ hj₀ (Finset.disjoint_right.1 hdo hr)]

/-- **The restriction step.**  An extended refutation of `¬PHP(P, H)` of degree `D` with an admissible package
`E` gives an extended refutation of `¬PHP(P \ {i₀}, H \ {j₀})` of degree `D` with the admissible package
`E^ρ`. -/
theorem restriction_step (hvar : Function.Injective var) {P H : Finset ℕ} {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ P)
    (hj₀ : j₀ ∈ H) {D : ℕ} {E : Package α} (hE : Admissible (phpVars var P H) E)
    (h : HasExtRefutation (phpVars var P H) D (php var P H) E) :
    Admissible (phpVars var (P.erase i₀) (H.erase j₀)) (restrictPkg var P H i₀ j₀ E) ∧
      HasExtRefutation (phpVars var (P.erase i₀) (H.erase j₀)) D (php var (P.erase i₀) (H.erase j₀))
        (restrictPkg var P H i₀ j₀ E) := by
  have hsub : phpVars var (P.erase i₀) (H.erase j₀) ⊆ phpVars var P H :=
    phpVars_mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hvars := rho_varsIn hvar hi₀ hj₀ hE.1
  have hdeg : ∀ p, (subst (rho var P H i₀ j₀) p).deg ≤ p.deg := subst_deg_le (rho_degLE P H i₀ j₀)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [restrictPkg, Package.sel_mapArgs]
    exact Finset.disjoint_of_subset_left hsub hE.1
  · intro B' hB' g' hg'
    simp only [restrictPkg, Package.mapArgs, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    simp only [Block.mapArgs, List.mem_map] at hg'
    obtain ⟨g, hg, rfl⟩ := hg'
    rw [restrictPkg, Package.sel_mapArgs]
    exact subst_varsIn hvars (hE.2 B hB g hg)
  · rw [HasExtRefutation, one_mem_C_iff] at h ⊢
    have key := subst_W_le (τ := rho var P H i₀ j₀) (U := phpVars var P H ∪ E.sel)
      (U' := phpVars var (P.erase i₀) (H.erase j₀) ∪ E.sel) (S := ∅) (e := 1) (c := 0)
      (G := php var P H ++ E.gens) (G' := php var (P.erase i₀) (H.erase j₀) ++ (restrictPkg var P H i₀ j₀ E).gens)
      (fun v hv => ⟨hvars v hv, by simpa using rho_degLE P H i₀ j₀ v⟩)
      (by
        intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · rcases rho_php hvar hi₀ hj₀ hf with h0 | ⟨f', hf', h1, h2⟩
          · exact Or.inl h0
          · exact Or.inr ⟨Nat.zero_le _, f', List.mem_append_left _ hf', h1, h2⟩
        · obtain ⟨f', hf', h1, h2⟩ := Package.companion_mapArgs (rho_fixes_sel hi₀ hj₀ hE.1) hdeg hf
          exact Or.inr ⟨Nat.zero_le _, f', List.mem_append_right _ hf', h1, h2⟩)
      h
    rw [map_one] at key
    simpa [Wext, restrictPkg] using key

theorem range_succ_erase (n : ℕ) : (range (n + 1)).erase n = range n := by
  rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]

/-- **Lemma G5 (Restriction Monotonicity).**  Let `K old E` be a class of packages (it may depend on the
original variables) closed under the restriction of `¬PHP_{n+1}` by the pair (pigeon `n+1`, hole `n`).  A
`K`-package refuting `¬PHP_{n+1}` at degree `D` gives a `K`-package refuting `¬PHP_n` at degree `D`. -/
theorem restrictionMonotonicity (hvar : Function.Injective var) (K : Finset α → Package α → Prop)
    (hK : ∀ n E, Admissible (phpOldN var (n + 1)) E → K (phpOldN var (n + 1)) E →
      K (phpOldN var n) (restrictPkg var (range (n + 2)) (range (n + 1)) (n + 1) n E))
    (n D : ℕ)
    (h : ∃ E, K (phpOldN var (n + 1)) E ∧ Admissible (phpOldN var (n + 1)) E ∧
      HasExtRefutation (phpOldN var (n + 1)) D (phpN var (n + 1)) E) :
    ∃ E, K (phpOldN var n) E ∧ Admissible (phpOldN var n) E ∧
      HasExtRefutation (phpOldN var n) D (phpN var n) E := by
  obtain ⟨E, hKE, hE, hr⟩ := h
  have hstep := restriction_step (P := range (n + 2)) (H := range (n + 1)) (i₀ := n + 1) (j₀ := n) hvar
    (by simp) (by simp) hE hr
  rw [range_succ_erase, range_succ_erase] at hstep
  exact ⟨_, hK n E hE hKE, hstep⟩

/-- **Lemma G5, iterated.**  For `m ≤ n`, a `K`-refutation of `¬PHP_n` at degree `D` gives one of `¬PHP_m`;
equivalently, if no `K`-package refutes `¬PHP_m` at degree `D`, none refutes `¬PHP_n` for any `n ≥ m`. -/
theorem restrictionMonotonicity_le (hvar : Function.Injective var) (K : Finset α → Package α → Prop)
    (hK : ∀ n E, Admissible (phpOldN var (n + 1)) E → K (phpOldN var (n + 1)) E →
      K (phpOldN var n) (restrictPkg var (range (n + 2)) (range (n + 1)) (n + 1) n E))
    {m n : ℕ} (hmn : m ≤ n) (D : ℕ)
    (h : ∃ E, K (phpOldN var n) E ∧ Admissible (phpOldN var n) E ∧
      HasExtRefutation (phpOldN var n) D (phpN var n) E) :
    ∃ E, K (phpOldN var m) E ∧ Admissible (phpOldN var m) E ∧
      HasExtRefutation (phpOldN var m) D (phpN var m) E := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (restrictionMonotonicity hvar K hK n D h)

/-! ## The `e`-completable class is closed under restriction -/

theorem rho_commutes {P H : Finset ℕ} {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H) {S : Finset α}
    (hdo : Disjoint (phpVars var P H) S) (σ : α → Poly α) :
    (subst (selSubst S fun r => subst (rho var P H i₀ j₀) (σ r))).comp (subst (rho var P H i₀ j₀)) =
      (subst (rho var P H i₀ j₀)).comp (subst (selSubst S σ)) := by
  apply algHom_ext_Xv
  intro v
  simp only [AlgHom.comp_apply, subst_Xv]
  by_cases hv : v ∈ S
  · rw [rho_of_not_mem hi₀ hj₀ (Finset.disjoint_right.1 hdo hv), subst_Xv, selSubst_of_mem hv,
      selSubst_of_mem hv]
  · rw [selSubst_of_not_mem hv, subst_Xv]
    rcases rho_cases P H i₀ j₀ v with h | h | h <;> rw [h]
    · exact map_zero _
    · exact map_one _
    · rw [subst_Xv, selSubst_of_not_mem hv]

/-- If `σ` is an `e`-completion of `E`, then `ρ ∘ σ` is an `e`-completion of `E^ρ`. -/
theorem completion_restrict (hvar : Function.Injective var) {P H : Finset ℕ} {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ P)
    (hj₀ : j₀ ∈ H) {e : ℕ} {E : Package α} {σ : α → Poly α} (hdo : Disjoint (phpVars var P H) E.sel)
    (hσ : IsCompletion (phpVars var P H) e E σ) :
    IsCompletion (phpVars var (P.erase i₀) (H.erase j₀)) e (restrictPkg var P H i₀ j₀ E)
      (fun r => subst (rho var P H i₀ j₀) (σ r)) := by
  have hvars := rho_varsIn (S := ∅) hvar hi₀ hj₀ (Finset.disjoint_empty_right _)
  simp only [Finset.union_empty] at hvars
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [restrictPkg, Package.sel_mapArgs] at hr
    exact subst_varsIn hvars (hσ.vars r hr)
  · intro r hr
    rw [restrictPkg, Package.sel_mapArgs] at hr
    exact subst_degLE (rho_degLE P H i₀ j₀) (hσ.deg r hr)
  · intro g' hg'
    obtain ⟨g, hg, hpoly⟩ := Package.companion_mapArgs_inv (rho_fixes_sel hi₀ hj₀ hdo) hg'
    rw [hpoly, restrictPkg, Package.sel_mapArgs]
    have := congrArg (fun φ => φ g.poly) (rho_commutes hi₀ hj₀ hdo σ)
    simp only [AlgHom.comp_apply] at this
    rw [this, hσ.kills g hg, map_zero]

/-- **Lemma G5 for the `e`-completable class.**  `d_ENS^{(e)}(¬PHP_n)` is non-decreasing in `n`: a refutation
of `¬PHP_n` at degree `D` with an admissible package that has an `e`-completion gives such a refutation of
`¬PHP_m` for every `m ≤ n`. -/
theorem restrictionMonotonicity_completion (hvar : Function.Injective var) (e : ℕ) {m n : ℕ} (hmn : m ≤ n)
    (D : ℕ)
    (h : ∃ E, (∃ σ, IsCompletion (phpOldN var n) e E σ) ∧ Admissible (phpOldN var n) E ∧
      HasExtRefutation (phpOldN var n) D (phpN var n) E) :
    ∃ E, (∃ σ, IsCompletion (phpOldN var m) e E σ) ∧ Admissible (phpOldN var m) E ∧
      HasExtRefutation (phpOldN var m) D (phpN var m) E := by
  refine restrictionMonotonicity_le hvar (fun old E => ∃ σ, IsCompletion old e E σ) ?_ hmn D h
  intro k E hE ⟨σ, hσ⟩
  have := completion_restrict (P := range (k + 2)) (H := range (k + 1)) (i₀ := k + 1) (j₀ := k) hvar
    (by simp) (by simp) hE.1 hσ
  rw [range_succ_erase, range_succ_erase] at this
  exact ⟨_, this⟩

end ENS

end
