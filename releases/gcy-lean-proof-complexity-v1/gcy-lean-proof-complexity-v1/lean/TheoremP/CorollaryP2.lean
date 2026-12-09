import TheoremP.Subst

/-!
# Corollary P2: completable packages are inert in any union

24 October 2026. Source: `union-theory-001/THEOREM.md`, Section 5 (the definition of
pseudo-completion with its special cases (i) affine completion and (ii) base completion, and Corollary P2).

* `ENS.AffineCompletion`, `ENS.BaseCompletion` : `σ` sends each selector of `E'` to an affine polynomial in the
  original variables, and every companion of `E'` becomes `0` (affine completion), or an element of
  `R_{charge}(F)` (base completion), after the substitution.
* `ENS.subst_Wext_union` : the heart of the proof: `σ~` maps `W_D(F, E ∪ E')` into `W_D(F, E)`.
* `ENS.corollaryP2` : **Corollary P2.** `C_D(F, E ∪ E') = C_D(F, E)` for every package `E` and every `D`.
* `ENS.BaseCompletion.union`, `ENS.AffineCompletion.union`, `..._unionList` : unions of completable packages
  are completable.
* `ENS.corollaryP2_list` : adding any number of completable packages to any union changes nothing.
* `ENS.BaseCompletion.isPseudoCompletion` : cases (i)/(ii) of the definition: a completion gives the
  pseudo-completion `φ_s = Π_{r ∈ s} σ(r)` for EVERY `ℓ` killing `R_D(F)`, so Theorem P applies to it.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α] (old : Finset α)

/-- **Base completion** (THEOREM.md Section 5, case (ii)): `σ(r)` affine in the original variables for every
selector `r` of `E'`, and `σ~(E'_j) ∈ R_{deg E'_j}(F)` for every companion (degree = its charge). -/
structure BaseCompletion (F : List (Gen α)) (E' : Package α) (σ : α → Poly α) : Prop where
  vars : ∀ v ∈ E'.sel, (σ v).VarsIn old
  deg : ∀ v ∈ E'.sel, (σ v).DegLE 1
  comp : ∀ g ∈ E'.gens, subst (selSubst E'.sel σ) g.poly ∈ R old g.charge F

/-- **Affine completion** (THEOREM.md Section 5, case (i); the two-bit proof, Section 1): `σ(r)` affine in the
original variables, and every companion vanishes after the substitution (reduced form: vanishes on the cube). -/
structure AffineCompletion (E' : Package α) (σ : α → Poly α) : Prop where
  vars : ∀ v ∈ E'.sel, (σ v).VarsIn old
  deg : ∀ v ∈ E'.sel, (σ v).DegLE 1
  comp : ∀ g ∈ E'.gens, subst (selSubst E'.sel σ) g.poly = 0

/-- An affine completion is a base completion, for every base `F`. -/
theorem AffineCompletion.baseCompletion {E' : Package α} {σ : α → Poly α} (h : AffineCompletion old E' σ)
    (F : List (Gen α)) : BaseCompletion old F E' σ :=
  ⟨h.vars, h.deg, fun g hg => by rw [h.comp g hg]; exact zero_mem _⟩

/-! ## The substitution maps the union's rows into the rows of `(F, E)` -/

/-- **The heart of Corollary P2.** If `E'` has a base completion `σ`, the selectors are fresh, and `E` is any
package, then `σ~` maps `W_D(F, E ∪ E')` into `W_D(F, E)`. -/
theorem subst_Wext_union {D : ℕ} {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E E' : Package α} {σ : α → Poly α} (hσ : BaseCompletion old F E' σ) (hE : E.GensIn old)
    (hS' : Disjoint old E'.sel) (hSS' : Disjoint E.sel E'.sel) {p : Poly α}
    (hp : p ∈ Wext old D F (E.union E')) : subst (selSubst E'.sel σ) p ∈ Wext old D F E := by
  have hUS : Disjoint (old ∪ E.sel) E'.sel := Finset.disjoint_union_left.2 ⟨hS', hSS'⟩
  have key : Wext old D F (E.union E') ≤
      (Wext old D F E).comap (subst (selSubst E'.sel σ)).toLinearMap := by
    rw [Wext, W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    rw [Package.gens_union, ← List.append_assoc] at hf
    rw [Package.sel_union] at hm
    simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    rw [subst_selSubst_X]
    have hm₁ : m.s \ E'.sel ⊆ old ∪ E.sel := by
      intro v hv
      rcases Finset.mem_union.1 (hm (Finset.mem_sdiff.1 hv).1) with h | h
      · exact Finset.mem_union_left _ h
      · rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_union_right _ h
        · exact absurd h (Finset.mem_sdiff.1 hv).2
    have hcard : (m.s \ E'.sel).card + (m.s ∩ E'.sel).card = m.deg :=
      Finset.card_sdiff_add_card_inter m.s E'.sel
    have hav : (∏ v ∈ m.s ∩ E'.sel, σ v).VarsIn old :=
      Poly.VarsIn.prod fun v hv => hσ.vars v (Finset.mem_inter.1 hv).2
    have had : (∏ v ∈ m.s ∩ E'.sel, σ v).DegLE (m.s ∩ E'.sel).card :=
      Poly.DegLE.prod fun v hv => hσ.deg v (Finset.mem_inter.1 hv).2
    rcases List.mem_append.1 hf with hf₁ | hf₂
    · -- a base row or a companion row of `E`: `σ~` fixes the generator
      have hfv : f.poly.VarsIn (old ∪ E.sel) := by
        rcases List.mem_append.1 hf₁ with h | h
        · exact (hF f h).mono Finset.subset_union_left
        · exact hE f h
      rw [subst_selSubst_eq_self σ hUS hfv, mul_comm (X _), mul_assoc]
      exact mul_row_mem_W had (hav.mono Finset.subset_union_left) hf₁ hm₁
        (by simp only [Mono.deg]; omega)
    · -- a companion row of `E'`: the generator becomes an element of `R_{charge}(F)`
      have hb : (X ⟨m.s \ E'.sel⟩ * ∏ v ∈ m.s ∩ E'.sel, σ v).DegLE m.deg := by
        rw [← hcard]; exact (Poly.degLE_X le_rfl).mul had
      have hbv : (X ⟨m.s \ E'.sel⟩ * ∏ v ∈ m.s ∩ E'.sel, σ v).VarsIn (old ∪ E.sel) :=
        (Poly.varsIn_X hm₁).mul (hav.mono Finset.subset_union_left)
      have hr : subst (selSubst E'.sel σ) f.poly ∈ W f.charge F (old ∪ E.sel) :=
        W_mono_U f.charge F Finset.subset_union_left (hσ.comp f hf₂)
      have := mul_mem_W hb hbv hr
      exact W_mono_G D (fun g hg => List.mem_append_left _ hg) _ (W_mono_D (by omega) _ _ this)
  exact key hp

/-! ## Corollary P2 -/

/-- `C_D(F, ·)` only depends on the generators (as a set) and the selectors. -/
theorem C_congr {D : ℕ} {F : List (Gen α)} {E E' : Package α} (hg : ∀ g, g ∈ E.gens ↔ g ∈ E'.gens)
    (hs : E.sel = E'.sel) : C old D F E = C old D F E' :=
  le_antisymm (C_mono old (fun g h => (hg g).1 h) hs.le) (C_mono old (fun g h => (hg g).2 h) hs.ge)

/-- **Corollary P2 (union-theory-001 THEOREM.md, Section 5).** If `E'` has a base completion (in particular an
affine completion), then for every package `E` (fresh selectors) and every budget `D`,
`C_D(F, E ∪ E') = C_D(F, E)`. -/
theorem corollaryP2 {D : ℕ} {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E E' : Package α} {σ : α → Poly α} (hσ : BaseCompletion old F E' σ) (hE : E.GensIn old)
    (hS' : Disjoint old E'.sel) (hSS' : Disjoint E.sel E'.sel) :
    C old D F (E.union E') = C old D F E := by
  apply le_antisymm
  · intro p hp
    obtain ⟨hpW, hpA⟩ := Submodule.mem_inf.1 hp
    refine Submodule.mem_inf.2 ⟨?_, hpA⟩
    rw [← subst_selSubst_eq_self σ hS' hpA]
    exact subst_Wext_union old hF hσ hE hS' hSS' hpW
  · exact C_mono old (fun g hg => by rw [Package.gens_union]; exact List.mem_append_left _ hg)
      (by rw [Package.sel_union]; exact Finset.subset_union_left)

/-- **Corollary P2, the other order**: `C_D(F, E' ∪ E) = C_D(F, E)`. -/
theorem corollaryP2' {D : ℕ} {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E E' : Package α} {σ : α → Poly α} (hσ : BaseCompletion old F E' σ) (hE : E.GensIn old)
    (hS' : Disjoint old E'.sel) (hSS' : Disjoint E.sel E'.sel) :
    C old D F (E'.union E) = C old D F E := by
  rw [← corollaryP2 old hF hσ hE hS' hSS']
  refine C_congr old (fun g => ?_) ?_
  · simp only [Package.gens_union, List.mem_append]; exact or_comm
  · simp only [Package.sel_union]; exact Finset.union_comm _ _

/-- With an affine completion (case (i)). -/
theorem corollaryP2_affine {D : ℕ} {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    {E E' : Package α} {σ : α → Poly α} (hσ : AffineCompletion old E' σ) (hE : E.GensIn old)
    (hS' : Disjoint old E'.sel) (hSS' : Disjoint E.sel E'.sel) :
    C old D F (E.union E') = C old D F E :=
  corollaryP2 old hF (hσ.baseCompletion old F) hE hS' hSS'

/-! ## Unions of completable packages are completable -/

/-- The combined substitution of two completions with disjoint selector sets. -/
def joinSubst (S₁ : Finset α) (σ₁ σ₂ : α → Poly α) : α → Poly α := fun v => if v ∈ S₁ then σ₁ v else σ₂ v

/-- On the variables of `E₁` (old variables and `S₁`), the combined substitution is the one of `E₁`. -/
theorem selSubst_join_left {S₁ S₂ : Finset α} (σ₁ σ₂ : α → Poly α) (h1 : Disjoint old S₁)
    (h2 : Disjoint old S₂) : ∀ v ∈ old ∪ S₁,
      selSubst (S₁ ∪ S₂) (joinSubst S₁ σ₁ σ₂) v = selSubst S₁ σ₁ v := by
  intro v hv
  by_cases hv1 : v ∈ S₁
  · simp [selSubst, joinSubst, hv1]
  · have hvo : v ∈ old := by
      rcases Finset.mem_union.1 hv with h | h
      · exact h
      · exact absurd h hv1
    have hv2 : v ∉ S₂ := Finset.disjoint_left.1 h2 hvo
    simp [selSubst, hv1, hv2]

theorem selSubst_join_right {S₁ S₂ : Finset α} (σ₁ σ₂ : α → Poly α) (h1 : Disjoint old S₁)
    (h12 : Disjoint S₁ S₂) : ∀ v ∈ old ∪ S₂,
      selSubst (S₁ ∪ S₂) (joinSubst S₁ σ₁ σ₂) v = selSubst S₂ σ₂ v := by
  intro v hv
  by_cases hv2 : v ∈ S₂
  · have hv1 : v ∉ S₁ := fun h => Finset.disjoint_left.1 h12 h hv2
    simp [selSubst, joinSubst, hv1, hv2]
  · have hvo : v ∈ old := by
      rcases Finset.mem_union.1 hv with h | h
      · exact h
      · exact absurd h hv2
    have hv1 : v ∉ S₁ := Finset.disjoint_left.1 h1 hvo
    simp [selSubst, hv1, hv2]

/-- **The union of two base-completable packages is base-completable** (with the combined `σ`). -/
theorem BaseCompletion.union {F : List (Gen α)} {E₁ E₂ : Package α} {σ₁ σ₂ : α → Poly α}
    (h₁ : BaseCompletion old F E₁ σ₁) (h₂ : BaseCompletion old F E₂ σ₂)
    (hE₁ : E₁.GensIn old) (hE₂ : E₂.GensIn old)
    (hS₁ : Disjoint old E₁.sel) (hS₂ : Disjoint old E₂.sel) (h12 : Disjoint E₁.sel E₂.sel) :
    BaseCompletion old F (E₁.union E₂) (joinSubst E₁.sel σ₁ σ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [Package.sel_union] at hv
    by_cases hv1 : v ∈ E₁.sel
    · simp only [joinSubst, hv1, if_true]; exact h₁.vars v hv1
    · simp only [joinSubst, hv1, if_false]
      exact h₂.vars v ((Finset.mem_union.1 hv).resolve_left hv1)
  · intro v hv
    rw [Package.sel_union] at hv
    by_cases hv1 : v ∈ E₁.sel
    · simp only [joinSubst, hv1, if_true]; exact h₁.deg v hv1
    · simp only [joinSubst, hv1, if_false]
      exact h₂.deg v ((Finset.mem_union.1 hv).resolve_left hv1)
  · intro g hg
    rw [Package.gens_union, List.mem_append] at hg
    rw [Package.sel_union]
    rcases hg with hg | hg
    · rw [subst_congr (selSubst_join_left old σ₁ σ₂ hS₁ hS₂) (hE₁ g hg)]
      exact h₁.comp g hg
    · rw [subst_congr (selSubst_join_right old σ₁ σ₂ hS₁ h12) (hE₂ g hg)]
      exact h₂.comp g hg

/-- **The union of two affinely completable packages is affinely completable.** -/
theorem AffineCompletion.union {E₁ E₂ : Package α} {σ₁ σ₂ : α → Poly α}
    (h₁ : AffineCompletion old E₁ σ₁) (h₂ : AffineCompletion old E₂ σ₂)
    (hE₁ : E₁.GensIn old) (hE₂ : E₂.GensIn old)
    (hS₁ : Disjoint old E₁.sel) (hS₂ : Disjoint old E₂.sel) (h12 : Disjoint E₁.sel E₂.sel) :
    AffineCompletion old (E₁.union E₂) (joinSubst E₁.sel σ₁ σ₂) := by
  have hb := BaseCompletion.union old (h₁.baseCompletion old []) (h₂.baseCompletion old []) hE₁ hE₂ hS₁ hS₂ h12
  refine ⟨hb.vars, hb.deg, ?_⟩
  intro g hg
  rw [Package.gens_union, List.mem_append] at hg
  rw [Package.sel_union]
  rcases hg with hg | hg
  · rw [subst_congr (selSubst_join_left old σ₁ σ₂ hS₁ hS₂) (hE₁ g hg)]
    exact h₁.comp g hg
  · rw [subst_congr (selSubst_join_right old σ₁ σ₂ hS₁ h12) (hE₂ g hg)]
    exact h₂.comp g hg

/-- The empty package is (trivially) affinely completable. -/
theorem affineCompletion_empty (σ : α → Poly α) : AffineCompletion old Package.empty σ :=
  ⟨by simp, by simp, by simp⟩

/-- **Finite unions**: the union of a list of base-completable packages (fresh, pairwise disjoint selectors)
is base-completable. -/
theorem BaseCompletion.unionList {F : List (Gen α)} (L : List (Package α × (α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, BaseCompletion old F x.1 x.2) :
    ∃ σ, BaseCompletion old F (Package.unionList (L.map Prod.fst)) σ := by
  induction L with
  | nil => exact ⟨fun _ => 0, (affineCompletion_empty old _).baseCompletion old F⟩
  | cons x rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpair
    obtain ⟨σr, hσr⟩ := ih (fun y hy => hgens y (List.mem_cons_of_mem _ hy))
      (fun y hy => hold y (List.mem_cons_of_mem _ hy)) hpair.2
      (fun y hy => heach y (List.mem_cons_of_mem _ hy))
    refine ⟨joinSubst x.1.sel x.2 σr, ?_⟩
    simp only [List.map_cons, Package.unionList_cons]
    refine (heach x (List.mem_cons_self ..)).union old hσr (hgens x (List.mem_cons_self ..))
      (Package.gensIn_unionList old fun E hE => ?_) (hold x (List.mem_cons_self ..))
      (Package.disjoint_old_sel_unionList old fun E hE => ?_)
      (Package.disjoint_sel_unionList fun E' hE' => ?_)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE
      exact hgens y (List.mem_cons_of_mem _ hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE
      exact hold y (List.mem_cons_of_mem _ hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE'
      exact hpair.1 _ (List.mem_map.2 ⟨y, hy, rfl⟩)

/-- **Corollary P2, list form.** Adding any finite family of base-completable packages to any package `E`
(all selectors fresh and pairwise disjoint) changes nothing: `C_D(F, E ∪ E'_1 ∪ … ∪ E'_k) = C_D(F, E)`. -/
theorem corollaryP2_list {D : ℕ} {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package α}
    (hE : E.GensIn old) (L : List (Package α × (α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint) (hEL : ∀ x ∈ L, Disjoint E.sel x.1.sel)
    (heach : ∀ x ∈ L, BaseCompletion old F x.1 x.2) :
    C old D F (E.union (Package.unionList (L.map Prod.fst))) = C old D F E := by
  obtain ⟨σ, hσ⟩ := BaseCompletion.unionList old L hgens hold hpair heach
  refine corollaryP2 old hF hσ hE (Package.disjoint_old_sel_unionList old fun E' hE' => ?_)
    (Package.disjoint_sel_unionList fun E' hE' => ?_)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE'
    exact hold y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE'
    exact hEL y hy

/-! ## Cases (i)/(ii) of the definition: a completion is a pseudo-completion for every `ℓ` killing `R_D` -/

/-- The polynomials `φ_s = Π_{r ∈ s} σ(r)` of a completion (`0` outside the selectors, never used). -/
def completionPhi (S : Finset α) (σ : α → Poly α) : Finset α → Poly α :=
  fun s => ∏ v ∈ s, if v ∈ S then σ v else 0

/-- Every element of `W_D(F, E)` uses only old variables and selectors of `E`. -/
theorem Wext_varsIn {D : ℕ} {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package α}
    (hE : E.GensIn old) {p : Poly α} (hp : p ∈ Wext old D F E) : p.VarsIn (old ∪ E.sel) := by
  let V : Submodule (ZMod 2) (Poly α) :=
    { carrier := {q | q.VarsIn (old ∪ E.sel)}
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := Poly.varsIn_zero
      smul_mem' := fun c _ hq => hq.smul c }
  have : Wext old D F E ≤ V := by
    rw [Wext, W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, _, rfl⟩
    refine (Poly.varsIn_X hm).mul ?_
    rcases List.mem_append.1 hf with h | h
    · exact (hF f h).mono Finset.subset_union_left
    · exact hE f h
  exact this hp

/-- On polynomials over `old ∪ S` (with `S` disjoint from `old`), `Ψ_φ` for `φ = completionPhi S σ` is `σ~`. -/
theorem Psi_completionPhi {S : Finset α} (σ : α → Poly α) (hS : Disjoint old S) {p : Poly α}
    (hp : p.VarsIn (old ∪ S)) : Psi old (completionPhi S σ) p = subst (selSubst S σ) p := by
  refine Poly.linearMap_ext_varsIn (f := Psi old (completionPhi S σ))
    (g := (subst (selSubst S σ)).toLinearMap) ?_ hp
  intro m hm
  simp only [AlgHom.toLinearMap_apply]
  rw [Psi_X, subst_selSubst_X, mul_comm]
  have h1 : m.s \ old = m.s ∩ S := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hv, hvo⟩
      exact ⟨hv, (Finset.mem_union.1 (hm hv)).resolve_left hvo⟩
    · rintro ⟨hv, hvS⟩
      exact ⟨hv, fun hvo => Finset.disjoint_left.1 hS hvo hvS⟩
  have h2 : m.s ∩ old = m.s \ S := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hv, hvo⟩
      exact ⟨hv, Finset.disjoint_left.1 hS hvo⟩
    · rintro ⟨hv, hvS⟩
      exact ⟨hv, (Finset.mem_union.1 (hm hv)).resolve_right hvS⟩
  rw [h1, h2, completionPhi]
  congr 1
  exact Finset.prod_congr rfl fun v hv => if_pos (Finset.mem_inter.1 hv).2

/-- **Cases (i)/(ii) of the definition of pseudo-completion (THEOREM.md Section 5).** A base completion `σ`
of `E'` gives the pseudo-completion `φ_s = Π_{r ∈ s} σ(r)`, and `ℓ_φ` kills `W_D(F, E')` for EVERY `ℓ`
killing `R_D(F)` ("every row maps into `R_D`"). -/
theorem BaseCompletion.isPseudoCompletion {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hR : ∀ p ∈ R old D F, ℓ p = 0) (hF : ∀ f ∈ F, f.poly.VarsIn old) {E' : Package α}
    {σ : α → Poly α} (hσ : BaseCompletion old F E' σ) (hE' : E'.GensIn old) (hS' : Disjoint old E'.sel) :
    IsPseudoCompletion old ℓ D F E' (completionPhi E'.sel σ) := by
  refine ⟨by simp [completionPhi], ?_, ?_, ?_⟩
  · intro s
    refine Poly.VarsIn.prod fun v _ => ?_
    split_ifs with h
    · exact hσ.vars v h
    · exact Poly.varsIn_zero
  · intro s
    refine Poly.DegLE.prod fun v _ => ?_
    split_ifs with h
    · exact hσ.deg v h
    · exact Poly.degLE_zero
  · intro p hp
    rw [Psi_completionPhi old σ hS' (Wext_varsIn old hF hE' hp)]
    have hp' : p ∈ Wext old D F (Package.empty.union E') := hp
    have := subst_Wext_union old hF hσ (E := Package.empty) (by simp [Package.GensIn]) hS'
      (by simp) hp'
    rw [← R_eq_Wext_empty] at this
    exact hR _ this

end ENS

end

#print axioms ENS.subst_Wext_union
#print axioms ENS.corollaryP2
#print axioms ENS.corollaryP2'
#print axioms ENS.corollaryP2_affine
#print axioms ENS.BaseCompletion.union
#print axioms ENS.AffineCompletion.union
#print axioms ENS.BaseCompletion.unionList
#print axioms ENS.corollaryP2_list
#print axioms ENS.BaseCompletion.isPseudoCompletion
