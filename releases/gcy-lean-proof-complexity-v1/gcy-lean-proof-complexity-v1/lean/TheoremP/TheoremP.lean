import TheoremP.CorollaryP2

/-!
# Theorem P (product designs) and Corollary P1, in the written form

24 October 2026. Source: `union-theory-001/THEOREM.md`, Section 5.

The core computation (the product polynomials pseudo-complete the union) is `ENS.IsPseudoCompletion.union` of
lean-theorem-i-002 (`TheoremI/TheoremI.lean`, reused byte-identically).  This file states Theorem P as written:

* `ENS.theoremP` : for ANY linear `ℓ` (no normalisation) and `E₁`, `E₂` `ℓ`-pseudo-completable at budget `D`,
  `ℓ_∪(m₀ s₁ s₂) := ℓ(φ¹_{s₁} φ²_{s₂} m₀)` (a) is given by that formula on every monomial, (b) has argument of
  degree `≤ deg m₀ + |s₁| + |s₂|` (well defined on `A_{≤D}`), (c) extends `ℓ`, (d) vanishes on `W^∪_D`; hence
  (e) `C_D(F, E₁ ∪ E₂) ⊆ ker ℓ`, and (f) if `ℓ(1) = 1` the union has no extended refutation of degree `D`.
* `ENS.theoremP_list` : the same for any finite union, with `Φ_{s_1…s_k} = Π_i φ^i_{s_i}`.
* `ENS.corollaryP1` : Corollary P1.
* Domain fidelity (`ENS.IsPseudoCompletion.congr_ell`, `ENS.isPseudoCompletion_of_bounded`): the written
  definition only has `ℓ` on `A_{≤D}` and `φ_s` for `|s| ≤ D`; when every generator's polynomial has degree
  `≤` its charge, values of `ℓ` outside `A_{≤D}` and `φ_s` for `|s| > D` provably never matter.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α] (old : Finset α)

/-! ## Helpers -/

/-- Any pseudo-completion forces `ℓ` to kill `R_D(F)` (as `R_D(F) ⊆ C_D(F, E)`). -/
theorem IsPseudoCompletion.kills_R {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package α} {φ : Finset α → Poly α}
    (h : IsPseudoCompletion old ℓ D F E φ) : ∀ p ∈ R old D F, ℓ p = 0 :=
  fun _ hp => h.kills_C old (R_le_C old D hF E hp)

/-- The empty package is `ℓ`-pseudo-completable (`φ ≡ 1`) for every `ℓ` killing `R_D(F)`. -/
theorem isPseudoCompletion_empty_of_kills_R {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hR : ∀ p ∈ R old D F, ℓ p = 0) (hF : ∀ f ∈ F, f.poly.VarsIn old) :
    IsPseudoCompletion old ℓ D F Package.empty (fun _ => 1) := by
  refine ⟨rfl, fun _ => Poly.varsIn_one, fun _ => Poly.degLE_one, ?_⟩
  intro p hp
  rw [← R_eq_Wext_empty] at hp
  rw [Psi_eq_self_of_varsIn old rfl (R_le_C old D hF Package.empty hp).2]
  exact hR p hp

/-! ## Theorem P, two packages -/

/-- (a) The explicit formula: `ℓ_∪(m₀ s₁ s₂) = ℓ(φ¹_{s₁} · φ²_{s₂} · m₀)`. -/
theorem ellPhi_prodPhi_X (ℓ : Poly α →ₗ[ZMod 2] ZMod 2) {S₁ S₂ : Finset α} (φ₁ φ₂ : Finset α → Poly α)
    (hS₁ : Disjoint old S₁) (hS₂ : Disjoint old S₂) (h12 : Disjoint S₁ S₂)
    {m₀ s₁ s₂ : Finset α} (hm₀ : m₀ ⊆ old) (hs₁ : s₁ ⊆ S₁) (hs₂ : s₂ ⊆ S₂) :
    ellPhi old ℓ (prodPhi S₁ S₂ φ₁ φ₂) (X ⟨m₀ ∪ s₁ ∪ s₂⟩) = ℓ (φ₁ s₁ * φ₂ s₂ * X ⟨m₀⟩) := by
  rw [ellPhi_apply, Psi_X, prodPhi]
  have a1 : ∀ v ∈ S₁, v ∉ old := fun v h ho => Finset.disjoint_left.1 hS₁ ho h
  have a2 : ∀ v ∈ S₂, v ∉ old := fun v h ho => Finset.disjoint_left.1 hS₂ ho h
  have a12 : ∀ v ∈ S₁, v ∉ S₂ := fun v h h' => Finset.disjoint_left.1 h12 h h'
  have e1 : (m₀ ∪ s₁ ∪ s₂) \ old ∩ S₁ = s₁ := by
    ext v
    have := @hm₀ v; have := @hs₁ v; have := @hs₂ v; have := a1 v; have := a2 v; have := a12 v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have e2 : (m₀ ∪ s₁ ∪ s₂) \ old ∩ S₂ = s₂ := by
    ext v
    have := @hm₀ v; have := @hs₁ v; have := @hs₂ v; have := a1 v; have := a2 v; have := a12 v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have e3 : (m₀ ∪ s₁ ∪ s₂) ∩ old = m₀ := by
    ext v
    have := @hm₀ v; have := @hs₁ v; have := @hs₂ v; have := a1 v; have := a2 v
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [e1, e2, e3]

/-- (b) Well defined: the argument `φ¹_{s₁} φ²_{s₂} m₀` has degree `≤ deg m₀ + |s₁| + |s₂|`, so for
`deg m₀ + |s₁| + |s₂| ≤ D` it lies in `A_{≤D}`, the domain of `ℓ`. -/
theorem prodPhi_arg_degLE {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)} {E₁ E₂ : Package α}
    {φ₁ φ₂ : Finset α → Poly α} (h₁ : IsPseudoCompletion old ℓ D F E₁ φ₁)
    (h₂ : IsPseudoCompletion old ℓ D F E₂ φ₂) (m₀ s₁ s₂ : Finset α) :
    (φ₁ s₁ * φ₂ s₂ * X ⟨m₀⟩).DegLE (m₀.card + s₁.card + s₂.card) ∧
    (φ₁ s₁ * φ₂ s₂ * X ⟨m₀⟩).VarsIn (old ∪ m₀) := by
  refine ⟨((h₁.deg s₁).mul (h₂.deg s₂)).mul (Poly.degLE_X le_rfl) |>.mono (by simp only [Mono.deg]; omega), ?_⟩
  exact (((h₁.vars s₁).mul (h₂.vars s₂)).mono Finset.subset_union_left).mul
    (Poly.varsIn_X Finset.subset_union_right)

/-- **Theorem P (union-theory-001 THEOREM.md, Section 5).** Let `ℓ` be any linear functional and let `E₁`, `E₂`
(fresh selectors) be `ℓ`-pseudo-completable at budget `D` with polynomials `φ¹`, `φ²`.  Then
`ℓ_∪(m₀ s₁ s₂) := ℓ(φ¹_{s₁} · φ²_{s₂} · m₀)` is a well-defined functional (`ellPhi` of the product polynomials)
that extends `ℓ` and vanishes on `W^∪_D = W_D(F, E₁ ∪ E₂)`.  Consequently `C_D(F, E₁ ∪ E₂) ⊆ ker ℓ`, and if
`ℓ(1) = 1` the union has no extended Nullstellensatz refutation of degree `D`. -/
theorem theoremP {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) {E₁ E₂ : Package α} {φ₁ φ₂ : Finset α → Poly α}
    (h₁ : IsPseudoCompletion old ℓ D F E₁ φ₁) (h₂ : IsPseudoCompletion old ℓ D F E₂ φ₂)
    (hE₁ : E₁.GensIn old) (hE₂ : E₂.GensIn old)
    (hS₁ : Disjoint old E₁.sel) (hS₂ : Disjoint old E₂.sel) (h12 : Disjoint E₁.sel E₂.sel) :
    -- (a) the formula on monomials
    (∀ m₀ s₁ s₂ : Finset α, m₀ ⊆ old → s₁ ⊆ E₁.sel → s₂ ⊆ E₂.sel →
      ellPhi old ℓ (prodPhi E₁.sel E₂.sel φ₁ φ₂) (X ⟨m₀ ∪ s₁ ∪ s₂⟩) = ℓ (φ₁ s₁ * φ₂ s₂ * X ⟨m₀⟩)) ∧
    -- (b) well defined: the argument of `ℓ` has degree `≤ deg m₀ + |s₁| + |s₂|` and is in `A`
    (∀ m₀ s₁ s₂ : Finset α, m₀ ⊆ old →
      (φ₁ s₁ * φ₂ s₂ * X ⟨m₀⟩).DegLE (m₀.card + s₁.card + s₂.card) ∧ (φ₁ s₁ * φ₂ s₂ * X ⟨m₀⟩).VarsIn old) ∧
    -- (c) it extends `ℓ`
    (∀ p : Poly α, p.VarsIn old → ellPhi old ℓ (prodPhi E₁.sel E₂.sel φ₁ φ₂) p = ℓ p) ∧
    -- (d) it vanishes on `W^∪_D`
    (∀ p ∈ Wext old D F (E₁.union E₂), ellPhi old ℓ (prodPhi E₁.sel E₂.sel φ₁ φ₂) p = 0) ∧
    -- (e) `C_D(F, E₁ ∪ E₂) ⊆ ker ℓ`
    (∀ p ∈ C old D F (E₁.union E₂), ℓ p = 0) ∧
    -- (f) no refutation when `ℓ(1) = 1`
    (ℓ 1 = 1 → ¬ HasExtRefutation old D F (E₁.union E₂)) := by
  have hu := h₁.union old h₂ hF hE₁ hE₂ hS₁ hS₂ h12
  refine ⟨fun m₀ s₁ s₂ hm₀ hs₁ hs₂ => ellPhi_prodPhi_X old ℓ φ₁ φ₂ hS₁ hS₂ h12 hm₀ hs₁ hs₂,
    fun m₀ s₁ s₂ hm₀ => ?_, fun p hp => ellPhi_eq_on_A old hu.one hp, hu.kills,
    fun p hp => hu.kills_C old hp, fun h1 => not_hasExtRefutation_of_isDesign old (hu.isDesign old h1)⟩
  obtain ⟨hd, hv⟩ := prodPhi_arg_degLE old h₁ h₂ m₀ s₁ s₂
  exact ⟨hd, hv.mono (Finset.union_subset subset_rfl hm₀)⟩

/-! ## Theorem P, finite unions -/

/-- **Theorem P for any finite union**, with `Φ_{s_1…s_k} = Π_i φ^i_{s_i}` (`prodPhiList`), for any `ℓ`
killing `R_D(F)` (automatic as soon as the family is nonempty: `theoremP_list_of_ne_nil`). -/
theorem theoremP_list {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hR : ∀ p ∈ R old D F, ℓ p = 0) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ D F x.1 x.2) :
    IsPseudoCompletion old ℓ D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) ∧
    (∀ p : Poly α, p.VarsIn old → ellPhi old ℓ (prodPhiList L) p = ℓ p) ∧
    (∀ p ∈ C old D F (Package.unionList (L.map Prod.fst)), ℓ p = 0) ∧
    (ℓ 1 = 1 → ¬ HasExtRefutation old D F (Package.unionList (L.map Prod.fst))) := by
  have hu : IsPseudoCompletion old ℓ D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) := by
    induction L with
    | nil => exact isPseudoCompletion_empty_of_kills_R old hR hF
    | cons x rest ih =>
      rw [List.map_cons, List.pairwise_cons] at hpair
      have hrest := ih (fun y hy => hgens y (List.mem_cons_of_mem _ hy))
        (fun y hy => hold y (List.mem_cons_of_mem _ hy)) hpair.2
        (fun y hy => heach y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, Package.unionList_cons, prodPhiList]
      refine (heach x (List.mem_cons_self ..)).union old hrest hF (hgens x (List.mem_cons_self ..))
        (Package.gensIn_unionList old fun E hE => ?_) (hold x (List.mem_cons_self ..))
        (Package.disjoint_old_sel_unionList old fun E hE => ?_)
        (Package.disjoint_sel_unionList fun E' hE' => ?_)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE
        exact hgens y (List.mem_cons_of_mem _ hy)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE
        exact hold y (List.mem_cons_of_mem _ hy)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hE'
        exact hpair.1 _ (List.mem_map.2 ⟨y, hy, rfl⟩)
  exact ⟨hu, fun p hp => ellPhi_eq_on_A old hu.one hp, fun p hp => hu.kills_C old hp,
    fun h1 => not_hasExtRefutation_of_isDesign old (hu.isDesign old h1)⟩

/-- For a nonempty family the hypothesis "`ℓ` kills `R_D(F)`" is automatic. -/
theorem theoremP_list_of_ne_nil {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (L : List (Package α × (Finset α → Poly α))) (hne : L ≠ [])
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ D F x.1 x.2) :
    IsPseudoCompletion old ℓ D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) ∧
    (∀ p ∈ C old D F (Package.unionList (L.map Prod.fst)), ℓ p = 0) ∧
    (ℓ 1 = 1 → ¬ HasExtRefutation old D F (Package.unionList (L.map Prod.fst))) := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hR := (heach x (List.mem_cons_self ..)).kills_R old hF
  obtain ⟨h1, -, h3, h4⟩ := theoremP_list old hR hF _ hgens hold hpair heach
  exact ⟨h1, h3, h4⟩

/-- **Corollary P1 (THEOREM.md Section 5).** Let `V` contain `C_D(F, E_i)` for every `i`, and let `ℓ` be a base
functional with `ℓ(1) = 1` and `ℓ(V) = 0`.  If every `E_i` is `ℓ`-pseudo-completable at budget `D`, then the
union of the `E_i` has no extended refutation of degree `D`: `1 ∉ C_D(F, ∪ E_i)`.  (A nonempty family, so that
`V ⊇ R_D(F)`.) -/
theorem corollaryP1 {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (V : Submodule (ZMod 2) (Poly α))
    (L : List (Package α × (Finset α → Poly α))) (hne : L ≠ [])
    (_hV : ∀ x ∈ L, C old D F x.1 ≤ V) (h1 : ℓ 1 = 1) (_hℓV : ∀ p ∈ V, ℓ p = 0)
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ D F x.1 x.2) :
    ¬ HasExtRefutation old D F (Package.unionList (L.map Prod.fst)) ∧
    (1 : Poly α) ∉ C old D F (Package.unionList (L.map Prod.fst)) := by
  have h := (theoremP_list_of_ne_nil old hF L hne hgens hold hpair heach).2.2 h1
  exact ⟨h, h⟩

/-! ## Domain fidelity: `ℓ` on `A_{≤D}` only, `φ_s` for `|s| ≤ D` only -/

/-- The generators of `(F, E)` have reduced degree at most their charge (true for the encoding: the charge is
the ordinary degree before reduction). -/
def GensDegLE (F : List (Gen α)) (E : Package α) : Prop := ∀ f ∈ F ++ E.gens, f.poly.DegLE f.charge

theorem Poly.DegLE.listSum {d : ℕ} (l : List (Poly α)) (h : ∀ p ∈ l, p.DegLE d) : l.sum.DegLE d := by
  induction l with
  | nil => simpa using (Poly.degLE_zero (α := α) (d := d))
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem Poly.DegLE.listProd {k : ℕ} (l : List (Poly α)) (h : ∀ p ∈ l, p.DegLE k) :
    l.prod.DegLE (l.length * k) := by
  induction l with
  | nil => simpa using (Poly.degLE_one (α := α) (d := 0))
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons]
    exact ((h a (List.mem_cons_self ..)).mul (ih fun p hp => h p (List.mem_cons_of_mem _ hp))).mono
      (Nat.le_of_eq (by ring))

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The factor `Π_{u<h} (1 + Σ_j r_{u,j} g_j)` has degree `≤ h (q + 1)` (step 4 of Theorem A's proof). -/
theorem Block.factor_degLE (B : Block α) : B.factor.DegLE (B.h * (B.argDeg + 1)) := by
  have hl : ∀ p ∈ (List.range B.h).map (fun u => 1 + B.selSum u), p.DegLE (B.argDeg + 1) := by
    intro p hp
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hp
    refine Poly.degLE_one.add (Poly.DegLE.listSum _ fun q hq => ?_)
    obtain ⟨rg, hrg, rfl⟩ := List.mem_map.1 hq
    have h1 : (Xv rg.1).DegLE 1 := Poly.degLE_X (by simp [Mono.deg])
    have h2 : rg.2.DegLE B.argDeg :=
      (Poly.degLE_deg rg.2).mono (le_foldr_max (List.mem_map_of_mem (List.of_mem_zip hrg).2))
    exact (h1.mul h2).mono (by omega)
  have := Poly.DegLE.listProd _ hl
  rwa [List.length_map, List.length_range] at this

/-- **Every companion has degree `≤` its charge** (`deg g_i + h (q + 1)`), in the model, for every block. -/
theorem Package.gens_degLE (E : Package α) : ∀ c ∈ E.gens, c.poly.DegLE c.charge := by
  intro c hc
  simp only [Package.gens, List.mem_flatMap] at hc
  obtain ⟨B, _, hcB⟩ := hc
  simp only [Block.companions, List.mem_map] at hcB
  obtain ⟨g, _, rfl⟩ := hcB
  exact (Poly.degLE_deg g).mul (Block.factor_degLE B)

/-- `GensDegLE` reduces to the base generators (the charge convention for `F`); companions are automatic. -/
theorem gensDegLE_of_base {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.DegLE f.charge) (E : Package α) :
    GensDegLE F E := by
  intro f hf
  rcases List.mem_append.1 hf with h | h
  · exact hF f h
  · exact Package.gens_degLE E f h

/-- Every element of `W_D(F, E)` has degree `≤ D` when the generators have degree `≤` their charge. -/
theorem Wext_degLE {D : ℕ} {F : List (Gen α)} {E : Package α} (hdeg : GensDegLE F E) {p : Poly α}
    (hp : p ∈ Wext old D F E) : p.DegLE D := by
  let V : Submodule (ZMod 2) (Poly α) :=
    { carrier := {q | q.DegLE D}
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := Poly.degLE_zero
      smul_mem' := fun c _ hq => hq.smul c }
  have : Wext old D F E ≤ V := by
    rw [Wext, W, Submodule.span_le]
    rintro q ⟨f, hf, m, _, hd, rfl⟩
    exact ((Poly.degLE_X le_rfl).mul (hdeg f hf)).mono hd
  exact this hp

/-- `Ψ_φ` does not raise degree, and lands in `A`. -/
theorem Psi_degLE_varsIn {φ : Finset α → Poly α} (hv : ∀ s, (φ s).VarsIn old) (hd : ∀ s, (φ s).DegLE s.card)
    {p : Poly α} {d : ℕ} (hp : p.DegLE d) : (Psi old φ p).DegLE d ∧ (Psi old φ p).VarsIn old := by
  rw [eq_sum_X p, map_sum]
  constructor
  · refine Poly.DegLE.sum _ _ fun m hm => ?_
    rw [map_smul, Psi_X]
    refine (((hd _).mul (Poly.degLE_X le_rfl)).mono ?_).smul _
    have := Finset.card_sdiff_add_card_inter m.s old
    have hm' := hp m hm
    simp only [Mono.deg] at hm' ⊢
    rw [Finset.inter_comm] at this ⊢
    omega
  · refine Poly.VarsIn.sum _ _ fun m _ => ?_
    rw [map_smul, Psi_X]
    exact ((hv _).mul (Poly.varsIn_X Finset.inter_subset_right)).smul _

/-- **Only `ℓ` on `A_{≤D}` matters.** If `ℓ` and `ℓ'` agree on `A_{≤D}`, a pseudo-completion for `ℓ` is one for
`ℓ'`. -/
theorem IsPseudoCompletion.congr_ell {ℓ ℓ' : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    {E : Package α} {φ : Finset α → Poly α} (h : IsPseudoCompletion old ℓ D F E φ) (hdeg : GensDegLE F E)
    (hagree : ∀ q : Poly α, q.VarsIn old → q.DegLE D → ℓ q = ℓ' q) :
    IsPseudoCompletion old ℓ' D F E φ := by
  refine ⟨h.one, h.vars, h.deg, fun p hp => ?_⟩
  obtain ⟨hd, hv⟩ := Psi_degLE_varsIn old h.vars h.deg (Wext_degLE old hdeg hp)
  rw [← hagree _ hv hd]
  exact h.kills p hp

/-- The written definition of pseudo-completion: `φ_s` only for `|s| ≤ D`. -/
structure IsPseudoCompletionD (ℓ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (F : List (Gen α)) (E : Package α)
    (φ : Finset α → Poly α) : Prop where
  one : φ ∅ = 1
  vars : ∀ s : Finset α, s.card ≤ D → (φ s).VarsIn old
  deg : ∀ s : Finset α, s.card ≤ D → (φ s).DegLE s.card
  kills : ∀ p ∈ Wext old D F E, ℓ (Psi old φ p) = 0

/-- **Only `φ_s` for `|s| ≤ D` matters.** A written-form pseudo-completion, truncated by `φ_s := 0` for
`|s| > D`, is a pseudo-completion in the sense of the model (and conversely, trivially). -/
theorem isPseudoCompletion_of_bounded {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    {E : Package α} {φ : Finset α → Poly α} (h : IsPseudoCompletionD old ℓ D F E φ) (hdeg : GensDegLE F E) :
    IsPseudoCompletion old ℓ D F E (fun s => if s.card ≤ D then φ s else 0) := by
  refine ⟨by simp [h.one], fun s => ?_, fun s => ?_, fun p hp => ?_⟩
  · split_ifs with hs
    · exact h.vars s hs
    · exact Poly.varsIn_zero
  · split_ifs with hs
    · exact h.deg s hs
    · exact Poly.degLE_zero
  · rw [Poly.linearMap_ext_support (f := Psi old (fun s => if s.card ≤ D then φ s else 0))
      (g := Psi old φ) (P := fun n => n.deg ≤ D) ?_ (Wext_degLE old hdeg hp)]
    · exact h.kills p hp
    · intro n hn
      rw [Psi_X, Psi_X, if_pos ((Finset.card_le_card Finset.sdiff_subset).trans hn)]

theorem IsPseudoCompletion.bounded {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    {E : Package α} {φ : Finset α → Poly α} (h : IsPseudoCompletion old ℓ D F E φ) :
    IsPseudoCompletionD old ℓ D F E φ :=
  ⟨h.one, fun s _ => h.vars s, fun s _ => h.deg s, h.kills⟩

end ENS

end

#print axioms ENS.ellPhi_prodPhi_X
#print axioms ENS.theoremP
#print axioms ENS.theoremP_list
#print axioms ENS.theoremP_list_of_ne_nil
#print axioms ENS.corollaryP1
#print axioms ENS.IsPseudoCompletion.congr_ell
#print axioms ENS.isPseudoCompletion_of_bounded
#print axioms ENS.Package.gens_degLE
#print axioms ENS.gensDegLE_of_base
