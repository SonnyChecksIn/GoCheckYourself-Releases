import TheoremI.TheoremI

/-!
# Lemma I.3 (transfer along a group) and Corollary I.4 (the lanes)

23 October 2026. Source: `induction-candidate-001/THEOREM.md`, Section 3.

A permutation `g` of the variables acts on monomials by image, and on `Poly α` as a ring automorphism
(`ENS.permPoly g`, Mathlib's `MonoidAlgebra.domCongr`).  It preserves degree and old-supportedness when it maps
`old` onto itself.  A *translate* `gE` of a package maps every argument and every selector by `g` (fresh
selectors in the same pattern).

* `ENS.transfer` (**Lemma I.3**): if `g` preserves `old` and the base `F` (as a set with charges) and `ℓ₀` is
  `g`-invariant on `A`, then `E` pseudo-completable with `φ` gives `gE` pseudo-completable with
  `(gφ)_{gs} = g(φ_s)`.
* `ENS.corollaryI4` (**Corollary I.4**): a finite family of translates `g_i E_{j_i}` (fresh selectors, pairwise
  disjoint) of packages that pass for a `G`-invariant `ℓ₀` has a union with `1 ∉ C_D` — one certificate per
  package, not per translate.
-/

open Finset
open scoped Pointwise

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-! ## The action of a permutation -/

/-- A permutation of the variables as a monoid isomorphism of monomials (image of the variable set). -/
def Mono.perm (g : Equiv.Perm α) : Mono α ≃* Mono α where
  toFun m := ⟨m.s.map g.toEmbedding⟩
  invFun m := ⟨m.s.map g.symm.toEmbedding⟩
  left_inv m := by ext1; simp [Finset.map_map]
  right_inv m := by ext1; simp [Finset.map_map]
  map_mul' m n := by ext1; simp [Finset.map_union]

@[simp] theorem Mono.perm_s (g : Equiv.Perm α) (m : Mono α) : (Mono.perm g m).s = m.s.map g.toEmbedding := rfl

/-- The ring automorphism of `A[V]` induced by a permutation of the variables. -/
def permPoly (g : Equiv.Perm α) : Poly α ≃ₐ[ZMod 2] Poly α := MonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (Mono.perm g)

theorem permPoly_X (g : Equiv.Perm α) (m : Mono α) : permPoly g (X m) = X (Mono.perm g m) := by
  simp [permPoly, X, MonoidAlgebra.domCongr_single]

/-- The image of a generator, the charge unchanged. -/
def Gen.perm (g : Equiv.Perm α) (f : Gen α) : Gen α := ⟨permPoly g f.poly, f.charge⟩

/-- The translate of a block: arguments and selectors mapped by `g`. -/
def Block.perm (g : Equiv.Perm α) (B : Block α) : Block α :=
  ⟨B.args.map (permPoly g), B.sel.map (List.map g)⟩

/-- The translate `gE` of a package. -/
def Package.perm (g : Equiv.Perm α) (E : Package α) : Package α := ⟨E.blocks.map (Block.perm g)⟩

/-- The transported family `(gφ)_t = g(φ_{g⁻¹ t})`. -/
def phiPerm (g : Equiv.Perm α) (φ : Finset α → Poly α) : Finset α → Poly α :=
  fun t => permPoly g (φ (t.map g.symm.toEmbedding))

/-! ## Elementary properties -/

theorem permPoly_varsIn (g : Equiv.Perm α) {p : Poly α} {U : Finset α} (hp : p.VarsIn U) :
    (permPoly g p).VarsIn (U.map g.toEmbedding) := by
  rw [eq_sum_X p, map_sum]
  refine Poly.VarsIn.sum _ _ fun m hm => ?_
  rw [map_smul, permPoly_X]
  refine Poly.VarsIn.smul (Poly.varsIn_X ?_) _
  simp only [Mono.perm_s]
  exact Finset.map_subset_map.2 (hp m hm)

theorem permPoly_degLE (g : Equiv.Perm α) {p : Poly α} {d : ℕ} (hp : p.DegLE d) : (permPoly g p).DegLE d := by
  rw [eq_sum_X p, map_sum]
  refine Poly.DegLE.sum _ _ fun m hm => ?_
  rw [map_smul, permPoly_X]
  refine Poly.DegLE.smul (Poly.degLE_X ?_) _
  simp only [Mono.deg, Mono.perm_s, Finset.card_map]
  exact hp m hm

theorem deg_permPoly (g : Equiv.Perm α) (p : Poly α) : (permPoly g p).deg = p.deg := by
  apply le_antisymm
  · exact Poly.deg_le_of_degLE (permPoly_degLE g (Poly.degLE_deg p))
  · have := permPoly_degLE g.symm (Poly.degLE_deg (permPoly g p))
    have h : permPoly g.symm (permPoly g p) = p := by
      show (permPoly g.symm) ((permPoly g) p) = p
      have : ∀ q : Poly α, permPoly g.symm (permPoly g q) = q := by
        intro q
        have hX : ∀ m, permPoly g.symm (permPoly g (X m)) = X m := by
          intro m; rw [permPoly_X, permPoly_X]; congr 1; ext1; simp [Finset.map_map]
        rw [eq_sum_X q, map_sum, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul, hX]
      exact this p
    rw [h] at this
    exact Poly.deg_le_of_degLE this

theorem permPoly_symm_apply (g : Equiv.Perm α) (p : Poly α) : permPoly g.symm (permPoly g p) = p := by
  have hX : ∀ m, permPoly g.symm (permPoly g (X m)) = X m := by
    intro m; rw [permPoly_X, permPoly_X]; congr 1; ext1; simp [Finset.map_map]
  rw [eq_sum_X p, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul, hX]

theorem permPoly_symm_apply' (g : Equiv.Perm α) (p : Poly α) : permPoly g (permPoly g.symm p) = p := by
  simpa using permPoly_symm_apply g.symm p

/-- The companions of a translate are the images of the companions. -/
theorem Block.companions_perm (g : Equiv.Perm α) (B : Block α) :
    (B.perm g).companions = B.companions.map (Gen.perm g) := by
  have hsel : ∀ u, (B.perm g).sel.getD u [] = (B.sel.getD u []).map g := by
    intro u
    simp only [Block.perm, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases B.sel[u]? <;> rfl
  have hargs : (B.perm g).args = B.args.map (permPoly g) := rfl
  have hselSum : ∀ u, (B.perm g).selSum u = permPoly g (B.selSum u) := by
    intro u
    rw [Block.selSum, Block.selSum, hsel u, hargs, List.zip_map, List.map_map, map_list_sum, List.map_map]
    apply congrArg
    apply List.map_congr_left
    rintro ⟨r, a⟩ _
    simp only [Function.comp, Prod.map, map_mul, Xv, permPoly_X]
    congr 2
  have hh : (B.perm g).h = B.h := by simp [Block.h, Block.perm]
  have hfactor : (B.perm g).factor = permPoly g B.factor := by
    simp only [Block.factor, hh, map_list_prod, List.map_map]
    apply congrArg
    apply List.map_congr_left
    intro u _
    simp only [Function.comp, map_add, map_one, hselSum]
  have hargDeg : (B.perm g).argDeg = B.argDeg := by
    simp only [Block.argDeg, Block.perm, List.map_map]
    apply congrArg
    apply List.map_congr_left
    intro a _
    exact deg_permPoly g a
  rw [Block.companions, Block.companions, hfactor, hargDeg, hh, hargs, List.map_map, List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp, Gen.perm, map_mul, deg_permPoly]

theorem Package.gens_perm (g : Equiv.Perm α) (E : Package α) : (E.perm g).gens = E.gens.map (Gen.perm g) := by
  simp [Package.gens, Package.perm, List.flatMap_map, List.map_flatMap, Block.companions_perm]

@[simp] theorem Package.blocks_perm (g : Equiv.Perm α) (E : Package α) :
    (E.perm g).blocks = E.blocks.map (Block.perm g) := rfl
@[simp] theorem Block.sel_perm (g : Equiv.Perm α) (B : Block α) : (B.perm g).sel = B.sel.map (List.map g) := rfl

theorem Package.sel_perm (g : Equiv.Perm α) (E : Package α) : (E.perm g).sel = E.sel.map g.toEmbedding := by
  ext v
  simp only [Package.sel, List.mem_toFinset, List.mem_flatMap, Package.blocks_perm, List.mem_map, Finset.mem_map,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨B', ⟨B, hB, rfl⟩, hv⟩
    rw [Block.sel_perm, List.mem_flatten] at hv
    obtain ⟨l, hl, hvl⟩ := hv
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hl
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hvl
    exact ⟨w, ⟨B, hB, List.mem_flatten.2 ⟨row, hrow, hw⟩⟩, rfl⟩
  · rintro ⟨w, ⟨B, hB, hw⟩, rfl⟩
    obtain ⟨row, hrow, hw⟩ := List.mem_flatten.1 hw
    refine ⟨Block.perm g B, ⟨B, hB, rfl⟩, ?_⟩
    rw [Block.sel_perm, List.mem_flatten]
    exact ⟨row.map g, List.mem_map.2 ⟨row, hrow, rfl⟩, List.mem_map.2 ⟨w, hw, rfl⟩⟩

/-! ## `Ψ` and the action -/

/-- `Ψ_{gφ}(g p) = g(Ψ_φ p)` when `g` maps `old` onto itself. -/
theorem Psi_phiPerm (old : Finset α) (g : Equiv.Perm α) (hold : old.map g.toEmbedding = old)
    (φ : Finset α → Poly α) (p : Poly α) :
    Psi old (phiPerm g φ) (permPoly g p) = permPoly g (Psi old φ p) := by
  have : (Psi old (phiPerm g φ)).comp (permPoly g).toLinearMap = (permPoly g).toLinearMap.comp (Psi old φ) := by
    apply Poly.linearMap_ext
    intro m
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, permPoly_X, Psi_X, Mono.perm_s, phiPerm, map_mul]
    have h1 : (m.s.map g.toEmbedding \ old).map g.symm.toEmbedding = m.s \ old := by
      conv_lhs => rw [← hold]
      rw [← Finset.map_sdiff, Finset.map_map]
      simp
    have h2 : m.s.map g.toEmbedding ∩ old = (m.s ∩ old).map g.toEmbedding := by
      conv_lhs => rw [← hold]
      rw [Finset.map_inter]
    rw [h1, h2]
    rfl
  exact congrArg (fun L => L p) this

/-! ## Lemma I.3 -/

/-- **Lemma I.3 (transfer along a group).** Let `g` be a permutation of the variables with `g(old) = old`, let
the base `F` be closed under `g⁻¹` (as a set of generators with charges), and let `ℓ₀` be `g`-invariant on `A`.
If `E` is `ℓ₀`-pseudo-completable with `φ`, then the translate `gE` is `ℓ₀`-pseudo-completable with `gφ`. -/
theorem transfer (old : Finset α) {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)} {E : Package α}
    {φ : Finset α → Poly α} (g : Equiv.Perm α) (hold : old.map g.toEmbedding = old)
    (hF : ∀ f ∈ F, Gen.perm g.symm f ∈ F)
    (hℓ : ∀ p : Poly α, p.VarsIn old → ℓ₀ (permPoly g p) = ℓ₀ p)
    (h : IsPseudoCompletion old ℓ₀ D F E φ) :
    IsPseudoCompletion old ℓ₀ D F (E.perm g) (phiPerm g φ) := by
  have hold' : old.map g.symm.toEmbedding = old := by
    conv_lhs => rw [← hold]
    rw [Finset.map_map]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [phiPerm, h.one]
  · intro s
    rw [phiPerm, ← hold]
    exact permPoly_varsIn g (h.vars _)
  · intro s
    refine (permPoly_degLE g (h.deg _)).mono ?_
    simp [Finset.card_map]
  · intro p hp
    have : Wext old D F (E.perm g) ≤ LinearMap.ker (ℓ₀.comp (Psi old (phiPerm g φ))) := by
      rw [Wext, W, Submodule.span_le]
      rintro q ⟨f, hf, m, hm, hd, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      -- the row is the `g`-image of a row of `(F, E)`
      set f' : Gen α := Gen.perm g.symm f with hf'
      set m' : Mono α := Mono.perm g.symm m with hm'
      have hrow : X m * f.poly = permPoly g (X m' * f'.poly) := by
        rw [map_mul, permPoly_X, hm', hf']
        simp only [Gen.perm, permPoly_symm_apply']
        congr 2
        ext1; simp [Finset.map_map]
      have hf'mem : f' ∈ F ++ E.gens := by
        rcases List.mem_append.1 hf with hfF | hfE
        · exact List.mem_append_left _ (hF f hfF)
        · rw [Package.gens_perm] at hfE
          obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hfE
          refine List.mem_append_right _ ?_
          have : Gen.perm g.symm (Gen.perm g f₀) = f₀ := by
            simp [Gen.perm, permPoly_symm_apply]
          rw [hf', this]; exact hf₀
      have hm'U : m'.s ⊆ old ∪ E.sel := by
        rw [hm', Mono.perm_s]
        have := hm
        rw [Package.sel_perm, ← hold, ← Finset.map_union] at this
        intro v hv
        rw [Finset.mem_map] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        have := this hw
        rw [Finset.mem_map] at this
        obtain ⟨u, hu, hu'⟩ := this
        have : u = g.symm w := by
          apply g.injective
          simpa using hu'
        rw [Equiv.coe_toEmbedding, ← this]
        exact hu
      have hd' : m'.deg + f'.charge ≤ D := by
        simpa [hm', hf', Mono.deg, Mono.perm_s, Finset.card_map, Gen.perm] using hd
      rw [hrow, Psi_phiPerm old g hold, hℓ _ ?_]
      · exact h.kills _ (row_mem_W hf'mem hm'U hd')
      · -- `Ψ_φ` lands in `A`
        rw [eq_sum_X (X m' * f'.poly), map_sum]
        refine Poly.VarsIn.sum _ _ fun k _ => ?_
        rw [map_smul, Psi_X]
        exact ((h.vars _).mul (Poly.varsIn_X Finset.inter_subset_right)).smul _
    exact LinearMap.mem_ker.1 (this hp)

/-! ## Corollary I.4 -/

/-- **Corollary I.4 (the lanes).** Let `ℓ₀` be a base design that is invariant under every permutation of a
family `gs` (each preserving `old` and the base `F`), and let `E_1, …, E_m` be packages that pass for `ℓ₀`.  For
any finite list of translates `g E_j` with fresh, pairwise disjoint selectors, the literal union of all of them
(every block of every translate, cross rows included) satisfies `1 ∉ C_D(F, ∪ g E_j)`; the certificate is one
`φ^j` per package. -/
theorem corollaryI4 (old : Finset α) {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (T : List (Equiv.Perm α × Package α × (Finset α → Poly α)))
    (hold : ∀ x ∈ T, old.map x.1.toEmbedding = old)
    (hFinv : ∀ x ∈ T, ∀ f ∈ F, Gen.perm x.1.symm f ∈ F)
    (hinv : ∀ x ∈ T, ∀ p : Poly α, p.VarsIn old → ℓ₀ (permPoly x.1 p) = ℓ₀ p)
    (hpass : ∀ x ∈ T, IsPseudoCompletion old ℓ₀ D F x.2.1 x.2.2)
    (hgens : ∀ x ∈ T, (x.2.1.perm x.1).GensIn old)
    (holdsel : ∀ x ∈ T, Disjoint old (x.2.1.perm x.1).sel)
    (hpair : (T.map fun x => (x.2.1.perm x.1).sel).Pairwise Disjoint) :
    ¬ HasExtRefutation old D F (Package.unionList (T.map fun x => x.2.1.perm x.1)) := by
  have := theoremI_not_hasExtRefutation old hℓ hF (T.map fun x => (x.2.1.perm x.1, phiPerm x.1 x.2.2))
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hgens x hx)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact holdsel x hx)
    (by
      have e : ((T.map fun x => (x.2.1.perm x.1, phiPerm x.1 x.2.2)).map fun y => y.1.sel) =
          T.map fun x => (x.2.1.perm x.1).sel := by rw [List.map_map]; rfl
      rw [e]; exact hpair)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact transfer old x.1 (hold x hx) (hFinv x hx) (hinv x hx) (hpass x hx))
  have e2 : (T.map fun x => (x.2.1.perm x.1, phiPerm x.1 x.2.2)).map Prod.fst = T.map fun x => x.2.1.perm x.1 := by
    rw [List.map_map]; rfl
  rw [e2] at this
  exact this.2

end ENS

end
