import TheoremI.TheoremI

/-!
# Theorem I at every degree budget `D`, and Lemma I.2 with the bound `|s| ≤ D - 2`

24 October 2026. Source: `theorem-i-degrees-001/THEOREM-D.md`, reviewed in
`lean-theorem-i-d-001/REVIEW.md` (ACCEPTED WITH FIXES).

* `ENS.theoremI_everyD`  : **Theorem I_D** for every budget `D` (the product design of the union of passing
  packages, and `1 ∉ C_D`).  `ENS.theoremI_D5_instance`, `ENS.theoremI_D6_instance`, `ENS.theoremI_D7_instance`
  are obtained from it by instantiating `D`.
* `ENS.lemmaI2_general`  : the selector-part bound of an admitted companion row, for any level-one block of any
  accuracy `h`: `|n ∖ V_0| + charge ≤ D + h` (REVIEW.md Fix 1: per companion, not per block).
* `ENS.lemmaI2_D`        : **Lemma I.2_D**: for level-one, accuracy-one blocks whose arguments all have degree
  exactly `1` (`Package.AffineL1`), every monomial of every admitted companion row at budget `D` has a selector
  part of size `≤ D - 2`.  `ENS.lemmaI2_D5` (`≤ 3`), `ENS.lemmaI2_D6` (`≤ 4`), `ENS.lemmaI2_D7` (`≤ 5`) by
  instantiation.
* `ENS.lemmaI2_D_truncate`, `ENS.lemmaI2_D_iff` : `φ_s := 0` for `|s| > D - 2` is admissible, and only the `φ_s`
  with `|s| ≤ D - 2` decide whether `φ` is a pseudo-completion.
* The planted false variants are proved false in `TheoremIDCounter.lean` (bound `D - 3`, truncation at
  `D - 3`, a constant argument, level one dropped) and `TheoremIDPyr.lean` (per-step condition dropped).
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α] (old : Finset α)

/-! ## Theorem I at every budget -/

/-- **Theorem I_D (THEOREM-D.md Section 2), every budget `D`.**  For every `D`: if `ℓ₀` is a base design at budget
`D` and `E_1, …, E_k` are fresh packages each `ℓ₀`-pseudo-completable at budget `D`, then the product functional
`ℓ(m₀ s_1 ⋯ s_k) = ℓ₀(φ^1_{s_1} ⋯ φ^k_{s_k} m₀)` is a design of the union at budget `D` and
`1 ∉ C_D(F, E_1 ∪ ⋯ ∪ E_k)`. -/
theorem theoremI_everyD (D : ℕ) {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ D F x.1 x.2) :
    IsPseudoCompletion old ℓ₀ D F (Package.unionList (L.map Prod.fst)) (prodPhiList L) ∧
    IsDesign old (ellPhi old ℓ₀ (prodPhiList L)) D F (Package.unionList (L.map Prod.fst)) ∧
    (1 : Poly α) ∉ C old D F (Package.unionList (L.map Prod.fst)) :=
  ⟨theoremI old hℓ hF L hgens hold hpair heach,
   theoremI_not_hasExtRefutation old hℓ hF L hgens hold hpair heach⟩

/-- The `D = 5` corollary, as an instance of `theoremI_everyD`. -/
theorem theoremI_D5_instance {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ 5 F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ 5 F x.1 x.2) :
    (1 : Poly α) ∉ C old 5 F (Package.unionList (L.map Prod.fst)) :=
  (theoremI_everyD old 5 hℓ hF L hgens hold hpair heach).2.2

/-- The `D = 6` case, as an instance of `theoremI_everyD`. -/
theorem theoremI_D6_instance {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ 6 F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ 6 F x.1 x.2) :
    (1 : Poly α) ∉ C old 6 F (Package.unionList (L.map Prod.fst)) :=
  (theoremI_everyD old 6 hℓ hF L hgens hold hpair heach).2.2

/-- The `D = 7` case, as an instance of `theoremI_everyD`. -/
theorem theoremI_D7_instance {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ 7 F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ 7 F x.1 x.2) :
    (1 : Poly α) ∉ C old 7 F (Package.unionList (L.map Prod.fst)) :=
  (theoremI_everyD old 7 hℓ hF L hgens hold hpair heach).2.2

/-- The instance agrees with the D = 5 theorem of lean-theorem-i-002 (same statement, two derivations). -/
theorem theoremI_D5_agrees {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ 5 F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (L : List (Package α × (Finset α → Poly α)))
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ 5 F x.1 x.2) :
    theoremI_D5_instance old hℓ hF L hgens hold hpair heach = theoremI_D5 old hℓ hF L hgens hold hpair heach :=
  rfl

/-! ## Selector degree -/

/-- `p` has selector degree at most `k`: every monomial of `p` has at most `k` variables outside `old`. -/
def Poly.SelLE (p : Poly α) (k : ℕ) : Prop := ∀ n ∈ p.coeff.support, (n.s \ old).card ≤ k

namespace Poly

variable {old}

theorem selLE_zero {k : ℕ} : (0 : Poly α).SelLE old k := by simp [Poly.SelLE]

theorem selLE_X {m : Mono α} {k : ℕ} (h : (m.s \ old).card ≤ k) : (X m).SelLE old k := by
  intro n hn; rw [support_X, Finset.mem_singleton] at hn; subst hn; exact h

theorem selLE_one {k : ℕ} : (1 : Poly α).SelLE old k := by
  rw [← X_one]; exact selLE_X (by simp)

theorem SelLE.of_varsIn {p : Poly α} (h : p.VarsIn old) (k : ℕ) : p.SelLE old k := by
  intro n hn; rw [Finset.sdiff_eq_empty_iff_subset.2 (h n hn)]; simp

theorem SelLE.mono {p : Poly α} {k l : ℕ} (h : p.SelLE old k) (hkl : k ≤ l) : p.SelLE old l :=
  fun n hn => (h n hn).trans hkl

theorem SelLE.add {p q : Poly α} {k : ℕ} (hp : p.SelLE old k) (hq : q.SelLE old k) : (p + q).SelLE old k := by
  intro m hm
  rw [MonoidAlgebra.coeff_add] at hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

theorem SelLE.mul {p q : Poly α} {k l : ℕ} (hp : p.SelLE old k) (hq : q.SelLE old l) :
    (p * q).SelLE old (k + l) := by
  intro m hm
  have := MonoidAlgebra.support_coeff_mul_subset p q hm
  rw [Finset.mem_mul] at this
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  simp only [Mono.mul_s, Finset.union_sdiff_distrib]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hp a ha) (hq b hb))

theorem SelLE.listSum (l : List (Poly α)) {k : ℕ} (h : ∀ p ∈ l, p.SelLE old k) : l.sum.SelLE old k := by
  induction l with
  | nil => simpa using (selLE_zero (old := old) (k := k))
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem SelLE.listProd (l : List (Poly α)) {k : ℕ} (h : ∀ p ∈ l, p.SelLE old k) :
    l.prod.SelLE old (l.length * k) := by
  induction l with
  | nil => simpa using (selLE_one (old := old) (k := 0))
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact (h a (List.mem_cons_self ..)).mul (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

end Poly

/-- The selector part of an admitted row `X m · p` is at most `deg m` plus the selector degree of `p`. -/
theorem row_selLE {m : Mono α} {p : Poly α} {k : ℕ} (hp : p.SelLE old k) : (X m * p).SelLE old (m.deg + k) :=
  (Poly.selLE_X (Finset.card_le_card Finset.sdiff_subset)).mul hp

/-! ## Lemma I.2_D -/

/-- For a level-one block (arguments over the old variables), `Σ_j r_{u,j} g_j` has selector degree `≤ 1`. -/
theorem Block.selSum_selLE (B : Block α) (hB : ∀ a ∈ B.args, a.VarsIn old) (u : ℕ) :
    (B.selSum u).SelLE old 1 := by
  unfold Block.selSum
  refine Poly.SelLE.listSum _ ?_
  intro q hq
  rw [List.mem_map] at hq
  obtain ⟨⟨r, g⟩, hrg, rfl⟩ := hq
  have hg : g ∈ B.args := (List.of_mem_zip hrg).2
  have h1 : (X ⟨{r}⟩ : Poly α).SelLE old 1 := Poly.selLE_X (by
    calc (({r} : Finset α) \ old).card ≤ ({r} : Finset α).card := Finset.card_le_card Finset.sdiff_subset
      _ = 1 := Finset.card_singleton r)
  exact h1.mul (Poly.SelLE.of_varsIn (hB g hg) 0)

/-- For a level-one block of accuracy `h`, the factor `Π_{u<h} (1 + Σ_j r_{u,j} g_j)` has selector degree `≤ h`. -/
theorem Block.factor_selLE (B : Block α) (hB : ∀ a ∈ B.args, a.VarsIn old) : B.factor.SelLE old B.h := by
  unfold Block.factor
  have := Poly.SelLE.listProd (old := old) ((List.range B.h).map fun u => 1 + B.selSum u) (k := 1) (by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨u, _, rfl⟩ := hp
    exact Poly.selLE_one.add (B.selSum_selLE old hB u))
  simpa using this

/-- Every companion of a level-one block of accuracy `h` has selector degree `≤ h`. -/
theorem Block.companion_selLE (B : Block α) (hB : ∀ a ∈ B.args, a.VarsIn old) {g : Gen α}
    (hg : g ∈ B.companions) : g.poly.SelLE old B.h := by
  simp only [Block.companions, List.mem_map] at hg
  obtain ⟨a, ha, rfl⟩ := hg
  simpa using (Poly.SelLE.of_varsIn (hB a ha) 0).mul (B.factor_selLE old hB)

/-- **Lemma I.2, general shape (REVIEW.md Fix 1).**  For a level-one block `B` of accuracy `h` and a companion
`g` of `B`, every monomial `n` of an admitted row `X m · g` at budget `D` (`deg m + charge g ≤ D`) satisfies
`|n ∖ V_0| + charge g ≤ D + h`.  The bound is per companion: its charge is `deg g_i + h (q + 1)`. -/
theorem lemmaI2_general {B : Block α} (hB : ∀ a ∈ B.args, a.VarsIn old) {g : Gen α} (hg : g ∈ B.companions)
    {D : ℕ} {m : Mono α} (hd : m.deg + g.charge ≤ D) :
    ∀ n ∈ (X m * g.poly).coeff.support, (n.s \ old).card + g.charge ≤ D + B.h := by
  intro n hn
  have := row_selLE old (m := m) (B.companion_selLE old hB hg) n hn
  omega

/-- The shape of Lemma I.2_D: every block is level one (arguments over the old variables), of accuracy one, and
every argument has degree exactly one (REVIEW.md Fixes 1 and 2). -/
def Package.AffineL1 (E : Package α) : Prop :=
  ∀ B ∈ E.blocks, B.h = 1 ∧ ∀ a ∈ B.args, a.VarsIn old ∧ a.deg = 1

/-- Every monomial of every admitted companion row at budget `D` has a selector part of size `≤ k`. -/
def RowSelBound (D : ℕ) (E : Package α) (k : ℕ) : Prop :=
  ∀ g ∈ E.gens, ∀ m : Mono α, m.s ⊆ old ∪ E.sel → m.deg + g.charge ≤ D →
    ∀ n ∈ (X m * g.poly).coeff.support, (n.s \ old).card ≤ k

theorem foldr_max_eq_one : ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, x = 1) → l.foldr max 0 = 1
  | [], h, _ => (h rfl).elim
  | [x], _, h => by simp [h x (by simp)]
  | x :: y :: t, _, h => by
    rw [List.foldr_cons, foldr_max_eq_one (y :: t) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz)),
      h x (by simp)]
    rfl

/-- In the shape of Lemma I.2_D every companion has charge `3`. -/
theorem Block.charge_eq_three {B : Block α} (hB : B.h = 1 ∧ ∀ a ∈ B.args, a.VarsIn old ∧ a.deg = 1)
    {g : Gen α} (hg : g ∈ B.companions) : g.charge = 3 := by
  simp only [Block.companions, List.mem_map] at hg
  obtain ⟨a, ha, rfl⟩ := hg
  have hq : B.argDeg = 1 := by
    unfold Block.argDeg
    apply foldr_max_eq_one
    · exact List.ne_nil_of_mem (List.mem_map_of_mem (f := Poly.deg) ha)
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact (hB.2 b hb).2
  simp only [hB.1, hq, (hB.2 a ha).2]

/-- **Lemma I.2_D (THEOREM-D.md Section 3, with REVIEW.md Fixes 1-3), every budget `D`.**  For a package of
level-one, accuracy-one blocks whose arguments have degree exactly one, every monomial of every admitted companion
row at budget `D` has a selector part of size at most `D - 2`. -/
theorem lemmaI2_D {E : Package α} (hE : Package.AffineL1 old E) (D : ℕ) : RowSelBound old D E (D - 2) := by
  intro g hg m _ hd n hn
  simp only [Package.gens, List.mem_flatMap] at hg
  obtain ⟨B, hB, hgB⟩ := hg
  have h3 := Block.charge_eq_three old (hE B hB) hgB
  have := lemmaI2_general old (fun a ha => ((hE B hB).2 a ha).1) hgB hd n hn
  rw [h3, (hE B hB).1] at this
  omega

/-- A weaker bound is implied (so `|s| ≤ D - 1`, the bound named in the task as a candidate plant, is TRUE). -/
theorem RowSelBound.mono {D : ℕ} {E : Package α} {k l : ℕ} (h : RowSelBound old D E k) (hkl : k ≤ l) :
    RowSelBound old D E l :=
  fun g hg m hm hd n hn => (h g hg m hm hd n hn).trans hkl

theorem lemmaI2_D_minus_one {E : Package α} (hE : Package.AffineL1 old E) (D : ℕ) :
    RowSelBound old D E (D - 1) :=
  (lemmaI2_D old hE D).mono old (by omega)

/-- Lemma I.2_D at `D = 5`: `|s| ≤ 3` (the bound of induction-candidate-001), by instantiation. -/
theorem lemmaI2_D5 {E : Package α} (hE : Package.AffineL1 old E) : RowSelBound old 5 E 3 := lemmaI2_D old hE 5

/-- Lemma I.2_D at `D = 6`: `|s| ≤ 4`. -/
theorem lemmaI2_D6 {E : Package α} (hE : Package.AffineL1 old E) : RowSelBound old 6 E 4 := lemmaI2_D old hE 6

/-- Lemma I.2_D at `D = 7`: `|s| ≤ 5`. -/
theorem lemmaI2_D7 {E : Package α} (hE : Package.AffineL1 old E) : RowSelBound old 7 E 5 := lemmaI2_D old hE 7

/-- **Lemma I.2_D, truncation form.**  `φ_s := 0` for `|s| > D - 2` keeps a pseudo-completion. -/
theorem lemmaI2_D_truncate {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package α}
    (hE : Package.AffineL1 old E) {φ : Finset α → Poly α} (h : IsPseudoCompletion old ℓ₀ D F E φ) :
    IsPseudoCompletion old ℓ₀ D F E (fun s => if s.card ≤ D - 2 then φ s else 0) :=
  h.truncate old hℓ hF (D - 2) (fun g hg m hm hd => lemmaI2_D old hE D g hg m hm hd)

theorem lemmaI2_D_transfer {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package α}
    (hE : Package.AffineL1 old E) {φ φ' : Finset α → Poly α}
    (h1 : φ' ∅ = 1) (hv : ∀ s, (φ' s).VarsIn old) (hd : ∀ s, (φ' s).DegLE s.card)
    (hagree : ∀ s : Finset α, s.card ≤ D - 2 → φ s = φ' s) (h : IsPseudoCompletion old ℓ₀ D F E φ) :
    IsPseudoCompletion old ℓ₀ D F E φ' := by
  refine isPseudoCompletion_of_companions old hℓ hF h1 hv hd ?_
  intro g hg m hm hdeg
  rw [Poly.linearMap_ext_support (f := Psi old φ') (g := Psi old φ)
    (P := fun n => (n.s \ old).card ≤ D - 2) ?_ (lemmaI2_D old hE D g hg m hm hdeg)]
  · exact h.companion_row old hg hm hdeg
  · intro n hn
    rw [Psi_X, Psi_X, hagree _ hn]

/-- **Lemma I.2_D, "only `|s| ≤ D - 2` matters".**  Two admissible families that agree on every selector monomial
of size `≤ D - 2` are pseudo-completions together or not at all. -/
theorem lemmaI2_D_iff {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D : ℕ} {F : List (Gen α)}
    (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old) {E : Package α}
    (hE : Package.AffineL1 old E) {φ φ' : Finset α → Poly α}
    (h1 : φ ∅ = 1) (hv : ∀ s, (φ s).VarsIn old) (hd : ∀ s, (φ s).DegLE s.card)
    (h1' : φ' ∅ = 1) (hv' : ∀ s, (φ' s).VarsIn old) (hd' : ∀ s, (φ' s).DegLE s.card)
    (hagree : ∀ s : Finset α, s.card ≤ D - 2 → φ s = φ' s) :
    IsPseudoCompletion old ℓ₀ D F E φ ↔ IsPseudoCompletion old ℓ₀ D F E φ' :=
  ⟨lemmaI2_D_transfer old hℓ hF hE h1' hv' hd' hagree,
   lemmaI2_D_transfer old hℓ hF hE h1 hv hd (fun s hs => (hagree s hs).symm)⟩

end ENS

end
