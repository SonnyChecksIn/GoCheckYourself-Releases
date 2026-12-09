import TheoremG.Subst

/-!
# Theorem G (the Completion Floor) and the Mixed Substitution Lemma (G3)

24 October 2026. Provisional names (provisional label): **Completion Floor**
(Theorem G), **Mixed Substitution** (Lemma G3).  Source: `outputs\2026-10-23-pvnp-rung2-001\THEOREM-G.md`,
Sections 1 and 3.

* `IsCompletion old e E σ` : `σ` is an `e`-completion of the package `E`: each selector `r` of `E` goes to a
  polynomial `σ r` over the original variables of degree `≤ e`, and every companion of `E` becomes `0` after
  substituting `σ r` for every selector `r` (in the reduced ring this is "vanishes at every point of the cube",
  see `Cube.lean`).
* `completionFloor` (**Theorem G**) : `C_D(F, E) ⊆ R_{D*}(F)` with `D* = D + (e - 1)(D - c_F)`.
* `mixedSubstitution` (**Lemma G3**) : `C_D(F, E_c ∪ E_p) ⊆ C_{D*}(F, E_p)` with `D* = D + (e - 1)(D - c_*)`.
* `completionFloor_refutation`, `completionFloor_degree` (**Corollary G1**) : an extended refutation of degree
  `D` with an `e`-completable package gives a Nullstellensatz refutation of degree `D*`, hence
  `D ≥ ⌈(d - 1)/e⌉ + 1` for every lower bound `d` on the Nullstellensatz degree.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-- `σ` is an `e`-completion of `E` over the original variables `old` (THEOREM-G.md Section 0, reduced form). -/
structure IsCompletion (old : Finset α) (e : ℕ) (E : Package α) (σ : α → Poly α) : Prop where
  vars : ∀ r ∈ E.sel, (σ r).VarsIn old
  deg : ∀ r ∈ E.sel, (σ r).DegLE e
  kills : ∀ g ∈ E.gens, subst (selSubst E.sel σ) g.poly = 0

/-- The variable hypothesis of the transport lemma for `σ̃ = selSubst S σ`. -/
theorem selSubst_hτ {S U' : Finset α} {σ : α → Poly α} {e : ℕ} {U : Finset α}
    (hσv : ∀ r ∈ S, (σ r).VarsIn U') (hσd : ∀ r ∈ S, (σ r).DegLE e) (hU : ∀ v ∈ U, v ∉ S → v ∈ U') :
    ∀ v ∈ U, (selSubst S σ v).VarsIn U' ∧ (selSubst S σ v).DegLE (if v ∈ S then e else 1) := by
  intro v hv
  by_cases hvS : v ∈ S
  · rw [selSubst_of_mem hvS, if_pos hvS]; exact ⟨hσv v hvS, hσd v hvS⟩
  · rw [selSubst_of_not_mem hvS, if_neg hvS]; exact ⟨Poly.varsIn_Xv (hU v hv hvS), Poly.degLE_Xv v⟩

/-- **Lemma G3 (Mixed Substitution).**  `E_c` and `E_p` have disjoint fresh selectors, the generators of `E_p`
use only original variables and selectors of `E_p`, and `σ` is an `e`-completion of `E_c`.  If every nonzero
base generator and every nonzero companion of `E_p` has charge `≥ c`, then
`C_D(F, E_c ∪ E_p) ⊆ C_{D*}(F, E_p)` with `D* = D + (e - 1)(D - c)`. -/
theorem mixedSubstitution {old : Finset α} {D e c : ℕ} {F : List (Gen α)} {Ec Ep : Package α}
    {σ : α → Poly α} (hF : ∀ f ∈ F, f.poly.VarsIn old) (hEp : Ep.GensIn old)
    (hcF : ∀ f ∈ F, f.poly ≠ 0 → c ≤ f.charge) (hcEp : ∀ g ∈ Ep.gens, g.poly ≠ 0 → c ≤ g.charge)
    (hdo : Disjoint old Ec.sel) (hdp : Disjoint Ec.sel Ep.sel) (hσ : IsCompletion old e Ec σ) :
    C old D F (Ec.union Ep) ≤ C old (D + (e - 1) * (D - c)) F Ep := by
  intro p hp
  obtain ⟨hpW, hpA⟩ := hp
  have hfix : ∀ v ∈ old ∪ Ep.sel, selSubst Ec.sel σ v = Xv v := by
    intro v hv
    refine selSubst_of_not_mem fun hvc => ?_
    rcases Finset.mem_union.1 hv with h | h
    · exact Finset.disjoint_left.1 hdo h hvc
    · exact Finset.disjoint_left.1 hdp hvc h
  have hpfix : subst (selSubst Ec.sel σ) p = p := subst_eq_self (U := old)
    (fun v hv => hfix v (Finset.mem_union_left _ hv)) hpA
  have key := subst_W_le (τ := selSubst Ec.sel σ) (U := old ∪ (Ec.union Ep).sel) (U' := old ∪ Ep.sel)
    (S := Ec.sel) (e := e) (c := c) (G := F ++ (Ec.union Ep).gens) (G' := F ++ Ep.gens)
    (selSubst_hτ (fun r hr => (hσ.vars r hr).mono Finset.subset_union_left) hσ.deg (by
      intro v hv hvS
      simp only [Package.sel_union, Finset.mem_union] at hv
      rcases hv with h | h | h
      · exact Finset.mem_union_left _ h
      · exact absurd h hvS
      · exact Finset.mem_union_right _ h))
    (by
      intro f hf
      simp only [Package.gens_union, List.mem_append] at hf
      rcases hf with hf | hf | hf
      · by_cases h0 : f.poly = 0
        · left; rw [h0, map_zero]
        · right
          refine ⟨hcF f hf h0, f, List.mem_append_left _ hf, ?_, le_rfl⟩
          exact subst_eq_self (U := old ∪ Ep.sel) hfix ((hF f hf).mono Finset.subset_union_left)
      · left; exact hσ.kills f hf
      · by_cases h0 : f.poly = 0
        · left; rw [h0, map_zero]
        · right
          refine ⟨hcEp f hf h0, f, List.mem_append_right _ hf, ?_, le_rfl⟩
          exact subst_eq_self hfix (hEp f hf))
    hpW
  rw [hpfix] at key
  exact ⟨key, hpA⟩

/-- **Theorem G (Completion Floor).**  `F` a base (generators over the original variables), every nonzero
generator of `F` of charge `≥ c_F`, `E` a package with fresh selectors and an `e`-completion `σ`.  Then
`C_D(F, E) ⊆ R_{D*}(F)` with `D* = D + (e - 1)(D - c_F)` (truncated subtraction: `max(D - c_F, 0)`). -/
theorem completionFloor {old : Finset α} {D e cF : ℕ} {F : List (Gen α)} {E : Package α}
    {σ : α → Poly α} (hF : ∀ f ∈ F, f.poly.VarsIn old) (hcF : ∀ f ∈ F, f.poly ≠ 0 → cF ≤ f.charge)
    (hdo : Disjoint old E.sel) (hσ : IsCompletion old e E σ) :
    C old D F E ≤ R old (D + (e - 1) * (D - cF)) F := by
  intro p hp
  have hu : E.union Package.empty = E := by simp [Package.union, Package.empty]
  have h := mixedSubstitution (Ep := Package.empty) (c := cF) hF
    (by intro g hg; simp at hg) hcF (by intro g hg; simp at hg) hdo (by simp) hσ (hu ▸ hp)
  have h1 := h.1
  rw [← R_eq_Wext_empty] at h1
  exact h1

/-- With no nonzero generator of charge `0`, there is no Nullstellensatz refutation of degree `0`. -/
theorem one_not_mem_R_zero {old : Finset α} {F : List (Gen α)} (hcF : ∀ f ∈ F, f.poly ≠ 0 → 1 ≤ f.charge) :
    (1 : Poly α) ∉ R old 0 F := by
  intro h
  have hle : R old 0 F ≤ ⊥ := by
    rw [R, W, Submodule.span_le]
    rintro q ⟨f, hf, m, _, hd, rfl⟩
    by_cases h0 : f.poly = 0
    · simp [h0]
    · have := hcF f hf h0; omega
  have := hle h
  rw [Submodule.mem_bot] at this
  exact one_ne_zero this

/-- **Corollary G1, part one.**  An extended refutation of degree `D` with an `e`-completable package gives a
Nullstellensatz refutation of degree `D*`. -/
theorem completionFloor_refutation {old : Finset α} {D e cF : ℕ} {F : List (Gen α)} {E : Package α}
    {σ : α → Poly α} (hF : ∀ f ∈ F, f.poly.VarsIn old) (hcF : ∀ f ∈ F, f.poly ≠ 0 → cF ≤ f.charge)
    (hdo : Disjoint old E.sel) (hσ : IsCompletion old e E σ) (h : HasExtRefutation old D F E) :
    (1 : Poly α) ∈ R old (D + (e - 1) * (D - cF)) F :=
  completionFloor hF hcF hdo hσ h

/-- **Corollary G1 (the `e`-floor).**  Let `d` be a lower bound for the Nullstellensatz degree of `F`
(`1 ∈ R_{D'}(F) → d ≤ D'`), `c_F ≥ 1`, `e ≥ 1`.  Then every extended refutation of degree `D` with an
`e`-completable package has `D ≥ ⌈(d - 1)/e⌉ + 1`, written `(d - 1 + (e - 1)) / e + 1 ≤ D`. -/
theorem completionFloor_degree {old : Finset α} {D e cF d : ℕ} {F : List (Gen α)} {E : Package α}
    {σ : α → Poly α} (hF : ∀ f ∈ F, f.poly.VarsIn old) (hcF : ∀ f ∈ F, f.poly ≠ 0 → cF ≤ f.charge)
    (hc1 : 1 ≤ cF) (he : 1 ≤ e) (hNS : ∀ D', (1 : Poly α) ∈ R old D' F → d ≤ D')
    (hdo : Disjoint old E.sel) (hσ : IsCompletion old e E σ) (h : HasExtRefutation old D F E) :
    (d - 1 + (e - 1)) / e + 1 ≤ D := by
  have h1 := completionFloor_refutation hF hcF hdo hσ h
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    exact absurd (by simpa using h1) (one_not_mem_R_zero fun f hf h0 => le_trans hc1 (hcF f hf h0))
  have hd := hNS _ h1
  have hm1 : (e - 1) * (D - cF) ≤ (e - 1) * (D - 1) := Nat.mul_le_mul_left _ (by omega)
  have hm2 : e * (D - 1) = (D - 1) + (e - 1) * (D - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hle : d - 1 ≤ e * (D - 1) := by
    generalize (e - 1) * (D - cF) = a at hd hm1
    generalize (e - 1) * (D - 1) = b at hm1 hm2
    omega
  have : (d - 1 + (e - 1)) / e ≤ D - 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    rw [Nat.mul_comm] at hle
    generalize (D - 1) * e = a at hle ⊢
    omega
  omega

/-- **Corollary G1, conditional form.**  If, in addition, the Degree-Five Floor (Theorem A of the degree-five
draft; not proved in this file; its status in the book is given in chapter 3) is supplied as the hypothesis `hA`, the floor is
`max (min d 5) (⌈(d - 1)/e⌉ + 1)`.  The hypothesis is carried explicitly; nothing here proves it. -/
theorem completionFloor_degree_conditional {old : Finset α} {D e cF d : ℕ} {F : List (Gen α)}
    {E : Package α} {σ : α → Poly α} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hcF : ∀ f ∈ F, f.poly ≠ 0 → cF ≤ f.charge) (hc1 : 1 ≤ cF) (he : 1 ≤ e)
    (hNS : ∀ D', (1 : Poly α) ∈ R old D' F → d ≤ D')
    (hA : HasExtRefutation old D F E → min d 5 ≤ D)
    (hdo : Disjoint old E.sel) (hσ : IsCompletion old e E σ) (h : HasExtRefutation old D F E) :
    max (min d 5) ((d - 1 + (e - 1)) / e + 1) ≤ D :=
  max_le (hA h) (completionFloor_degree hF hcF hc1 he hNS hdo hσ h)

end ENS

end
