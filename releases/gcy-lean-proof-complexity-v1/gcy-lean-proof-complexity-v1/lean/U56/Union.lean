import U56.Shift

/-!
# Theorem 3 of prove-r56-u56-syzygy-lane-008: `R_{5→6}` and `U_{5→6}` for one accuracy-1 block `E₁`

24 October 2026.

Written source: `prove-r56-u56-syzygy-lane-008\FINDING.md` §2 Theorem 3, accepted in
`replay-prove-r56-u56-syzygy-lane-008\REVIEW.md` (rows G5, G6; verdict item 1 for the scope).

`E₁ = ⟨[B]⟩` is ONE block in the scope `OneBlockScope old B ts` (accuracy 1, level 1, `m ≤ 3` arguments of degree
exactly 1).  `E₂` is any package whose companions use only old variables and `E₂`'s own selectors
(`E₂.GensIn old`, true for every complete leveled package), with selectors disjoint from `ts`.

The proof is the written one: Theorem 2 over the relative base `G₂ = F ++ E₂.gens` in the Boolean ring over
`old ∪ E₂.sel` (prove-u-001 §1).  In the model `R_d(G₂) = W^2_d` holds by definition, and
`W_5(G₂, E₁) = W^∪_5` is list and finset bookkeeping (`Wext_union_eq`).
-/

open Finset

noncomputable section

namespace ENS

namespace U56

variable {α : Type*} [DecidableEq α]

theorem W_congr {D : ℕ} {G G' : List (Gen α)} {U U' : Finset α} (hG : ∀ f, f ∈ G ↔ f ∈ G') (hU : U = U') :
    W D G U = W D G' U' := by
  subst hU
  exact le_antisymm (W_mono_G D (fun f hf => (hG f).1 hf) U) (W_mono_G D (fun f hf => (hG f).2 hf) U)

theorem sel_single {B : Block α} {ts : List α} (hsel : B.sel = [ts]) :
    (⟨[B]⟩ : Package α).sel = ts.toFinset := by
  simp [Package.sel, hsel]

/-- `W_5(G₂, E₁) = W^∪_5`: the relative base absorbs `E₂` (prove-u-001 §1). -/
theorem Wext_union_eq (old : Finset α) (D : ℕ) (F : List (Gen α)) (E₁ E₂ : Package α) :
    Wext (old ∪ E₂.sel) D (F ++ E₂.gens) E₁ = Wext old D F (E₁.union E₂) := by
  simp only [Wext, Package.gens_union, Package.sel_union]
  refine W_congr (fun f => ?_) ?_
  · simp only [List.mem_append]; tauto
  · ext v; simp only [Finset.mem_union]; tauto

/-- The union is symmetric. -/
theorem Wext_union_comm (old : Finset α) (D : ℕ) (F : List (Gen α)) (E₁ E₂ : Package α) :
    Wext old D F (E₁.union E₂) = Wext old D F (E₂.union E₁) := by
  simp only [Wext, Package.gens_union, Package.sel_union]
  refine W_congr (fun f => ?_) ?_
  · simp only [List.mem_append]; tauto
  · ext v; simp only [Finset.mem_union]; tauto

/-- The scope, read over the larger variable set `old ∪ R` (`R` disjoint from the selectors). -/
theorem OneBlockScope.widen {old R : Finset α} {B : Block α} {ts : List α} (hB : OneBlockScope old B ts)
    (hdisj : ∀ t ∈ ts, t ∉ R) : OneBlockScope (old ∪ R) B ts where
  accuracy_one := hB.accuracy_one
  complete := hB.complete
  arity_le_three := hB.arity_le_three
  sel_nodup := hB.sel_nodup
  sel_fresh := fun t ht h => (Finset.mem_union.1 h).elim (hB.sel_fresh t ht) (hdisj t ht)
  level_one := fun g hg => (hB.level_one g hg).mono Finset.subset_union_left
  degree_exactly_one := hB.degree_exactly_one

/-- **Theorem 3 (1), `R_{5→6}`.**  `E₁ = ⟨[B]⟩` one block in scope, `E₂` arbitrary with selectors disjoint from
`B`'s:  `W^∪_5 ∩ A[R] ⊆ W^2_6`  (`R = E₂.sel`). -/
theorem theorem3_relative {old : Finset α} {F : List (Gen α)} {B : Block α} {ts : List α} {E₂ : Package α}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hE₂ : E₂.GensIn old) (hB : OneBlockScope old B ts)
    (hdisj : ∀ t ∈ ts, t ∉ E₂.sel) :
    Wext old 5 F ((⟨[B]⟩ : Package α).union E₂) ⊓ A (old ∪ E₂.sel) ≤ Wext old 6 F E₂ := by
  have hG : ∀ f ∈ F ++ E₂.gens, f.poly.VarsIn (old ∪ E₂.sel) := by
    intro f hf
    rcases List.mem_append.1 hf with h | h
    · exact (hF f h).mono Finset.subset_union_left
    · exact hE₂ f h
  have h2 := theorem2 hG (hB.widen hdisj)
  rw [C, Wext_union_eq] at h2
  exact h2

/-- **Theorem 3 (2), `U_{5→6}`, `C²₆` form.**  `W^∪_5 ∩ A ⊆ C²₆ ⊆ C¹₆ + C²₆`. -/
theorem theorem3_union {old : Finset α} {F : List (Gen α)} {B : Block α} {ts : List α} {E₂ : Package α}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hE₂ : E₂.GensIn old) (hB : OneBlockScope old B ts)
    (hdisj : ∀ t ∈ ts, t ∉ E₂.sel) :
    C old 5 F ((⟨[B]⟩ : Package α).union E₂) ≤ C old 6 F E₂ ∧
      C old 6 F E₂ ≤ C old 6 F ⟨[B]⟩ ⊔ C old 6 F E₂ := by
  refine ⟨fun p hp => ?_, le_sup_right⟩
  obtain ⟨hW, hA⟩ := Submodule.mem_inf.1 hp
  have hA' : p ∈ A (old ∪ E₂.sel) := ((mem_A old).1 hA).mono Finset.subset_union_left
  exact Submodule.mem_inf.2
    ⟨theorem3_relative hF hE₂ hB hdisj (Submodule.mem_inf.2 ⟨hW, hA'⟩), hA⟩

/-- A single block with arguments over `old` is a package whose companions use old variables and its own
selectors. -/
theorem gensIn_single {old : Finset α} {B : Block α} {ts : List α} (hB : OneBlockScope old B ts) :
    (⟨[B]⟩ : Package α).GensIn old := by
  refine Package.gensIn_of_argsIn _ fun B' hB' g hg => ?_
  simp only [List.mem_singleton] at hB'
  subst hB'
  exact (hB.level_one g hg).mono Finset.subset_union_left

/-- **Theorem 3 (2), both packages single blocks in scope.**  `W^∪_5 ∩ A ⊆ C¹₆ ∩ C²₆`. -/
theorem theorem3_union_both {old : Finset α} {F : List (Gen α)} {B₁ B₂ : Block α} {ts₁ ts₂ : List α}
    (hF : ∀ f ∈ F, f.poly.VarsIn old) (hB₁ : OneBlockScope old B₁ ts₁) (hB₂ : OneBlockScope old B₂ ts₂)
    (hdisj : ∀ t ∈ ts₁, t ∉ ts₂) :
    C old 5 F ((⟨[B₁]⟩ : Package α).union ⟨[B₂]⟩) ≤ C old 6 F ⟨[B₁]⟩ ⊓ C old 6 F ⟨[B₂]⟩ := by
  have h₂ := (theorem3_union hF (gensIn_single hB₂) hB₁
    (by rw [sel_single hB₂.accuracy_one]; intro t ht h; exact hdisj t ht (List.mem_toFinset.1 h))).1
  have h₁ := (theorem3_union hF (gensIn_single hB₁) hB₂
    (by rw [sel_single hB₁.accuracy_one]; intro t ht h; exact hdisj t (List.mem_toFinset.1 h) ht)).1
  have hcomm : C old 5 F ((⟨[B₁]⟩ : Package α).union ⟨[B₂]⟩) = C old 5 F ((⟨[B₂]⟩ : Package α).union ⟨[B₁]⟩) := by
    rw [C, C, Wext_union_comm]
  exact le_inf (hcomm.le.trans h₁) h₂

end U56

end ENS

end
