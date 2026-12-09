import TheoremI.Decode

/-!
# Soundness of the certificate checkers

23 October 2026.

* `ENS.decPackage_gens`      : the decoded package's companions are the decoded encoded companions (the two
  constructions of `E_i = g_i Π_u (1 + Σ_j r_{u,j} g_j)` with charge `deg g_i + h (q+1)` agree).
* `ENS.checkPseudo_sound`    : a positive verdict gives a base design `ℓ₀` and a pseudo-completion `φ` of `E`
  in the abstract model, i.e. the hypotheses of Theorem I for that package.
* `ENS.checkRefusal_sound`   : a positive verdict gives `¬ Passes`: no pseudo-completion of `E` for `ℓ₀` exists.
-/

open Finset
open scoped Pointwise

namespace ENS

/-! ## Small list lemmas -/

theorem find?_congr {α : Type*} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a (List.mem_cons_self ..)
    have ih := find?_congr p q l fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases hq : q a
    · rw [List.find?_cons_of_neg (by rw [ha, hq]; decide), List.find?_cons_of_neg (by rw [hq]; decide), ih]
    · rw [List.find?_cons_of_pos (by rw [ha, hq]), List.find?_cons_of_pos hq]

theorem sum_map_ite_filter {M : Type*} [AddCommMonoid M] (q : ℕ → Bool) (f : ℕ → M) :
    ∀ l : List ℕ, (l.map fun t => if q t = true then f t else 0).sum = ((l.filter q).map f).sum
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_ite_filter q f l]
    cases hq : q a
    · simp [List.filter_cons, hq]
    · simp [List.filter_cons, hq]

theorem decPoly_flatMap {α : Type*} (n : ℕ) (f : α → List ℕ) :
    ∀ l : List α, decPoly n (l.flatMap f) = (l.map fun a => decPoly n (f a)).sum
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, decPoly_append, decPoly_flatMap n f l, List.map_cons, List.sum_cons]

/-! ## Well-formedness, unpacked -/

theorem wfGen_sound {nold : ℕ} {g : EGen} (h : Enc.wfGen nold g = true) :
    g.poly.Nodup ∧ ∀ c ∈ g.poly, c < 2 ^ nold := by
  simp only [Enc.wfGen, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨nodupB_sound _ h.1, h.2⟩

theorem wfBlock_sound {n nold : ℕ} {B : EBlock} (h : Enc.wfBlock n nold B = true) :
    (∀ g ∈ B.args, g.Nodup ∧ ∀ c ∈ g, c < 2 ^ nold) ∧ ∀ row ∈ B.sel, ∀ v ∈ row, nold ≤ v ∧ v < n := by
  simp only [Enc.wfBlock, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun g hg => ⟨nodupB_sound _ (h.1 g hg).1, (h.1 g hg).2⟩, h.2⟩

theorem wfPackage_sound {n nold : ℕ} {E : EPackage} (h : Enc.wfPackage n nold E = true) :
    ∀ B ∈ E.blocks, (∀ g ∈ B.args, g.Nodup ∧ ∀ c ∈ g, c < 2 ^ nold) ∧
      ∀ row ∈ B.sel, ∀ v ∈ row, nold ≤ v ∧ v < n := by
  simp only [Enc.wfPackage, List.all_eq_true] at h
  exact fun B hB => wfBlock_sound (h B hB)

theorem mem_eselectors {E : EPackage} {v : ℕ} :
    v ∈ Enc.eselectors E ↔ ∃ B ∈ E.blocks, ∃ row ∈ B.sel, v ∈ row := by
  simp [Enc.eselectors, List.mem_flatMap, List.mem_flatten]

theorem eselectors_bound {n nold : ℕ} {E : EPackage} (h : Enc.wfPackage n nold E = true) :
    ∀ v ∈ Enc.eselectors E, nold ≤ v ∧ v < n := by
  intro v hv
  obtain ⟨B, hB, row, hrow, hvr⟩ := mem_eselectors.1 hv
  exact (wfPackage_sound h B hB).2 row hrow v hvr

theorem wfPhi_sound {n nold : ℕ} {φ : List (ℕ × List ℕ)} (h : Enc.wfPhi n nold φ = true) :
    (φ.map Prod.fst).Nodup ∧ ∀ e ∈ φ, e.1 ≠ 0 ∧ e.1 < 2 ^ n ∧
      ∀ μ ∈ e.2, μ < 2 ^ nold ∧ Enc.bitCount n μ ≤ Enc.bitCount n e.1 := by
  simp only [Enc.wfPhi, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ne_eq] at h
  exact ⟨nodupB_sound _ h.1, fun e he => ⟨(h.2 e he).1.1, (h.2 e he).1.2, (h.2 e he).2⟩⟩

theorem wfCommon_sound {n nold : ℕ} {F : List EGen} {E : EPackage} {supp : List ℕ}
    (h : Enc.wfCommon n nold F E supp = true) :
    nold ≤ n ∧ (∀ c ∈ supp, c < 2 ^ nold) ∧ (∀ g ∈ F, Enc.wfGen nold g = true) ∧ Enc.wfPackage n nold E = true := by
  simp only [Enc.wfCommon, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

/-! ## Decoding packages -/

section decodePackage

variable {n nold : ℕ} [NeZero n]

theorem decBlock_h (B : EBlock) : (decBlock n B).h = B.sel.length := by
  simp [decBlock, Block.h]

theorem decBlock_getD_sel (B : EBlock) (u : ℕ) :
    (decBlock n B).sel.getD u [] = (B.sel.getD u []).map (Fin.ofNat n) := by
  simp only [decBlock, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases B.sel[u]? <;> rfl

theorem mem_getD_sel {B : EBlock} {u r : ℕ} (hr : r ∈ B.sel.getD u []) : ∃ row ∈ B.sel, r ∈ row := by
  rw [List.getD_eq_getElem?_getD] at hr
  cases hu : B.sel[u]? with
  | none => rw [hu] at hr; simp at hr
  | some row => rw [hu] at hr; exact ⟨row, List.mem_of_getElem? hu, hr⟩

theorem decBlock_selSum (B : EBlock) (hsel : ∀ row ∈ B.sel, ∀ v ∈ row, v < n) (u : ℕ) :
    (decBlock n B).selSum u = decPoly n (Enc.eselSum B u) := by
  rw [Block.selSum, Enc.eselSum, decPoly_flatten, decBlock_getD_sel]
  simp only [decBlock, List.zip_map, List.map_map]
  apply congrArg
  apply List.map_congr_left
  rintro ⟨r, g⟩ hrg
  obtain ⟨row, hrow, hr⟩ := mem_getD_sel (List.of_mem_zip hrg).1
  have hrn : r < n := hsel row hrow r hr
  simp only [Function.comp, Prod.map]
  rw [decPoly_pmul, decPoly_var hrn]

theorem decBlock_factor (B : EBlock) (hsel : ∀ row ∈ B.sel, ∀ v ∈ row, v < n) :
    (decBlock n B).factor = decPoly n (Enc.efactor B) := by
  rw [Block.factor, Enc.efactor, decPoly_plistProd, decBlock_h, List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro u _
  simp only [Function.comp]
  rw [decPoly_append, decPoly_single_zero, decBlock_selSum B hsel u]

theorem decBlock_argDeg (B : EBlock) (hargs : ∀ g ∈ B.args, g.Nodup ∧ ∀ c ∈ g, c < 2 ^ n) :
    (decBlock n B).argDeg = Enc.eargDeg n B := by
  simp only [Block.argDeg, Enc.eargDeg, decBlock, List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro g hg
  exact deg_decPoly g (hargs g hg).1 (hargs g hg).2

@[simp] theorem decBlock_args (B : EBlock) : (decBlock n B).args = B.args.map (decPoly n) := rfl
@[simp] theorem decBlock_sel (B : EBlock) : (decBlock n B).sel = B.sel.map (List.map (Fin.ofNat n)) := rfl
@[simp] theorem decPackage_blocks (E : EPackage) : (decPackage n E).blocks = E.blocks.map (decBlock n) := rfl

theorem decBlock_companions (B : EBlock) (hargs : ∀ g ∈ B.args, g.Nodup ∧ ∀ c ∈ g, c < 2 ^ n)
    (hsel : ∀ row ∈ B.sel, ∀ v ∈ row, v < n) :
    (decBlock n B).companions = (Enc.ecompanions n B).map (decGen n) := by
  rw [Block.companions, decBlock_factor B hsel, decBlock_argDeg B hargs, decBlock_h, decBlock_args,
    Enc.ecompanions, List.map_map, List.map_map]
  apply List.map_congr_left
  intro g hg
  simp only [Function.comp, decGen]
  rw [decPoly_pmul, deg_decPoly g (hargs g hg).1 (hargs g hg).2]

/-- The two constructions of the companions agree. -/
theorem decPackage_gens {E : EPackage} (hnn : nold ≤ n) (hwf : Enc.wfPackage n nold E = true) :
    (decPackage n E).gens = (Enc.egens n E).map (decGen n) := by
  simp only [Package.gens, decPackage, Enc.egens, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro B hB
  obtain ⟨h1, h2⟩ := wfPackage_sound hwf B hB
  exact decBlock_companions B
    (fun g hg => ⟨(h1 g hg).1, fun c hc => lt_of_lt_of_le ((h1 g hg).2 c hc) (two_pow_le_two_pow hnn)⟩)
    (fun row hrow v hv => (h2 row hrow v hv).2)

theorem decPackage_union (E₁ E₂ : EPackage) :
    decPackage n ⟨E₁.blocks ++ E₂.blocks⟩ = (decPackage n E₁).union (decPackage n E₂) := by
  simp [decPackage, Package.union]

theorem mem_sel_decPackage (E : EPackage) (i : Fin n) :
    i ∈ (decPackage n E).sel ↔ ∃ v ∈ Enc.eselectors E, Fin.ofNat n v = i := by
  simp only [Package.sel, List.mem_toFinset, List.mem_flatMap, decPackage_blocks, List.mem_map, mem_eselectors]
  constructor
  · rintro ⟨B', ⟨B, hB, rfl⟩, hi⟩
    rw [decBlock_sel, List.mem_flatten] at hi
    obtain ⟨l, hl, hil⟩ := hi
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hil
    exact ⟨v, ⟨B, hB, row, hrow, hv⟩, rfl⟩
  · rintro ⟨v, ⟨B, hB, row, hrow, hv⟩, rfl⟩
    refine ⟨decBlock n B, ⟨B, hB, rfl⟩, ?_⟩
    rw [decBlock_sel, List.mem_flatten]
    exact ⟨row.map (Fin.ofNat n), List.mem_map.2 ⟨row, hrow, rfl⟩, List.mem_map.2 ⟨v, hv, rfl⟩⟩

theorem val_mem_eselectors_of_mem_sel {E : EPackage} (hwf : Enc.wfPackage n nold E = true) {i : Fin n}
    (hi : i ∈ (decPackage n E).sel) : i.val ∈ Enc.eselectors E := by
  obtain ⟨v, hv, rfl⟩ := (mem_sel_decPackage E i).1 hi
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (eselectors_bound hwf v hv).2]
  exact hv

theorem mem_sel_of_mem_eselectors {E : EPackage} (hwf : Enc.wfPackage n nold E = true) {v : ℕ}
    (hv : v ∈ Enc.eselectors E) (hvn : v < n) : (⟨v, hvn⟩ : Fin n) ∈ (decPackage n E).sel := by
  rw [mem_sel_decPackage]
  exact ⟨v, hv, Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hvn])⟩

theorem disjoint_old_sel {E : EPackage} (hwf : Enc.wfPackage n nold E = true) :
    Disjoint (oldSet n nold) (decPackage n E).sel := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  have h1 : i.val < nold := by simpa [oldSet] using hi
  have h2 := (eselectors_bound hwf _ (val_mem_eselectors_of_mem_sel hwf hi')).1
  omega

theorem decPackage_gensIn {E : EPackage} (hwf : Enc.wfPackage n nold E = true) :
    (decPackage n E).GensIn (oldSet n nold) := by
  apply Package.gensIn_of_argsIn
  intro B' hB' g hg
  rw [decPackage_blocks] at hB'
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
  rw [decBlock_args] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  exact (varsIn_decPoly ((wfPackage_sound hwf B hB).1 g₀ hg₀).2).mono Finset.subset_union_left

theorem disjointSel_sound {E₁ E₂ : EPackage} (hwf₁ : Enc.wfPackage n nold E₁ = true)
    (hwf₂ : Enc.wfPackage n nold E₂ = true) (h : Enc.disjointSel E₁ E₂ = true) :
    Disjoint (decPackage n E₁).sel (decPackage n E₂).sel := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have h1 := val_mem_eselectors_of_mem_sel hwf₁ hi₁
  have h2 := val_mem_eselectors_of_mem_sel hwf₂ hi₂
  simp only [Enc.disjointSel, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  have := h _ h1
  rw [← Bool.not_eq_true, List.contains_iff_mem] at this
  exact this h2

/-- The multiplier of a row over `old ∪ sel E` has its bits in `range nold ++ eselectors E`. -/
theorem bits_subset_U {E : EPackage} (hwf : Enc.wfPackage n nold E = true) {c : ℕ} (hc : c < 2 ^ n)
    (hm : (decMono n c).s ⊆ oldSet n nold ∪ (decPackage n E).sel) :
    ∀ i, c.testBit i = true → i ∈ List.range nold ++ Enc.eselectors E := by
  intro i hi
  have hin : i < n := lt_of_testBit hc hi
  have : (⟨i, hin⟩ : Fin n) ∈ (decMono n c).s := (mem_decMono c ⟨i, hin⟩).2 hi
  rcases Finset.mem_union.1 (hm this) with h | h
  · exact List.mem_append_left _ (List.mem_range.2 (by simpa [oldSet] using h))
  · exact List.mem_append_right _ (val_mem_eselectors_of_mem_sel hwf h)

theorem subset_of_bits_subset_U {E : EPackage} (hwf : Enc.wfPackage n nold E = true) {c : ℕ} (hc : c < 2 ^ n)
    (hb : ∀ i, c.testBit i = true → i ∈ List.range nold ++ Enc.eselectors E) :
    (decMono n c).s ⊆ oldSet n nold ∪ (decPackage n E).sel := by
  intro i hi
  rw [mem_decMono] at hi
  rcases List.mem_append.1 (hb i.val hi) with h | h
  · exact Finset.mem_union_left _ (by simpa [oldSet] using List.mem_range.1 h)
  · exact Finset.mem_union_right _ (mem_sel_of_mem_eselectors hwf h i.2)

theorem bits_subset_old {c : ℕ} (hc : c < 2 ^ n) (hm : (decMono n c).s ⊆ oldSet n nold) :
    ∀ i, c.testBit i = true → i ∈ List.range nold := by
  intro i hi
  have hin : i < n := lt_of_testBit hc hi
  have : (⟨i, hin⟩ : Fin n) ∈ (decMono n c).s := (mem_decMono c ⟨i, hin⟩).2 hi
  exact List.mem_range.2 (by simpa [oldSet] using hm this)

/-! ### Code bounds for the encoded companions -/

theorem pmul_codes_lt {a b : List ℕ} (ha : ∀ c ∈ a, c < 2 ^ n) (hb : ∀ c ∈ b, c < 2 ^ n) :
    ∀ c ∈ Enc.pmul a b, c < 2 ^ n := by
  intro c hc
  simp only [Enc.pmul, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨x, hx, y, hy, rfl⟩ := hc
  exact Nat.or_lt_two_pow (ha x hx) (hb y hy)

theorem plistProd_codes_lt : ∀ ls : List (List ℕ), (∀ l ∈ ls, ∀ c ∈ l, c < 2 ^ n) →
    ∀ c ∈ Enc.plistProd ls, c < 2 ^ n
  | [], _ => by
    intro c hc
    simp only [Enc.plistProd, List.mem_singleton] at hc
    subst hc; exact Nat.two_pow_pos n
  | a :: ls, h => pmul_codes_lt (h a (List.mem_cons_self ..))
      (plistProd_codes_lt ls fun l hl => h l (List.mem_cons_of_mem _ hl))

theorem eselSum_codes_lt (hnn : nold ≤ n) {B : EBlock} (hargs : ∀ g ∈ B.args, ∀ c ∈ g, c < 2 ^ nold)
    (hsel : ∀ row ∈ B.sel, ∀ v ∈ row, v < n) (u : ℕ) : ∀ c ∈ Enc.eselSum B u, c < 2 ^ n := by
  intro c hc
  simp only [Enc.eselSum, List.mem_flatten, List.mem_map] at hc
  obtain ⟨l, ⟨⟨r, g⟩, hrg, rfl⟩, hcl⟩ := hc
  obtain ⟨row, hrow, hr⟩ := mem_getD_sel (List.of_mem_zip hrg).1
  have hg := (List.of_mem_zip hrg).2
  refine pmul_codes_lt ?_ (fun c hc => lt_of_lt_of_le (hargs g hg c hc) (two_pow_le_two_pow hnn)) c hcl
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  rw [Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_right (by norm_num) (hsel row hrow r hr)

theorem efactor_codes_lt (hnn : nold ≤ n) {B : EBlock} (hargs : ∀ g ∈ B.args, ∀ c ∈ g, c < 2 ^ nold)
    (hsel : ∀ row ∈ B.sel, ∀ v ∈ row, v < n) : ∀ c ∈ Enc.efactor B, c < 2 ^ n := by
  apply plistProd_codes_lt
  intro l hl
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hl
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · simp only [List.mem_singleton] at h; subst h; exact Nat.two_pow_pos n
  · exact eselSum_codes_lt hnn hargs hsel u c h

theorem egens_codes_lt {E : EPackage} (hnn : nold ≤ n) (hwf : Enc.wfPackage n nold E = true) :
    ∀ g ∈ Enc.egens n E, ∀ c ∈ g.poly, c < 2 ^ n := by
  intro g hg
  simp only [Enc.egens, List.mem_flatMap, Enc.ecompanions, List.mem_map] at hg
  obtain ⟨B, hB, a, ha, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := wfPackage_sound hwf B hB
  exact pmul_codes_lt (fun c hc => lt_of_lt_of_le ((h1 a ha).2 c hc) (two_pow_le_two_pow hnn))
    (efactor_codes_lt hnn (fun g hg => (h1 g hg).2) (fun row hrow v hv => (h2 row hrow v hv).2))

end decodePackage

/-! ## The family `decPhi` -/

section decPhi

variable {n nold : ℕ}

theorem decPhi_empty (φ : List (ℕ × List ℕ)) : decPhi n φ ∅ = 1 := by simp [decPhi]

theorem decPhi_varsIn {φ : List (ℕ × List ℕ)} (hwf : Enc.wfPhi n nold φ = true) (s : Finset (Fin n)) :
    (decPhi n φ s).VarsIn (oldSet n nold) := by
  unfold decPhi
  split_ifs
  · exact Poly.varsIn_one
  · cases hf : φ.find? (fun e => decide ((decMono n e.1).s = s)) with
    | none => exact Poly.varsIn_zero
    | some e =>
      have he := List.mem_of_find?_eq_some hf
      exact varsIn_decPoly fun μ hμ => ((wfPhi_sound hwf).2 e he).2.2 μ hμ |>.1

theorem decPhi_degLE {φ : List (ℕ × List ℕ)} (hwf : Enc.wfPhi n nold φ = true) (s : Finset (Fin n)) :
    (decPhi n φ s).DegLE s.card := by
  unfold decPhi
  split_ifs
  · exact Poly.degLE_one
  · cases hf : φ.find? (fun e => decide ((decMono n e.1).s = s)) with
    | none => exact Poly.degLE_zero
    | some e =>
      have he := List.mem_of_find?_eq_some hf
      have hs : (decMono n e.1).s = s := by simpa using List.find?_some hf
      rw [← hs, card_decMono]
      exact degLE_decPoly fun μ hμ => ((wfPhi_sound hwf).2 e he).2.2 μ hμ |>.2

theorem decMono_s_eq_empty_iff {c : ℕ} (hc : c < 2 ^ n) : (decMono n c).s = ∅ ↔ c = 0 := by
  constructor
  · intro h
    have : decMono n c = decMono n 0 := by rw [decMono_zero]; exact Mono.ext h
    exact decMono_eq_of_lt hc (Nat.two_pow_pos n) this
  · rintro rfl; rw [decMono_zero]

theorem decPhi_code {φ : List (ℕ × List ℕ)} (hwf : Enc.wfPhi n nold φ = true) {s : ℕ} (hs0 : s ≠ 0)
    (hs : s < 2 ^ n) : decPhi n φ (decMono n s).s = decPoly n (Enc.phiLookup φ s) := by
  have hne : (decMono n s).s ≠ ∅ := fun h => hs0 ((decMono_s_eq_empty_iff hs).1 h)
  unfold decPhi Enc.phiLookup
  rw [ite_eq_right hne]
  have : φ.find? (fun e => decide ((decMono n e.1).s = (decMono n s).s)) = φ.find? (fun e => e.1 == s) := by
    apply find?_congr
    intro e he
    have hlt := ((wfPhi_sound hwf).2 e he).2.1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro h; exact decMono_eq_of_lt hlt hs (Mono.ext h)
    · rintro rfl; rfl
  rw [this]
  cases φ.find? (fun e => e.1 == s) <;> rfl

end decPhi

/-! ## The monomial and row values -/

section values

variable {n nold : ℕ} {supp : List ℕ}

theorem decPoly_mul_X_code (l : List ℕ) (m0 : ℕ) :
    decPoly n l * X (decMono n m0) = decPoly n (l.map fun μ => μ ||| m0) := by
  have : (l.map fun μ => μ ||| m0) = l.map fun μ => m0 ||| μ := by
    apply List.map_congr_left; intro μ _; exact Nat.or_comm μ m0
  rw [this, decPoly_map_or, mul_comm]

/-- `ℓ₀ (decPoly l)` for codes below `2^n`, as a parity. -/
theorem decEll_decPoly (hsupp : ∀ c ∈ supp, c < 2 ^ n) {l : List ℕ} (hl : ∀ c ∈ l, c < 2 ^ n) :
    decEll n supp (decPoly n l) = boolZ (Enc.xorList (l.map fun c => Enc.ellMono (Enc.suppMask supp) c)) := by
  rw [boolZ_xorList, decPoly, map_list_sum]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact decEll_X_code hsupp (hl c hc)

/-- `ℓ_φ` on a monomial code, computed by the checker. -/
theorem ellPhiMono_eq {φ : List (ℕ × List ℕ)} (hwf : Enc.wfPhi n nold φ = true) (hnn : nold ≤ n)
    (hsupp : ∀ c ∈ supp, c < 2 ^ n) {t : ℕ} (ht : t < 2 ^ n) :
    boolZ (Enc.ellPhiMono nold (Enc.suppMask supp) φ t) =
      decEll n supp (Psi (oldSet n nold) (decPhi n φ) (X (decMono n t))) := by
  rw [Psi_X, ← decMono_selPart, ← decMono_oldPart, Mono.eta]
  simp only [Enc.ellPhiMono]
  by_cases hs : Enc.selPart nold t = 0
  · rw [ite_eq_left hs, hs, decMono_zero]
    simp only
    rw [decPhi_empty, one_mul, decEll_X_code hsupp (oldPart_lt ht)]
  · rw [ite_eq_right hs, decPhi_code hwf hs (selPart_lt ht), decPoly_mul_X_code, decEll_decPoly hsupp]
    · simp only [List.map_map]; rfl
    · intro c hc
      rw [List.mem_map] at hc
      obtain ⟨μ, hμ, rfl⟩ := hc
      refine Nat.or_lt_two_pow ?_ (oldPart_lt ht)
      -- `μ` is an entry of the table: below `2^nold ≤ 2^n`
      unfold Enc.phiLookup at hμ
      cases hf : φ.find? (fun e => e.1 == Enc.selPart nold t) with
      | none => rw [hf] at hμ; simp at hμ
      | some e =>
        rw [hf] at hμ
        have he := List.mem_of_find?_eq_some hf
        exact lt_of_lt_of_le (((wfPhi_sound hwf).2 e he).2.2 μ hμ).1 (two_pow_le_two_pow hnn)

/-- `ℓ_φ (X μ · p)` for a decoded `p`, computed by the checker. -/
theorem ellPhiRow_eq {φ : List (ℕ × List ℕ)} (hwf : Enc.wfPhi n nold φ = true) (hnn : nold ≤ n)
    (hsupp : ∀ c ∈ supp, c < 2 ^ n) {μ : ℕ} (hμ : μ < 2 ^ n) {l : List ℕ} (hl : ∀ c ∈ l, c < 2 ^ n) :
    boolZ (Enc.ellPhiRow nold (Enc.suppMask supp) φ μ l) =
      decEll n supp (Psi (oldSet n nold) (decPhi n φ) (X (decMono n μ) * decPoly n l)) := by
  rw [← decPoly_map_or, Enc.ellPhiRow, boolZ_xorList, decPoly, map_list_sum, map_list_sum]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp]
  exact ellPhiMono_eq hwf hnn hsupp (Nat.or_lt_two_pow hμ (hl c hc))

end values

/-! ## Soundness of `checkPseudo` -/

section pseudo

variable {n nold D : ℕ} [NeZero n] {F : List EGen} {E : EPackage} {supp : List ℕ} {φ : List (ℕ × List ℕ)}

theorem checkBaseDesign_sound (hnn : nold ≤ n) (hsupp : ∀ c ∈ supp, c < 2 ^ nold)
    (hF : ∀ g ∈ F, Enc.wfGen nold g = true) (h : Enc.checkBaseDesign nold D F (Enc.suppMask supp) = true) :
    IsBaseDesign (oldSet n nold) (decEll n supp) D (F.map (decGen n)) := by
  have hsupp' : ∀ c ∈ supp, c < 2 ^ n := fun c hc => lt_of_lt_of_le (hsupp c hc) (two_pow_le_two_pow hnn)
  simp only [Enc.checkBaseDesign, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨decEll_one supp h.1, ?_⟩
  intro p hp
  have : R (oldSet n nold) D (F.map (decGen n)) ≤ LinearMap.ker (decEll n supp) := by
    rw [R, W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    obtain ⟨c, hc, rfl⟩ := exists_code m
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hcode := h.2 g hg
    have hchg : g.charge ≤ D := by
      have := hd; simp only [decGen] at this; omega
    rw [ite_eq_left hchg, List.all_eq_true] at hcode
    have hmem : c ∈ Enc.submasks (List.range nold) (D - g.charge) := by
      refine mem_submasks _ _ c hc (bits_subset_old hc hm) ?_
      rw [← deg_decMono]; simp only [decGen] at hd; omega
    have hrow := hcode c hmem
    rw [decide_eq_true_eq] at hrow
    have hgl : ∀ c ∈ g.poly, c < 2 ^ n :=
      fun c hc => lt_of_lt_of_le ((wfGen_sound (hF g hg)).2 c hc) (two_pow_le_two_pow hnn)
    rw [decGen, decEll_X_mul_decPoly hsupp' hc hgl, hrow]
    rfl
  exact LinearMap.mem_ker.1 (this hp)

/-- **Soundness of the per-step certificate checker.** -/
theorem checkPseudo_sound (h : Enc.checkPseudo n nold D F E supp φ = true) :
    IsBaseDesign (oldSet n nold) (decEll n supp) D (F.map (decGen n)) ∧
    IsPseudoCompletion (oldSet n nold) (decEll n supp) D (F.map (decGen n)) (decPackage n E) (decPhi n φ) := by
  simp only [Enc.checkPseudo, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hcommon, hphi⟩, hbase⟩, hcomp⟩ := h
  obtain ⟨hnn, hsupp, hF, hwf⟩ := wfCommon_sound hcommon
  have hsupp' : ∀ c ∈ supp, c < 2 ^ n := fun c hc => lt_of_lt_of_le (hsupp c hc) (two_pow_le_two_pow hnn)
  have hℓ := checkBaseDesign_sound (n := n) hnn hsupp hF hbase
  refine ⟨hℓ, ?_⟩
  have hFv : ∀ f ∈ F.map (decGen n), f.poly.VarsIn (oldSet n nold) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact varsIn_decPoly (wfGen_sound (hF g hg)).2
  refine isPseudoCompletion_of_companions _ hℓ hFv (decPhi_empty φ) (decPhi_varsIn hphi) (decPhi_degLE hphi) ?_
  intro g' hg' m hm hd
  rw [decPackage_gens hnn hwf] at hg'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
  obtain ⟨c, hc, rfl⟩ := exists_code m
  simp only [Enc.checkCompanions, List.all_eq_true] at hcomp
  have hcode := hcomp g hg
  have hchg : g.charge ≤ D := by
    have := hd; simp only [decGen] at this; omega
  rw [ite_eq_left hchg, List.all_eq_true] at hcode
  have hmem : c ∈ Enc.submasks (List.range nold ++ Enc.eselectors E) (D - g.charge) := by
    refine mem_submasks _ _ c hc (bits_subset_U hwf hc hm) ?_
    rw [← deg_decMono]; simp only [decGen] at hd; omega
  have hrow := hcode c hmem
  rw [decide_eq_true_eq] at hrow
  have hgl : ∀ c ∈ g.poly, c < 2 ^ n := egens_codes_lt hnn hwf g hg
  rw [decGen, ← ellPhiRow_eq hphi hnn hsupp' hc hgl, hrow]
  rfl

end pseudo

end ENS
