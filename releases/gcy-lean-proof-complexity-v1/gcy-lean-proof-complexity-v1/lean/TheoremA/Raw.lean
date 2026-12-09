import TheoremA.Main
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The polynomial ring and the ordinary-degree charge (draft, "The objects", steps 1 and 4)

24 October 2026.

The draft's objects live in the polynomial ring `F2[x, r]` (`RPoly α = MvPolynomial α (ZMod 2)`):

* `red : F2[x, r] → A[V]` is Boolean reduction (`x^k ↦ x`), an algebra map;
* an *admitted row* at budget `D` is `m * f` with `m` a monomial over the allowed variables and
  `totalDegree m + totalDegree f ≤ D` (ordinary degree, before reduction); `rawW D F U` is the span of their
  reductions, so `R_D(F) = rawW D F old` exactly as in the draft ("the span of the admitted rows after Boolean
  reduction"), and `rawW_eq` identifies it with the model space `W D (F.map ofRaw) U` whose charges are the ordinary
  degrees (`ofRaw f = ⟨red f, totalDegree f⟩`);
* a raw block `RBlock` has arguments in `F2[x, r]` and Krajíček's companions `E_i = g_i Π_u (1 - Σ_j r_{u,j} g_j)`;
  `RBlock.charge_ge` is the lower half of step 4: the ordinary degree of a companion with a nonzero reduced argument is
  at least `deg ĝ_i + h (deg ĝ_i + 1)`, where `ĝ_i = red g_i`;
* `rawTheoremA` : **Theorem A in the polynomial ring**: `C_D(F, E) = R_D(F)` for `D ≤ 4`, all rows charged by
  ordinary degree, for every complete leveled package with arbitrary polynomial arguments.
-/

open Finset MvPolynomial

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-- The polynomial ring `F2[V]`. -/
abbrev RPoly (α : Type*) := MvPolynomial α (ZMod 2)

/-- Boolean reduction `F2[V] → A[V]`. -/
def red : RPoly α →ₐ[ZMod 2] Poly α := aeval fun v => Xv v

theorem red_X (v : α) : red (MvPolynomial.X v : RPoly α) = Xv v := aeval_X _ _

theorem pow_idem (p : Poly α) : ∀ k, 1 ≤ k → p ^ k = p
  | 1, _ => pow_one p
  | k + 2, _ => by rw [pow_succ, pow_idem p (k + 1) (by omega), mul_self]

theorem prod_Xv (s : Finset α) : ∏ v ∈ s, Xv v = ENS.X (⟨s⟩ : Mono α) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Xv, ENS.X_mul_X, Mono.mk_mul_mk, Finset.insert_eq]

theorem red_monomial (e : α →₀ ℕ) (c : ZMod 2) : red (monomial e c) = c • ENS.X (⟨e.support⟩ : Mono α) := by
  rw [red, aeval_monomial, Algebra.smul_def]
  congr 1
  rw [Finsupp.prod, ← prod_Xv]
  refine Finset.prod_congr rfl fun v hv => pow_idem _ _ ?_
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

theorem card_support_le (e : α →₀ ℕ) : e.support.card ≤ e.sum fun _ n => n := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

/-- Boolean reduction does not raise the degree. -/
theorem red_degLE (p : RPoly α) : (red p).DegLE p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Poly.DegLE.sum _ _ fun e he => ?_
  rw [red_monomial]
  exact (Poly.degLE_X ((card_support_le e).trans (le_totalDegree he))).smul _

theorem deg_red_le (p : RPoly α) : (red p).deg ≤ p.totalDegree := Poly.deg_le_of_degLE (red_degLE p)

/-- Boolean reduction keeps the variables. -/
theorem red_varsIn {p : RPoly α} {U : Finset α} (h : p.vars ⊆ U) : (red p).VarsIn U := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Poly.VarsIn.sum _ _ fun e he => ?_
  rw [red_monomial]
  refine (Poly.varsIn_X ?_).smul _
  intro v hv
  exact h ((mem_vars_iff_mem_support v).2 ⟨e, he, hv⟩)

/-! ## Rows charged by ordinary degree -/

/-- A generator with its ordinary degree as charge. -/
def ofRaw (f : RPoly α) : Gen α := ⟨red f, f.totalDegree⟩

/-- The reductions of the admitted rows `m * f` (`m` a monomial over `U`, ordinary degrees `deg m + deg f ≤ D`). -/
def rawRows (D : ℕ) (F : List (RPoly α)) (U : Finset α) : Set (Poly α) :=
  {q | ∃ f ∈ F, ∃ e : α →₀ ℕ, e.support ⊆ U ∧ (monomial e (1 : ZMod 2)).totalDegree + f.totalDegree ≤ D ∧
    q = red (monomial e 1 * f)}

/-- The span of the reduced admitted rows (the draft's `R_D`, and the row space of the extended system). -/
def rawW (D : ℕ) (F : List (RPoly α)) (U : Finset α) : Submodule (ZMod 2) (Poly α) :=
  Submodule.span (ZMod 2) (rawRows D F U)

theorem sum_single_support (s : Finset α) : (∑ v ∈ s, Finsupp.single v (1 : ℕ)).support ⊆ s := by
  intro v hv
  rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply] at hv
  by_contra h
  apply hv
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [Finsupp.single_apply, if_neg]
  rintro rfl; exact h hw

/-- **Step 1, row form.** The reduced rows charged by ordinary degree span the model space with charges
`totalDegree`. -/
theorem rawW_eq (D : ℕ) (F : List (RPoly α)) (U : Finset α) : rawW D F U = W D (F.map ofRaw) U := by
  apply le_antisymm
  · rw [rawW, Submodule.span_le]
    rintro q ⟨f, hf, e, he, hd, rfl⟩
    rw [map_mul, red_monomial, one_smul]
    refine row_mem_W (List.mem_map.2 ⟨f, hf, rfl⟩) he ?_
    show e.support.card + f.totalDegree ≤ D
    rw [totalDegree_monomial e one_ne_zero] at hd
    exact le_trans (Nat.add_le_add_right (card_support_le e) _) hd
  · rw [W, Submodule.span_le]
    rintro q ⟨g, hg, m, hm, hd, rfl⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    let e : α →₀ ℕ := ∑ v ∈ m.s, Finsupp.single v 1
    have hmono : (monomial e (1 : ZMod 2)) = ∏ v ∈ m.s, (MvPolynomial.X v : RPoly α) := by
      rw [monomial_sum_one]; rfl
    have hdeg : (monomial e (1 : ZMod 2)).totalDegree ≤ m.s.card := by
      rw [hmono]
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun v _ => (totalDegree_X (R := ZMod 2) v).le).trans ?_
      simp
    refine Submodule.subset_span ⟨f, hf, e, (sum_single_support m.s).trans hm, ?_, ?_⟩
    · exact le_trans (Nat.add_le_add_right hdeg _) hd
    · rw [map_mul, hmono, map_prod]
      simp only [red_X, prod_Xv]
      rfl

/-! ## Raw blocks and the companion degree -/

/-- A block with arguments in the polynomial ring. -/
structure RBlock (α : Type*) [DecidableEq α] where
  args : List (RPoly α)
  sel : List (List α)

namespace RBlock

variable (B : RBlock α)

def h : ℕ := B.sel.length

/-- `Σ_j r_{u,j} g_j`. -/
def selSum (u : ℕ) : RPoly α := (((B.sel.getD u []).zip B.args).map fun rg => MvPolynomial.X rg.1 * rg.2).sum

/-- Krajíček's factor `Π_{u ≤ h} (1 - Σ_j r_{u,j} g_j)`. -/
def factor : RPoly α := ((List.range B.h).map fun u => 1 - B.selSum u).prod

/-- The companions `E_i = g_i Π_u (1 - Σ_j r_{u,j} g_j)` (Krajíček 2023, Definition 2.1(1), over F2). -/
def companions : List (RPoly α) := B.args.map fun g => g * B.factor

/-- The reduced block. -/
def red : Block α := ⟨B.args.map ENS.red, B.sel⟩

/-- Krajíček's well-formedness relative to the available variables `U`. -/
structure WF (U : Finset α) : Prop where
  acc : 1 ≤ B.h
  rows : ∀ l ∈ B.sel, l.length = B.args.length
  nodup : B.sel.flatten.Nodup
  fresh : ∀ v ∈ B.sel.flatten, v ∉ U
  args : ∀ g ∈ B.args, g.vars ⊆ U

theorem WF.red {U : Finset α} {B : RBlock α} (hB : B.WF U) : B.red.WF U where
  acc := hB.acc
  rows := fun l hl => by rw [RBlock.red, List.length_map]; exact hB.rows l hl
  nodup := hB.nodup
  fresh := hB.fresh
  args := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact red_varsIn (hB.args g' hg')

theorem red_selSum (u : ℕ) : ENS.red (B.selSum u) = B.red.selSum u := by
  rw [selSum, Block.selSum, map_list_sum, List.map_map, RBlock.red]
  simp only
  rw [List.zip_map_right, List.map_map]
  congr 1
  refine List.map_congr_left fun rg _ => ?_
  simp [red_X]

theorem red_factor : ENS.red B.factor = B.red.factor := by
  rw [factor, Block.factor, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp, map_sub, map_one, red_selSum, sub_eq_add]

end RBlock

/-! ### Step 4: the companion degree, lower bound -/

theorem coef_degLE {S T : Finset α} {p : Poly α} {e : ℕ} (hp : p.DegLE e) : (coef S T p).DegLE (e - T.card) := by
  conv_lhs => rw [eq_sum_X p]
  rw [map_sum]
  refine Poly.DegLE.sum _ _ fun m hm => ?_
  rw [map_smul, coef_X]
  refine Poly.DegLE.smul ?_ _
  split_ifs with hT
  · refine Poly.degLE_X ?_
    have hc := Finset.card_sdiff_add_card_inter m.s S
    have : m.s.card ≤ e := hp m hm
    show (m.s \ S).card ≤ e - T.card
    rw [hT] at hc
    omega
  · exact Poly.degLE_zero

theorem card_le_of_coef_ne_zero {S T : Finset α} {p : Poly α} {e : ℕ} (hp : p.DegLE e) (h : coef S T p ≠ 0) :
    T.card ≤ e := by
  by_contra hlt
  apply h
  conv_lhs => rw [eq_sum_X p]
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [map_smul, coef_X, if_neg, smul_zero]
  intro hT
  have : (m.s ∩ S).card ≤ m.s.card := Finset.card_le_card Finset.inter_subset_left
  have : m.s.card ≤ e := hp m hm
  rw [hT] at *
  omega

/-- If the coefficient of `p` at a single selector is `g ≠ 0`, then `deg g + 1 ≤ deg p`. -/
theorem deg_add_one_le_of_coef {S : Finset α} {r : α} {p g : Poly α} (h : coef S {r} p = g) (hg : g ≠ 0) :
    g.deg + 1 ≤ p.deg := by
  have h1 := card_le_of_coef_ne_zero (Poly.degLE_deg p) (h ▸ hg)
  have h2 := coef_degLE (S := S) (T := {r}) (Poly.degLE_deg p)
  rw [h, Finset.card_singleton] at *
  have := Poly.deg_le_of_degLE h2
  omega

/-- The coefficient of `1 + Σ_j r_{u,j} g_j` at the selector `r_{u,i}` is `g_i`. -/
theorem coef_factor_row {U : Finset α} {B : Block α} (hB : B.WF U) {u : ℕ} (hu : u < B.h) {i : ℕ}
    (hi : i < B.args.length) :
    ∃ r, coef B.selectors {r} (1 + B.selSum u) = B.args[i] := by
  set row := B.sel.getD u [] with hrow
  have hrowmem : row ∈ B.sel := by
    rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    exact List.getElem_mem _
  have hlen : row.length = B.args.length := hB.rows row hrowmem
  have hnd : row.Nodup := hB.nodup.sublist (List.sublist_flatten_of_mem hrowmem)
  have hir : i < row.length := hlen ▸ hi
  refine ⟨row[i], ?_⟩
  rw [map_add, coef_of_varsIn hB.disjoint (Finset.singleton_ne_empty _) Poly.varsIn_one, zero_add,
    Block.selSum, ← hrow, map_list_sum, List.map_map]
  have : ((row.zip B.args).map ((coef B.selectors {row[i]}) ∘ fun rg => Xv rg.1 * rg.2)) =
      ((row.zip B.args).map fun rg => if rg.1 = row[i] then rg.2 else 0) := by
    apply List.map_congr_left
    intro rg hrg
    have hr : rg.1 ∈ B.selectors :=
      List.mem_toFinset.2 (List.mem_flatten.2 ⟨row, hrowmem, (List.of_mem_zip hrg).1⟩)
    simp only [Function.comp, Xv]
    rw [coef_X_mul hB.disjoint _ _ (hB.args _ (List.of_mem_zip hrg).2)]
    have h1 : ({rg.1} : Finset α) ∩ B.selectors = {rg.1} :=
      Finset.inter_eq_left.2 (Finset.singleton_subset_iff.2 hr)
    have h2 : ({rg.1} : Finset α) \ B.selectors = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.2 (Finset.singleton_subset_iff.2 hr)
    simp only [h1, h2, Finset.singleton_inj]
    split_ifs
    · show ENS.X 1 * rg.2 = rg.2
      rw [X_one, one_mul]
    · rfl
  rw [this, sum_zip_ite row B.args hnd i hir hi]

theorem totalDegree_list_prod_eq : ∀ l : List (RPoly α), (∀ p ∈ l, p ≠ 0) →
    l.prod.totalDegree = (l.map totalDegree).sum
  | [], _ => by simp
  | p :: l, h => by
    rw [List.prod_cons, List.map_cons, List.sum_cons, totalDegree_mul_of_isDomain (h p (List.mem_cons_self ..))
      (List.prod_ne_zero fun h0 => h 0 (List.mem_cons_of_mem _ h0) rfl),
      totalDegree_list_prod_eq l fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem RBlock.red_args (B : RBlock α) : B.red.args = B.args.map ENS.red := rfl
theorem RBlock.red_h (B : RBlock α) : B.red.h = B.h := rfl

/-- **Step 4, lower bound.** A companion `E_i = g_i Π_u (1 - Σ_j r_{u,j} g_j)` whose argument has a nonzero
reduction `ĝ_i` has ordinary degree at least `deg ĝ_i + h (deg ĝ_i + 1)`. -/
theorem RBlock.charge_ge {U : Finset α} {B : RBlock α} (hB : B.WF U) {g : RPoly α} (hg : g ∈ B.args)
    (hg0 : ENS.red g ≠ 0) :
    (ENS.red g).deg + B.h * ((ENS.red g).deg + 1) ≤ (g * B.factor).totalDegree := by
  have hBr := hB.red
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
  have hir : i < B.red.args.length := by rw [RBlock.red_args, List.length_map]; exact hi
  have hgi : B.red.args[i] = ENS.red B.args[i] := by simp [RBlock.red_args]
  -- every reduced factor has a coefficient `ĝ_i`, hence degree `≥ deg ĝ_i + 1`
  have hfac : ∀ u ∈ List.range B.h, (ENS.red B.args[i]).deg + 1 ≤ (1 - B.selSum u).totalDegree ∧
      1 - B.selSum u ≠ 0 := by
    intro u hu
    rw [List.mem_range] at hu
    obtain ⟨r, hr⟩ := coef_factor_row hBr (u := u) hu hir
    rw [hgi] at hr
    have hred : ENS.red (1 - B.selSum u) = 1 + B.red.selSum u := by
      rw [map_sub, map_one, RBlock.red_selSum, sub_eq_add]
    have hd := deg_add_one_le_of_coef hr hg0
    refine ⟨hd.trans (hred ▸ deg_red_le _), fun h0 => ?_⟩
    have : coef B.red.selectors {r} (1 + B.red.selSum u) = 0 := by rw [← hred, h0, map_zero, map_zero]
    exact hg0 (hr ▸ this)
  have hg0' : B.args[i] ≠ 0 := fun h => hg0 (by rw [h, map_zero])
  have hprod : B.factor ≠ 0 := List.prod_ne_zero fun h0 => by
    obtain ⟨u, hu, hu0⟩ := List.mem_map.1 h0
    exact (hfac u hu).2 hu0
  rw [totalDegree_mul_of_isDomain hg0' hprod, RBlock.factor,
    totalDegree_list_prod_eq _ (fun p hp => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp; exact (hfac u hu).2)]
  refine Nat.add_le_add (deg_red_le _) ?_
  rw [List.map_map]
  have : ∀ (l : List ℕ), (∀ u ∈ l, (ENS.red B.args[i]).deg + 1 ≤ (1 - B.selSum u).totalDegree) →
      l.length * ((ENS.red B.args[i]).deg + 1) ≤ (l.map (totalDegree ∘ fun u => 1 - B.selSum u)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, add_comm]
      exact Nat.add_le_add (hl a (List.mem_cons_self ..)) (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
  have h := this (List.range B.h) fun u hu => (hfac u hu).1
  rwa [List.length_range] at h

/-- The raw companions, charged by ordinary degree, form a companion list of the reduced block. -/
theorem RBlock.companionList {U : Finset α} {B : RBlock α} (hB : B.WF U) :
    CompanionList B.red (B.companions.map ofRaw) := by
  intro e he
  obtain ⟨E, hE, rfl⟩ := List.mem_map.1 he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hE
  refine ⟨ENS.red g, List.mem_map.2 ⟨g, hg, rfl⟩, ?_, fun hg0 => ?_⟩
  · show ENS.red (g * B.factor) = ENS.red g * B.red.factor
    rw [map_mul, RBlock.red_factor]
  · rw [RBlock.red_h]
    exact RBlock.charge_ge hB hg hg0

/-! ## Raw packages and Theorem A in the polynomial ring -/

/-- Raw blocks leveled in list order. -/
def RLeveled : Finset α → List (RBlock α) → Prop
  | _, [] => True
  | U, B :: Bs => B.WF U ∧ RLeveled (U ∪ B.red.selectors) Bs

theorem rLeveled_leveledL : ∀ (U : Finset α) (Bs : List (RBlock α)), RLeveled U Bs →
    LeveledL U (Bs.map fun B => (B.red, B.companions.map ofRaw))
  | _, [], _ => trivial
  | U, B :: Bs, h => ⟨h.1.red, RBlock.companionList h.1, rLeveled_leveledL _ Bs h.2⟩

/-- All companions of a raw package, as polynomials. -/
def rawGens (Bs : List (RBlock α)) : List (RPoly α) := Bs.flatMap RBlock.companions

/-- All selectors of a raw package. -/
def rawSel (Bs : List (RBlock α)) : Finset α := selOf (Bs.map RBlock.red)

/-- `C_D(F, E)` in the polynomial ring: the reduced admitted rows of `F ∪ E` (ordinary-degree charges, multipliers
over the original variables and the selectors), intersected with the polynomials in the original variables. -/
def rawC (old : Finset α) (D : ℕ) (F : List (RPoly α)) (Bs : List (RBlock α)) : Submodule (ZMod 2) (Poly α) :=
  rawW D (F ++ rawGens Bs) (old ∪ rawSel Bs) ⊓ A old

/-- **Theorem A in the polynomial ring.** For a base `F ⊆ F2[x]` (polynomials in the original variables, Boolean
axioms allowed: they reduce to `0`), every complete leveled package `Bs` with arbitrary polynomial arguments, and every
`D ≤ 4`: `C_D(F, E) = R_D(F)`, every row charged by its ordinary degree before Boolean reduction. -/
theorem rawTheoremA (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old) (Bs : List (RBlock α))
    (hBs : RLeveled old Bs) {D : ℕ} (hD : D ≤ 4) : rawC old D F Bs = rawW D F old := by
  have hF' : ∀ f ∈ F.map ofRaw, f.poly.VarsIn old := by
    intro f hf
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
    exact red_varsIn (hF f' hf')
  apply le_antisymm
  · intro p hp
    rw [rawW_eq]
    refine theoremA_lists old hF' hD _ (rLeveled_leveledL old Bs hBs) ?_ hp.2
    have h1 := hp.1
    rw [rawW_eq] at h1
    have e1 : (Bs.map fun B => (B.red, B.companions.map ofRaw)).flatMap Prod.snd = (rawGens Bs).map ofRaw := by
      simp [rawGens, List.flatMap_map, List.map_flatMap]
    have e2 : (Bs.map fun B => (B.red, B.companions.map ofRaw)).map Prod.fst = Bs.map RBlock.red := by
      simp [List.map_map, Function.comp_def]
    rw [e1, e2]
    simpa [List.map_append, rawSel] using h1
  · intro p hp
    refine ⟨?_, ?_⟩
    · rw [rawW_eq] at hp ⊢
      refine (W_mono_G D (fun f hf => ?_) old).trans (W_mono_U D _ Finset.subset_union_left) hp
      rw [List.map_append]; exact List.mem_append_left _ hf
    · rw [rawW_eq, W] at hp
      refine Submodule.span_le.2 ?_ hp
      rintro q ⟨f, hf, m, hm, _, rfl⟩
      exact (Poly.varsIn_X hm).mul (hF' f hf)

end ENS

end
