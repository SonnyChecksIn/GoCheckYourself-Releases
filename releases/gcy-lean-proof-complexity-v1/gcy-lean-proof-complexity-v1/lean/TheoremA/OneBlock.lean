import TheoremA.Basic

/-!
# Theorem A for one block (draft, steps 3 to 8)

24 October 2026.

`U` is the set of variables that are "old" for the block being stripped (the original variables and all selectors of
the other blocks, draft step 2), `G` is the base for this step (the base system and all other companions, with any
charges), and `B` is a block that is well formed in the sense of Krajíček (2023), Definition 2.1, relative to `U`
(`Block.WF`).  The companion generators may be any list `L` of companions of `B` whose charges are at least
`deg g_i + h (deg g_i + 1)` (`CompanionList`); the complete list `B.companions` with the charge of the draft,
`deg g_i + h (q + 1)`, is one such list (`companionList_companions`), and so is every sub-list and every list with
larger charges (draft, step 9; raw arguments).

Main result: `oneBlock` : for `D ≤ 4`, `W_D(G ++ L, U ∪ S) ∩ A(U) ⊆ W_D(G, U)`.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-! ## Well-formed blocks (Krajíček 2023, Definition 2.1) -/

/-- A block well formed relative to the variables `U` available to it: accuracy `h ≥ 1`, every selector row has one
selector per argument, the selectors `r_{u,j}` are pairwise distinct and fresh (not in `U`), and the arguments use
only variables of `U`. -/
structure Block.WF (U : Finset α) (B : Block α) : Prop where
  acc : 1 ≤ B.h
  rows : ∀ l ∈ B.sel, l.length = B.args.length
  nodup : B.sel.flatten.Nodup
  fresh : ∀ v ∈ B.sel.flatten, v ∉ U
  args : ∀ g ∈ B.args, g.VarsIn U

/-- A list of companions of `B`, each with nonzero argument charged at least `deg g_i + h (deg g_i + 1)`. -/
def CompanionList (B : Block α) (L : List (Gen α)) : Prop :=
  ∀ e ∈ L, ∃ g ∈ B.args, e.poly = g * B.factor ∧ (g ≠ 0 → g.deg + B.h * (g.deg + 1) ≤ e.charge)

theorem Block.WF.disjoint {U : Finset α} {B : Block α} (hB : B.WF U) : Disjoint U B.selectors := by
  rw [Finset.disjoint_right]
  intro v hv
  exact hB.fresh v (List.mem_toFinset.1 hv)

theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem Block.deg_le_argDeg {B : Block α} {g : Poly α} (hg : g ∈ B.args) : g.deg ≤ B.argDeg :=
  le_foldr_max (List.mem_map.2 ⟨g, hg, rfl⟩)

/-- The complete list of companions, with the draft's charge `deg g_i + h (q + 1)`, is a companion list. -/
theorem companionList_companions (B : Block α) : CompanionList B B.companions := by
  intro e he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
  refine ⟨g, hg, rfl, fun _ => ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Block.deg_le_argDeg hg) 1)) _

/-- Sub-lists and lists with larger charges stay companion lists. -/
theorem CompanionList.mono {B : Block α} {L L' : List (Gen α)} (hL : CompanionList B L)
    (h : ∀ e' ∈ L', ∃ e ∈ L, e'.poly = e.poly ∧ e.charge ≤ e'.charge) : CompanionList B L' := by
  intro e' he'
  obtain ⟨e, he, hp, hc⟩ := h e' he'
  obtain ⟨g, hg, hpe, hce⟩ := hL e he
  exact ⟨g, hg, hp.trans hpe, fun hg0 => (hce hg0).trans hc⟩

theorem Block.factor_varsIn {B : Block α} {V : Finset α} (hargs : ∀ g ∈ B.args, g.VarsIn V)
    (hS : B.selectors ⊆ V) : B.factor.VarsIn V := by
  refine Poly.VarsIn.listProd _ ?_
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨u, _, rfl⟩ := hp
  refine Poly.varsIn_one.add ?_
  refine Poly.VarsIn.listSum _ ?_
  intro q hq
  rw [List.mem_map] at hq
  obtain ⟨⟨r, g⟩, hrg, rfl⟩ := hq
  have hr : r ∈ B.sel.getD u [] := (List.of_mem_zip hrg).1
  have hg : g ∈ B.args := (List.of_mem_zip hrg).2
  refine (Poly.varsIn_X ?_).mul (hargs g hg)
  intro v hv
  rw [Finset.mem_singleton] at hv
  rw [hv]
  exact hS (List.mem_toFinset.2 (B.mem_getD_sel_subset u r hr))

theorem CompanionList.varsIn {U : Finset α} {B : Block α} (hB : B.WF U) {L : List (Gen α)}
    (hL : CompanionList B L) : ∀ e ∈ L, e.poly.VarsIn (U ∪ B.selectors) := by
  intro e he
  obtain ⟨g, hg, hpe, _⟩ := hL e he
  rw [hpe]
  exact ((hB.args g hg).mono Finset.subset_union_left).mul
    (Block.factor_varsIn (fun g hg => (hB.args g hg).mono Finset.subset_union_left) Finset.subset_union_right)

/-! ## Span of an appended generator list -/

theorem W_append (D : ℕ) (G L : List (Gen α)) (V : Finset α) : W D (G ++ L) V = W D G V ⊔ W D L V := by
  rw [W, W, W, ← Submodule.span_union]
  congr 1
  ext p
  simp only [Rows, Set.mem_union, Set.mem_setOf_eq, List.mem_append]
  constructor
  · rintro ⟨f, hf | hf, m, hm, hd, rfl⟩
    · exact Or.inl ⟨f, hf, m, hm, hd, rfl⟩
    · exact Or.inr ⟨f, hf, m, hm, hd, rfl⟩
  · rintro (⟨f, hf, m, hm, hd, rfl⟩ | ⟨f, hf, m, hm, hd, rfl⟩)
    · exact ⟨f, Or.inl hf, m, hm, hd, rfl⟩
    · exact ⟨f, Or.inr hf, m, hm, hd, rfl⟩

/-- An old-only element of `W_D(G, U ∪ S)` lies in `W_D(G, U)` (take the constant coefficient, draft step 5). -/
theorem mem_W_of_varsIn {S U : Finset α} (hUS : Disjoint U S) {D : ℕ} {G : List (Gen α)}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) {p : Poly α} (hp : p ∈ W D G (U ∪ S)) (hpU : p.VarsIn U) :
    p ∈ W D G U := by
  have h := coef_mem_W hUS hG ∅ hp
  rwa [coef_empty_of_varsIn hUS hpU, Finset.card_empty, Nat.sub_zero] at h

/-! ## Step 3: a constant argument -/

theorem sum_zip_ite (l1 : List α) (l2 : List (Poly α)) (hnd : l1.Nodup) (j : ℕ) (h1 : j < l1.length)
    (h2 : j < l2.length) :
    ((l1.zip l2).map fun rg => if rg.1 = l1[j] then rg.2 else 0).sum = l2[j] := by
  induction l1 generalizing l2 j with
  | nil => simp at h1
  | cons a t ih =>
    cases l2 with
    | nil => simp at h2
    | cons b t2 =>
      have ha : a ∉ t := (List.nodup_cons.1 hnd).1
      have ht : t.Nodup := (List.nodup_cons.1 hnd).2
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, if_true]
        have : ((t.zip t2).map fun rg => if rg.1 = a then rg.2 else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨rg, hrg, rfl⟩ := List.mem_map.1 hx
          have : rg.1 ≠ a := fun h => ha (h ▸ (List.of_mem_zip hrg).1)
          simp [this]
        rw [this, add_zero]
      | succ k =>
        have hk1 : k < t.length := by simpa using h1
        have hk2 : k < t2.length := by simpa using h2
        simp only [List.getElem_cons_succ]
        have hne : a ≠ t[k]'hk1 := fun h => ha (h ▸ List.getElem_mem hk1)
        rw [if_neg hne, zero_add]
        exact ih t2 ht k hk1 hk2

/-- **Step 3.** If some argument equals `1`, the substitution `r_{1,j} = 1`, all other selectors `0`, kills the
factor of the block, hence every companion. -/
theorem subst_factor_eq_zero {U : Finset α} {B : Block α} (hB : B.WF U) (h1 : (1 : Poly α) ∈ B.args) :
    ∃ σ : Finset α, subst B.selectors σ B.factor = 0 := by
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.1 h1
  have hsel : 0 < B.sel.length := hB.acc
  set row0 := B.sel.getD 0 [] with hrow0
  have hrow0mem : row0 ∈ B.sel := by
    rw [hrow0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsel, Option.getD_some]
    exact List.getElem_mem _
  have hlen : row0.length = B.args.length := hB.rows row0 hrow0mem
  have hjr : j < row0.length := hlen ▸ hj
  have hnd : row0.Nodup := hB.nodup.sublist (List.sublist_flatten_of_mem hrow0mem)
  refine ⟨{row0[j]}, ?_⟩
  rw [Block.factor, map_list_prod]
  apply List.prod_eq_zero
  rw [List.map_map, List.mem_map]
  refine ⟨0, List.mem_range.2 hsel, ?_⟩
  simp only [Function.comp, map_add, map_one]
  rw [Block.selSum, map_list_sum, List.map_map, ← hrow0]
  have : ((row0.zip B.args).map ((subst B.selectors {row0[j]}) ∘ fun rg => Xv rg.1 * rg.2)) =
      ((row0.zip B.args).map fun rg => if rg.1 = row0[j] then rg.2 else 0) := by
    apply List.map_congr_left
    intro rg hrg
    have hr : rg.1 ∈ B.selectors :=
      List.mem_toFinset.2 (List.mem_flatten.2 ⟨row0, hrow0mem, (List.of_mem_zip hrg).1⟩)
    simp only [Function.comp, map_mul, subst_Xv_mem hr, Finset.mem_singleton,
      subst_of_varsIn hB.disjoint (hB.args _ (List.of_mem_zip hrg).2)]
    split_ifs <;> simp
  rw [this, sum_zip_ite row0 B.args hnd j hjr hj, hgj, add_self]

/-- **Theorem A for one block with a constant argument.** -/
theorem oneBlock_const {U : Finset α} {G : List (Gen α)} (hG : ∀ f ∈ G, f.poly.VarsIn U) {B : Block α}
    (hB : B.WF U) {L : List (Gen α)} (hL : CompanionList B L) (h1 : (1 : Poly α) ∈ B.args) {D : ℕ} {p : Poly α}
    (hp : p ∈ W D (G ++ L) (U ∪ B.selectors)) (hpU : p.VarsIn U) : p ∈ W D G U := by
  obtain ⟨σ, hσ⟩ := subst_factor_eq_zero hB h1
  rw [W_append, Submodule.mem_sup] at hp
  obtain ⟨P, hP, Q, hQ, rfl⟩ := hp
  have hQ0 : subst B.selectors σ Q = 0 := by
    have : W D L (U ∪ B.selectors) ≤ LinearMap.ker (subst B.selectors σ).toLinearMap := by
      rw [W, Submodule.span_le]
      rintro q ⟨e, he, m, _, _, rfl⟩
      obtain ⟨g, _, hpe, _⟩ := hL e he
      show subst B.selectors σ (X m * e.poly) = 0
      rw [hpe, map_mul, map_mul, hσ, mul_zero, mul_zero]
    exact this hQ
  have h := subst_mem_W (σ := σ) hB.disjoint hG hP
  rw [← subst_of_varsIn (σ := σ) hB.disjoint hpU, map_add, hQ0, add_zero]
  exact h

/-! ## Steps 6 to 8: the parametrised companion contribution and the core computation -/

variable {n : ℕ}

/-- `Σ_i (a_i + Σ_k b_{i,k} r_k) · g_i (1 + Σ_j r_j g_j)`: an accuracy-one companion contribution with multipliers
`a_i` (old) plus one selector each. -/
def parSum (g : Fin n → Poly α) (r : Fin n → α) (a : Fin n → Poly α) (b : Fin n → Fin n → ZMod 2) : Poly α :=
  ∑ i, (a i + ∑ k, b i k • Xv (r k)) * (g i * (1 + ∑ j, Xv (r j) * g j))

/-- An index is admitted when its companion can occur at budget `D` (affine argument, `D ≥ 3`). -/
def Adm (D : ℕ) (g : Fin n → Poly α) (i : Fin n) : Prop := (g i).DegLE 1 ∧ 3 ≤ D

/-- The parameters allowed at budget `D`: old multipliers `a_i` of degree `≤ D - 3`, and all parameters of a
non-admitted index are zero. -/
def ParOK (U : Finset α) (D : ℕ) (g : Fin n → Poly α) (a : Fin n → Poly α) (b : Fin n → Fin n → ZMod 2) : Prop :=
  (∀ i, (a i).VarsIn U ∧ (a i).DegLE (D - 3)) ∧ (∀ i, ¬ Adm D g i → a i = 0 ∧ ∀ k, b i k = 0)

/-- The substitution image of a parametrised contribution. -/
theorem subst_parSum {S U : Finset α} (hUS : Disjoint U S) (σ : Finset α) (g : Fin n → Poly α)
    (hg : ∀ i, (g i).VarsIn U) (r : Fin n → α) (a : Fin n → Poly α) (ha : ∀ i, (a i).VarsIn U)
    (b : Fin n → Fin n → ZMod 2) :
    subst S σ (parSum g r a b) = ∑ i, (a i + ∑ k, b i k • subst S σ (Xv (r k))) *
      (g i * (1 + ∑ j, subst S σ (Xv (r j)) * g j)) := by
  simp only [parSum, map_sum, map_mul, map_add, map_one, map_smul, subst_of_varsIn hUS (ha _),
    subst_of_varsIn hUS (hg _)]

theorem sum_ite_mul_eq (f : Fin n → Poly α) (k : Fin n) :
    ∑ j, (if j = k then (1 : Poly α) else 0) * f j = f k := by
  simp

theorem sum_smul_ite_eq (c : Fin n → ZMod 2) (k : Fin n) :
    ∑ j, c j • (if j = k then (1 : Poly α) else 0) = c k • (1 : Poly α) := by
  simp

theorem sum_ite2_mul (f : Fin n → Poly α) (k l : Fin n) :
    ∑ j, ((if j = k then (1 : Poly α) else 0) + (if j = l then (1 : Poly α) else 0)) * f j = f k + f l := by
  simp [add_mul, Finset.sum_add_distrib]

theorem sum_smul_ite2 (c : Fin n → ZMod 2) (k l : Fin n) :
    ∑ j, c j • ((if j = k then (1 : Poly α) else 0) + (if j = l then (1 : Poly α) else 0)) =
      c k • (1 : Poly α) + c l • (1 : Poly α) := by
  simp [smul_add, Finset.sum_add_distrib]

/-- **The core computation (draft, steps 6 to 8).** If `p = P + Q` is old-only, `P` is a combination of admitted
base rows over `U ∪ S`, and `Q` is a parametrised companion contribution allowed at budget `D ≤ 4`, then
`p ∈ W_D(G, U)`. -/
theorem core {S U : Finset α} (hUS : Disjoint U S) {D : ℕ} (hD : D ≤ 4) {G : List (Gen α)}
    (hG : ∀ f ∈ G, f.poly.VarsIn U) (g : Fin n → Poly α) (hg : ∀ i, (g i).VarsIn U) (r : Fin n → α)
    (hr : Function.Injective r) (hrS : ∀ i, r i ∈ S) (a : Fin n → Poly α) (b : Fin n → Fin n → ZMod 2)
    (hab : ParOK U D g a b) {p P : Poly α} (hpU : p.VarsIn U) (hP : P ∈ W D G (U ∪ S))
    (hsum : p = P + parSum g r a b) : p ∈ W D G U := by
  set Q := parSum g r a b with hQdef
  have haU : ∀ i, (a i).VarsIn U := fun i => (hab.1 i).1
  -- the coefficients of `Q` at nonempty selector monomials are those of `P`
  have hQP : Q = p + P := by rw [hsum, add_comm P Q, add_assoc, add_self, add_zero]
  have hcoef : ∀ T : Finset α, T ≠ ∅ → coef S T Q ∈ W (D - T.card) G U := by
    intro T hT
    rw [hQP, map_add, coef_of_varsIn hUS hT hpU, zero_add]
    exact coef_mem_W hUS hG T hP
  -- the substitution images
  set u : Poly α := ∑ i, a i * g i with hu
  set v : Fin n → Poly α := fun k => ∑ i, b i k • g i with hv
  have hs0 : ∀ j, subst S ∅ (Xv (r j)) = 0 := fun j => by
    rw [subst_Xv_mem (hrS j)]; simp
  have hs1 : ∀ k j, subst S {r k} (Xv (r j)) = if j = k then 1 else 0 := fun k j => by
    rw [subst_Xv_mem (hrS j)]
    simp only [Finset.mem_singleton, hr.eq_iff]
  have hs2 : ∀ k l, k ≠ l → ∀ j, subst S {r k, r l} (Xv (r j)) =
      (if j = k then 1 else 0) + (if j = l then 1 else 0) := fun k l hkl j => by
    rw [subst_Xv_mem (hrS j)]
    simp only [Finset.mem_insert, Finset.mem_singleton, hr.eq_iff]
    by_cases h1 : j = k
    · subst h1; simp [hkl]
    · by_cases h2 : j = l <;> simp [h1, h2, Ne.symm hkl]
  have E0 : subst S ∅ Q = u := by
    rw [hQdef, subst_parSum hUS ∅ g hg r a haU b]
    simp [hs0, hu]
  have E1 : ∀ k, subst S {r k} Q = (u + v k) * (1 + g k) := fun k => by
    rw [hQdef, subst_parSum hUS {r k} g hg r a haU b]
    simp only [hs1, sum_ite_mul_eq, sum_smul_ite_eq]
    simp only [hu, hv]
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, mul_one]
    ring
  have E2 : ∀ k l, k ≠ l → subst S {r k, r l} Q = (u + v k + v l) * (1 + (g k + g l)) := fun k l hkl => by
    rw [hQdef, subst_parSum hUS {r k, r l} g hg r a haU b]
    simp only [hs2 k l hkl, sum_ite2_mul, sum_smul_ite2]
    simp only [hu, hv]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, mul_one]
    ring
  -- the single-selector and pair conditions (draft, step 7)
  have hA : ∀ k, u + (u + v k) * (1 + g k) ∈ W (D - 1) G U := fun k => by
    have h := hcoef {r k} (Finset.singleton_ne_empty _)
    rwa [coef_single, E0, E1, Finset.card_singleton] at h
  have hB : ∀ k l, k ≠ l → g l * v k + g k * v l ∈ W (D - 2) G U := fun k l hkl => by
    have hrkl : r k ≠ r l := fun h => hkl (hr h)
    have h := hcoef {r k, r l} (Finset.insert_ne_empty _ _)
    rw [coef_pair S hrkl, E0, E1, E1, E2 k l hkl, Finset.card_pair hrkl] at h
    have e : u + (u + v k) * (1 + g k) + (u + v l) * (1 + g l) + (u + v k + v l) * (1 + (g k + g l)) =
        g l * v k + g k * v l := by
      linear_combination (2 * u + u * g k + u * g l + v k + v k * g k + v l + v l * g l) *
        (two_eq_zero : (2 : Poly α) = 0)
    rwa [e] at h
  have hgu : ∀ k, Adm D g k → g k * u ∈ W (D - 1) G U := fun k hk => by
    -- the correction `H_k = (1 + g_k) v_k ∈ R_{D-1}`
    have hgk1 : (1 + g k).DegLE 1 := Poly.degLE_one.add hk.1
    have hgkU : (1 + g k).VarsIn U := Poly.varsIn_one.add (hg k)
    have hsumB : ∑ i, b i k • (g i * v k + g k * v i) ∈ W (D - 2) G U := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      by_cases hik : i = k
      · subst hik; rw [add_self]; exact Submodule.zero_mem _
      · exact hB k i (Ne.symm hik)
    have hH : (1 + g k) * ∑ i, b i k • (g i * v k + g k * v i) ∈ W (D - 1) G U := by
      have := mul_mem_W hgk1 hgkU hsumB
      have hD2 : D - 2 + 1 = D - 1 := by have := hk.2; omega
      rwa [hD2] at this
    have hid : (1 + g k) * ∑ i, b i k • (g i * v k + g k * v i) = (1 + g k) * v k := by
      have hs : ∑ i, b i k • (g i * v k + g k * v i) = v k * v k + g k * ∑ i, b i k • v i := by
        simp only [smul_add, Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, hv,
          Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm]
      rw [hs, mul_self]
      linear_combination (∑ i, b i k • v i) * one_add_mul_self (g k)
    rw [hid] at hH
    have e : g k * u = (u + (u + v k) * (1 + g k)) + (1 + g k) * v k := by
      linear_combination (-(u + v k + v k * g k)) * (two_eq_zero : (2 : Poly α) = 0)
    rw [e]
    exact Submodule.add_mem _ (hA k) hH
  -- `u = u^2 = Σ_i a_i (g_i u) ∈ R_D`
  have hu_mem : u ∈ W D G U := by
    have e : u = ∑ i, a i * (g i * u) := by
      conv_lhs => rw [← mul_self u]
      conv_lhs => arg 1; rw [hu]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : Adm D g i
    · have h := mul_mem_W (hab.1 i).2 (haU i) (hgu i hi)
      exact W_mono_D (by have := hi.2; omega) G U h
    · rw [(hab.2 i hi).1, zero_mul]; exact Submodule.zero_mem _
  -- the constant coefficient
  have hp0 : p = coef S ∅ P + coef S ∅ Q := by
    rw [← map_add, ← hsum, coef_empty_of_varsIn hUS hpU]
  rw [hp0]
  refine Submodule.add_mem _ ?_ ?_
  · have h := coef_mem_W hUS hG ∅ hP
    rwa [Finset.card_empty, Nat.sub_zero] at h
  · rw [coef_empty_eq_subst, AlgHom.toLinearMap_apply, E0]
    exact hu_mem

end ENS

end
