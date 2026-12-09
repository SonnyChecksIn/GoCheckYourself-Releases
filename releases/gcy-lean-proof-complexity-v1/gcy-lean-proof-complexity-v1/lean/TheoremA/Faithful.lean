import TheoremA.Lemma0

/-!
# The draft's literal row lists and Krajíček's levels, in the polynomial ring

24 October 2026.

* `rawW_congr_mem`, `rawW_append_bool` : the row space depends only on the set of generators, and Boolean axioms
  `x^2 - x` / selector field equations `r^2 - r` add nothing (their reductions are `0`).
* `rawTheoremA_literal` : Theorem A with the draft's literal row lists: base rows of `F` and the Boolean axioms of
  the original variables; extended rows of `F`, those Boolean axioms, every companion, and the field equation of every
  selector.
* `RLevelPackage.WF` : Krajíček's stratification into levels for blocks with polynomial arguments
  (Definition 2.1(2)); `RLevelPackage.WF.rLeveled` : listing the levels in order gives `RLeveled`;
  `rawTheoremA_levels`, `rawTheoremA_cert_levels` : Theorem A for packages in level form.
-/

open Finset MvPolynomial

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-! ## Row lists -/

theorem rawW_congr_mem {D : ℕ} {L L' : List (RPoly α)} (h : ∀ f, f ∈ L ↔ f ∈ L') (U : Finset α) :
    rawW D L U = rawW D L' U := by
  unfold rawW rawRows
  congr 1
  ext q
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hf, rest⟩; exact ⟨f, (h f).1 hf, rest⟩
  · rintro ⟨f, hf, rest⟩; exact ⟨f, (h f).2 hf, rest⟩

theorem W_append_zero (D : ℕ) (G Z : List (Gen α)) (hZ : ∀ z ∈ Z, z.poly = 0) (U : Finset α) :
    W D (G ++ Z) U = W D G U := by
  apply le_antisymm
  · rw [W, Submodule.span_le]
    rintro p ⟨f, hf, m, hm, hd, rfl⟩
    rcases List.mem_append.1 hf with hf | hf
    · exact row_mem_W hf hm hd
    · rw [hZ f hf, mul_zero]; exact Submodule.zero_mem _
  · exact W_mono_G D (fun f hf => List.mem_append_left _ hf) U

/-- Boolean axioms (of any variables) add nothing to a row space. -/
theorem rawW_append_bool (D : ℕ) (G : List (RPoly α)) (vs : List α) (U : Finset α) :
    rawW D (G ++ vs.map boolAx) U = rawW D G U := by
  rw [rawW_eq, rawW_eq, List.map_append]
  refine W_append_zero D _ _ (fun z hz => ?_) U
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hb
  exact red_boolAx v

/-- **Theorem A with the draft's literal row lists** (`D ≤ 4`): the base rows are those of `F` and of the Boolean
axioms of the original variables; the extended rows are those of `F`, of the same Boolean axioms, of every companion
and of the field equation `r^2 - r` of every selector. -/
theorem rawTheoremA_literal (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old)
    (Bs : List (RBlock α)) (hBs : RLeveled old Bs) {D : ℕ} (hD : D ≤ 4) :
    rawW D (F ++ old.toList.map boolAx ++ rawGens Bs ++ (rawSel Bs).toList.map boolAx) (old ∪ rawSel Bs) ⊓ A old =
      rawW D (F ++ old.toList.map boolAx) old := by
  have e1 : rawW D (F ++ old.toList.map boolAx ++ rawGens Bs ++ (rawSel Bs).toList.map boolAx) (old ∪ rawSel Bs) =
      rawW D (F ++ rawGens Bs) (old ∪ rawSel Bs) := by
    rw [← rawW_append_bool D (F ++ rawGens Bs) (old.toList ++ (rawSel Bs).toList)]
    refine rawW_congr_mem (fun f => ?_) _
    simp only [List.mem_append, List.map_append]
    tauto
  rw [e1, rawW_append_bool]
  exact rawTheoremA old hF Bs hBs hD

/-! ## Krajíček's levels for blocks with polynomial arguments -/

/-- A package given by its levels `E_1, …, E_ℓ`, blocks with polynomial arguments. -/
structure RLevelPackage (α : Type*) [DecidableEq α] where
  levels : List (List (RBlock α))

/-- All selectors of a list of raw levels, as a list. -/
def rLevelSels (ls : List (List (RBlock α))) : List α := ls.flatten.flatMap fun B => B.sel.flatten

/-- The level conditions (accuracy `≥ 1`, one selector per argument, arguments over the original variables and the
selectors of earlier levels). -/
def RLevelsOK : Finset α → List (List (RBlock α)) → Prop
  | _, [] => True
  | U, lvl :: rest => (∀ B ∈ lvl, 1 ≤ B.h ∧ (∀ l ∈ B.sel, l.length = B.args.length) ∧ ∀ g ∈ B.args, g.vars ⊆ U) ∧
      RLevelsOK (U ∪ selOf (lvl.map RBlock.red)) rest

/-- Krajíček's Definition 2.1(2): level conditions, and all selectors pairwise distinct and new. -/
def RLevelPackage.WF (old : Finset α) (P : RLevelPackage α) : Prop :=
  RLevelsOK old P.levels ∧ (rLevelSels P.levels).Nodup ∧ ∀ v ∈ rLevelSels P.levels, v ∉ old

theorem rLeveled_append : ∀ (U : Finset α) (Bs Cs : List (RBlock α)),
    RLeveled U (Bs ++ Cs) ↔ RLeveled U Bs ∧ RLeveled (U ∪ selOf (Bs.map RBlock.red)) Cs
  | U, [], Cs => by simp [RLeveled]
  | U, B :: Bs, Cs => by
    simp only [List.cons_append, RLeveled, rLeveled_append (U ∪ B.red.selectors) Bs Cs, List.map_cons,
      selOf_cons, Finset.union_assoc, and_assoc]

theorem RBlock.red_selectors (B : RBlock α) : B.red.selectors = B.sel.flatten.toFinset := rfl

theorem rLeveled_level : ∀ (V : Finset α) (lvl : List (RBlock α)),
    (∀ B ∈ lvl, 1 ≤ B.h ∧ (∀ l ∈ B.sel, l.length = B.args.length) ∧ ∀ g ∈ B.args, g.vars ⊆ V) →
    (lvl.flatMap fun B => B.sel.flatten).Nodup → (∀ v ∈ lvl.flatMap fun B => B.sel.flatten, v ∉ V) →
    RLeveled V lvl
  | _, [], _, _, _ => trivial
  | V, B :: rest, hB, hnd, hfr => by
    rw [List.flatMap_cons] at hnd hfr
    have hnd' := List.nodup_append.1 hnd
    refine ⟨⟨(hB B (List.mem_cons_self ..)).1, (hB B (List.mem_cons_self ..)).2.1, hnd'.1,
      fun v hv => hfr v (List.mem_append_left _ hv), (hB B (List.mem_cons_self ..)).2.2⟩, ?_⟩
    refine rLeveled_level (V ∪ B.red.selectors) rest (fun C hC => ?_) hnd'.2.1 (fun v hv => ?_)
    · obtain ⟨h1, h2, h3⟩ := hB C (List.mem_cons_of_mem _ hC)
      exact ⟨h1, h2, fun g hg => (h3 g hg).trans Finset.subset_union_left⟩
    · rw [Finset.mem_union, not_or]
      refine ⟨hfr v (List.mem_append_right _ hv), fun hvB => ?_⟩
      rw [RBlock.red_selectors] at hvB
      exact hnd'.2.2 v (List.mem_toFinset.1 hvB) v hv rfl

theorem selOf_map_red (lvl : List (RBlock α)) :
    selOf (lvl.map RBlock.red) = (lvl.flatMap fun B => B.sel.flatten).toFinset := by
  simp [selOf, RBlock.red, List.flatMap_map]

theorem rLeveled_levels : ∀ (U : Finset α) (ls : List (List (RBlock α))),
    RLevelsOK U ls → (rLevelSels ls).Nodup → (∀ v ∈ rLevelSels ls, v ∉ U) → RLeveled U ls.flatten
  | _, [], _, _, _ => trivial
  | U, lvl :: rest, hok, hnd, hfr => by
    simp only [rLevelSels, List.flatten_cons, List.flatMap_append] at hnd hfr
    have hnd' := List.nodup_append.1 hnd
    rw [List.flatten_cons, rLeveled_append]
    refine ⟨rLeveled_level U lvl hok.1 hnd'.1 (fun v hv => hfr v (List.mem_append_left _ hv)), ?_⟩
    refine rLeveled_levels (U ∪ selOf (lvl.map RBlock.red)) rest hok.2 hnd'.2.1 (fun v hv => ?_)
    rw [Finset.mem_union, not_or]
    refine ⟨hfr v (List.mem_append_right _ hv), fun hvl => ?_⟩
    rw [selOf_map_red] at hvl
    exact hnd'.2.2 v (List.mem_toFinset.1 hvl) v hv rfl

/-- **Krajíček's levels give a leveled package** (polynomial arguments). -/
theorem RLevelPackage.WF.rLeveled {old : Finset α} {P : RLevelPackage α} (h : P.WF old) :
    RLeveled old P.levels.flatten :=
  rLeveled_levels old P.levels h.1 h.2.1 h.2.2

/-- **Theorem A for packages in Krajíček's level form, polynomial ring.** -/
theorem rawTheoremA_levels (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old)
    (P : RLevelPackage α) (hP : P.WF old) {D : ℕ} (hD : D ≤ 4) :
    rawC old D F P.levels.flatten = rawW D F old :=
  rawTheoremA old hF _ hP.rLeveled hD

/-- **Theorem A, refutation form, for packages in Krajíček's level form.** -/
theorem rawTheoremA_cert_levels (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old)
    (P : RLevelPackage α) (hP : P.WF old) {D : ℕ} (hD : D ≤ 4) (h : ENSCert old F P.levels.flatten D) :
    NSCert old F D :=
  rawTheoremA_cert old hF hP.rLeveled hD h

/-! ## The draft's own definitions of `d_NS` and `d_ENS` -/

theorem vars_list_sum_subset {U : Finset α} : ∀ l : List (RPoly α), (∀ p ∈ l, p.vars ⊆ U) → l.sum.vars ⊆ U
  | [], _ => by rw [List.sum_nil, vars_0]; exact Finset.empty_subset _
  | p :: l, h => by
    rw [List.sum_cons]
    exact (vars_add_subset _ _).trans (Finset.union_subset (h p (List.mem_cons_self ..))
      (vars_list_sum_subset l fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem vars_list_prod_subset {U : Finset α} : ∀ l : List (RPoly α), (∀ p ∈ l, p.vars ⊆ U) → l.prod.vars ⊆ U
  | [], _ => by rw [List.prod_nil, vars_one]; exact Finset.empty_subset _
  | p :: l, h => by
    rw [List.prod_cons]
    exact (vars_mul _ _).trans (Finset.union_subset (h p (List.mem_cons_self ..))
      (vars_list_prod_subset l fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- The companions of a well-formed raw block use only the available variables and its own selectors. -/
theorem RBlock.companions_vars {U : Finset α} {B : RBlock α} (hB : B.WF U) :
    ∀ f ∈ B.companions, f.vars ⊆ U ∪ B.red.selectors := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have hgU : g.vars ⊆ U ∪ B.red.selectors := (hB.args g hg).trans Finset.subset_union_left
  refine (vars_mul _ _).trans (Finset.union_subset hgU ?_)
  refine vars_list_prod_subset _ fun p hp => ?_
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hp
  have hv1 : (1 : RPoly α).vars ⊆ U ∪ B.red.selectors := by rw [vars_one]; exact Finset.empty_subset _
  refine (vars_sub_subset 1 (q := B.selSum u)).trans (Finset.union_subset hv1 ?_)
  refine vars_list_sum_subset _ fun q hq => ?_
  obtain ⟨⟨r, g'⟩, hrg, rfl⟩ := List.mem_map.1 hq
  refine (vars_mul _ _).trans (Finset.union_subset ?_ ((hB.args g' (List.of_mem_zip hrg).2).trans
    Finset.subset_union_left))
  rw [vars_X]
  intro v hv
  rw [Finset.mem_singleton] at hv
  rw [hv]
  refine Finset.mem_union_right _ (List.mem_toFinset.2 ?_)
  have hr : r ∈ B.sel.getD u [] := (List.of_mem_zip hrg).1
  exact B.red.mem_getD_sel_subset u r hr

theorem rawGens_vars : ∀ (U : Finset α) (Bs : List (RBlock α)), RLeveled U Bs →
    ∀ f ∈ rawGens Bs, f.vars ⊆ U ∪ rawSel Bs
  | _, [], _ => by simp [rawGens]
  | U, B :: Bs, h => by
    intro f hf
    simp only [rawGens, List.flatMap_cons, List.mem_append] at hf
    simp only [rawSel, List.map_cons, selOf_cons]
    rcases hf with hf | hf
    · exact (RBlock.companions_vars h.1 f hf).trans (by
        intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)
    · have := rawGens_vars (U ∪ B.red.selectors) Bs h.2 f hf
      exact this.trans (by intro v hv; simp only [rawSel, Finset.mem_union] at hv ⊢; tauto)

/-- **"An extended refutation of degree `D` exists exactly when `1 ∈ C_D(F, E)`"** (draft, "The consequence
space"), with ENS refutations in Krajíček's sense. -/
theorem ensCert_iff (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old) {Bs : List (RBlock α)}
    (hBs : RLeveled old Bs) {D : ℕ} : ENSCert old F Bs D ↔ (1 : Poly α) ∈ rawC old D F Bs := by
  constructor
  · intro h; exact ⟨one_mem_of_nsCert h, Poly.varsIn_one⟩
  · intro h
    refine nsCert_of_one_mem (fun f hf => ?_) h.1
    rcases List.mem_append.1 hf with hf | hf
    · exact (hF f hf).trans Finset.subset_union_left
    · exact rawGens_vars old Bs hBs f hf

/-- The draft's NS refutation: an identity `Σ_f h_f f = 1`, `f` ranging over `F` and the Boolean axioms of `U`, one
multiplier `h_f` over `U` per generator, every product of degree `≤ D`. -/
def NSIdentity (U : Finset α) (F : List (RPoly α)) (D : ℕ) : Prop :=
  ∃ h : RPoly α → RPoly α,
    (∀ f ∈ F.toFinset ∪ U.image boolAx, (h f).vars ⊆ U ∧ (h f * f).totalDegree ≤ D) ∧
    ∑ f ∈ F.toFinset ∪ U.image boolAx, h f * f = 1

theorem list_sum_eq_sum_filter (S : Finset (RPoly α)) (g : RPoly α × RPoly α → RPoly α) :
    ∀ l : List (RPoly α × RPoly α), (∀ x ∈ l, x.2 ∈ S) →
      (l.map g).sum = ∑ f ∈ S, ((l.filter fun x => x.2 = f).map g).sum
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, list_sum_eq_sum_filter S g l fun y hy => h y (List.mem_cons_of_mem _ hy)]
    have hx : x.2 ∈ S := h x (List.mem_cons_self ..)
    simp only [List.filter_cons]
    have : ∀ f ∈ S, ((if decide (x.2 = f) = true then x :: l.filter (fun y => y.2 = f) else
        l.filter (fun y => y.2 = f)).map g).sum =
        (if x.2 = f then g x else 0) + ((l.filter fun y => y.2 = f).map g).sum := by
      intro f _
      by_cases hxf : x.2 = f <;> simp [hxf]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hx]

/-- **The draft's NS refutations are the certificates `NSCert`.** -/
theorem nsIdentity_iff (U : Finset α) (F : List (RPoly α)) (D : ℕ) : NSIdentity U F D ↔ NSCert U F D := by
  constructor
  · rintro ⟨h, hh, hsum⟩
    refine ⟨(F.toFinset ∪ U.image boolAx).toList.map fun f => (h f, f), fun x hx => ?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      rw [Finset.mem_toList] at hf
      refine ⟨?_, (hh f hf).1, (hh f hf).2⟩
      rcases Finset.mem_union.1 hf with hf | hf
      · exact Or.inl (List.mem_toFinset.1 hf)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
        exact Or.inr ⟨v, hv, rfl⟩
    · rw [List.map_map, ← hsum]
      exact Finset.sum_map_toList _ _
  · rintro ⟨l, hl, hsum⟩
    set S := F.toFinset ∪ U.image boolAx
    have hS : ∀ x ∈ l, x.2 ∈ S := by
      intro x hx
      rcases (hl x hx).1 with h | ⟨v, hv, h⟩
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 h)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, hv, h.symm⟩)
    refine ⟨fun f => ((l.filter fun x => x.2 = f).map Prod.fst).sum, fun f _ => ⟨?_, ?_⟩, ?_⟩
    · refine vars_list_sum_subset _ fun p hp => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact (hl x (List.mem_of_mem_filter hx)).2.1
    · have : ∀ l' : List (RPoly α × RPoly α), (∀ x ∈ l', (x.1 * x.2).totalDegree ≤ D ∧ x.2 = f) →
          ((l'.map Prod.fst).sum * f).totalDegree ≤ D := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons x l' ih =>
          rw [List.map_cons, List.sum_cons, add_mul]
          refine (totalDegree_add _ _).trans (max_le ?_ (ih fun y hy => hl' y (List.mem_cons_of_mem _ hy)))
          obtain ⟨h1, h2⟩ := hl' x (List.mem_cons_self ..)
          rw [← h2]; exact h1
      refine this _ fun x hx => ⟨(hl x (List.mem_of_mem_filter hx)).2.2, ?_⟩
      simpa using (List.mem_filter.1 hx).2
    · rw [← hsum, list_sum_eq_sum_filter S (fun x => x.1 * x.2) l hS]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      have hx2 : x.2 = f := by simpa using (List.mem_filter.1 hx).2
      simp [hx2]

/-- `d_NS(F)` exactly as in the draft: the least degree of an identity `Σ_f h_f f = 1` (`⊤` if none). -/
def dNSdraft (old : Finset α) (F : List (RPoly α)) : ℕ∞ := ⨅ (D : ℕ) (_ : NSIdentity old F D), (D : ℕ∞)

/-- `d_ENS(F)` exactly as in the draft: the least `D` at which some complete leveled package puts `1` in
`C_D(F, E)` (`⊤` if none). -/
def dENSdraft (old : Finset α) (F : List (RPoly α)) : ℕ∞ :=
  ⨅ (D : ℕ) (Bs : List (RBlock α)) (_ : RLeveled old Bs ∧ (1 : Poly α) ∈ rawC old D F Bs), (D : ℕ∞)

theorem dNSdraft_eq (old : Finset α) (F : List (RPoly α)) : dNSdraft old F = dNSraw old F := by
  simp only [dNSdraft, dNSraw, nsIdentity_iff]

theorem dENSdraft_eq (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old) :
    dENSdraft old F = dENSraw old F := by
  unfold dENSdraft dENSraw
  congr 1; funext D; congr 1; funext Bs
  apply le_antisymm
  · refine le_iInf fun h => iInf_le_of_le ⟨h.1, (ensCert_iff old hF h.1).1 h.2⟩ le_rfl
  · refine le_iInf fun h => iInf_le_of_le ⟨h.1, (ensCert_iff old hF h.1).2 h.2⟩ le_rfl

/-- **Theorem A, final form, with the draft's own definitions: `d_ENS(F) ≥ min(d_NS(F), 5)`**, where `d_NS` is the
least degree of an identity `Σ_f h_f f = 1` in `F2[x]` (ordinary degree of every product, Boolean axioms available)
and `d_ENS` is the least `D` at which a complete leveled ENS package (Krajíček 2023, Definition 2.1, arbitrary
polynomial arguments, any positive accuracies) puts `1` in `C_D(F, E)`. -/
theorem degree_floor_draft (old : Finset α) {F : List (RPoly α)} (hF : ∀ f ∈ F, f.vars ⊆ old) :
    min (dNSdraft old F) 5 ≤ dENSdraft old F := by
  rw [dNSdraft_eq, dENSdraft_eq old hF]
  exact rawDegree_floor old hF

end ENS

end
