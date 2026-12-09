import TheoremA.Block

/-!
# Theorem A (the degree-five floor) for complete leveled ENS packages over F2

24 October 2026.

* `Leveled old Bs` : the blocks, in list order, are well formed (Krajíček 2023, Definition 2.1) relative to the
  original variables and the selectors of the earlier blocks; `LevelPackage.WF` is Krajíček's stratification into
  levels, and `LevelPackage.WF.leveled` shows that listing the levels in order gives a `Leveled` package.
* `theoremA_lists` : the draft's step 2 (reverse-level induction), for any companion lists (complete, incomplete,
  or with larger charges).
* `theoremA` : **Theorem A.** `C_D(F, E) = R_D(F)` for every `D ≤ 4`, every base `F` in the original variables and
  every complete leveled package `E`.
* `hasExtRefutation_iff`, `dNS`, `dENS`, `degree_floor` : **`d_ENS(F) ≥ min(d_NS(F), 5)`**, with degrees in `ℕ∞`
  (`⊤` when no refutation exists), and `dENS_le_dNS`.
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α]

/-! ## Selectors of a list of blocks -/

/-- The selectors of a list of blocks. -/
def selOf (Bs : List (Block α)) : Finset α := (Bs.flatMap fun B => B.sel.flatten).toFinset

@[simp] theorem selOf_nil : selOf ([] : List (Block α)) = ∅ := rfl

theorem selOf_cons (B : Block α) (Bs : List (Block α)) : selOf (B :: Bs) = B.selectors ∪ selOf Bs := by
  simp [selOf, Block.selectors, List.toFinset_append]

theorem selOf_singleton (B : Block α) : selOf [B] = B.selectors := by
  simp [selOf, Block.selectors]

theorem selOf_append (Bs Cs : List (Block α)) : selOf (Bs ++ Cs) = selOf Bs ∪ selOf Cs := by
  simp [selOf, List.flatMap_append, List.toFinset_append]

theorem Package.sel_eq_selOf (E : Package α) : E.sel = selOf E.blocks := rfl

/-! ## Leveled packages -/

/-- Blocks with companion lists, leveled in list order. -/
def LeveledL : Finset α → List (Block α × List (Gen α)) → Prop
  | _, [] => True
  | U, (B, L) :: rest => B.WF U ∧ CompanionList B L ∧ LeveledL (U ∪ B.selectors) rest

/-- **A leveled package** (in list order): every block is well formed relative to the original variables and the
selectors of the blocks before it. -/
def Leveled : Finset α → List (Block α) → Prop
  | _, [] => True
  | U, B :: Bs => B.WF U ∧ Leveled (U ∪ B.selectors) Bs

theorem leveled_iff_leveledL : ∀ (U : Finset α) (Bs : List (Block α)),
    Leveled U Bs ↔ LeveledL U (Bs.map fun B => (B, B.companions))
  | _, [] => by simp [Leveled, LeveledL]
  | U, B :: Bs => by
    simp only [Leveled, LeveledL, List.map_cons, leveled_iff_leveledL (U ∪ B.selectors) Bs]
    exact ⟨fun h => ⟨h.1, companionList_companions B, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem leveledL_append_single : ∀ (U : Finset α) (ps : List (Block α × List (Gen α))) (B : Block α)
    (L : List (Gen α)),
    LeveledL U (ps ++ [(B, L)]) ↔ LeveledL U ps ∧ B.WF (U ∪ selOf (ps.map Prod.fst)) ∧ CompanionList B L
  | U, [], B, L => by simp [LeveledL]
  | U, (B', L') :: ps, B, L => by
    simp only [List.cons_append, LeveledL, List.map_cons, selOf_cons,
      leveledL_append_single (U ∪ B'.selectors) ps B L, Finset.union_assoc]
    tauto

theorem leveledL_varsIn : ∀ (U : Finset α) (ps : List (Block α × List (Gen α))), LeveledL U ps →
    ∀ e ∈ ps.flatMap Prod.snd, e.poly.VarsIn (U ∪ selOf (ps.map Prod.fst))
  | _, [], _ => by simp
  | U, (B, L) :: ps, h => by
    intro e he
    rw [List.flatMap_cons, List.mem_append] at he
    simp only [List.map_cons, selOf_cons]
    rcases he with he | he
    · exact (CompanionList.varsIn h.1 h.2.1 e he).mono (by
        intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)
    · have := leveledL_varsIn (U ∪ B.selectors) ps h.2.2 e he
      exact this.mono (by intro v hv; simp only [Finset.mem_union] at hv ⊢; tauto)

/-! ## The reverse-level induction (draft, step 2) -/

/-- **Theorem A for lists of blocks with companion lists.** For a base `F` in the original variables (any charges),
blocks leveled in list order with companion lists `L_B` (complete, incomplete, or with larger charges), and
`D ≤ 4`: every old-only element of the extended row space lies in `R_D(F)`. -/
theorem theoremA_lists (old : Finset α) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old) {D : ℕ}
    (hD : D ≤ 4) (ps : List (Block α × List (Gen α))) (hps : LeveledL old ps) {p : Poly α}
    (hp : p ∈ W D (F ++ ps.flatMap Prod.snd) (old ∪ selOf (ps.map Prod.fst))) (hpU : p.VarsIn old) :
    p ∈ R old D F := by
  induction ps using List.reverseRecOn generalizing p with
  | nil => simpa [R] using hp
  | append_singleton ps x ih =>
    obtain ⟨B, L⟩ := x
    rw [leveledL_append_single] at hps
    obtain ⟨hps, hB, hL⟩ := hps
    set U := old ∪ selOf (ps.map Prod.fst) with hU
    have hG : ∀ f ∈ F ++ ps.flatMap Prod.snd, f.poly.VarsIn U := by
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact (hF f hf).mono Finset.subset_union_left
      · exact leveledL_varsIn old ps hps f hf
    have hp' : p ∈ W D ((F ++ ps.flatMap Prod.snd) ++ L) (U ∪ B.selectors) := by
      simpa [List.flatMap_append, List.map_append, selOf_append, selOf_singleton, Finset.union_assoc, hU] using hp
    exact ih hps (oneBlock hG hB hL hD hp' (hpU.mono Finset.subset_union_left)) hpU

/-- **Theorem A (degree-four preservation).** For every base system `F` in the original variables `old` (with any
charges), every complete leveled ENS package `E` over F2, and every budget `D ≤ 4`: `C_D(F, E) = R_D(F)`. -/
theorem theoremA (old : Finset α) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old) (E : Package α)
    (hE : Leveled old E.blocks) {D : ℕ} (hD : D ≤ 4) : C old D F E = R old D F := by
  refine le_antisymm ?_ (R_le_C old D hF E)
  intro p hp
  have hps := (leveled_iff_leveledL old E.blocks).1 hE
  refine theoremA_lists old hF hD _ hps ?_ hp.2
  have h1 : (E.blocks.map fun B => (B, B.companions)).flatMap Prod.snd = E.gens := by
    simp [Package.gens, List.flatMap_map]
  have h2 : (E.blocks.map fun B => (B, B.companions)).map Prod.fst = E.blocks := by
    simp [List.map_map, Function.comp_def]
  rw [h1, h2, ← Package.sel_eq_selOf]
  exact hp.1

/-- `C_D(F, E) ≤ R_D(F)` for incomplete lists: any sub-list of the companions, with any larger charges (draft,
step 9). -/
theorem theoremA_sublists (old : Finset α) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old) {D : ℕ}
    (hD : D ≤ 4) (ps : List (Block α × List (Gen α))) (hps : LeveledL old ps) :
    W D (F ++ ps.flatMap Prod.snd) (old ∪ selOf (ps.map Prod.fst)) ⊓ A old ≤ R old D F :=
  fun _ hp => theoremA_lists old hF hD ps hps hp.1 hp.2

/-! ## The degree floor -/

/-- At budget `D ≤ 4` an extended refutation exists iff an ordinary one does. -/
theorem hasExtRefutation_iff (old : Finset α) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (E : Package α) (hE : Leveled old E.blocks) {D : ℕ} (hD : D ≤ 4) :
    HasExtRefutation old D F E ↔ (1 : Poly α) ∈ R old D F := by
  rw [HasExtRefutation, theoremA old hF E hE hD]

/-- `d_NS(F)`: the least `D` with `1 ∈ R_D(F)` (`⊤` if there is none). -/
def dNS (old : Finset α) (F : List (Gen α)) : ℕ∞ :=
  ⨅ (D : ℕ) (_ : (1 : Poly α) ∈ R old D F), (D : ℕ∞)

/-- `d_ENS(F)`: the least `D` such that some complete leveled package `E` puts `1` in `C_D(F, E)`
(`⊤` if there is none). -/
def dENS (old : Finset α) (F : List (Gen α)) : ℕ∞ :=
  ⨅ (D : ℕ) (E : Package α) (_ : Leveled old E.blocks ∧ HasExtRefutation old D F E), (D : ℕ∞)

/-- **The degree-five floor: `d_ENS(F) ≥ min(d_NS(F), 5)`.** -/
theorem degree_floor (old : Finset α) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old) :
    min (dNS old F) 5 ≤ dENS old F := by
  refine le_iInf fun D => le_iInf fun E => le_iInf fun hDE => ?_
  by_cases hD : D ≤ 4
  · have h1 : (1 : Poly α) ∈ R old D F := (hasExtRefutation_iff old hF E hDE.1 hD).1 hDE.2
    exact (min_le_left _ _).trans (iInf₂_le D h1)
  · refine (min_le_right _ _).trans ?_
    exact_mod_cast (by omega : 5 ≤ D)

/-- The empty package is leveled, so `d_ENS(F) ≤ d_NS(F)`. -/
theorem dENS_le_dNS (old : Finset α) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old) :
    dENS old F ≤ dNS old F := by
  refine le_iInf fun D => le_iInf fun h1 => ?_
  refine iInf_le_of_le D (iInf_le_of_le Package.empty (iInf_le_of_le ⟨trivial, ?_⟩ le_rfl))
  rw [HasExtRefutation, R_eq_Wext_empty] at *
  exact (R_le_C old D hF Package.empty) (by rwa [R_eq_Wext_empty])

/-- **Theorem A in degree form**: if `F` has no ordinary refutation of degree `≤ 4`, no complete leveled package
gives one. -/
theorem no_ext_refutation_le_four (old : Finset α) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hNS : ∀ D ≤ 4, (1 : Poly α) ∉ R old D F) (E : Package α) (hE : Leveled old E.blocks) :
    ∀ D ≤ 4, ¬ HasExtRefutation old D F E :=
  fun D hD h => hNS D hD ((hasExtRefutation_iff old hF E hE hD).1 h)

/-! ## Krajíček's stratification into levels -/

/-- A package given by its levels `E_1, …, E_ℓ` (Krajíček 2023, Definition 2.1(2)); each level is a list of blocks,
and each block carries all of its companions. -/
structure LevelPackage (α : Type*) [DecidableEq α] where
  levels : List (List (Block α))

/-- All selectors of a list of levels, as a list. -/
def levelSels (ls : List (List (Block α))) : List α := ls.flatten.flatMap fun B => B.sel.flatten

/-- The level conditions: in each level every block has accuracy `≥ 1` and one selector per argument in every
row, and its arguments use only the variables `U` (original variables and selectors of the earlier levels). -/
def LevelsOK : Finset α → List (List (Block α)) → Prop
  | _, [] => True
  | U, lvl :: rest => (∀ B ∈ lvl, 1 ≤ B.h ∧ (∀ l ∈ B.sel, l.length = B.args.length) ∧ ∀ g ∈ B.args, g.VarsIn U) ∧
      LevelsOK (U ∪ selOf lvl) rest

/-- Krajíček's definition: the level conditions, and all selectors of the package are pairwise distinct new
variables (not original variables). -/
def LevelPackage.WF (old : Finset α) (P : LevelPackage α) : Prop :=
  LevelsOK old P.levels ∧ (levelSels P.levels).Nodup ∧ ∀ v ∈ levelSels P.levels, v ∉ old

/-- The package obtained by listing the levels in order. -/
def LevelPackage.toPackage (P : LevelPackage α) : Package α := ⟨P.levels.flatten⟩

theorem leveled_append : ∀ (U : Finset α) (Bs Cs : List (Block α)),
    Leveled U (Bs ++ Cs) ↔ Leveled U Bs ∧ Leveled (U ∪ selOf Bs) Cs
  | U, [], Cs => by simp [Leveled]
  | U, B :: Bs, Cs => by
    simp only [List.cons_append, Leveled, leveled_append (U ∪ B.selectors) Bs Cs, selOf_cons,
      Finset.union_assoc, and_assoc]

/-- One level is leveled in list order. -/
theorem leveled_level : ∀ (V : Finset α) (lvl : List (Block α)),
    (∀ B ∈ lvl, 1 ≤ B.h ∧ (∀ l ∈ B.sel, l.length = B.args.length) ∧ ∀ g ∈ B.args, g.VarsIn V) →
    (lvl.flatMap fun B => B.sel.flatten).Nodup → (∀ v ∈ lvl.flatMap fun B => B.sel.flatten, v ∉ V) →
    Leveled V lvl
  | _, [], _, _, _ => trivial
  | V, B :: rest, hB, hnd, hfr => by
    rw [List.flatMap_cons] at hnd hfr
    have hnd' := List.nodup_append.1 hnd
    refine ⟨⟨(hB B (List.mem_cons_self ..)).1, (hB B (List.mem_cons_self ..)).2.1, hnd'.1,
      fun v hv => hfr v (List.mem_append_left _ hv), (hB B (List.mem_cons_self ..)).2.2⟩, ?_⟩
    refine leveled_level (V ∪ B.selectors) rest (fun C hC => ?_) hnd'.2.1 (fun v hv => ?_)
    · obtain ⟨h1, h2, h3⟩ := hB C (List.mem_cons_of_mem _ hC)
      exact ⟨h1, h2, fun g hg => (h3 g hg).mono Finset.subset_union_left⟩
    · rw [Finset.mem_union, not_or]
      refine ⟨hfr v (List.mem_append_right _ hv), fun hvB => ?_⟩
      exact hnd'.2.2 v (List.mem_toFinset.1 hvB) v hv rfl

theorem leveled_levels : ∀ (U : Finset α) (ls : List (List (Block α))),
    LevelsOK U ls → (levelSels ls).Nodup → (∀ v ∈ levelSels ls, v ∉ U) → Leveled U ls.flatten
  | _, [], _, _, _ => trivial
  | U, lvl :: rest, hok, hnd, hfr => by
    simp only [levelSels, List.flatten_cons, List.flatMap_append] at hnd hfr
    have hnd' := List.nodup_append.1 hnd
    rw [List.flatten_cons, leveled_append]
    refine ⟨leveled_level U lvl hok.1 hnd'.1 (fun v hv => hfr v (List.mem_append_left _ hv)), ?_⟩
    refine leveled_levels (U ∪ selOf lvl) rest hok.2 hnd'.2.1 (fun v hv => ?_)
    rw [Finset.mem_union, not_or]
    refine ⟨hfr v (List.mem_append_right _ hv), fun hvl => ?_⟩
    exact hnd'.2.2 v (List.mem_toFinset.1 hvl) v hv rfl

/-- **Krajíček's levels give a leveled package.** -/
theorem LevelPackage.WF.leveled {old : Finset α} {P : LevelPackage α} (h : P.WF old) :
    Leveled old P.toPackage.blocks :=
  leveled_levels old P.levels h.1 h.2.1 h.2.2

/-- **Theorem A for packages in Krajíček's level form.** -/
theorem theoremA_levels (old : Finset α) {F : List (Gen α)} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (P : LevelPackage α) (hP : P.WF old) {D : ℕ} (hD : D ≤ 4) : C old D F P.toPackage = R old D F :=
  theoremA old hF P.toPackage hP.leveled hD

end ENS

end
