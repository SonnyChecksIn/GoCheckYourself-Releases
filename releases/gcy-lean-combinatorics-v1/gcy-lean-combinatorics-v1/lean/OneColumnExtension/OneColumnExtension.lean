import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-
One-column extension.
The construction is the one in hub-row/PROOF.md, section 2.
Side false is A; side true is B. Owned-copy false is unprimed.
Row indices distinguish the two identical copies of every padding vector.
Input uses set clauses; ListedInput additionally checks literal-list syntax.
The two final theorems in each input namespace quantify over every input.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace OneColumnExtension

abbrev BinaryArray (R C : Type) := R → C → Bool

def StrengthThree {R C : Type} (A : BinaryArray R C) : Prop :=
  ∀ c d g, c ≠ d → c ≠ g → d ≠ g → ∀ x y z,
    ∃ r, A r c = x ∧ A r d = y ∧ A r g = z

def AppendColumn {R C : Type} (A : BinaryArray R C) (t : R → Bool) :
    BinaryArray R (Option C) := fun r c => match c with
  | none => t r
  | some c => A r c

def Extends {R C : Type} (A : BinaryArray R C) : Prop :=
  ∃ t, StrengthThree (AppendColumn A t)

def SplitsPairs {R C : Type} (A : BinaryArray R C) (t : R → Bool) : Prop :=
  ∀ c d, c ≠ d → ∀ x y z, ∃ r, A r c = x ∧ A r d = y ∧ t r = z

theorem strength_append_iff {R C : Type} (A : BinaryArray R C) (t : R → Bool) :
    StrengthThree (AppendColumn A t) ↔ StrengthThree A ∧ SplitsPairs A t := by
  constructor
  · intro h
    constructor
    · intro c d g hcd hcg hdg x y z
      exact h (some c) (some d) (some g) (by simpa) (by simpa) (by simpa) x y z
    · intro c d hcd x y z
      exact h (some c) (some d) none (by simpa) (by simp) (by simp) x y z
  · rintro ⟨old, pair⟩ a b c hab hac hbc x y z
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b =>
        cases c with
        | none => exact (hac rfl).elim
        | some c =>
          obtain ⟨r, hb, hc, ht⟩ := pair b c (by simpa using hbc) y z x
          exact ⟨r, ht, hb, hc⟩
    | some a =>
      cases b with
      | none =>
        cases c with
        | none => exact (hbc rfl).elim
        | some c =>
          obtain ⟨r, ha, hc, ht⟩ := pair a c (by simpa using hac) x z y
          exact ⟨r, ha, ht, hc⟩
      | some b =>
        cases c with
        | none => exact pair a b (by simpa using hab) x y z
        | some c =>
          exact old a b c (by simpa using hab) (by simpa using hac)
            (by simpa using hbc) x y z

theorem extends_iff_splits {R C : Type} (A : BinaryArray R C) :
    Extends A ↔ StrengthThree A ∧ ∃ t, SplitsPairs A t := by
  simp only [Extends, strength_append_iff, exists_and_left]

inductive Column (I : Type)
  | root : Bool → Column I
  | owned : Bool → I → Bool → Column I
  deriving DecidableEq, Fintype

namespace Column
variable {I : Type}
def side : Column I → Bool
  | root s => s
  | owned s _ _ => s

def owner : Column I → Option I
  | root _ => none
  | owned _ j _ => some j

@[simp] theorem side_root (s : Bool) : (root s : Column I).side = s := rfl
@[simp] theorem side_owned (s b : Bool) (j : I) : (owned s j b).side = s := rfl
@[simp] theorem owner_root (s : Bool) : (root s : Column I).owner = none := rfl
@[simp] theorem owner_owned (s b : Bool) (j : I) : (owned s j b).owner = some j := rfl
end Column

open Column
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def Designated (c d : Column I) : Prop :=
  (∃ s j b, c = owned s j b ∧ d = owned s j (!b)) ∨
  (c.side ≠ d.side ∧ (c.owner = none ∨ d.owner = none))

noncomputable instance (c d : Column I) : Decidable (Designated c d) :=
  Classical.propDecidable _

theorem designated_symm {c d : Column I} (h : Designated c d) : Designated d c := by
  rcases h with ⟨s,j,b,rfl,rfl⟩ | ⟨hs, ho⟩
  · exact Or.inl ⟨s,j,!b,rfl, by simp⟩
  · exact Or.inr ⟨Ne.symm hs, ho.symm⟩

theorem designated_ne {c d : Column I} (h : Designated c d) : c ≠ d := by
  rcases h with ⟨s,j,b,rfl,rfl⟩ | ⟨hs, ho⟩
  · cases b <;> simp
  · intro he; exact hs (congrArg side he)

structure Padding (I : Type) [DecidableEq I] where
  zeros : Finset (Column I)
  small : zeros.card ≤ 3
  independent : ∀ c ∈ zeros, ∀ d ∈ zeros, ¬ Designated c d

inductive Row (V I : Type) [DecidableEq I]
  | hub : Column I → Row V I
  | vertex : V → Row V I
  | padding : Padding I → Bool → Row V I

variable (clauses : I → Finset V)

def Zero : Row V I → Column I → Prop
  | .hub g, c => g.side ≠ c.side ∨ g = c
  | .vertex v, c => ∃ j, c.owner = some j ∧ v ∈ clauses j
  | .padding p _, c => c ∈ p.zeros

noncomputable def HubArray : BinaryArray (Row V I) (Column I) := by
  classical
  exact fun r c => if Zero clauses r c then false else true

@[simp] theorem entry_false (r : Row V I) (c : Column I) :
    HubArray clauses r c = false ↔ Zero clauses r c := by
  classical
  simp [HubArray]

@[simp] theorem entry_true (r : Row V I) (c : Column I) :
    HubArray clauses r c = true ↔ ¬ Zero clauses r c := by
  classical
  simp [HubArray]

def Satisfiable : Prop :=
  ∃ s : V → Bool, ∀ j, (∃ v ∈ clauses j, s v = false) ∧
    (∃ v ∈ clauses j, s v = true)

end OneColumnExtension

namespace OneColumnExtension
open Column
variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable (clauses : I → Finset V)

theorem hub_clause_class (s b : Bool) (j : I) (g : Column I) :
    (Zero clauses (.hub g) (owned s j b) ∧
     Zero clauses (.hub g) (owned s j (!b))) ↔ g.side ≠ s := by
  simp only [Zero, side_owned]
  constructor
  · rintro ⟨h, h'⟩
    rcases h with hs | rfl
    · exact hs
    · rcases h' with hs | he
      · exact hs
      · cases b <;> simp at he
  · intro hs; exact ⟨Or.inl hs, Or.inl hs⟩

theorem variable_clause_class (s b : Bool) (j : I) (v : V) :
    (Zero clauses (.vertex v) (owned s j b) ∧
     Zero clauses (.vertex v) (owned s j (!b))) ↔ v ∈ clauses j := by
  simp [Zero]

theorem padding_excluded (c d : Column I) (h : Designated c d) (p : Padding I)
    (b : Bool) : ¬ (Zero clauses (.padding p b) c ∧ Zero clauses (.padding p b) d) := by
  rintro ⟨hc, hd⟩
  exact p.independent c hc d hd h

theorem clause_class (s b : Bool) (j : I) (r : Row V I) :
    (Zero clauses r (owned s j b) ∧ Zero clauses r (owned s j (!b))) ↔
      (∃ v, r = .vertex v ∧ v ∈ clauses j) ∨
      (∃ g, r = .hub g ∧ g.side ≠ s) := by
  cases r with
  | hub g => simpa using hub_clause_class clauses s b j g
  | vertex v => simpa using variable_clause_class clauses s b j v
  | padding p q =>
    constructor
    · intro h
      exact (padding_excluded clauses _ _ (Or.inl ⟨s,j,b,rfl,rfl⟩) p q h).elim
    · rintro (⟨v,hv,_⟩ | ⟨g,hg,_⟩)
      · cases hv
      · cases hg

theorem hub_link_class (c d g : Column I) (hs : c.side ≠ d.side) :
    (Zero clauses (.hub g) c ∧ Zero clauses (.hub g) d) ↔ g = c ∨ g = d := by
  simp only [Zero]
  constructor
  · rintro ⟨hc, hd⟩
    rcases hc with hc | hc
    · rcases hd with hd | hd
      · have : c.side = d.side := by
          cases hgc : g.side <;> cases hcc : c.side <;> cases hdc : d.side <;> simp_all
        exact (hs this).elim
      · exact Or.inr hd
    · exact Or.inl hc
  · rintro (rfl | rfl)
    · exact ⟨Or.inr rfl, Or.inl hs⟩
    · exact ⟨Or.inl (Ne.symm hs), Or.inr rfl⟩

theorem link_class (c d : Column I) (hs : c.side ≠ d.side)
    (ho : c.owner = none ∨ d.owner = none) (r : Row V I) :
    (Zero clauses r c ∧ Zero clauses r d) ↔ r = .hub c ∨ r = .hub d := by
  cases r with
  | hub g => simpa using hub_link_class clauses c d g hs
  | vertex v =>
    simp only [Zero]
    constructor
    · rintro ⟨⟨i, hi, _⟩, ⟨j, hj, _⟩⟩
      rcases ho with ho | ho <;> simp_all
    · intro h; cases h <;> contradiction
  | padding p b =>
    constructor
    · intro h
      exact (padding_excluded clauses c d (Or.inr ⟨hs, ho⟩) p b h).elim
    · intro h; cases h <;> contradiction

theorem other_hub [Nonempty I] (s : Bool) (g : Column I) :
    ∃ h : Column I, h.side = s ∧ h ≠ g := by
  obtain ⟨j⟩ := ‹Nonempty I›
  by_cases he : (owned s j false : Column I) = g
  · refine ⟨owned s j true, rfl, ?_⟩
    rw [← he]; simp
  · exact ⟨owned s j false, rfl, he⟩

theorem clause_nonempty (three : ∀ j, (clauses j).card = 3) (j : I) :
    ∃ v, v ∈ clauses j := by
  have h : (clauses j).Nonempty := Finset.card_pos.mp (by rw [three]; decide)
  exact h

theorem distinct_clause_witness (three : ∀ j, (clauses j).card = 3)
    (distinct : Function.Injective clauses) {i j : I} (hne : i ≠ j) :
    ∃ v, v ∈ clauses j ∧ v ∉ clauses i := by
  by_contra h
  have hs : clauses j ⊆ clauses i := by
    intro v hv
    by_contra hn
    exact h ⟨v,hv,hn⟩
  have he : clauses j = clauses i :=
    Finset.eq_of_subset_of_card_le hs (by rw [three, three])
  exact hne (distinct he).symm

theorem outside_owner (s b : Bool) (j : I) (g : Column I)
    (hs : g.side = s) (hc : g ≠ owned s j b) (hd : g ≠ owned s j (!b)) :
    g.owner ≠ some j := by
  cases g with
  | root t => simp
  | owned t i a =>
    simp only [side_owned] at hs
    subst t
    intro he
    simp only [owner_owned, Option.some.injEq] at he
    subst i
    cases a <;> cases b <;> simp_all

end OneColumnExtension


namespace OneColumnExtension
open Column
variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable (clauses : I → Finset V)

theorem variable_outside (three : ∀ j, (clauses j).card = 3)
    (distinct : Function.Injective clauses) (s b : Bool) (j : I) (g : Column I)
    (hs : g.side = s) (hc : g ≠ owned s j b) (hd : g ≠ owned s j (!b)) :
    ∃ v, v ∈ clauses j ∧ ¬ Zero clauses (.vertex v) g := by
  cases g with
  | root t =>
    obtain ⟨v,hv⟩ := clause_nonempty clauses three j
    exact ⟨v,hv,by simp [Zero]⟩
  | owned t i a =>
    have hne : i ≠ j := by
      intro he
      subst i
      have ht : t = s := hs
      subst t
      cases a <;> cases b <;> simp_all
    obtain ⟨v,hv,hn⟩ := distinct_clause_witness clauses three distinct hne
    exact ⟨v,hv,by simpa [Zero] using hn⟩

theorem clause_outside [Nonempty I] (three : ∀ j, (clauses j).card = 3)
    (distinct : Function.Injective clauses) (s b : Bool) (j : I) (g : Column I)
    (hc : g ≠ owned s j b) (hd : g ≠ owned s j (!b)) (z : Bool) :
    ∃ r : Row V I, Zero clauses r (owned s j b) ∧
      Zero clauses r (owned s j (!b)) ∧ HubArray clauses r g = z := by
  by_cases hs : g.side = s
  · cases z with
    | false =>
      refine ⟨.hub (root (!s)), ?_, ?_, ?_⟩
      all_goals cases s <;> simp_all [Zero]
    | true =>
      obtain ⟨v,hv,hn⟩ := variable_outside clauses three distinct s b j g hs hc hd
      exact ⟨.vertex v, by simpa [Zero] using hv, by simpa [Zero] using hv,
        (entry_true clauses _ _).mpr hn⟩
  · cases z with
    | false =>
      refine ⟨.hub g, Or.inl hs, Or.inl hs, ?_⟩
      simp [Zero]
    | true =>
      obtain ⟨h,hh,hne⟩ := other_hub g.side g
      refine ⟨.hub h, Or.inl (by simpa [hh] using hs),
        Or.inl (by simpa [hh] using hs), ?_⟩
      simp [Zero, hh, hne]

theorem link_outside (c d g : Column I) (hs : c.side ≠ d.side)
    (ho : c.owner = none ∨ d.owner = none) (hc : g ≠ c) (hd : g ≠ d) (z : Bool) :
    ∃ r : Row V I, Zero clauses r c ∧ Zero clauses r d ∧ HubArray clauses r g = z := by
  have hc0 : Zero clauses (.hub c) c ∧ Zero clauses (.hub c) d :=
    (link_class clauses c d hs ho _).mpr (Or.inl rfl)
  have hd0 : Zero clauses (.hub d) c ∧ Zero clauses (.hub d) d :=
    (link_class clauses c d hs ho _).mpr (Or.inr rfl)
  have opposite : Zero clauses (.hub c) g ↔ ¬ Zero clauses (.hub d) g := by
    simp only [Zero, Ne.symm hc, Ne.symm hd, or_false]
    cases hcs : c.side <;> cases hds : d.side <;> cases hgs : g.side <;> simp_all
  by_cases hz : Zero clauses (.hub c) g
  · have hn := opposite.mp hz
    cases z
    · exact ⟨.hub c,hc0.1,hc0.2,(entry_false clauses _ _).mpr hz⟩
    · exact ⟨.hub d,hd0.1,hd0.2,(entry_true clauses _ _).mpr hn⟩
  · have hp : Zero clauses (.hub d) g := by
      by_contra hn
      exact hz (opposite.mpr hn)
    cases z
    · exact ⟨.hub d,hd0.1,hd0.2,(entry_false clauses _ _).mpr hp⟩
    · exact ⟨.hub c,hc0.1,hc0.2,(entry_true clauses _ _).mpr hz⟩

theorem designated_outside [Nonempty I] (three : ∀ j, (clauses j).card = 3)
    (distinct : Function.Injective clauses) (c d g : Column I) (h : Designated c d)
    (hc : g ≠ c) (hd : g ≠ d) (z : Bool) :
    ∃ r : Row V I, Zero clauses r c ∧ Zero clauses r d ∧ HubArray clauses r g = z := by
  rcases h with ⟨s,j,b,rfl,rfl⟩ | ⟨hs,ho⟩
  · exact clause_outside clauses three distinct s b j g hc hd z
  · exact link_outside clauses c d g hs ho hc hd z

end OneColumnExtension

namespace OneColumnExtension
open Column
variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable (clauses : I → Finset V)

noncomputable def ZeroSet (c d g : Column I) (x y z : Bool) : Finset (Column I) := by
  classical
  exact ({c,d,g} : Finset (Column I)).filter
    (fun a => (if a = c then x else if a = d then y else z) = false)

theorem zeroSet_small (c d g : Column I) (x y z : Bool) :
    (ZeroSet c d g x y z).card ≤ 3 := by
  classical
  unfold ZeroSet
  apply le_trans (Finset.card_filter_le _ _)
  have h1 := Finset.card_insert_le c ({d,g} : Finset (Column I))
  have h2 := Finset.card_insert_le d ({g} : Finset (Column I))
  simp only [Finset.card_singleton] at h2
  omega

theorem zeroSet_independent (c d g : Column I) (hcd : c ≠ d) (hcg : c ≠ g)
    (hdg : d ≠ g) (x y z : Bool)
    (ncd : ¬ (x = false ∧ y = false ∧ Designated c d))
    (ncg : ¬ (x = false ∧ z = false ∧ Designated c g))
    (ndg : ¬ (y = false ∧ z = false ∧ Designated d g)) :
    ∀ a ∈ ZeroSet c d g x y z, ∀ b ∈ ZeroSet c d g x y z, ¬ Designated a b := by
  classical
  intro a ha b hb hab
  simp only [ZeroSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ⟨ha,ha0⟩
  rcases hb with ⟨hb,hb0⟩
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> subst a <;> subst b
  all_goals simp [Ne.symm hcd, Ne.symm hcg, Ne.symm hdg] at ha0 hb0
  all_goals first
    | exact (designated_ne hab) rfl
    | exact ncd ⟨ha0,hb0,hab⟩
    | exact ncg ⟨ha0,hb0,hab⟩
    | exact ndg ⟨ha0,hb0,hab⟩
    | exact ncd ⟨hb0,ha0,designated_symm hab⟩
    | exact ncg ⟨hb0,ha0,designated_symm hab⟩
    | exact ndg ⟨hb0,ha0,designated_symm hab⟩

theorem padding_triple (c d g : Column I) (hcd : c ≠ d) (hcg : c ≠ g)
    (hdg : d ≠ g) (x y z : Bool)
    (ncd : ¬ (x = false ∧ y = false ∧ Designated c d))
    (ncg : ¬ (x = false ∧ z = false ∧ Designated c g))
    (ndg : ¬ (y = false ∧ z = false ∧ Designated d g)) :
    ∃ r : Row V I, HubArray clauses r c = x ∧ HubArray clauses r d = y ∧
      HubArray clauses r g = z := by
  classical
  let p : Padding I := ⟨ZeroSet c d g x y z, zeroSet_small c d g x y z,
    zeroSet_independent c d g hcd hcg hdg x y z ncd ncg ndg⟩
  refine ⟨.padding p false, ?_, ?_, ?_⟩
  all_goals cases x <;> cases y <;> cases z <;>
    simp [HubArray, Zero, p, ZeroSet, hcd, hcg, hdg, Ne.symm hcd, Ne.symm hcg, Ne.symm hdg]

theorem hub_strength [Nonempty I] (three : ∀ j, (clauses j).card = 3)
    (distinct : Function.Injective clauses) : StrengthThree (HubArray clauses) := by
  intro c d g hcd hcg hdg x y z
  by_cases cd : x = false ∧ y = false ∧ Designated c d
  · obtain ⟨r,hc,hd,hg⟩ := designated_outside clauses three distinct c d g cd.2.2
      (Ne.symm hcg) (Ne.symm hdg) z
    exact ⟨r, cd.1 ▸ (entry_false clauses _ _).mpr hc,
      cd.2.1 ▸ (entry_false clauses _ _).mpr hd, hg⟩
  by_cases cg : x = false ∧ z = false ∧ Designated c g
  · obtain ⟨r,hc,hg,hd⟩ := designated_outside clauses three distinct c g d cg.2.2
      (Ne.symm hcd) hdg y
    exact ⟨r, cg.1 ▸ (entry_false clauses _ _).mpr hc, hd,
      cg.2.1 ▸ (entry_false clauses _ _).mpr hg⟩
  by_cases dg : y = false ∧ z = false ∧ Designated d g
  · obtain ⟨r,hd,hg,hc⟩ := designated_outside clauses three distinct d g c dg.2.2 hcd hcg x
    exact ⟨r, hc, dg.1 ▸ (entry_false clauses _ _).mpr hd,
      dg.2.1 ▸ (entry_false clauses _ _).mpr hg⟩
  exact padding_triple clauses c d g hcd hcg hdg x y z cd cg dg

end OneColumnExtension

namespace OneColumnExtension
open Column
variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable (clauses : I → Finset V)

noncomputable def PairZeroSet (c d : Column I) (x y : Bool) : Finset (Column I) := by
  classical
  exact ({c,d} : Finset (Column I)).filter (fun a => (if a = c then x else y) = false)

theorem pairZeroSet_small (c d : Column I) (x y : Bool) :
    (PairZeroSet c d x y).card ≤ 3 := by
  classical
  unfold PairZeroSet
  apply le_trans (Finset.card_filter_le _ _)
  have h := Finset.card_insert_le c ({d} : Finset (Column I))
  simp only [Finset.card_singleton] at h
  omega

theorem pairZeroSet_independent (c d : Column I) (hcd : c ≠ d) (x y : Bool)
    (hn : ¬ (x = false ∧ y = false ∧ Designated c d)) :
    ∀ a ∈ PairZeroSet c d x y, ∀ b ∈ PairZeroSet c d x y, ¬ Designated a b := by
  classical
  intro a ha b hb hab
  simp only [PairZeroSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ⟨ha,ha0⟩
  rcases hb with ⟨hb,hb0⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a <;> subst b
  all_goals simp [Ne.symm hcd] at ha0 hb0
  all_goals first
    | exact (designated_ne hab) rfl
    | exact hn ⟨ha0,hb0,hab⟩
    | exact hn ⟨hb0,ha0,designated_symm hab⟩

theorem pair_padding (c d : Column I) (hcd : c ≠ d) (x y : Bool)
    (hn : ¬ (x = false ∧ y = false ∧ Designated c d)) :
    ∃ p : Padding I, ∀ b, HubArray clauses (.padding p b) c = x ∧
      HubArray clauses (.padding p b) d = y := by
  classical
  let p : Padding I := ⟨PairZeroSet c d x y, pairZeroSet_small c d x y,
    pairZeroSet_independent c d hcd x y hn⟩
  refine ⟨p, fun b => ⟨?_,?_⟩⟩
  all_goals cases x <;> cases y <;>
    simp [HubArray, Zero, p, PairZeroSet, hcd, Ne.symm hcd]

def ExtensionColour (s : V → Bool) : Row V I → Bool
  | .hub g => g.side
  | .vertex v => s v
  | .padding _ b => b

theorem satisfying_colour_splits (s : V → Bool)
    (sat : ∀ j, (∃ v ∈ clauses j, s v = false) ∧ (∃ v ∈ clauses j, s v = true)) :
    SplitsPairs (HubArray clauses) (ExtensionColour s) := by
  intro c d hcd x y z
  by_cases h : x = false ∧ y = false ∧ Designated c d
  · rcases h with ⟨rfl,rfl,⟨a,j,b,rfl,rfl⟩ | ⟨hs,ho⟩⟩
    · have hz : ∃ v ∈ clauses j, s v = z := by
        cases z
        · exact (sat j).1
        · exact (sat j).2
      obtain ⟨v,hv,hz⟩ := hz
      exact ⟨.vertex v, by simpa [Zero] using hv, by simpa [Zero] using hv, hz⟩
    · by_cases hc : c.side = z
      · have hp := (link_class clauses c d hs ho (.hub c)).mpr (Or.inl rfl)
        exact ⟨.hub c,(entry_false clauses _ _).mpr hp.1,
          (entry_false clauses _ _).mpr hp.2,hc⟩
      · have hd : d.side = z := by
          cases hcs : c.side <;> cases hds : d.side <;> cases z <;> simp_all
        have hp := (link_class clauses c d hs ho (.hub d)).mpr (Or.inr rfl)
        exact ⟨.hub d,(entry_false clauses _ _).mpr hp.1,
          (entry_false clauses _ _).mpr hp.2,hd⟩
  · obtain ⟨p,hp⟩ := pair_padding clauses c d hcd x y h
    exact ⟨.padding p z,(hp z).1,(hp z).2,rfl⟩

theorem link_colours_differ (t : Row V I → Bool) (split : SplitsPairs (HubArray clauses) t)
    (c d : Column I) (hs : c.side ≠ d.side) (ho : c.owner = none ∨ d.owner = none) :
    t (.hub c) ≠ t (.hub d) := by
  intro he
  obtain ⟨r,hc,hd,ht⟩ := split c d (by intro e; exact hs (congrArg side e))
    false false (!(t (.hub c)))
  have hp := (link_class clauses c d hs ho r).mp
    ⟨(entry_false clauses _ _).mp hc,(entry_false clauses _ _).mp hd⟩
  rcases hp with rfl | rfl
  · exact (Bool.not_eq_self _).mp ht.symm
  · exact (Bool.not_eq_self _).mp (he.trans ht).symm

theorem hub_frame (t : Row V I → Bool) (split : SplitsPairs (HubArray clauses) t)
    (g : Column I) : t (.hub g) = if g.side then !(t (.hub (root false)))
      else t (.hub (root false)) := by
  have roots := link_colours_differ clauses t split (root false) (root true)
    (by simp) (Or.inl rfl)
  have links := link_colours_differ clauses t split g (root (!g.side))
    (by cases g.side <;> simp) (Or.inr rfl)
  cases hs : g.side <;> cases h0 : t (.hub (root false)) <;>
    cases h1 : t (.hub (root true)) <;> cases hg : t (.hub g) <;> simp_all

theorem splitting_colour_satisfies (t : Row V I → Bool)
    (split : SplitsPairs (HubArray clauses) t) :
    ∀ j, (∃ v ∈ clauses j, t (.vertex v) = false) ∧
      (∃ v ∈ clauses j, t (.vertex v) = true) := by
  intro j
  let a := t (.hub (root false))
  have find (side : Bool) (colour : Bool)
      (hne : colour ≠ (if side then a else !a)) :
      ∃ v ∈ clauses j, t (.vertex v) = colour := by
    obtain ⟨r,hc,hd,ht⟩ := split (owned side j false) (owned side j true)
      (by simp) false false colour
    have hp := (clause_class clauses side false j r).mp
      ⟨(entry_false clauses _ _).mp hc,(entry_false clauses _ _).mp hd⟩
    rcases hp with ⟨v,rfl,hv⟩ | ⟨g,rfl,hg⟩
    · exact ⟨v,hv,ht⟩
    · have hf := hub_frame clauses t split g
      have flip : ∀ u v : Bool, u ≠ v → u = !v := by decide
      have hside : g.side = !side := flip _ _ hg
      rw [hside] at hf
      cases side <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hne hf
      all_goals exact (hne (ht.symm.trans hf)).elim
  cases ha : a
  · exact ⟨find false false (by simp [ha]), find true true (by simp [ha])⟩
  · exact ⟨find true false (by simp [ha]), find false true (by simp [ha])⟩

theorem hub_extends_iff [Nonempty I] (three : ∀ j, (clauses j).card = 3)
    (distinct : Function.Injective clauses) : Extends (HubArray clauses) ↔ Satisfiable clauses := by
  rw [extends_iff_splits]
  constructor
  · rintro ⟨_,t,ht⟩
    exact ⟨fun v => t (.vertex v), splitting_colour_satisfies clauses t ht⟩
  · rintro ⟨s,hs⟩
    exact ⟨hub_strength clauses three distinct,ExtensionColour s,satisfying_colour_splits clauses s hs⟩

end OneColumnExtension


namespace OneColumnExtension

noncomputable instance {I : Type} [DecidableEq I] [Fintype I] : Fintype (Padding I) :=
  Fintype.ofInjective Padding.zeros (by
    intro a b h
    cases a; cases b
    simp_all)

noncomputable instance {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] :
    Fintype (Row V I) :=
  Fintype.ofInjective
    (fun r : Row V I => match r with
      | .hub g => (Sum.inl g : Column I ⊕ (V ⊕ (Padding I × Bool)))
      | .vertex v => Sum.inr (Sum.inl v)
      | .padding p b => Sum.inr (Sum.inr (p,b)))
    (by intro a b h; cases a <;> cases b <;> simp_all)

structure FiniteArray where
  Rows : Type
  Cols : Type
  finiteRows : Fintype Rows
  finiteCols : Fintype Cols
  entry : BinaryArray Rows Cols

attribute [instance] FiniteArray.finiteRows FiniteArray.finiteCols

def FiniteArray.Strong (A : FiniteArray) : Prop := StrengthThree A.entry
def FiniteArray.Extendible (A : FiniteArray) : Prop := Extends A.entry

def Cube : BinaryArray (Fin 3 → Bool) (Fin 3) := fun r c => r c

def Parity (r : Fin 3 → Bool) : Bool := (r 0 ^^ r 1) ^^ r 2

def OddParity : BinaryArray (Fin 3 → Bool) (Fin 4) := fun r c =>
  if c = 0 then r 0 else if c = 1 then r 1 else if c = 2 then r 2 else !(Parity r)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cube_strength : StrengthThree Cube := by
  intro c d g hcd hcg hdg x y z
  refine ⟨fun a => if a = c then x else if a = d then y else z, ?_, ?_, ?_⟩
  · simp [Cube]
  · simp [Cube, Ne.symm hcd]
  · simp [Cube, Ne.symm hcg, Ne.symm hdg]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cube_extends : Extends Cube := by
  apply (extends_iff_splits Cube).mpr
  refine ⟨cube_strength, Parity, ?_⟩
  intro c d hcd x y z
  fin_cases c <;> fin_cases d
  all_goals first | exact (hcd rfl).elim | skip
  all_goals cases x <;> cases y <;> cases z <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem oddParity_strength : StrengthThree OddParity := by
  intro c d g hcd hcg hdg x y z
  fin_cases c <;> fin_cases d <;> fin_cases g
  all_goals first
    | exact (hcd rfl).elim
    | exact (hcg rfl).elim
    | exact (hdg rfl).elim
    | skip
  all_goals cases x <;> cases y <;> cases z <;> decide

theorem two_row_class_different {R C : Type} (A : BinaryArray R C) (t : R → Bool)
    (split : SplitsPairs A t) (c d : C) (hcd : c ≠ d) (p q : R)
    (cover : ∀ r, A r c = false → A r d = false → r = p ∨ r = q) : t p ≠ t q := by
  intro he
  obtain ⟨r,hc,hd,ht⟩ := split c d hcd false false (!(t p))
  rcases cover r hc hd with rfl | rfl
  · exact (Bool.not_eq_self _).mp ht.symm
  · exact (Bool.not_eq_self _).mp (he.trans ht).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem oddParity_not_extends : ¬ Extends OddParity := by
  intro h
  obtain ⟨_, t, ht⟩ := (extends_iff_splits OddParity).mp h
  let p : Fin 3 → Bool := ![false,false,false]
  let q : Fin 3 → Bool := ![false,false,true]
  let r : Fin 3 → Bool := ![false,true,false]
  have hpq := two_row_class_different OddParity t ht 0 1 (by decide) p q (by decide)
  have hpr := two_row_class_different OddParity t ht 0 2 (by decide) p r (by decide)
  have hqr := two_row_class_different OddParity t ht 0 3 (by decide) q r (by decide)
  have triangle : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by decide
  exact triangle (t p) (t q) (t r) hpq hpr hqr

def cubeArray : FiniteArray := ⟨Fin 3 → Bool, Fin 3, inferInstance, inferInstance, Cube⟩
def oddParityArray : FiniteArray := ⟨Fin 3 → Bool, Fin 4, inferInstance, inferInstance, OddParity⟩

end OneColumnExtension

namespace OneColumnExtension

structure Input where
  variableCount : Nat
  clauses : List (Finset (Fin variableCount))

namespace Input

def WellFormed (H : Input) : Prop := ∀ c ∈ H.clauses, c.card = 3

def Unique (H : Input) : Finset (Finset (Fin H.variableCount)) := H.clauses.toFinset

def Active (H : Input) : Finset (Fin H.variableCount) := H.Unique.biUnion id

abbrev Clause (H : Input) := {c // c ∈ H.Unique}
abbrev Variable (H : Input) := {v // v ∈ H.Active}

def Cleaned (H : Input) (j : H.Clause) : Finset H.Variable :=
  j.val.subtype (fun v => v ∈ H.Active)

theorem active_of_clause (H : Input) (j : H.Clause) (v : Fin H.variableCount)
    (hv : v ∈ j.val) : v ∈ H.Active := by
  exact Finset.mem_biUnion.mpr ⟨j.val,j.property,hv⟩

theorem cleaned_three (H : Input) (hw : H.WellFormed) (j : H.Clause) :
    (H.Cleaned j).card = 3 := by
  rw [Cleaned, Finset.card_subtype,
    Finset.filter_eq_self.mpr (fun v hv => H.active_of_clause j v hv)]
  exact hw j.val (List.mem_toFinset.mp j.property)

theorem cleaned_distinct (H : Input) : Function.Injective H.Cleaned := by
  intro i j he
  apply Subtype.ext
  have hi := Finset.subtype_map_of_mem (fun v hv => H.active_of_clause i v hv)
  have hj := Finset.subtype_map_of_mem (fun v hv => H.active_of_clause j v hv)
  exact hi.symm.trans ((congrArg (Finset.map (Function.Embedding.subtype
    (fun v => v ∈ H.Active))) he).trans hj)

theorem clause_nonempty (H : Input) (hn : H.clauses ≠ []) : Nonempty H.Clause := by
  cases he : H.clauses with
  | nil => exact (hn he).elim
  | cons c cs => exact ⟨⟨c,by simp [Unique,he]⟩⟩

def HasColouring (H : Input) : Prop :=
  ∃ s : Fin H.variableCount → Bool, ∀ c ∈ H.clauses,
    (∃ v ∈ c, s v = false) ∧ (∃ v ∈ c, s v = true)

def SourceSatisfiable (H : Input) : Prop := H.WellFormed ∧ H.HasColouring

theorem cleaned_satisfiable_iff (H : Input) : Satisfiable H.Cleaned ↔ H.HasColouring := by
  classical
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨fun v => if hv : v ∈ H.Active then s ⟨v,hv⟩ else false, ?_⟩
    intro c hc
    let j : H.Clause := ⟨c,List.mem_toFinset.mpr hc⟩
    constructor
    · obtain ⟨v,hv,ht⟩ := (hs j).1
      exact ⟨v.val,Finset.mem_subtype.mp hv,by simpa [v.property] using ht⟩
    · obtain ⟨v,hv,ht⟩ := (hs j).2
      exact ⟨v.val,Finset.mem_subtype.mp hv,by simpa [v.property] using ht⟩
  · rintro ⟨s,hs⟩
    refine ⟨fun v => s v.val, ?_⟩
    intro j
    have hc : j.val ∈ H.clauses := List.mem_toFinset.mp j.property
    constructor
    · obtain ⟨v,hv,ht⟩ := (hs j.val hc).1
      exact ⟨⟨v,H.active_of_clause j v hv⟩,Finset.mem_subtype.mpr hv,ht⟩
    · obtain ⟨v,hv,ht⟩ := (hs j.val hc).2
      exact ⟨⟨v,H.active_of_clause j v hv⟩,Finset.mem_subtype.mpr hv,ht⟩

theorem empty_source_satisfiable (H : Input) (he : H.clauses = []) : H.SourceSatisfiable := by
  exact ⟨by simp [WellFormed,he], ⟨fun _ => false,by simp [he]⟩⟩

noncomputable def Hub (H : Input) : FiniteArray :=
  ⟨Row H.Variable H.Clause, Column H.Clause, inferInstance, inferInstance, HubArray H.Cleaned⟩

noncomputable def Output (H : Input) : FiniteArray := by
  classical
  exact if H.WellFormed then (if H.clauses = [] then cubeArray else H.Hub) else oddParityArray

theorem output_strength (H : Input) : StrengthThree H.Output.entry := by
  classical
  change H.Output.Strong
  unfold Output
  split_ifs with hw hn
  · exact cube_strength
  · have := H.clause_nonempty hn
    exact hub_strength H.Cleaned (H.cleaned_three hw) H.cleaned_distinct
  · exact oddParity_strength

theorem output_extends_iff (H : Input) : Extends H.Output.entry ↔ H.SourceSatisfiable := by
  classical
  change H.Output.Extendible ↔ H.SourceSatisfiable
  unfold Output
  split_ifs with hw hn
  · constructor
    · intro _; exact H.empty_source_satisfiable hn
    · intro _; exact cube_extends
  · have := H.clause_nonempty hn
    change Extends (HubArray H.Cleaned) ↔ H.SourceSatisfiable
    rw [hub_extends_iff H.Cleaned (H.cleaned_three hw) H.cleaned_distinct,
      H.cleaned_satisfiable_iff]
    exact ⟨fun hs => ⟨hw,hs⟩,fun hs => hs.2⟩
  · constructor
    · intro h; exact (oddParity_not_extends h).elim
    · intro h; exact (hw h.1).elim

end Input
end OneColumnExtension


namespace OneColumnExtension

structure ListedInput where
  variableCount : Nat
  clauses : List (List (Fin variableCount))

namespace ListedInput

def WellFormed (H : ListedInput) : Prop :=
  ∀ c ∈ H.clauses, c.length = 3 ∧ c.Nodup

abbrev ToSets (H : ListedInput) : Input := ⟨H.variableCount,H.clauses.map List.toFinset⟩

def HasColouring (H : ListedInput) : Prop :=
  ∃ s : Fin H.variableCount → Bool, ∀ c ∈ H.clauses,
    (∃ v ∈ c, s v = false) ∧ (∃ v ∈ c, s v = true)

def SourceSatisfiable (H : ListedInput) : Prop := H.WellFormed ∧ H.HasColouring

theorem toSets_wellFormed (H : ListedInput) (hw : H.WellFormed) : H.ToSets.WellFormed := by
  change ∀ c ∈ H.clauses.map List.toFinset, c.card = 3
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  rw [List.toFinset_card_of_nodup (hw q hq).2]
  exact (hw q hq).1

theorem toSets_colouring_iff (H : ListedInput) : H.ToSets.HasColouring ↔ H.HasColouring := by
  unfold Input.HasColouring HasColouring
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,fun c hc => ?_⟩
    have hp := hs c.toFinset (List.mem_map.mpr ⟨c,hc,rfl⟩)
    simpa only [List.mem_toFinset] using hp
  · rintro ⟨s,hs⟩
    refine ⟨s,fun c hc => ?_⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    simpa only [List.mem_toFinset] using hs q hq

noncomputable def Output (H : ListedInput) : FiniteArray := by
  classical
  exact if H.WellFormed then H.ToSets.Output else oddParityArray

theorem output_strength (H : ListedInput) : StrengthThree H.Output.entry := by
  classical
  change H.Output.Strong
  unfold Output
  split_ifs
  · exact H.ToSets.output_strength
  · exact oddParity_strength

theorem output_extends_iff (H : ListedInput) : Extends H.Output.entry ↔ H.SourceSatisfiable := by
  classical
  change H.Output.Extendible ↔ H.SourceSatisfiable
  unfold Output
  split_ifs with hw
  · change Extends H.ToSets.Output.entry ↔ H.SourceSatisfiable
    rw [H.ToSets.output_extends_iff]
    constructor
    · intro h
      exact ⟨hw,H.toSets_colouring_iff.mp h.2⟩
    · intro h
      exact ⟨H.toSets_wellFormed hw,H.toSets_colouring_iff.mpr h.2⟩
  · constructor
    · intro h; exact (oddParity_not_extends h).elim
    · intro h; exact (hw h.1).elim

end ListedInput

theorem padding_copies_distinct {V I : Type} [DecidableEq I] (p : Padding I) :
    (Row.padding p false : Row V I) ≠ Row.padding p true := by simp

theorem padding_copies_identical {V I : Type} [DecidableEq V] [DecidableEq I]
    (clauses : I → Finset V) (p : Padding I) :
    HubArray clauses (Row.padding p false) = HubArray clauses (Row.padding p true) := rfl

end OneColumnExtension



