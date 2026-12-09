import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
namespace ParityCost
open scoped BigOperators

def NoSmallDependency {C V : Type} [DecidableEq C] [AddCommGroup V]
    (h : C → V) : Prop :=
  ∀ s : Finset C, s.card ≤ 4 → (∑ i ∈ s, h i) = 0 → s = ∅

theorem short_sums_injective {C V : Type} [DecidableEq C] [AddCommGroup V]
    (h : C → V) (two : ∀ v : V, v+v=0) (hind : NoSmallDependency h)
    {s t : Finset C} (hs : s.card ≤ 2) (ht : t.card ≤ 2)
    (he : (∑ i ∈ s, h i) = ∑ i ∈ t, h i) : s = t := by
  have hd : (∑ i ∈ s \ t, h i) = ∑ i ∈ t \ s, h i :=
    Finset.sum_sdiff_eq_sum_sdiff_iff.mpr he
  have hdis : Disjoint (s \ t) (t \ s) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_sdiff] at hi hj
    exact hi.2 hj.1
  have hcard : ((s \ t) ∪ (t \ s)).card ≤ 4 := by
    have h0 := Finset.card_union_le (s \ t) (t \ s)
    have h1 := Finset.card_le_card (show s \ t ⊆ s from Finset.sdiff_subset)
    have h2 := Finset.card_le_card (show t \ s ⊆ t from Finset.sdiff_subset)
    omega
  have hzero : (∑ i ∈ (s \ t) ∪ (t \ s), h i) = 0 := by
    rw [Finset.sum_union hdis,hd]
    exact two _
  have hempty := hind _ hcard hzero
  obtain ⟨h0,h1⟩ := Finset.union_eq_empty.mp hempty
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0)
    (Finset.sdiff_eq_empty_iff_subset.mp h1)

def ShortSets (k : Nat) : Finset (Finset (Fin k)) :=
  (Finset.univ.powersetCard 0 ∪ Finset.univ.powersetCard 1) ∪ Finset.univ.powersetCard 2

theorem short_sets_card (k : Nat) : (ShortSets k).card = 1+k+k.choose 2 := by
  have dis (a b : Nat) (hab : a ≠ b) :
      Disjoint ((Finset.univ : Finset (Fin k)).powersetCard a) (Finset.univ.powersetCard b) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    have h0 := (Finset.mem_powersetCard.mp hs).2
    have h1 := (Finset.mem_powersetCard.mp ht).2
    exact hab (h0.symm.trans h1)
  have d01 := dis 0 1 (by decide)
  have d02 := dis 0 2 (by decide)
  have d12 := dis 1 2 (by decide)
  simp only [ShortSets,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02,d12⟩),
    Finset.card_union_of_disjoint d01,Finset.card_powersetCard,Finset.card_univ,
    Fintype.card_fin,Nat.choose_zero_right,Nat.choose_one_right]

theorem full_linear_block_bound {k d : Nat} (h : Fin k → (Fin d → ZMod 2))
    (hind : NoSmallDependency h) : 1+k+k.choose 2 ≤ 2^d := by
  classical
  let f : {s // s ∈ ShortSets k} → (Fin d → ZMod 2) := fun s => ∑ i ∈ s.val, h i
  have hi : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    have size : ∀ s ∈ ShortSets k, s.card ≤ 2 := by
      intro s hs
      simp only [ShortSets,Finset.mem_union,Finset.mem_powersetCard] at hs
      rcases hs with (h0 | h1) | h2 <;> omega
    apply short_sums_injective h ?_ hind (size _ s.property) (size _ t.property) he
    intro v
    ext i
    exact CharTwo.add_self_eq_zero (v i)
  have hc := Fintype.card_le_of_injective f hi
  simpa [Fintype.card_coe,short_sets_card] using hc

theorem width_345_requires_65536 {d : Nat} (h : Fin 345 → (Fin d → ZMod 2))
    (hind : NoSmallDependency h) : 65536 ≤ 2^d := by
  have hcount := full_linear_block_bound h hind
  norm_num [Nat.choose_two_right] at hcount
  have hd : 16 ≤ d := by
    by_contra hn
    have hle : d ≤ 15 := by omega
    have hp : 2^d ≤ 2^15 := Nat.pow_le_pow_right (by decide) hle
    norm_num at hp
    omega
  have hp : 2^16 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  norm_num at hp ⊢
  exact hp

#print axioms short_sums_injective
#print axioms short_sets_card
#print axioms full_linear_block_bound
#print axioms width_345_requires_65536
end ParityCost
