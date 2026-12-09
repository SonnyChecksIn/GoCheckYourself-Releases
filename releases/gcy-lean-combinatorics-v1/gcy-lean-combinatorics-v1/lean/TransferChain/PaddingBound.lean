import RowCount
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Author: Sonny.
   Natural-number division is truncated. No designated-pair condition is
   discarded from Padding; the upper bound forgets it by injection. -/

set_option autoImplicit false

namespace MartysColumn.TransferBound

open Finset
open scoped BigOperators

theorem choose_two_scaled (k : Nat) : 2 * k.choose 2 + k = k^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith

theorem binomial_sum_scaled (k : Nat) :
    6 * (1 + k + k.choose 2 + k.choose 3) = k^3 + 5*k + 6 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 2]
    simp only [Nat.choose_one_right]
    have h2 := choose_two_scaled k
    nlinarith

theorem padding_le_binomial (m : Nat) :
    Fintype.card (Padding (Fin m)) ≤
      1 + (4*m+2) + (4*m+2).choose 2 + (4*m+2).choose 3 := by
  classical
  let s : Finset (Finset (Column (Fin m))) :=
    (range 4).biUnion (fun i => (univ : Finset (Column (Fin m))).powersetCard i)
  let f : Padding (Fin m) → {z // z ∈ s} := fun p =>
    ⟨p.zeros, mem_biUnion.mpr ⟨p.zeros.card, mem_range.mpr (by have := p.small; omega),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    have hz : a.zeros = b.zeros := congrArg Subtype.val h
    cases a; cases b; simp_all
  have h := Fintype.card_le_of_injective f hf
  have hc := card_biUnion_le (s := range 4)
    (t := fun i => (univ : Finset (Column (Fin m))).powersetCard i)
  have hb : s.card ≤ ∑ i ∈ range 4, (Fintype.card (Column (Fin m))).choose i := by
    simpa only [s, card_powersetCard, card_univ] using hc
  simp only [Fintype.card_coe] at h
  have := h.trans hb
  simpa [sum_range_succ, TransferCount.column_count, Nat.choose_zero_right,
    Nat.choose_one_right] using this

theorem padding_bound_cleared (m : Nat) :
    6 * Fintype.card (Padding (Fin m)) ≤ (4*m+2)^3 + 5*(4*m+2) + 6 := by
  have h := padding_le_binomial m
  have he := binomial_sum_scaled (4*m+2)
  omega

theorem padding_bound (m : Nat) :
    Fintype.card (Padding (Fin m)) ≤ ((4*m+2)^3 + 5*(4*m+2) + 6) / 6 := by
  have h := padding_bound_cleared m
  omega

theorem division_convention_equiv (n R k : Nat) :
    (R ≤ n + (k^3 + 8*k + 6)/3) ↔
      3*R ≤ 3*n + k^3 + 8*k + 6 := by omega

theorem row_numerator_div_exact (k : Nat) :
    3 * ((k^3 + 8*k + 6)/3) = k^3 + 8*k + 6 := by
  have h := binomial_sum_scaled k
  omega

theorem lemma2_row_bound (n m : Nat) :
    Fintype.card (Row (Fin n) (Fin m)) =
      n + (4*m+2) + 2 * Fintype.card (Padding (Fin m)) ∧
    Fintype.card (Row (Fin n) (Fin m)) ≤
      n + ((4*m+2)^3 + 8*(4*m+2) + 6)/3 := by
  constructor
  · exact TransferCount.row_count_fin n m
  · rw [TransferCount.row_count_fin]
    have h := padding_bound_cleared m
    omega

theorem lemma2_main (n m : Nat) :
    let k := 4*m+2
    let P := Fintype.card (Padding (Fin m))
    let R := Fintype.card (Row (Fin n) (Fin m))
    Fintype.card (Column (Fin m)) = k ∧
    P ≤ (k^3 + 5*k + 6)/6 ∧ R = n+k+2*P ∧ R ≤ n+(k^3+8*k+6)/3 := by
  exact ⟨by simpa using (TransferCount.column_count (I := Fin m)),
    padding_bound m, (lemma2_row_bound n m).1,
    (lemma2_row_bound n m).2⟩

#print axioms choose_two_scaled
#print axioms binomial_sum_scaled
#print axioms padding_le_binomial
#print axioms padding_bound_cleared
#print axioms padding_bound
#print axioms division_convention_equiv
#print axioms row_numerator_div_exact
#print axioms lemma2_row_bound
#print axioms lemma2_main

end MartysColumn.TransferBound
