import CenteredBridge
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Ring.GeomSum

                                                                                         
set_option autoImplicit false
open scoped BigOperators
namespace GeneratingCountsV3
open PowerSeries
abbrev BoundedTuple (q L t : Nat) :=
  {v : Fin q → Fin L // (∑ i, (v i).val)=t}

noncomputable def intervalSeries (L : Nat) : PowerSeries Int :=
  ∑ i : Fin L, X^i.val

theorem interval_power (q L : Nat) :
    intervalSeries L ^ q =
      ∑ v : Fin q → Fin L, (X : PowerSeries Int)^(∑ i, (v i).val) := by
  unfold intervalSeries
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Finset.prod_pow_eq_pow_sum]

theorem coeff_interval_power (q L t : Nat) :
    coeff t (intervalSeries L ^ q)=(Fintype.card (BoundedTuple q L t) : Int) := by
  rw [interval_power]
  simp only [map_sum, coeff_X_pow]
  rw [Fintype.card_subtype]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro v hv
  simp [eq_comm]

theorem interval_geometric (L : Nat) :
    intervalSeries L = (1-X^L)*(mk 1 : PowerSeries Int) := by
  have h : intervalSeries L*(1-X)=1-X^L := by
    unfold intervalSeries
    rw [Fin.sum_univ_eq_sum_range (fun i : Nat => (X : PowerSeries Int)^i)]
    exact geom_sum_mul_neg _ _
  calc
    intervalSeries L = intervalSeries L*((mk 1 : PowerSeries Int)*(1-X)) := by
      rw [mk_one_mul_one_sub_eq_one, mul_one]
    _ = (intervalSeries L*(1-X))*(mk 1 : PowerSeries Int) := by ring
    _ = _ := by rw [h]

theorem interval_power_geometric (q L : Nat) :
    intervalSeries L ^ q = (1-X^L)^q*(mk 1 : PowerSeries Int)^q := by
  rw [interval_geometric,mul_pow]

theorem interval_fifth (L : Nat) :
    intervalSeries L ^ 5 = (1-X^L)^5*(mk fun n => (Nat.choose (4+n) 4 : Int)) := by
  rw [interval_power_geometric,mk_one_pow_eq_mk_choose_add Int 4]

#print axioms interval_power
#print axioms coeff_interval_power
#print axioms interval_geometric
#print axioms interval_power_geometric
#print axioms interval_fifth
end GeneratingCountsV3
