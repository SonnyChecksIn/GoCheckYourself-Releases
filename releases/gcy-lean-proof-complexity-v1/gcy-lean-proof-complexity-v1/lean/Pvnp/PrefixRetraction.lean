import Pvnp.BooleanQuotient
import Pvnp.OrdinaryRank
import Mathlib.Algebra.BigOperators.Fin

/- Finitely many blocks, each with m+1 arguments, in the Boolean quotient. -/
namespace Pvnp
noncomputable section
open scoped Classical
open Finset MvPolynomial

def prefixR {σ : Type*} (A : ℕ → BoolQ σ) (j : ℕ) : BoolQ σ :=
  ∏ l ∈ Finset.range j, (1 + A l)

theorem prefix_telescoping {σ : Type*} (A : ℕ → BoolQ σ) (t : ℕ) :
    (∑ j ∈ Finset.range t, prefixR A j * A j) = 1 + prefixR A t := by
  induction t with
  | zero => simpa [prefixR] using (quotient_add_self (1 : BoolQ σ)).symm
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    unfold prefixR
    rw [Finset.prod_range_succ]
    ring

theorem prefix_absorption {σ : Type*} (A : ℕ → BoolQ σ) (i j : ℕ) (h : i ≤ j) :
    prefixR A i * prefixR A j = prefixR A j := by
  have hs : Finset.range i ⊆ Finset.range j := Finset.range_mono h
  have he := Finset.prod_sdiff (f := fun l => 1 + A l) hs
  let e := ∏ l ∈ Finset.range j \ Finset.range i, (1 + A l)
  have hp : e * prefixR A i = prefixR A j := he
  calc
    prefixR A i * prefixR A j = e * (prefixR A i * prefixR A i) := by rw [← hp]; ring
    _ = e * prefixR A i := by rw [quotient_square]
    _ = prefixR A j := hp

theorem prefix_multiply {σ : Type*} (A : ℕ → BoolQ σ) (i j : ℕ) :
    prefixR A i * prefixR A j = prefixR A (max i j) := by
  rcases le_total i j with h | h
  · rw [max_eq_right h]
    exact prefix_absorption A i j h
  · rw [max_eq_left h, mul_comm]
    exact prefix_absorption A j i h

theorem selector_subset_collapse {σ : Type*} {m : ℕ} (A : ℕ → BoolQ σ)
    (J : Finset (Fin (m+1))) :
    (∏ j ∈ J, prefixR A j.val) = prefixR A (J.sup Fin.val) := by
  induction J using Finset.induction_on with
  | empty => simp [prefixR]
  | @insert j J hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.sup_insert]
    exact prefix_multiply A j.val (J.sup Fin.val)

abbrev FullVar (n k m : ℕ) := Fin n ⊕ (Fin k × Fin (m+1))
def retainedEmbed {n k m : ℕ} : BoolQ (Fin n) →ₐ[ZMod 2] BoolQ (FullVar n k m) :=
  quotientEvalAlg (fun i => qvar (Sum.inl i))
def prefixRetract {n k m : ℕ} (A : Fin k → ℕ → Poly n) :
    BoolQ (FullVar n k m) →ₐ[ZMod 2] BoolQ (Fin n) :=
  quotientEvalAlg (fun v => match v with
    | Sum.inl i => qvar i
    | Sum.inr (c,j) => prefixR (fun l => qmk (Fin n) (A c l)) j.val)

theorem retract_retained {n k m : ℕ} (A : Fin k → ℕ → Poly n) (x : BoolQ (Fin n)) :
    prefixRetract (m := m) A (retainedEmbed (k := k) (m := m) x) = x := by
  have h : (prefixRetract (m := m) A).toRingHom.comp
      (retainedEmbed (n := n) (k := k) (m := m)).toRingHom = RingHom.id _ := by
    apply quotient_hom_ext
    · intro a
      change quotientEval _ (quotientEval _ (qmk (Fin n) (C a))) = _
      rw [quotient_eval_coefficient, quotient_eval_coefficient]
      rfl
    · intro i
      change quotientEval _ (quotientEval _ (qvar i)) = qvar i
      rw [quotient_eval_variable, quotient_eval_variable]
  exact RingHom.congr_fun h x

def selected {n k m : ℕ} (A : Fin k → ℕ → Poly n) (c : Fin k) : BoolQ (FullVar n k m) :=
  ∑ j : Fin (m+1), qvar (Sum.inr (c,j)) * retainedEmbed (qmk (Fin n) (A c j.val))
def companion {n k m : ℕ} (A : Fin k → ℕ → Poly n) (c : Fin k) (j : Fin (m+1)) :
    BoolQ (FullVar n k m) := retainedEmbed (qmk (Fin n) (A c j.val)) * (1 + selected A c)

theorem retract_selected {n k m : ℕ} (A : Fin k → ℕ → Poly n) (c : Fin k) :
    prefixRetract (m := m) A (selected (m := m) A c) =
      1 + prefixR (fun l => qmk (Fin n) (A c l)) (m+1) := by
  unfold selected
  rw [map_sum]
  simp only [map_mul, retract_retained]
  have hv (j : Fin (m+1)) : prefixRetract (m := m) A (qvar (Sum.inr (c,j))) =
      prefixR (fun l => qmk (Fin n) (A c l)) j.val := quotient_eval_variable _ _
  simp_rw [hv]
  calc
    (∑ j : Fin (m+1), prefixR (fun l => qmk (Fin n) (A c l)) j.val * qmk (Fin n) (A c j.val)) =
        ∑ j ∈ Finset.range (m+1), prefixR (fun l => qmk (Fin n) (A c l)) j * qmk (Fin n) (A c j) :=
      Fin.sum_univ_eq_sum_range
        (fun j : ℕ => prefixR (fun l => qmk (Fin n) (A c l)) j * qmk (Fin n) (A c j)) (m+1)
    _ = _ := prefix_telescoping _ _

theorem retract_companion {n k m : ℕ} (A : Fin k → ℕ → Poly n)
    (c : Fin k) (j : Fin (m+1)) : prefixRetract A (companion A c j) = 0 := by
  unfold companion
  rw [map_mul, map_add, map_one, retract_retained, retract_selected]
  have hcancel : (1 : BoolQ (Fin n)) + (1 + prefixR (fun l => qmk (Fin n) (A c l)) (m+1)) =
      prefixR (fun l => qmk (Fin n) (A c l)) (m+1) := by
    rw [← add_assoc, quotient_add_self, zero_add]
  rw [hcancel]
  have hj : j.val ∈ Finset.range (m+1) := Finset.mem_range.mpr j.isLt
  have hp := Finset.mul_prod_erase (Finset.range (m+1))
    (fun l => (1 : BoolQ (Fin n)) + qmk (Fin n) (A c l)) hj
  unfold prefixR
  rw [← hp, ← mul_assoc, mul_add, mul_one, quotient_square, quotient_add_self, zero_mul]

end
end Pvnp
