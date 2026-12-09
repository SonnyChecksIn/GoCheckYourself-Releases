import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/- Finite squarefree moment algebra. -/
namespace Pvnp
open Finset

abbrev F2 := ZMod 2
abbrev Moments (n : ℕ) := Finset (Fin n) → F2
def point {n : ℕ} (M : Moments n) (i : Fin n) : F2 := M {i}
def evalMoment {n : ℕ} (M : Moments n) (J : Finset (Fin n)) : F2 :=
  ∏ i ∈ J, point M i
abbrev Columns (n d : ℕ) := {J : Finset (Fin n) // J.Nonempty ∧ J.card < d}
def defectMatrix {n d : ℕ} (M : Moments n) : Matrix (Fin n) (Columns n d) F2 :=
  fun i J => M (insert i J.val) - point M i * M J.val

theorem minimum_defect {n d : ℕ} (M : Moments n) (h0 : M ∅ = 1)
    (hex : ∃ J, J.card ≤ d ∧ M J ≠ evalMoment M J) :
    ∃ I, 2 ≤ I.card ∧ I.card ≤ d ∧ M I ≠ evalMoment M I ∧
      ∀ J, J.card < I.card → M J = evalMoment M J := by
  classical
  let P := fun r => ∃ J : Finset (Fin n), J.card = r ∧ r ≤ d ∧ M J ≠ evalMoment M J
  have hp : ∃ r, P r := by
    obtain ⟨J, hJ, hd⟩ := hex
    exact ⟨J.card, J, rfl, hJ, hd⟩
  obtain ⟨I, hI, hId, hbad⟩ := Nat.find_spec hp
  have hmin : ∀ J, J.card < I.card → M J = evalMoment M J := by
    intro J hj
    by_contra h
    have := Nat.find_min' hp (show P J.card from ⟨J, rfl, by omega, h⟩)
    omega
  have htwo : 2 ≤ I.card := by
    by_contra h
    have hc : I.card ≤ 1 := by omega
    have huniq := Finset.card_le_one.mp hc
    by_cases he : I = ∅
    · exact hbad (by simpa [he, evalMoment] using h0)
    · have hn := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨i,hi⟩ := hn
      have heq : I = {i} := by
        ext j
        constructor
        · intro hj
          simpa using huniq j hj i hi
        · intro hj
          simpa using (Finset.mem_singleton.mp hj) ▸ hi
      exact hbad (by simp [heq, evalMoment, point])
  exact ⟨I, htwo, by omega, hbad, hmin⟩

def complementaryColumn {n d : ℕ} (I : Finset (Fin n)) (h2 : 2 ≤ I.card)
    (hd : I.card ≤ d) (j : I) : Columns n d :=
  ⟨I.erase j.val, by
    have hc : (I.erase j.val).card = I.card - 1 := Finset.card_erase_of_mem j.property
    constructor
    · exact Finset.card_pos.mp (by omega)
    · omega⟩

theorem complementary_identity {n d : ℕ} (M : Moments n) (I : Finset (Fin n))
    (h2 : 2 ≤ I.card) (hd : I.card ≤ d) (hbad : M I ≠ evalMoment M I)
    (hmin : ∀ J, J.card < I.card → M J = evalMoment M J) :
    (defectMatrix (d := d) M).submatrix Subtype.val (complementaryColumn I h2 hd) =
      (1 : Matrix I I F2) := by
  classical
  have hbool (a : F2) : a * a = a := by fin_cases a <;> rfl
  have hnonzero (a : F2) (h : a ≠ 0) : a = 1 := by
    fin_cases a
    · exact (h rfl).elim
    · rfl
  ext i j
  have hc : (I.erase j.val).card < I.card := Finset.card_erase_lt_of_mem j.property
  have hm := hmin (I.erase j.val) hc
  by_cases hij : i = j
  · subst j
    simp only [Matrix.submatrix_apply, defectMatrix, complementaryColumn,
      Finset.insert_erase i.property, Matrix.one_apply_eq]
    rw [hm]
    have hp : point M i.val * evalMoment M (I.erase i.val) = evalMoment M I := by
      exact Finset.mul_prod_erase I (point M) i.property
    rw [hp]
    exact hnonzero _ (sub_ne_zero.mpr hbad)
  · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hi : i.val ∈ I.erase j.val := by simp [hv, i.property]
    simp only [Matrix.submatrix_apply, defectMatrix, complementaryColumn,
      Finset.insert_eq_of_mem hi, Matrix.one_apply_ne hij]
    rw [hm]
    have hp : evalMoment M (I.erase j.val) =
        point M i.val * ∏ x ∈ (I.erase j.val).erase i.val, point M x :=
      (Finset.mul_prod_erase _ _ hi).symm
    rw [hp, ← mul_assoc, hbool]
    exact sub_self _

theorem rank_from_minimum_defect {n d : ℕ} (M : Moments n) (I : Finset (Fin n))
    (h2 : 2 ≤ I.card) (hd : I.card ≤ d) (hbad : M I ≠ evalMoment M I)
    (hmin : ∀ J, J.card < I.card → M J = evalMoment M J) :
    I.card ≤ (defectMatrix (d := d) M).rank := by
  have hm := Matrix.rank_submatrix_le (defectMatrix (d := d) M)
    (Subtype.val : I → Fin n) (complementaryColumn I h2 hd)
  rw [complementary_identity M I h2 hd hbad hmin, Matrix.rank_one] at hm
  simpa using hm

theorem all_degree_moment_rank {n d : ℕ} (M : Moments n) (h0 : M ∅ = 1)
    (hex : ∃ J, J.card ≤ d ∧ M J ≠ evalMoment M J) :
    ∃ I, ∃ h2 : 2 ≤ I.card, ∃ hd : I.card ≤ d,
      (defectMatrix (d := d) M).submatrix Subtype.val (complementaryColumn I h2 hd) =
        (1 : Matrix I I F2) ∧ I.card ≤ (defectMatrix (d := d) M).rank := by
  obtain ⟨I,h2,hd,hbad,hmin⟩ := minimum_defect M h0 hex
  exact ⟨I,h2,hd,complementary_identity M I h2 hd hbad hmin,
    rank_from_minimum_defect M I h2 hd hbad hmin⟩

end Pvnp
