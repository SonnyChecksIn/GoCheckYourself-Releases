import ArraysLean.Core
import Mathlib.Data.Fintype.BigOperators

namespace ArraysLean

/- Normalize at r0 and delete that coordinate: complements have the same image. -/
def normalized {R C : Type*} (M : R → C → Bool) (r0 : R)
    (j : C) : {r : R // r ≠ r0} → Bool :=
  fun r => Bool.xor (M r j) (M r0 j)

theorem normalized_injective {R C : Type*} (M : R → C → Bool) (r0 : R)
    (hM : Strength M 2) : Function.Injective (normalized M r0) := by
  classical
  intro i j hij
  by_contra hne
  have hS : ({i, j} : Finset C).card = 2 := by simp [hne]
  obtain ⟨r, hr⟩ := hM {i, j} hS
    (fun z => if z = j then !(M r0 j) else M r0 i)
  have hi : M r i = M r0 i := by simpa [hne] using hr i (by simp)
  have hj : M r j = !(M r0 j) := by simpa using hr j (by simp)
  have hn : r ≠ r0 := by
    intro he
    subst r
    have hnot : ∀ b : Bool, b ≠ !b := by decide
    exact hnot _ hj
  have he := congrFun hij ⟨r, hn⟩
  simp only [normalized, hi, hj] at he
  cases hb : M r0 i <;> cases hc : M r0 j <;> simp [hb, hc] at he

theorem width_bound {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → Bool) (r0 : R) (hM : Strength M 2) :
    Fintype.card C ≤ 2 ^ (Fintype.card R - 1) := by
  classical
  have h := Fintype.card_le_of_injective (normalized M r0)
    (normalized_injective M r0 hM)
  have hc : Fintype.card {r : R // r ≠ r0} = Fintype.card R - 1 := by
    simpa using Fintype.card_subtype_compl (fun r : R => r = r0)
  simpa [Fintype.card_fun, hc] using h

theorem strength_four_width_bound {R C : Type*} [Fintype R] [Fintype C]
    (M : R → C → Bool) (r0 : R) (hk : 4 ≤ Fintype.card C)
    (hM : Strength M 4) : Fintype.card C ≤ 2 ^ (Fintype.card R - 1) := by
  exact width_bound M r0 (strength_mono M (by decide : 2 ≤ 4) hk hM)

end ArraysLean
