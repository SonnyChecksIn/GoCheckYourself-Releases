import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace SupportStability
variable {α : Type*} [DecidableEq α]
def cost (w : α → ℕ) (S U : Finset α) : ℕ := ∑ x ∈ S \ U, w x
noncomputable def kappa (w : α → ℕ) (clean : Set (Finset α)) (U : Finset α) : ℕ :=
  sInf ((fun S => cost w S U) '' clean)

theorem cost_mono (w : α → ℕ) (S U U0 : Finset α) (h : U0 ⊆ U) :
    cost w S U ≤ cost w S U0 := by
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_sdiff] at hx ⊢
  exact ⟨hx.1, fun h0 => hx.2 (h h0)⟩

theorem cost_loss (w : α → ℕ) (S U U0 : Finset α) :
    cost w S U0 ≤ cost w S U + cost w U U0 := by
  have h : S \ U0 ⊆ (S \ U) ∪ (U \ U0) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    by_cases hu : x ∈ U
    · exact Or.inr ⟨hu, hx.2⟩
    · exact Or.inl ⟨hx.1, hu⟩
  have hd : Disjoint (S \ U) (U \ U0) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  calc
    cost w S U0 ≤ ∑ x ∈ (S \ U) ∪ (U \ U0), w x := Finset.sum_le_sum_of_subset h
    _ = cost w S U + cost w U U0 := Finset.sum_union hd

theorem stability (w : α → ℕ) (clean : Set (Finset α)) (hc : clean.Nonempty)
    (U U0 : Finset α) (h : U0 ⊆ U) (Δ : ℕ) (hΔ : cost w U U0 ≤ Δ) :
    kappa w clean U ≤ kappa w clean U0 ∧
    kappa w clean U0 ≤ kappa w clean U + Δ := by
  have hmin (A : Finset α) : ∃ S ∈ clean, cost w S A = kappa w clean A := by
    exact Nat.sInf_mem (hc.image (fun S => cost w S A))
  constructor
  · obtain ⟨S, hS, heq⟩ := hmin U0
    calc
      kappa w clean U ≤ cost w S U := Nat.sInf_le ⟨S,hS,rfl⟩
      _ ≤ cost w S U0 := cost_mono w S U U0 h
      _ = _ := heq
  · obtain ⟨S, hS, heq⟩ := hmin U
    calc
      kappa w clean U0 ≤ cost w S U0 := Nat.sInf_le ⟨S,hS,rfl⟩
      _ ≤ cost w S U + cost w U U0 := cost_loss w S U U0
      _ ≤ kappa w clean U + Δ := by omega

#print axioms SupportStability.cost_mono
#print axioms SupportStability.cost_loss
#print axioms SupportStability.stability
end SupportStability
