import Growth
import Rule
namespace ArraysGrowth
open ArraysRule

def Demands4 (C : Type) [DecidableEq C] :=
  { S : Finset C // S.card ≤ 4 } × (C → Bool)

def partialWord {C : Type} [DecidableEq C] (d : Demands4 C) (c : C) : Option Bool :=
  if c ∈ d.1.val then some (d.2 c) else none

theorem covers_gives_residual_coloring {R T C : Type} [Fintype T] [DecidableEq C]
    (A : R → C → Bool) (B : T → C → Bool)
    (h : Covers (fun s c => Sum.elim A B s c) 4) :
    Colorable (fun d : {d : Demands4 C // ¬ ∃ r, Realizes (A r) (partialWord d)} =>
      partialWord d.val) (Fintype.card T) := by
  classical
  apply (residual_coloring partialWord A (Fintype.card T)).mp
  refine ⟨fun i => B ((Fintype.equivFin T).symm i), ?_⟩
  intro d
  obtain ⟨s,hs⟩ := h d.1.val d.1.property d.2
  have realizes : Realizes (fun c => Sum.elim A B s c) (partialWord d) := by
    intro c b hb
    by_cases hc : c ∈ d.1.val
    · have he : d.2 c = b := by simpa [partialWord,hc] using hb
      exact (hs c hc).trans he
    · simp [partialWord,hc] at hb
  cases s with
  | inl r => exact Or.inl ⟨r,realizes⟩
  | inr t => exact Or.inr ⟨(Fintype.equivFin T) t, by simpa using realizes⟩

theorem growth_residual_coloring {R C : Type} [Fintype C] [DecidableEq C]
    (A : R → Option C → Bool) (ha : Covers A 4)
    (label : C → Fin m → Bool) (hi : Function.Injective label) :
    Colorable (fun d : {d : Demands4 (Sum Bool C) //
      ¬ ∃ r, Realizes (cloneRepair A (labelRows label) (Sum.inl r)) (partialWord d)} =>
      partialWord d.val) (4*m+4) := by
  have hc := covers_gives_residual_coloring
    (fun r => cloneRepair A (labelRows label) (Sum.inl r))
    (fun t => cloneRepair A (labelRows label) (Sum.inr t))
    (show Covers (fun s c => Sum.elim
      (fun r => cloneRepair A (labelRows label) (Sum.inl r))
      (fun t => cloneRepair A (labelRows label) (Sum.inr t)) s c) 4 from by
        convert repeatable_growth A ha label hi using 1
        funext s c
        cases s <;> rfl)
  have hcount : Fintype.card (Bool × Sum Bool (Fin m × Bool)) = 4*m+4 := by simp; omega
  simpa only [hcount] using hc

#print axioms covers_gives_residual_coloring
#print axioms growth_residual_coloring
end ArraysGrowth
