import Rule
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
namespace ParityRepair
open ArraysRule
-- Coordinates: new column 344, old column 76, old column 253.
-- P lists four of the missing demands, as partial words on the three columns above.
def P : Fin 4 → Fin 3 → Option Bool :=
  ![![some false,some false,none], ![some false,some true,none],
    ![some true,none,some false], ![some true,none,some true]]

theorem all_pairs_conflict (a b : Fin 4) (hne : a ≠ b) :
    ∃ c x y, P a c = some x ∧ P b c = some y ∧ x ≠ y := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

theorem four_colors_necessary (r : Nat) (h : Colorable P r) : 4 ≤ r := by
  classical
  obtain ⟨f,hf⟩ := h
  have hi : Function.Injective f := by
    intro a b he
    by_contra hn
    obtain ⟨c,x,y,hx,hy,hne⟩ := all_pairs_conflict a b hn
    exact hne (hf a b he c x y hx hy)
  have hc := Fintype.card_le_of_injective f hi
  simpa using hc

theorem complete_words_need_four {C : Type} (word : Fin 4 → C → Bool)
    (hi : Function.Injective word) (r : Nat)
    (h : Colorable (fun d c => some (word d c)) r) : 4 ≤ r := by
  classical
  obtain ⟨f,hf⟩ := h
  have hinj : Function.Injective f := by
    intro a b he
    apply hi
    funext c
    exact hf a b he c (word a c) (word b c) rfl rfl
  have hc := Fintype.card_le_of_injective f hinj
  simpa using hc

-- The four actually missing words on columns 0,11,192,289.
def Q : Fin 4 → Fin 4 → Bool :=
  ![![false,false,false,true], ![false,false,true,false],
    ![true,true,false,true], ![true,true,true,false]]

theorem twelve_block_repair_lower_bound (r : Nat)
    (h : Colorable (fun d c => some (Q d c)) r) : 4 ≤ r :=
  complete_words_need_four Q (by decide) r h

#print axioms all_pairs_conflict
#print axioms four_colors_necessary
#print axioms complete_words_need_four
#print axioms twelve_block_repair_lower_bound
end ParityRepair
