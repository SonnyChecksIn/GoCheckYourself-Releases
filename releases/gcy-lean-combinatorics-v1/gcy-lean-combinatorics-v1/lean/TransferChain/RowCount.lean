import MartysColumn

/- Author: Sonny.
   Count indexed rows of the canonical main construction.
   The two padding tags remain distinct row occurrences. -/

set_option autoImplicit false

namespace MartysColumn.TransferCount

variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I]

def columnEquiv : Column I ≃ Bool ⊕ (Bool × I × Bool) where
  toFun
    | .root s => Sum.inl s
    | .owned s j b => Sum.inr (s, j, b)
  invFun
    | Sum.inl s => .root s
    | Sum.inr (s, j, b) => .owned s j b
  left_inv := by intro c; cases c <;> rfl
  right_inv := by intro x; rcases x with s | ⟨s, j, b⟩ <;> rfl

theorem column_count :
    Fintype.card (Column I) = 4 * Fintype.card I + 2 := by
  rw [Fintype.card_congr (columnEquiv (I := I))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

def rowEquiv : Row V I ≃ Column I ⊕ (V ⊕ (Padding I × Bool)) where
  toFun
    | .hub g => Sum.inl g
    | .vertex v => Sum.inr (Sum.inl v)
    | .padding p b => Sum.inr (Sum.inr (p, b))
  invFun
    | Sum.inl g => .hub g
    | Sum.inr (Sum.inl v) => .vertex v
    | Sum.inr (Sum.inr (p, b)) => .padding p b
  left_inv := by intro r; cases r <;> rfl
  right_inv := by
    intro x
    rcases x with g | (v | ⟨p, b⟩) <;> rfl

theorem row_count :
    Fintype.card (Row V I) =
      Fintype.card V + Fintype.card (Column I) +
        2 * Fintype.card (Padding I) := by
  rw [Fintype.card_congr (rowEquiv (V := V) (I := I))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

theorem row_count_fin (n m : Nat) :
    Fintype.card (Row (Fin n) (Fin m)) =
      n + (4 * m + 2) + 2 * Fintype.card (Padding (Fin m)) := by
  simpa [column_count (I := Fin m)] using
    (row_count (V := Fin n) (I := Fin m))

#print axioms MartysColumn.TransferCount.column_count
#print axioms MartysColumn.TransferCount.row_count
#print axioms MartysColumn.TransferCount.row_count_fin

end MartysColumn.TransferCount
