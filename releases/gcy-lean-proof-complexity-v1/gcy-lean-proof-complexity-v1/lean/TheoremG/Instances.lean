import TheoremG.PHP

/-!
# Small instances of the general statements

24 October 2026.

* `g6_table` : Proposition G6 reproduces rung2-001's computed table (`tools/symmetric_design.py`,
  `results/symmetric_designs.json`): for `n = 2..5`, `D = 1..3`, a fully symmetric base design of `¬PHP_n` exists
  exactly at `(3, 1)` and `(5, 1)`.  (Variables `x_{i,j} = (i, j)`, `var = id`.)
* `g1php_floor_table` : the G1-PHP floor `⌈⌊n/2⌋/e⌉ + 1` at the thresholds quoted in THEOREM-G.md.
-/

namespace ENS

theorem g6_table : ∀ n ∈ [2, 3, 4, 5], ∀ D ∈ [1, 2, 3],
    ((∃ ℓ, IsBaseDesign (phpOldN (id : ℕ × ℕ → ℕ × ℕ) n) ℓ D (phpN id n) ∧
        IsSymmetric (var := (id : ℕ × ℕ → ℕ × ℕ)) n ℓ) ↔ ((n, D) = (3, 1) ∨ (n, D) = (5, 1))) := by
  intro n hn D hD
  rw [parityObstruction Function.injective_id]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn hD
  rcases hn with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl <;> decide

theorem g1php_floor_table :
    (17 / 2 + (2 - 1)) / 2 + 1 = 5 ∧ (18 / 2 + (2 - 1)) / 2 + 1 = 6 ∧
    (25 / 2 + (3 - 1)) / 3 + 1 = 5 ∧ (26 / 2 + (3 - 1)) / 3 + 1 = 6 := by decide

end ENS
