import ArraysLean.Core
import Growth
import Rule
import Parity

/-! Bridge (added 27 Oct 2026): the three Lean definitions of strength four used in this book
are the same notion.
* `ArraysLean.Strength A t`  (48-theorem package): every column set of size exactly t is covered.
* `ArraysGrowth.Covers A t`  (lean-rules/Growth.lean): every column set of size at most t is covered.
* `ArraysRule.CA4 A`         (lean-rules/Rule.lean): every injective 4-tuple of columns is covered. -/

namespace ArraysBridge

theorem growth_covers_iff_strength {R C : Type} [Fintype C] [DecidableEq C]
    (A : R → C → Bool) (t : ℕ) (hcard : t ≤ Fintype.card C) :
    ArraysGrowth.Covers A t ↔ ArraysLean.Strength A t := by
  constructor
  · intro h S hS x
    exact h S (le_of_eq hS) x
  · intro h S hS x
    exact ArraysLean.strength_on_small_set A hcard h S hS x

theorem ca4_iff_strength_four {R C : Type} [DecidableEq C] (A : R → C → Bool) :
    ArraysRule.CA4 A ↔ ArraysLean.Strength A 4 := by
  classical
  constructor
  · intro h S hS x
    have hc : Fintype.card S = 4 := by simp [hS]
    let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq hc).symm
    obtain ⟨r, hr⟩ := h (fun i => (e i : C))
      (fun a b hab => e.injective (Subtype.ext hab)) (fun i => x (e i))
    refine ⟨r, fun j hj => ?_⟩
    have := hr (e.symm ⟨j, hj⟩)
    simpa using this
  · intro h j hj w
    let S : Finset C := Finset.univ.image j
    have hS : S.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun a b hab => hj a b hab)]
      simp
    obtain ⟨r, hr⟩ := h S hS (fun c => if h' : ∃ i, j i = c then w (Classical.choose h') else false)
    refine ⟨r, fun i => ?_⟩
    have hmem : j i ∈ S := Finset.mem_image_of_mem j (Finset.mem_univ i)
    rw [hr (j i) hmem]
    have hex : ∃ i', j i' = j i := ⟨i, rfl⟩
    dsimp only
    rw [dif_pos hex, hj _ _ (Classical.choose_spec hex)]

/-- Concrete instance: the 16 x 5 even-parity seed of the parity result in the register (`ArraysGrowth.paritySeed`, whose
coverage `parity_seed_covers` is proved by `decide`) has strength four in the sense of the
48-theorem package. -/
theorem paritySeed_strength_four : ArraysLean.Strength ArraysGrowth.paritySeed 4 :=
  (growth_covers_iff_strength _ 4 (by simp)).1 ArraysGrowth.parity_seed_covers

/-- Concrete negative control computed by the kernel: the 4 x 4 identity-like table
(row i has a single 1 in column i) does not have strength four in the package's sense. -/
def tiny (r : Fin 4) (c : Fin 4) : Bool := decide (r = c)

theorem tiny_not_strength_four : ¬ ArraysLean.Strength tiny 4 := by
  intro h
  obtain ⟨r, hr⟩ := h Finset.univ (by simp) (fun _ => false)
  have := hr r (Finset.mem_univ r)
  simp [tiny] at this

end ArraysBridge

#print axioms ArraysBridge.growth_covers_iff_strength
#print axioms ArraysBridge.ca4_iff_strength_four
#print axioms ArraysBridge.paritySeed_strength_four
#print axioms ArraysBridge.tiny_not_strength_four
