import OWSuper
import LinearGrowthMain

/- Linear-growth part (28 Oct 2026). GCY.
   The linear-growth repetition theorem of chapter 6 in Lean, and the superlinear-growth
   theorem of chapter 6 with no hypothesis left. The statement `LinearGrowthRepetition` is the
   one in OWSuper.lean, unchanged. -/
set_option autoImplicit false
noncomputable section

namespace OriginalWording

/-- THE LINEAR-GROWTH REPETITION THEOREM of chapter 6, proved. -/
theorem linear_growth_repetition : LinearGrowthRepetition := by
  intro ν f u p hν _hfs hfp h M T hT hb
  exact LinearGrowth.repetition ν f u p hν hfp h M T hT hb

/-- THE SUPERLINEAR-GROWTH THEOREM of chapter 6, unconditional. For every `ν > 0`, OpenAI's
force of Corollary 10.6 (which meets the book's `PrintedForce`) has the property that every
class (iii-a) competitor from rest has `sup |u|/(1+|x|) = infinity` on some slab `[0,T]`,
`T < 1`. -/
theorem superlinear_growth :
    ∀ ν : ℝ, 0 < ν → ∃ f : JustCheckin.Velocity, ForcedBreakdown.PrintedForce f ∧
      ∀ (u : JustCheckin.Velocity) (p : JustCheckin.Pressure), NSClose.LiteralSolution ν f u p →
        ∃ T : ℝ, 0 ≤ T ∧ T < 1 ∧ ∀ M : ℝ, ∃ z : JustCheckin.SpaceTime,
          0 ≤ z.2 ∧ z.2 ≤ T ∧ M * (1 + ‖z.1‖) < ‖u z‖ :=
  superlinear_growth_of_linear_repetition linear_growth_repetition

end OriginalWording

#print axioms OriginalWording.linear_growth_repetition
#print axioms OriginalWording.superlinear_growth
