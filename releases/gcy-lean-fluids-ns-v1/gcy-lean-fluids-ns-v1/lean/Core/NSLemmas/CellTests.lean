import JustCheckin.Geometry

/- GCY. The finite linear tilt-detection step in C4.
The map from actual cell integrals to all these tests is a separate analytic bridge. -/
namespace NSLemmas
open scoped BigOperators

theorem C4_detect_all_tilts (a : Fin 3 → ℝ) :
    (∀ θ : Fin 3 → ℝ, ∑ j : Fin 3, a j * θ j = 0) ↔ a = 0 := by
  constructor
  · intro h
    funext i
    have hi := h (Pi.single i 1)
    simpa [Pi.single_apply] using hi
  · intro h θ
    simp [h]

end NSLemmas
