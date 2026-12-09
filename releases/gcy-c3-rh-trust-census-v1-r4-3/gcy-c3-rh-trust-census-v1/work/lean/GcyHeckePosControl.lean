import HeckeBridge

-- Positive control: identical to GcyHeckeNegControl except supplying hypothesis H.
open HeckeBridge OAI.SevenEighths.HeckeFamily
open scoped Classical

theorem positive_with_H
    (H : ∀ (χ : Character) {s : ℂ}, (7 / 8 : ℝ) < s.re → ¬ (χ.residue = 1 ∧ s = 1) →
      LFunction χ s ≠ 0)
    (χ : Character) (φ : K →+* ℂ) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G ({0, 1} : Set ℂ)ᶜ)
    (hD : ∀ s : ℂ, 1 < s.re → HasSum (fun z : O =>
      (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6) (G s))
    {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) (hs1 : s ≠ 1) : G s ≠ 0 := by
  exact HeckeBridge.continuation_ne_zero_of_oai (by assumption) χ φ hG hD hs hs1
