import HorizonAlgebra

open HorizonEntropy

/-
  Planted negative control 2: claiming that two species with unequal normalized anisotropy ratios
  (`112/100` vs `110/100`) satisfy the cross-multiplied species-compensation equality
  must be rejected by Lean's `decide` tactic.
-/
def speciesRatioEqRaw (a b : RawQ) : Bool :=
  a.num * (b.den : Int) == b.num * (a.den : Int)

theorem planted_fail_unequal_species_compensation :
    speciesRatioEqRaw ⟨112, 100, by decide⟩ ⟨110, 100, by decide⟩ = true := by
  decide
