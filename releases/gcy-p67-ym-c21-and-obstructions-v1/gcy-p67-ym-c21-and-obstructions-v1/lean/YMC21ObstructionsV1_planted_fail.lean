/-
  YMC21ObstructionsV1_planted_fail.lean
  Six planted false Lean propositions importing YMC21ObstructionsV1.
  Every proposition MUST be refuted by the Lean 4.34.1 kernel (`Tactic `decide` proved that the proposition ... is false`).
-/
import YMC21ObstructionsV1

namespace YMC21ObstructionsV1PlantedFail

open YMC21ObstructionsV1

/-- Planted fail 1: falsely claims commutator trace vanishes on non-aligned witnessE. -/
theorem planted_fail_1_commutator_vanishes :
    Mat3.reTr (Mat3.mul Mat3.witnessE
      (Mat3.dag (Mat3.sub (Mat3.mul Mat3.witnessX Mat3.witnessY)
                          (Mat3.mul Mat3.witnessY Mat3.witnessX)))) = 0 := by
  decide

/-- Planted fail 2: falsely claims unsymmetrized and symmetrized traces agree on witnessE. -/
theorem planted_fail_2_unsym_equals_sym :
    Mat3.reTr (Mat3.mul Mat3.witnessE (Mat3.dag (Mat3.mul Mat3.witnessX Mat3.witnessY))) =
    Mat3.reTr (Mat3.mul Mat3.witnessE
      (Mat3.dag (Mat3.add (Mat3.mul Mat3.witnessX Mat3.witnessY)
                          (Mat3.mul Mat3.witnessY Mat3.witnessX)))) := by
  decide

/-- Planted fail 3: falsely claims tighter Bottcher-Wenzel constant 1 instead of 2 on (1, -1, 0). -/
theorem planted_fail_3_bottcher_wenzel_tight :
    ((1 : Int) - (-1)) * ((1 : Int) - (-1)) ≤ 1 * (1 * 1 + (-1) * (-1) + 0 * 0) := by
  decide

/-- Planted fail 4: falsely omits cross term in Q_8 norm expansion on (1, 1, 1). -/
theorem planted_fail_4_q8_no_cross :
    (1 : Nat) * 1 + 1 * 1 + 1 * 1 = (1 + 1 + 1) * (1 + 1 + 1) := by
  decide

/-- Planted fail 5: falsely claims hybrid (3,2,2,2) packing covers all 144 plaquettes. -/
theorem planted_fail_5_hybrid_144 :
    6 * 11 + 12 * 6 = 144 := by
  decide

/-- Planted fail 6: falsely claims B_2 orbit sum is 32 or c(21) = 796718. -/
theorem planted_fail_6_b2_orbits_and_c21 :
    orbitWeightedCount [(4,1),(2,1),(4,1),(4,1),(1,1),(1,1),(4,1),(2,1),(4,1),(4,1),(1,1)] = 32 ∧
    21 * 37939 = 796718 := by
  decide

end YMC21ObstructionsV1PlantedFail
