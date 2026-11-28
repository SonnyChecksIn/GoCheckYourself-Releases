/-
  Erdos1186Certified_planted_fail.lean
  Six standalone planted negative Lean controls. Every single theorem below is FALSE and MUST
  be rejected by Lean 4.34.1's kernel `decide` tactic (never expected to compile with exit 0).
-/

import Erdos1186Certified

namespace Erdos1186PlantedFail

open Erdos1186Certified

/-- PC1: Inflated `cert35` rational bound (`+1` in numerator: `1,230,462 / 9,531,180,832`). -/
theorem pc1_inflated_cert35_bound :
    lemmaBValueMatches cert35Data 1230462 9531180832 = true := by
  decide

/-- PC2: False claim that the planted coverage constant `cert41PlantedData` holds at `(500, 1, 1000)`. -/
theorem pc2_planted_coverage_at_500_1_1000 :
    cert41PlantedData.cov 500 1 1000 * cert41PlantedData.A ≤ cert41PlantedData.B := by
  decide

/-- PC3: False claim that `vdwWitness34` contains a monochromatic 4-AP (i.e., `hasNoMono4AP = false`). -/
theorem pc3_false_vdw_34_upper_bound :
    hasNoMono4AP vdwWitness34 = false := by
  decide

/-- PC4: False claim that the period-33 coloring beats Lu–Peng's `1/72` (`31/2178 < 1/72`). -/
theorem pc4_cyclic33_falsely_beats_lu_peng :
    31 * 72 < 1 * 2178 := by
  decide

/-- PC5: False claim that cyclic shift preserves `prsA 128` at `(0, 1) -> (1, 2)`. -/
theorem pc5_false_cyclic_invariance_prs128 :
    prsA 128 0 1 = prsA 128 1 2 := by
  decide

/-- PC6: False claim that the indefinite non-centrosymmetric matrix `diag(1, -5)` is PSD at `e_1`. -/
theorem pc6_noncentro_counterex_falsely_psd :
    0 ≤ quadForm 2 nonCentroCounterex (fun i => if i = 1 then 1 else 0) := by
  decide

end Erdos1186PlantedFail
