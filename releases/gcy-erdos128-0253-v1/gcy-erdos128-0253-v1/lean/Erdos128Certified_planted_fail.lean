/-
  Erdos128Certified_planted_fail.lean
  Six standalone planted Lean 4.34.1 negative controls that directly exercise types,
  definitions, and exact arithmetic claims from `Erdos128Certified`.
  Each proposition asserts ONE deliberately mutated false mathematical claim (never masked
  by an earlier false conjunct) and MUST be individually refuted by the Lean kernel
  (`Tactic decide proved that the proposition ... is false`, exit != 0):
    1. False threshold claim equating/strengthening `253/10000 <= 1/50` (the open conjecture)
    2. False pipage increment sign (`pipageDelta` with wrong positive quadratic sign on adjacent pair)
    3. False odd-order upward rounding on `C_5` (`c5Edges 0b10101 * 400 <= 253`)
    4. False incoherent pair-bucket inequality (`max(c1,n1)+max(c2,n2) <= max(c1+c2,n1+n2)`)
    5. False nonnegativity of `sosEval` when one square weight is flipped negative (`d = -1`)
    6. False nonnegativity of the certified worst-host total numerator (or corrupted 47-block sum)

  Author: Sonny
-/

import Erdos128Certified

namespace Erdos128CertifiedPlantedFail

open Erdos128Certified

theorem planted_fail_1_conflates_bound_with_open_1_50 :
    253 * 50 ≤ 1 * 10000 := by
  decide

theorem planted_fail_2_pipage_wrong_quadratic_sign :
    intMin (pipageDelta 0 (-1) (-1)) (pipageDelta 0 (-1) 1) ≤ 0 := by
  decide

theorem planted_fail_3_c5_upward_rounding_exceeds_bound :
    c5Edges 0b10101 * 400 ≤ 253 := by
  decide

theorem planted_fail_4_incoherent_pair_bucket_dominance :
    let b1 : PairBucket := ⟨5, -3, true⟩
    let b2 : PairBucket := ⟨-4, 6, false⟩
    let merged : PairBucket := ⟨b1.cVal + b2.cVal, b1.nVal + b2.nVal, true⟩
    sumBucketMax [b1, b2] ≤ bucketMax merged := by
  decide

theorem planted_fail_5_negative_sos_weight_fails_psd :
    0 ≤ sosEval [(-1, [1, 0]), (2, [0, 1])] [1, 0] := by
  decide

theorem planted_fail_6_corrupted_worst_host_nonnegative :
    (0 : Int) ≤ -15162574515000158283235844852570943 := by
  decide

end Erdos128CertifiedPlantedFail
