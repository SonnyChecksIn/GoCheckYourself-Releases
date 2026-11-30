/-
  YMC7Certified_planted_fail.lean
  16 isolated planted FALSE Lean 4.34.1 negative controls for Track YM-C7.
  Each `-- PLANTED_CONTROL_XX:` block is extracted and compiled individually by `scripts/verify_bundle.py`
  under `lean -DwarningAsError=true`; EVERY single one MUST fail to compile (exit != 0).

  Author: Sonny
-/

import YMC7Certified
open YMC7Certified

namespace YMC7PlantedFail

-- PLANTED_CONTROL_01: False 4D SU(2) Weyl shift (-1/2 instead of -1/4)
theorem planted_ctrl_01 :
    QRat.eqv (weylShift 4 2) (QRat.mkPos (-1) 2 (by omega)) := by
  decide

-- PLANTED_CONTROL_02: False 5D SU(2) Creutz contraction at weak coupling beta = 2 > 7/12
theorem planted_ctrl_02 :
    QRat.lt (betaEff5 2 (QRat.ofInt 2)) (QRat.ofInt 2) := by
  dsimp [QRat.lt, betaEff5, weylShift, QRat.add, QRat.mul, QRat.ofInt, QRat.mkPos]
  omega

-- PLANTED_CONTROL_03: False scale-L Weyl saturation violation at L = 3 (claiming 2/27 >= 1/12)
theorem planted_ctrl_03 :
    QRat.le (QRat.mkPos 1 12 (by omega)) (weylMagL 3 1 (by omega)) := by
  dsimp [QRat.le, weylMagL, QRat.mkPos]
  omega

-- PLANTED_CONTROL_04: False Tomboulis 2^4 -> 1^4 denominator ratio >= 1
theorem planted_ctrl_04 :
    intPow 3 4 * intPow 5 12 * intPow 7 4 ≤ intPow 2 43 := by
  decide

-- PLANTED_CONTROL_05: False 4D vs 5D fixed-cell conditional-Poincare ordering (claiming 4D > 5D)
theorem planted_ctrl_05 :
    8768 < 8377 := by
  omega

-- PLANTED_CONTROL_06: False over-tight SU(3) Deltoid quadratic bound 4 Y^2 - 8 X^2 <= 6 S^2 at W = diag(i, i, -1)
theorem planted_ctrl_06 :
    deltoidPolyS 2 (-2) 4 ≤ 0 ∧ 4 * 4 * 4 - 8 * (-2) * (-2) ≤ 6 * 2 * 2 := by
  dsimp [deltoidPolyS]
  omega

-- PLANTED_CONTROL_07: False admission of unphysical shifted corner (4+2*rho5, 4+2*rho5, 4+2*rho5, pi/3)
theorem planted_ctrl_07 :
    3 * (4000 + 2 * 295) ≤ 6000 + 2 * 444 := by
  omega

-- PLANTED_CONTROL_08: False 2-piece t-split quadrature weight sum (claiming 3/8 + 1/8 == 3/4)
theorem planted_ctrl_08 :
    QRat.eqv (QRat.add (QRat.mkPos 3 8 (by omega)) (QRat.mkPos 1 8 (by omega))) (QRat.mkPos 3 4 (by omega)) := by
  dsimp [QRat.eqv, QRat.add, QRat.mkPos]
  omega

-- PLANTED_CONTROL_09: False 4D U(1) S_8 contraction pass at beta = 1.01 (violates mandatory litmus)
theorem planted_ctrl_09 :
    101 * 101 * 10000000 * 10000000 ≤ 2 * 100 * 100 * 902303 * 902303 := by
  omega

-- PLANTED_CONTROL_10: False 5D SU(2) contraction pass at beta_W = 2.25 (violates Creutz litmus)
theorem planted_ctrl_10 :
    64 * 225 * 225 ≤ 12 * 100 * 100 := by
  omega

-- PLANTED_CONTROL_11: False 4D SU(2) L^2 B_3 Haar cap surpassing 0.5325
theorem planted_ctrl_11 :
    5325 ≤ 3243 := by
  omega

-- PLANTED_CONTROL_12: False tampered 2B3 monotone witness s = (1, 1, 1, 1, 1) (violates Row 1: b5_1 = 2 > 1)
theorem planted_ctrl_12 :
    let sBad : Vec5 := ⟨QRat.ofInt 1, QRat.ofInt 1, QRat.ofInt 1, QRat.ofInt 1, QRat.ofInt 1⟩
    v5Le (step2B3 (QRat.mkPos 9 100 (by omega)) (QRat.mkPos 9 100 (by omega)) (QRat.mkPos 8 1000 (by omega)) sBad) sBad := by
  dsimp [v5Le, step2B3, QRat.le, QRat.add, QRat.mul, QRat.ofInt, QRat.mkPos]
  omega

-- PLANTED_CONTROL_13: False over-tight sharp Deltoid constant 16*Y^2 - 48*X^2 <= 26*S^2 at exact sharpness witness (S=8, X=-3, Y^2=135)
theorem planted_ctrl_13 :
    16 * 135 - 48 * ((-3 : Int) * (-3)) ≤ 26 * (8 * 8) := by
  decide

-- PLANTED_CONTROL_14: False 16-piece t-split quadrature sum (claiming 256 != 256 / sum = 512)
theorem planted_ctrl_14 :
    natSum 16 (fun k => 31 - 2 * Int.ofNat k) = 512 := by
  decide

-- PLANTED_CONTROL_15: False bumped m_phys = 198/1250000 = 0.0001584 on m2b3_08322 (violates expUpperEnv 3)
theorem planted_ctrl_15 :
    let alpha08322 := QRat.mul (QRat.ofInt 6)
      (QRat.mul (QRat.mkPos 227949 2500000 (by omega)) (QRat.mkPos 913659 500000 (by omega)))
    let xBad := QRat.mul (QRat.ofInt 2) (QRat.mkPos 198 1250000 (by omega))
    QRat.le (QRat.mul alpha08322 (expUpperEnv 3 xBad (by decide))) (QRat.ofInt 1) := by
  decide

-- PLANTED_CONTROL_16: False wrong-direction Taylor witness (alpha = 48/79, m = 1/4 passes S_3(1/2) = 79/48 yet violates expUpperEnv 3)
theorem planted_ctrl_16 :
    let alphaBorder := QRat.mkPos 48 79 (by omega)
    let xBorder := QRat.mul (QRat.ofInt 2) (QRat.mkPos 1 4 (by omega))
    QRat.le (QRat.mul alphaBorder (expUpperEnv 3 xBorder (by decide))) (QRat.ofInt 1) := by
  decide

end YMC7PlantedFail
