/-
  NSClay2000Certified_planted_fail.lean
  Six standalone planted Lean 4.34.1 negative controls that directly exercise types,
  definitions, and exact arithmetic claims from `NSClay2000Certified`.
  Each proposition asserts ONE deliberately mutated false mathematical claim (never masked
  by an earlier false conjunct) and MUST be individually refuted by the Lean kernel
  (`Tactic decide proved that the proposition ... is false`, exit != 0):
    1. False 3D additive-shear cross-term divergence (missing factor 2), using `Vec3`, `Mat3`, `dot3`, `mulMV`
    2. False 3D linear-plus-periodic advection defect (omitting `A^2 e_j`), using `Vec3`, `Mat3`, `addM`, `mulMV`, `mulMM`, `add3`, `sub3`
    3. False printed Eqn (12) zero defect on the exact polynomial witness `(-180, -50, 648, -94, -324)`, using `Vec3`, `dot3`
    4. False cubic irrational norm vanishing on nonzero `(1, 1, 1)`, using `Vec3`, `dot3`
    5. False weight bound `4 r <= 2(1 + r^2) - 1` at sharp maximizer `r = 1`, using `Vec3`, `dot3`
    6. Standalone corrupted 16-clause reading-count product `440,401,921` (unmasked by any earlier conjunct)

  Author: Sonny
-/

import NSClay2000Certified

namespace NSClay2000CertifiedPlantedFail

open NSClay2000Certified

theorem planted_fail_1_shear_cross_term_missing_factor_two :
    let k : Vec3 := ⟨0, 1, 0⟩
    let d : Vec3 := ⟨1, 0, 0⟩
    let U : Vec3 := ⟨2, 3, -1⟩
    let J : Mat3 := ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩
    let H1 : Int := 1
    let H2 : Int := 5
    H1 * (k.x1 * dot3 J.r1 d + k.x2 * dot3 J.r2 d + k.x3 * dot3 J.r3 d) +
    H1 * dot3 k (mulMV J d) +
    (dot3 U k) * H2 * (dot3 k d) =
    1 * H1 * dot3 k (mulMV J d) := by
  decide

theorem planted_fail_2_linear_periodic_defect_drops_A_squared :
    let A : Mat3 := ⟨⟨1, 0, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 0⟩⟩
    let Dv : Mat3 := ⟨⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
    let x : Vec3 := ⟨2, -1, 3⟩
    let v : Vec3 := ⟨1, 2, -2⟩
    let ej : Vec3 := ⟨1, 0, 0⟩
    (sub3 (mulMV (addM A Dv) (add3 (mulMV A (add3 x ej)) v))
          (mulMV (addM A Dv) (add3 (mulMV A x) v))).x1 =
    (mulMV Dv (mulMV A ej)).x1 := by
  decide

theorem planted_fail_3_printed_eqn12_zero_defect_on_witness :
    let ab : Vec3 := ⟨-180, -50, 0⟩
    let lfp : Vec3 := ⟨648, -94, -324⟩
    dot3 ⟨1, -1, 0⟩ ab - dot3 ⟨1, 1, -1⟩ lfp = 0 := by
  decide

theorem planted_fail_4_cubic_norm_nonzero_root_on_triple :
    let v : Vec3 := ⟨1, 1, 1⟩
    let q : Vec3 := ⟨v.x1 * v.x1 - 2 * (v.x2 * v.x3),
                     2 * (v.x2 * v.x2 - v.x1 * v.x3),
                     2 * (2 * (v.x3 * v.x3) - v.x1 * v.x2)⟩
    dot3 v q = 0 := by
  decide

theorem planted_fail_5_weight_bound_tight_at_unit_radius :
    let r : Vec3 := ⟨1, 0, 0⟩
    4 * dot3 r r ≤ 2 * (1 + dot3 r r) - 1 := by
  decide

theorem planted_fail_6_corrupted_16_clause_reading_count :
    7 * 4 * 4 * 4 * 5 * 2 * 4 * 4 * 4 * 3 * 8 * 2 * 2 * 2 * 2 * 4 = (440401921 : Nat) := by
  decide

end NSClay2000CertifiedPlantedFail
