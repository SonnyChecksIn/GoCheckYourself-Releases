/-
  ThreeBodyCertified_planted_fail.lean — 6 Planted Lean 4 Negative Controls (ALL MUST BE REFUTED)
  Every theorem below directly exercises definitions or theorems from `ThreeBodyCertified` on an
  intentionally false claim or violated precondition and MUST be rejected by Lean 4.34.1
  (`-DwarningAsError=true`) via kernel `decide`.
-/
import ThreeBodyCertified

namespace ThreeBodyPlantedFails
open ThreeBodyCertified

-- PLANT 1: Non-contractive Krawczyk (q = 10, D = 10; q < D is false)
theorem plant1_noncontractive_krawczyk :
    ∀ x : Int, iabs (x - 0) ≤ 5 → iabs (x - 0) < 5 := by
  intro x hx
  exact krawczyk_1d_strict_inclusion (fun z => z) 0 5 10 10 0
    (by decide) (by decide) (by decide)
    (fun a b _ _ => by omega) (by decide) (by decide) x hx

-- PLANT 2: Hyperbolic symplectic matrix (tr = 3, det = 1) claimed elliptic (Delta < 0)
theorem plant2_hyperbolic_as_elliptic :
    let M : Mat2 := ⟨2, 1, 1, 1⟩
    M.trace * M.trace - 4 * M.det < 0 := by
  exact symplectic2_elliptic_disc_neg ⟨2, 1, 1, 1⟩ 1 (by decide) (by decide)

-- PLANT 3: Wrong mass 98/80 falsely equated to 97/80 cleared kinetic coefficient (10320 = 10280)
theorem plant3_wrong_mass_98_80 :
    iabs ((40 : Int) * (98 + 160) - 10280) = 0 := by
  decide

-- PLANT 4: Masses (1, 1, 3/2) unstable orbit trace (-421) falsely claimed inside elliptic bound |tr| <= 8
theorem plant4_unstable_trace_as_elliptic :
    iabs (-421 : Int) ≤ 8 := by
  decide

-- PLANT 5: Positive twist upper endpoint (+1) falsely claimed to satisfy strict negative interval
theorem plant5_positive_twist_endpoint :
    (-10 : Int) < 0 ∧ (1 : Int) < 0 := by
  refine ⟨by decide, ?_⟩
  exact rational_strict_neg_interval 1 1 1 1 (by decide) (by decide) (by decide) (by decide)

-- PLANT 6: Broken symmetry (q1 + q2 != 0) falsely claimed R-fixed under reversorR
theorem plant6_broken_symmetry_R_fixed :
    reversorR ⟨-1, 0, 2, 0, 1, 1, 1, 1⟩ = ⟨-1, 0, 2, 0, 1, 1, 1, 1⟩ := by
  decide

end ThreeBodyPlantedFails
