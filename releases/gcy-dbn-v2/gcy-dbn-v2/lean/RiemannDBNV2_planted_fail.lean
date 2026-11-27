/-
  RiemannDBNV2_planted_fail.lean
  6 genuine planted negative controls for Lean 4.34.1 kernel refutation.
  Every single theorem below is FALSE and MUST be rejected by Lean 4.34.1 (exit != 0)!
  Compiled individually by scripts/verify_bundle.py via `lean --stdin` (zero temp files).
-/

namespace RiemannDBNV2Planted

-- PLANT 1: False ordering claiming 19/125 < 151/1000 (0.152 < 0.151 is FALSE!)
theorem plant1_false_tighter_bound :
    (19 : Int) * 1000 < 151 * 125 := by
  decide

-- PLANT 2: False Platt-Trudgian height (raising X0 by +70 puts X0/2 = H + 1 > H!)
theorem plant2_exceed_platt_trudgian :
    (6000350665602 : Int) <= 2 * 3000175332800 := by
  decide

-- PLANT 3: False projection gate when q is inflated 10x (75650^2 * 10^4 < 1344^2 * (4000^2 - 625^2) is FALSE!)
theorem plant3_inflated_projection_error :
    (75650 : Int) * 75650 * 10000 < (1344 : Int) * 1344 * (4000 * 4000 - 625 * 625) := by
  decide

-- PLANT 4: False Lax inequality for an INTERIOR root |z| < 1 (D=10, u=8, v=0 => |z|=0.8 < 1!)
theorem plant4_lax_interior_root :
    2 * (10 : Int) * (10 - 8) <= (10 - 8) * (10 - 8) + 0 * 0 := by
  decide

-- PLANT 5: False multi-anchor handoff with a 1-integer coverage gap (826184 + 1 = 826186 is FALSE!)
theorem plant5_anchor_handoff_gap :
    (826184 : Int) + 1 = 826186 := by
  decide

-- PLANT 6: False diagonal-Hessian boundary inequality when H*h > g (H=2, g=1, h=2, u=1 => 4 <= 0 is FALSE!)
theorem plant6_false_quad_diag_boundary :
    (2 : Int) * (2 * 2) - 2 * 1 * 2 <= (2 : Int) * (1 * 1) - 2 * 1 * 1 := by
  decide

end RiemannDBNV2Planted
