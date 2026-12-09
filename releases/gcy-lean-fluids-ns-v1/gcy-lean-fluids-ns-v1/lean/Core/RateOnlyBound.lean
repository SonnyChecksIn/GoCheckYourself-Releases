import ScalarBudget
import Mathlib.Tactic.Ring

                                                                               
namespace JustExploringBudget

theorem h1_square_from_rate {energy energy0 enstrophy mu nu bound : ℝ}
    (hE : 0 ≤ energy) (hE0 : energy ≤ energy0) (hmu : 0 ≤ mu)
    (hbound : mu ≤ bound) (hnu : 0 < nu)
    (hratio : nu*enstrophy = energy*mu) :
    energy+enstrophy ≤ energy0*(1+bound/nu) := by
  have hZ := enstrophy_from_ratio hE hE0 hmu hbound hnu hratio
  calc
    energy+enstrophy ≤ energy0+energy0*bound/nu := add_le_add hE0 hZ
    _ = energy0*(1+bound/nu) := by ring

end JustExploringBudget
#print axioms JustExploringBudget.h1_square_from_rate
