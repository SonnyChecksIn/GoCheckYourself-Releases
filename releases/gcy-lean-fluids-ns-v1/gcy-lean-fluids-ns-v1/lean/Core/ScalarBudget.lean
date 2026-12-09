import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

                                                         
namespace JustExploringBudget

theorem integrated_budget {mu mu0 action variance source nu : ℝ}
    (hbal : mu + action + nu ^ 2 * variance = mu0 + source)
    (ha : 0 ≤ action) (hv : 0 ≤ variance) :
    mu ≤ mu0 + source := by
  nlinarith [sq_nonneg nu]

theorem absorbed_budget {mu mu0 dissipation source cap theta : ℝ}
    (hbal : mu + dissipation = mu0 + source)
    (hsource : source ≤ cap + theta * dissipation)
    (htheta : theta < 1) (hd : 0 ≤ dissipation) :
    mu ≤ mu0 + cap := by
  have : 0 ≤ (1 - theta) * dissipation := mul_nonneg (by linarith) hd
  nlinarith

theorem absorbed_action {mu mu0 dissipation source cap theta : ℝ}
    (hbal : mu + dissipation = mu0 + source)
    (hsource : source ≤ cap + theta * dissipation)
    (htheta : theta < 1) (hm : 0 ≤ mu) :
    dissipation ≤ (mu0 + cap) / (1 - theta) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - theta)).mpr
  nlinarith

theorem enstrophy_from_ratio {energy energy0 enstrophy mu nu bound : ℝ}
    (hE : 0 ≤ energy) (hE0 : energy ≤ energy0)
    (hmu : 0 ≤ mu) (hbound : mu ≤ bound)
    (hnu : 0 < nu) (hratio : nu * enstrophy = energy * mu) :
    enstrophy ≤ energy0 * bound / nu := by
  apply (le_div_iff₀ hnu).mpr
  have h0 : 0 ≤ energy0 := le_trans hE hE0
  have h1 := mul_le_mul_of_nonneg_left hbound hE
  have h2 := mul_le_mul_of_nonneg_right hE0 (le_trans hmu hbound)
  nlinarith

theorem zero_budget_nonstrict (factor : ℝ) : factor * 0 ≤ (2 : ℝ) * 0 := by
  simp

theorem zero_budget_strict_false (factor : ℝ) : ¬ factor * 0 < (2 : ℝ) * 0 := by
  simp

end JustExploringBudget

#print axioms JustExploringBudget.integrated_budget
#print axioms JustExploringBudget.absorbed_budget
#print axioms JustExploringBudget.absorbed_action
#print axioms JustExploringBudget.enstrophy_from_ratio
#print axioms JustExploringBudget.zero_budget_nonstrict
#print axioms JustExploringBudget.zero_budget_strict_false
