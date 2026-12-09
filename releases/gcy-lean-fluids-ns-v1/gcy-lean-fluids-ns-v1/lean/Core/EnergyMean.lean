import NavierStokes.ProblemStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
open scoped BigOperators
namespace EnergyMean
open NavierStokes.ProblemStatement

/-- The algebraic end of the periodic energy argument. The PDE identity
and its integration are the separate written proof E. -/
theorem mean_zero_of_energy_identity (E D W ν : ℝ) (m : Space)
    (hidentity : E+ν*D = W+(1/2 : ℝ)*‖m‖^2)
    (hinequality : E+ν*D ≤ W) : m = 0 := by
  have hz : ‖m‖^2 ≤ 0 := by linarith
  have hn : ‖m‖ = 0 := by nlinarith [norm_nonneg m]
  exact norm_eq_zero.mp hn

/-- A wrong sign would permit a nonzero mean under the same inequality. -/
theorem flipped_sign_counterexample :
    ∃ m : Space, m ≠ 0 ∧ ∃ E D W : ℝ,
      E+D = W-(1/2 : ℝ)*‖m‖^2 ∧ E+D ≤ W := by
  refine ⟨coordinateVector 0,?_,1/2,0,1,?_,?_⟩
  · intro h
    have he := congrArg (fun v : Space => v 0) h
    norm_num [coordinateVector] at he
  · norm_num [coordinateVector]
  · norm_num

#print axioms mean_zero_of_energy_identity
#print axioms flipped_sign_counterexample
end EnergyMean
