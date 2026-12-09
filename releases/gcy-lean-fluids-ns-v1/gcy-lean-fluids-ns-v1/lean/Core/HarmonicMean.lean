import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

noncomputable section
namespace StepThree
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zero_mean_balance_kills_uniform_force (m a : ℝ → E) (I : Set ℝ)
    (hI : IsOpen I) (hzero : ∀ t ∈ I, m t = 0)
    (hbalance : ∀ t ∈ I, HasDerivAt m (a t) t) : ∀ t ∈ I, a t = 0 := by
  intro t ht
  have heq : m =ᶠ[𝓝 t] (fun _ => (0 : E)) := by
    filter_upwards [hI.mem_nhds ht] with y hy
    exact hzero y hy
  have hd : HasDerivAt m 0 t := (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq heq
  exact (hbalance t ht).unique hd

#print axioms zero_mean_balance_kills_uniform_force
end StepThree
