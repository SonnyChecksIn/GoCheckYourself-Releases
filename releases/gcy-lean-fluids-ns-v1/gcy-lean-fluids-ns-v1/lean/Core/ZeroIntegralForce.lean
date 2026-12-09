/-
c-closures, 27 Oct 2026. GCY.
The ordinary printed (C) with the force convention "zero integral over all of space", against the book's
Lean definitions of Clay's whole-space clauses.

The book's written proof (C-WRITTEN-MEAN) builds a zero-integral force by subtracting a correction after the
singular time. The book's Lean zero-mean-force theorem (`FullMean.selected_compact_mean_zero`) already
shows that the construction's own whole-space force has zero integral at every time, so the Lean statement
below uses that force directly, scaled to viscosity `ν` by the book's viscosity scaling.
-/
import FullMean
import NavierStokes.R3.ComparatorBridge
import NavierStokes.R3.ViscosityScaling
import NavierStokes.R3.Theorem

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace CClosures
open NavierStokes NavierStokes.ProblemStatement NavierStokes.ComparatorBridge

/-- Alternative (C), ordinary printed wording, force convention "zero integral over all of space":
the same force that defeats every solution has `∫ F(x,t) dx = 0` for every `t`. -/
theorem printed_C_zero_integral_force (ν : ℝ) (hν : 0 < ν) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
      Comparator.InitialVelocityConditionDecay u₀ ∧ Comparator.ForceConditionDecay F ∧
      (∀ t : ℝ, (∫ x : EuclideanSpace ℝ (Fin 3), F x t) = 0) ∧
      ¬ ∃ v p, Comparator.NavierStokesExistenceAndSmoothnessRn ν u₀ F v p := by
  obtain ⟨u, p, f, K, hc, hM, -⟩ := FullMean.selected_compact_mean_zero
  have hcν := NavierStokesR3.ViscosityScaling.candidate_at_viscosity hc hν
  have hMν : ∀ t : ℝ, (∫ x : Space, NavierStokesR3.ViscosityScaling.scaledVelocity ν f (t, x)) = 0 := by
    intro t
    exact ConstructionMean.spatial_rescale_mean_zero hM (Real.sqrt ν) (Real.sqrt ν)⁻¹ t
  have hglobal : ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν
      (NavierStokesR3.ViscosityScaling.scaledVelocity ν f)) := by
    rintro ⟨v⟩
    exact hc.no_global_solution_one ⟨NavierStokesR3.ViscosityScaling.normalized_global_solution hν v⟩
  refine ⟨fun _ => 0, toComparator (NavierStokesR3.ViscosityScaling.scaledVelocity ν f),
    zero_initial_condition_decay,
    NavierStokesR3.forceConditionDecay_of_compact hcν.force_smooth hcν.force_support.1,
    fun t => hMν t, ?_⟩
  rintro ⟨v, q, hv⟩
  exact hglobal ⟨NavierStokesR3.globalSolutionOfComparator hv⟩

end CClosures
