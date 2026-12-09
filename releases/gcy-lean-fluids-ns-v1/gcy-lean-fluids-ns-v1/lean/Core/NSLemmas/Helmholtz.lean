import NSLemmas.Pressure

/- GCY. Exact pressure/force change in Helm.
Poisson existence and regularity/decay of its solution are not assumed as axioms. -/
noncomputable section
open Set
open scoped BigOperators
namespace NSLemmas
open JustCheckin JustCheckin.Statement

theorem gradient_sub (p φ : Pressure) (hp : Smooth p) (hφ : Smooth φ)
    (z : SpaceTime) (hz : z ∈ domain) :
    gradient (fun w => p w - φ w) z = gradient p z - gradient φ z := by
  have hu : UniqueDiffOn ℝ domain := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have hd := fderivWithin_sub (hu z hz)
    (hp.differentiableOn (by simp) z hz) (hφ.differentiableOn (by simp) z hz)
  ext i
  simp only [gradient, coordinates, PiLp.sub_apply]
  change (fderivWithin ℝ (fun w => p w - φ w) domain z) (spatialDirection i) =
    (derivative p z) (spatialDirection i) - (derivative φ z) (spatialDirection i)
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (spatialDirection i)) hd

theorem Helm_residual_invariant (ν : ℝ) (f u : Velocity) (p φ : Pressure)
    (hp : Smooth p) (hφ : Smooth φ) (z : SpaceTime) (hz : z ∈ domain) :
    JustCheckin.Statement.residual ν (fun w => f w - gradient φ w) u
      (fun w => p w - φ w) z = JustCheckin.Statement.residual ν f u p z := by
  unfold JustCheckin.Statement.residual
  rw [gradient_sub p φ hp hφ z hz]
  dsimp only
  abel

theorem Helm_printed_solution_iff (ν : ℝ) (f u : Velocity) (p φ : Pressure)
    (hp : Smooth p) (hφ : Smooth φ) :
    PrintedSolution ν f u p ↔
      PrintedSolution ν (fun w => f w - gradient φ w) u (fun w => p w - φ w) := by
  constructor
  · intro h
    refine ⟨h.velocity_smooth, hp.sub hφ, ?_, h.incompressible, h.initial_rest,
      h.velocity_periodic⟩
    intro z hz
    rw [Helm_residual_invariant ν f u p φ hp hφ z hz]
    exact h.momentum z hz
  · intro h
    refine ⟨h.velocity_smooth, hp, ?_, h.incompressible, h.initial_rest,
      h.velocity_periodic⟩
    intro z hz
    rw [← Helm_residual_invariant ν f u p φ hp hφ z hz]
    exact h.momentum z hz

theorem Helm_pressure_periodic_iff (p φ : Pressure) (hφ : Periodic φ) :
    Periodic p ↔ Periodic (fun w => p w - φ w) := by
  constructor
  · intro hp z hz j
    change p (z.1 + EuclideanSpace.single j 1,z.2) - φ (z.1 + EuclideanSpace.single j 1,z.2) = p z - φ z
    rw [hp z hz j, hφ z hz j]
  · intro hp z hz j
    have h := hp z hz j
    change p (z.1 + EuclideanSpace.single j 1,z.2) - φ (z.1 + EuclideanSpace.single j 1,z.2) = p z - φ z at h
    rw [hφ z hz j] at h
    linarith

end NSLemmas
