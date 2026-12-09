import CloseReadings
import InitialWitness
import NSClose.Literal
import FinalTheorem

/- GCY. Actual book classes and explicit conditional gluing. -/
noncomputable section
namespace CloseReadings.Book
open JustCheckin JustCheckin.Statement Set

def InitialPeriods (u₀ : Space → Space) : Prop :=
  ∀ x j, u₀ (x + EuclideanSpace.single j 1) = u₀ x

def primitiveStart (x : Space) : Space :=
  coordinates.symm (CloseReadings.Witness.v (coordinates x))

theorem coordinates_shift (x : Space) (j : Fin 3) (a : ℝ) :
    coordinates (x + a • EuclideanSpace.single j 1) =
      Function.update (coordinates x) j (coordinates x j + a) := by
  ext i
  by_cases hij : i=j
  · subst i
    simp [coordinates,Function.update,Pi.single_apply]
  · simp [coordinates,Function.update,Pi.single_apply,hij]

theorem primitive_start_periods : InitialPeriods primitiveStart := by
  intro x j
  have h := CloseReadings.Witness.coordinate_periods_v j (coordinates x)
  have he := coordinates_shift x j 1
  simp only [one_smul] at he
  unfold primitiveStart
  congr 1
  rw [he]
  exact h

theorem primitive_start_minimal (j : Fin 3) (a : ℝ) (ha : 0 < a)
    (hp : ∀ x : Space, primitiveStart (x + a • EuclideanSpace.single j 1) = primitiveStart x) :
    1 ≤ a := by
  apply CloseReadings.Witness.coordinate_minimal_v j a ha
  intro y
  have h := congrArg coordinates (hp (coordinates.symm y))
  simpa only [primitiveStart,ContinuousLinearEquiv.apply_symm_apply,coordinates_shift] using h

structure PeriodicSolutionFrom (ν : ℝ) (f : Velocity) (u₀ : Space → Space)
    (u : Velocity) (p : Pressure) : Prop where
  velocity_smooth : Smooth u
  pressure_smooth : Smooth p
  momentum : ∀ z ∈ domain, residual ν f u p z = 0
  incompressible : ∀ z ∈ domain, divergence u z = 0
  initial : ∀ x, u (x,0) = u₀ x
  velocity_periodic : Periodic u
  pressure_periodic : Periodic p

theorem rest_iff_printed_periodic (ν : ℝ) (f u : Velocity) (p : Pressure) :
    PeriodicSolutionFrom ν f (fun _ => 0) u p ↔
      PrintedSolution ν f u p ∧ Periodic p := by
  constructor
  · intro h
    exact ⟨⟨h.velocity_smooth,h.pressure_smooth,h.momentum,h.incompressible,
      h.initial,h.velocity_periodic⟩,h.pressure_periodic⟩
  · rintro ⟨h,hp⟩
    exact ⟨h.velocity_smooth,h.pressure_smooth,h.momentum,h.incompressible,
      h.initial_rest,h.velocity_periodic,hp⟩

theorem periodic_start_defect_zero (u : Velocity) (u₀ : Space → Space)
    (hi : ∀ x, u (x,0) = u₀ x) (hp : InitialPeriods u₀) :
    ∀ x j, NSClose.defect j u (x,0) = 0 := by
  intro x j
  simp [NSClose.defect,NSClose.shift,NSClose.add_dir,hi,hp x j]

/-- The analytic preparatory construction is the explicit tail-map hypothesis. -/
theorem exclusion_transfers_to_prepared_start (ν : ℝ) (f g : Velocity)
    (u₀ : Space → Space)
    (hex : ¬ ∃ u p, PrintedSolution ν f u p ∧ Periodic p)
    (tail : ∀ u p, PeriodicSolutionFrom ν g u₀ u p →
      ∃ v q, PrintedSolution ν f v q ∧ Periodic q) :
    ¬ ∃ u p, PeriodicSolutionFrom ν g u₀ u p := by
  rintro ⟨u,p,h⟩
  exact hex (tail u p h)

theorem forced_periodic_prepared_start_reduction (ν : ℝ) (hν : 0 < ν) :
    ∃ f : Velocity, ForcedBreakdown.PrintedForce f ∧
      ∀ (g : Velocity) (u₀ : Space → Space),
        (∀ u p, PeriodicSolutionFrom ν g u₀ u p →
          ∃ v q, PrintedSolution ν f v q ∧ Periodic q) →
        ¬ ∃ u p, PeriodicSolutionFrom ν g u₀ u p := by
  obtain ⟨f,hf,hex⟩ := ForcedBreakdown.forced_periodic_from_rest ν hν
  exact ⟨f,hf,fun g u₀ htail => exclusion_transfers_to_prepared_start ν f g u₀ hex htail⟩

#print axioms rest_iff_printed_periodic
#print axioms coordinates_shift
#print axioms primitive_start_periods
#print axioms primitive_start_minimal
#print axioms periodic_start_defect_zero
#print axioms exclusion_transfers_to_prepared_start
#print axioms forced_periodic_prepared_start_reduction
#print axioms ForcedBreakdown.forced_periodic_from_rest
#print axioms NSClose.defect_system

end CloseReadings.Book
