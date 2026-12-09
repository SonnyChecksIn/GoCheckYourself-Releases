import ForceEquivalence
noncomputable section
open Set
open scoped ContDiff
namespace ForcedBreakdown
open JustCheckin

                                                                              
                                                                      
                                                                                          
structure PrintedForce (f : Velocity) : Prop where
  smooth : Smooth f
  periodic : Statement.Periodic f
  decay : ∀ (α : Fin 3 → ℕ) (m K : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ domain, ‖Statement.mixedPartial α m f z‖ ≤ C * (1 + |z.2|) ^ (-(K : ℝ))

theorem printed_force_iff_admissible (f : Velocity) :
    PrintedForce f ↔ Statement.ForceAdmissible f := by
  constructor
  · intro h
    refine ⟨h.smooth,h.periodic,?_⟩
    intro α m N hN
    obtain ⟨C,hC,hb⟩ := h.decay α m ⌈N⌉₊
    refine ⟨C,hC,?_⟩
    intro z hz
    calc
      ‖Statement.mixedPartial α m f z‖ ≤ C * (1 + |z.2|) ^ (-(⌈N⌉₊ : ℝ)) := hb z hz
      _ ≤ C * (1 + |z.2|) ^ (-N) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.2])
        exact neg_le_neg (Nat.le_ceil N)
  · intro h
    exact ⟨h.force_smooth,h.force_periodic,fun α m K => h.force_decay α m (K : ℝ) (Nat.cast_nonneg K)⟩

theorem printed_force_iff_comparator (f : Velocity) :
    PrintedForce f ↔ NavierStokes.Comparator.ForceConditionPeriodic (Function.curry f) :=
  (printed_force_iff_admissible f).trans (ForceBridge.forcing_iff f)
end ForcedBreakdown
#print axioms ForcedBreakdown.printed_force_iff_comparator
