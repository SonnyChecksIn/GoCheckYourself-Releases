/-
common-force, part A, 28 Oct 2026. GCY.
Assembly. With no hypothesis other than the named viscosity-one small-data statement
`CommonForceLVE.SmallDataGlobalOne`, large-viscosity existence (`CClosures.LargeViscosityExistence`,
unchanged) holds and meaning 1 of the one-push group (`CClosures.CommonPair`) is false.
The named statement itself is NOT proved here.
-/
import CFForceFourier

noncomputable section
open NavierStokes.Comparator Set MeasureTheory
open scoped ContDiff FourierTransform

namespace CommonForceLVE
open CClosures

/-- Small-data global existence at viscosity one implies large-viscosity existence, as stated in
`SettleCommonForce.lean`. -/
theorem lve_of_smallDataGlobalOne (h : SmallDataGlobalOne) : LargeViscosityExistence := by
  intro u₀ f h0 hf
  obtain ⟨M, hM⟩ := force_fsize_bound hf
  exact sol_at_some_viscosity h h0 hf hM

/-- Meaning 1 ("one start and one push defeat every viscosity") is false, given small-data global
existence at viscosity one. -/
theorem not_commonPair_of_smallDataGlobalOne (h : SmallDataGlobalOne) : ¬ CommonPair :=
  commonPair_false_of_LVE (lve_of_smallDataGlobalOne h)

/-- The size used in `SmallDataGlobalOne` is genuine on the printed classes: every Fourier integral
in it is of an integrable function (no junk value), for the start and for every slice of the force
at nonnegative times, and each force slice size decays like `(1 + t)⁻²`. -/
theorem size_is_genuine {u₀ : R3 → R3} {f : R3 → ℝ → R3}
    (h0 : InitialVelocityConditionDecay u₀) (hf : ForceConditionDecay f) :
    (∀ i : Fin 3, Integrable (fun ξ => ‖𝓕 (cpt u₀ i) ξ‖) ∧
        Integrable (fun ξ => ‖𝓕 (cpt u₀ i) ξ‖ ^ 2)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3, Integrable (fun ξ => ‖𝓕 (cpt (fun y => f y t) i) ξ‖) ∧
        Integrable (fun ξ => ‖𝓕 (cpt (fun y => f y t) i) ξ‖ ^ 2)) ∧
      ∃ M : ℝ, ∀ t : ℝ, 0 < t → fsize (fun x => f x t) ≤ M / (1 + t) ^ 2 :=
  ⟨fun i => ⟨start_fourier_integrable h0 i, (start_fourier_sq_integrable h0 i).1⟩,
    fun _ ht i => ⟨slice_fourier_integrable hf ht i, (slice_fourier_sq hf ht i).1⟩,
    force_fsize_bound hf⟩

end CommonForceLVE

#print axioms CommonForceLVE.sol_of_sol_one
#print axioms CommonForceLVE.startOne_class
#print axioms CommonForceLVE.forceOne_class
#print axioms CommonForceLVE.sol_at_some_viscosity
#print axioms CommonForceLVE.force_fsize_bound
#print axioms CommonForceLVE.lve_of_smallDataGlobalOne
#print axioms CommonForceLVE.not_commonPair_of_smallDataGlobalOne
#print axioms CommonForceLVE.size_is_genuine
