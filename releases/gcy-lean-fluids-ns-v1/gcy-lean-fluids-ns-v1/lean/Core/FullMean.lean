import ConstructionMean
import NavierStokes.R3.ActualCandidate
import NavierStokes.PeriodicPaperTheorem

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology
set_option maxHeartbeats 3000000
namespace FullMean
open NavierStokes.ProblemStatement
open NavierStokes

/-- The selected raw stages, with the force rebuilt by the unchanged
CandidateFromLimits.force formula used in the source assembly. -/
theorem selected_compact_mean_zero :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K ∧
      (∀ t : ℝ, (∫ x : Space, f (t,x)) = 0) ∧
      (∀ t : ℝ, |t| ≤ 3/8 → ∀ x : Space, u (t,x) = 0 ∧ p (t,x) = 0) := by
  obtain ⟨a,hsel,ea,eb,ep,oldForce,hold,_⟩ := ActualCandidateAssembly.selected_witness
  rcases hsel with ⟨hal,hap,had,ham,hat,hgap,hs,hz⟩
  let ar : ℕ → ℝ := fun j => (a j : ℝ)
  let A := SolenoidalDiagonal.potentialSum ar
    (PhysicalWaveSum.physicalQ CorrectionInitialization.ActualPrimary.h)
    ActualCandidateAssembly.selectedPotentialStages
  let B := SolenoidalDiagonal.potentialSum ar
    (PhysicalWaveSum.physicalQ CorrectionInitialization.ActualPrimary.h)
    ActualCandidateAssembly.selectedDirectStages
  let P := SolenoidalDiagonal.potentialSum ar
    (PhysicalWaveSum.physicalQ CorrectionInitialization.ActualPrimary.h)
    ActualCandidateAssembly.selectedPressureStages
  have hA : ContDiffOn ℝ ∞ A (SpacetimeEndpoint.openPast 1) :=
    hs.potential.mono (fun _ hx => hx.1)
  have hB : ContDiffOn ℝ ∞ B (SpacetimeEndpoint.openPast 1) :=
    hs.direct.mono (fun _ hx => hx.1)
  have hP : ContDiffOn ℝ ∞ P (SpacetimeEndpoint.openPast 1) :=
    hs.pressure.mono (fun _ hx => hx.1)
  let U := MixedPeriodicAssembly.periodicVelocity A B
  let Q := SpatialLocalization.periodicPressure P
  have hU : ContDiffOn ℝ ∞ U preSingularDomain :=
    MixedPeriodicAssembly.periodicVelocity_smoothOn
      (hA.mono (fun _ hx => ⟨hx.1.2,hx.2⟩))
      (hB.mono (fun _ hx => ⟨hx.1.2,hx.2⟩))
  have hQ : ContDiffOn ℝ ∞ Q preSingularDomain :=
    SpatialLocalization.periodicPressure_smoothOn
      (hP.mono (fun _ hx => ⟨hx.1.2,hx.2⟩))
  let L := MixedPeriodicAssembly.boundaryLimits A B P ea eb ep
  have hlim := MixedPeriodicAssembly.boundaryLimits_locallyUniform hz ea eb ep
  let f := CandidateFromLimits.force U Q hU hQ L hlim
  have hf : ContDiff ℝ ∞ f := CandidateFromLimits.force_smooth U Q hU hQ L hlim
  have hnew : CandidateProperties (R3CompactCandidate.periodicVelocity A B)
      (R3CompactCandidate.periodicPressure P) f := by
    refine ⟨hold.velocity_smooth,hold.pressure_smooth,hf.contDiffOn,
      hold.velocity_periodic,hold.pressure_periodic,?_,hold.zero_initial_velocity,
      CandidateFromLimits.force_time_support U Q hU hQ L hlim,
      hold.divergence_free,?_,hold.speed_unbounded⟩
    · intro t _ x i
      exact CandidateFromLimits.force_periodic U Q hU hQ L hlim
        (MixedPeriodicAssembly.periodicVelocity_periodic A B (Ico 0 1))
        (SpatialLocalization.periodicPressure_periodic P (Ico 0 1))
        t (mem_univ t) x i
    · intro t ht x
      exact (CandidateFromLimits.force_eq_activated_residual U Q hU hQ L hlim
        ht.1.le ht.2 x).symm
  have hc := NavierStokesR3.ActualCandidate.of_localized_fields hnew hf
  refine ⟨_,_,_,_,hc,?_,?_⟩
  · intro t
    exact ConstructionMean.positive_time_force_mean_zero
      (ConstructionMean.compact_borel_force_mean_zero
        (CandidateFromLimits.tracedResidual_smooth U Q hU hQ L hlim) rfl hnew
        (fun r hr x => CandidateFromLimits.force_zero_nonpos U Q hU hQ L hlim hr x)) t
  · intro t ht x
    exact ⟨TimeLocalization.activatedVelocity_zero_early _ ht x,
      TimeLocalization.activatedPressure_zero_early _ ht x⟩

/-- OpenAI's forced periodic force with an exactly zero mean force, obtained through the source's
viscosity scaling, delayed compression and lattice periodization. -/
theorem periodic_zero_mean_force (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      PeriodicPaper.CandidateProperties ν u p f K ∧
      ¬ Nonempty (PeriodicPaper.GlobalSmoothSolution ν f) ∧
      (∀ t : ℝ, (∫ x in PeriodicPaper.fundamentalCube, f (t,x)) = 0) := by
  obtain ⟨u,p,f,K,hc,hM,hrest⟩ := selected_compact_mean_zero
  let uν := NavierStokesR3.ViscosityScaling.scaledVelocity ν u
  let pν := NavierStokesR3.ViscosityScaling.scaledPressure ν p
  let fν := NavierStokesR3.ViscosityScaling.scaledVelocity ν f
  have hcν := NavierStokesR3.ViscosityScaling.candidate_at_viscosity hc hν
  have hMν : ∀ t : ℝ, (∫ x : Space, fν (t,x)) = 0 := by
    intro t
    exact ConstructionMean.spatial_rescale_mean_zero hM (Real.sqrt ν) (Real.sqrt ν)⁻¹ t
  have hrestν : ∀ t : ℝ, |t| ≤ 3/8 → ∀ x : Space,
      uν (t,x) = 0 ∧ pν (t,x) = 0 := by
    intro t ht x
    constructor
    · change Real.sqrt ν • u (t,(Real.sqrt ν)⁻¹ • x) = 0
      rw [(hrest t ht _).1,smul_zero]
    · change ν • p (t,(Real.sqrt ν)⁻¹ • x) = 0
      rw [(hrest t ht _).2,smul_zero]
  obtain ⟨l,hl,hK,hu,hp,hf⟩ := PeriodicPaper.exists_compression_scale hcν
  have hcompressed := NavierStokesR3.ParabolicScaling.compressedCandidate hcν hrestν hl
  have hperiodic := PeriodicPaper.of_compact_candidate hcompressed hK hu hp hf
  refine ⟨_,_,_,_,hperiodic,hperiodic.no_global_solution hν,?_⟩
  intro t
  rw [ConstructionMean.periodize_cell_integral hf (by norm_num : (1/4 : ℝ) < 1/2)]
  exact ConstructionMean.parabolic_force_mean_zero hMν l t

#print axioms selected_compact_mean_zero
#print axioms periodic_zero_mean_force
end FullMean
