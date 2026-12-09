import FullMean

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace InitialGap
open NavierStokes.ProblemStatement NavierStokes

/-- Delayed compression keeps a strictly positive initial interval force-free. -/
theorem compressed_force_zero {f : VelocityField}
    (hf : NavierStokesR3.ProblemStatement.CompactPositiveTimeSupport f)
    {l : ℝ} (hl : 1 < l) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ≤ τ, ∀ x : Space,
      NavierStokesR3.ParabolicScaling.force l f (t,x) = 0 := by
  have hl0 : 0 < l := by linarith
  have hsq : 1 < l^2 := by nlinarith
  let τ : ℝ := (l^2-1)/(2*l^2)
  have hd : 0 < 2*l^2 := by positivity
  have hτ : 0 < τ := div_pos (by linarith) hd
  have he : 2*l^2*τ = l^2-1 := by
    dsimp [τ]
    field_simp
  refine ⟨τ,hτ,?_⟩
  intro t ht x
  have hm : l^2*t ≤ l^2*τ := mul_le_mul_of_nonneg_left ht (sq_nonneg l)
  have hc : NavierStokesR3.ParabolicScaling.clock l t ≤ 0 := by
    unfold NavierStokesR3.ParabolicScaling.clock
    nlinarith
  change l^3 • f (NavierStokesR3.ParabolicScaling.clock l t,l • x) = 0
  rw [hf.eq_zero_of_nonpos hc,smul_zero]

/-- This is the same reconstruction and scaling pipeline as FullMean,
with its positive initial force gap retained. It is not a uniqueness theorem. -/
theorem periodic_zero_mean_force_with_gap (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      PeriodicPaper.CandidateProperties ν u p f K ∧
      (∀ t : ℝ, (∫ x in PeriodicPaper.fundamentalCube, f (t,x)) = 0) ∧
      (∃ τ : ℝ, 0 < τ ∧ ∀ t ≤ τ, ∀ x : Space, f (t,x) = 0) := by
  obtain ⟨u,p,f,K,hc,hM,hrest⟩ := FullMean.selected_compact_mean_zero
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
  obtain ⟨τ,hτ,hgap⟩ := compressed_force_zero hcν.force_support hl
  refine ⟨_,_,_,_,hperiodic,?_,τ,hτ,?_⟩
  · intro t
    rw [ConstructionMean.periodize_cell_integral hf (by norm_num : (1/4 : ℝ) < 1/2)]
    exact ConstructionMean.parabolic_force_mean_zero hMν l t
  · intro t ht x
    unfold PeriodicLocalization.periodize PeriodicLocalization.translate
    simp only [hgap t ht,tsum_zero]

#print axioms compressed_force_zero
#print axioms periodic_zero_mean_force_with_gap
end InitialGap
