import NavierStokes.PeriodicCandidateReplay

noncomputable section
namespace FreshExtraction
open Set NavierStokesR3.ProblemStatement

                                                                             
                                                                            
def OriginalRestConclusion (ν : ℝ) : Prop :=
  ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
    CandidateProperties ν u p f K ∧
    ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
    ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : Space,
      u (t,x) = 0 ∧ p (t,x) = 0

                                                                                  
def PeriodicRestConclusion (ν : ℝ) : Prop :=
  ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
    CandidateProperties ν u p f K ∧
    ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : Space,
      u (t,x) = 0 ∧ p (t,x) = 0

theorem project_original (ν : ℝ) :
    OriginalRestConclusion ν → PeriodicRestConclusion ν := by
  rintro ⟨u,p,f,K,hc,hno,hrest⟩
  exact ⟨u,p,f,K,hc,hrest⟩

theorem adapter_has_needed_statement (ν : ℝ) (hν : 0 < ν) :
    PeriodicRestConclusion ν :=
  NavierStokes.PeriodicCandidateReplay.candidate_from_rest ν hν

end FreshExtraction
#print axioms FreshExtraction.project_original
#print axioms FreshExtraction.adapter_has_needed_statement
