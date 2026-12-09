import CoefficientTransport

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open ZeroModeAttempt SmoothingTargetsAttempt ReconstructionAttempt

def analysisCharacter (k : Frequency) (x : NavierStokes.ProblemStatement.Space) : ℂ :=
  Complex.exp (characterLinear (-k) x)

theorem analysisCharacter_eq_phase (k : Frequency) (x : NavierStokes.ProblemStatement.Space) :
    analysisCharacter k x = Complex.exp ((spatialPhase k x : ℂ)*Complex.I) := by
  rw [analysisCharacter,character_eq_mFourier,negative_character_eq_phase]

theorem analysisCharacter_contDiff (k : Frequency) : ContDiff ℝ ∞ (analysisCharacter k) := by
  exact Complex.contDiff_exp.comp (characterLinear (-k)).contDiff

theorem actual_cubeCoeff_hasDerivAt {τ t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (ht : t ∈ Ioo τ 1)
    (j : Fin 3) (k : Frequency) :
    HasDerivAt (fun s => cubeCoeff (fun x => u (s,x)) j k)
      (cubeIntegral (fun x => analysisCharacter k x*(temporalDerivative u t x j : ℂ))) t := by
  have hcomp : ContDiffOn ℝ ∞ (fun z => (u z j : ℂ)) (Ioo τ 1 ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj j : NavierStokes.ProblemStatement.Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hu)
  have hchar : ContDiffOn ℝ ∞ (fun z : ℝ × NavierStokes.ProblemStatement.Space => analysisCharacter k z.2)
      (Ioo τ 1 ×ˢ univ) :=
    ((analysisCharacter_contDiff k).comp contDiff_snd).contDiffOn
  have hF : ContDiffOn ℝ 1
      (fun z : ℝ × NavierStokes.ProblemStatement.Space => analysisCharacter k z.2*(u z j : ℂ))
      (Ioo τ 1 ×ˢ univ) := (hchar.mul hcomp).of_le (by simp)
  have hd := hasDerivAt_cubeIntegral_of_contDiffOn isOpen_Ioo hF ht
  have heq : (fun x => deriv (fun r => analysisCharacter k x*(u (r,x) j : ℂ)) t) =
      (fun x => analysisCharacter k x*(temporalDerivative u t x j : ℂ)) := by
    funext x
    have hc : ContDiffAt ℝ ∞ (fun r => u (r,x)) t :=
      (hu.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have htd := hc.differentiableAt (by simp)
    have hproj := (EuclideanSpace.proj j : NavierStokes.ProblemStatement.Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t htd.hasDerivAt
    have hz := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hproj
    exact (hz.const_mul (analysisCharacter k x)).deriv
  rw [heq] at hd
  simpa only [cubeCoeff,← analysisCharacter_eq_phase] using hd

#print axioms analysisCharacter_eq_phase
#print axioms analysisCharacter_contDiff
#print axioms actual_cubeCoeff_hasDerivAt
end ForcedBreakdownCube
