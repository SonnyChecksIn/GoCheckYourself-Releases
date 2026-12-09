import CoefficientTransport
import CubeConvolution
import SpaceTimeRegularity
import BoundedWeightContinuity

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness ZeroModeAttempt SmoothingTargetsAttempt

def componentCoefficientSum (u : VelocityField) (t : ℝ) (k : Frequency) : ℝ :=
  ∑ j : Fin 3, ‖cubeCoeff (fun x => u (t,x)) j k‖

theorem actual_tripleElliptic_smoothOn {τ : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (j : Fin 3) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × Space => tripleElliptic (fun x => (u (z.1,x) j : ℂ)) z.2)
      (Ioo τ 1 ×ˢ univ) := by
  have hc : ContDiffOn ℝ ∞ (fun z => (u z j : ℂ)) (Ioo τ 1 ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hu)
  exact ForcedBreakdown.threeSliceElliptic_smoothOn isOpen_Ioo hc
    ((1/(4*Real.pi^2) : ℝ) : ℂ) (coordinateVector 0) (coordinateVector 1) (coordinateVector 2)

theorem actual_cubeCoeff_uniform_decay {τ a b : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u) (hab : Icc a b ⊆ Ioo τ 1) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ k : Frequency,
      ‖cubeCoeff (fun x => u (t,x)) j k‖ ≤
        C*(ForcedBreakdown.integerDecay (k 0)*ForcedBreakdown.integerDecay (k 1)*ForcedBreakdown.integerDecay (k 2)) := by
  let F : ℝ × Space → ℂ := fun z => tripleElliptic (fun x => (u (z.1,x) j : ℂ)) z.2
  let lift : ℝ × Coords → ℝ × Space := fun z => (z.1,toSpace z.2)
  have hF : ContinuousOn F (Ioo τ 1 ×ˢ univ) := (actual_tripleElliptic_smoothOn hu j).continuousOn
  have hlift : ContinuousOn lift (Icc a b ×ˢ cube) :=
    (continuous_fst.prodMk (toSpace.continuous.comp continuous_snd)).continuousOn
  have hmap : MapsTo lift (Icc a b ×ˢ cube) (Ioo τ 1 ×ˢ univ) :=
    fun z hz => ⟨hab hz.1,mem_univ _⟩
  have hc : ContinuousOn (F ∘ lift) (Icc a b ×ˢ cube) := hF.comp hlift hmap
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (show IsCompact cube from isCompact_Icc)).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht k
  have hus : ContDiff ℝ ∞ (fun x => u (t,x)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨hab ht,mem_univ x⟩)
  have hfs : ContDiff ℝ ∞ (fun x => (u (t,x) j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (component_contDiff hus j)
  have hfp : UnitPeriods (fun x => (u (t,x) j : ℂ)) := by
    intro x i
    exact congrArg (fun y : Space => (y j : ℂ)) (hup t (hab ht) x i)
  have hb := cubeTransform_bound_of_triple_bound hfs hfp (max C 0)
    (fun y hy => (hC (t,y) ⟨ht,hy⟩).trans (le_max_left _ _)) k
  simpa only [cubeTransform_eq_cubeCoeff] using hb

theorem actual_cubeCoeff_continuousOn {τ : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (j : Fin 3) (k : Frequency) :
    ContinuousOn (fun t => cubeCoeff (fun x => u (t,x)) j k) (Ioo τ 1) := by
  intro t ht
  exact (actual_cubeCoeff_hasDerivAt hu ht j k).continuousAt.continuousWithinAt

theorem componentCoefficientSum_nonneg (u : VelocityField) (t : ℝ) (k : Frequency) :
    0 ≤ componentCoefficientSum u t k := Finset.sum_nonneg (fun j _ => norm_nonneg _)

theorem componentCoefficientSum_continuousOn {τ : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ)) (k : Frequency) :
    ContinuousOn (fun t => componentCoefficientSum u t k) (Ioo τ 1) :=
  continuousOn_finsetSum _ (fun j _ => (actual_cubeCoeff_continuousOn hu j k).norm)

theorem componentCoefficientSum_uniform_decay {τ a b : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u) (hab : Icc a b ⊆ Ioo τ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ k : Frequency,
      ‖componentCoefficientSum u t k‖ ≤
        C*(ForcedBreakdown.integerDecay (k 0)*ForcedBreakdown.integerDecay (k 1)*ForcedBreakdown.integerDecay (k 2)) := by
  choose C hC hb using (fun j : Fin 3 => actual_cubeCoeff_uniform_decay hu hup hab j)
  refine ⟨∑ j : Fin 3, C j,Finset.sum_nonneg (fun j _ => hC j),?_⟩
  intro t ht k
  rw [Real.norm_eq_abs,abs_of_nonneg (componentCoefficientSum_nonneg u t k)]
  calc
    _ ≤ ∑ j : Fin 3, C j*(ForcedBreakdown.integerDecay (k 0)*ForcedBreakdown.integerDecay (k 1)*ForcedBreakdown.integerDecay (k 2)) :=
      Finset.sum_le_sum (fun j _ => hb j t ht k)
    _ = _ := by rw [Finset.sum_mul]

#print axioms actual_tripleElliptic_smoothOn
#print axioms actual_cubeCoeff_uniform_decay
#print axioms actual_cubeCoeff_continuousOn
#print axioms componentCoefficientSum_nonneg
#print axioms componentCoefficientSum_continuousOn
#print axioms componentCoefficientSum_uniform_decay
end ForcedBreakdownCube
