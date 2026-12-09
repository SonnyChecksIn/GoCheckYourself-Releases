import CoefficientTransport
import CubeSlabRegularity
import FrequencyGeometry

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open NavierStokes.PeriodicUniqueness ZeroModeAttempt SmoothingTargetsAttempt

def actualWeightedSum (u : VelocityField) (a ν : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ForcedBreakdown.boundedWeightSum ForcedBreakdown.physicalRadius
    (fun s k => componentCoefficientSum u (a+s) k) (fun s => Real.sqrt (ν*s)) N s

theorem actual_component_sum_summable {τ t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u) (ht : t ∈ Ioo τ 1) :
    Summable (componentCoefficientSum u t) := by
  have hus : ContDiff ℝ ∞ (fun x => u (t,x)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)
  exact summable_sum (fun j _ => actual_cubeCoeff_norm_summable hus (hup t ht) j)

theorem actualWeightedSum_continuousOn {τ a L ν : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ))
    (hup : UnitSpatialPeriodsOn (Ioo τ 1) u) (hν : 0 < ν)
    (hslab : Icc a (a+L) ⊆ Ioo τ 1) (N : ℕ) :
    ContinuousOn (actualWeightedSum u a ν N) (Icc 0 L) := by
  obtain ⟨C,hC,hb⟩ := componentCoefficientSum_uniform_decay hu hup hslab
  let f : ℝ → Frequency → ℝ := fun s k => componentCoefficientSum u (a+s) k
  have htime (s : ℝ) (hs : s ∈ Icc 0 L) : a+s ∈ Icc a (a+L) :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hfc (k : Frequency) : ContinuousOn (fun s => f s k) (Icc 0 L) := by
    change ContinuousOn ((fun t => componentCoefficientSum u t k) ∘ (fun s => a+s)) (Icc 0 L)
    exact (componentCoefficientSum_continuousOn hu k).comp
      (continuous_const.add continuous_id).continuousOn (fun s hs => hslab (htime s hs))
  have hρ : ContinuousOn (fun s : ℝ => Real.sqrt (ν*s)) (Icc 0 L) :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
  have hρb (s : ℝ) (hs : s ∈ Icc 0 L) : Real.sqrt (ν*s) ≤ Real.sqrt (ν*L) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 hν.le)
  have hfb (s : ℝ) (hs : s ∈ Icc 0 L) (k : Frequency) : ‖f s k‖ ≤
      C*(ForcedBreakdown.integerDecay (k 0)*ForcedBreakdown.integerDecay (k 1)*ForcedBreakdown.integerDecay (k 2)) :=
    hb (a+s) (htime s hs) k
  exact ForcedBreakdown.lattice_coefficient_sum_continuousOn (Icc 0 L) f
    (fun s => Real.sqrt (ν*s)) ForcedBreakdown.physicalRadius C (Real.sqrt (ν*L)) hC (Real.sqrt_nonneg _)
    hfc hρ hρb ForcedBreakdown.physicalRadius_nonneg hfb N

theorem actualWeightedSum_zero (u : VelocityField) (a ν : ℝ) (N : ℕ) :
    actualWeightedSum u a ν N 0 = ∑' k, componentCoefficientSum u a k := by
  simp only [actualWeightedSum,ForcedBreakdown.boundedWeightSum,mul_zero,Real.sqrt_zero,
    zero_mul,Real.exp_zero,one_mul,add_zero]

def linearBudget (u : VelocityField) (a : ℝ) : ℝ :=
  Real.exp (1/4)*(∑' k, componentCoefficientSum u a k)
def smoothingBudget (u : VelocityField) (a : ℝ) : ℝ := max 1 (linearBudget u a)
def nonlinearBudget (ν : ℝ) : ℝ := 4*Real.exp (1/2)/Real.sqrt ν

theorem smoothingBudget_pos (u : VelocityField) (a : ℝ) : 0 < smoothingBudget u a :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)

theorem initial_weighted_sum_le_budget (u : VelocityField) (a ν : ℝ) (N : ℕ) :
    actualWeightedSum u a ν N 0 ≤ smoothingBudget u a := by
  rw [actualWeightedSum_zero]
  have hM : 0 ≤ ∑' k, componentCoefficientSum u a k :=
    tsum_nonneg (fun k => componentCoefficientSum_nonneg u a k)
  have hE : 1 ≤ Real.exp (1/4) := Real.one_le_exp_iff.mpr (by norm_num)
  calc
    _ ≤ Real.exp (1/4)*(∑' k, componentCoefficientSum u a k) := by nlinarith
    _ ≤ _ := le_max_right _ _

theorem nonlinearBudget_nonneg (ν : ℝ) : 0 ≤ nonlinearBudget ν := by
  dsimp [nonlinearBudget]
  positivity

#print axioms actual_component_sum_summable
#print axioms actualWeightedSum_continuousOn
#print axioms actualWeightedSum_zero
#print axioms smoothingBudget_pos
#print axioms initial_weighted_sum_le_budget
#print axioms nonlinearBudget_nonneg
end ForcedBreakdownCube
