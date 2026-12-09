import CoefficientTransport
import CubeWeights
import SmallTime

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace ForcedBreakdownCube
open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open ZeroModeAttempt SmoothingTargetsAttempt

def ActualQuadraticEstimate : Prop :=
  ∀ (ν τ : ℝ) (u : VelocityField) (q : PressureField), 0 < ν → τ < 1 →
    ContDiffOn ℝ ∞ u (Ioo τ 1 ×ˢ univ) →
    ContDiffOn ℝ ∞ q (Ioo τ 1 ×ˢ univ) →
    UnitSpatialPeriodsOn (Ioo τ 1) u → UnitSpatialPeriodsOn (Ioo τ 1) q →
    (∀ t ∈ Ioo τ 1, ∀ x, spatialDivergence u t x = 0) →
    (∀ t ∈ Ioo τ 1, ∀ x, NavierStokesR3.ProblemStatement.navierStokesResidual ν u q t x = 0) →
    ∀ (N : ℕ) t, t ∈ Icc 0 ((1-τ)/4) →
      actualWeightedSum u ((τ+1)/2) ν N t ≤ linearBudget u ((τ+1)/2)+
        nonlinearBudget ν*(∫ s in (0:ℝ)..t,
          (t-s)^(-(1:ℝ)/2)*(actualWeightedSum u ((τ+1)/2) ν N s)^2)

theorem nonzeroGevreySlice_of_actualQuadraticEstimate (hQ : ActualQuadraticEstimate) :
    NonzeroGevreySlice := by
  intro ν τ u q hν hτ hu hq hup hqp hdiv hNS
  let a : ℝ := (τ+1)/2
  let L : ℝ := (1-τ)/4
  have hL : 0 < L := by dsimp [L]; linarith
  have hslab : Icc a (a+L) ⊆ Ioo τ 1 := by
    intro t ht
    dsimp [a,L] at ht
    constructor <;> linarith [ht.1,ht.2]
  let A : ℝ := smoothingBudget u a
  let C : ℝ := nonlinearBudget ν
  have hA : 0 < A := smoothingBudget_pos u a
  have hC : 0 ≤ C := nonlinearBudget_nonneg ν
  obtain ⟨T,hT,hTL,hsmall⟩ := ForcedBreakdown.exists_small_bootstrap_time L A C hL hA hC
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 L := fun s hs => ⟨hs.1,hs.2.trans hTL⟩
  have htime (s : ℝ) (hs : s ∈ Icc 0 L) : a+s ∈ Ioo τ 1 :=
    hslab ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let f : ℝ → Frequency → ℝ := fun s k => componentCoefficientSum u (a+s) k
  let ρ : ℝ → ℝ := fun s => Real.sqrt (ν*s)
  have hfc (s : ℝ) (hs : s ∈ Icc 0 T) : Summable (f s) :=
    actual_component_sum_summable hu hup (htime s (hsub hs))
  have hcont (N : ℕ) : ContinuousOn (ForcedBreakdown.boundedWeightSum ForcedBreakdown.physicalRadius f ρ N) (Icc 0 T) :=
    (actualWeightedSum_continuousOn hu hup hν hslab N).mono hsub
  have hzero (N : ℕ) : ForcedBreakdown.boundedWeightSum ForcedBreakdown.physicalRadius f ρ N 0 ≤ A :=
    initial_weighted_sum_le_budget u a ν N
  have hLA : linearBudget u a ≤ A := le_max_right _ _
  have hQpoint (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ForcedBreakdown.boundedWeightSum ForcedBreakdown.physicalRadius f ρ N t ≤ A+C*(∫ s in (0:ℝ)..t,
        (t-s)^(-(1:ℝ)/2)*(ForcedBreakdown.boundedWeightSum ForcedBreakdown.physicalRadius f ρ N s)^2) := by
    have h := hQ ν τ u q hν hτ hu hq hup hqp hdiv hNS N t (hsub ht)
    change actualWeightedSum u a ν N t ≤ linearBudget u a+C*(∫ s in (0:ℝ)..t,
      (t-s)^(-(1:ℝ)/2)*(actualWeightedSum u a ν N s)^2) at h
    exact h.trans (add_le_add hLA le_rfl)
  have hfull := ForcedBreakdown.exponential_summable_of_bootstrap ForcedBreakdown.physicalRadius f ρ T A C
    ForcedBreakdown.physicalRadius_nonneg (fun s hs k => componentCoefficientSum_nonneg u (a+s) k)
    hfc (fun s hs => Real.sqrt_nonneg _) hT.le hA hC hsmall hcont hzero hQpoint
  let σ : ℝ := T/2
  have hσpos : 0 < σ := by dsimp [σ]; linarith
  have hσ : σ ∈ Icc (0:ℝ) T := ⟨hσpos.le,by dsimp [σ]; linarith⟩
  have hρpos : 0 < 2*Real.pi*ρ σ :=
    mul_pos (by positivity : 0 < (2:ℝ)*Real.pi) (Real.sqrt_pos.mpr (mul_pos hν hσpos))
  refine ⟨a+σ,htime σ (hsub hσ),2*Real.pi*ρ σ,hρpos,?_⟩
  intro j
  have htotal := (hfull σ hσ).1
  have hcomp := ForcedBreakdown.component_weighted_summable ForcedBreakdown.physicalRadius (f σ)
    (fun j k => ‖cubeCoeff (fun x => u (a+σ,x)) j k‖) (ρ σ) htotal
    (fun j k => norm_nonneg _) (fun j k =>
      Finset.single_le_sum (fun i _ => norm_nonneg (cubeCoeff (fun x => u (a+σ,x)) i k)) (Finset.mem_univ j))
  have hscale (k : Frequency) : ρ σ*ForcedBreakdown.physicalRadius k = (2*Real.pi*ρ σ)*modeRadius k := by
    dsimp only [ForcedBreakdown.physicalRadius]
    ring
  have hj : Summable (fun k => Real.exp ((2*Real.pi*ρ σ)*modeRadius k)*
      ‖cubeCoeff (fun x => u (a+σ,x)) j k‖) :=
    (hcomp j).congr (fun k => by rw [hscale])
  exact (weighted_summable_iff_eraseZero _ _).mp hj

#print ActualQuadraticEstimate
#print axioms nonzeroGevreySlice_of_actualQuadraticEstimate
end ForcedBreakdownCube
