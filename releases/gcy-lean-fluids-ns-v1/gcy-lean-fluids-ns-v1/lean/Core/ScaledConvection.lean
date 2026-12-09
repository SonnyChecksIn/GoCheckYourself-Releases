import ConvolutionBound
import AllFrequencySourceBound

noncomputable section
open scoped BigOperators
namespace ForcedBreakdown
open ZeroModeAttempt

def scaledConvection (c : Frequency → Fin 3 → ℂ) (k : Frequency) : Fin 3 → ℂ :=
  -(((2*Real.pi : ℝ) : ℂ)*Complex.I) • fourierProject (fun i => (k i : ℝ)) (sequenceFlux c k)

theorem componentNorm_nonneg (v : Fin 3 → ℂ) : 0 ≤ componentNorm v :=
  Finset.sum_nonneg (fun j _ => norm_nonneg (v j))

theorem scaledConvection_norm_bound (c : Frequency → Fin 3 → ℂ)
    (hc : Summable (fun p => componentNorm (c p))) (k : Frequency) :
    componentNorm (scaledConvection c k) ≤
      4*physicalRadius k*(∑' p, componentNorm (c p)*componentNorm (c (k-p))) := by
  rw [scaledConvection,componentNorm_smul]
  have hn : ‖-(((2*Real.pi : ℝ) : ℂ)*Complex.I)‖ = 2*Real.pi := by
    rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (2:ℝ)*Real.pi)]
  rw [hn]
  calc
    _ ≤ (2*Real.pi)*(4*modeRadius k*(∑' p, componentNorm (c p)*componentNorm (c (k-p)))) :=
      mul_le_mul_of_nonneg_left (projected_sequenceFlux_bound c hc k) (by positivity)
    _ = _ := by dsimp only [physicalRadius]; ring

theorem scaledConvection_heat_bound (c : Frequency → Fin 3 → ℂ)
    (hc : Summable (fun p => componentNorm (c p)))
    (α ν s t N : ℝ) (hα : 0 ≤ α) (hν : 0 < ν) (hs : 0 ≤ s) (hst : s < t) (hN : 0 ≤ N)
    (hfs : Summable (fun p => Real.exp (α*Real.sqrt (ν*s)*min (physicalRadius p) N)*componentNorm (c p))) :
    let W := ∑' p, Real.exp (α*Real.sqrt (ν*s)*min (physicalRadius p) N)*componentNorm (c p)
    let H := fun k => Real.exp (α*Real.sqrt (ν*t)*min (physicalRadius k) N-ν*(t-s)*(physicalRadius k)^2)*
      componentNorm (scaledConvection c k)
    Summable H ∧ (∑' k, H k) ≤ 4*(Real.exp (α^2/2)/Real.sqrt (ν*(t-s)))*W^2 :=
  full_heat_source_sum_bound (fun p => componentNorm (c p)) (fun k => componentNorm (scaledConvection c k))
    (fun p => componentNorm_nonneg _) (fun k => componentNorm_nonneg _)
    α ν s t N hα hν hs hst hN hfs (scaledConvection_norm_bound c hc)

#print axioms componentNorm_nonneg
#print axioms scaledConvection_norm_bound
#print axioms scaledConvection_heat_bound
end ForcedBreakdown
