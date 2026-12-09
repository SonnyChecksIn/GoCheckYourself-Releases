import HeatSmoothing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace ForcedBreakdown

theorem integral_fourier_product {G X : Type*} [AddCommGroup G] [Countable G]
    [MeasurableSpace X] (μ : Measure X) (φ : G → X → ℂ)
    (hφ : ∀ k, AEStronglyMeasurable (φ k) μ) (hunit : ∀ k x, ‖φ k x‖ = 1)
    (hmul : ∀ k p x, φ k x*φ p x = φ (k+p) x)
    (a : G → ℂ) (ha : Summable (fun p => ‖a p‖))
    (f g : X → ℂ) (hg : Integrable g μ)
    (hf : ∀ x, f x = ∑' p, a p*φ (-p) x) (k : G) :
    (∫ x, φ k x*(f x*g x) ∂μ) =
      ∑' p, a p*(∫ x, φ (k-p) x*g x ∂μ) := by
  let F : G → X → ℂ := fun p x => a p*φ (k-p) x*g x
  have hnorm (p : G) (x : X) : ‖F p x‖ = ‖a p‖*‖g x‖ := by
    simp only [F,norm_mul,hunit,mul_one]
  have hF (p : G) : Integrable (F p) μ := by
    apply (hg.norm.const_mul ‖a p‖).mono'
      ((aestronglyMeasurable_const.mul (hφ (k-p))).mul hg.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => (hnorm p x).le)
  have hsum : Summable (fun p => ∫ x, ‖F p x‖ ∂μ) := by
    simp_rw [hnorm,integral_const_mul]
    exact ha.mul_right _
  have heq (x : X) : φ k x*(f x*g x) = ∑' p, F p x := by
    rw [hf,← tsum_mul_right,← tsum_mul_left]
    apply tsum_congr
    intro p
    dsimp only [F]
    calc
      _ = a p*(φ k x*φ (-p) x)*g x := by ring
      _ = _ := by rw [hmul,← sub_eq_add_neg]
  simp_rw [heq]
  rw [← integral_tsum_of_summable_integral_norm hF hsum]
  apply tsum_congr
  intro p
  dsimp only [F]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

#print axioms integral_fourier_product
end ForcedBreakdown
