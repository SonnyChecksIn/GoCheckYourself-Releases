import FourierSeriesAnalytic

noncomputable section
open Set
open scoped BigOperators Topology InnerProductSpace
namespace ReconstructionAttempt
open ZeroModeAttempt
def toTorus (x : Space) : Torus := fun i => (x i : UnitAddCircle)

theorem character_eq_mFourier (k : Frequency) (x : Space) :
    Complex.exp (characterLinear k x) = UnitAddTorus.mFourier k (toTorus x) := by
  have hi : ⟪wave k,x⟫_ℝ = ∑ i, (k i : ℝ)*x i := by
    change (∑ i, x i*(k i : ℝ)) = _
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,toTorus,fourier_coe_apply,
    Complex.ofReal_one,div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [characterLinear_apply,hi]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weighted_implies_summable_norm (b : Frequency → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : Summable (fun k => Real.exp (ρ*modeRadius k)*‖b k‖)) :
    Summable (fun k => ‖b k‖) := by
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ hb
  intro k
  have hh : 1 ≤ Real.exp (ρ*modeRadius k) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hρ.le (norm_nonneg (wave k)))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (norm_nonneg (b k))

                                                                          
                                                           
theorem quotient_fourier_analytic (v : C(Torus,ℂ)) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : Summable (fun k => Real.exp (ρ*modeRadius k)*‖UnitAddTorus.mFourierCoeff v k‖)) :
    AnalyticOnNhd ℝ (fun x : Space => v (toTorus x)) univ := by
  have hs := (weighted_implies_summable_norm _ hρ hb).of_norm
  have heq : (fun x : Space => v (toTorus x)) =
      (fun x => ∑' k, UnitAddTorus.mFourierCoeff v k*Complex.exp (characterLinear k x)) := by
    funext x
    have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := v) hs (toTorus x)
    simpa only [smul_eq_mul,character_eq_mFourier] using h.tsum_eq.symm
  rw [heq]
  exact fourier_series_analytic _ hρ hb

#print axioms character_eq_mFourier
#print axioms weighted_implies_summable_norm
#print axioms quotient_fourier_analytic
end ReconstructionAttempt
