import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

                                                
                                                                                     

namespace ClayWording.NonlinearSource

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

                                                                        
theorem tangent_balance (u l b : V) (nu : ℝ)
    (hE : 0 < ⟪u, u⟫_ℝ) (hcancel : ⟪u, b⟫_ℝ = 0) :
    let e := ⟪u, u⟫_ℝ
    let z := ⟪u, l⟫_ℝ
    let p := ⟪l, l⟫_ℝ
    let s := ⟪l, b⟫_ℝ
    let variance := p / e - (z / e)^2
    let h := (-nu) • l + b + (nu * z / e) • u
    (-2 * nu^2 * variance + 2 * nu * s / e) + ⟪h, h⟫_ℝ / e +
      nu^2 * variance = ⟪b, b⟫_ℝ / e := by
  dsimp
  have he : ⟪u, u⟫_ℝ ≠ 0 := ne_of_gt hE
  have hbu : ⟪b, u⟫_ℝ = 0 := by rw [real_inner_comm, hcancel]
  have hlu : ⟪l, u⟫_ℝ = ⟪u, l⟫_ℝ := real_inner_comm _ _
  have hbl : ⟪b, l⟫_ℝ = ⟪l, b⟫_ℝ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hbu, hlu, hbl, hcancel]
  field_simp
  <;> ring

                                                                                       
theorem quotient_rate (E Z : ℝ → ℝ) (nu p s t : ℝ)
    (hE : HasDerivAt E (-2 * nu * Z t) t)
    (hZ : HasDerivAt Z (-2 * nu * p + 2 * s) t)
    (hne : E t ≠ 0) :
    HasDerivAt (fun x => nu * Z x / E x)
      (-2 * nu^2 * (p / E t - (Z t / E t)^2) + 2 * nu * s / E t) t := by
  convert (hZ.const_mul nu).div hE hne using 1 <;> field_simp <;> ring

                                                                           
theorem budget_consequences (muT mu0 action variance source cap : ℝ)
    (hbalance : muT + action + variance = mu0 + source)
    (hmu : 0 ≤ muT) (ha : 0 ≤ action) (hv : 0 ≤ variance)
    (hs : source ≤ cap) :
    muT ≤ mu0 + cap ∧ action + variance ≤ mu0 + cap := by
  constructor <;> linarith

                                                                        
theorem integrated_lower_bound (N kappa : ℝ) (hN : 0 < N) (hk : 0 < kappa) :
    (kappa * N^3 / 48) * (1 / (28 * kappa * N^2)) = N / 1344 := by
  field_simp
  <;> ring

end ClayWording.NonlinearSource

#print axioms ClayWording.NonlinearSource.tangent_balance
#print axioms ClayWording.NonlinearSource.quotient_rate
#print axioms ClayWording.NonlinearSource.budget_consequences
#print axioms ClayWording.NonlinearSource.integrated_lower_bound
