import Mathlib.Tactic

                                                
                                                                                                     

namespace ClayWording.NonlinearSource.ProjectedConstants

theorem stretching_margin (s s0 A : ℝ)
    (h0 : A/36 ≤ s0) (he : |s-s0| ≤ A/72) : A/72 ≤ s := by
  have h := neg_le_of_abs_le he
  linarith

theorem laplacian_margin (k N : ℝ) :
    k^2*N^4+(1/2:ℝ)*(19*k*N^2)^2 ≤ 200*k^2*N^4 := by
  nlinarith [sq_nonneg (k*N^2)]

theorem projected_integrand_lower (s e v k N : ℝ)
    (he : 0 < e) (hv : 0 < v) (hk : 0 < k) (hN : 0 < N)
    (hs : k^3*N^7/5184 ≤ s^2)
    (hd : e^2*v ≤ 300*k^2*N^4) :
    k*N^3/1555200 ≤ s^2/(e^2*v) := by
  apply (le_div_iff₀ (by positivity : 0 < e^2*v)).mpr
  calc
    (k*N^3/1555200)*(e^2*v) ≤ (k*N^3/1555200)*(300*k^2*N^4) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = k^3*N^7/5184 := by ring
    _ ≤ s^2 := hs

theorem projected_integral_constant (k N : ℝ) (hk : 0 < k) (hN : 0 < N) :
    (k*N^3/1555200)*(1/(2880*k*N^2)) = N/4478976000 := by
  field_simp
  <;> ring

end ClayWording.NonlinearSource.ProjectedConstants

#print axioms ClayWording.NonlinearSource.ProjectedConstants.stretching_margin
#print axioms ClayWording.NonlinearSource.ProjectedConstants.laplacian_margin
#print axioms ClayWording.NonlinearSource.ProjectedConstants.projected_integrand_lower
#print axioms ClayWording.NonlinearSource.ProjectedConstants.projected_integral_constant
