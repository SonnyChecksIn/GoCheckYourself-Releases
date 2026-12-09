import InitialWitness

/- GCY. Coordinate calculus for the explicit obstruction. -/
noncomputable section
namespace CloseReadings.Witness

def nonlinear (x : X) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, v x j * d j (fun y => v y i) x

theorem nonlinear_formula (x : X) :
    nonlinear x = ![k*s (x 0)*c (x 1),k*(s (x 1)+s (x 2))*c (x 0),0] := by
  funext i
  unfold nonlinear
  simp only [gradient_v]
  fin_cases i <;> simp [J,v,Fin.sum_univ_three] <;> ring

def nonlinearDiv (x : X) : ℝ :=
  ∑ i : Fin 3, d i (fun y => nonlinear y i) x

theorem nonlinearDiv_formula (x : X) :
    nonlinearDiv x = 2*k^2*c (x 0)*c (x 1) := by
  simp [nonlinearDiv,Fin.sum_univ_three,d,nonlinear_formula,Function.update,
    deriv_mul_const,deriv_const_mul,(hs _).differentiableAt]
  ring

theorem nonlinearDiv_origin : nonlinearDiv (fun _ => 0) = 2*k^2 := by
  simp [nonlinearDiv_formula,c]

theorem nonlinearDiv_origin_ne_zero : nonlinearDiv (fun _ => 0) ≠ 0 := by
  rw [nonlinearDiv_origin]
  exact ne_of_gt (mul_pos (by norm_num) (pow_pos k_pos 2))

def omegaSecond (x : X) : ℝ :=
  d 2 (fun y => v y 0) x - d 0 (fun y => v y 2) x

theorem omegaSecond_formula (x : X) : omegaSecond x = k*c (x 2) := by
  simp [omegaSecond,gradient_v,J]

theorem derivative_omegaSecond (i : Fin 3) (x : X) :
    d i omegaSecond x = if i=2 then -k^2*s (x 2) else 0 := by
  fin_cases i <;> simp [d,omegaSecond_formula,Function.update,deriv_const_mul,
    (hc _).differentiableAt] <;> ring

def lapOmegaSecond (x : X) : ℝ := ∑ i : Fin 3, d i (fun y => d i omegaSecond y) x

theorem lapOmegaSecond_formula (x : X) : lapOmegaSecond x = -k^3*c (x 2) := by
  simp only [lapOmegaSecond,derivative_omegaSecond]
  simp [Fin.sum_univ_three,d,Function.update,
    deriv_const_mul,(hs _).differentiableAt]
  ring

def curlNonlinearSecond (x : X) : ℝ :=
  d 2 (fun y => nonlinear y 0) x - d 0 (fun y => nonlinear y 2) x

theorem curlNonlinearSecond_zero (x : X) : curlNonlinearSecond x = 0 := by
  simp [curlNonlinearSecond,d,nonlinear_formula,Function.update]

theorem frozen_curl_obstruction_origin (ν : ℝ) (hν : 0 < ν) :
    curlNonlinearSecond (fun _ => 0) - ν*lapOmegaSecond (fun _ => 0) ≠ 0 := by
  rw [curlNonlinearSecond_zero,lapOmegaSecond_formula]
  simp only [c,mul_zero,Real.cos_zero,mul_one,zero_sub,mul_neg,neg_neg]
  exact ne_of_gt (mul_pos hν (pow_pos k_pos 3))

def gaussian (x : X) : ℝ := Real.exp (-(x 0^2+x 1^2+x 2^2))
def swirl (x : X) : Fin 3 → ℝ := ![-x 1*gaussian x,x 0*gaussian x,0]

theorem gaussian_axis_derivative :
    deriv (fun r : ℝ => r*Real.exp (-r^2)) 0 = 1 := by
  have h := (hasDerivAt_id (0:ℝ)).mul (((hasDerivAt_id (0:ℝ)).pow 2).neg.exp)
  simp only [Pi.pow_apply,Pi.neg_apply,id_eq] at h
  have he : (id * (fun r : ℝ => Real.exp (-r^2))) =
      (fun r : ℝ => r*Real.exp (-r^2)) := by funext r; rfl
  rw [he] at h
  simpa using h.deriv

theorem swirl_gradient_origin (i j : Fin 3) :
    d j (fun y => swirl y i) (fun _ => 0) =
      (![![0,-1,0],![1,0,0],![0,0,0]] : Fin 3 → Fin 3 → ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [d,swirl,gaussian,Function.update,neg_mul,gaussian_axis_derivative]

def swirlQuadraticOrigin : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    d j (fun y => swirl y i) (fun _ => 0) * d i (fun y => swirl y j) (fun _ => 0)

theorem swirl_quadratic_origin : swirlQuadraticOrigin = -2 := by
  norm_num [swirlQuadraticOrigin,swirl_gradient_origin,Fin.sum_univ_three]

#print axioms nonlinear_formula
#print axioms nonlinearDiv_formula
#print axioms nonlinearDiv_origin
#print axioms nonlinearDiv_origin_ne_zero
#print axioms omegaSecond_formula
#print axioms derivative_omegaSecond
#print axioms lapOmegaSecond_formula
#print axioms curlNonlinearSecond_zero
#print axioms frozen_curl_obstruction_origin
#print axioms gaussian_axis_derivative
#print axioms swirl_gradient_origin
#print axioms swirl_quadratic_origin

end CloseReadings.Witness
