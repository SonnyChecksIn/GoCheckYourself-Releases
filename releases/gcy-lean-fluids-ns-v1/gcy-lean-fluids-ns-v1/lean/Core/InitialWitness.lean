import CloseReadings
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Data.Fin.VecNotation

/- GCY. Actual trigonometric start and coordinate derivatives. -/
noncomputable section
namespace CloseReadings.Witness
open CloseReadings

abbrev X := Fin 3 → ℝ
def k : ℝ := 2 * Real.pi
def s (r : ℝ) : ℝ := Real.sin (k*r)
def c (r : ℝ) : ℝ := Real.cos (k*r)
def v (x : X) : Fin 3 → ℝ := ![s (x 1) + s (x 2), s (x 0), 0]

theorem k_pos : 0 < k := by unfold k; positivity

theorem hs (r : ℝ) : HasDerivAt s (k*c r) r := by
  change HasDerivAt (fun x : ℝ => Real.sin (k*x)) (k*Real.cos (k*r)) r
  simpa [mul_comm] using
    ((hasDerivAt_id r).const_mul k).sin

theorem hc (r : ℝ) : HasDerivAt c (-k*s r) r := by
  change HasDerivAt (fun x : ℝ => Real.cos (k*x)) (-k*Real.sin (k*r)) r
  simpa [mul_comm] using
    ((hasDerivAt_id r).const_mul k).cos

@[simp] theorem ds (r : ℝ) : deriv s r = k*c r := (hs r).deriv
@[simp] theorem dc (r : ℝ) : deriv c r = -k*s r := (hc r).deriv

theorem s_period_one : Function.Periodic s 1 := by
  intro r
  simp [s,k,mul_add,Real.sin_add,Real.cos_two_pi,Real.sin_two_pi]

theorem s_period_cos_one (p : ℝ) (hp : Function.Periodic s p) : Real.cos (k*p) = 1 := by
  have h := hp (1/4)
  have he : k*((1:ℝ)/4+p) = Real.pi/2+k*p := by unfold k; ring
  have hq : k*((1:ℝ)/4) = Real.pi/2 := by unfold k; ring
  simp only [s,he,hq,Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two,
    one_mul,zero_mul,add_zero] at h
  exact h

theorem s_least_period_one : HasLeastPositivePeriod s 1 := by
  refine ⟨by norm_num,s_period_one,?_⟩
  intro p hp hper
  by_contra hn
  have hplt : p < 1 := lt_of_not_ge hn
  have harg1 : -(2*Real.pi) < k*p := by unfold k; nlinarith [Real.pi_pos]
  have harg2 : k*p < 2*Real.pi := by unfold k; nlinarith [Real.pi_pos]
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt harg1 harg2).mp (s_period_cos_one p hper)
  have hprod : 0 < k*p := mul_pos k_pos hp
  linarith

def d (i : Fin 3) (f : X → ℝ) (x : X) : ℝ :=
  deriv (fun r => f (Function.update x i r)) (x i)

def J (x : X) : Fin 3 → Fin 3 → ℝ :=
  ![![0,k*c (x 1),k*c (x 2)], ![k*c (x 0),0,0], ![0,0,0]]

theorem gradient_v (i j : Fin 3) (x : X) : d j (fun y => v y i) x = J x i j := by
  fin_cases i <;> fin_cases j <;>
    simp [d,v,J,Function.update,ds,(hs _).differentiableAt,
      deriv_add_const,deriv_const_add]

def divV (x : X) : ℝ := ∑ i : Fin 3, d i (fun y => v y i) x

theorem divergence_v (x : X) : divV x = 0 := by
  simp [divV,gradient_v,J,Fin.sum_univ_three]

def quadraticDivergence (x : X) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, J x i j * J x j i

theorem quadraticDivergence_formula (x : X) :
    quadraticDivergence x = 2*k^2*c (x 0)*c (x 1) := by
  simp [quadraticDivergence,J,Fin.sum_univ_three]
  ring

theorem quadraticDivergence_nonzero_at_origin : quadraticDivergence (fun _ => 0) ≠ 0 := by
  rw [quadraticDivergence_formula]
  have hk : k ≠ 0 := ne_of_gt k_pos
  simp [c,hk]

theorem coordinate_periods_v (i : Fin 3) (x : X) :
    v (Function.update x i (x i + 1)) = v x := by
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp [v,Function.update,s_period_one _]

theorem coordinate_minimal_v (i : Fin 3) (p : ℝ) (hp : 0 < p)
    (hper : ∀ x : X, v (Function.update x i (x i+p)) = v x) : 1 ≤ p := by
  apply s_least_period_one.2.2 p hp
  intro r
  fin_cases i
  · have h := congrArg (fun w : Fin 3 → ℝ => w 1) (hper (fun _ => r))
    simpa [v,Function.update] using h
  · have h := congrArg (fun w : Fin 3 → ℝ => w 0) (hper (fun _ => r))
    simp [v,Function.update] at h
    linarith
  · have h := congrArg (fun w : Fin 3 → ℝ => w 0) (hper (fun _ => r))
    simp [v,Function.update] at h
    linarith

#print axioms k_pos
#print axioms hs
#print axioms hc
#print axioms ds
#print axioms dc
#print axioms s_period_one
#print axioms s_period_cos_one
#print axioms s_least_period_one
#print axioms gradient_v
#print axioms divergence_v
#print axioms quadraticDivergence_formula
#print axioms quadraticDivergence_nonzero_at_origin
#print axioms coordinate_periods_v
#print axioms coordinate_minimal_v

end CloseReadings.Witness
