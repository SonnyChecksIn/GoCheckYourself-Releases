import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace ZeroModeAttempt

                                                                               
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev Frequency := Fin 3 → ℤ
abbrev Torus := UnitAddTorus (Fin 3)
def wave (k : Frequency) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (k i : ℝ))
def modeRadius (k : Frequency) : ℝ := ‖wave k‖
@[simp] theorem wave_zero : wave 0 = 0 := by ext i; simp [wave]
@[simp] theorem modeRadius_zero : modeRadius 0 = 0 := by simp [modeRadius]

                                                                              
theorem actual_zero_coefficient (v : Torus → ℂ) :
    UnitAddTorus.mFourierCoeff v 0 = ∫ x, v x := by
  simp [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourier_zero]

def eraseZero (b : Frequency → ℂ) (k : Frequency) : ℂ := if k = 0 then 0 else b k
@[simp] theorem eraseZero_zero (b : Frequency → ℂ) : eraseZero b 0 = 0 := by simp [eraseZero]
theorem eraseZero_eq {b : Frequency → ℂ} {k : Frequency} (hk : k ≠ 0) :
    eraseZero b k = b k := by simp [eraseZero,hk]

                                                                    
                                                            
theorem weighted_summable_iff_eraseZero (b : Frequency → ℂ) (r : ℝ) :
    Summable (fun k => Real.exp (r * modeRadius k) * ‖b k‖) ↔
    Summable (fun k => Real.exp (r * modeRadius k) * ‖eraseZero b k‖) := by
  apply summable_congr_cofinite
  filter_upwards [eventually_cofinite_ne (0 : Frequency)] with k hk
  simp [eraseZero,hk]

theorem zero_weight_value (b : Frequency → ℂ) (r : ℝ) :
    Real.exp (r * modeRadius 0) * ‖b 0‖ = ‖b 0‖ := by simp

                                                                       
                                                             
def driftPhase (t : ℝ) (c : Fin 3 → ℝ) (k : Frequency) : ℝ :=
  -2*Real.pi*t*(∑ i, (k i : ℝ)*c i)
def heatDrift (a t : ℝ) (c : Fin 3 → ℝ) (k : Frequency) : ℂ :=
  (Real.exp (-a*t*(modeRadius k)^2) : ℂ) *
    Complex.exp ((driftPhase t c k : ℂ) * Complex.I)

@[simp] theorem heatDrift_zero (a t : ℝ) (c : Fin 3 → ℝ) :
    heatDrift a t c 0 = 1 := by simp [heatDrift,driftPhase]

theorem heatDrift_norm (a t : ℝ) (c : Fin 3 → ℝ) (k : Frequency) :
    ‖heatDrift a t c k‖ = Real.exp (-a*t*(modeRadius k)^2) := by
  simp only [heatDrift,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

                                                                         
theorem complete_square_bound {a : ℝ} (ha : 0 < a) (r s q : ℝ) :
    r*s*q-a*s^2*q^2 ≤ r^2/(4*a) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
  nlinarith [sq_nonneg (2*a*s*q-r)]

theorem weighted_heatDrift_bound {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (r : ℝ) (c : Fin 3 → ℝ) (k : Frequency) :
    Real.exp (r*Real.sqrt t*modeRadius k) * ‖heatDrift a t c k‖ ≤
      Real.exp (r^2/(4*a)) := by
  rw [heatDrift_norm,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := complete_square_bound ha r (Real.sqrt t) (modeRadius k)
  rw [Real.sq_sqrt ht] at h
  nlinarith

theorem weighted_heat_coeff_bound {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (r : ℝ) (c : Fin 3 → ℝ) (b : Frequency → ℂ) (k : Frequency) :
    Real.exp (r*Real.sqrt t*modeRadius k) * ‖heatDrift a t c k * b k‖ ≤
      Real.exp (r^2/(4*a))*‖b k‖ := by
  simpa only [norm_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right (weighted_heatDrift_bound ha ht r c k) (norm_nonneg (b k))

                                                                        
                                                                        
theorem linear_weighted_summable {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (r : ℝ) (c : Fin 3 → ℝ) (b : Frequency → ℂ)
    (hb : Summable (fun k => ‖b k‖)) :
    Summable (fun k => Real.exp (r*Real.sqrt t*modeRadius k) *
      ‖heatDrift a t c k * b k‖) := by
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (weighted_heat_coeff_bound ha ht r c b) (hb.mul_left (Real.exp (r^2/(4*a))))

theorem physical_diffusion_positive {ν : ℝ} (hν : 0 < ν) :
    0 < 4*Real.pi^2*ν := by positivity

#print axioms actual_zero_coefficient
#print axioms weighted_summable_iff_eraseZero
#print axioms heatDrift_zero
#print axioms heatDrift_norm
#print axioms complete_square_bound
#print axioms weighted_heatDrift_bound
#print axioms weighted_heat_coeff_bound
#print axioms linear_weighted_summable
#print axioms physical_diffusion_positive
end ZeroModeAttempt
