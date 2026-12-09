                                              
                                                 
                                                          
                                                                       
                                                               
                                                                          
                                                                           
import JustCheckin.SlabDefinitions

noncomputable section
open Set
open scoped BigOperators ContDiff
namespace JustCheckin.A3.PressureOperatorSupport
open JustCheckin Statement
attribute [local instance] Classical.propDecidable

theorem nonzero_frequency_gap (k : Frequency) (hk : k ≠ 0) : 1 ≤ kSq k := by
  have hsome : ∃ j, k j ≠ 0 := by
    by_contra! hn
    exact hk (funext hn)
  obtain ⟨j,hj⟩ := hsome
  have hcases : k j ≤ -1 ∨ 1 ≤ k j := by omega
  have hi : (1 : ℤ) ≤ (k j)^2 := by rcases hcases with h | h <;> nlinarith
  have hir : (1 : ℝ) ≤ (k j : ℝ)^2 := by exact_mod_cast hi
  exact hir.trans (Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j))

theorem frequency_dot_bound (k : Frequency) (v : CSpace) :
    ‖frequencyDot k v‖ ≤ Real.sqrt (kSq k) * ‖v‖ := by
  let q : CSpace := frequencyComplex k
  have hd : frequencyDot k v = inner ℂ q v := by
    simp [q,frequencyDot,PiLp.inner_apply,RCLike.inner_apply,frequencyComplex,mul_comm]
  have hq : inner ℂ q q = (kSq k : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    simp [q,frequencyComplex,kSq,pow_two]
  have hqn : ‖q‖ = Real.sqrt (kSq k) := by
    have hs : ‖q‖^2 = kSq k := by rw [norm_sq_eq_re_inner (𝕜 := ℂ),hq]; simp
    rw [← hs,Real.sqrt_sq_eq_abs,abs_norm]
  rw [hd]
  exact (norm_inner_le_norm (𝕜 := ℂ) q v).trans_eq (by rw [hqn])

theorem sqrt_frequency_le_lambda (k : Frequency) : Real.sqrt (kSq k) ≤ lambda k := by
  unfold lambda
  apply Real.sqrt_le_sqrt
  have hpi : 1 ≤ 4 * Real.pi^2 := by nlinarith [Real.two_le_pi]
  have hk := kSq_nonneg k
  have hm := mul_le_mul_of_nonneg_right hpi hk
  nlinarith

theorem poisson_bound (k : Frequency) (v : CSpace) : ‖poissonMode k v‖ ≤ lambda k * ‖v‖ := by
  by_cases hk : k = 0
  · subst k
    simpa [poissonMode] using mul_nonneg (lambda_pos 0).le (norm_nonneg v)
  · have hsq : 1 ≤ kSq k := nonzero_frequency_gap k hk
    have hsq0 : 0 < kSq k := by linarith
    have hc : ‖-(Complex.I / (2 * (Real.pi : ℂ) * (kSq k : ℂ)))‖ ≤ 1 := by
      rw [norm_neg,norm_div,Complex.norm_I,norm_mul,norm_mul]
      rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      simp only [Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos Real.pi_pos,abs_of_pos hsq0]
      apply (div_le_one (by positivity)).2
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*Real.pi by positivity)
      nlinarith [Real.two_le_pi]
    simp only [poissonMode,if_neg hk,norm_mul]
    calc
      _ ≤ 1 * ‖frequencyDot k v‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = ‖frequencyDot k v‖ := one_mul _
      _ ≤ Real.sqrt (kSq k) * ‖v‖ := frequency_dot_bound k v
      _ ≤ lambda k * ‖v‖ := mul_le_mul_of_nonneg_right (sqrt_frequency_le_lambda k) (norm_nonneg _)

def poissonLinear (k : Frequency) : CSpace →ₗ[ℂ] ℂ :=
  if k = 0 then 0 else (-(Complex.I / (2 * (Real.pi : ℂ) * (kSq k : ℂ)))) • frequencyDot k

theorem poissonLinear_apply (k : Frequency) (v : CSpace) : poissonLinear k v = poissonMode k v := by
  by_cases hk : k = 0 <;> simp [poissonLinear,poissonMode,hk,smul_eq_mul]

def poissonCLM (k : Frequency) : CSpace →L[ℂ] ℂ :=
  (poissonLinear k).mkContinuous (lambda k) (fun v => by
    simpa only [poissonLinear_apply] using poisson_bound k v)

theorem poissonCLM_apply (k : Frequency) (v : CSpace) : poissonCLM k v = poissonMode k v := by
  change poissonLinear k v = poissonMode k v
  exact poissonLinear_apply k v

end JustCheckin.A3.PressureOperatorSupport
