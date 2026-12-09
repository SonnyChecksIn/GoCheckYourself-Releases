                                                  
                                                              
                                                                      
  
import JustCheckin.Geometry
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

noncomputable section
open Set
open scoped BigOperators ENNReal ComplexConjugate

namespace JustCheckin

                                                             
                                                                                
abbrev H3Vec := lp (fun _ : Frequency => CSpace) 2
abbrev H3Tensor := lp (fun _ : Frequency => CTensor) 2

example : CompleteSpace H3Vec := inferInstance
example : CompleteSpace H3Tensor := inferInstance
example : InnerProductSpace ℂ H3Vec := inferInstance
example : InnerProductSpace ℂ H3Tensor := inferInstance

def physicalCoefficient (u : H3Vec) (k : Frequency) : CSpace :=
  ((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • u k

def physicalTensorCoefficient (T : H3Tensor) (k : Frequency) : CTensor :=
  ((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • T k

                                                                                      
theorem weighted_norm_identity (u : H3Vec) :
    Summable (fun k => lambda k ^ 6 * ‖physicalCoefficient u k‖ ^ 2) ∧
    ‖u‖ ^ 2 = ∑' k, lambda k ^ 6 * ‖physicalCoefficient u k‖ ^ 2 := by
  have hw (k : Frequency) :
      lambda k ^ 6 * ‖physicalCoefficient u k‖ ^ 2 = ‖u k‖ ^ 2 := by
    have hl : lambda k ≠ 0 := ne_of_gt (lambda_pos k)
    rw [physicalCoefficient, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (pow_pos (lambda_pos k) 3), mul_pow]
    field_simp
    <;> ring
  simp_rw [hw]
  constructor
  · simpa using (lp.memℓp u).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  · simpa using lp.norm_rpow_eq_tsum
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

                                                                                         
theorem weighted_tensor_norm_identity (T : H3Tensor) :
    Summable (fun k => lambda k ^ 6 * ‖physicalTensorCoefficient T k‖ ^ 2) ∧
    ‖T‖ ^ 2 = ∑' k, lambda k ^ 6 * ‖physicalTensorCoefficient T k‖ ^ 2 := by
  have hw (k : Frequency) :
      lambda k ^ 6 * ‖physicalTensorCoefficient T k‖ ^ 2 = ‖T k‖ ^ 2 := by
    have hl : lambda k ≠ 0 := ne_of_gt (lambda_pos k)
    rw [physicalTensorCoefficient, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (pow_pos (lambda_pos k) 3), mul_pow]
    field_simp
    <;> ring
  simp_rw [hw]
  constructor
  · simpa using (lp.memℓp T).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  · simpa using lp.norm_rpow_eq_tsum
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) T

def GoodCoefficients (u : H3Vec) : Prop :=
  u 0 = 0 ∧
  (∀ k j, u (-k) j = star (u k j)) ∧
  (∀ k, ∑ j, (k j : ℂ) * u k j = 0)

                                                                                         
theorem goodCoefficients_closed : IsClosed {u : H3Vec | GoodCoefficients u} := by
  have heval (k : Frequency) : Continuous (fun u : H3Vec => u k) :=
    (lp.evalCLM ℂ (fun _ : Frequency => CSpace) 2 k).continuous
  have hcoord (k : Frequency) (j : Fin 3) :
      Continuous (fun u : H3Vec => u k j) :=
    (continuous_apply j).comp
      ((EuclideanSpace.equiv (Fin 3) ℂ).continuous.comp (heval k))
  have hmean : IsClosed {u : H3Vec | u 0 = 0} :=
    isClosed_eq (heval 0) continuous_const
  have hreal : IsClosed {u : H3Vec | ∀ k j, u (-k) j = star (u k j)} := by
    simp only [setOf_forall]
    exact isClosed_iInter (fun k => isClosed_iInter
      (fun j => isClosed_eq (hcoord (-k) j) (hcoord k j).star))
  have hdiv : IsClosed {u : H3Vec | ∀ k, ∑ j, (k j : ℂ) * u k j = 0} := by
    simp only [setOf_forall]
    apply isClosed_iInter
    intro k
    apply isClosed_eq ?_ continuous_const
    exact continuous_finsetSum Finset.univ
      (fun j _ => continuous_const.mul (hcoord k j))
  exact hmean.inter (hreal.inter hdiv)

abbrev GoodH3 := {u : H3Vec // GoodCoefficients u}

instance : CompleteSpace GoodH3 := goodCoefficients_closed.isComplete.completeSpace_coe

section DiagonalOperators
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def mapL2 (M : Frequency → E →L[ℂ] F) (C : ℝ)
    (hM : ∀ k v, ‖M k v‖ ≤ C * ‖v‖)
    (u : lp (fun _ : Frequency => E) 2) : lp (fun _ : Frequency => F) 2 :=
  ⟨fun k => M k (u k), by
    have hb : Memℓp (fun k => C * ‖u k‖) 2 := by
      convert ((lp.memℓp u).norm.const_smul C) using 1
    exact hb.mono (fun k => hM k (u k))⟩

theorem mapL2_norm_le (M : Frequency → E →L[ℂ] F) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ k v, ‖M k v‖ ≤ C * ‖v‖)
    (u : lp (fun _ : Frequency => E) 2) :
    ‖mapL2 M C hM u‖ ≤ C * ‖u‖ := by
  have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  calc
    ‖mapL2 M C hM u‖ ≤ ‖(C : ℂ) • u‖ := by
      apply lp.norm_mono hp
      intro k
      simpa only [mapL2, lp.coeFn_smul, Pi.smul_apply, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using hM k (u k)
    _ = C * ‖u‖ := by
      rw [lp.norm_const_smul hp]
      simp [Complex.norm_real, abs_of_nonneg hC]

def mapL2Linear (M : Frequency → E →L[ℂ] F) (C : ℝ)
    (hM : ∀ k v, ‖M k v‖ ≤ C * ‖v‖) :
    lp (fun _ : Frequency => E) 2 →ₗ[ℂ] lp (fun _ : Frequency => F) 2 where
  toFun := mapL2 M C hM
  map_add' u v := by
    apply lp.ext
    funext k
    exact (M k).map_add (u k) (v k)
  map_smul' c u := by
    apply lp.ext
    funext k
    exact (M k).map_smul c (u k)

def mapL2CLM (M : Frequency → E →L[ℂ] F) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ k v, ‖M k v‖ ≤ C * ‖v‖) :
    lp (fun _ : Frequency => E) 2 →L[ℂ] lp (fun _ : Frequency => F) 2 :=
  (mapL2Linear M C hM).mkContinuous C (mapL2_norm_le M C hC hM)

end DiagonalOperators

def frequencyDot (k : Frequency) : CSpace →ₗ[ℂ] ℂ :=
  ∑ j : Fin 3, (k j : ℂ) • (EuclideanSpace.projₗ j)

def lerayLinear (k : Frequency) : CSpace →ₗ[ℂ] CSpace :=
  LinearMap.id - ((kSq k : ℂ)⁻¹ • (frequencyDot k).smulRight (frequencyComplex k))

                                                                              
theorem lerayLinear_norm_le (k : Frequency) (v : CSpace) :
    ‖lerayLinear k v‖ ≤ ‖v‖ := by
  by_cases hk : kSq k = 0
  · simp [lerayLinear, hk]
  · have hkC : (kSq k : ℂ) ≠ 0 := by exact_mod_cast hk
    let q : CSpace := frequencyComplex k
    have hd (w : CSpace) : frequencyDot k w = inner ℂ q w := by
      simp [q, frequencyDot, PiLp.inner_apply, frequencyComplex,
        RCLike.inner_apply, mul_comm]
    have hq : inner ℂ q q = (kSq k : ℂ) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply]
      simp [q, frequencyComplex, kSq, pow_two]
    let c : ℂ := (kSq k : ℂ)⁻¹ * frequencyDot k v
    let d : CSpace := c • q
    have horth : inner ℂ d (v - d) = 0 := by
      rw [show d = c • q from rfl, inner_smul_left, inner_sub_right,
        inner_smul_right, hq, ← hd v]
      dsimp [c]
      field_simp
      <;> ring
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (𝕜 := ℂ) d (v - d) horth
    have hsum : d + (v - d) = v := by abel
    rw [hsum] at hpy
    have hnorm : ‖v - d‖ ≤ ‖v‖ := by
      nlinarith [norm_nonneg v, norm_nonneg (v - d), sq_nonneg ‖d‖]
    have hformula : lerayLinear k v = v - d := by
      simp [lerayLinear, d, c, q, smul_smul]
    rw [hformula]
    exact hnorm

def lerayMode (k : Frequency) : CSpace →L[ℂ] CSpace :=
  (lerayLinear k).mkContinuous 1 (by intro v; simpa using lerayLinear_norm_le k v)

                                                                        
theorem lerayMode_idempotent (k : Frequency) (v : CSpace) :
    lerayMode k (lerayMode k v) = lerayMode k v := by
  change lerayLinear k (lerayLinear k v) = lerayLinear k v
  by_cases hk : kSq k = 0
  · simp [lerayLinear, hk]
  · have hkC : (kSq k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hq : frequencyDot k (frequencyComplex k) = (kSq k : ℂ) := by
      simp [frequencyDot, frequencyComplex, kSq, Fin.sum_univ_succ, pow_two]
    have hf : frequencyDot k (lerayLinear k v) = 0 := by
      change frequencyDot k
        (v - (kSq k : ℂ)⁻¹ • (frequencyDot k v • frequencyComplex k)) = 0
      rw [map_sub, map_smul, map_smul, hq]
      simp only [smul_eq_mul]
      field_simp
      <;> ring
    have hfix (w : CSpace) (hw : frequencyDot k w = 0) : lerayLinear k w = w := by
      simp [lerayLinear, hw]
    exact hfix _ hf

def lerayH3 : H3Vec →L[ℂ] H3Vec :=
  mapL2CLM lerayMode 1 (by norm_num) (by intro k v; change ‖lerayLinear k v‖ ≤ 1 * ‖v‖; simpa using lerayLinear_norm_le k v)

theorem lerayH3_norm_le (u : H3Vec) : ‖lerayH3 u‖ ≤ ‖u‖ := by
  simpa [lerayH3, mapL2CLM, mapL2Linear] using
    mapL2_norm_le lerayMode 1 (by norm_num)
      (by intro k v; change ‖lerayLinear k v‖ ≤ 1 * ‖v‖; simpa using lerayLinear_norm_le k v) u

                                                                                
theorem lerayH3_preserves (u : H3Vec) (hu : GoodCoefficients u) :
    GoodCoefficients (lerayH3 u) := by
  have hf (k : Frequency) : frequencyDot k (u k) = 0 := by
    simpa [frequencyDot] using hu.2.2 k
  have hp (k : Frequency) : lerayMode k (u k) = u k := by
    change lerayLinear k (u k) = u k
    simp [lerayLinear, hf k]
  have he : lerayH3 u = u := by
    apply lp.ext
    funext k
    exact hp k
  rw [he]
  exact hu

def divergenceLinear (k : Frequency) : CTensor →ₗ[ℂ] CSpace :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k j : ℂ)) •
      ((EuclideanSpace.projₗ (i, j) : CTensor →ₗ[ℂ] ℂ)).smulRight (EuclideanSpace.single i (1 : ℂ))

                                                                              
theorem divergenceLinear_norm_le (k : Frequency) (T : CTensor) :
    ‖divergenceLinear k T‖ ≤ (2 * Real.pi * Real.sqrt (kSq k)) * ‖T‖ := by
  let q : CSpace := frequencyComplex k
  let row (i : Fin 3) : CSpace :=
    (EuclideanSpace.equiv (Fin 3) ℂ).symm (fun j => T (i, j))
  let B : CSpace :=
    (EuclideanSpace.equiv (Fin 3) ℂ).symm (fun i => inner ℂ q (row i))
  have hq : inner ℂ q q = (kSq k : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    simp [q, frequencyComplex, kSq, pow_two]
  have hqn : ‖q‖ ^ 2 = kSq k := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hq]
    simp
  have hrows : (∑ i : Fin 3, ‖row i‖ ^ 2) = ‖T‖ ^ 2 := by
    calc
      (∑ i : Fin 3, ‖row i‖ ^ 2) = ∑ i : Fin 3, ∑ j : Fin 3, ‖T (i, j)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact EuclideanSpace.norm_sq_eq (row i)
      _ = ‖T‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fintype.sum_prod_type]
  have hcomponent (i : Fin 3) : ‖B i‖ ^ 2 ≤ kSq k * ‖row i‖ ^ 2 := by
    change ‖inner ℂ q (row i)‖ ^ 2 ≤ kSq k * ‖row i‖ ^ 2
    calc
      ‖inner ℂ q (row i)‖ ^ 2 ≤ (‖q‖ * ‖row i‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
          (norm_inner_le_norm (𝕜 := ℂ) q (row i))
      _ = kSq k * ‖row i‖ ^ 2 := by rw [mul_pow, hqn]
  have hBsq : ‖B‖ ^ 2 ≤ kSq k * ‖T‖ ^ 2 := by
    calc
      ‖B‖ ^ 2 = ∑ i : Fin 3, ‖B i‖ ^ 2 := EuclideanSpace.norm_sq_eq B
      _ ≤ ∑ i : Fin 3, kSq k * ‖row i‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hcomponent i)
      _ = kSq k * ‖T‖ ^ 2 := by rw [← Finset.mul_sum, hrows]
  have hB : ‖B‖ ≤ Real.sqrt (kSq k) * ‖T‖ := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (kSq_nonneg k)]
    exact hBsq
  have hD : divergenceLinear k T = (((2 * Real.pi : ℝ) : ℂ) * Complex.I) • B := by
    apply (EuclideanSpace.equiv (Fin 3) ℂ).injective
    funext i
    fin_cases i <;>
      simp [divergenceLinear, B, row, q, frequencyComplex,
        PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ] <;> ring
  have hc : ‖(((2 * Real.pi : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
  rw [hD, norm_smul, hc]
  calc
    (2 * Real.pi) * ‖B‖ ≤ (2 * Real.pi) * (Real.sqrt (kSq k) * ‖T‖) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (2 * Real.pi * Real.sqrt (kSq k)) * ‖T‖ := by ring

def heatFactor (ν t : ℝ) (k : Frequency) : ℝ :=
  Real.exp (-ν * t * (4 * Real.pi ^ 2 * kSq k))

                                                                                 
theorem scalar_heat_bound (ν t r : ℝ) (hν : 0 < ν) (ht : 0 < t) (hr : 0 ≤ r) :
    r * Real.exp (-ν * t * r ^ 2) ≤ 1 / Real.sqrt (ν * t) := by
  have ha : 0 < ν * t := mul_pos hν ht
  have hs : 0 < Real.sqrt (ν * t) := Real.sqrt_pos.2 ha
  have hsq : (Real.sqrt (ν * t) * r) ^ 2 = (ν * t) * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
  have he : Real.sqrt (ν * t) * r ≤ Real.exp ((ν * t) * r ^ 2) := by
    have hexp := Real.add_one_le_exp ((ν * t) * r ^ 2)
    nlinarith [sq_nonneg (Real.sqrt (ν * t) * r - 1 / 2)]
  apply (le_div_iff₀ hs).2
  calc
    (r * Real.exp (-ν * t * r ^ 2)) * Real.sqrt (ν * t) =
        (Real.sqrt (ν * t) * r) * Real.exp (-((ν * t) * r ^ 2)) := by
      rw [show -ν * t * r ^ 2 = -((ν * t) * r ^ 2) by ring]
      ring
    _ ≤ Real.exp ((ν * t) * r ^ 2) * Real.exp (-((ν * t) * r ^ 2)) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

def heatDivLinear (ν t : ℝ) (k : Frequency) : CTensor →ₗ[ℂ] CSpace :=
  (heatFactor ν t k : ℂ) • (lerayLinear k).comp (divergenceLinear k)

                                                                          
theorem heatDivLinear_norm_le (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t)
    (k : Frequency) (T : CTensor) :
    ‖heatDivLinear ν t k T‖ ≤ (1 / Real.sqrt (ν * t)) * ‖T‖ := by
  let r : ℝ := 2 * Real.pi * Real.sqrt (kSq k)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrsq : r ^ 2 = 4 * Real.pi ^ 2 * kSq k := by
    dsimp [r]
    rw [mul_pow, mul_pow, Real.sq_sqrt (kSq_nonneg k)]
    ring
  have hh : 0 ≤ heatFactor ν t k := (Real.exp_pos _).le
  have hheat : heatFactor ν t k * r ≤ 1 / Real.sqrt (ν * t) := by
    have h := scalar_heat_bound ν t r hν ht hr
    rw [hrsq] at h
    simpa only [heatFactor, mul_comm] using h
  change ‖(heatFactor ν t k : ℂ) • lerayLinear k (divergenceLinear k T)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
  calc
    heatFactor ν t k * ‖lerayLinear k (divergenceLinear k T)‖ ≤
        heatFactor ν t k * ‖divergenceLinear k T‖ :=
      mul_le_mul_of_nonneg_left (lerayLinear_norm_le k _) hh
    _ ≤ heatFactor ν t k * (r * ‖T‖) :=
      mul_le_mul_of_nonneg_left (divergenceLinear_norm_le k T) hh
    _ = (heatFactor ν t k * r) * ‖T‖ := by ring
    _ ≤ (1 / Real.sqrt (ν * t)) * ‖T‖ :=
      mul_le_mul_of_nonneg_right hheat (norm_nonneg T)

def heatDivMode (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (k : Frequency) :
    CTensor →L[ℂ] CSpace :=
  (heatDivLinear ν t k).mkContinuous (1 / Real.sqrt (ν * t))
    (heatDivLinear_norm_le ν t hν ht k)

def heatDivH3 (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) : H3Tensor →L[ℂ] H3Vec :=
  mapL2CLM (heatDivMode ν t hν ht) (1 / Real.sqrt (ν * t))
    (by positivity) (by intro k T; exact heatDivLinear_norm_le ν t hν ht k T)

theorem heatDivH3_norm_le (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (T : H3Tensor) :
    ‖heatDivH3 ν t hν ht T‖ ≤ (1 / Real.sqrt (ν * t)) * ‖T‖ := by
  simpa [heatDivH3, mapL2CLM, mapL2Linear] using
    mapL2_norm_le (heatDivMode ν t hν ht) (1 / Real.sqrt (ν * t))
      (by positivity) (by intro k S; exact heatDivLinear_norm_le ν t hν ht k S) T

theorem heatDivH3_physical_coefficient (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t)
    (T : H3Tensor) (k : Frequency) :
    physicalCoefficient (heatDivH3 ν t hν ht T) k =
      heatDivLinear ν t k (physicalTensorCoefficient T k) := by
  change ((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • heatDivLinear ν t k (T k) =
    heatDivLinear ν t k (((lambda k ^ 3 : ℝ) : ℂ)⁻¹ • T k)
  exact ((heatDivLinear ν t k).map_smul _ _).symm

end JustCheckin
