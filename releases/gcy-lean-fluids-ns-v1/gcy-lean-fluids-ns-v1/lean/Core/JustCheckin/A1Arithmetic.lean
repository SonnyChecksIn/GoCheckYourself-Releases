                                                                                       
                                                                               
import JustCheckin.Foundation
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace JustCheckin.A1

def restartTau (ν M K : ℝ) : ℝ := min (1 / (1 + K)) (ν / (16384 * (M + 1)^2))

                                                           
theorem restartTau_pos (ν M K : ℝ) (hν : 0 < ν) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    0 < restartTau ν M K := by
  unfold restartTau
  exact lt_min (by positivity) (by positivity)

                                                                      
theorem heatFactor_le_one (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (k : Frequency) :
    ‖(heatFactor ν t k : ℂ)‖ ≤ 1 := by
  unfold heatFactor
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have hk := kSq_nonneg k
  have hp : 0 ≤ Real.pi ^ 2 := sq_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) ht)
    (by positivity)

                                                                           
theorem restart_constants (ν M K : ℝ) (hν : 0 < ν) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    restartTau ν M K * K ≤ 1 ∧
    Real.sqrt (restartTau ν M K / ν) ≤ 1 / (128 * (M + 1)) ∧
    64 * (M + 1)^2 * Real.sqrt (restartTau ν M K / ν) ≤ (M + 1) / 2 ∧
    64 * (M + 1) * Real.sqrt (restartTau ν M K / ν) ≤ 1 / 2 := by
  have hA : 0 < M + 1 := by linarith
  have h128 : 0 < 128 * (M + 1) := by positivity
  have hden : 0 < 1 + K := by positivity
  have hτ := (restartTau_pos ν M K hν hM hK).le
  have hKτ : restartTau ν M K * K ≤ 1 := by
    calc
      restartTau ν M K * K ≤ (1 / (1 + K)) * K :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hK
      _ ≤ 1 := by rw [one_div_mul_eq_div]; apply (div_le_iff₀ hden).2; linarith
  have hsq : restartTau ν M K / ν ≤ (1 / (128 * (M + 1))) ^ 2 := by
    apply (div_le_iff₀ hν).2
    have he : (1 / (128 * (M + 1))) ^ 2 * ν = ν / (16384 * (M + 1)^2) := by
      field_simp
      <;> ring
    rw [he]
    exact min_le_right _ _
  have hs : Real.sqrt (restartTau ν M K / ν) ≤ 1 / (128 * (M + 1)) :=
    (Real.sqrt_le_iff).2 ⟨by positivity, hsq⟩
  have hb : Real.sqrt (restartTau ν M K / ν) * (128 * (M + 1)) ≤ 1 :=
    (le_div_iff₀ h128).1 hs
  refine ⟨hKτ, hs, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hb (le_of_lt hA)
    nlinarith
  · nlinarith

                                                                           
def outer (u v : CSpace) : CTensor :=
  (EuclideanSpace.equiv (Fin 3 × Fin 3) ℂ).symm (fun ij => u ij.1 * v ij.2)

theorem outer_norm (u v : CSpace) : ‖outer u v‖ = ‖u‖ * ‖v‖ := by
  have hs : ‖outer u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ ij : Fin 3 × Fin 3, ‖u ij.1 * v ij.2‖ ^ 2) = (‖u‖ * ‖v‖) ^ 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq v]
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hs

                                                                                          
theorem ball_budget (A L Q d c : ℝ) (hA : 0 ≤ A) (hL : L ≤ A)
    (hQ : Q ≤ A / 2) (hd : 0 ≤ d) (hc : c ≤ 1 / 2) :
    L + Q ≤ 2 * A ∧ c * d ≤ (1 / 2) * d := by
  constructor
  · linarith
  · exact mul_le_mul_of_nonneg_right hc hd

                                                                                         
theorem closed_ball_fixed_point {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] (F : E → E) (R : ℝ) (hR : 0 ≤ R)
    (hm : ∀ u, ‖u‖ ≤ R → ‖F u‖ ≤ R)
    (hc : ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖F u - F v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖) :
    ∃! u : E, ‖u‖ ≤ R ∧ F u = u := by
  let B := {u : E // ‖u‖ ≤ R}
  have hs : IsClosed {u : E | ‖u‖ ≤ R} := isClosed_le continuous_norm continuous_const
  letI : CompleteSpace B := hs.isComplete.completeSpace_coe
  letI : Nonempty B := ⟨⟨0, by simpa using hR⟩⟩
  let T : B → B := fun u => ⟨F u, hm u u.property⟩
  have hT : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (F (u : E)) (F (v : E)) ≤ ((1 / 2 : NNReal) : ℝ) * dist (u : E) (v : E)
    simpa [dist_eq_norm_sub] using hc u v u.property v.property
  let w : B := hT.fixedPoint T
  have hw : T w = w := hT.fixedPoint_isFixedPt
  refine ⟨w, ⟨w.property, congrArg Subtype.val hw⟩, ?_⟩
  intro v hv
  have hv' : T ⟨v, hv.1⟩ = ⟨v, hv.1⟩ := Subtype.ext hv.2
  exact congrArg Subtype.val (hT.fixedPoint_unique hv')

end JustCheckin.A1
