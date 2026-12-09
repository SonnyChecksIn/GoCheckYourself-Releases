                                              
                                                                  
                                                                 
                                                                   
                                                               
import JustCheckin.SlabDefinitions
import JustCheckin.SlabUniformCoefficients

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace JustCheckin.A3.ScalarSeriesSupport
open JustCheckin Statement

def sum (c : Frequency → ℂ) (x : Coords) : ℂ := ∑' k, A2.character k x * c k

theorem summable_terms (c : Frequency → ℂ) (hc : Summable (fun k => ‖c k‖)) (x : Coords) :
    Summable (fun k => A2.character k x * c k) :=
  hc.of_norm_bounded (fun k => by rw [norm_mul,(A2.character_properties k).1,one_mul])

theorem continuous_sum (c : Frequency → ℂ) (hc : Summable (fun k => ‖c k‖)) :
    Continuous (sum c) := by
  apply continuous_tsum (u := fun k => ‖c k‖)
  · intro k;exact (A2.character_properties k).2.mul continuous_const
  · exact hc
  · intro k x;rw [norm_mul,(A2.character_properties k).1,one_mul]

theorem real_sum (c : Frequency → ℂ) (hc : ∀ k, c (-k) = star (c k)) (x : Coords) :
    ((sum c x).re : ℂ) = sum c x := by
  have hs : star (sum c x) = sum c x := by
    unfold sum
    rw [tsum_star]
    let e : Frequency ≃ Frequency :=
      { toFun := fun k => -k
        invFun := fun k => -k
        left_inv := by intro k;simp
        right_inv := by intro k;simp }
    calc
      (∑' k, star (A2.character k x * c k)) = ∑' k, A2.character (-k) x * c (-k) := by
        apply tsum_congr
        intro k
        have hchar : star (A2.character k x) = A2.character (-k) x := by
          simpa only [neg_neg] using UniformCoefficientsSupport.star_character (-k) x
        rw [star_mul',hchar,hc k]
      _ = ∑' k, A2.character k x * c k := e.tsum_eq (fun k : Frequency => A2.character k x * c k)
  have him : (sum c x).im = 0 := by
    have h := congrArg Complex.im hs
    simp only [Complex.star_def,Complex.conj_im] at h
    linarith
  apply Complex.ext <;> simp [him]

theorem periodic_sum (c : Frequency → ℂ) (x : Coords) (j : Fin 3) :
    sum c (x + Pi.single j 1) = sum c x := by
  unfold sum
  apply tsum_congr
  intro k
  rw [A2.character_periodic]

theorem coefficient_sum (c : Frequency → ℂ) (hc : Summable (fun k => ‖c k‖)) (k : Frequency) :
    A2.scalarCoefficient (sum c) k = c k := by
  let F (l : Frequency) (x : Coords) : ℂ := (A2.character (-k) x * A2.character l x) * c l
  have hm : (volume : Measure Coords).real A2.cube = 1 := by
    simp [Measure.real,A2.cube,Real.volume_Icc_pi]
  have hF (l : Frequency) : Continuous (F l) :=
    ((A2.character_properties (-k)).2.mul (A2.character_properties l).2).mul continuous_const
  have hi (l : Frequency) : IntegrableOn (F l) A2.cube := (hF l).integrableOn_Icc
  have hn (l : Frequency) : (∫ x in A2.cube, ‖F l x‖) = ‖c l‖ := by
    have hp (x : Coords) : ‖F l x‖ = ‖c l‖ := by
      simp [F,norm_mul,(A2.character_properties (-k)).1,(A2.character_properties l).1]
    simp_rw [hp]
    rw [setIntegral_const]
    simp [hm]
  have hs : Summable (fun l => ∫ x in A2.cube, ‖F l x‖) := by simpa only [hn] using hc
  have hpoint (x : Coords) : A2.character (-k) x * sum c x = ∑' l, F l x := by
    rw [sum,← (summable_terms c hc x).tsum_mul_left]
    apply tsum_congr
    intro l
    dsimp [F]
    ring
  have hInt (l : Frequency) : (∫ x in A2.cube, F l x) = if l = k then c k else 0 := by
    change (∫ x in A2.cube, (A2.character (-k) x * A2.character l x) * c l) = _
    rw [integral_mul_const,A2.character_orthogonality]
    by_cases h : l = k
    · subst l;simp
    · simp [h,Ne.symm h]
  unfold A2.scalarCoefficient
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [hInt]
  simp

theorem real_coefficient_conjugate (v : Space → Space) (hv : Continuous v)
    (k : Frequency) (j : Fin 3) :
    Statement.fourierCoefficient v (-k) j = star (Statement.fourierCoefficient v k j) := by
  let F : Coords → CSpace := fun x => UniformCoefficientsSupport.complexifyCLM (v (coordinates.symm x))
  have hF : Continuous F := UniformCoefficientsSupport.complexifyCLM.continuous.comp
    (hv.comp coordinates.symm.continuous)
  have he (q : Frequency) : Statement.fourierCoefficient v q = A2.coefficient F q := by
    rw [UniformCoefficientsSupport.fourier_bridge];rfl
  rw [he,he,UniformCoefficientsSupport.coefficient_component F hF,
    UniformCoefficientsSupport.coefficient_component F hF,Complex.star_def,← integral_conj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hr : star (F x j) = F x j := by simp [F,UniformCoefficientsSupport.complexifyCLM]
  have hchar := UniformCoefficientsSupport.star_character k x
  rw [Complex.star_def] at hr hchar
  change A2.character (- -k) x * F x j =
    (starRingEnd ℂ) (A2.character (-k) x * F x j)
  rw [map_mul,hchar,hr,neg_neg]

theorem poisson_conjugate (c : Frequency → CSpace)
    (hc : ∀ k j, c (-k) j = star (c k j)) (k : Frequency) :
    poissonMode (-k) (c (-k)) = star (poissonMode k (c k)) := by
  by_cases hk : k = 0
  · subst k;simp [poissonMode]
  · have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
    have hd : frequencyDot (-k) (c (-k)) = -star (frequencyDot k (c k)) := by
      change (∑ j : Fin 3, ((-k) j : ℂ) * c (-k) j) =
        -star (∑ j : Fin 3, (k j : ℂ) * c k j)
      simp [Pi.neg_apply,hc,Complex.star_def,map_sum,map_mul,neg_mul,Finset.sum_neg_distrib]
    simp only [poissonMode,if_neg hk,if_neg hk',kSq_neg,hd,star_mul',star_neg,star_div₀,
      Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      have he : (2 : ℂ) = (1 : ℂ)+1 := by norm_num
      rw [he]
      simp only [map_add,map_one] <;> norm_num
    rw [htwo]
    ring

end JustCheckin.A3.ScalarSeriesSupport
