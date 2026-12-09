                                              
                                                                  
                                                                 
                                                                   
                                                                
                                                          
import JustCheckin.SlabPressureOperator
import JustCheckin.SlabPressureSeries
import JustCheckin.SlabUniformCoefficients
import JustCheckin.SlabTimeCoefficientSupport
import JustCheckin.SlabClosedSeries
import JustCheckin.SlabClosedFamily

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace JustCheckin.A3.PressureJetSupport
open JustCheckin Statement PressureSeriesSupport PressureOperatorSupport

theorem coefficient_derivative (T : ℝ) (hT : 0 < T) (b : Velocity)
    (hb : ContDiffOn ℝ ∞ b (slab T)) (hp : PeriodicOn T b)
    (n : ℕ) (k : Frequency) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => jetCoefficient T b n s k)
      (jetCoefficient T b (n+1) t k) (Icc (0 : ℝ) T) t := by
  have hs := (UniformCoefficientsSupport.iterate_slab T hT b hb hp n).1
  have hd := TimeCoefficientSupport.fourier_time_derivative T hT _ hs t ht k
  simpa only [jetCoefficient,Function.iterate_succ_apply'] using hd

theorem term_continuous (T : ℝ) (hT : 0 < T) (b : Velocity)
    (hb : ContDiffOn ℝ ∞ b (slab T)) (hp : PeriodicOn T b)
    (i : JetIndex) (k : Frequency) : ContinuousOn (term T b i k) (slab T) := by
  have hc : ContinuousOn (fun t => jetCoefficient T b i.1 t k) (Icc (0 : ℝ) T) :=
    fun t ht => (coefficient_derivative T hT b hb hp i.1 k t ht).continuousWithinAt
  have hcSlab : ContinuousOn (fun z : SpaceTime => jetCoefficient T b i.1 z.2 k) (slab T) :=
    hc.comp continuous_snd.continuousOn (fun z hz => hz.2)
  have hpC : ContinuousOn (fun z : SpaceTime => poissonCLM k (jetCoefficient T b i.1 z.2 k)) (slab T) :=
    (poissonCLM k).continuous.comp_continuousOn hcSlab
  have hchar : ContinuousOn (fun z : SpaceTime => A2.character k (coordinates z.1)) (slab T) :=
    (character_smooth k).continuous.continuousOn
  change ContinuousOn (fun z : SpaceTime => (A2.character k (coordinates z.1) * A2.multiplier i.2 k) *
    poissonMode k (jetCoefficient T b i.1 z.2 k)) (slab T)
  apply ((hchar.mul continuousOn_const).mul hpC).congr
  intro z hz
  change (A2.character k (coordinates z.1) * A2.multiplier i.2 k) *
      poissonMode k (jetCoefficient T b i.1 z.2 k) =
    (A2.character k (coordinates z.1) * A2.multiplier i.2 k) *
      poissonCLM k (jetCoefficient T b i.1 z.2 k)
  rw [poissonCLM_apply]

theorem term_bound (T : ℝ) (hT : 0 < T) (b : Velocity)
    (hb : ContDiffOn ℝ ∞ b (slab T)) (hp : PeriodicOn T b) (i : JetIndex) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k z, z ∈ slab T → ‖term T b i k z‖ ≤ C * WeightKernel.B k := by
  let d : ℕ := ∑ j : Fin 3, i.2 j
  obtain ⟨C,hC,hbound⟩ := UniformCoefficientsSupport.raw_smooth_force_core T hT b hb hp i.1 (d+7)
  refine ⟨C,hC,fun k z hz => ?_⟩
  have hl : 0 < lambda k := lambda_pos k
  have hs := hbound z.2 hz.2
  have hc : lambda k^(d+7) * ‖jetCoefficient T b i.1 z.2 k‖ ≤ C := by
    exact Summable.le_tsum hs.1 k (fun j _ => mul_nonneg (pow_nonneg (lambda_pos j).le _) (norm_nonneg _)) |>.trans hs.2
  have hn : ‖term T b i k z‖ ≤ lambda k^(d+1) * ‖jetCoefficient T b i.1 z.2 k‖ := by
    simp only [term,norm_mul,(A2.character_properties k).1 (coordinates z.1),one_mul]
    calc
      _ ≤ lambda k^d * (lambda k * ‖jetCoefficient T b i.1 z.2 k‖) :=
        mul_le_mul (multiplier_bound i.2 k) (poisson_bound k _) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [pow_add,pow_one]; ring
  have hdiv : ‖term T b i k z‖ ≤ C * (1/lambda k^6) := by
    rw [mul_one_div,le_div_iff₀ (pow_pos hl 6)]
    calc
      _ ≤ (lambda k^(d+1) * ‖jetCoefficient T b i.1 z.2 k‖) * lambda k^6 :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = lambda k^(d+7) * ‖jetCoefficient T b i.1 z.2 k‖ := by simp only [pow_add,pow_one]; ring
      _ ≤ C := hc
  exact hdiv.trans (mul_le_mul_of_nonneg_left (WeightKernel.kernel_majorant k) hC)

def termDerivative (T : ℝ) (b : Velocity) (i : JetIndex) (k : Frequency) (z : SpaceTime) :
    SpaceTime →L[ℝ] ℂ := ∑ j : Option (Fin 3), lift j (term T b (next i j) k z)

theorem term_derivative (T : ℝ) (hT : 0 < T) (b : Velocity)
    (hb : ContDiffOn ℝ ∞ b (slab T)) (hp : PeriodicOn T b)
    (i : JetIndex) (k : Frequency) (z : SpaceTime) (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) T) :
    HasFDerivAt (term T b i k) (termDerivative T b i k z) z := by
  have hc := (coefficient_derivative T hT b hb hp i.1 k z.2
    ⟨hz.2.1.le,hz.2.2.le⟩).hasDerivAt (Icc_mem_nhds hz.2.1 hz.2.2)
  have hpC := ((poissonCLM k).restrictScalars ℝ).hasFDerivAt.comp z
    (hc.hasFDerivAt.comp z hasFDerivAt_snd)
  have hpC' : HasFDerivAt (fun q : SpaceTime => poissonMode k (jetCoefficient T b i.1 q.2 k))
      ((ContinuousLinearMap.snd ℝ Space ℝ).smulRight
        (poissonMode k (jetCoefficient T b (i.1+1) z.2 k))) z := by
    convert hpC using 1
    · funext q
      exact (poissonCLM_apply k _).symm
    · apply ContinuousLinearMap.ext
      intro q
      change q.2 • poissonMode k (jetCoefficient T b (i.1+1) z.2 k) =
        (poissonCLM k).restrictScalars ℝ (q.2 • jetCoefficient T b (i.1+1) z.2 k)
      rw [map_smul]
      change q.2 • poissonMode k _ = q.2 • poissonCLM k _
      rw [poissonCLM_apply]
  have hchar := (character_derivative k z).mul_const (A2.multiplier i.2 k)
  have hd := hchar.mul hpC'
  convert hd using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    simp only [termDerivative,Fintype.sum_option,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      poissonCLM_apply]
    simp only [lift_time,lift_space,term,next,jetCoefficient]
    simp only [multiplier_increment]
    simp [exponentMap,phaseMap,dual,Fin.sum_univ_succ,Complex.real_smul,
      ContinuousLinearMap.sum_apply,A2.frequencyFactor,spatialDirection]
    <;> push_cast
    <;> ring

theorem series_smooth (T : ℝ) (hT : 0 < T) (b : Velocity)
    (hb : ContDiffOn ℝ ∞ b (slab T)) (hp : PeriodicOn T b) :
    ∀ i : JetIndex, ContDiffOn ℝ ∞ (series T b i) (slab T) := by
  apply ClosedFamilySupport.smooth_of_closed_derivative_family T hT
    (series T b) next lift
  intro i z hz
  obtain ⟨C,hC,hbound⟩ := term_bound T hT b hb hp i
  choose D hD hDbound using fun j : Option (Fin 3) => term_bound T hT b hb hp (next i j)
  let L : ℝ := ∑ j : Option (Fin 3), ‖lift j‖ * D j
  have hderivcont (k : Frequency) : ContinuousOn (termDerivative T b i k) (slab T) :=
    continuousOn_finsetSum _ (fun j _ => (lift j).continuous.comp_continuousOn
      (term_continuous T hT b hb hp (next i j) k))
  have hderivbound (k : Frequency) (q : SpaceTime) (hq : q ∈ slab T) :
      ‖termDerivative T b i k q‖ ≤ L * WeightKernel.B k := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : Option (Fin 3), ‖lift j‖ * (D j * WeightKernel.B k) := by
        apply Finset.sum_le_sum
        intro j _
        exact ((lift j).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hDbound j k q hq) (norm_nonneg _))
      _ = L * WeightKernel.B k := by
        simp only [L,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hd := ClosedSeriesSupport.derivative_on_closed_slab T hT
    (term T b i) (termDerivative T b i) (fun k => C*WeightKernel.B k) (fun k => L*WeightKernel.B k)
    (WeightKernel.B_hasSum.summable.mul_left C) (WeightKernel.B_hasSum.summable.mul_left L)
    (term_continuous T hT b hb hp i) hderivcont
    (term_derivative T hT b hb hp i) hbound hderivbound z hz
  have hsum (j : Option (Fin 3)) : Summable (fun k => term T b (next i j) k z) :=
    (WeightKernel.B_hasSum.summable.mul_left (D j)).of_norm_bounded (fun k => hDbound j k z hz)
  have he : (∑' k, termDerivative T b i k z) =
      ∑ j : Option (Fin 3), lift j (series T b (next i j) z) := by
    unfold termDerivative series
    rw [Summable.tsum_finsetSum (fun j _ => (lift j).summable (hsum j))]
    apply Finset.sum_congr rfl
    intro j _
    exact ((lift j).map_tsum (hsum j)).symm
  rw [he] at hd
  exact hd

end JustCheckin.A3.PressureJetSupport
