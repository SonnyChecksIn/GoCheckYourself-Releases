                                              
                                                 
                                                          
                                                                    
                                     
                                                                      
                                                                              
                           
import JustCheckin.SlabDefinitions

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace JustCheckin.A3.PressureSeriesSupport
open JustCheckin Statement

abbrev JetIndex := ℕ × (Fin 3 → ℕ)

def next (i : JetIndex) : Option (Fin 3) → JetIndex
  | none => (i.1+1,i.2)
  | some j => (i.1,Function.update i.2 j (i.2 j+1))

def dual : Option (Fin 3) → SpaceTime →L[ℝ] ℝ
  | none => ContinuousLinearMap.snd ℝ Space ℝ
  | some j => (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ Space ℝ)

def lift (j : Option (Fin 3)) : ℂ →L[ℝ] (SpaceTime →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ SpaceTime ℂ (dual j)

theorem lift_time (c : ℂ) (z : SpaceTime) : lift none c z = z.2 • c := rfl

theorem lift_space (j : Fin 3) (c : ℂ) (z : SpaceTime) : lift (some j) c z = z.1 j • c := rfl

def jetCoefficient (T : ℝ) (b : Velocity) (n : ℕ) (t : ℝ) (k : Frequency) : CSpace :=
  Statement.fourierCoefficient (fun x => ((slabTimePartial T)^[n] b) (x,t)) k

def term (T : ℝ) (b : Velocity) (i : JetIndex) (k : Frequency) (z : SpaceTime) : ℂ :=
  (A2.character k (coordinates z.1) * A2.multiplier i.2 k) *
    poissonMode k (jetCoefficient T b i.1 z.2 k)

def series (T : ℝ) (b : Velocity) (i : JetIndex) (z : SpaceTime) : ℂ :=
  ∑' k : Frequency, term T b i k z

theorem pressure_eq_base_series (T : ℝ) (b : Velocity) (z : SpaceTime) :
    periodicPressure b z = (series T b (0,0) z).re := by
  simp [periodicPressure,series,term,jetCoefficient,A2.multiplier]

theorem multiplier_increment (a : Fin 3 → ℕ) (j : Fin 3) (k : Frequency) :
    A2.multiplier (Function.update a j (a j+1)) k = A2.frequencyFactor k j * A2.multiplier a k := by
  fin_cases j
  all_goals simp [A2.multiplier,A2.frequencyFactor,Fin.prod_univ_succ,pow_succ]
  all_goals ring

theorem multiplier_bound (a : Fin 3 → ℕ) (k : Frequency) :
    ‖A2.multiplier a k‖ ≤ lambda k^(∑ j : Fin 3, a j) := by
  have hfac (j : Fin 3) :
      ‖((2 * Real.pi : ℂ) * Complex.I * (k j : ℂ))‖ ≤ lambda k := A2.frequencyFactor_norm_le k j
  simp only [A2.multiplier,norm_prod,norm_pow]
  calc
    _ ≤ ∏ j : Fin 3, lambda k^(a j) := by
      apply Finset.prod_le_prod₀
      · intro j _
        positivity
      · intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (hfac j) (a j)
    _ = lambda k^(∑ j : Fin 3, a j) := by
      simp [Fin.prod_univ_succ,Fin.sum_univ_succ,pow_add,mul_assoc]


def phaseMap (k : Frequency) : SpaceTime →L[ℝ] ℝ :=
  (2 * Real.pi) • ∑ j : Fin 3, (k j : ℝ) •
    ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ Space ℝ))

def exponentMap (k : Frequency) : SpaceTime →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (phaseMap k))

theorem mode_exponential (k : Frequency) (z : SpaceTime) :
    Complex.exp (exponentMap k z) = A2.character k (coordinates z.1) := by
  unfold A2.character
  congr 1
  simp [exponentMap,phaseMap,A2.phase,coordinates,ContinuousLinearMap.sum_apply]
  <;> push_cast
  <;> ring

theorem character_derivative (k : Frequency) (z : SpaceTime) :
    HasFDerivAt (fun q => A2.character k (coordinates q.1))
      (A2.character k (coordinates z.1) • exponentMap k) z := by
  have hd := ((exponentMap k).hasFDerivAt (x := z)).cexp
  simpa only [mode_exponential] using hd

theorem character_smooth (k : Frequency) :
    ContDiff ℝ ∞ (fun z : SpaceTime => A2.character k (coordinates z.1)) := by
  have hd : ContDiff ℝ ∞ (fun z : SpaceTime => Complex.exp (exponentMap k z)) :=
    (exponentMap k).contDiff.cexp
  simpa only [mode_exponential] using hd

theorem exponent_time_zero (k : Frequency) : exponentMap k timeDirection = 0 := by
  simp [exponentMap,phaseMap,timeDirection,ContinuousLinearMap.sum_apply]

theorem exponent_space (k : Frequency) (j : Fin 3) :
    exponentMap k (spatialDirection j) = A2.frequencyFactor k j := by
  fin_cases j
  all_goals simp [exponentMap,phaseMap,spatialDirection,A2.frequencyFactor,
    ContinuousLinearMap.sum_apply,Fin.sum_univ_succ]
  all_goals push_cast
  all_goals ring


end JustCheckin.A3.PressureSeriesSupport
