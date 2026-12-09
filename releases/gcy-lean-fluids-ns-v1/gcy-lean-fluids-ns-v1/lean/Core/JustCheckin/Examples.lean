                                                  
                                                                                 
  
import JustCheckin.Foundation

noncomputable section
open scoped BigOperators

namespace JustCheckin

def exampleAmplitude : CSpace := (EuclideanSpace.equiv (Fin 3) ℂ).symm ![2, -1, 0]

def exampleSequence : H3Vec :=
  lp.single 2 counterFrequency exampleAmplitude +
    lp.single 2 (-counterFrequency) exampleAmplitude

                                                                                            
theorem exampleSequence_good : GoodCoefficients exampleSequence := by
  classical
  have hn : counterFrequency ≠ -counterFrequency := by
    intro he
    have hzero := congrArg (fun k : Frequency => k 0) he
    norm_num [counterFrequency] at hzero
  have hz : counterFrequency ≠ 0 := by
    intro he
    have hzero := congrArg (fun k : Frequency => k 0) he
    norm_num [counterFrequency] at hzero
  have hpos : exampleSequence counterFrequency = exampleAmplitude := by
    simp [exampleSequence, lp.single_apply, Pi.single_apply, hn, Ne.symm hn]
  have hneg : exampleSequence (-counterFrequency) = exampleAmplitude := by
    simp [exampleSequence, lp.single_apply, Pi.single_apply, hn, Ne.symm hn]
  have hoff (k : Frequency) (hp : k ≠ counterFrequency)
      (hm : k ≠ -counterFrequency) : exampleSequence k = 0 := by
    simp [exampleSequence, lp.single_apply, Pi.single_apply, hp, hm, Ne.symm hp, Ne.symm hm]
  have hreal (j : Fin 3) : star (exampleAmplitude j) = exampleAmplitude j := by
    fin_cases j <;> norm_num [exampleAmplitude]
  refine ⟨hoff 0 (Ne.symm hz) ?_, ?_, ?_⟩
  · intro he
    apply hz
    have h := congrArg Neg.neg he
    simpa using h.symm
  · intro k j
    by_cases hp : k = counterFrequency
    · subst k
      rw [hpos, hneg]
      exact (hreal j).symm
    · by_cases hm : k = -counterFrequency
      · subst k
        simp only [neg_neg]
        rw [hpos, hneg]
        exact (hreal j).symm
      · have hp' : -k ≠ counterFrequency := by
          intro he
          apply hm
          simpa using congrArg Neg.neg he
        have hm' : -k ≠ -counterFrequency := by
          intro he
          apply hp
          simpa using congrArg Neg.neg he
        rw [hoff k hp hm, hoff (-k) hp' hm']
        simp
  · intro k
    by_cases hp : k = counterFrequency
    · subst k
      rw [hpos]
      norm_num [counterFrequency, exampleAmplitude, Fin.sum_univ_succ]
    · by_cases hm : k = -counterFrequency
      · subst k
        rw [hneg]
        norm_num [counterFrequency, exampleAmplitude, Fin.sum_univ_succ]
      · rw [hoff k hp hm]
        simp

theorem exampleSequence_nonzero : exampleSequence ≠ 0 := by
  classical
  intro h
  have hn : counterFrequency ≠ -counterFrequency := by
    intro he
    have hzero := congrArg (fun k : Frequency => k 0) he
    norm_num [counterFrequency] at hzero
  have h0 := congrArg (fun u : H3Vec => (u counterFrequency) 0) h
  norm_num [exampleSequence, exampleAmplitude, lp.single_apply, Pi.single_apply,
    hn, Ne.symm hn] at h0

end JustCheckin
