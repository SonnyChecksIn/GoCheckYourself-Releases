import P03Failure

/- Sonny. Complete successful and failed point lists. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace P03
def failures0 : List FailureWitness := [
  ⟨(0,0), ![1, 2, 3, 4, 5], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(0,1), ![4, 5, 7, 8, 9], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(0,2), ![4, 5, 7, 8, 9], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(0,3), ![4, 5, 7, 8, 9], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(0,4), ![4, 5, 7, 8, 9], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(0,5), ![4, 5, 7, 8, 9], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(1,0), ![3, 4, 6, 7, 8], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(1,2), ![1, 2, 3, 4, 5], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(2,0), ![3, 4, 6, 7, 8], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(2,4), ![1, 2, 3, 4, 5], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(3,0), ![3, 4, 6, 7, 8], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(3,1), ![1, 2, 3, 4, 5], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(4,0), ![3, 4, 6, 7, 8], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(4,3), ![1, 2, 3, 4, 5], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(5,0), ![3, 4, 6, 7, 8], ![5, -10, 1, -4, 4], 0⟩,
  ⟨(5,5), ![1, 2, 3, 4, 5], ![5, -10, 1, -4, 4], 0⟩
]
theorem failures_checked_0 : (failures0.all fun w => decide (FailureValid 0 w)) = true := by decide +kernel
theorem outcomes_cover_0 : ∀ x y : Fin 6, (x.val,y.val) ∈ goodPoints0 ∨
  (failures0.any fun w => decide (w.point = (x.val,y.val))) = true := by decide +kernel
theorem extensions_iff_char0 {K : Type*} [Field K] [CharP K 0] (x y : Fin 6) :
  Hits (extended (x.val,y.val)) K ↔ (x.val,y.val) ∈ goodPoints0 := by
  constructor
  · intro hh
    rcases outcomes_cover_0 x y with hg | hf
    · exact hg
    · obtain ⟨w,hw,he⟩ := List.any_eq_true.mp hf
      have hv := of_decide_eq_true (List.all_eq_true.mp failures_checked_0 w hw)
      have heq := of_decide_eq_true he
      exact False.elim (failure_sound 0 w hv (by simpa [heq] using hh))
  · exact all_extensions_char0 (x.val,y.val)
#print axioms extensions_iff_char0
def failures17 : List FailureWitness := [
  ⟨(0,0), ![1, 2, 3, 4, 5], ![1, 15, 7, 6, 11], 0⟩,
  ⟨(0,1), ![0, 1, 5, 6, 9], ![1, 5, 13, 11, 7], 0⟩,
  ⟨(0,2), ![1, 3, 4, 7, 9], ![1, 8, 8, 3, 6], 0⟩,
  ⟨(0,3), ![4, 5, 7, 8, 9], ![1, 15, 7, 6, 11], 0⟩,
  ⟨(0,4), ![4, 5, 7, 8, 9], ![1, 15, 7, 6, 11], 0⟩,
  ⟨(0,5), ![0, 1, 2, 5, 8], ![1, 10, 13, 4, 15], 0⟩,
  ⟨(1,0), ![3, 4, 6, 7, 8], ![1, 15, 7, 6, 11], 0⟩,
  ⟨(1,2), ![0, 1, 2, 5, 8], ![1, 10, 13, 4, 15], 0⟩,
  ⟨(1,4), ![1, 2, 4, 7, 8], ![1, 1, 2, 15, 9], 0⟩,
  ⟨(1,5), ![0, 1, 4, 5, 7], ![1, 14, 8, 4, 9], 0⟩,
  ⟨(2,0), ![0, 1, 4, 5, 7], ![1, 14, 8, 4, 9], 0⟩,
  ⟨(2,2), ![1, 2, 4, 7, 8], ![1, 1, 2, 15, 9], 0⟩,
  ⟨(2,4), ![0, 1, 2, 5, 8], ![1, 10, 13, 4, 15], 0⟩,
  ⟨(3,0), ![3, 4, 6, 7, 8], ![1, 15, 7, 6, 11], 0⟩,
  ⟨(3,1), ![0, 1, 2, 5, 8], ![1, 10, 13, 4, 15], 0⟩,
  ⟨(3,2), ![0, 1, 4, 5, 7], ![1, 14, 8, 4, 9], 0⟩,
  ⟨(4,0), ![3, 4, 6, 7, 8], ![1, 15, 7, 6, 11], 0⟩,
  ⟨(4,2), ![0, 3, 7, 8, 9], ![1, 7, 15, 12, 6], 0⟩,
  ⟨(4,3), ![0, 1, 2, 5, 8], ![1, 10, 13, 4, 15], 0⟩,
  ⟨(4,5), ![0, 1, 5, 6, 9], ![1, 5, 13, 11, 7], 0⟩,
  ⟨(5,0), ![3, 4, 6, 7, 8], ![1, 15, 7, 6, 11], 0⟩,
  ⟨(5,3), ![0, 1, 5, 6, 9], ![1, 5, 13, 11, 7], 0⟩,
  ⟨(5,4), ![0, 1, 4, 5, 7], ![1, 14, 8, 4, 9], 0⟩,
  ⟨(5,5), ![0, 1, 2, 5, 8], ![1, 10, 13, 4, 15], 0⟩
]
theorem failures_checked_17 : (failures17.all fun w => decide (FailureValid 17 w)) = true := by decide +kernel
theorem outcomes_cover_17 : ∀ x y : Fin 6, (x.val,y.val) ∈ goodPoints17 ∨
  (failures17.any fun w => decide (w.point = (x.val,y.val))) = true := by decide +kernel
theorem extensions_iff_char17 {K : Type*} [Field K] [CharP K 17] (x y : Fin 6) :
  Hits (extended (x.val,y.val)) K ↔ (x.val,y.val) ∈ goodPoints17 := by
  constructor
  · intro hh
    rcases outcomes_cover_17 x y with hg | hf
    · exact hg
    · obtain ⟨w,hw,he⟩ := List.any_eq_true.mp hf
      have hv := of_decide_eq_true (List.all_eq_true.mp failures_checked_17 w hw)
      have heq := of_decide_eq_true he
      exact False.elim (failure_sound 17 w hv (by simpa [heq] using hh))
  · exact all_extensions_char17 (x.val,y.val)
#print axioms extensions_iff_char17
def failures19 : List FailureWitness := [
  ⟨(0,0), ![1, 2, 3, 4, 5], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(0,1), ![0, 5, 6, 8, 9], ![1, 3, 18, 3, 17], 0⟩,
  ⟨(0,2), ![4, 5, 7, 8, 9], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(0,3), ![4, 5, 7, 8, 9], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(0,4), ![4, 5, 7, 8, 9], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(0,5), ![4, 5, 7, 8, 9], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(1,0), ![3, 4, 6, 7, 8], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(1,2), ![0, 2, 4, 6, 7], ![1, 5, 12, 4, 13], 0⟩,
  ⟨(2,0), ![3, 4, 6, 7, 8], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(2,4), ![0, 2, 4, 6, 7], ![1, 5, 12, 4, 13], 0⟩,
  ⟨(3,0), ![3, 4, 6, 7, 8], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(3,1), ![0, 2, 4, 6, 7], ![1, 5, 12, 4, 13], 0⟩,
  ⟨(4,0), ![3, 4, 6, 7, 8], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(4,3), ![0, 2, 4, 6, 7], ![1, 5, 12, 4, 13], 0⟩,
  ⟨(5,0), ![3, 4, 6, 7, 8], ![1, 17, 4, 3, 16], 0⟩,
  ⟨(5,5), ![0, 2, 4, 6, 7], ![1, 5, 12, 4, 13], 0⟩
]
theorem failures_checked_19 : (failures19.all fun w => decide (FailureValid 19 w)) = true := by decide +kernel
theorem outcomes_cover_19 : ∀ x y : Fin 6, (x.val,y.val) ∈ goodPoints19 ∨
  (failures19.any fun w => decide (w.point = (x.val,y.val))) = true := by decide +kernel
theorem extensions_iff_char19 {K : Type*} [Field K] [CharP K 19] (x y : Fin 6) :
  Hits (extended (x.val,y.val)) K ↔ (x.val,y.val) ∈ goodPoints19 := by
  constructor
  · intro hh
    rcases outcomes_cover_19 x y with hg | hf
    · exact hg
    · obtain ⟨w,hw,he⟩ := List.any_eq_true.mp hf
      have hv := of_decide_eq_true (List.all_eq_true.mp failures_checked_19 w hw)
      have heq := of_decide_eq_true he
      exact False.elim (failure_sound 19 w hv (by simpa [heq] using hh))
  · exact all_extensions_char19 (x.val,y.val)
#print axioms extensions_iff_char19
end P03
