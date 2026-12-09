module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_10 : canonHost8 ⟨10, by decide⟩ = 2134232 := by decide
theorem host_neg_10 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨10, by decide⟩)) < 0 := by
  rw [host_code_10]
  exact hostTotal8S8_neg_of_evalHostFast4 2134232 (by decide)

theorem host_code_11 : canonHost8 ⟨11, by decide⟩ = 2231432 := by decide
theorem host_neg_11 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨11, by decide⟩)) < 0 := by
  rw [host_code_11]
  exact hostTotal8S8_neg_of_evalHostFast4 2231432 (by decide)

theorem host_code_12 : canonHost8 ⟨12, by decide⟩ = 2264200 := by decide
theorem host_neg_12 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨12, by decide⟩)) < 0 := by
  rw [host_code_12]
  exact hostTotal8S8_neg_of_evalHostFast4 2264200 (by decide)

theorem host_code_13 : canonHost8 ⟨13, by decide⟩ = 4195550 := by decide
theorem host_neg_13 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨13, by decide⟩)) < 0 := by
  rw [host_code_13]
  exact hostTotal8S8_neg_of_evalHostFast4 4195550 (by decide)

theorem host_code_14 : canonHost8 ⟨14, by decide⟩ = 4227072 := by decide
theorem host_neg_14 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨14, by decide⟩)) < 0 := by
  rw [host_code_14]
  exact hostTotal8S8_neg_of_evalHostFast4 4227072 (by decide)

theorem host_code_15 : canonHost8 ⟨15, by decide⟩ = 4228318 := by decide
theorem host_neg_15 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨15, by decide⟩)) < 0 := by
  rw [host_code_15]
  exact hostTotal8S8_neg_of_evalHostFast4 4228318 (by decide)

theorem host_code_16 : canonHost8 ⟨16, by decide⟩ = 4230354 := by decide
theorem host_neg_16 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨16, by decide⟩)) < 0 := by
  rw [host_code_16]
  exact hostTotal8S8_neg_of_evalHostFast4 4230354 (by decide)

theorem host_code_17 : canonHost8 ⟨17, by decide⟩ = 4231384 := by decide
theorem host_neg_17 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨17, by decide⟩)) < 0 := by
  rw [host_code_17]
  exact hostTotal8S8_neg_of_evalHostFast4 4231384 (by decide)

theorem host_code_18 : canonHost8 ⟨18, by decide⟩ = 4361352 := by decide
theorem host_neg_18 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨18, by decide⟩)) < 0 := by
  rw [host_code_18]
  exact hostTotal8S8_neg_of_evalHostFast4 4361352 (by decide)

theorem host_code_19 : canonHost8 ⟨19, by decide⟩ = 6291456 := by decide
theorem host_neg_19 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨19, by decide⟩)) < 0 := by
  rw [host_code_19]
  exact hostTotal8S8_neg_of_evalHostFast4 6291456 (by decide)

theorem shard_01_neg (idx : Fin 410) (hlo : 10 ≤ idx.val) (hhi : idx.val < 20) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_10
  · exact host_neg_11
  · exact host_neg_12
  · exact host_neg_13
  · exact host_neg_14
  · exact host_neg_15
  · exact host_neg_16
  · exact host_neg_17
  · exact host_neg_18
  · exact host_neg_19

end Erdos128
