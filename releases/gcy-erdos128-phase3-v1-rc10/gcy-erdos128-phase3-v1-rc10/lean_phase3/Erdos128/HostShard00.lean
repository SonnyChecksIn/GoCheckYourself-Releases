module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_0 : canonHost8 ⟨0, by decide⟩ = 0 := by decide
theorem host_neg_0 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨0, by decide⟩)) < 0 := by
  rw [host_code_0]
  exact hostTotal8S8_neg_of_evalHostFast4 0 (by decide)

theorem host_code_1 : canonHost8 ⟨1, by decide⟩ = 1246 := by decide
theorem host_neg_1 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨1, by decide⟩)) < 0 := by
  rw [host_code_1]
  exact hostTotal8S8_neg_of_evalHostFast4 1246 (by decide)

theorem host_code_2 : canonHost8 ⟨2, by decide⟩ = 3482 := by decide
theorem host_neg_2 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨2, by decide⟩)) < 0 := by
  rw [host_code_2]
  exact hostTotal8S8_neg_of_evalHostFast4 3482 (by decide)

theorem host_code_3 : canonHost8 ⟨3, by decide⟩ = 36050 := by decide
theorem host_neg_3 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨3, by decide⟩)) < 0 := by
  rw [host_code_3]
  exact hostTotal8S8_neg_of_evalHostFast4 36050 (by decide)

theorem host_code_4 : canonHost8 ⟨4, by decide⟩ = 37080 := by decide
theorem host_neg_4 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨4, by decide⟩)) < 0 := by
  rw [host_code_4]
  exact hostTotal8S8_neg_of_evalHostFast4 37080 (by decide)

theorem host_code_5 : canonHost8 ⟨5, by decide⟩ = 2097152 := by decide
theorem host_neg_5 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨5, by decide⟩)) < 0 := by
  rw [host_code_5]
  exact hostTotal8S8_neg_of_evalHostFast4 2097152 (by decide)

theorem host_code_6 : canonHost8 ⟨6, by decide⟩ = 2098398 := by decide
theorem host_neg_6 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨6, by decide⟩)) < 0 := by
  rw [host_code_6]
  exact hostTotal8S8_neg_of_evalHostFast4 2098398 (by decide)

theorem host_code_7 : canonHost8 ⟨7, by decide⟩ = 2100634 := by decide
theorem host_neg_7 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨7, by decide⟩)) < 0 := by
  rw [host_code_7]
  exact hostTotal8S8_neg_of_evalHostFast4 2100634 (by decide)

theorem host_code_8 : canonHost8 ⟨8, by decide⟩ = 2131166 := by decide
theorem host_neg_8 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨8, by decide⟩)) < 0 := by
  rw [host_code_8]
  exact hostTotal8S8_neg_of_evalHostFast4 2131166 (by decide)

theorem host_code_9 : canonHost8 ⟨9, by decide⟩ = 2133202 := by decide
theorem host_neg_9 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨9, by decide⟩)) < 0 := by
  rw [host_code_9]
  exact hostTotal8S8_neg_of_evalHostFast4 2133202 (by decide)

theorem shard_00_neg (idx : Fin 410) (hlo : 0 ≤ idx.val) (hhi : idx.val < 10) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_0
  · exact host_neg_1
  · exact host_neg_2
  · exact host_neg_3
  · exact host_neg_4
  · exact host_neg_5
  · exact host_neg_6
  · exact host_neg_7
  · exact host_neg_8
  · exact host_neg_9

end Erdos128
