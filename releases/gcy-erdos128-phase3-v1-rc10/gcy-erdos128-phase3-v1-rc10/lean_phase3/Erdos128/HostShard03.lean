module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_30 : canonHost8 ⟨30, by decide⟩ = 6393048 := by decide
theorem host_neg_30 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨30, by decide⟩)) < 0 := by
  rw [host_code_30]
  exact hostTotal8S8_neg_of_evalHostFast4 6393048 (by decide)

theorem host_code_31 : canonHost8 ⟨31, by decide⟩ = 6393054 := by decide
theorem host_neg_31 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨31, by decide⟩)) < 0 := by
  rw [host_code_31]
  exact hostTotal8S8_neg_of_evalHostFast4 6393054 (by decide)

theorem host_code_32 : canonHost8 ⟨32, by decide⟩ = 8389854 := by decide
theorem host_neg_32 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨32, by decide⟩)) < 0 := by
  rw [host_code_32]
  exact hostTotal8S8_neg_of_evalHostFast4 8389854 (by decide)

theorem host_code_33 : canonHost8 ⟨33, by decide⟩ = 8392090 := by decide
theorem host_neg_33 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨33, by decide⟩)) < 0 := by
  rw [host_code_33]
  exact hostTotal8S8_neg_of_evalHostFast4 8392090 (by decide)

theorem host_code_34 : canonHost8 ⟨34, by decide⟩ = 8422622 := by decide
theorem host_neg_34 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨34, by decide⟩)) < 0 := by
  rw [host_code_34]
  exact hostTotal8S8_neg_of_evalHostFast4 8422622 (by decide)

theorem host_code_35 : canonHost8 ⟨35, by decide⟩ = 8424658 := by decide
theorem host_neg_35 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨35, by decide⟩)) < 0 := by
  rw [host_code_35]
  exact hostTotal8S8_neg_of_evalHostFast4 8424658 (by decide)

theorem host_code_36 : canonHost8 ⟨36, by decide⟩ = 8425688 := by decide
theorem host_neg_36 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨36, by decide⟩)) < 0 := by
  rw [host_code_36]
  exact hostTotal8S8_neg_of_evalHostFast4 8425688 (by decide)

theorem host_code_37 : canonHost8 ⟨37, by decide⟩ = 8455168 := by decide
theorem host_neg_37 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨37, by decide⟩)) < 0 := by
  rw [host_code_37]
  exact hostTotal8S8_neg_of_evalHostFast4 8455168 (by decide)

theorem host_code_38 : canonHost8 ⟨38, by decide⟩ = 8455390 := by decide
theorem host_neg_38 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨38, by decide⟩)) < 0 := by
  rw [host_code_38]
  exact hostTotal8S8_neg_of_evalHostFast4 8455390 (by decide)

theorem host_code_39 : canonHost8 ⟨39, by decide⟩ = 8489024 := by decide
theorem host_neg_39 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨39, by decide⟩)) < 0 := by
  rw [host_code_39]
  exact hostTotal8S8_neg_of_evalHostFast4 8489024 (by decide)

theorem shard_03_neg (idx : Fin 410) (hlo : 30 ≤ idx.val) (hhi : idx.val < 40) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 30 ∨ v = 31 ∨ v = 32 ∨ v = 33 ∨ v = 34 ∨ v = 35 ∨ v = 36 ∨ v = 37 ∨ v = 38 ∨ v = 39 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_30
  · exact host_neg_31
  · exact host_neg_32
  · exact host_neg_33
  · exact host_neg_34
  · exact host_neg_35
  · exact host_neg_36
  · exact host_neg_37
  · exact host_neg_38
  · exact host_neg_39

end Erdos128
