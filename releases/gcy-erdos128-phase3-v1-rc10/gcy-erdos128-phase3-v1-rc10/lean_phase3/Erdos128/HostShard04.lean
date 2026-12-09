module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_40 : canonHost8 ⟨40, by decide⟩ = 8489984 := by decide
theorem host_neg_40 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨40, by decide⟩)) < 0 := by
  rw [host_code_40]
  exact hostTotal8S8_neg_of_evalHostFast4 8489984 (by decide)

theorem host_code_41 : canonHost8 ⟨41, by decide⟩ = 8490176 := by decide
theorem host_neg_41 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨41, by decide⟩)) < 0 := by
  rw [host_code_41]
  exact hostTotal8S8_neg_of_evalHostFast4 8490176 (by decide)

theorem host_code_42 : canonHost8 ⟨42, by decide⟩ = 8490200 := by decide
theorem host_neg_42 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨42, by decide⟩)) < 0 := by
  rw [host_code_42]
  exact hostTotal8S8_neg_of_evalHostFast4 8490200 (by decide)

theorem host_code_43 : canonHost8 ⟨43, by decide⟩ = 8520926 := by decide
theorem host_neg_43 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨43, by decide⟩)) < 0 := by
  rw [host_code_43]
  exact hostTotal8S8_neg_of_evalHostFast4 8520926 (by decide)

theorem host_code_44 : canonHost8 ⟨44, by decide⟩ = 8522962 := by decide
theorem host_neg_44 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨44, by decide⟩)) < 0 := by
  rw [host_code_44]
  exact hostTotal8S8_neg_of_evalHostFast4 8522962 (by decide)

theorem host_code_45 : canonHost8 ⟨45, by decide⟩ = 8523162 := by decide
theorem host_neg_45 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨45, by decide⟩)) < 0 := by
  rw [host_code_45]
  exact hostTotal8S8_neg_of_evalHostFast4 8523162 (by decide)

theorem host_code_46 : canonHost8 ⟨46, by decide⟩ = 8556760 := by decide
theorem host_neg_46 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨46, by decide⟩)) < 0 := by
  rw [host_code_46]
  exact hostTotal8S8_neg_of_evalHostFast4 8556760 (by decide)

theorem host_code_47 : canonHost8 ⟨47, by decide⟩ = 10522840 := by decide
theorem host_neg_47 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨47, by decide⟩)) < 0 := by
  rw [host_code_47]
  exact hostTotal8S8_neg_of_evalHostFast4 10522840 (by decide)

theorem host_code_48 : canonHost8 ⟨48, by decide⟩ = 10552320 := by decide
theorem host_neg_48 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨48, by decide⟩)) < 0 := by
  rw [host_code_48]
  exact hostTotal8S8_neg_of_evalHostFast4 10552320 (by decide)

theorem host_code_49 : canonHost8 ⟨49, by decide⟩ = 10586176 := by decide
theorem host_neg_49 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨49, by decide⟩)) < 0 := by
  rw [host_code_49]
  exact hostTotal8S8_neg_of_evalHostFast4 10586176 (by decide)

theorem shard_04_neg (idx : Fin 410) (hlo : 40 ≤ idx.val) (hhi : idx.val < 50) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 40 ∨ v = 41 ∨ v = 42 ∨ v = 43 ∨ v = 44 ∨ v = 45 ∨ v = 46 ∨ v = 47 ∨ v = 48 ∨ v = 49 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_40
  · exact host_neg_41
  · exact host_neg_42
  · exact host_neg_43
  · exact host_neg_44
  · exact host_neg_45
  · exact host_neg_46
  · exact host_neg_47
  · exact host_neg_48
  · exact host_neg_49

end Erdos128
