module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_60 : canonHost8 ⟨60, by decide⟩ = 14680064 := by decide
theorem host_neg_60 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨60, by decide⟩)) < 0 := by
  rw [host_code_60]
  exact hostTotal8S8_neg_of_evalHostFast4 14680064 (by decide)

theorem host_code_61 : canonHost8 ⟨61, by decide⟩ = 14712832 := by decide
theorem host_neg_61 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨61, by decide⟩)) < 0 := by
  rw [host_code_61]
  exact hostTotal8S8_neg_of_evalHostFast4 14712832 (by decide)

theorem host_code_62 : canonHost8 ⟨62, by decide⟩ = 14746624 := by decide
theorem host_neg_62 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨62, by decide⟩)) < 0 := by
  rw [host_code_62]
  exact hostTotal8S8_neg_of_evalHostFast4 14746624 (by decide)

theorem host_code_63 : canonHost8 ⟨63, by decide⟩ = 14778368 := by decide
theorem host_neg_63 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨63, by decide⟩)) < 0 := by
  rw [host_code_63]
  exact hostTotal8S8_neg_of_evalHostFast4 14778368 (by decide)

theorem host_code_64 : canonHost8 ⟨64, by decide⟩ = 14779392 := by decide
theorem host_neg_64 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨64, by decide⟩)) < 0 := by
  rw [host_code_64]
  exact hostTotal8S8_neg_of_evalHostFast4 14779392 (by decide)

theorem host_code_65 : canonHost8 ⟨65, by decide⟩ = 14780480 := by decide
theorem host_neg_65 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨65, by decide⟩)) < 0 := by
  rw [host_code_65]
  exact hostTotal8S8_neg_of_evalHostFast4 14780480 (by decide)

theorem host_code_66 : canonHost8 ⟨66, by decide⟩ = 14781440 := by decide
theorem host_neg_66 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨66, by decide⟩)) < 0 := by
  rw [host_code_66]
  exact hostTotal8S8_neg_of_evalHostFast4 14781440 (by decide)

theorem host_code_67 : canonHost8 ⟨67, by decide⟩ = 14781632 := by decide
theorem host_neg_67 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨67, by decide⟩)) < 0 := by
  rw [host_code_67]
  exact hostTotal8S8_neg_of_evalHostFast4 14781632 (by decide)

theorem host_code_68 : canonHost8 ⟨68, by decide⟩ = 14781656 := by decide
theorem host_neg_68 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨68, by decide⟩)) < 0 := by
  rw [host_code_68]
  exact hostTotal8S8_neg_of_evalHostFast4 14781656 (by decide)

theorem host_code_69 : canonHost8 ⟨69, by decide⟩ = 16780698 := by decide
theorem host_neg_69 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨69, by decide⟩)) < 0 := by
  rw [host_code_69]
  exact hostTotal8S8_neg_of_evalHostFast4 16780698 (by decide)

theorem shard_06_neg (idx : Fin 410) (hlo : 60 ≤ idx.val) (hhi : idx.val < 70) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 60 ∨ v = 61 ∨ v = 62 ∨ v = 63 ∨ v = 64 ∨ v = 65 ∨ v = 66 ∨ v = 67 ∨ v = 68 ∨ v = 69 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_60
  · exact host_neg_61
  · exact host_neg_62
  · exact host_neg_63
  · exact host_neg_64
  · exact host_neg_65
  · exact host_neg_66
  · exact host_neg_67
  · exact host_neg_68
  · exact host_neg_69

end Erdos128
