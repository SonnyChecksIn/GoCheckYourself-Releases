module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_70 : canonHost8 ⟨70, by decide⟩ = 16813266 := by decide
theorem host_neg_70 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨70, by decide⟩)) < 0 := by
  rw [host_code_70]
  exact hostTotal8S8_neg_of_evalHostFast4 16813266 (by decide)

theorem host_code_71 : canonHost8 ⟨71, by decide⟩ = 16814296 := by decide
theorem host_neg_71 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨71, by decide⟩)) < 0 := by
  rw [host_code_71]
  exact hostTotal8S8_neg_of_evalHostFast4 16814296 (by decide)

theorem host_code_72 : canonHost8 ⟨72, by decide⟩ = 16878728 := by decide
theorem host_neg_72 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨72, by decide⟩)) < 0 := by
  rw [host_code_72]
  exact hostTotal8S8_neg_of_evalHostFast4 16878728 (by decide)

theorem host_code_73 : canonHost8 ⟨73, by decide⟩ = 16909534 := by decide
theorem host_neg_73 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨73, by decide⟩)) < 0 := by
  rw [host_code_73]
  exact hostTotal8S8_neg_of_evalHostFast4 16909534 (by decide)

theorem host_code_74 : canonHost8 ⟨74, by decide⟩ = 16910400 := by decide
theorem host_neg_74 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨74, by decide⟩)) < 0 := by
  rw [host_code_74]
  exact hostTotal8S8_neg_of_evalHostFast4 16910400 (by decide)

theorem host_code_75 : canonHost8 ⟨75, by decide⟩ = 16911496 := by decide
theorem host_neg_75 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨75, by decide⟩)) < 0 := by
  rw [host_code_75]
  exact hostTotal8S8_neg_of_evalHostFast4 16911496 (by decide)

theorem host_code_76 : canonHost8 ⟨76, by decide⟩ = 16911552 := by decide
theorem host_neg_76 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨76, by decide⟩)) < 0 := by
  rw [host_code_76]
  exact hostTotal8S8_neg_of_evalHostFast4 16911552 (by decide)

theorem host_code_77 : canonHost8 ⟨77, by decide⟩ = 16911570 := by decide
theorem host_neg_77 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨77, by decide⟩)) < 0 := by
  rw [host_code_77]
  exact hostTotal8S8_neg_of_evalHostFast4 16911570 (by decide)

theorem host_code_78 : canonHost8 ⟨78, by decide⟩ = 16911770 := by decide
theorem host_neg_78 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨78, by decide⟩)) < 0 := by
  rw [host_code_78]
  exact hostTotal8S8_neg_of_evalHostFast4 16911770 (by decide)

theorem host_code_79 : canonHost8 ⟨79, by decide⟩ = 17042842 := by decide
theorem host_neg_79 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨79, by decide⟩)) < 0 := by
  rw [host_code_79]
  exact hostTotal8S8_neg_of_evalHostFast4 17042842 (by decide)

theorem shard_07_neg (idx : Fin 410) (hlo : 70 ≤ idx.val) (hhi : idx.val < 80) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 70 ∨ v = 71 ∨ v = 72 ∨ v = 73 ∨ v = 74 ∨ v = 75 ∨ v = 76 ∨ v = 77 ∨ v = 78 ∨ v = 79 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_70
  · exact host_neg_71
  · exact host_neg_72
  · exact host_neg_73
  · exact host_neg_74
  · exact host_neg_75
  · exact host_neg_76
  · exact host_neg_77
  · exact host_neg_78
  · exact host_neg_79

end Erdos128
