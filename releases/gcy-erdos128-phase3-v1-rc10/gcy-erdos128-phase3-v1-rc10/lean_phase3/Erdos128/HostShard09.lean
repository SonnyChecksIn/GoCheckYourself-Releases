module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_90 : canonHost8 ⟨90, by decide⟩ = 25167070 := by decide
theorem host_neg_90 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨90, by decide⟩)) < 0 := by
  rw [host_code_90]
  exact hostTotal8S8_neg_of_evalHostFast4 25167070 (by decide)

theorem host_code_91 : canonHost8 ⟨91, by decide⟩ = 25169306 := by decide
theorem host_neg_91 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨91, by decide⟩)) < 0 := by
  rw [host_code_91]
  exact hostTotal8S8_neg_of_evalHostFast4 25169306 (by decide)

theorem host_code_92 : canonHost8 ⟨92, by decide⟩ = 25199838 := by decide
theorem host_neg_92 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨92, by decide⟩)) < 0 := by
  rw [host_code_92]
  exact hostTotal8S8_neg_of_evalHostFast4 25199838 (by decide)

theorem host_code_93 : canonHost8 ⟨93, by decide⟩ = 25201874 := by decide
theorem host_neg_93 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨93, by decide⟩)) < 0 := by
  rw [host_code_93]
  exact hostTotal8S8_neg_of_evalHostFast4 25201874 (by decide)

theorem host_code_94 : canonHost8 ⟨94, by decide⟩ = 25202904 := by decide
theorem host_neg_94 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨94, by decide⟩)) < 0 := by
  rw [host_code_94]
  exact hostTotal8S8_neg_of_evalHostFast4 25202904 (by decide)

theorem host_code_95 : canonHost8 ⟨95, by decide⟩ = 25232384 := by decide
theorem host_neg_95 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨95, by decide⟩)) < 0 := by
  rw [host_code_95]
  exact hostTotal8S8_neg_of_evalHostFast4 25232384 (by decide)

theorem host_code_96 : canonHost8 ⟨96, by decide⟩ = 25232606 := by decide
theorem host_neg_96 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨96, by decide⟩)) < 0 := by
  rw [host_code_96]
  exact hostTotal8S8_neg_of_evalHostFast4 25232606 (by decide)

theorem host_code_97 : canonHost8 ⟨97, by decide⟩ = 25264128 := by decide
theorem host_neg_97 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨97, by decide⟩)) < 0 := by
  rw [host_code_97]
  exact hostTotal8S8_neg_of_evalHostFast4 25264128 (by decide)

theorem host_code_98 : canonHost8 ⟨98, by decide⟩ = 25265152 := by decide
theorem host_neg_98 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨98, by decide⟩)) < 0 := by
  rw [host_code_98]
  exact hostTotal8S8_neg_of_evalHostFast4 25265152 (by decide)

theorem host_code_99 : canonHost8 ⟨99, by decide⟩ = 25265374 := by decide
theorem host_neg_99 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨99, by decide⟩)) < 0 := by
  rw [host_code_99]
  exact hostTotal8S8_neg_of_evalHostFast4 25265374 (by decide)

theorem shard_09_neg (idx : Fin 410) (hlo : 90 ≤ idx.val) (hhi : idx.val < 100) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 90 ∨ v = 91 ∨ v = 92 ∨ v = 93 ∨ v = 94 ∨ v = 95 ∨ v = 96 ∨ v = 97 ∨ v = 98 ∨ v = 99 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_90
  · exact host_neg_91
  · exact host_neg_92
  · exact host_neg_93
  · exact host_neg_94
  · exact host_neg_95
  · exact host_neg_96
  · exact host_neg_97
  · exact host_neg_98
  · exact host_neg_99

end Erdos128
