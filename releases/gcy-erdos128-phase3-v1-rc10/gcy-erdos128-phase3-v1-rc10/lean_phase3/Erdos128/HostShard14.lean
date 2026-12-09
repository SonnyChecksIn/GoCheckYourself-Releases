module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_140 : canonHost8 ⟨140, by decide⟩ = 31591616 := by decide
theorem host_neg_140 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨140, by decide⟩)) < 0 := by
  rw [host_code_140]
  exact hostTotal8S8_neg_of_evalHostFast4 31591616 (by decide)

theorem host_code_141 : canonHost8 ⟨141, by decide⟩ = 31623232 := by decide
theorem host_neg_141 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨141, by decide⟩)) < 0 := by
  rw [host_code_141]
  exact hostTotal8S8_neg_of_evalHostFast4 31623232 (by decide)

theorem host_code_142 : canonHost8 ⟨142, by decide⟩ = 31654912 := by decide
theorem host_neg_142 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨142, by decide⟩)) < 0 := by
  rw [host_code_142]
  exact hostTotal8S8_neg_of_evalHostFast4 31654912 (by decide)

theorem host_code_143 : canonHost8 ⟨143, by decide⟩ = 31657024 := by decide
theorem host_neg_143 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨143, by decide⟩)) < 0 := by
  rw [host_code_143]
  exact hostTotal8S8_neg_of_evalHostFast4 31657024 (by decide)

theorem host_code_144 : canonHost8 ⟨144, by decide⟩ = 31689920 := by decide
theorem host_neg_144 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨144, by decide⟩)) < 0 := by
  rw [host_code_144]
  exact hostTotal8S8_neg_of_evalHostFast4 31689920 (by decide)

theorem host_code_145 : canonHost8 ⟨145, by decide⟩ = 31852608 := by decide
theorem host_neg_145 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨145, by decide⟩)) < 0 := by
  rw [host_code_145]
  exact hostTotal8S8_neg_of_evalHostFast4 31852608 (by decide)

theorem host_code_146 : canonHost8 ⟨146, by decide⟩ = 31853568 := by decide
theorem host_neg_146 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨146, by decide⟩)) < 0 := by
  rw [host_code_146]
  exact hostTotal8S8_neg_of_evalHostFast4 31853568 (by decide)

theorem host_code_147 : canonHost8 ⟨147, by decide⟩ = 31853632 := by decide
theorem host_neg_147 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨147, by decide⟩)) < 0 := by
  rw [host_code_147]
  exact hostTotal8S8_neg_of_evalHostFast4 31853632 (by decide)

theorem host_code_148 : canonHost8 ⟨148, by decide⟩ = 31853760 := by decide
theorem host_neg_148 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨148, by decide⟩)) < 0 := by
  rw [host_code_148]
  exact hostTotal8S8_neg_of_evalHostFast4 31853760 (by decide)

theorem host_code_149 : canonHost8 ⟨149, by decide⟩ = 31886528 := by decide
theorem host_neg_149 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨149, by decide⟩)) < 0 := by
  rw [host_code_149]
  exact hostTotal8S8_neg_of_evalHostFast4 31886528 (by decide)

theorem shard_14_neg (idx : Fin 410) (hlo : 140 ≤ idx.val) (hhi : idx.val < 150) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 140 ∨ v = 141 ∨ v = 142 ∨ v = 143 ∨ v = 144 ∨ v = 145 ∨ v = 146 ∨ v = 147 ∨ v = 148 ∨ v = 149 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_140
  · exact host_neg_141
  · exact host_neg_142
  · exact host_neg_143
  · exact host_neg_144
  · exact host_neg_145
  · exact host_neg_146
  · exact host_neg_147
  · exact host_neg_148
  · exact host_neg_149

end Erdos128
