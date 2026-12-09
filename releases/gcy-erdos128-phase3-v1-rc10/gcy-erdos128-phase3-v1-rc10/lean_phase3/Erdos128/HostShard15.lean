module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_150 : canonHost8 ⟨150, by decide⟩ = 33590482 := by decide
theorem host_neg_150 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨150, by decide⟩)) < 0 := by
  rw [host_code_150]
  exact hostTotal8S8_neg_of_evalHostFast4 33590482 (by decide)

theorem host_code_151 : canonHost8 ⟨151, by decide⟩ = 33688786 := by decide
theorem host_neg_151 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨151, by decide⟩)) < 0 := by
  rw [host_code_151]
  exact hostTotal8S8_neg_of_evalHostFast4 33688786 (by decide)

theorem host_code_152 : canonHost8 ⟨152, by decide⟩ = 33688986 := by decide
theorem host_neg_152 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨152, by decide⟩)) < 0 := by
  rw [host_code_152]
  exact hostTotal8S8_neg_of_evalHostFast4 33688986 (by decide)

theorem host_code_153 : canonHost8 ⟨153, by decide⟩ = 33754322 := by decide
theorem host_neg_153 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨153, by decide⟩)) < 0 := by
  rw [host_code_153]
  exact hostTotal8S8_neg_of_evalHostFast4 33754322 (by decide)

theorem host_code_154 : canonHost8 ⟨154, by decide⟩ = 38145088 := by decide
theorem host_neg_154 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨154, by decide⟩)) < 0 := by
  rw [host_code_154]
  exact hostTotal8S8_neg_of_evalHostFast4 38145088 (by decide)

theorem host_code_155 : canonHost8 ⟨155, by decide⟩ = 41979090 := by decide
theorem host_neg_155 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨155, by decide⟩)) < 0 := by
  rw [host_code_155]
  exact hostTotal8S8_neg_of_evalHostFast4 41979090 (by decide)

theorem host_code_156 : canonHost8 ⟨156, by decide⟩ = 42043456 := by decide
theorem host_neg_156 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨156, by decide⟩)) < 0 := by
  rw [host_code_156]
  exact hostTotal8S8_neg_of_evalHostFast4 42043456 (by decide)

theorem host_code_157 : canonHost8 ⟨157, by decide⟩ = 42044608 := by decide
theorem host_neg_157 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨157, by decide⟩)) < 0 := by
  rw [host_code_157]
  exact hostTotal8S8_neg_of_evalHostFast4 42044608 (by decide)

theorem host_code_158 : canonHost8 ⟨158, by decide⟩ = 42077394 := by decide
theorem host_neg_158 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨158, by decide⟩)) < 0 := by
  rw [host_code_158]
  exact hostTotal8S8_neg_of_evalHostFast4 42077394 (by decide)

theorem host_code_159 : canonHost8 ⟨159, by decide⟩ = 42108992 := by decide
theorem host_neg_159 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨159, by decide⟩)) < 0 := by
  rw [host_code_159]
  exact hostTotal8S8_neg_of_evalHostFast4 42108992 (by decide)

theorem shard_15_neg (idx : Fin 410) (hlo : 150 ≤ idx.val) (hhi : idx.val < 160) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 150 ∨ v = 151 ∨ v = 152 ∨ v = 153 ∨ v = 154 ∨ v = 155 ∨ v = 156 ∨ v = 157 ∨ v = 158 ∨ v = 159 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_150
  · exact host_neg_151
  · exact host_neg_152
  · exact host_neg_153
  · exact host_neg_154
  · exact host_neg_155
  · exact host_neg_156
  · exact host_neg_157
  · exact host_neg_158
  · exact host_neg_159

end Erdos128
