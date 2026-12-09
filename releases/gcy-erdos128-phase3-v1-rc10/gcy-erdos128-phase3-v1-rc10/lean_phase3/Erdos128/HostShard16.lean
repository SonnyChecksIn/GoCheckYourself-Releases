module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_160 : canonHost8 ⟨160, by decide⟩ = 42110088 := by decide
theorem host_neg_160 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨160, by decide⟩)) < 0 := by
  rw [host_code_160]
  exact hostTotal8S8_neg_of_evalHostFast4 42110088 (by decide)

theorem host_code_161 : canonHost8 ⟨161, by decide⟩ = 42142784 := by decide
theorem host_neg_161 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨161, by decide⟩)) < 0 := by
  rw [host_code_161]
  exact hostTotal8S8_neg_of_evalHostFast4 42142784 (by decide)

theorem host_code_162 : canonHost8 ⟨162, by decide⟩ = 42339464 := by decide
theorem host_neg_162 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨162, by decide⟩)) < 0 := by
  rw [host_code_162]
  exact hostTotal8S8_neg_of_evalHostFast4 42339464 (by decide)

theorem host_code_163 : canonHost8 ⟨163, by decide⟩ = 42339538 := by decide
theorem host_neg_163 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨163, by decide⟩)) < 0 := by
  rw [host_code_163]
  exact hostTotal8S8_neg_of_evalHostFast4 42339538 (by decide)

theorem host_code_164 : canonHost8 ⟨164, by decide⟩ = 44207240 := by decide
theorem host_neg_164 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨164, by decide⟩)) < 0 := by
  rw [host_code_164]
  exact hostTotal8S8_neg_of_evalHostFast4 44207240 (by decide)

theorem host_code_165 : canonHost8 ⟨165, by decide⟩ = 44436616 := by decide
theorem host_neg_165 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨165, by decide⟩)) < 0 := by
  rw [host_code_165]
  exact hostTotal8S8_neg_of_evalHostFast4 44436616 (by decide)

theorem host_code_166 : canonHost8 ⟨166, by decide⟩ = 44502152 := by decide
theorem host_neg_166 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨166, by decide⟩)) < 0 := by
  rw [host_code_166]
  exact hostTotal8S8_neg_of_evalHostFast4 44502152 (by decide)

theorem host_code_167 : canonHost8 ⟨167, by decide⟩ = 46237760 := by decide
theorem host_neg_167 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨167, by decide⟩)) < 0 := by
  rw [host_code_167]
  exact hostTotal8S8_neg_of_evalHostFast4 46237760 (by decide)

theorem host_code_168 : canonHost8 ⟨168, by decide⟩ = 46303296 := by decide
theorem host_neg_168 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨168, by decide⟩)) < 0 := by
  rw [host_code_168]
  exact hostTotal8S8_neg_of_evalHostFast4 46303296 (by decide)

theorem host_code_169 : canonHost8 ⟨169, by decide⟩ = 46337088 := by decide
theorem host_neg_169 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨169, by decide⟩)) < 0 := by
  rw [host_code_169]
  exact hostTotal8S8_neg_of_evalHostFast4 46337088 (by decide)

theorem shard_16_neg (idx : Fin 410) (hlo : 160 ≤ idx.val) (hhi : idx.val < 170) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 160 ∨ v = 161 ∨ v = 162 ∨ v = 163 ∨ v = 164 ∨ v = 165 ∨ v = 166 ∨ v = 167 ∨ v = 168 ∨ v = 169 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_160
  · exact host_neg_161
  · exact host_neg_162
  · exact host_neg_163
  · exact host_neg_164
  · exact host_neg_165
  · exact host_neg_166
  · exact host_neg_167
  · exact host_neg_168
  · exact host_neg_169

end Erdos128
