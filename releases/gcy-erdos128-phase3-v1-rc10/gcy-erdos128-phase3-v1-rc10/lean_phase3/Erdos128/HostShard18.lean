module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_180 : canonHost8 ⟨180, by decide⟩ = 50793608 := by decide
theorem host_neg_180 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨180, by decide⟩)) < 0 := by
  rw [host_code_180]
  exact hostTotal8S8_neg_of_evalHostFast4 50793608 (by decide)

theorem host_code_181 : canonHost8 ⟨181, by decide⟩ = 52626432 := by decide
theorem host_neg_181 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨181, by decide⟩)) < 0 := by
  rw [host_code_181]
  exact hostTotal8S8_neg_of_evalHostFast4 52626432 (by decide)

theorem host_code_182 : canonHost8 ⟨182, by decide⟩ = 52658176 := by decide
theorem host_neg_182 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨182, by decide⟩)) < 0 := by
  rw [host_code_182]
  exact hostTotal8S8_neg_of_evalHostFast4 52658176 (by decide)

theorem host_code_183 : canonHost8 ⟨183, by decide⟩ = 52659200 := by decide
theorem host_neg_183 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨183, by decide⟩)) < 0 := by
  rw [host_code_183]
  exact hostTotal8S8_neg_of_evalHostFast4 52659200 (by decide)

theorem host_code_184 : canonHost8 ⟨184, by decide⟩ = 52661248 := by decide
theorem host_neg_184 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨184, by decide⟩)) < 0 := by
  rw [host_code_184]
  exact hostTotal8S8_neg_of_evalHostFast4 52661248 (by decide)

theorem host_code_185 : canonHost8 ⟨185, by decide⟩ = 58721502 := by decide
theorem host_neg_185 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨185, by decide⟩)) < 0 := by
  rw [host_code_185]
  exact hostTotal8S8_neg_of_evalHostFast4 58721502 (by decide)

theorem host_code_186 : canonHost8 ⟨186, by decide⟩ = 58754270 := by decide
theorem host_neg_186 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨186, by decide⟩)) < 0 := by
  rw [host_code_186]
  exact hostTotal8S8_neg_of_evalHostFast4 58754270 (by decide)

theorem host_code_187 : canonHost8 ⟨187, by decide⟩ = 58756306 := by decide
theorem host_neg_187 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨187, by decide⟩)) < 0 := by
  rw [host_code_187]
  exact hostTotal8S8_neg_of_evalHostFast4 58756306 (by decide)

theorem host_code_188 : canonHost8 ⟨188, by decide⟩ = 58757336 := by decide
theorem host_neg_188 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨188, by decide⟩)) < 0 := by
  rw [host_code_188]
  exact hostTotal8S8_neg_of_evalHostFast4 58757336 (by decide)

theorem host_code_189 : canonHost8 ⟨189, by decide⟩ = 58786816 := by decide
theorem host_neg_189 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨189, by decide⟩)) < 0 := by
  rw [host_code_189]
  exact hostTotal8S8_neg_of_evalHostFast4 58786816 (by decide)

theorem shard_18_neg (idx : Fin 410) (hlo : 180 ≤ idx.val) (hhi : idx.val < 190) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 180 ∨ v = 181 ∨ v = 182 ∨ v = 183 ∨ v = 184 ∨ v = 185 ∨ v = 186 ∨ v = 187 ∨ v = 188 ∨ v = 189 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_180
  · exact host_neg_181
  · exact host_neg_182
  · exact host_neg_183
  · exact host_neg_184
  · exact host_neg_185
  · exact host_neg_186
  · exact host_neg_187
  · exact host_neg_188
  · exact host_neg_189

end Erdos128
