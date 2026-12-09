module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_240 : canonHost8 ⟨240, by decide⟩ = 83889562 := by decide
theorem host_neg_240 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨240, by decide⟩)) < 0 := by
  rw [host_code_240]
  exact hostTotal8S8_neg_of_evalHostFast4 83889562 (by decide)

theorem host_code_241 : canonHost8 ⟨241, by decide⟩ = 83987592 := by decide
theorem host_neg_241 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨241, by decide⟩)) < 0 := by
  rw [host_code_241]
  exact hostTotal8S8_neg_of_evalHostFast4 83987592 (by decide)

theorem host_code_242 : canonHost8 ⟨242, by decide⟩ = 84018398 := by decide
theorem host_neg_242 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨242, by decide⟩)) < 0 := by
  rw [host_code_242]
  exact hostTotal8S8_neg_of_evalHostFast4 84018398 (by decide)

theorem host_code_243 : canonHost8 ⟨243, by decide⟩ = 84020634 := by decide
theorem host_neg_243 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨243, by decide⟩)) < 0 := by
  rw [host_code_243]
  exact hostTotal8S8_neg_of_evalHostFast4 84020634 (by decide)

theorem host_code_244 : canonHost8 ⟨244, by decide⟩ = 84054232 := by decide
theorem host_neg_244 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨244, by decide⟩)) < 0 := by
  rw [host_code_244]
  exact hostTotal8S8_neg_of_evalHostFast4 84054232 (by decide)

theorem host_code_245 : canonHost8 ⟨245, by decide⟩ = 92275934 := by decide
theorem host_neg_245 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨245, by decide⟩)) < 0 := by
  rw [host_code_245]
  exact hostTotal8S8_neg_of_evalHostFast4 92275934 (by decide)

theorem host_code_246 : canonHost8 ⟨246, by decide⟩ = 92278170 := by decide
theorem host_neg_246 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨246, by decide⟩)) < 0 := by
  rw [host_code_246]
  exact hostTotal8S8_neg_of_evalHostFast4 92278170 (by decide)

theorem host_code_247 : canonHost8 ⟨247, by decide⟩ = 92308702 := by decide
theorem host_neg_247 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨247, by decide⟩)) < 0 := by
  rw [host_code_247]
  exact hostTotal8S8_neg_of_evalHostFast4 92308702 (by decide)

theorem host_code_248 : canonHost8 ⟨248, by decide⟩ = 92376200 := by decide
theorem host_neg_248 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨248, by decide⟩)) < 0 := by
  rw [host_code_248]
  exact hostTotal8S8_neg_of_evalHostFast4 92376200 (by decide)

theorem host_code_249 : canonHost8 ⟨249, by decide⟩ = 92407006 := by decide
theorem host_neg_249 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨249, by decide⟩)) < 0 := by
  rw [host_code_249]
  exact hostTotal8S8_neg_of_evalHostFast4 92407006 (by decide)

theorem shard_24_neg (idx : Fin 410) (hlo : 240 ≤ idx.val) (hhi : idx.val < 250) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 240 ∨ v = 241 ∨ v = 242 ∨ v = 243 ∨ v = 244 ∨ v = 245 ∨ v = 246 ∨ v = 247 ∨ v = 248 ∨ v = 249 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_240
  · exact host_neg_241
  · exact host_neg_242
  · exact host_neg_243
  · exact host_neg_244
  · exact host_neg_245
  · exact host_neg_246
  · exact host_neg_247
  · exact host_neg_248
  · exact host_neg_249

end Erdos128
