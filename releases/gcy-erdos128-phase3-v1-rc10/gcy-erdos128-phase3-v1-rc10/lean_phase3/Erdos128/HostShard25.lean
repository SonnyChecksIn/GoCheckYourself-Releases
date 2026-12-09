module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_250 : canonHost8 ⟨250, by decide⟩ = 92408968 := by decide
theorem host_neg_250 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨250, by decide⟩)) < 0 := by
  rw [host_code_250]
  exact hostTotal8S8_neg_of_evalHostFast4 92408968 (by decide)

theorem host_code_251 : canonHost8 ⟨251, by decide⟩ = 92409242 := by decide
theorem host_neg_251 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨251, by decide⟩)) < 0 := by
  rw [host_code_251]
  exact hostTotal8S8_neg_of_evalHostFast4 92409242 (by decide)

theorem host_code_252 : canonHost8 ⟨252, by decide⟩ = 92474778 := by decide
theorem host_neg_252 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨252, by decide⟩)) < 0 := by
  rw [host_code_252]
  exact hostTotal8S8_neg_of_evalHostFast4 92474778 (by decide)

theorem host_code_253 : canonHost8 ⟨253, by decide⟩ = 92669150 := by decide
theorem host_neg_253 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨253, by decide⟩)) < 0 := by
  rw [host_code_253]
  exact hostTotal8S8_neg_of_evalHostFast4 92669150 (by decide)

theorem host_code_254 : canonHost8 ⟨254, by decide⟩ = 93195474 := by decide
theorem host_neg_254 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨254, by decide⟩)) < 0 := by
  rw [host_code_254]
  exact hostTotal8S8_neg_of_evalHostFast4 93195474 (by decide)

theorem host_code_255 : canonHost8 ⟨255, by decide⟩ = 96568320 := by decide
theorem host_neg_255 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨255, by decide⟩)) < 0 := by
  rw [host_code_255]
  exact hostTotal8S8_neg_of_evalHostFast4 96568320 (by decide)

theorem host_code_256 : canonHost8 ⟨256, by decide⟩ = 100699346 := by decide
theorem host_neg_256 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨256, by decide⟩)) < 0 := by
  rw [host_code_256]
  exact hostTotal8S8_neg_of_evalHostFast4 100699346 (by decide)

theorem host_code_257 : canonHost8 ⟨257, by decide⟩ = 100763712 := by decide
theorem host_neg_257 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨257, by decide⟩)) < 0 := by
  rw [host_code_257]
  exact hostTotal8S8_neg_of_evalHostFast4 100763712 (by decide)

theorem host_code_258 : canonHost8 ⟨258, by decide⟩ = 100764864 := by decide
theorem host_neg_258 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨258, by decide⟩)) < 0 := by
  rw [host_code_258]
  exact hostTotal8S8_neg_of_evalHostFast4 100764864 (by decide)

theorem host_code_259 : canonHost8 ⟨259, by decide⟩ = 100863186 := by decide
theorem host_neg_259 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨259, by decide⟩)) < 0 := by
  rw [host_code_259]
  exact hostTotal8S8_neg_of_evalHostFast4 100863186 (by decide)

theorem shard_25_neg (idx : Fin 410) (hlo : 250 ≤ idx.val) (hhi : idx.val < 260) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 250 ∨ v = 251 ∨ v = 252 ∨ v = 253 ∨ v = 254 ∨ v = 255 ∨ v = 256 ∨ v = 257 ∨ v = 258 ∨ v = 259 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_250
  · exact host_neg_251
  · exact host_neg_252
  · exact host_neg_253
  · exact host_neg_254
  · exact host_neg_255
  · exact host_neg_256
  · exact host_neg_257
  · exact host_neg_258
  · exact host_neg_259

end Erdos128
