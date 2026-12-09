module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_220 : canonHost8 ⟨220, by decide⟩ = 67110110 := by decide
theorem host_neg_220 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨220, by decide⟩)) < 0 := by
  rw [host_code_220]
  exact hostTotal8S8_neg_of_evalHostFast4 67110110 (by decide)

theorem host_code_221 : canonHost8 ⟨221, by decide⟩ = 67208414 := by decide
theorem host_neg_221 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨221, by decide⟩)) < 0 := by
  rw [host_code_221]
  exact hostTotal8S8_neg_of_evalHostFast4 67208414 (by decide)

theorem host_code_222 : canonHost8 ⟨222, by decide⟩ = 67241182 := by decide
theorem host_neg_222 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨222, by decide⟩)) < 0 := by
  rw [host_code_222]
  exact hostTotal8S8_neg_of_evalHostFast4 67241182 (by decide)

theorem host_code_223 : canonHost8 ⟨223, by decide⟩ = 69374168 := by decide
theorem host_neg_223 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨223, by decide⟩)) < 0 := by
  rw [host_code_223]
  exact hostTotal8S8_neg_of_evalHostFast4 69374168 (by decide)

theorem host_code_224 : canonHost8 ⟨224, by decide⟩ = 71304414 := by decide
theorem host_neg_224 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨224, by decide⟩)) < 0 := by
  rw [host_code_224]
  exact hostTotal8S8_neg_of_evalHostFast4 71304414 (by decide)

theorem host_code_225 : canonHost8 ⟨225, by decide⟩ = 71337182 := by decide
theorem host_neg_225 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨225, by decide⟩)) < 0 := by
  rw [host_code_225]
  exact hostTotal8S8_neg_of_evalHostFast4 71337182 (by decide)

theorem host_code_226 : canonHost8 ⟨226, by decide⟩ = 71402496 := by decide
theorem host_neg_226 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨226, by decide⟩)) < 0 := by
  rw [host_code_226]
  exact hostTotal8S8_neg_of_evalHostFast4 71402496 (by decide)

theorem host_code_227 : canonHost8 ⟨227, by decide⟩ = 71402718 := by decide
theorem host_neg_227 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨227, by decide⟩)) < 0 := by
  rw [host_code_227]
  exact hostTotal8S8_neg_of_evalHostFast4 71402718 (by decide)

theorem host_code_228 : canonHost8 ⟨228, by decide⟩ = 72221918 := by decide
theorem host_neg_228 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨228, by decide⟩)) < 0 := by
  rw [host_code_228]
  exact hostTotal8S8_neg_of_evalHostFast4 72221918 (by decide)

theorem host_code_229 : canonHost8 ⟨229, by decide⟩ = 75498718 := by decide
theorem host_neg_229 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨229, by decide⟩)) < 0 := by
  rw [host_code_229]
  exact hostTotal8S8_neg_of_evalHostFast4 75498718 (by decide)

theorem shard_22_neg (idx : Fin 410) (hlo : 220 ≤ idx.val) (hhi : idx.val < 230) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 220 ∨ v = 221 ∨ v = 222 ∨ v = 223 ∨ v = 224 ∨ v = 225 ∨ v = 226 ∨ v = 227 ∨ v = 228 ∨ v = 229 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_220
  · exact host_neg_221
  · exact host_neg_222
  · exact host_neg_223
  · exact host_neg_224
  · exact host_neg_225
  · exact host_neg_226
  · exact host_neg_227
  · exact host_neg_228
  · exact host_neg_229

end Erdos128
