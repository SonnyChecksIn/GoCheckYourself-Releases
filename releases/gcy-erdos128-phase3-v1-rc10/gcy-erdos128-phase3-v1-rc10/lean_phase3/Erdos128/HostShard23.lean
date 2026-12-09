module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_230 : canonHost8 ⟨230, by decide⟩ = 75531486 := by decide
theorem host_neg_230 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨230, by decide⟩)) < 0 := by
  rw [host_code_230]
  exact hostTotal8S8_neg_of_evalHostFast4 75531486 (by decide)

theorem host_code_231 : canonHost8 ⟨231, by decide⟩ = 75564254 := by decide
theorem host_neg_231 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨231, by decide⟩)) < 0 := by
  rw [host_code_231]
  exact hostTotal8S8_neg_of_evalHostFast4 75564254 (by decide)

theorem host_code_232 : canonHost8 ⟨232, by decide⟩ = 75597022 := by decide
theorem host_neg_232 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨232, by decide⟩)) < 0 := by
  rw [host_code_232]
  exact hostTotal8S8_neg_of_evalHostFast4 75597022 (by decide)

theorem host_code_233 : canonHost8 ⟨233, by decide⟩ = 75598984 := by decide
theorem host_neg_233 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨233, by decide⟩)) < 0 := by
  rw [host_code_233]
  exact hostTotal8S8_neg_of_evalHostFast4 75598984 (by decide)

theorem host_code_234 : canonHost8 ⟨234, by decide⟩ = 75629790 := by decide
theorem host_neg_234 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨234, by decide⟩)) < 0 := by
  rw [host_code_234]
  exact hostTotal8S8_neg_of_evalHostFast4 75629790 (by decide)

theorem host_code_235 : canonHost8 ⟨235, by decide⟩ = 75631752 := by decide
theorem host_neg_235 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨235, by decide⟩)) < 0 := by
  rw [host_code_235]
  exact hostTotal8S8_neg_of_evalHostFast4 75631752 (by decide)

theorem host_code_236 : canonHost8 ⟨236, by decide⟩ = 75730056 := by decide
theorem host_neg_236 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨236, by decide⟩)) < 0 := by
  rw [host_code_236]
  exact hostTotal8S8_neg_of_evalHostFast4 75730056 (by decide)

theorem host_code_237 : canonHost8 ⟨237, by decide⟩ = 75891934 := by decide
theorem host_neg_237 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨237, by decide⟩)) < 0 := by
  rw [host_code_237]
  exact hostTotal8S8_neg_of_evalHostFast4 75891934 (by decide)

theorem host_code_238 : canonHost8 ⟨238, by decide⟩ = 76418184 := by decide
theorem host_neg_238 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨238, by decide⟩)) < 0 := by
  rw [host_code_238]
  exact hostTotal8S8_neg_of_evalHostFast4 76418184 (by decide)

theorem host_code_239 : canonHost8 ⟨239, by decide⟩ = 79791104 := by decide
theorem host_neg_239 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨239, by decide⟩)) < 0 := by
  rw [host_code_239]
  exact hostTotal8S8_neg_of_evalHostFast4 79791104 (by decide)

theorem shard_23_neg (idx : Fin 410) (hlo : 230 ≤ idx.val) (hhi : idx.val < 240) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 230 ∨ v = 231 ∨ v = 232 ∨ v = 233 ∨ v = 234 ∨ v = 235 ∨ v = 236 ∨ v = 237 ∨ v = 238 ∨ v = 239 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_230
  · exact host_neg_231
  · exact host_neg_232
  · exact host_neg_233
  · exact host_neg_234
  · exact host_neg_235
  · exact host_neg_236
  · exact host_neg_237
  · exact host_neg_238
  · exact host_neg_239

end Erdos128
