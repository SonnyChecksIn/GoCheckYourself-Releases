module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_280 : canonHost8 ⟨280, by decide⟩ = 121865216 := by decide
theorem host_neg_280 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨280, by decide⟩)) < 0 := by
  rw [host_code_280]
  exact hostTotal8S8_neg_of_evalHostFast4 121865216 (by decide)

theorem host_code_281 : canonHost8 ⟨281, by decide⟩ = 125830366 := by decide
theorem host_neg_281 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨281, by decide⟩)) < 0 := by
  rw [host_code_281]
  exact hostTotal8S8_neg_of_evalHostFast4 125830366 (by decide)

theorem host_code_282 : canonHost8 ⟨282, by decide⟩ = 125895902 := by decide
theorem host_neg_282 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨282, by decide⟩)) < 0 := by
  rw [host_code_282]
  exact hostTotal8S8_neg_of_evalHostFast4 125895902 (by decide)

theorem host_code_283 : canonHost8 ⟨283, by decide⟩ = 125927424 := by decide
theorem host_neg_283 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨283, by decide⟩)) < 0 := by
  rw [host_code_283]
  exact hostTotal8S8_neg_of_evalHostFast4 125927424 (by decide)

theorem host_code_284 : canonHost8 ⟨284, by decide⟩ = 125929536 := by decide
theorem host_neg_284 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨284, by decide⟩)) < 0 := by
  rw [host_code_284]
  exact hostTotal8S8_neg_of_evalHostFast4 125929536 (by decide)

theorem host_code_285 : canonHost8 ⟨285, by decide⟩ = 125961438 := by decide
theorem host_neg_285 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨285, by decide⟩)) < 0 := by
  rw [host_code_285]
  exact hostTotal8S8_neg_of_evalHostFast4 125961438 (by decide)

theorem host_code_286 : canonHost8 ⟨286, by decide⟩ = 125963400 := by decide
theorem host_neg_286 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨286, by decide⟩)) < 0 := by
  rw [host_code_286]
  exact hostTotal8S8_neg_of_evalHostFast4 125963400 (by decide)

theorem host_code_287 : canonHost8 ⟨287, by decide⟩ = 125963480 := by decide
theorem host_neg_287 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨287, by decide⟩)) < 0 := by
  rw [host_code_287]
  exact hostTotal8S8_neg_of_evalHostFast4 125963480 (by decide)

theorem host_code_288 : canonHost8 ⟨288, by decide⟩ = 125996168 := by decide
theorem host_neg_288 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨288, by decide⟩)) < 0 := by
  rw [host_code_288]
  exact hostTotal8S8_neg_of_evalHostFast4 125996168 (by decide)

theorem host_code_289 : canonHost8 ⟨289, by decide⟩ = 126060608 := by decide
theorem host_neg_289 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨289, by decide⟩)) < 0 := by
  rw [host_code_289]
  exact hostTotal8S8_neg_of_evalHostFast4 126060608 (by decide)

theorem shard_28_neg (idx : Fin 410) (hlo : 280 ≤ idx.val) (hhi : idx.val < 290) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 280 ∨ v = 281 ∨ v = 282 ∨ v = 283 ∨ v = 284 ∨ v = 285 ∨ v = 286 ∨ v = 287 ∨ v = 288 ∨ v = 289 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_280
  · exact host_neg_281
  · exact host_neg_282
  · exact host_neg_283
  · exact host_neg_284
  · exact host_neg_285
  · exact host_neg_286
  · exact host_neg_287
  · exact host_neg_288
  · exact host_neg_289

end Erdos128
