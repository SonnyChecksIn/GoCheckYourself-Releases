module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_370 : canonHost8 ⟨370, by decide⟩ = 205554910 := by decide
theorem host_neg_370 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨370, by decide⟩)) < 0 := by
  rw [host_code_370]
  exact hostTotal8S8_neg_of_evalHostFast4 205554910 (by decide)

theorem host_code_371 : canonHost8 ⟨371, by decide⟩ = 205653214 := by decide
theorem host_neg_371 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨371, by decide⟩)) < 0 := by
  rw [host_code_371]
  exact hostTotal8S8_neg_of_evalHostFast4 205653214 (by decide)

theorem host_code_372 : canonHost8 ⟨372, by decide⟩ = 209716446 := by decide
theorem host_neg_372 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨372, by decide⟩)) < 0 := by
  rw [host_code_372]
  exact hostTotal8S8_neg_of_evalHostFast4 209716446 (by decide)

theorem host_code_373 : canonHost8 ⟨373, by decide⟩ = 209749214 := by decide
theorem host_neg_373 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨373, by decide⟩)) < 0 := by
  rw [host_code_373]
  exact hostTotal8S8_neg_of_evalHostFast4 209749214 (by decide)

theorem host_code_374 : canonHost8 ⟨374, by decide⟩ = 209816712 := by decide
theorem host_neg_374 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨374, by decide⟩)) < 0 := by
  rw [host_code_374]
  exact hostTotal8S8_neg_of_evalHostFast4 209816712 (by decide)

theorem host_code_375 : canonHost8 ⟨375, by decide⟩ = 209980826 := by decide
theorem host_neg_375 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨375, by decide⟩)) < 0 := by
  rw [host_code_375]
  exact hostTotal8S8_neg_of_evalHostFast4 209980826 (by decide)

theorem host_code_376 : canonHost8 ⟨376, by decide⟩ = 218107290 := by decide
theorem host_neg_376 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨376, by decide⟩)) < 0 := by
  rw [host_code_376]
  exact hostTotal8S8_neg_of_evalHostFast4 218107290 (by decide)

theorem host_code_377 : canonHost8 ⟨377, by decide⟩ = 218205320 := by decide
theorem host_neg_377 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨377, by decide⟩)) < 0 := by
  rw [host_code_377]
  exact hostTotal8S8_neg_of_evalHostFast4 218205320 (by decide)

theorem host_code_378 : canonHost8 ⟨378, by decide⟩ = 218236126 := by decide
theorem host_neg_378 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨378, by decide⟩)) < 0 := by
  rw [host_code_378]
  exact hostTotal8S8_neg_of_evalHostFast4 218236126 (by decide)

theorem host_code_379 : canonHost8 ⟨379, by decide⟩ = 218238362 := by decide
theorem host_neg_379 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨379, by decide⟩)) < 0 := by
  rw [host_code_379]
  exact hostTotal8S8_neg_of_evalHostFast4 218238362 (by decide)

theorem shard_37_neg (idx : Fin 410) (hlo : 370 ≤ idx.val) (hhi : idx.val < 380) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 370 ∨ v = 371 ∨ v = 372 ∨ v = 373 ∨ v = 374 ∨ v = 375 ∨ v = 376 ∨ v = 377 ∨ v = 378 ∨ v = 379 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_370
  · exact host_neg_371
  · exact host_neg_372
  · exact host_neg_373
  · exact host_neg_374
  · exact host_neg_375
  · exact host_neg_376
  · exact host_neg_377
  · exact host_neg_378
  · exact host_neg_379

end Erdos128
