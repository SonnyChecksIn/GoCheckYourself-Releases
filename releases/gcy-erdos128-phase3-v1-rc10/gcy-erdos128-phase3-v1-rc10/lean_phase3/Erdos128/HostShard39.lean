module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_390 : canonHost8 ⟨390, by decide⟩ = 243370048 := by decide
theorem host_neg_390 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨390, by decide⟩)) < 0 := by
  rw [host_code_390]
  exact hostTotal8S8_neg_of_evalHostFast4 243370048 (by decide)

theorem host_code_391 : canonHost8 ⟨391, by decide⟩ = 251759832 := by decide
theorem host_neg_391 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨391, by decide⟩)) < 0 := by
  rw [host_code_391]
  exact hostTotal8S8_neg_of_evalHostFast4 251759832 (by decide)

theorem host_code_392 : canonHost8 ⟨392, by decide⟩ = 251790558 := by decide
theorem host_neg_392 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨392, by decide⟩)) < 0 := by
  rw [host_code_392]
  exact hostTotal8S8_neg_of_evalHostFast4 251790558 (by decide)

theorem host_code_393 : canonHost8 ⟨393, by decide⟩ = 251792594 := by decide
theorem host_neg_393 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨393, by decide⟩)) < 0 := by
  rw [host_code_393]
  exact hostTotal8S8_neg_of_evalHostFast4 251792594 (by decide)

theorem host_code_394 : canonHost8 ⟨394, by decide⟩ = 251792794 := by decide
theorem host_neg_394 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨394, by decide⟩)) < 0 := by
  rw [host_code_394]
  exact hostTotal8S8_neg_of_evalHostFast4 251792794 (by decide)

theorem host_code_395 : canonHost8 ⟨395, by decide⟩ = 251826392 := by decide
theorem host_neg_395 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨395, by decide⟩)) < 0 := by
  rw [host_code_395]
  exact hostTotal8S8_neg_of_evalHostFast4 251826392 (by decide)

theorem host_code_396 : canonHost8 ⟨396, by decide⟩ = 251858130 := by decide
theorem host_neg_396 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨396, by decide⟩)) < 0 := by
  rw [host_code_396]
  exact hostTotal8S8_neg_of_evalHostFast4 251858130 (by decide)

theorem host_code_397 : canonHost8 ⟨397, by decide⟩ = 251858330 := by decide
theorem host_neg_397 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨397, by decide⟩)) < 0 := by
  rw [host_code_397]
  exact hostTotal8S8_neg_of_evalHostFast4 251858330 (by decide)

theorem host_code_398 : canonHost8 ⟨398, by decide⟩ = 251887616 := by decide
theorem host_neg_398 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨398, by decide⟩)) < 0 := by
  rw [host_code_398]
  exact hostTotal8S8_neg_of_evalHostFast4 251887616 (by decide)

theorem host_code_399 : canonHost8 ⟨399, by decide⟩ = 251888640 := by decide
theorem host_neg_399 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨399, by decide⟩)) < 0 := by
  rw [host_code_399]
  exact hostTotal8S8_neg_of_evalHostFast4 251888640 (by decide)

theorem shard_39_neg (idx : Fin 410) (hlo : 390 ≤ idx.val) (hhi : idx.val < 400) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 390 ∨ v = 391 ∨ v = 392 ∨ v = 393 ∨ v = 394 ∨ v = 395 ∨ v = 396 ∨ v = 397 ∨ v = 398 ∨ v = 399 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_390
  · exact host_neg_391
  · exact host_neg_392
  · exact host_neg_393
  · exact host_neg_394
  · exact host_neg_395
  · exact host_neg_396
  · exact host_neg_397
  · exact host_neg_398
  · exact host_neg_399

end Erdos128
