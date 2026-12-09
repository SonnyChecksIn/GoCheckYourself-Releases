module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_360 : canonHost8 ⟨360, by decide⟩ = 193037534 := by decide
theorem host_neg_360 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨360, by decide⟩)) < 0 := by
  rw [host_code_360]
  exact hostTotal8S8_neg_of_evalHostFast4 193037534 (by decide)

theorem host_code_361 : canonHost8 ⟨361, by decide⟩ = 193038400 := by decide
theorem host_neg_361 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨361, by decide⟩)) < 0 := by
  rw [host_code_361]
  exact hostTotal8S8_neg_of_evalHostFast4 193038400 (by decide)

theorem host_code_362 : canonHost8 ⟨362, by decide⟩ = 201327838 := by decide
theorem host_neg_362 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨362, by decide⟩)) < 0 := by
  rw [host_code_362]
  exact hostTotal8S8_neg_of_evalHostFast4 201327838 (by decide)

theorem host_code_363 : canonHost8 ⟨363, by decide⟩ = 201360606 := by decide
theorem host_neg_363 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨363, by decide⟩)) < 0 := by
  rw [host_code_363]
  exact hostTotal8S8_neg_of_evalHostFast4 201360606 (by decide)

theorem host_code_364 : canonHost8 ⟨364, by decide⟩ = 201393374 := by decide
theorem host_neg_364 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨364, by decide⟩)) < 0 := by
  rw [host_code_364]
  exact hostTotal8S8_neg_of_evalHostFast4 201393374 (by decide)

theorem host_code_365 : canonHost8 ⟨365, by decide⟩ = 201428104 := by decide
theorem host_neg_365 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨365, by decide⟩)) < 0 := by
  rw [host_code_365]
  exact hostTotal8S8_neg_of_evalHostFast4 201428104 (by decide)

theorem host_code_366 : canonHost8 ⟨366, by decide⟩ = 201458910 := by decide
theorem host_neg_366 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨366, by decide⟩)) < 0 := by
  rw [host_code_366]
  exact hostTotal8S8_neg_of_evalHostFast4 201458910 (by decide)

theorem host_code_367 : canonHost8 ⟨367, by decide⟩ = 201494744 := by decide
theorem host_neg_367 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨367, by decide⟩)) < 0 := by
  rw [host_code_367]
  exact hostTotal8S8_neg_of_evalHostFast4 201494744 (by decide)

theorem host_code_368 : canonHost8 ⟨368, by decide⟩ = 201592218 := by decide
theorem host_neg_368 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨368, by decide⟩)) < 0 := by
  rw [host_code_368]
  exact hostTotal8S8_neg_of_evalHostFast4 201592218 (by decide)

theorem host_code_369 : canonHost8 ⟨369, by decide⟩ = 205522142 := by decide
theorem host_neg_369 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨369, by decide⟩)) < 0 := by
  rw [host_code_369]
  exact hostTotal8S8_neg_of_evalHostFast4 205522142 (by decide)

theorem shard_36_neg (idx : Fin 410) (hlo : 360 ≤ idx.val) (hhi : idx.val < 370) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 360 ∨ v = 361 ∨ v = 362 ∨ v = 363 ∨ v = 364 ∨ v = 365 ∨ v = 366 ∨ v = 367 ∨ v = 368 ∨ v = 369 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_360
  · exact host_neg_361
  · exact host_neg_362
  · exact host_neg_363
  · exact host_neg_364
  · exact host_neg_365
  · exact host_neg_366
  · exact host_neg_367
  · exact host_neg_368
  · exact host_neg_369

end Erdos128
