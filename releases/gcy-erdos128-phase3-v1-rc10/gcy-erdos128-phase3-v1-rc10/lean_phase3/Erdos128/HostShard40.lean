module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_400 : canonHost8 ⟨400, by decide⟩ = 251889728 := by decide
theorem host_neg_400 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨400, by decide⟩)) < 0 := by
  rw [host_code_400]
  exact hostTotal8S8_neg_of_evalHostFast4 251889728 (by decide)

theorem host_code_401 : canonHost8 ⟨401, by decide⟩ = 251890904 := by decide
theorem host_neg_401 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨401, by decide⟩)) < 0 := by
  rw [host_code_401]
  exact hostTotal8S8_neg_of_evalHostFast4 251890904 (by decide)

theorem host_code_402 : canonHost8 ⟨402, by decide⟩ = 260048094 := by decide
theorem host_neg_402 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨402, by decide⟩)) < 0 := by
  rw [host_code_402]
  exact hostTotal8S8_neg_of_evalHostFast4 260048094 (by decide)

theorem host_code_403 : canonHost8 ⟨403, by decide⟩ = 260080862 := by decide
theorem host_neg_403 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨403, by decide⟩)) < 0 := by
  rw [host_code_403]
  exact hostTotal8S8_neg_of_evalHostFast4 260080862 (by decide)

theorem host_code_404 : canonHost8 ⟨404, by decide⟩ = 260113630 := by decide
theorem host_neg_404 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨404, by decide⟩)) < 0 := by
  rw [host_code_404]
  exact hostTotal8S8_neg_of_evalHostFast4 260113630 (by decide)

theorem host_code_405 : canonHost8 ⟨405, by decide⟩ = 260145152 := by decide
theorem host_neg_405 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨405, by decide⟩)) < 0 := by
  rw [host_code_405]
  exact hostTotal8S8_neg_of_evalHostFast4 260145152 (by decide)

theorem host_code_406 : canonHost8 ⟨406, by decide⟩ = 260146398 := by decide
theorem host_neg_406 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨406, by decide⟩)) < 0 := by
  rw [host_code_406]
  exact hostTotal8S8_neg_of_evalHostFast4 260146398 (by decide)

theorem host_code_407 : canonHost8 ⟨407, by decide⟩ = 260147264 := by decide
theorem host_neg_407 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨407, by decide⟩)) < 0 := by
  rw [host_code_407]
  exact hostTotal8S8_neg_of_evalHostFast4 260147264 (by decide)

theorem host_code_408 : canonHost8 ⟨408, by decide⟩ = 260148446 := by decide
theorem host_neg_408 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨408, by decide⟩)) < 0 := by
  rw [host_code_408]
  exact hostTotal8S8_neg_of_evalHostFast4 260148446 (by decide)

theorem host_code_409 : canonHost8 ⟨409, by decide⟩ = 266338304 := by decide
theorem host_neg_409 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨409, by decide⟩)) < 0 := by
  rw [host_code_409]
  exact hostTotal8S8_neg_of_evalHostFast4 266338304 (by decide)

theorem shard_40_neg (idx : Fin 410) (hlo : 400 ≤ idx.val) (hhi : idx.val < 410) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 400 ∨ v = 401 ∨ v = 402 ∨ v = 403 ∨ v = 404 ∨ v = 405 ∨ v = 406 ∨ v = 407 ∨ v = 408 ∨ v = 409 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_400
  · exact host_neg_401
  · exact host_neg_402
  · exact host_neg_403
  · exact host_neg_404
  · exact host_neg_405
  · exact host_neg_406
  · exact host_neg_407
  · exact host_neg_408
  · exact host_neg_409

end Erdos128
