module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_290 : canonHost8 ⟨290, by decide⟩ = 126061784 := by decide
theorem host_neg_290 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨290, by decide⟩)) < 0 := by
  rw [host_code_290]
  exact hostTotal8S8_neg_of_evalHostFast4 126061784 (by decide)

theorem host_code_291 : canonHost8 ⟨291, by decide⟩ = 126223582 := by decide
theorem host_neg_291 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨291, by decide⟩)) < 0 := by
  rw [host_code_291]
  exact hostTotal8S8_neg_of_evalHostFast4 126223582 (by decide)

theorem host_code_292 : canonHost8 ⟨292, by decide⟩ = 126225544 := by decide
theorem host_neg_292 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨292, by decide⟩)) < 0 := by
  rw [host_code_292]
  exact hostTotal8S8_neg_of_evalHostFast4 126225544 (by decide)

theorem host_code_293 : canonHost8 ⟨293, by decide⟩ = 126225618 := by decide
theorem host_neg_293 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨293, by decide⟩)) < 0 := by
  rw [host_code_293]
  exact hostTotal8S8_neg_of_evalHostFast4 126225618 (by decide)

theorem host_code_294 : canonHost8 ⟨294, by decide⟩ = 126225624 := by decide
theorem host_neg_294 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨294, by decide⟩)) < 0 := by
  rw [host_code_294]
  exact hostTotal8S8_neg_of_evalHostFast4 126225624 (by decide)

theorem host_code_295 : canonHost8 ⟨295, by decide⟩ = 126225630 := by decide
theorem host_neg_295 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨295, by decide⟩)) < 0 := by
  rw [host_code_295]
  exact hostTotal8S8_neg_of_evalHostFast4 126225630 (by decide)

theorem host_code_296 : canonHost8 ⟨296, by decide⟩ = 126749906 := by decide
theorem host_neg_296 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨296, by decide⟩)) < 0 := by
  rw [host_code_296]
  exact hostTotal8S8_neg_of_evalHostFast4 126749906 (by decide)

theorem host_code_297 : canonHost8 ⟨297, by decide⟩ = 127011976 := by decide
theorem host_neg_297 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨297, by decide⟩)) < 0 := by
  rw [host_code_297]
  exact hostTotal8S8_neg_of_evalHostFast4 127011976 (by decide)

theorem host_code_298 : canonHost8 ⟨298, by decide⟩ = 127272158 := by decide
theorem host_neg_298 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨298, by decide⟩)) < 0 := by
  rw [host_code_298]
  exact hostTotal8S8_neg_of_evalHostFast4 127272158 (by decide)

theorem host_code_299 : canonHost8 ⟨299, by decide⟩ = 127796446 := by decide
theorem host_neg_299 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨299, by decide⟩)) < 0 := by
  rw [host_code_299]
  exact hostTotal8S8_neg_of_evalHostFast4 127796446 (by decide)

theorem shard_29_neg (idx : Fin 410) (hlo : 290 ≤ idx.val) (hhi : idx.val < 300) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 290 ∨ v = 291 ∨ v = 292 ∨ v = 293 ∨ v = 294 ∨ v = 295 ∨ v = 296 ∨ v = 297 ∨ v = 298 ∨ v = 299 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_290
  · exact host_neg_291
  · exact host_neg_292
  · exact host_neg_293
  · exact host_neg_294
  · exact host_neg_295
  · exact host_neg_296
  · exact host_neg_297
  · exact host_neg_298
  · exact host_neg_299

end Erdos128
