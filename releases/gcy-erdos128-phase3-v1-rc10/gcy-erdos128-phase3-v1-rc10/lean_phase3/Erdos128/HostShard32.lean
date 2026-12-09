module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_320 : canonHost8 ⟨320, by decide⟩ = 142609818 := by decide
theorem host_neg_320 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨320, by decide⟩)) < 0 := by
  rw [host_code_320]
  exact hostTotal8S8_neg_of_evalHostFast4 142609818 (by decide)

theorem host_code_321 : canonHost8 ⟨321, by decide⟩ = 142642386 := by decide
theorem host_neg_321 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨321, by decide⟩)) < 0 := by
  rw [host_code_321]
  exact hostTotal8S8_neg_of_evalHostFast4 142642386 (by decide)

theorem host_code_322 : canonHost8 ⟨322, by decide⟩ = 142643416 := by decide
theorem host_neg_322 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨322, by decide⟩)) < 0 := by
  rw [host_code_322]
  exact hostTotal8S8_neg_of_evalHostFast4 142643416 (by decide)

theorem host_code_323 : canonHost8 ⟨323, by decide⟩ = 142706752 := by decide
theorem host_neg_323 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨323, by decide⟩)) < 0 := by
  rw [host_code_323]
  exact hostTotal8S8_neg_of_evalHostFast4 142706752 (by decide)

theorem host_code_324 : canonHost8 ⟨324, by decide⟩ = 146804122 := by decide
theorem host_neg_324 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨324, by decide⟩)) < 0 := by
  rw [host_code_324]
  exact hostTotal8S8_neg_of_evalHostFast4 146804122 (by decide)

theorem host_code_325 : canonHost8 ⟨325, by decide⟩ = 146836690 := by decide
theorem host_neg_325 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨325, by decide⟩)) < 0 := by
  rw [host_code_325]
  exact hostTotal8S8_neg_of_evalHostFast4 146836690 (by decide)

theorem host_code_326 : canonHost8 ⟨326, by decide⟩ = 150998426 := by decide
theorem host_neg_326 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨326, by decide⟩)) < 0 := by
  rw [host_code_326]
  exact hostTotal8S8_neg_of_evalHostFast4 150998426 (by decide)

theorem host_code_327 : canonHost8 ⟨327, by decide⟩ = 151032024 := by decide
theorem host_neg_327 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨327, by decide⟩)) < 0 := by
  rw [host_code_327]
  exact hostTotal8S8_neg_of_evalHostFast4 151032024 (by decide)

theorem host_code_328 : canonHost8 ⟨328, by decide⟩ = 151127262 := by decide
theorem host_neg_328 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨328, by decide⟩)) < 0 := by
  rw [host_code_328]
  exact hostTotal8S8_neg_of_evalHostFast4 151127262 (by decide)

theorem host_code_329 : canonHost8 ⟨329, by decide⟩ = 151129298 := by decide
theorem host_neg_329 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨329, by decide⟩)) < 0 := by
  rw [host_code_329]
  exact hostTotal8S8_neg_of_evalHostFast4 151129298 (by decide)

theorem shard_32_neg (idx : Fin 410) (hlo : 320 ≤ idx.val) (hhi : idx.val < 330) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 320 ∨ v = 321 ∨ v = 322 ∨ v = 323 ∨ v = 324 ∨ v = 325 ∨ v = 326 ∨ v = 327 ∨ v = 328 ∨ v = 329 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_320
  · exact host_neg_321
  · exact host_neg_322
  · exact host_neg_323
  · exact host_neg_324
  · exact host_neg_325
  · exact host_neg_326
  · exact host_neg_327
  · exact host_neg_328
  · exact host_neg_329

end Erdos128
