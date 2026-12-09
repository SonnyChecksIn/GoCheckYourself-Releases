module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_350 : canonHost8 ⟨350, by decide⟩ = 184683930 := by decide
theorem host_neg_350 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨350, by decide⟩)) < 0 := by
  rw [host_code_350]
  exact hostTotal8S8_neg_of_evalHostFast4 184683930 (by decide)

theorem host_code_351 : canonHost8 ⟨351, by decide⟩ = 184716424 := by decide
theorem host_neg_351 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨351, by decide⟩)) < 0 := by
  rw [host_code_351]
  exact hostTotal8S8_neg_of_evalHostFast4 184716424 (by decide)

theorem host_code_352 : canonHost8 ⟨352, by decide⟩ = 184747008 := by decide
theorem host_neg_352 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨352, by decide⟩)) < 0 := by
  rw [host_code_352]
  exact hostTotal8S8_neg_of_evalHostFast4 184747008 (by decide)

theorem host_code_353 : canonHost8 ⟨353, by decide⟩ = 184781824 := by decide
theorem host_neg_353 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨353, by decide⟩)) < 0 := by
  rw [host_code_353]
  exact hostTotal8S8_neg_of_evalHostFast4 184781824 (by decide)

theorem host_code_354 : canonHost8 ⟨354, by decide⟩ = 184781960 := by decide
theorem host_neg_354 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨354, by decide⟩)) < 0 := by
  rw [host_code_354]
  exact hostTotal8S8_neg_of_evalHostFast4 184781960 (by decide)

theorem host_code_355 : canonHost8 ⟨355, by decide⟩ = 186844160 := by decide
theorem host_neg_355 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨355, by decide⟩)) < 0 := by
  rw [host_code_355]
  exact hostTotal8S8_neg_of_evalHostFast4 186844160 (by decide)

theorem host_code_356 : canonHost8 ⟨356, by decide⟩ = 192939230 := by decide
theorem host_neg_356 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨356, by decide⟩)) < 0 := by
  rw [host_code_356]
  exact hostTotal8S8_neg_of_evalHostFast4 192939230 (by decide)

theorem host_code_357 : canonHost8 ⟨357, by decide⟩ = 192974034 := by decide
theorem host_neg_357 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨357, by decide⟩)) < 0 := by
  rw [host_code_357]
  exact hostTotal8S8_neg_of_evalHostFast4 192974034 (by decide)

theorem host_code_358 : canonHost8 ⟨358, by decide⟩ = 192975064 := by decide
theorem host_neg_358 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨358, by decide⟩)) < 0 := by
  rw [host_code_358]
  exact hostTotal8S8_neg_of_evalHostFast4 192975064 (by decide)

theorem host_code_359 : canonHost8 ⟨359, by decide⟩ = 193036288 := by decide
theorem host_neg_359 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨359, by decide⟩)) < 0 := by
  rw [host_code_359]
  exact hostTotal8S8_neg_of_evalHostFast4 193036288 (by decide)

theorem shard_35_neg (idx : Fin 410) (hlo : 350 ≤ idx.val) (hhi : idx.val < 360) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 350 ∨ v = 351 ∨ v = 352 ∨ v = 353 ∨ v = 354 ∨ v = 355 ∨ v = 356 ∨ v = 357 ∨ v = 358 ∨ v = 359 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_350
  · exact host_neg_351
  · exact host_neg_352
  · exact host_neg_353
  · exact host_neg_354
  · exact host_neg_355
  · exact host_neg_356
  · exact host_neg_357
  · exact host_neg_358
  · exact host_neg_359

end Erdos128
