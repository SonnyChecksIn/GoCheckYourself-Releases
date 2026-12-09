module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_340 : canonHost8 ⟨340, by decide⟩ = 167872576 := by decide
theorem host_neg_340 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨340, by decide⟩)) < 0 := by
  rw [host_code_340]
  exact hostTotal8S8_neg_of_evalHostFast4 167872576 (by decide)

theorem host_code_341 : canonHost8 ⟨341, by decide⟩ = 167906514 := by decide
theorem host_neg_341 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨341, by decide⟩)) < 0 := by
  rw [host_code_341]
  exact hostTotal8S8_neg_of_evalHostFast4 167906514 (by decide)

theorem host_code_342 : canonHost8 ⟨342, by decide⟩ = 167906714 := by decide
theorem host_neg_342 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨342, by decide⟩)) < 0 := by
  rw [host_code_342]
  exact hostTotal8S8_neg_of_evalHostFast4 167906714 (by decide)

theorem host_code_343 : canonHost8 ⟨343, by decide⟩ = 167939208 := by decide
theorem host_neg_343 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨343, by decide⟩)) < 0 := by
  rw [host_code_343]
  exact hostTotal8S8_neg_of_evalHostFast4 167939208 (by decide)

theorem host_code_344 : canonHost8 ⟨344, by decide⟩ = 167972050 := by decide
theorem host_neg_344 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨344, by decide⟩)) < 0 := by
  rw [host_code_344]
  exact hostTotal8S8_neg_of_evalHostFast4 167972050 (by decide)

theorem host_code_345 : canonHost8 ⟨345, by decide⟩ = 170003866 := by decide
theorem host_neg_345 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨345, by decide⟩)) < 0 := by
  rw [host_code_345]
  exact hostTotal8S8_neg_of_evalHostFast4 170003866 (by decide)

theorem host_code_346 : canonHost8 ⟨346, by decide⟩ = 172362816 := by decide
theorem host_neg_346 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨346, by decide⟩)) < 0 := by
  rw [host_code_346]
  exact hostTotal8S8_neg_of_evalHostFast4 172362816 (by decide)

theorem host_code_347 : canonHost8 ⟨347, by decide⟩ = 176261184 := by decide
theorem host_neg_347 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨347, by decide⟩)) < 0 := by
  rw [host_code_347]
  exact hostTotal8S8_neg_of_evalHostFast4 176261184 (by decide)

theorem host_code_348 : canonHost8 ⟨348, by decide⟩ = 184586456 := by decide
theorem host_neg_348 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨348, by decide⟩)) < 0 := by
  rw [host_code_348]
  exact hostTotal8S8_neg_of_evalHostFast4 184586456 (by decide)

theorem host_code_349 : canonHost8 ⟨349, by decide⟩ = 184683730 := by decide
theorem host_neg_349 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨349, by decide⟩)) < 0 := by
  rw [host_code_349]
  exact hostTotal8S8_neg_of_evalHostFast4 184683730 (by decide)

theorem shard_34_neg (idx : Fin 410) (hlo : 340 ≤ idx.val) (hhi : idx.val < 350) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 340 ∨ v = 341 ∨ v = 342 ∨ v = 343 ∨ v = 344 ∨ v = 345 ∨ v = 346 ∨ v = 347 ∨ v = 348 ∨ v = 349 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_340
  · exact host_neg_341
  · exact host_neg_342
  · exact host_neg_343
  · exact host_neg_344
  · exact host_neg_345
  · exact host_neg_346
  · exact host_neg_347
  · exact host_neg_348
  · exact host_neg_349

end Erdos128
