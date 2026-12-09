module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_330 : canonHost8 ⟨330, by decide⟩ = 151129498 := by decide
theorem host_neg_330 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨330, by decide⟩)) < 0 := by
  rw [host_code_330]
  exact hostTotal8S8_neg_of_evalHostFast4 151129498 (by decide)

theorem host_code_331 : canonHost8 ⟨331, by decide⟩ = 153226450 := by decide
theorem host_neg_331 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨331, by decide⟩)) < 0 := by
  rw [host_code_331]
  exact hostTotal8S8_neg_of_evalHostFast4 153226450 (by decide)

theorem host_code_332 : canonHost8 ⟨332, by decide⟩ = 153291840 := by decide
theorem host_neg_332 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨332, by decide⟩)) < 0 := by
  rw [host_code_332]
  exact hostTotal8S8_neg_of_evalHostFast4 153291840 (by decide)

theorem host_code_333 : canonHost8 ⟨333, by decide⟩ = 153291986 := by decide
theorem host_neg_333 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨333, by decide⟩)) < 0 := by
  rw [host_code_333]
  exact hostTotal8S8_neg_of_evalHostFast4 153291986 (by decide)

theorem host_code_334 : canonHost8 ⟨334, by decide⟩ = 159384798 := by decide
theorem host_neg_334 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨334, by decide⟩)) < 0 := by
  rw [host_code_334]
  exact hostTotal8S8_neg_of_evalHostFast4 159384798 (by decide)

theorem host_code_335 : canonHost8 ⟨335, by decide⟩ = 159387034 := by decide
theorem host_neg_335 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨335, by decide⟩)) < 0 := by
  rw [host_code_335]
  exact hostTotal8S8_neg_of_evalHostFast4 159387034 (by decide)

theorem host_code_336 : canonHost8 ⟨336, by decide⟩ = 159419602 := by decide
theorem host_neg_336 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨336, by decide⟩)) < 0 := by
  rw [host_code_336]
  exact hostTotal8S8_neg_of_evalHostFast4 159419602 (by decide)

theorem host_code_337 : canonHost8 ⟨337, by decide⟩ = 159420632 := by decide
theorem host_neg_337 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨337, by decide⟩)) < 0 := by
  rw [host_code_337]
  exact hostTotal8S8_neg_of_evalHostFast4 159420632 (by decide)

theorem host_code_338 : canonHost8 ⟨338, by decide⟩ = 159481856 := by decide
theorem host_neg_338 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨338, by decide⟩)) < 0 := by
  rw [host_code_338]
  exact hostTotal8S8_neg_of_evalHostFast4 159481856 (by decide)

theorem host_code_339 : canonHost8 ⟨339, by decide⟩ = 159483968 := by decide
theorem host_neg_339 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨339, by decide⟩)) < 0 := by
  rw [host_code_339]
  exact hostTotal8S8_neg_of_evalHostFast4 159483968 (by decide)

theorem shard_33_neg (idx : Fin 410) (hlo : 330 ≤ idx.val) (hhi : idx.val < 340) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 330 ∨ v = 331 ∨ v = 332 ∨ v = 333 ∨ v = 334 ∨ v = 335 ∨ v = 336 ∨ v = 337 ∨ v = 338 ∨ v = 339 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_330
  · exact host_neg_331
  · exact host_neg_332
  · exact host_neg_333
  · exact host_neg_334
  · exact host_neg_335
  · exact host_neg_336
  · exact host_neg_337
  · exact host_neg_338
  · exact host_neg_339

end Erdos128
