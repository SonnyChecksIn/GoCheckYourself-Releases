module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_380 : canonHost8 ⟨380, by decide⟩ = 218271960 := by decide
theorem host_neg_380 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨380, by decide⟩)) < 0 := by
  rw [host_code_380]
  exact hostTotal8S8_neg_of_evalHostFast4 218271960 (by decide)

theorem host_code_381 : canonHost8 ⟨381, by decide⟩ = 226493662 := by decide
theorem host_neg_381 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨381, by decide⟩)) < 0 := by
  rw [host_code_381]
  exact hostTotal8S8_neg_of_evalHostFast4 226493662 (by decide)

theorem host_code_382 : canonHost8 ⟨382, by decide⟩ = 226495898 := by decide
theorem host_neg_382 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨382, by decide⟩)) < 0 := by
  rw [host_code_382]
  exact hostTotal8S8_neg_of_evalHostFast4 226495898 (by decide)

theorem host_code_383 : canonHost8 ⟨383, by decide⟩ = 226526430 := by decide
theorem host_neg_383 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨383, by decide⟩)) < 0 := by
  rw [host_code_383]
  exact hostTotal8S8_neg_of_evalHostFast4 226526430 (by decide)

theorem host_code_384 : canonHost8 ⟨384, by decide⟩ = 226559198 := by decide
theorem host_neg_384 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨384, by decide⟩)) < 0 := by
  rw [host_code_384]
  exact hostTotal8S8_neg_of_evalHostFast4 226559198 (by decide)

theorem host_code_385 : canonHost8 ⟨385, by decide⟩ = 234981440 := by decide
theorem host_neg_385 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨385, by decide⟩)) < 0 := by
  rw [host_code_385]
  exact hostTotal8S8_neg_of_evalHostFast4 234981440 (by decide)

theorem host_code_386 : canonHost8 ⟨386, by decide⟩ = 234982592 := by decide
theorem host_neg_386 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨386, by decide⟩)) < 0 := by
  rw [host_code_386]
  exact hostTotal8S8_neg_of_evalHostFast4 234982592 (by decide)

theorem host_code_387 : canonHost8 ⟨387, by decide⟩ = 235048072 := by decide
theorem host_neg_387 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨387, by decide⟩)) < 0 := by
  rw [host_code_387]
  exact hostTotal8S8_neg_of_evalHostFast4 235048072 (by decide)

theorem host_code_388 : canonHost8 ⟨388, by decide⟩ = 235277722 := by decide
theorem host_neg_388 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨388, by decide⟩)) < 0 := by
  rw [host_code_388]
  exact hostTotal8S8_neg_of_evalHostFast4 235277722 (by decide)

theorem host_code_389 : canonHost8 ⟨389, by decide⟩ = 243305682 := by decide
theorem host_neg_389 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨389, by decide⟩)) < 0 := by
  rw [host_code_389]
  exact hostTotal8S8_neg_of_evalHostFast4 243305682 (by decide)

theorem shard_38_neg (idx : Fin 410) (hlo : 380 ≤ idx.val) (hhi : idx.val < 390) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 380 ∨ v = 381 ∨ v = 382 ∨ v = 383 ∨ v = 384 ∨ v = 385 ∨ v = 386 ∨ v = 387 ∨ v = 388 ∨ v = 389 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_380
  · exact host_neg_381
  · exact host_neg_382
  · exact host_neg_383
  · exact host_neg_384
  · exact host_neg_385
  · exact host_neg_386
  · exact host_neg_387
  · exact host_neg_388
  · exact host_neg_389

end Erdos128
