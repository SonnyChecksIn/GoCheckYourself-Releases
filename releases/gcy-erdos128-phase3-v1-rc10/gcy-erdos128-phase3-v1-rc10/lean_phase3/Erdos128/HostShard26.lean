module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_260 : canonHost8 ⟨260, by decide⟩ = 101059806 := by decide
theorem host_neg_260 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨260, by decide⟩)) < 0 := by
  rw [host_code_260]
  exact hostTotal8S8_neg_of_evalHostFast4 101059806 (by decide)

theorem host_code_261 : canonHost8 ⟨261, by decide⟩ = 109152320 := by decide
theorem host_neg_261 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨261, by decide⟩)) < 0 := by
  rw [host_code_261]
  exact hostTotal8S8_neg_of_evalHostFast4 109152320 (by decide)

theorem host_code_262 : canonHost8 ⟨262, by decide⟩ = 109186258 := by decide
theorem host_neg_262 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨262, by decide⟩)) < 0 := by
  rw [host_code_262]
  exact hostTotal8S8_neg_of_evalHostFast4 109186258 (by decide)

theorem host_code_263 : canonHost8 ⟨263, by decide⟩ = 109218952 := by decide
theorem host_neg_263 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨263, by decide⟩)) < 0 := by
  rw [host_code_263]
  exact hostTotal8S8_neg_of_evalHostFast4 109218952 (by decide)

theorem host_code_264 : canonHost8 ⟨264, by decide⟩ = 109283392 := by decide
theorem host_neg_264 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨264, by decide⟩)) < 0 := by
  rw [host_code_264]
  exact hostTotal8S8_neg_of_evalHostFast4 109283392 (by decide)

theorem host_code_265 : canonHost8 ⟨265, by decide⟩ = 109446366 := by decide
theorem host_neg_265 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨265, by decide⟩)) < 0 := by
  rw [host_code_265]
  exact hostTotal8S8_neg_of_evalHostFast4 109446366 (by decide)

theorem host_code_266 : canonHost8 ⟨266, by decide⟩ = 109448402 := by decide
theorem host_neg_266 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨266, by decide⟩)) < 0 := by
  rw [host_code_266]
  exact hostTotal8S8_neg_of_evalHostFast4 109448402 (by decide)

theorem host_code_267 : canonHost8 ⟨267, by decide⟩ = 109448414 := by decide
theorem host_neg_267 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨267, by decide⟩)) < 0 := by
  rw [host_code_267]
  exact hostTotal8S8_neg_of_evalHostFast4 109448414 (by decide)

theorem host_code_268 : canonHost8 ⟨268, by decide⟩ = 117476562 := by decide
theorem host_neg_268 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨268, by decide⟩)) < 0 := by
  rw [host_code_268]
  exact hostTotal8S8_neg_of_evalHostFast4 117476562 (by decide)

theorem host_code_269 : canonHost8 ⟨269, by decide⟩ = 117542024 := by decide
theorem host_neg_269 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨269, by decide⟩)) < 0 := by
  rw [host_code_269]
  exact hostTotal8S8_neg_of_evalHostFast4 117542024 (by decide)

theorem shard_26_neg (idx : Fin 410) (hlo : 260 ≤ idx.val) (hhi : idx.val < 270) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 260 ∨ v = 261 ∨ v = 262 ∨ v = 263 ∨ v = 264 ∨ v = 265 ∨ v = 266 ∨ v = 267 ∨ v = 268 ∨ v = 269 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_260
  · exact host_neg_261
  · exact host_neg_262
  · exact host_neg_263
  · exact host_neg_264
  · exact host_neg_265
  · exact host_neg_266
  · exact host_neg_267
  · exact host_neg_268
  · exact host_neg_269

end Erdos128
