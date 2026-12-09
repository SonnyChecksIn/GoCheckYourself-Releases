module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_310 : canonHost8 ⟨310, by decide⟩ = 136316126 := by decide
theorem host_neg_310 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨310, by decide⟩)) < 0 := by
  rw [host_code_310]
  exact hostTotal8S8_neg_of_evalHostFast4 136316126 (by decide)

theorem host_code_311 : canonHost8 ⟨311, by decide⟩ = 136318362 := by decide
theorem host_neg_311 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨311, by decide⟩)) < 0 := by
  rw [host_code_311]
  exact hostTotal8S8_neg_of_evalHostFast4 136318362 (by decide)

theorem host_code_312 : canonHost8 ⟨312, by decide⟩ = 136514624 := by decide
theorem host_neg_312 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨312, by decide⟩)) < 0 := by
  rw [host_code_312]
  exact hostTotal8S8_neg_of_evalHostFast4 136514624 (by decide)

theorem host_code_313 : canonHost8 ⟨313, by decide⟩ = 138413278 := by decide
theorem host_neg_313 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨313, by decide⟩)) < 0 := by
  rw [host_code_313]
  exact hostTotal8S8_neg_of_evalHostFast4 138413278 (by decide)

theorem host_code_314 : canonHost8 ⟨314, by decide⟩ = 138546586 := by decide
theorem host_neg_314 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨314, by decide⟩)) < 0 := by
  rw [host_code_314]
  exact hostTotal8S8_neg_of_evalHostFast4 138546586 (by decide)

theorem host_code_315 : canonHost8 ⟨315, by decide⟩ = 138579080 := by decide
theorem host_neg_315 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨315, by decide⟩)) < 0 := by
  rw [host_code_315]
  exact hostTotal8S8_neg_of_evalHostFast4 138579080 (by decide)

theorem host_code_316 : canonHost8 ⟨316, by decide⟩ = 140510430 := by decide
theorem host_neg_316 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨316, by decide⟩)) < 0 := by
  rw [host_code_316]
  exact hostTotal8S8_neg_of_evalHostFast4 140510430 (by decide)

theorem host_code_317 : canonHost8 ⟨317, by decide⟩ = 140512666 := by decide
theorem host_neg_317 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨317, by decide⟩)) < 0 := by
  rw [host_code_317]
  exact hostTotal8S8_neg_of_evalHostFast4 140512666 (by decide)

theorem host_code_318 : canonHost8 ⟨318, by decide⟩ = 140774810 := by decide
theorem host_neg_318 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨318, by decide⟩)) < 0 := by
  rw [host_code_318]
  exact hostTotal8S8_neg_of_evalHostFast4 140774810 (by decide)

theorem host_code_319 : canonHost8 ⟨319, by decide⟩ = 142607582 := by decide
theorem host_neg_319 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨319, by decide⟩)) < 0 := by
  rw [host_code_319]
  exact hostTotal8S8_neg_of_evalHostFast4 142607582 (by decide)

theorem shard_31_neg (idx : Fin 410) (hlo : 310 ≤ idx.val) (hhi : idx.val < 320) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 310 ∨ v = 311 ∨ v = 312 ∨ v = 313 ∨ v = 314 ∨ v = 315 ∨ v = 316 ∨ v = 317 ∨ v = 318 ∨ v = 319 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_310
  · exact host_neg_311
  · exact host_neg_312
  · exact host_neg_313
  · exact host_neg_314
  · exact host_neg_315
  · exact host_neg_316
  · exact host_neg_317
  · exact host_neg_318
  · exact host_neg_319

end Erdos128
