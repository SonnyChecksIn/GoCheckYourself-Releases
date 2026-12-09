module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_300 : canonHost8 ⟨300, by decide⟩ = 127798494 := by decide
theorem host_neg_300 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨300, by decide⟩)) < 0 := by
  rw [host_code_300]
  exact hostTotal8S8_neg_of_evalHostFast4 127798494 (by decide)

theorem host_code_301 : canonHost8 ⟨301, by decide⟩ = 128024576 := by decide
theorem host_neg_301 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨301, by decide⟩)) < 0 := by
  rw [host_code_301]
  exact hostTotal8S8_neg_of_evalHostFast4 128024576 (by decide)

theorem host_code_302 : canonHost8 ⟨302, by decide⟩ = 130056192 := by decide
theorem host_neg_302 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨302, by decide⟩)) < 0 := by
  rw [host_code_302]
  exact hostTotal8S8_neg_of_evalHostFast4 130056192 (by decide)

theorem host_code_303 : canonHost8 ⟨303, by decide⟩ = 130122752 := by decide
theorem host_neg_303 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨303, by decide⟩)) < 0 := by
  rw [host_code_303]
  exact hostTotal8S8_neg_of_evalHostFast4 130122752 (by decide)

theorem host_code_304 : canonHost8 ⟨304, by decide⟩ = 132120576 := by decide
theorem host_neg_304 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨304, by decide⟩)) < 0 := by
  rw [host_code_304]
  exact hostTotal8S8_neg_of_evalHostFast4 132120576 (by decide)

theorem host_code_305 : canonHost8 ⟨305, by decide⟩ = 132153344 := by decide
theorem host_neg_305 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨305, by decide⟩)) < 0 := by
  rw [host_code_305]
  exact hostTotal8S8_neg_of_evalHostFast4 132153344 (by decide)

theorem host_code_306 : canonHost8 ⟨306, by decide⟩ = 132218880 := by decide
theorem host_neg_306 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨306, by decide⟩)) < 0 := by
  rw [host_code_306]
  exact hostTotal8S8_neg_of_evalHostFast4 132218880 (by decide)

theorem host_code_307 : canonHost8 ⟨307, by decide⟩ = 134218974 := by decide
theorem host_neg_307 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨307, by decide⟩)) < 0 := by
  rw [host_code_307]
  exact hostTotal8S8_neg_of_evalHostFast4 134218974 (by decide)

theorem host_code_308 : canonHost8 ⟨308, by decide⟩ = 134221210 := by decide
theorem host_neg_308 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨308, by decide⟩)) < 0 := by
  rw [host_code_308]
  exact hostTotal8S8_neg_of_evalHostFast4 134221210 (by decide)

theorem host_code_309 : canonHost8 ⟨309, by decide⟩ = 134254808 := by decide
theorem host_neg_309 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨309, by decide⟩)) < 0 := by
  rw [host_code_309]
  exact hostTotal8S8_neg_of_evalHostFast4 134254808 (by decide)

theorem shard_30_neg (idx : Fin 410) (hlo : 300 ≤ idx.val) (hhi : idx.val < 310) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 300 ∨ v = 301 ∨ v = 302 ∨ v = 303 ∨ v = 304 ∨ v = 305 ∨ v = 306 ∨ v = 307 ∨ v = 308 ∨ v = 309 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_300
  · exact host_neg_301
  · exact host_neg_302
  · exact host_neg_303
  · exact host_neg_304
  · exact host_neg_305
  · exact host_neg_306
  · exact host_neg_307
  · exact host_neg_308
  · exact host_neg_309

end Erdos128
