module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_210 : canonHost8 ⟨210, by decide⟩ = 63014976 := by decide
theorem host_neg_210 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨210, by decide⟩)) < 0 := by
  rw [host_code_210]
  exact hostTotal8S8_neg_of_evalHostFast4 63014976 (by decide)

theorem host_code_211 : canonHost8 ⟨211, by decide⟩ = 63080512 := by decide
theorem host_neg_211 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨211, by decide⟩)) < 0 := by
  rw [host_code_211]
  exact hostTotal8S8_neg_of_evalHostFast4 63080512 (by decide)

theorem host_code_212 : canonHost8 ⟨212, by decide⟩ = 65011712 := by decide
theorem host_neg_212 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨212, by decide⟩)) < 0 := by
  rw [host_code_212]
  exact hostTotal8S8_neg_of_evalHostFast4 65011712 (by decide)

theorem host_code_213 : canonHost8 ⟨213, by decide⟩ = 65044480 := by decide
theorem host_neg_213 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨213, by decide⟩)) < 0 := by
  rw [host_code_213]
  exact hostTotal8S8_neg_of_evalHostFast4 65044480 (by decide)

theorem host_code_214 : canonHost8 ⟨214, by decide⟩ = 65078272 := by decide
theorem host_neg_214 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨214, by decide⟩)) < 0 := by
  rw [host_code_214]
  exact hostTotal8S8_neg_of_evalHostFast4 65078272 (by decide)

theorem host_code_215 : canonHost8 ⟨215, by decide⟩ = 65110016 := by decide
theorem host_neg_215 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨215, by decide⟩)) < 0 := by
  rw [host_code_215]
  exact hostTotal8S8_neg_of_evalHostFast4 65110016 (by decide)

theorem host_code_216 : canonHost8 ⟨216, by decide⟩ = 65111040 := by decide
theorem host_neg_216 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨216, by decide⟩)) < 0 := by
  rw [host_code_216]
  exact hostTotal8S8_neg_of_evalHostFast4 65111040 (by decide)

theorem host_code_217 : canonHost8 ⟨217, by decide⟩ = 65113088 := by decide
theorem host_neg_217 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨217, by decide⟩)) < 0 := by
  rw [host_code_217]
  exact hostTotal8S8_neg_of_evalHostFast4 65113088 (by decide)

theorem host_code_218 : canonHost8 ⟨218, by decide⟩ = 65209344 := by decide
theorem host_neg_218 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨218, by decide⟩)) < 0 := by
  rw [host_code_218]
  exact hostTotal8S8_neg_of_evalHostFast4 65209344 (by decide)

theorem host_code_219 : canonHost8 ⟨219, by decide⟩ = 65408000 := by decide
theorem host_neg_219 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨219, by decide⟩)) < 0 := by
  rw [host_code_219]
  exact hostTotal8S8_neg_of_evalHostFast4 65408000 (by decide)

theorem shard_21_neg (idx : Fin 410) (hlo : 210 ≤ idx.val) (hhi : idx.val < 220) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 210 ∨ v = 211 ∨ v = 212 ∨ v = 213 ∨ v = 214 ∨ v = 215 ∨ v = 216 ∨ v = 217 ∨ v = 218 ∨ v = 219 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_210
  · exact host_neg_211
  · exact host_neg_212
  · exact host_neg_213
  · exact host_neg_214
  · exact host_neg_215
  · exact host_neg_216
  · exact host_neg_217
  · exact host_neg_218
  · exact host_neg_219

end Erdos128
