module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_190 : canonHost8 ⟨190, by decide⟩ = 58818560 := by decide
theorem host_neg_190 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨190, by decide⟩)) < 0 := by
  rw [host_code_190]
  exact hostTotal8S8_neg_of_evalHostFast4 58818560 (by decide)

theorem host_code_191 : canonHost8 ⟨191, by decide⟩ = 58819584 := by decide
theorem host_neg_191 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨191, by decide⟩)) < 0 := by
  rw [host_code_191]
  exact hostTotal8S8_neg_of_evalHostFast4 58819584 (by decide)

theorem host_code_192 : canonHost8 ⟨192, by decide⟩ = 58820672 := by decide
theorem host_neg_192 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨192, by decide⟩)) < 0 := by
  rw [host_code_192]
  exact hostTotal8S8_neg_of_evalHostFast4 58820672 (by decide)

theorem host_code_193 : canonHost8 ⟨193, by decide⟩ = 58821632 := by decide
theorem host_neg_193 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨193, by decide⟩)) < 0 := by
  rw [host_code_193]
  exact hostTotal8S8_neg_of_evalHostFast4 58821632 (by decide)

theorem host_code_194 : canonHost8 ⟨194, by decide⟩ = 58821768 := by decide
theorem host_neg_194 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨194, by decide⟩)) < 0 := by
  rw [host_code_194]
  exact hostTotal8S8_neg_of_evalHostFast4 58821768 (by decide)

theorem host_code_195 : canonHost8 ⟨195, by decide⟩ = 58821824 := by decide
theorem host_neg_195 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨195, by decide⟩)) < 0 := by
  rw [host_code_195]
  exact hostTotal8S8_neg_of_evalHostFast4 58821824 (by decide)

theorem host_code_196 : canonHost8 ⟨196, by decide⟩ = 58852574 := by decide
theorem host_neg_196 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨196, by decide⟩)) < 0 := by
  rw [host_code_196]
  exact hostTotal8S8_neg_of_evalHostFast4 58852574 (by decide)

theorem host_code_197 : canonHost8 ⟨197, by decide⟩ = 58854536 := by decide
theorem host_neg_197 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨197, by decide⟩)) < 0 := by
  rw [host_code_197]
  exact hostTotal8S8_neg_of_evalHostFast4 58854536 (by decide)

theorem host_code_198 : canonHost8 ⟨198, by decide⟩ = 58854610 := by decide
theorem host_neg_198 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨198, by decide⟩)) < 0 := by
  rw [host_code_198]
  exact hostTotal8S8_neg_of_evalHostFast4 58854610 (by decide)

theorem host_code_199 : canonHost8 ⟨199, by decide⟩ = 58887304 := by decide
theorem host_neg_199 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨199, by decide⟩)) < 0 := by
  rw [host_code_199]
  exact hostTotal8S8_neg_of_evalHostFast4 58887304 (by decide)

theorem shard_19_neg (idx : Fin 410) (hlo : 190 ≤ idx.val) (hhi : idx.val < 200) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 190 ∨ v = 191 ∨ v = 192 ∨ v = 193 ∨ v = 194 ∨ v = 195 ∨ v = 196 ∨ v = 197 ∨ v = 198 ∨ v = 199 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_190
  · exact host_neg_191
  · exact host_neg_192
  · exact host_neg_193
  · exact host_neg_194
  · exact host_neg_195
  · exact host_neg_196
  · exact host_neg_197
  · exact host_neg_198
  · exact host_neg_199

end Erdos128
