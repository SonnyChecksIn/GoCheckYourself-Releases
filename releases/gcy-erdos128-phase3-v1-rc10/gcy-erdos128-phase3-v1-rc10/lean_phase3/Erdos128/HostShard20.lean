module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_200 : canonHost8 ⟨200, by decide⟩ = 58920146 := by decide
theorem host_neg_200 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨200, by decide⟩)) < 0 := by
  rw [host_code_200]
  exact hostTotal8S8_neg_of_evalHostFast4 58920146 (by decide)

theorem host_code_201 : canonHost8 ⟨201, by decide⟩ = 58952840 := by decide
theorem host_neg_201 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨201, by decide⟩)) < 0 := by
  rw [host_code_201]
  exact hostTotal8S8_neg_of_evalHostFast4 58952840 (by decide)

theorem host_code_202 : canonHost8 ⟨202, by decide⟩ = 59116754 := by decide
theorem host_neg_202 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨202, by decide⟩)) < 0 := by
  rw [host_code_202]
  exact hostTotal8S8_neg_of_evalHostFast4 59116754 (by decide)

theorem host_code_203 : canonHost8 ⟨203, by decide⟩ = 59378898 := by decide
theorem host_neg_203 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨203, by decide⟩)) < 0 := by
  rw [host_code_203]
  exact hostTotal8S8_neg_of_evalHostFast4 59378898 (by decide)

theorem host_code_204 : canonHost8 ⟨204, by decide⟩ = 60883968 := by decide
theorem host_neg_204 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨204, by decide⟩)) < 0 := by
  rw [host_code_204]
  exact hostTotal8S8_neg_of_evalHostFast4 60883968 (by decide)

theorem host_code_205 : canonHost8 ⟨205, by decide⟩ = 60915712 := by decide
theorem host_neg_205 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨205, by decide⟩)) < 0 := by
  rw [host_code_205]
  exact hostTotal8S8_neg_of_evalHostFast4 60915712 (by decide)

theorem host_code_206 : canonHost8 ⟨206, by decide⟩ = 60916736 := by decide
theorem host_neg_206 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨206, by decide⟩)) < 0 := by
  rw [host_code_206]
  exact hostTotal8S8_neg_of_evalHostFast4 60916736 (by decide)

theorem host_code_207 : canonHost8 ⟨207, by decide⟩ = 60918784 := by decide
theorem host_neg_207 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨207, by decide⟩)) < 0 := by
  rw [host_code_207]
  exact hostTotal8S8_neg_of_evalHostFast4 60918784 (by decide)

theorem host_code_208 : canonHost8 ⟨208, by decide⟩ = 62947328 := by decide
theorem host_neg_208 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨208, by decide⟩)) < 0 := by
  rw [host_code_208]
  exact hostTotal8S8_neg_of_evalHostFast4 62947328 (by decide)

theorem host_code_209 : canonHost8 ⟨209, by decide⟩ = 63013888 := by decide
theorem host_neg_209 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨209, by decide⟩)) < 0 := by
  rw [host_code_209]
  exact hostTotal8S8_neg_of_evalHostFast4 63013888 (by decide)

theorem shard_20_neg (idx : Fin 410) (hlo : 200 ≤ idx.val) (hhi : idx.val < 210) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 200 ∨ v = 201 ∨ v = 202 ∨ v = 203 ∨ v = 204 ∨ v = 205 ∨ v = 206 ∨ v = 207 ∨ v = 208 ∨ v = 209 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_200
  · exact host_neg_201
  · exact host_neg_202
  · exact host_neg_203
  · exact host_neg_204
  · exact host_neg_205
  · exact host_neg_206
  · exact host_neg_207
  · exact host_neg_208
  · exact host_neg_209

end Erdos128
