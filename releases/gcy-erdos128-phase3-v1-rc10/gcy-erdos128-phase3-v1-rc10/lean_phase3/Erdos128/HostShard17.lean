module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_170 : canonHost8 ⟨170, by decide⟩ = 50367698 := by decide
theorem host_neg_170 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨170, by decide⟩)) < 0 := by
  rw [host_code_170]
  exact hostTotal8S8_neg_of_evalHostFast4 50367698 (by decide)

theorem host_code_171 : canonHost8 ⟨171, by decide⟩ = 50368728 := by decide
theorem host_neg_171 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨171, by decide⟩)) < 0 := by
  rw [host_code_171]
  exact hostTotal8S8_neg_of_evalHostFast4 50368728 (by decide)

theorem host_code_172 : canonHost8 ⟨172, by decide⟩ = 50433160 := by decide
theorem host_neg_172 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨172, by decide⟩)) < 0 := by
  rw [host_code_172]
  exact hostTotal8S8_neg_of_evalHostFast4 50433160 (by decide)

theorem host_code_173 : canonHost8 ⟨173, by decide⟩ = 50433240 := by decide
theorem host_neg_173 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨173, by decide⟩)) < 0 := by
  rw [host_code_173]
  exact hostTotal8S8_neg_of_evalHostFast4 50433240 (by decide)

theorem host_code_174 : canonHost8 ⟨174, by decide⟩ = 50463966 := by decide
theorem host_neg_174 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨174, by decide⟩)) < 0 := by
  rw [host_code_174]
  exact hostTotal8S8_neg_of_evalHostFast4 50463966 (by decide)

theorem host_code_175 : canonHost8 ⟨175, by decide⟩ = 50465928 := by decide
theorem host_neg_175 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨175, by decide⟩)) < 0 := by
  rw [host_code_175]
  exact hostTotal8S8_neg_of_evalHostFast4 50465928 (by decide)

theorem host_code_176 : canonHost8 ⟨176, by decide⟩ = 50466202 := by decide
theorem host_neg_176 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨176, by decide⟩)) < 0 := by
  rw [host_code_176]
  exact hostTotal8S8_neg_of_evalHostFast4 50466202 (by decide)

theorem host_code_177 : canonHost8 ⟨177, by decide⟩ = 50529280 := by decide
theorem host_neg_177 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨177, by decide⟩)) < 0 := by
  rw [host_code_177]
  exact hostTotal8S8_neg_of_evalHostFast4 50529280 (by decide)

theorem host_code_178 : canonHost8 ⟨178, by decide⟩ = 50531738 := by decide
theorem host_neg_178 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨178, by decide⟩)) < 0 := by
  rw [host_code_178]
  exact hostTotal8S8_neg_of_evalHostFast4 50531738 (by decide)

theorem host_code_179 : canonHost8 ⟨179, by decide⟩ = 50564312 := by decide
theorem host_neg_179 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨179, by decide⟩)) < 0 := by
  rw [host_code_179]
  exact hostTotal8S8_neg_of_evalHostFast4 50564312 (by decide)

theorem shard_17_neg (idx : Fin 410) (hlo : 170 ≤ idx.val) (hhi : idx.val < 180) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 170 ∨ v = 171 ∨ v = 172 ∨ v = 173 ∨ v = 174 ∨ v = 175 ∨ v = 176 ∨ v = 177 ∨ v = 178 ∨ v = 179 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_170
  · exact host_neg_171
  · exact host_neg_172
  · exact host_neg_173
  · exact host_neg_174
  · exact host_neg_175
  · exact host_neg_176
  · exact host_neg_177
  · exact host_neg_178
  · exact host_neg_179

end Erdos128
