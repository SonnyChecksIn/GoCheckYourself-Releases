module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_120 : canonHost8 ⟨120, by decide⟩ = 27363392 := by decide
theorem host_neg_120 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨120, by decide⟩)) < 0 := by
  rw [host_code_120]
  exact hostTotal8S8_neg_of_evalHostFast4 27363392 (by decide)

theorem host_code_121 : canonHost8 ⟨121, by decide⟩ = 27364352 := by decide
theorem host_neg_121 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨121, by decide⟩)) < 0 := by
  rw [host_code_121]
  exact hostTotal8S8_neg_of_evalHostFast4 27364352 (by decide)

theorem host_code_122 : canonHost8 ⟨122, by decide⟩ = 27364544 := by decide
theorem host_neg_122 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨122, by decide⟩)) < 0 := by
  rw [host_code_122]
  exact hostTotal8S8_neg_of_evalHostFast4 27364544 (by decide)

theorem host_code_123 : canonHost8 ⟨123, by decide⟩ = 27397312 := by decide
theorem host_neg_123 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨123, by decide⟩)) < 0 := by
  rw [host_code_123]
  exact hostTotal8S8_neg_of_evalHostFast4 27397312 (by decide)

theorem host_code_124 : canonHost8 ⟨124, by decide⟩ = 27495616 := by decide
theorem host_neg_124 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨124, by decide⟩)) < 0 := by
  rw [host_code_124]
  exact hostTotal8S8_neg_of_evalHostFast4 27495616 (by decide)

theorem host_code_125 : canonHost8 ⟨125, by decide⟩ = 29392896 := by decide
theorem host_neg_125 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨125, by decide⟩)) < 0 := by
  rw [host_code_125]
  exact hostTotal8S8_neg_of_evalHostFast4 29392896 (by decide)

theorem host_code_126 : canonHost8 ⟨126, by decide⟩ = 29459456 := by decide
theorem host_neg_126 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨126, by decide⟩)) < 0 := by
  rw [host_code_126]
  exact hostTotal8S8_neg_of_evalHostFast4 29459456 (by decide)

theorem host_code_127 : canonHost8 ⟨127, by decide⟩ = 29461640 := by decide
theorem host_neg_127 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨127, by decide⟩)) < 0 := by
  rw [host_code_127]
  exact hostTotal8S8_neg_of_evalHostFast4 29461640 (by decide)

theorem host_code_128 : canonHost8 ⟨128, by decide⟩ = 29494408 := by decide
theorem host_neg_128 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨128, by decide⟩)) < 0 := by
  rw [host_code_128]
  exact hostTotal8S8_neg_of_evalHostFast4 29494408 (by decide)

theorem host_code_129 : canonHost8 ⟨129, by decide⟩ = 29526080 := by decide
theorem host_neg_129 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨129, by decide⟩)) < 0 := by
  rw [host_code_129]
  exact hostTotal8S8_neg_of_evalHostFast4 29526080 (by decide)

theorem shard_12_neg (idx : Fin 410) (hlo : 120 ≤ idx.val) (hhi : idx.val < 130) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 120 ∨ v = 121 ∨ v = 122 ∨ v = 123 ∨ v = 124 ∨ v = 125 ∨ v = 126 ∨ v = 127 ∨ v = 128 ∨ v = 129 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_120
  · exact host_neg_121
  · exact host_neg_122
  · exact host_neg_123
  · exact host_neg_124
  · exact host_neg_125
  · exact host_neg_126
  · exact host_neg_127
  · exact host_neg_128
  · exact host_neg_129

end Erdos128
