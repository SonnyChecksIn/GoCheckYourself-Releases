module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_130 : canonHost8 ⟨130, by decide⟩ = 29527176 := by decide
theorem host_neg_130 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨130, by decide⟩)) < 0 := by
  rw [host_code_130]
  exact hostTotal8S8_neg_of_evalHostFast4 29527176 (by decide)

theorem host_code_131 : canonHost8 ⟨131, by decide⟩ = 31457280 := by decide
theorem host_neg_131 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨131, by decide⟩)) < 0 := by
  rw [host_code_131]
  exact hostTotal8S8_neg_of_evalHostFast4 31457280 (by decide)

theorem host_code_132 : canonHost8 ⟨132, by decide⟩ = 31490048 := by decide
theorem host_neg_132 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨132, by decide⟩)) < 0 := by
  rw [host_code_132]
  exact hostTotal8S8_neg_of_evalHostFast4 31490048 (by decide)

theorem host_code_133 : canonHost8 ⟨133, by decide⟩ = 31523840 := by decide
theorem host_neg_133 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨133, by decide⟩)) < 0 := by
  rw [host_code_133]
  exact hostTotal8S8_neg_of_evalHostFast4 31523840 (by decide)

theorem host_code_134 : canonHost8 ⟨134, by decide⟩ = 31555584 := by decide
theorem host_neg_134 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨134, by decide⟩)) < 0 := by
  rw [host_code_134]
  exact hostTotal8S8_neg_of_evalHostFast4 31555584 (by decide)

theorem host_code_135 : canonHost8 ⟨135, by decide⟩ = 31556608 := by decide
theorem host_neg_135 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨135, by decide⟩)) < 0 := by
  rw [host_code_135]
  exact hostTotal8S8_neg_of_evalHostFast4 31556608 (by decide)

theorem host_code_136 : canonHost8 ⟨136, by decide⟩ = 31557696 := by decide
theorem host_neg_136 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨136, by decide⟩)) < 0 := by
  rw [host_code_136]
  exact hostTotal8S8_neg_of_evalHostFast4 31557696 (by decide)

theorem host_code_137 : canonHost8 ⟨137, by decide⟩ = 31558656 := by decide
theorem host_neg_137 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨137, by decide⟩)) < 0 := by
  rw [host_code_137]
  exact hostTotal8S8_neg_of_evalHostFast4 31558656 (by decide)

theorem host_code_138 : canonHost8 ⟨138, by decide⟩ = 31558848 := by decide
theorem host_neg_138 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨138, by decide⟩)) < 0 := by
  rw [host_code_138]
  exact hostTotal8S8_neg_of_evalHostFast4 31558848 (by decide)

theorem host_code_139 : canonHost8 ⟨139, by decide⟩ = 31590464 := by decide
theorem host_neg_139 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨139, by decide⟩)) < 0 := by
  rw [host_code_139]
  exact hostTotal8S8_neg_of_evalHostFast4 31590464 (by decide)

theorem shard_13_neg (idx : Fin 410) (hlo : 130 ≤ idx.val) (hhi : idx.val < 140) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 130 ∨ v = 131 ∨ v = 132 ∨ v = 133 ∨ v = 134 ∨ v = 135 ∨ v = 136 ∨ v = 137 ∨ v = 138 ∨ v = 139 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_130
  · exact host_neg_131
  · exact host_neg_132
  · exact host_neg_133
  · exact host_neg_134
  · exact host_neg_135
  · exact host_neg_136
  · exact host_neg_137
  · exact host_neg_138
  · exact host_neg_139

end Erdos128
