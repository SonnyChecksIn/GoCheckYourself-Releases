module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_80 : canonHost8 ⟨80, by decide⟩ = 18910418 := by decide
theorem host_neg_80 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨80, by decide⟩)) < 0 := by
  rw [host_code_80]
  exact hostTotal8S8_neg_of_evalHostFast4 18910418 (by decide)

theorem host_code_81 : canonHost8 ⟨81, by decide⟩ = 19007552 := by decide
theorem host_neg_81 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨81, by decide⟩)) < 0 := by
  rw [host_code_81]
  exact hostTotal8S8_neg_of_evalHostFast4 19007552 (by decide)

theorem host_code_82 : canonHost8 ⟨82, by decide⟩ = 19074258 := by decide
theorem host_neg_82 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨82, by decide⟩)) < 0 := by
  rw [host_code_82]
  exact hostTotal8S8_neg_of_evalHostFast4 19074258 (by decide)

theorem host_code_83 : canonHost8 ⟨83, by decide⟩ = 21105800 := by decide
theorem host_neg_83 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨83, by decide⟩)) < 0 := by
  rw [host_code_83]
  exact hostTotal8S8_neg_of_evalHostFast4 21105800 (by decide)

theorem host_code_84 : canonHost8 ⟨84, by decide⟩ = 21137472 := by decide
theorem host_neg_84 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨84, by decide⟩)) < 0 := by
  rw [host_code_84]
  exact hostTotal8S8_neg_of_evalHostFast4 21137472 (by decide)

theorem host_code_85 : canonHost8 ⟨85, by decide⟩ = 21138568 := by decide
theorem host_neg_85 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨85, by decide⟩)) < 0 := by
  rw [host_code_85]
  exact hostTotal8S8_neg_of_evalHostFast4 21138568 (by decide)

theorem host_code_86 : canonHost8 ⟨86, by decide⟩ = 23201856 := by decide
theorem host_neg_86 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨86, by decide⟩)) < 0 := by
  rw [host_code_86]
  exact hostTotal8S8_neg_of_evalHostFast4 23201856 (by decide)

theorem host_code_87 : canonHost8 ⟨87, by decide⟩ = 23234624 := by decide
theorem host_neg_87 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨87, by decide⟩)) < 0 := by
  rw [host_code_87]
  exact hostTotal8S8_neg_of_evalHostFast4 23234624 (by decide)

theorem host_code_88 : canonHost8 ⟨88, by decide⟩ = 23300160 := by decide
theorem host_neg_88 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨88, by decide⟩)) < 0 := by
  rw [host_code_88]
  exact hostTotal8S8_neg_of_evalHostFast4 23300160 (by decide)

theorem host_code_89 : canonHost8 ⟨89, by decide⟩ = 23301312 := by decide
theorem host_neg_89 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨89, by decide⟩)) < 0 := by
  rw [host_code_89]
  exact hostTotal8S8_neg_of_evalHostFast4 23301312 (by decide)

theorem shard_08_neg (idx : Fin 410) (hlo : 80 ≤ idx.val) (hhi : idx.val < 90) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 80 ∨ v = 81 ∨ v = 82 ∨ v = 83 ∨ v = 84 ∨ v = 85 ∨ v = 86 ∨ v = 87 ∨ v = 88 ∨ v = 89 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_80
  · exact host_neg_81
  · exact host_neg_82
  · exact host_neg_83
  · exact host_neg_84
  · exact host_neg_85
  · exact host_neg_86
  · exact host_neg_87
  · exact host_neg_88
  · exact host_neg_89

end Erdos128
