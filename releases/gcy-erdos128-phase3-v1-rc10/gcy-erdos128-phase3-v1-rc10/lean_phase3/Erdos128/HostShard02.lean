module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_20 : canonHost8 ⟨20, by decide⟩ = 6292702 := by decide
theorem host_neg_20 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨20, by decide⟩)) < 0 := by
  rw [host_code_20]
  exact hostTotal8S8_neg_of_evalHostFast4 6292702 (by decide)

theorem host_code_21 : canonHost8 ⟨21, by decide⟩ = 6324224 := by decide
theorem host_neg_21 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨21, by decide⟩)) < 0 := by
  rw [host_code_21]
  exact hostTotal8S8_neg_of_evalHostFast4 6324224 (by decide)

theorem host_code_22 : canonHost8 ⟨22, by decide⟩ = 6325470 := by decide
theorem host_neg_22 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨22, by decide⟩)) < 0 := by
  rw [host_code_22]
  exact hostTotal8S8_neg_of_evalHostFast4 6325470 (by decide)

theorem host_code_23 : canonHost8 ⟨23, by decide⟩ = 6358016 := by decide
theorem host_neg_23 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨23, by decide⟩)) < 0 := by
  rw [host_code_23]
  exact hostTotal8S8_neg_of_evalHostFast4 6358016 (by decide)

theorem host_code_24 : canonHost8 ⟨24, by decide⟩ = 6358238 := by decide
theorem host_neg_24 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨24, by decide⟩)) < 0 := by
  rw [host_code_24]
  exact hostTotal8S8_neg_of_evalHostFast4 6358238 (by decide)

theorem host_code_25 : canonHost8 ⟨25, by decide⟩ = 6389760 := by decide
theorem host_neg_25 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨25, by decide⟩)) < 0 := by
  rw [host_code_25]
  exact hostTotal8S8_neg_of_evalHostFast4 6389760 (by decide)

theorem host_code_26 : canonHost8 ⟨26, by decide⟩ = 6391006 := by decide
theorem host_neg_26 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨26, by decide⟩)) < 0 := by
  rw [host_code_26]
  exact hostTotal8S8_neg_of_evalHostFast4 6391006 (by decide)

theorem host_code_27 : canonHost8 ⟨27, by decide⟩ = 6391872 := by decide
theorem host_neg_27 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨27, by decide⟩)) < 0 := by
  rw [host_code_27]
  exact hostTotal8S8_neg_of_evalHostFast4 6391872 (by decide)

theorem host_code_28 : canonHost8 ⟨28, by decide⟩ = 6392832 := by decide
theorem host_neg_28 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨28, by decide⟩)) < 0 := by
  rw [host_code_28]
  exact hostTotal8S8_neg_of_evalHostFast4 6392832 (by decide)

theorem host_code_29 : canonHost8 ⟨29, by decide⟩ = 6393024 := by decide
theorem host_neg_29 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨29, by decide⟩)) < 0 := by
  rw [host_code_29]
  exact hostTotal8S8_neg_of_evalHostFast4 6393024 (by decide)

theorem shard_02_neg (idx : Fin 410) (hlo : 20 ≤ idx.val) (hhi : idx.val < 30) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23 ∨ v = 24 ∨ v = 25 ∨ v = 26 ∨ v = 27 ∨ v = 28 ∨ v = 29 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_20
  · exact host_neg_21
  · exact host_neg_22
  · exact host_neg_23
  · exact host_neg_24
  · exact host_neg_25
  · exact host_neg_26
  · exact host_neg_27
  · exact host_neg_28
  · exact host_neg_29

end Erdos128
