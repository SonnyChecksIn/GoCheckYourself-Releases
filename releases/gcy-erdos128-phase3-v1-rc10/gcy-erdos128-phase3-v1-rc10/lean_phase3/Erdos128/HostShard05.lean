module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_50 : canonHost8 ⟨50, by decide⟩ = 10620040 := by decide
theorem host_neg_50 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨50, by decide⟩)) < 0 := by
  rw [host_code_50]
  exact hostTotal8S8_neg_of_evalHostFast4 10620040 (by decide)

theorem host_code_51 : canonHost8 ⟨51, by decide⟩ = 10620096 := by decide
theorem host_neg_51 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨51, by decide⟩)) < 0 := by
  rw [host_code_51]
  exact hostTotal8S8_neg_of_evalHostFast4 10620096 (by decide)

theorem host_code_52 : canonHost8 ⟨52, by decide⟩ = 12586394 := by decide
theorem host_neg_52 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨52, by decide⟩)) < 0 := by
  rw [host_code_52]
  exact hostTotal8S8_neg_of_evalHostFast4 12586394 (by decide)

theorem host_code_53 : canonHost8 ⟨53, by decide⟩ = 12615680 := by decide
theorem host_neg_53 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨53, by decide⟩)) < 0 := by
  rw [host_code_53]
  exact hostTotal8S8_neg_of_evalHostFast4 12615680 (by decide)

theorem host_code_54 : canonHost8 ⟨54, by decide⟩ = 12618962 := by decide
theorem host_neg_54 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨54, by decide⟩)) < 0 := by
  rw [host_code_54]
  exact hostTotal8S8_neg_of_evalHostFast4 12618962 (by decide)

theorem host_code_55 : canonHost8 ⟨55, by decide⟩ = 12619992 := by decide
theorem host_neg_55 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨55, by decide⟩)) < 0 := by
  rw [host_code_55]
  exact hostTotal8S8_neg_of_evalHostFast4 12619992 (by decide)

theorem host_code_56 : canonHost8 ⟨56, by decide⟩ = 12682240 := by decide
theorem host_neg_56 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨56, by decide⟩)) < 0 := by
  rw [host_code_56]
  exact hostTotal8S8_neg_of_evalHostFast4 12682240 (by decide)

theorem host_code_57 : canonHost8 ⟨57, by decide⟩ = 12717266 := by decide
theorem host_neg_57 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨57, by decide⟩)) < 0 := by
  rw [host_code_57]
  exact hostTotal8S8_neg_of_evalHostFast4 12717266 (by decide)

theorem host_code_58 : canonHost8 ⟨58, by decide⟩ = 12749960 := by decide
theorem host_neg_58 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨58, by decide⟩)) < 0 := by
  rw [host_code_58]
  exact hostTotal8S8_neg_of_evalHostFast4 12749960 (by decide)

theorem host_code_59 : canonHost8 ⟨59, by decide⟩ = 12782802 := by decide
theorem host_neg_59 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨59, by decide⟩)) < 0 := by
  rw [host_code_59]
  exact hostTotal8S8_neg_of_evalHostFast4 12782802 (by decide)

theorem shard_05_neg (idx : Fin 410) (hlo : 50 ≤ idx.val) (hhi : idx.val < 60) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 50 ∨ v = 51 ∨ v = 52 ∨ v = 53 ∨ v = 54 ∨ v = 55 ∨ v = 56 ∨ v = 57 ∨ v = 58 ∨ v = 59 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_50
  · exact host_neg_51
  · exact host_neg_52
  · exact host_neg_53
  · exact host_neg_54
  · exact host_neg_55
  · exact host_neg_56
  · exact host_neg_57
  · exact host_neg_58
  · exact host_neg_59

end Erdos128
