module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_100 : canonHost8 ⟨100, by decide⟩ = 25266240 := by decide
theorem host_neg_100 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨100, by decide⟩)) < 0 := by
  rw [host_code_100]
  exact hostTotal8S8_neg_of_evalHostFast4 25266240 (by decide)

theorem host_code_101 : canonHost8 ⟨101, by decide⟩ = 25267200 := by decide
theorem host_neg_101 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨101, by decide⟩)) < 0 := by
  rw [host_code_101]
  exact hostTotal8S8_neg_of_evalHostFast4 25267200 (by decide)

theorem host_code_102 : canonHost8 ⟨102, by decide⟩ = 25267392 := by decide
theorem host_neg_102 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨102, by decide⟩)) < 0 := by
  rw [host_code_102]
  exact hostTotal8S8_neg_of_evalHostFast4 25267392 (by decide)

theorem host_code_103 : canonHost8 ⟨103, by decide⟩ = 25267416 := by decide
theorem host_neg_103 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨103, by decide⟩)) < 0 := by
  rw [host_code_103]
  exact hostTotal8S8_neg_of_evalHostFast4 25267416 (by decide)

theorem host_code_104 : canonHost8 ⟨104, by decide⟩ = 25267422 := by decide
theorem host_neg_104 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨104, by decide⟩)) < 0 := by
  rw [host_code_104]
  exact hostTotal8S8_neg_of_evalHostFast4 25267422 (by decide)

theorem host_code_105 : canonHost8 ⟨105, by decide⟩ = 25298142 := by decide
theorem host_neg_105 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨105, by decide⟩)) < 0 := by
  rw [host_code_105]
  exact hostTotal8S8_neg_of_evalHostFast4 25298142 (by decide)

theorem host_code_106 : canonHost8 ⟨106, by decide⟩ = 25300104 := by decide
theorem host_neg_106 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨106, by decide⟩)) < 0 := by
  rw [host_code_106]
  exact hostTotal8S8_neg_of_evalHostFast4 25300104 (by decide)

theorem host_code_107 : canonHost8 ⟨107, by decide⟩ = 25300160 := by decide
theorem host_neg_107 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨107, by decide⟩)) < 0 := by
  rw [host_code_107]
  exact hostTotal8S8_neg_of_evalHostFast4 25300160 (by decide)

theorem host_code_108 : canonHost8 ⟨108, by decide⟩ = 25300178 := by decide
theorem host_neg_108 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨108, by decide⟩)) < 0 := by
  rw [host_code_108]
  exact hostTotal8S8_neg_of_evalHostFast4 25300178 (by decide)

theorem host_code_109 : canonHost8 ⟨109, by decide⟩ = 25300184 := by decide
theorem host_neg_109 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨109, by decide⟩)) < 0 := by
  rw [host_code_109]
  exact hostTotal8S8_neg_of_evalHostFast4 25300184 (by decide)

theorem shard_10_neg (idx : Fin 410) (hlo : 100 ≤ idx.val) (hhi : idx.val < 110) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 100 ∨ v = 101 ∨ v = 102 ∨ v = 103 ∨ v = 104 ∨ v = 105 ∨ v = 106 ∨ v = 107 ∨ v = 108 ∨ v = 109 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_100
  · exact host_neg_101
  · exact host_neg_102
  · exact host_neg_103
  · exact host_neg_104
  · exact host_neg_105
  · exact host_neg_106
  · exact host_neg_107
  · exact host_neg_108
  · exact host_neg_109

end Erdos128
