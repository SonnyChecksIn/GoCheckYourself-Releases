module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_110 : canonHost8 ⟨110, by decide⟩ = 25300378 := by decide
theorem host_neg_110 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨110, by decide⟩)) < 0 := by
  rw [host_code_110]
  exact hostTotal8S8_neg_of_evalHostFast4 25300378 (by decide)

theorem host_code_111 : canonHost8 ⟨111, by decide⟩ = 25332872 := by decide
theorem host_neg_111 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨111, by decide⟩)) < 0 := by
  rw [host_code_111]
  exact hostTotal8S8_neg_of_evalHostFast4 25332872 (by decide)

theorem host_code_112 : canonHost8 ⟨112, by decide⟩ = 25333976 := by decide
theorem host_neg_112 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨112, by decide⟩)) < 0 := by
  rw [host_code_112]
  exact hostTotal8S8_neg_of_evalHostFast4 25333976 (by decide)

theorem host_code_113 : canonHost8 ⟨113, by decide⟩ = 25398488 := by decide
theorem host_neg_113 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨113, by decide⟩)) < 0 := by
  rw [host_code_113]
  exact hostTotal8S8_neg_of_evalHostFast4 25398488 (by decide)

theorem host_code_114 : canonHost8 ⟨114, by decide⟩ = 25562304 := by decide
theorem host_neg_114 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨114, by decide⟩)) < 0 := by
  rw [host_code_114]
  exact hostTotal8S8_neg_of_evalHostFast4 25562304 (by decide)

theorem host_code_115 : canonHost8 ⟨115, by decide⟩ = 25562322 := by decide
theorem host_neg_115 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨115, by decide⟩)) < 0 := by
  rw [host_code_115]
  exact hostTotal8S8_neg_of_evalHostFast4 25562322 (by decide)

theorem host_code_116 : canonHost8 ⟨116, by decide⟩ = 25562334 := by decide
theorem host_neg_116 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨116, by decide⟩)) < 0 := by
  rw [host_code_116]
  exact hostTotal8S8_neg_of_evalHostFast4 25562334 (by decide)

theorem host_code_117 : canonHost8 ⟨117, by decide⟩ = 27329536 := by decide
theorem host_neg_117 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨117, by decide⟩)) < 0 := by
  rw [host_code_117]
  exact hostTotal8S8_neg_of_evalHostFast4 27329536 (by decide)

theorem host_code_118 : canonHost8 ⟨118, by decide⟩ = 27361280 := by decide
theorem host_neg_118 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨118, by decide⟩)) < 0 := by
  rw [host_code_118]
  exact hostTotal8S8_neg_of_evalHostFast4 27361280 (by decide)

theorem host_code_119 : canonHost8 ⟨119, by decide⟩ = 27362304 := by decide
theorem host_neg_119 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨119, by decide⟩)) < 0 := by
  rw [host_code_119]
  exact hostTotal8S8_neg_of_evalHostFast4 27362304 (by decide)

theorem shard_11_neg (idx : Fin 410) (hlo : 110 ≤ idx.val) (hhi : idx.val < 120) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 110 ∨ v = 111 ∨ v = 112 ∨ v = 113 ∨ v = 114 ∨ v = 115 ∨ v = 116 ∨ v = 117 ∨ v = 118 ∨ v = 119 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_110
  · exact host_neg_111
  · exact host_neg_112
  · exact host_neg_113
  · exact host_neg_114
  · exact host_neg_115
  · exact host_neg_116
  · exact host_neg_117
  · exact host_neg_118
  · exact host_neg_119

end Erdos128
