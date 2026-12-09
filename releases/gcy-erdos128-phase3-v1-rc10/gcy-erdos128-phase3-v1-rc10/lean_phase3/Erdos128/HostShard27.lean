module

public import Erdos128.FastEval2EquivK
public import Erdos128.Phase2Wrapper

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

theorem host_code_270 : canonHost8 ⟨270, by decide⟩ = 117572830 := by decide
theorem host_neg_270 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨270, by decide⟩)) < 0 := by
  rw [host_code_270]
  exact hostTotal8S8_neg_of_evalHostFast4 117572830 (by decide)

theorem host_code_271 : canonHost8 ⟨271, by decide⟩ = 117574866 := by decide
theorem host_neg_271 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨271, by decide⟩)) < 0 := by
  rw [host_code_271]
  exact hostTotal8S8_neg_of_evalHostFast4 117574866 (by decide)

theorem host_code_272 : canonHost8 ⟨272, by decide⟩ = 117574872 := by decide
theorem host_neg_272 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨272, by decide⟩)) < 0 := by
  rw [host_code_272]
  exact hostTotal8S8_neg_of_evalHostFast4 117574872 (by decide)

theorem host_code_273 : canonHost8 ⟨273, by decide⟩ = 117575066 := by decide
theorem host_neg_273 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨273, by decide⟩)) < 0 := by
  rw [host_code_273]
  exact hostTotal8S8_neg_of_evalHostFast4 117575066 (by decide)

theorem host_code_274 : canonHost8 ⟨274, by decide⟩ = 117608664 := by decide
theorem host_neg_274 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨274, by decide⟩)) < 0 := by
  rw [host_code_274]
  exact hostTotal8S8_neg_of_evalHostFast4 117608664 (by decide)

theorem host_code_275 : canonHost8 ⟨275, by decide⟩ = 117669888 := by decide
theorem host_neg_275 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨275, by decide⟩)) < 0 := by
  rw [host_code_275]
  exact hostTotal8S8_neg_of_evalHostFast4 117669888 (by decide)

theorem host_code_276 : canonHost8 ⟨276, by decide⟩ = 117670912 := by decide
theorem host_neg_276 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨276, by decide⟩)) < 0 := by
  rw [host_code_276]
  exact hostTotal8S8_neg_of_evalHostFast4 117670912 (by decide)

theorem host_code_277 : canonHost8 ⟨277, by decide⟩ = 117672000 := by decide
theorem host_neg_277 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨277, by decide⟩)) < 0 := by
  rw [host_code_277]
  exact hostTotal8S8_neg_of_evalHostFast4 117672000 (by decide)

theorem host_code_278 : canonHost8 ⟨278, by decide⟩ = 117673176 := by decide
theorem host_neg_278 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨278, by decide⟩)) < 0 := by
  rw [host_code_278]
  exact hostTotal8S8_neg_of_evalHostFast4 117673176 (by decide)

theorem host_code_279 : canonHost8 ⟨279, by decide⟩ = 119767040 := by decide
theorem host_neg_279 :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 ⟨279, by decide⟩)) < 0 := by
  rw [host_code_279]
  exact hostTotal8S8_neg_of_evalHostFast4 119767040 (by decide)

theorem shard_27_neg (idx : Fin 410) (hlo : 270 ≤ idx.val) (hhi : idx.val < 280) :
    hostTotal8S8 cert0253 (hostAdj8 (canonHost8 idx)) < 0 := by
  rcases idx with ⟨v, _⟩
  dsimp at hlo hhi ⊢
  have hor : v = 270 ∨ v = 271 ∨ v = 272 ∨ v = 273 ∨ v = 274 ∨ v = 275 ∨ v = 276 ∨ v = 277 ∨ v = 278 ∨ v = 279 := by omega
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host_neg_270
  · exact host_neg_271
  · exact host_neg_272
  · exact host_neg_273
  · exact host_neg_274
  · exact host_neg_275
  · exact host_neg_276
  · exact host_neg_277
  · exact host_neg_278
  · exact host_neg_279

end Erdos128
