import ArraysLean.Hypergraph

namespace ArraysLean

theorem minimal_transversal_local_test {V : Type*} [DecidableEq V]
    (G : Finset (Finset V)) (X : Finset V) :
    MinHit G X ↔ Hits G X ∧
      ∀ x ∈ X, ∃ T ∈ G, X ∩ T = {x} := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro x hx
    have hn : ¬ Hits G (X.erase x) := by
      intro hh
      have hsub := h.2 (X.erase x) (Finset.erase_subset _ _) hh
      have he := hsub hx
      simpa using he
    unfold Hits at hn
    push_neg at hn
    obtain ⟨T, hTG, hT⟩ := hn
    have only (v : V) (hvX : v ∈ X) (hvT : v ∈ T) : v = x := by
      by_contra hv
      exact hT v (Finset.mem_erase.mpr ⟨hv, hvX⟩) hvT
    obtain ⟨w, hwX, hwT⟩ := h.1 T hTG
    have hxT : x ∈ T := (only w hwX hwT) ▸ hwT
    refine ⟨T, hTG, ?_⟩
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun hv => only v hv.1 hv.2, fun hv => hv ▸ ⟨hx, hxT⟩⟩
  · rintro ⟨hh, hlocal⟩
    refine ⟨hh, ?_⟩
    intro Y hYX hY x hx
    obtain ⟨T, hTG, hT⟩ := hlocal x hx
    obtain ⟨v, hvY, hvT⟩ := hY T hTG
    have hv : v = x := by
      have hm : v ∈ X ∩ T := Finset.mem_inter.mpr ⟨hYX hvY, hvT⟩
      simpa [hT] using hm
    exact hv ▸ hvY

end ArraysLean
