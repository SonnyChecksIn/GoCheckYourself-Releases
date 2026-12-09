import CompactChecker
-- Sonny. Prove that accepted bounds do not use the getter's defaults.
namespace T2Compact
theorem entry_is_actual_element (n : Nat) (a : Mat) (h : Shape n a)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    ∃ hr : i < a.length, ∃ hc : j < (a[i]'hr).length,
      entry a i j = (a[i]'hr)[j]'hc := by
  have hr : i < a.length := by rw [h.1]; exact hi
  have hl : (a[i]'hr).length = n := h.2 _ (List.getElem_mem hr)
  have hc : j < (a[i]'hr).length := by rw [hl]; exact hj
  refine ⟨hr, hc, ?_⟩
  simp [entry, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hc]
#check @entry_is_actual_element
#print axioms entry_is_actual_element
end T2Compact
