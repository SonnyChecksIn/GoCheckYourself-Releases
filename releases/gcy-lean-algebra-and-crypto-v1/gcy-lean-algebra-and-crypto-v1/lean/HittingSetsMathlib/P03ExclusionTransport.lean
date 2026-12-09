import P03ExclusionDefs

/- Sonny. Transport arbitrary five-row grid designs to sorted subsets. -/
namespace P03.Exclusion

theorem sorted_choice_of_hits {K : Type*} [Field K]
    (points : Fin 5 → Point) (hg : InGrid points) (hh : Hits points K) :
    ∃ c : Choice, StrictMono c ∧ Hits (choicePoints c) K := by
  classical
  have hpos := five_rows_positive points hh
  let ids : Fin 5 → Fin 25 := fun r =>
    ⟨5 * ((points r).1 - 1) + ((points r).2 - 1), by
      have hp := hpos r
      have hb := hg r
      omega⟩
  have hdecode : ∀ r, gridPoint (ids r) = points r := by
    intro r
    have hp := hpos r
    have hb := hg r
    ext <;> simp only [gridPoint, ids] <;> omega
  have hid : Function.Injective ids := by
    intro r t h
    apply five_rows_injective points hh
    rw [← hdecode r, ← hdecode t, h]
  let T : Finset (Fin 25) := Finset.univ.image ids
  have hT : T.card = 5 := by
    simp [T, Finset.card_image_of_injective _ hid]
  let c : Choice := T.orderEmbOfFin hT
  refine ⟨c, (T.orderEmbOfFin hT).strictMono, ?_⟩
  intro a ha hz
  apply hh a ha
  intro r
  have hr : ids r ∈ T := by simp [T]
  obtain ⟨i, hi⟩ := (T.orderIsoOfFin hT).surjective ⟨ids r, hr⟩
  have hij : c i = ids r := congrArg Subtype.val hi
  have hp : choicePoints c i = points r := by simp [choicePoints, hij, hdecode]
  simpa [hp] using hz i

#print axioms sorted_choice_of_hits
end P03.Exclusion
