import P03ExclusionDefs

/- Sonny. Equivalent executable form of the coordinate-cardinality filter. -/
namespace P03.Exclusion
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pairCount (v : Fin 5 → Fin 5) : ℕ :=
  (if v 0 = v 1 then 1 else 0) + (if v 0 = v 2 then 1 else 0) +
  (if v 0 = v 3 then 1 else 0) + (if v 0 = v 4 then 1 else 0) +
  (if v 1 = v 2 then 1 else 0) + (if v 1 = v 3 then 1 else 0) +
  (if v 1 = v 4 then 1 else 0) + (if v 2 = v 3 then 1 else 0) +
  (if v 2 = v 4 then 1 else 0) + (if v 3 = v 4 then 1 else 0)

theorem finite_pair_rule : ∀ a b c d e : Fin 5,
    4 ≤ (Finset.univ.image ![a,b,c,d,e]).card ↔ pairCount ![a,b,c,d,e] ≤ 1 := by
  decide +kernel

theorem pair_rule (v : Fin 5 → Fin 5) :
    4 ≤ (Finset.univ.image v).card ↔ pairCount v ≤ 1 := by
  have he : ![v 0,v 1,v 2,v 3,v 4] = v := by funext i; fin_cases i <;> rfl
  simpa only [he] using finite_pair_rule (v 0) (v 1) (v 2) (v 3) (v 4)

def xIndex (c : Choice) (r : Fin 5) : Fin 5 :=
  ⟨(c r).val / 5, by have h := (c r).isLt; omega⟩
def yIndex (c : Choice) (r : Fin 5) : Fin 5 :=
  ⟨(c r).val % 5, Nat.mod_lt _ (by decide)⟩

def fastEligible (c : Choice) : Bool :=
  decide (pairCount (xIndex c) ≤ 1 ∧ pairCount (yIndex c) ≤ 1)

theorem positive_image_card (v : Fin 5 → Fin 5) :
    (Finset.univ.image fun r => (v r).val + 1).card =
      (Finset.univ.image v).card := by
  have hi : Function.Injective (fun i : Fin 5 => i.val + 1) := by
    intro a b h
    apply Fin.ext
    change a.val + 1 = b.val + 1 at h
    omega
  have h := Finset.card_image_of_injective (Finset.univ.image v) hi
  simpa only [Finset.image_image, Function.comp_def] using h

theorem eligible_fast (c : Choice) : eligible c = true ↔ fastEligible c = true := by
  simp only [eligible, fastEligible, decide_eq_true_eq]
  have hx : (Finset.univ.image fun r => (choicePoints c r).1).card =
      (Finset.univ.image (xIndex c)).card := positive_image_card (xIndex c)
  have hy : (Finset.univ.image fun r => (choicePoints c r).2).card =
      (Finset.univ.image (yIndex c)).card := positive_image_card (yIndex c)
  rw [hx, hy, pair_rule, pair_rule]

#print axioms eligible_fast
end P03.Exclusion
