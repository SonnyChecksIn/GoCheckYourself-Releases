                                                
                                                                
                                                                                 
set_option autoImplicit false

namespace BoundaryLogic

theorem same_force_transport
    {Force LeftSolution RightSolution : Type}
    (A B : Force → Prop)
    (L : Force → LeftSolution → Prop) (R : Force → RightSolution → Prop)
    (convert : LeftSolution → RightSolution)
    (force_back : ∀ f, B f → A f)
    (solution_forward : ∀ f x, L f x → R f (convert x))
    (witness : ∃ f, B f ∧ ¬ ∃ y, R f y) :
    ∃ f, A f ∧ ¬ ∃ x, L f x := by
  obtain ⟨f, hf, hno⟩ := witness
  refine ⟨f, force_back f hf, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := h
  exact hno ⟨convert x, solution_forward f x hx⟩

theorem compatible_pullback
    {SourceForce TargetForce LeftSolution RightSolution : Type}
    (encode : SourceForce → TargetForce) (decode : TargetForce → SourceForce)
    (roundtrip : ∀ g, encode (decode g) = g)
    (A : SourceForce → Prop) (B : TargetForce → Prop)
    (L : SourceForce → LeftSolution → Prop)
    (R : TargetForce → RightSolution → Prop)
    (convert : LeftSolution → RightSolution)
    (force_back : ∀ g, B g → A (decode g))
    (solution_forward : ∀ f x, L f x → R (encode f) (convert x))
    (witness : ∃ g, B g ∧ ¬ ∃ y, R g y) :
    ∃ f, A f ∧ ¬ ∃ x, L f x := by
  obtain ⟨g, hg, hno⟩ := witness
  refine ⟨decode g, force_back g hg, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := h
  apply hno
  refine ⟨convert x, ?_⟩
  rw [← roundtrip g]
  exact solution_forward (decode g) x hx

theorem solution_exists_transport
    {Force LeftSolution RightSolution : Type}
    (A B : Force → Prop)
    (L : Force → LeftSolution → Prop) (R : Force → RightSolution → Prop)
    (force_equiv : ∀ f, A f ↔ B f)
    (solutions_equiv : ∀ f, (∃ x, L f x) ↔ ∃ y, R f y) :
    (∀ f, A f → ∃ x, L f x) ↔ (∀ f, B f → ∃ y, R f y) := by
  constructor
  · intro h f hf
    exact (solutions_equiv f).mp (h f ((force_equiv f).mpr hf))
  · intro h f hf
    exact (solutions_equiv f).mpr (h f ((force_equiv f).mp hf))

theorem restricted_nonexistence_does_not_remove_clause :
    ¬ (∀ (S P : Bool → Prop),
      (¬ ∃ p, S p ∧ P p) → ¬ ∃ p, S p) := by
  intro h
  have hno : ¬ ∃ p : Bool, p = false ∧ p = true := by
    intro hp
    obtain ⟨p, hp0, hp1⟩ := hp
    cases hp0
    cases hp1
  exact h (fun p => p = false) (fun p => p = true) hno ⟨false, rfl⟩

theorem existential_datum_does_not_select_rest :
    ¬ (∀ (S : Bool → Unit → Prop),
      (∃ d, ¬ ∃ x, S d x) → ¬ ∃ x, S false x) := by
  intro h
  have hno : ¬ ∃ x : Unit, (true : Bool) = false := by
    intro hx
    obtain ⟨_, he⟩ := hx
    cases he
  exact h (fun d _ => d = false) ⟨true, hno⟩ ⟨(), rfl⟩

theorem separate_force_witnesses_do_not_pair :
    ¬ (∀ (A : Bool → Prop) (S : Bool → Unit → Prop),
      (∃ f, A f) → (∃ f, ¬ ∃ x, S f x) →
        ∃ f, A f ∧ ¬ ∃ x, S f x) := by
  intro h
  have hno : ¬ ∃ x : Unit, (true : Bool) = false := by
    intro hx
    obtain ⟨_, he⟩ := hx
    cases he
  obtain ⟨f, hf, hbad⟩ := h (fun f => f = false) (fun f _ => f = false)
    ⟨false, rfl⟩ ⟨true, hno⟩
  exact hbad ⟨(), hf⟩

theorem existential_parameter_does_not_give_universal :
    ¬ (∀ P : Bool → Prop, (∃ v, P v) → ∀ v, P v) := by
  intro h
  have he : (true : Bool) = false := h (fun v => v = false) ⟨false, rfl⟩ true
  cases he

end BoundaryLogic

#print axioms BoundaryLogic.same_force_transport
#print axioms BoundaryLogic.compatible_pullback
#print axioms BoundaryLogic.solution_exists_transport
#print axioms BoundaryLogic.restricted_nonexistence_does_not_remove_clause
#print axioms BoundaryLogic.existential_datum_does_not_select_rest
#print axioms BoundaryLogic.separate_force_witnesses_do_not_pair
#print axioms BoundaryLogic.existential_parameter_does_not_give_universal
