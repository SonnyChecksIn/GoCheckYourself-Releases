/- The Protocol. Separate gadget definitions and semantic section lemmas. -/
namespace TableDesigns
def idx (s a b : Bool) : Bool := if s then b else a
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def ip (a b c d : Bool) : Bool := (a && c) ^^ (b && d)
theorem index_section (x : Bool) : idx false x false = x := by cases x <;> rfl
theorem majority_section (x : Bool) : maj false true x = x := by cases x <;> rfl
theorem inner_section (x : Bool) : ip x false true false = x := by cases x <;> rfl
theorem index_stifle_selector : (forall s : Bool, idx s false false = false) ∧
    (forall s : Bool, idx s true true = true) := by decide
theorem index_stifle_data_left : (forall a : Bool, idx true a false = false) ∧
    (forall a : Bool, idx true a true = true) := by decide
theorem index_stifle_data_right : (forall b : Bool, idx false false b = false) ∧
    (forall b : Bool, idx false true b = true) := by decide
theorem majority_stifle_first : (forall a : Bool, maj a false false = false) ∧
    (forall a : Bool, maj a true true = true) := by decide
def channel {I B : Type} (F : (I → Bool) → Prop) (g : B → Bool) (a : I → B) : Prop :=
  F (fun i => g (a i))
theorem section_retraction {I B : Type} (F : (I → Bool) → Prop)
    (g : B → Bool) (s : Bool → B) (hs : ∀ x, g (s x) = x) (a : I → Bool) :
    channel F g (fun i => s (a i)) ↔ F a := by
  have h : (fun i => g (s (a i))) = a := funext (fun i => hs (a i))
  unfold channel
  rw [h]
theorem channel_sound {I B : Type} (F : (I → Bool) → Prop) (g : B → Bool)
    (a : I → B) (h : channel F g a) : F (fun i => g (a i)) := h
#print axioms index_section
#print axioms majority_section
#print axioms inner_section
#print axioms index_stifle_selector
#print axioms index_stifle_data_left
#print axioms index_stifle_data_right
#print axioms majority_stifle_first
#print axioms section_retraction
#print axioms channel_sound
end TableDesigns
