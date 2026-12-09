import PaddingBound
import Mathlib.Data.Fintype.BigOperators

/- Author: Sonny.
   Change only the Padding size ceiling to four. Keep independence unchanged.
   Select four of eight owned pairs, and one of two columns in each pair. -/

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace MartysColumn.TransferControl

structure PaddingFour (I : Type) [DecidableEq I] where
  zeros : Finset (Column I)
  small : zeros.card ≤ 4
  independent : ∀ c ∈ zeros, ∀ d ∈ zeros, ¬ Designated c d

noncomputable instance {I : Type} [DecidableEq I] [Fintype I] :
    Fintype (PaddingFour I) :=
  Fintype.ofInjective PaddingFour.zeros (by intro a b h; cases a; cases b; simp_all)

abbrev Slot := Bool × Fin 4
abbrev FourSlots := {s : Finset Slot // s.card = 4}
abbrev Selections := (s : FourSlots) × (s.val → Bool)

def zerosOf (s : FourSlots) (f : s.val → Bool) : Finset (Column (Fin 4)) :=
  s.val.attach.image (fun x => Column.owned x.val.1 x.val.2 (f x))

def slotOf : Column (Fin 4) → Slot
  | .root b => (b, 0)
  | .owned b j _ => (b, j)

theorem recover_slots (s : FourSlots) (f : s.val → Bool) :
    (zerosOf s f).image slotOf = s.val := by
  change (s.val.attach.image (fun x => Column.owned x.val.1 x.val.2 (f x))).image
    slotOf = s.val
  rw [Finset.image_image]
  change s.val.attach.image (fun x => x.val) = s.val
  exact Finset.attach_image_val

def selectionPadding (q : Selections) : PaddingFour (Fin 4) where
  zeros := zerosOf q.1 q.2
  small := by
    have h := card_image_le (s := q.1.val.attach)
      (f := fun x => Column.owned x.val.1 x.val.2 (q.2 x))
    simpa [zerosOf, q.1.property] using h
  independent := by
    intro c hc d hd h
    obtain ⟨x, _, rfl⟩ := mem_image.mp hc
    obtain ⟨y, _, rfl⟩ := mem_image.mp hd
    rcases h with ⟨b, j, t, hx, hy⟩ | ⟨_, ho⟩
    · have hs : x.val = y.val := by
        have hx' := congrArg slotOf hx
        have hy' := congrArg slotOf hy
        exact hx'.trans hy'.symm
      have hxy : x = y := Subtype.ext hs
      subst y
      have hx' : q.2 x = t := by injection hx
      have hy' : q.2 x = !t := by injection hy
      cases t <;> simp_all
    · simp [Column.owner] at ho

theorem selectionPadding_injective : Function.Injective selectionPadding := by
  rintro ⟨s, f⟩ ⟨t, g⟩ h
  have hz : zerosOf s f = zerosOf t g := congrArg PaddingFour.zeros h
  have hs : s = t := Subtype.ext (by
    have := congrArg (Finset.image slotOf) hz
    simpa only [recover_slots] using this)
  subst t
  have hf : f = g := by
    funext x
    have hm : Column.owned x.val.1 x.val.2 (f x) ∈ zerosOf s g := by
      rw [← hz]
      exact mem_image.mpr ⟨x, mem_attach _ _, rfl⟩
    obtain ⟨y, _, hy⟩ := mem_image.mp hm
    have hxy : y = x := Subtype.ext (congrArg slotOf hy)
    subst y
    have he : g x = f x := by injection hy
    exact he.symm
  subst g
  rfl

theorem fourSlots_card : Fintype.card FourSlots = 70 := by
  let e : FourSlots ≃ {s // s ∈ (univ : Finset Slot).powersetCard 4} :=
    { toFun := fun s => ⟨s.val, mem_powersetCard.mpr ⟨subset_univ _, s.property⟩⟩
      invFun := fun s => ⟨s.val, (mem_powersetCard.mp s.property).2⟩
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard]
  norm_num [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  decide

theorem selections_card : Fintype.card Selections = 1120 := by
  simp only [Selections, Fintype.card_sigma, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe]
  have h : ∀ s : FourSlots, 2 ^ s.val.card = 16 := by
    intro s
    rw [s.property]
    decide
  rw [Finset.sum_const_nat (fun s _ => h s), card_univ, fourSlots_card]

theorem paddingFour_lower : 1120 ≤ Fintype.card (PaddingFour (Fin 4)) := by
  rw [← selections_card]
  exact Fintype.card_le_of_injective selectionPadding selectionPadding_injective

theorem paddingFour_counterexample :
    ¬ Fintype.card (PaddingFour (Fin 4)) ≤ ((4*4+2)^3 + 5*(4*4+2) + 6)/6 := by
  have h := paddingFour_lower
  norm_num at *
  omega

theorem rowFour_counterexample :
    ¬ (4*4+2) + 2 * Fintype.card (PaddingFour (Fin 4)) ≤
      ((4*4+2)^3 + 8*(4*4+2) + 6)/3 := by
  have h := paddingFour_lower
  norm_num at *
  omega

#print axioms recover_slots
#print axioms selectionPadding_injective
#print axioms fourSlots_card
#print axioms selections_card
#print axioms paddingFour_lower
#print axioms paddingFour_counterexample
#print axioms rowFour_counterexample

end MartysColumn.TransferControl
