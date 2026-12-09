import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace ArraysGrowth

def Covers {R C : Type} [DecidableEq C] (A : R → C → Bool) (t : Nat) : Prop :=
  ∀ S : Finset C, S.card ≤ t → ∀ w : C → Bool, ∃ r, ∀ c ∈ S, A r c = w c

def collapse {C : Type} : Sum Bool C → Option C
  | .inl _ => none
  | .inr c => some c

def cloneRepair {R T C : Type} (A : R → Option C → Bool) (B : T → C → Bool) :
    Sum R (Bool × T) → Sum Bool C → Bool
  | .inl r, .inl _ => A r none
  | .inl r, .inr c => A r (some c)
  | .inr (b,_), .inl false => b
  | .inr (b,_), .inl true => !b
  | .inr (_,s), .inr c => B s c

theorem clone_repair_preserves {R T C : Type} [Fintype C] [DecidableEq C]
    (A : R → Option C → Bool) (B : T → C → Bool)
    (ha : Covers A 4) (hb : Covers B 2) : Covers (cloneRepair A B) 4 := by
  classical
  intro S hs w
  let Tcols : Finset C := Finset.univ.filter (fun c => Sum.inr c ∈ S)
  have hT : ∀ c, c ∈ Tcols ↔ Sum.inr c ∈ S := by simp [Tcols]
  by_cases bad : Sum.inl false ∈ S ∧ Sum.inl true ∈ S ∧
      w (Sum.inl false) ≠ w (Sum.inl true)
  · have hsub : Tcols.image (Sum.inr : C → Sum Bool C) ⊆
        (S.erase (Sum.inl false)).erase (Sum.inl true) := by
      intro v hv
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
      simp only [Finset.mem_erase, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
      exact (hT c).mp hc
    have him : (Tcols.image (Sum.inr : C → Sum Bool C)).card = Tcols.card :=
      Finset.card_image_of_injective _ Sum.inr_injective
    have hc := Finset.card_le_card hsub
    have h0 := Finset.card_erase_of_mem bad.1
    have h1 := Finset.card_erase_of_mem
      (show Sum.inl true ∈ S.erase (Sum.inl false) by simp [bad.2.1])
    have hsmall : Tcols.card ≤ 2 := by omega
    obtain ⟨r,hr⟩ := hb Tcols hsmall (fun c => w (Sum.inr c))
    refine ⟨Sum.inr (w (Sum.inl false),r), ?_⟩
    intro c hcs
    cases c with
    | inr c => exact hr c ((hT c).mpr hcs)
    | inl b =>
      cases b with
      | false => rfl
      | true =>
        change Bool.not (w (Sum.inl false)) = w (Sum.inl true)
        cases hfalse : w (Sum.inl false) <;> cases htrue : w (Sum.inl true) <;>
          simp_all
  · let U := S.image collapse
    have hu : U.card ≤ 4 := (Finset.card_image_le).trans hs
    let v : Option C → Bool := fun c => match c with
      | some c => w (Sum.inr c)
      | none => if Sum.inl false ∈ S then w (Sum.inl false) else w (Sum.inl true)
    obtain ⟨r,hr⟩ := ha U hu v
    refine ⟨Sum.inl r, ?_⟩
    intro c hcs
    have hc : collapse c ∈ U := Finset.mem_image.mpr ⟨c,hcs,rfl⟩
    have hh := hr (collapse c) hc
    cases c with
    | inr c => exact hh
    | inl b =>
      cases b with
      | false => simpa [cloneRepair,collapse,v,hcs] using hh
      | true =>
        by_cases hfalse : Sum.inl false ∈ S
        · have heq : w (Sum.inl false) = w (Sum.inl true) := by
            by_contra hn
            exact bad ⟨hfalse,hcs,hn⟩
          simpa [cloneRepair,collapse,v,hfalse,heq] using hh
        · simpa [cloneRepair,collapse,v,hfalse] using hh

-- The eight missing words produced by a copied column form a clique.
def CloneDemand (d : Bool × Bool × Bool) : Fin 4 → Bool
  | 0 => d.1
  | 1 => !d.1
  | 2 => d.2.1
  | _ => d.2.2

theorem clone_demands_injective : Function.Injective CloneDemand := by
  intro d e h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  cases d with | mk a d =>
    cases d with | mk b c =>
      cases e with | mk x e =>
        cases e with | mk y z =>
          simp [CloneDemand] at h0 h2 h3
          simp_all

theorem clone_requires_eight {R : Type} [Fintype R]
    (rows : R → Fin 4 → Bool)
    (h : ∀ d : Bool × Bool × Bool, ∃ r, rows r = CloneDemand d) :
    8 ≤ Fintype.card R := by
  classical
  choose f hf using h
  have hi : Function.Injective f := by
    intro d e he
    apply clone_demands_injective
    rw [← hf d, ← hf e, he]
  have hc := Fintype.card_le_of_injective f hi
  simpa using hc

theorem triangle_not_two_colorable (a b c : Bool)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

def labelRows {C : Type} (label : C → Fin m → Bool) :
    Sum Bool (Fin m × Bool) → C → Bool
  | .inl b, _ => b
  | .inr (i,b), c => Bool.xor (label c i) b

theorem label_rows_cover_two {C : Type} [DecidableEq C]
    (label : C → Fin m → Bool) (hi : Function.Injective label) :
    Covers (labelRows label) 2 := by
  classical
  intro S hs w
  by_cases h0 : S.card = 0
  · refine ⟨Sum.inl false, ?_⟩
    simpa [Finset.card_eq_zero.mp h0]
  by_cases h1 : S.card = 1
  · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨Sum.inl (w c), by simp [labelRows]⟩
  have h2 : S.card = 2 := by omega
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
  by_cases hw : w a = w b
  · exact ⟨Sum.inl (w a), by simp [labelRows,hw]⟩
  have hd : ∃ i, label a i ≠ label b i := by
    by_contra hn
    apply hab
    apply hi
    funext i
    by_contra hh
    exact hn ⟨i,hh⟩
  obtain ⟨i,hi⟩ := hd
  refine ⟨Sum.inr (i,Bool.xor (label a i) (w a)), ?_⟩
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with hca | hcb
  · rw [hca]
    simp [labelRows]
  · rw [hcb]
    change Bool.xor (label b i) (Bool.xor (label a i) (w a)) = w b
    cases ha : label a i <;> cases hb : label b i <;>
      cases hwa : w a <;> cases hwb : w b <;> simp_all

theorem repeatable_growth {R C : Type} [Fintype C] [DecidableEq C]
    (A : R → Option C → Bool) (ha : Covers A 4)
    (label : C → Fin m → Bool) (hi : Function.Injective label) :
    Covers (cloneRepair A (labelRows label)) 4 :=
  clone_repair_preserves A (labelRows label) ha (label_rows_cover_two label hi)

theorem growth_row_count {R : Type} [Fintype R] (m : Nat) :
    Fintype.card (Sum R (Bool × Sum Bool (Fin m × Bool))) =
      Fintype.card R + (4*m+4) := by simp; omega

theorem growth_column_count {C : Type} [Fintype C] :
    Fintype.card (Sum Bool C) = Fintype.card (Option C) + 1 := by simp; omega

theorem fixed_rows_width_bound {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    (A : R → C → Bool) (h : Covers A 4) : Fintype.card C ≤ 2 ^ Fintype.card R := by
  classical
  have hi : Function.Injective (fun c r => A r c) := by
    intro c d heq
    by_contra hne
    have hsize : ({c,d} : Finset C).card ≤ 4 := by
      have hh : ({c,d} : Finset C).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨r,hr⟩ := h {c,d} hsize (fun x => if x = c then false else true)
    have hc := hr c (by simp)
    have hd := hr d (by simp)
    have he := congrFun heq r
    simp at hc
    simp only [if_neg (Ne.symm hne)] at hd
    change A r c = A r d at he
    rw [hc,hd] at he
    cases he
  have hh := Fintype.card_le_of_injective (fun c r => A r c) hi
  simpa using hh

#print axioms clone_repair_preserves
#print axioms clone_demands_injective
#print axioms clone_requires_eight
#print axioms triangle_not_two_colorable
#print axioms label_rows_cover_two
#print axioms repeatable_growth
#print axioms growth_row_count
#print axioms growth_column_count
#print axioms fixed_rows_width_bound
end ArraysGrowth
