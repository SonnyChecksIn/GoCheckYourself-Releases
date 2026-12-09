import Std

namespace ArraysRule

def Completes {D C : Type} (P : D → C → Option Bool) (r : Nat) : Prop :=
  ∃ rows : Fin r → C → Bool, ∀ d, ∃ i, ∀ c b, P d c = some b → rows i c = b

def Colorable {D C : Type} (P : D → C → Option Bool) (r : Nat) : Prop :=
  ∃ color : D → Fin r, ∀ d e, color d = color e →
    ∀ c b v, P d c = some b → P e c = some v → b = v

theorem completion_iff_coloring {D C : Type} (P : D → C → Option Bool) (r : Nat) :
    Completes P r ↔ Colorable P r := by
  classical
  constructor
  · rintro ⟨rows, h⟩
    let color := fun d => Classical.choose (h d)
    have hc : ∀ d c b, P d c = some b → rows (color d) c = b :=
      fun d => Classical.choose_spec (h d)
    refine ⟨color, ?_⟩
    intro d e he c b v hb hv
    have hd := hc d c b hb
    have hh := hc e c v hv
    rw [he] at hd
    exact hd.symm.trans hh
  · rintro ⟨color, h⟩
    let rows := fun i c => if ∃ d, color d = i ∧ P d c = some true then true else false
    refine ⟨rows, ?_⟩
    intro d
    refine ⟨color d, ?_⟩
    intro c b hb
    cases b with
    | false =>
      have hn : ¬ ∃ e, color e = color d ∧ P e c = some true := by
        rintro ⟨e, he, hp⟩
        have bad := h e d he c true false hp hb
        cases bad
      simp [rows, hn]
    | true =>
      have hy : ∃ e, color e = color d ∧ P e c = some true := ⟨d, rfl, hb⟩
      simp [rows, hy]

def Realizes {C : Type} (row : C → Bool) (p : C → Option Bool) : Prop :=
  ∀ c b, p c = some b → row c = b

theorem residual_completion {D C S : Type} (P : D → C → Option Bool)
    (fixed : S → C → Bool) (r : Nat) :
    (∃ rows : Fin r → C → Bool, ∀ d,
      (∃ s, Realizes (fixed s) (P d)) ∨ (∃ i, Realizes (rows i) (P d))) ↔
    Completes (fun d : { d // ¬ ∃ s, Realizes (fixed s) (P d) } => P d.val) r := by
  classical
  constructor
  · rintro ⟨rows,h⟩
    refine ⟨rows, ?_⟩
    intro d
    rcases h d.val with hs | hi
    · exact False.elim (d.property hs)
    · exact hi
  · rintro ⟨rows,h⟩
    refine ⟨rows, ?_⟩
    intro d
    by_cases hd : ∃ s, Realizes (fixed s) (P d)
    · exact Or.inl hd
    · exact Or.inr (h ⟨d,hd⟩)

theorem residual_coloring {D C S : Type} (P : D → C → Option Bool)
    (fixed : S → C → Bool) (r : Nat) :
    (∃ rows : Fin r → C → Bool, ∀ d,
      (∃ s, Realizes (fixed s) (P d)) ∨ (∃ i, Realizes (rows i) (P d))) ↔
    Colorable (fun d : { d // ¬ ∃ s, Realizes (fixed s) (P d) } => P d.val) r := by
  exact (residual_completion P fixed r).trans (completion_iff_coloring _ r)

def CA4 {R C : Type} (A : R → C → Bool) : Prop :=
  ∀ j : Fin 4 → C, (∀ a b, j a = j b → a = b) →
    ∀ w : Fin 4 → Bool, ∃ r, ∀ i, A r (j i) = w i

theorem projection {R C K : Type} (A : R → C → Bool) (f : K → C)
    (hf : ∀ a b, f a = f b → a = b) (h : CA4 A) :
    CA4 (fun r k => A r (f k)) := by
  intro j hj w
  exact h (fun i => f (j i)) (fun a b hab => hj a b (hf _ _ hab)) w

def Split {R : Type} (E : R → Prop) (x : R → Bool) : Prop :=
  ∀ b, ∃ r, E r ∧ x r = b

theorem support_split {R : Type} (E : R → Prop) (x : R → Bool) :
    Split E x ↔ (∃ r, E r ∧ x r = false) ∧ (∃ r, E r ∧ x r = true) := by
  constructor
  · intro h; exact ⟨h false, h true⟩
  · rintro ⟨h0,h1⟩ b; cases b <;> assumption

theorem singleton_false : ¬ Completes (fun (_ : Unit) (_ : Unit) => some true) 0 := by
  rintro ⟨rows,h⟩
  obtain ⟨i,_⟩ := h ()
  exact Fin.elim0 i

#print axioms completion_iff_coloring
#print axioms residual_completion
#print axioms residual_coloring
#print axioms projection
#print axioms support_split
#print axioms singleton_false
end ArraysRule
