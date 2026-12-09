import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
/- Author: Sonny. -/
set_option autoImplicit false
noncomputable section
namespace SignedIncidence
variable {K X F : Type*} [CommRing K]
abbrev P (K X F : Type*) [CommRing K] := MvPolynomial (X ⊕ F) K
def lit (l : X×Bool) : P K X F :=
  if l.2 then 1-MvPolynomial.X (.inl l.1) else MvPolynomial.X (.inl l.1)
def clause (C : List (X×Bool)) : P K X F := (C.map lit).prod
def mono (m : List X) : P K X F := (m.map (fun x => MvPolynomial.X (.inl x))).prod
def binary (ell : X×Bool) (j : F) : P K X F := MvPolynomial.X (.inr j)*lit ell
def rows (ell : X×Bool) (j : F) (D : ℕ) : Set (P K X F) :=
  {p | ∃ (m : List X) (h : F), m.length+3≤D ∧ p=mono m*MvPolynomial.X (.inr h)*binary ell j}

theorem expand_into_rows (ell : X×Bool) (j h : F) (D : ℕ)
    (C : List (X×Bool)) (m : List X) (hb : m.length+C.length+3≤D) :
    mono m*clause C*MvPolynomial.X (.inr h)*binary ell j ∈
      Submodule.span K (rows (K:=K) ell j D) := by
  induction C generalizing m with
  | nil =>
    apply Submodule.subset_span
    exact ⟨m,h,by simpa using hb,by simp [clause]⟩
  | cons l C ih =>
    have h0 := ih m (by simp only [List.length_cons] at hb; omega)
    have h1 := ih (l.1::m) (by simp only [List.length_cons] at hb ⊢; omega)
    cases hl : l.2 with
    | false =>
      have he : (mono m*clause (l::C)*MvPolynomial.X (.inr h)*binary ell j : P K X F)=
          mono (l.1::m)*clause C*MvPolynomial.X (.inr h)*binary ell j := by
        simp only [clause,List.map_cons,List.prod_cons,lit,hl,Bool.false_eq_true,ite_false,
          mono]
        ring
      rw [he]
      exact h1
    | true =>
      have he : (mono m*clause (l::C)*MvPolynomial.X (.inr h)*binary ell j : P K X F)=
          mono m*clause C*MvPolynomial.X (.inr h)*binary ell j -
          mono (l.1::m)*clause C*MvPolynomial.X (.inr h)*binary ell j := by
        simp only [clause,List.map_cons,List.prod_cons,lit,hl,ite_true,mono]
        ring
      rw [he]
      exact (Submodule.span K (rows ell j D)).sub_mem h0 h1

theorem covered_two_fresh (ell : X×Bool) (j h : F) (C : List (X×Bool))
    (hell : ell∈C) (m : List X) (D : ℕ) (hD : m.length+2+C.length≤D) :
    mono m*MvPolynomial.X (.inr j)*MvPolynomial.X (.inr h)*clause C ∈
      Submodule.span K (rows (K:=K) ell j D) := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hell
  have hb : m.length+(pre++post).length+3≤D := by
    simp only [List.length_append,List.length_cons] at hD ⊢
    omega
  have hx := expand_into_rows (K:=K) ell j h D (pre++post) m hb
  have he : (mono m*MvPolynomial.X (.inr j)*MvPolynomial.X (.inr h)*
      clause (pre++ell::post) : P K X F)=
      mono m*clause (pre++post)*MvPolynomial.X (.inr h)*binary ell j := by
    simp only [clause,List.map_append,List.prod_append,List.map_cons,List.prod_cons,binary]
    ring
  rw [he]
  exact hx

#print axioms SignedIncidence.expand_into_rows
#print axioms SignedIncidence.covered_two_fresh
end SignedIncidence
