import Mathlib.Data.Finset.Card

/- Author: Sonny. -/
set_option autoImplicit false
namespace CoreResolution
abbrev Literal (V : Type*) := V × Bool
abbrev Clause (V : Type*) := Finset (Literal V)
variable {V : Type*} [DecidableEq V]
def neg (p : Literal V) : Literal V := (p.1,!p.2)
def resolvent (p : Literal V) (C D : Clause V) : Clause V :=
  C.erase p ∪ D.erase (neg p)

inductive Derives (inputs : Finset (Clause V)) : Clause V → Prop
  | input {C} : C ∈ inputs → Derives inputs C
  | step (p : Literal V) {C D} : Derives inputs C → Derives inputs D →
      p ∈ C → neg p ∈ D → Derives inputs (resolvent p C D)

theorem guarded_resolvent (C : Clause V) (h : V)
    (hp : (h,true) ∉ C) (hn : (h,false) ∉ C) :
    resolvent (h,true) (insert (h,true) C) (insert (h,false) C) = C := by
  simp [resolvent,neg,hp,hn]

theorem guarded_clause_derivable (C : Clause V) (h : V)
    (hp : (h,true) ∉ C) (hn : (h,false) ∉ C) :
    Derives ({insert (h,true) C,insert (h,false) C} : Finset (Clause V)) C := by
  have hpos : Derives ({insert (h,true) C,insert (h,false) C} : Finset (Clause V))
      (insert (h,true) C) := Derives.input (by simp)
  have hneg : Derives ({insert (h,true) C,insert (h,false) C} : Finset (Clause V))
      (insert (h,false) C) := Derives.input (by simp)
  have hd := Derives.step (h,true) hpos hneg (by simp) (by simp [neg])
  simpa [guarded_resolvent C h hp hn] using hd

#print axioms CoreResolution.guarded_resolvent
#print axioms CoreResolution.guarded_clause_derivable
end CoreResolution
