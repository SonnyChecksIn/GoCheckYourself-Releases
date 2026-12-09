import RootHeatV2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Pi

                                                                                        
set_option autoImplicit false
open scoped BigOperators
namespace RootRefinementV2
open RootHeatV2
abbrev V (d : Nat) := Fin d → Real
abbrev Leaf (d : Nat) := Bool × V d

def contribution {d : Nat} (x : Leaf d) : V d := if x.1 then x.2 else 0
def rootSum {d : Nat} (L : List (Leaf d)) : V d := (L.map contribution).sum

inductive Split {d : Nat} : List (Leaf d) → List (Leaf d) → Prop
  | node (pre post : List (Leaf d)) (b : Bool) (p q : V d) :
      Split (pre++(b,p+q)::post) (pre++(b,p)::(b,q)::post)

inductive Refines {d : Nat} : List (Leaf d) → List (Leaf d) → Prop
  | refl (L : List (Leaf d)) : Refines L L
  | step {L M N : List (Leaf d)} : Split L M → Refines M N → Refines L N

theorem split_root {d : Nat} {L M : List (Leaf d)} (h : Split L M) : rootSum L=rootSum M := by
  cases h with
  | node pre post b p q =>
    cases b <;> simp [rootSum,contribution,List.sum_append,add_assoc]

theorem refinement_root {d : Nat} {L M : List (Leaf d)} (h : Refines L M) :
    rootSum L=rootSum M := by
  induction h with
  | refl L => rfl
  | step hs hr ih => exact (split_root hs).trans ih

def roots {d : Nat} (L : List (Leaf d)) : Finset (Fin L.length) :=
  Finset.univ.filter (fun i => (L.get i).1=true)

theorem root_as_subset {d : Nat} (L : List (Leaf d)) :
    rootSum L=∑ i ∈ roots L, (L.get i).2 := by
  unfold rootSum roots
  rw [← Fin.sum_univ_fun_getElem L contribution]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

theorem root_as_coordinate_subset {d : Nat} (L : List (Leaf d)) :
    rootSum L=(fun j => ∑ i ∈ roots L, (L.get i).2 j) := by
  rw [root_as_subset]
  funext j
  simp

theorem refinement_heat_lower {d : Nat} {L M : List (Leaf d)}
    (h : Refines L M) (hn : 0<M.length) (hshell : (9:Real)/4≤sqNorm (rootSum L)) :
    9/(4*(M.length:Real))≤∑ i : Fin M.length, sqNorm (M.get i).2 := by
  have hr := refinement_root h
  rw [hr,root_as_coordinate_subset] at hshell
  exact shell_heat_lower M.length d (roots M) (fun i => (M.get i).2) hn hshell

#print axioms split_root
#print axioms refinement_root
#print axioms root_as_subset
#print axioms root_as_coordinate_subset
#print axioms refinement_heat_lower
end RootRefinementV2
