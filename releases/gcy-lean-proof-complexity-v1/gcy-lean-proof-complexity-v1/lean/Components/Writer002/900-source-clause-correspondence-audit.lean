import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
/- Author: Sonny. -/
set_option autoImplicit false
noncomputable section
namespace PolynomialSubsystem
variable {K X Y I J : Type*} [Field K]
inductive Generator (X : Type*)
  | clause : List (X×Bool) → Generator X
  | direct : X → List (X×Bool) → Generator X
  | boolean : X → Generator X
def literal (l : X×Bool) : MvPolynomial X K :=
  if l.2 then MvPolynomial.X l.1 else 1-MvPolynomial.X l.1
def poly : Generator X → MvPolynomial X K
  | .clause ls => (ls.map (fun l => 1-literal l)).prod
  | .direct y ls => MvPolynomial.X y-(ls.map literal).prod
  | .boolean x => MvPolynomial.X x*MvPolynomial.X x-MvPolynomial.X x
def cost : Generator X → ℕ
  | .clause ls => ls.length
  | .direct _ ls => max 1 ls.length
  | .boolean _ => 2
def lift (f : X → Y) : Generator X → Generator Y
  | .clause ls => .clause (ls.map (fun l => (f l.1,l.2)))
  | .direct y ls => .direct (f y) (ls.map (fun l => (f l.1,l.2)))
  | .boolean x => .boolean (f x)
def mono (m : List X) : MvPolynomial X K := (m.map MvPolynomial.X).prod
def rows (g : I → Generator X) (D : ℕ) : Set (MvPolynomial X K) :=
  {p | ∃ i m, m.length+cost (g i)≤D ∧ p=mono m*poly (g i)}
def extended (g : I → Generator X) (extra : J → Generator (X⊕Y)) :
    I⊕J → Generator (X⊕Y) := Sum.elim (fun i => lift Sum.inl (g i)) extra

theorem lift_cost (f : X → Y) (g : Generator X) : cost (lift f g)=cost g := by
  cases g <;> simp [cost,lift]
theorem lift_poly (f : X → Y) (g : Generator X) :
    poly (K:=K) (lift f g)=MvPolynomial.rename f (poly g) := by
  cases g <;> simp [poly,lift,literal,map_list_prod,List.map_map,Function.comp_def,apply_ite]
theorem rename_mono (f : X → Y) (m : List X) :
    MvPolynomial.rename f (mono (K:=K) m)=mono (m.map f) := by
  simp [mono,map_list_prod,List.map_map,Function.comp_def,apply_ite]

end PolynomialSubsystem
namespace SourceClauseCorrespondence
open PolynomialSubsystem
variable {K X F : Type*} [Field K]
def inputs (C : List (X×Bool)) : List ((X⊕F)×Bool) :=
  C.map (fun l => ((Sum.inl l.1 : X⊕F),!l.2))
def zp : MvPolynomial (X⊕F) K →ₐ[K] MvPolynomial X K :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 0))

theorem flip_literal (l : X×Bool) :
    (literal (l.1,!l.2) : MvPolynomial X K)=1-literal l := by
  obtain ⟨x,b⟩ := l
  cases b <;> simp [literal] <;> ring

theorem falsifier_is_and (C : List (X×Bool)) :
    ((inputs (F:=F) C).map literal).prod=
      MvPolynomial.rename Sum.inl (poly (K:=K) (.clause C)) := by
  rw [← lift_poly]
  simp only [poly,lift,inputs,List.map_map,Function.comp_def]
  congr 2
  funext l
  exact flip_literal (K:=K) ((Sum.inl l.1 : X⊕F),l.2)

theorem direct_is_declared (C : List (X×Bool)) (j : F) :
    poly (K:=K) (.direct ((Sum.inr j : X⊕F)) (inputs C))=
      MvPolynomial.X ((Sum.inr j : X⊕F))-MvPolynomial.rename Sum.inl (poly (.clause C)) := by
  simp only [poly,falsifier_is_and]

theorem long_is_declared (C : List (X×Bool)) (j : F) :
    poly (K:=K) (.clause (((Sum.inr j : X⊕F),true)::C.map (fun l => ((Sum.inl l.1 : X⊕F),l.2))))=
      (1-MvPolynomial.X ((Sum.inr j : X⊕F)))*MvPolynomial.rename Sum.inl (poly (.clause C)) := by
  rw [← lift_poly]
  simp [poly,lift,literal,List.map_map]

theorem binary_is_declared (l : X×Bool) (j : F) :
    poly (K:=K) (.clause [((Sum.inr j : X⊕F),false),((Sum.inl l.1 : X⊕F),!l.2)])=
      MvPolynomial.X ((Sum.inr j : X⊕F))*(1-literal ((Sum.inl l.1 : X⊕F),!l.2)) := by
  simp [poly,literal]

theorem zero_rename (p : MvPolynomial X K) : zp (F:=F) (MvPolynomial.rename Sum.inl p)=p := by
  have he : (zp (K:=K) (X:=X) (F:=F)).comp (MvPolynomial.rename Sum.inl)=
      AlgHom.id K (MvPolynomial X K) := by
    ext x
    simp [zp]
  exact congrArg (fun f => f p) he

theorem actual_zero_images (C : List (X×Bool)) (l : X×Bool) (j : F) :
    zp (poly (K:=K) (.direct ((Sum.inr j : X⊕F)) (inputs C)))= -poly (.clause C) ∧
    zp (poly (K:=K) (.clause [((Sum.inr j : X⊕F),false),((Sum.inl l.1 : X⊕F),!l.2)]))=0 ∧
    zp (poly (K:=K) (.clause (((Sum.inr j : X⊕F),true)::C.map (fun l => ((Sum.inl l.1 : X⊕F),l.2)))))=
      poly (.clause C) := by
  have hj : zp (K:=K) (X:=X) (MvPolynomial.X ((Sum.inr j : X⊕F)))=0 := by simp [zp]
  simp [direct_is_declared,long_is_declared,binary_is_declared,map_sub,map_one,
    map_mul,hj,zero_rename,zero_sub,zero_mul,sub_zero,one_mul]

theorem actual_charges (C : List (X×Bool)) (l : X×Bool) (j : F) :
    cost (.direct ((Sum.inr j : X⊕F)) (inputs (F:=F) C))=max 1 C.length ∧
    cost (.clause [((Sum.inr j : X⊕F),false),((Sum.inl l.1 : X⊕F),!l.2)])=2 ∧
    cost (.clause (((Sum.inr j : X⊕F),true)::C.map (fun l => ((Sum.inl l.1 : X⊕F),l.2))))=C.length+1 := by
  simp [cost,inputs]

#print axioms PolynomialSubsystem.lift_cost
#print axioms PolynomialSubsystem.lift_poly
#print axioms PolynomialSubsystem.rename_mono
#print axioms SourceClauseCorrespondence.flip_literal
#print axioms SourceClauseCorrespondence.falsifier_is_and
#print axioms SourceClauseCorrespondence.direct_is_declared
#print axioms SourceClauseCorrespondence.long_is_declared
#print axioms SourceClauseCorrespondence.binary_is_declared
#print axioms SourceClauseCorrespondence.zero_rename
#print axioms SourceClauseCorrespondence.actual_zero_images
#print axioms SourceClauseCorrespondence.actual_charges
end SourceClauseCorrespondence
