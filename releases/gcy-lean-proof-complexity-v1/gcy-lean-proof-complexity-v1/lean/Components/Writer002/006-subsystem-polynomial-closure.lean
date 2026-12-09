import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
/- Author: Sonny. -/
set_option autoImplicit false
noncomputable section
namespace SubsystemProjection
variable {K X Y I : Type*} [Field K] [Fintype X] [Fintype Y] [DecidableEq Y]

def pushWeights (π : X → Y) (w : X → K) (y : Y) : K :=
  ∑ x, if π x = y then w x else 0

theorem pairing (π : X → Y) (w : X → K) (f : Y → K) :
    (∑ y, pushWeights π w y * f y) = ∑ x, w x * f (π x) := by
  classical
  simp only [pushWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp [ite_mul]

theorem blocker_projects (π : X → Y) (w : X → K) (rows : I → Y → K)
    (hn : ∑ x, w x = 1)
    (hz : ∀ i, ∑ x, w x * rows i (π x) = 0) :
    (∑ y, pushWeights π w y = 1) ∧
    (∀ i, ∑ y, pushWeights π w y * rows i y = 0) := by
  constructor
  · have h := pairing π w (fun _ => 1)
    simpa [hn] using h
  · intro i
    rw [pairing]
    exact hz i

theorem identity_persists [Fintype I] (π : X → Y) (a : I → K)
    (oldRows : I → Y → K) (newRows : I → X → K)
    (hrows : ∀ i x, newRows i x = oldRows i (π x))
    (hidentity : ∀ y, ∑ i, a i * oldRows i y = 1) :
    ∀ x, ∑ i, a i * newRows i x = 1 := by
  intro x
  simp_rw [hrows]
  exact hidentity (π x)

#print axioms SubsystemProjection.pairing
#print axioms SubsystemProjection.blocker_projects
#print axioms SubsystemProjection.identity_persists
end SubsystemProjection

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

theorem row_lifts (g : I → Generator X) (extra : J → Generator (X⊕Y))
    (D : ℕ) (p : MvPolynomial X K) (hp : p∈rows g D) :
    MvPolynomial.rename Sum.inl p∈rows (extended g extra) D := by
  obtain ⟨i,m,hb,rfl⟩ := hp
  refine ⟨Sum.inl i,m.map Sum.inl,?_,?_⟩
  · simpa [extended,lift_cost] using hb
  · simp [map_mul,rename_mono,extended,lift_poly]

theorem identity_persists (g : I → Generator X) (extra : J → Generator (X⊕Y))
    (D : ℕ) (hid : (1:MvPolynomial X K)∈Submodule.span K (rows (K:=K) g D)) :
    (1:MvPolynomial (X⊕Y) K)∈Submodule.span K (rows (K:=K) (extended g extra) D) := by
  have hmap : ∀ p∈Submodule.span K (rows (K:=K) g D),
      MvPolynomial.rename Sum.inl p∈Submodule.span K (rows (K:=K) (extended g extra) D) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp => exact Submodule.subset_span (row_lifts g extra D p hp)
    | zero => simp
    | add p q hp hq ihp ihq => simpa using (Submodule.span K (rows (K:=K) (extended g extra) D)).add_mem ihp ihq
    | smul a p hp ih => simpa using (Submodule.span K (rows (K:=K) (extended g extra) D)).smul_mem a ih
  simpa using hmap 1 hid

def evalBool (p : MvPolynomial X K) (a : X → Bool) : K :=
  MvPolynomial.eval (fun x => if a x then 1 else 0) p
def Blocker [Fintype X] [DecidableEq X] (g : I → Generator X) (D : ℕ)
    (w : (X → Bool) → K) : Prop :=
  (∑ a, w a)=1 ∧ ∀ p∈rows g D, (∑ a, w a*evalBool p a)=0

theorem blockers_project [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (g : I → Generator X) (extra : J → Generator (X⊕Y)) (D : ℕ)
    (w : ((X⊕Y) → Bool) → K) (hw : Blocker (extended g extra) D w) :
    Blocker g D (SubsystemProjection.pushWeights (fun a x => a (.inl x)) w) := by
  constructor
  · have h := SubsystemProjection.pairing (fun a x => a (.inl x)) w (fun _ => 1)
    simpa [hw.1] using h
  · intro p hp
    rw [SubsystemProjection.pairing]
    have hz := hw.2 _ (row_lifts g extra D p hp)
    simpa [evalBool,MvPolynomial.eval_rename,Function.comp_def,apply_ite] using hz

theorem minimum_degree_nonincreasing (g : I → Generator X)
    (extra : J → Generator (X⊕Y))
    (h : ∃ D, (1:MvPolynomial X K)∈Submodule.span K (rows (K:=K) g D)) :
    sInf {D | (1:MvPolynomial (X⊕Y) K)∈Submodule.span K (rows (K:=K) (extended g extra) D)} ≤
    sInf {D | (1:MvPolynomial X K)∈Submodule.span K (rows (K:=K) g D)} := by
  have hs : {D | (1:MvPolynomial X K)∈Submodule.span K (rows (K:=K) g D)}.Nonempty := h
  exact Nat.sInf_le (identity_persists g extra _ (Nat.sInf_mem hs))

#print axioms PolynomialSubsystem.lift_cost
#print axioms PolynomialSubsystem.lift_poly
#print axioms PolynomialSubsystem.rename_mono
#print axioms PolynomialSubsystem.row_lifts
#print axioms PolynomialSubsystem.identity_persists
#print axioms PolynomialSubsystem.blockers_project
#print axioms PolynomialSubsystem.minimum_degree_nonincreasing
end PolynomialSubsystem
