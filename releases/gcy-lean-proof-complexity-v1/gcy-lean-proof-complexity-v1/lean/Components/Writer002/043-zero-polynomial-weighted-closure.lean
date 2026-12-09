import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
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

namespace PolynomialZeroRetraction
open PolynomialSubsystem
variable {K X F I B : Type*} [Field K]
inductive Encoding | direct | cnf
inductive Kind (I F B : Type*)
  | old : I → Kind I F B
  | freshBoolean : F → Kind I F B
  | direct : F → Kind I F B
  | short : B → Kind I F B
  | long : F → Kind I F B
def allowed (e : Encoding) : Kind I F B → Prop
  | .direct _ => e= .direct
  | .short _ => e= .cnf
  | .long _ => e= .cnf
  | _ => True
def zp : MvPolynomial (X⊕F) K →ₐ[K] MvPolynomial X K :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 0))
theorem zero_rename (p : MvPolynomial X K) : zp (F:=F) (MvPolynomial.rename Sum.inl p)=p := by
  have he : (zp (K:=K) (X:=X) (F:=F)).comp (MvPolynomial.rename Sum.inl)=
      AlgHom.id K (MvPolynomial X K) := by
    ext x
    simp [zp]
  exact congrArg (fun f => f p) he

theorem zero_fresh (j : F) : (zp (K:=K) (X:=X)) (MvPolynomial.X (.inr j))=0 := by
  simp [zp]

def gen (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) : Kind I F B → MvPolynomial (X⊕F) K
  | .old i => MvPolynomial.rename Sum.inl (poly (g i))
  | .freshBoolean j => MvPolynomial.X (.inr j)*MvPolynomial.X (.inr j)-MvPolynomial.X (.inr j)
  | .direct j => MvPolynomial.X (.inr j)-MvPolynomial.rename Sum.inl (poly (g (selected j)))
  | .short b => MvPolynomial.X (.inr (owner b))*(1-MvPolynomial.rename Sum.inl (literal (inputs b)))
  | .long j => (1-MvPolynomial.X (.inr j))*MvPolynomial.rename Sum.inl (poly (g (selected j)))
def charge (g : I → Generator X) (selected : F → I) : Kind I F B → ℕ
  | .old i => cost (g i)
  | .freshBoolean _ => 2
  | .direct j => max 1 (cost (g (selected j)))
  | .short _ => 2
  | .long j => 1+cost (g (selected j))
def extRows (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (D : ℕ) : Set (MvPolynomial (X⊕F) K) :=
  {p | ∃ (m : List (X⊕F)) (k : Kind I F B), allowed e k ∧
    m.length+charge g selected k≤D ∧ p=mono m*gen g selected owner inputs k}

theorem zero_mono (m : List (X⊕F)) :
    zp (mono (K:=K) m)=0 ∨ ∃ xs : List X,
      xs.length≤m.length ∧ zp (mono (K:=K) m)=mono xs := by
  induction m with
  | nil => exact Or.inr ⟨[],le_rfl,by simp [mono]⟩
  | cons a m ih =>
    cases a with
    | inr j => exact Or.inl (by simp [mono,zp])
    | inl x =>
      rcases ih with hz | ⟨xs,hlen,he⟩
      · exact Or.inl (by simpa [mono,zp] using congrArg (fun p => MvPolynomial.X x*p) hz)
      · refine Or.inr ⟨x::xs,Nat.succ_le_succ hlen,?_⟩
        simpa [mono,zp] using congrArg (fun p => MvPolynomial.X x*p) he

theorem row_projects (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (D : ℕ) (p : MvPolynomial (X⊕F) K)
    (hp : p∈extRows g selected owner inputs e D) :
    zp p∈Submodule.span K (rows (K:=K) g D) := by
  obtain ⟨m,k,hallowed,hb,rfl⟩ := hp
  rcases zero_mono (K:=K) m with hz | ⟨xs,hlen,he⟩
  · simp [map_mul,hz]
  · rw [map_mul,he]
    cases k with
    | old i =>
      rw [gen,zero_rename]
      exact Submodule.subset_span ⟨i,xs,by simp [charge] at hb; omega,rfl⟩
    | freshBoolean j => simp [gen,zp]
    | short b => simp [gen,zp]
    | direct j =>
      have hr : (mono xs*poly (g (selected j)) : MvPolynomial X K)∈Submodule.span K (rows (K:=K) g D) :=
        Submodule.subset_span ⟨selected j,xs,by simp [charge] at hb; omega,rfl⟩
      simpa [gen,zero_fresh,zero_rename,mul_neg] using (Submodule.span K (rows (K:=K) g D)).neg_mem hr
    | long j =>
      have hr : (mono xs*poly (g (selected j)) : MvPolynomial X K)∈Submodule.span K (rows (K:=K) g D) :=
        Submodule.subset_span ⟨selected j,xs,by simp [charge] at hb; omega,rfl⟩
      simpa [gen,zero_fresh,zero_rename] using hr

theorem span_projects (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (D : ℕ) (p : MvPolynomial (X⊕F) K)
    (hp : p∈Submodule.span K (extRows g selected owner inputs e D)) :
    zp p∈Submodule.span K (rows (K:=K) g D) := by
  induction hp using Submodule.span_induction with
  | mem p hp => exact row_projects g selected owner inputs e D p hp
  | zero => simp
  | add p q hp hq ihp ihq => simpa using (Submodule.span K (rows (K:=K) g D)).add_mem ihp ihq
  | smul a p hp ih => simpa using (Submodule.span K (rows (K:=K) g D)).smul_mem a ih

theorem old_row_lifts (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (D : ℕ) (p : MvPolynomial X K)
    (hp : p∈rows g D) :
    MvPolynomial.rename Sum.inl p∈extRows g selected owner inputs e D := by
  obtain ⟨i,m,hb,rfl⟩ := hp
  refine ⟨m.map Sum.inl,.old i,True.intro,?_,?_⟩
  · simpa [charge] using hb
  · simp [map_mul,rename_mono,gen]

theorem identity_iff (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (D : ℕ) :
    (1:MvPolynomial (X⊕F) K)∈Submodule.span K (extRows g selected owner inputs e D) ↔
    (1:MvPolynomial X K)∈Submodule.span K (rows (K:=K) g D) := by
  constructor
  · intro hp
    simpa using span_projects g selected owner inputs e D 1 hp
  · intro hp
    have hmap : ∀ p : MvPolynomial X K, p∈Submodule.span K (rows (K:=K) g D) →
        MvPolynomial.rename Sum.inl p∈Submodule.span K (extRows g selected owner inputs e D) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp => exact Submodule.subset_span (old_row_lifts g selected owner inputs e D p hp)
      | zero => simp
      | add p q hp hq ihp ihq => simpa using (Submodule.span K (extRows (K:=K) g selected owner inputs e D)).add_mem ihp ihq
      | smul a p hp ih => simpa using (Submodule.span K (extRows (K:=K) g selected owner inputs e D)).smul_mem a ih
    simpa using hmap 1 hp

theorem blocker_lifts (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (D : ℕ)
    (ell : MvPolynomial X K →ₗ[K] K) (hn : ell 1=1)
    (hz : ∀ p∈Submodule.span K (rows (K:=K) g D), ell p=0) :
    (ell.comp (zp (F:=F)).toLinearMap) 1=1 ∧
    ∀ p∈Submodule.span K (extRows g selected owner inputs e D), (ell.comp (zp (F:=F)).toLinearMap) p=0 := by
  refine ⟨by simpa using hn,?_⟩
  intro p hp
  exact hz _ (span_projects g selected owner inputs e D p hp)

theorem degree_sets_equal (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) :
    {D | (1:MvPolynomial (X⊕F) K)∈Submodule.span K (extRows g selected owner inputs e D)}=
    {D | (1:MvPolynomial X K)∈Submodule.span K (rows (K:=K) g D)} := by
  ext D
  exact identity_iff g selected owner inputs e D

#print axioms PolynomialSubsystem.lift_cost
#print axioms PolynomialSubsystem.lift_poly
#print axioms PolynomialSubsystem.rename_mono
#print axioms PolynomialZeroRetraction.zero_rename
#print axioms PolynomialZeroRetraction.zero_fresh
#print axioms PolynomialZeroRetraction.zero_mono
#print axioms PolynomialZeroRetraction.row_projects
#print axioms PolynomialZeroRetraction.span_projects
#print axioms PolynomialZeroRetraction.old_row_lifts
#print axioms PolynomialZeroRetraction.identity_iff
#print axioms PolynomialZeroRetraction.blocker_lifts
#print axioms PolynomialZeroRetraction.degree_sets_equal

def allocation (S Q : ℕ) : Kind I F B → ℕ
  | .old _ => S
  | _ => Q
def weightedRows (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (S Q : ℕ) : Set (MvPolynomial (X⊕F) K) :=
  {p | ∃ (m : List (X⊕F)) (k : Kind I F B), allowed e k ∧
    m.length+charge g selected k≤allocation S Q k ∧ p=mono m*gen g selected owner inputs k}

theorem weighted_row_projects (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (S Q : ℕ)
    (hd : e= .direct → Q≤S) (hc : e= .cnf → Q≤S+1)
    (p : MvPolynomial (X⊕F) K) (hp : p∈weightedRows g selected owner inputs e S Q) :
    zp p∈Submodule.span K (rows (K:=K) g S) := by
  obtain ⟨m,k,hallowed,hb,rfl⟩ := hp
  rcases zero_mono (K:=K) m with hz | ⟨xs,hlen,he⟩
  · simp [map_mul,hz]
  · rw [map_mul,he]
    cases k with
    | old i =>
      rw [gen,zero_rename]
      exact Submodule.subset_span ⟨i,xs,by simp [charge,allocation] at hb; omega,rfl⟩
    | freshBoolean j => simp [gen,zp]
    | short b => simp [gen,zp]
    | direct j =>
      have hQS := hd hallowed
      have hr : (mono xs*poly (g (selected j)) : MvPolynomial X K)∈Submodule.span K (rows (K:=K) g S) :=
        Submodule.subset_span ⟨selected j,xs,by simp [charge,allocation] at hb; omega,rfl⟩
      simpa [gen,zero_fresh,zero_rename,mul_neg] using (Submodule.span K (rows (K:=K) g S)).neg_mem hr
    | long j =>
      have hQS := hc hallowed
      have hr : (mono xs*poly (g (selected j)) : MvPolynomial X K)∈Submodule.span K (rows (K:=K) g S) :=
        Submodule.subset_span ⟨selected j,xs,by simp [charge,allocation] at hb; omega,rfl⟩
      simpa [gen,zero_fresh,zero_rename] using hr

theorem weighted_span_projects (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (e : Encoding) (S Q : ℕ)
    (hd : e= .direct → Q≤S) (hc : e= .cnf → Q≤S+1)
    (p : MvPolynomial (X⊕F) K) (hp : p∈Submodule.span K (weightedRows g selected owner inputs e S Q)) :
    zp p∈Submodule.span K (rows (K:=K) g S) := by
  induction hp using Submodule.span_induction with
  | mem p hp => exact weighted_row_projects g selected owner inputs e S Q hd hc p hp
  | zero => simp
  | add p q hp hq ihp ihq => simpa using (Submodule.span K (rows (K:=K) g S)).add_mem ihp ihq
  | smul a p hp ih => simpa using (Submodule.span K (rows (K:=K) g S)).smul_mem a ih

theorem cnf_weighted_blocker (g : I → Generator X) (selected : F → I) (owner : B → F)
    (inputs : B → X×Bool) (S : ℕ) (ell : MvPolynomial X K →ₗ[K] K) (hn : ell 1=1)
    (hz : ∀ p∈Submodule.span K (rows (K:=K) g S), ell p=0) :
    (ell.comp (zp (F:=F)).toLinearMap) 1=1 ∧
    ∀ p∈Submodule.span K (weightedRows g selected owner inputs .cnf S (S+1)),
      (ell.comp (zp (F:=F)).toLinearMap) p=0 := by
  refine ⟨by simpa using hn,?_⟩
  intro p hp
  exact hz _ (weighted_span_projects g selected owner inputs .cnf S (S+1)
    (by intro h; cases h) (by intro h; exact le_rfl) p hp)

#print axioms PolynomialZeroRetraction.weighted_row_projects
#print axioms PolynomialZeroRetraction.weighted_span_projects
#print axioms PolynomialZeroRetraction.cnf_weighted_blocker

end PolynomialZeroRetraction
