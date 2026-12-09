import Std
namespace IntegerLadderCertificate
-- Exact integer certificate only. The mathematical interpretation is separately reviewed.
def dotI (xs ys : List Int) : Int := (xs.zipWith (fun x y => x*y) ys).sum
def unitI (N s : Nat) : List Int := (List.range N).map (fun i => if i=s then 1 else 0)
def graphI (n : Nat) (twisted : Bool) (removed : List Nat) : List (List Int) :=
 (List.range (2*n)).map (fun i => (List.range (2*n)).map (fun j =>
  let rail := if twisted then ((i+1)%(2*n)=j || (j+1)%(2*n)=i)
    else (i/n=j/n && ((i%n+1)%n=j%n || (j%n+1)%n=i%n))
  let rung := (i+n)%(2*n)=j && !(removed.contains (min i j + 1))
  if rail || rung then 1 else 0))
def applyI (a : List (List Int)) (v : List Int) : List Int := a.map (fun row => dotI row v)
def columnsAt (cols : List (List Int)) (i : Nat) : List Int := cols.map (fun c => c[i]!)
def validCertificate (n : Nat) (twisted : Bool) (removed : List Nat)
 (cols : List (List Int)) (p c : List Int) (t d qNum qDen : Int) : Prop :=
 let N := 2*n
 let a := graphI n twisted removed
 cols.length=N ∧ (∀ col ∈ cols, col.length=N) ∧ p.length=N ∧ c.length=N ∧
 0<t ∧ 0<d ∧ 0<qDen ∧ 0≤qNum ∧ qNum≤qDen ∧
 cols[0]! = unitI N (n+n/2) ∧
 (∀ k ∈ List.range (N-1), applyI a cols[k]! = cols[k+1]!) ∧
 (∀ i ∈ List.range N, t * dotI (columnsAt cols i) c = d * p[i]!) ∧
 (∀ col ∈ cols, dotI col ((unitI N 0).zipWith (fun s r => t*s-r) p)=0) ∧
 qDen * dotI p p = qNum*t*t
instance (n : Nat) (twisted : Bool) (removed : List Nat)
 (cols : List (List Int)) (p c : List Int) (t d qNum qDen : Int) :
 Decidable (validCertificate n twisted removed cols p c t d qNum qDen) := by
 unfold validCertificate
 infer_instance
end IntegerLadderCertificate
