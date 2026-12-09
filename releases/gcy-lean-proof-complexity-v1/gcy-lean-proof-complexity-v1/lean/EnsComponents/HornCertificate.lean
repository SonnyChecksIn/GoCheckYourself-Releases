import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/- Author: Sonny. Explicit topological Horn DAG ENS refutation certificate.
   All ring identities hold without Boolean reduction and specialize to GF(2).
   A gate may only name earlier vertices, by the Fin i parent types. -/
set_option autoImplicit false
namespace HornENS

inductive Gate (i : Nat) where
  | source : Gate i
  | andGate : Fin i → Fin i → Gate i

variable {K : Type} [CommRing K]

def g (x : Nat → K) (i : Nat) : K := 1 - x i

def Q (x : Nat → K) (r : Nat → Nat → K) (k : Nat) : K :=
  ∑ j ∈ Finset.range k, r k j * g x j

def E (x : Nat → K) (r : Nat → Nat → K) (k j : Nat) : K :=
  g x j * (1 - Q x r k)

def sourceRow (x : Nat → K) (gate : (i : Nat) → Gate i) (i : Nat) : K :=
  match gate i with
  | .source => g x i
  | .andGate a b => x a * x b * g x i

def repair (x : Nat → K) (r : Nat → Nat → K)
    (gate : (i : Nat) → Gate i) (i : Nat) : K :=
  match gate i with
  | .source => 0
  | .andGate a b => r (i+1) i * g x i *
      (x b * E x r i a + E x r i b)

def step (x : Nat → K) (r : Nat → Nat → K)
    (gate : (i : Nat) → Gate i) (i : Nat) : K :=
  (∑ j ∈ Finset.range i, r (i+1) j * E x r i j) -
  (∑ j ∈ Finset.range i, r i j * E x r (i+1) j) +
  r (i+1) i * (1 - Q x r i) * sourceRow x gate i + repair x r gate i

theorem source_local (u v w q : K) :
    (1-w)*(1-q) = (1-q)*u*v*(1-w) +
      (1-w)*(v*((1-u)*(1-q))+(1-v)*(1-q)) := by ring

theorem prefix_increment (x : Nat → K) (r : Nat → Nat → K) (i : Nat) :
    (∑ j ∈ Finset.range i, r (i+1) j * E x r i j) -
    (∑ j ∈ Finset.range i, r i j * E x r (i+1) j) +
    r (i+1) i * g x i * (1 - Q x r i) = Q x r (i+1) - Q x r i := by
  have hnext : Q x r (i+1) =
      (∑ j ∈ Finset.range i, r (i+1) j * g x j) + r (i+1) i * g x i := by
    exact Finset.sum_range_succ _ _
  have ha : (∑ j ∈ Finset.range i, r (i+1) j * E x r i j) =
      (∑ j ∈ Finset.range i, r (i+1) j * g x j) * (1-Q x r i) := by
    simp only [E, Finset.sum_mul, mul_assoc]
  have hb : (∑ j ∈ Finset.range i, r i j * E x r (i+1) j) =
      Q x r i * (1-Q x r (i+1)) := by
    simp only [Q, E, Finset.sum_mul, mul_assoc]
  rw [ha, hb, hnext]
  ring

theorem step_identity (x : Nat → K) (r : Nat → Nat → K)
    (gate : (i : Nat) → Gate i) (i : Nat) :
    step x r gate i = Q x r (i+1) - Q x r i := by
  have hterm : r (i+1) i * (1-Q x r i) * sourceRow x gate i + repair x r gate i =
      r (i+1) i * g x i * (1-Q x r i) := by
    cases h : gate i with
    | source => simp [sourceRow, repair, h, mul_assoc, mul_comm, mul_left_comm]
    | andGate a b =>
      simp only [sourceRow, repair, h, E, g]
      ring
  unfold step
  rw [add_assoc, hterm]
  exact prefix_increment x r i

theorem prefix_telescope (q : Nat → K) (n : Nat) :
    (∑ i ∈ Finset.range n, (q (i+1)-q i)) = q n - q 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Explicit sum of source and legal full-block companion multiples is 1. -/
theorem assembled_certificate (x : Nat → K) (r : Nat → Nat → K)
    (gate : (i : Nat) → Gate i) (n : Nat) :
    (∑ i ∈ Finset.range (n+1), step x r gate i) +
      E x r (n+1) n + x n * (1-Q x r (n+1)) = 1 := by
  simp_rw [step_identity]
  rw [prefix_telescope]
  simp only [Q, Finset.range_zero, Finset.sum_empty, sub_zero, E, g]
  ring

/-- Both parents referenced by an internal repair are in the prior prefix. -/
theorem repair_legal (i : Nat) (a b : Fin i) :
    (a.val ∈ Finset.range i) ∧ (b.val ∈ Finset.range i) := by
  exact ⟨Finset.mem_range.mpr a.isLt, Finset.mem_range.mpr b.isLt⟩

/-- A member of the previous prefix is also a member of the new full block. -/
theorem prefix_legal (i j : Nat) (h : j ∈ Finset.range i) :
    j ∈ Finset.range (i+1) := by
  simp only [Finset.mem_range] at *
  omega

/-- A legal pair block has nonunique selectors, even on Boolean input. -/
theorem inactive_selector_counterexample :
    let a : ZMod 2 := 0
    let r1 : ZMod 2 := 1
    let r2 : ZMod 2 := 1
    a*(1-(r1*a+r2*(1-a))) = 0 ∧
    (1-a)*(1-(r1*a+r2*(1-a))) = 0 ∧ r1 ≠ a := by
  norm_num

#print axioms source_local
#print axioms prefix_increment
#print axioms step_identity
#print axioms prefix_telescope
#print axioms assembled_certificate
#print axioms repair_legal
#print axioms prefix_legal
#print axioms inactive_selector_counterexample
end HornENS

