import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace RawSubstitution
inductive Formula (A : Type*)
  | atom : A → Formula A
  | neg : Formula A → Formula A
  | disj (n : ℕ) : (Fin n → Formula A) → Formula A
  | count (modulus residue n : ℕ) : (Fin n → Formula A) → Formula A

def size {A : Type*} : Formula A → ℕ
  | .atom _ => 1
  | .neg f => 1 + size f
  | .disj _ fs => 1 + ∑ i, size (fs i)
  | .count _ _ _ fs => 1 + ∑ i, size (fs i)

def depth {A : Type*} : Bool → Formula A → ℕ
  | _, .atom _ => 0
  | _, .neg f => 1 + depth false f
  | b, .disj _ fs => (if b then 0 else 1) + Finset.univ.sup (fun i => depth true (fs i))
  | _, .count _ _ _ fs => 1 + Finset.univ.sup (fun i => depth false (fs i))

def subst {A B : Type*} (σ : A → Formula B) : Formula A → Formula B
  | .atom a => σ a
  | .neg f => .neg (subst σ f)
  | .disj n fs => .disj n (fun i => subst σ (fs i))
  | .count p r n fs => .count p r n (fun i => subst σ (fs i))

theorem size_preserved {A B : Type*} (σ : A → Formula B)
    (hσ : ∀ a, size (σ a) = 1) (f : Formula A) : size (subst σ f) = size f := by
  induction f with
  | atom a => exact hσ a
  | neg f ih => simp [subst,size,ih]
  | disj n fs ih => simp [subst,size,ih]
  | count p r n fs ih => simp [subst,size,ih]

theorem depth_increases_at_most_one {A B : Type*} (σ : A → Formula B)
    (hσ : ∀ a b, depth b (σ a) ≤ 1) (f : Formula A) (b : Bool) :
    depth b (subst σ f) ≤ depth b f + 1 := by
  induction f generalizing b with
  | atom a => simpa [subst,depth] using hσ a b
  | neg f ih => simpa [subst,depth,Nat.add_assoc] using Nat.add_le_add_left (ih false) 1
  | disj n fs ih =>
    have hs : Finset.univ.sup (fun i => depth true (subst σ (fs i))) ≤
        Finset.univ.sup (fun i => depth true (fs i)) + 1 := by
      apply Finset.sup_le
      intro i hi
      exact Nat.le_trans (ih i true) (Nat.add_le_add_right (Finset.le_sup (f := fun j => depth true (fs j)) hi) 1)
    simp only [subst,depth]
    omega
  | count p r n fs ih =>
    have hs : Finset.univ.sup (fun i => depth false (subst σ (fs i))) ≤
        Finset.univ.sup (fun i => depth false (fs i)) + 1 := by
      apply Finset.sup_le
      intro i hi
      exact Nat.le_trans (ih i false) (Nat.add_le_add_right (Finset.le_sup (f := fun j => depth false (fs j)) hi) 1)
    simp only [subst,depth]
    omega

theorem nullary_count_size_depth {A : Type*} (p r : ℕ) (b : Bool) :
    size (Formula.count p r 0 (fun i => Fin.elim0 i) : Formula A) = 1 ∧
    depth b (Formula.count p r 0 (fun i => Fin.elim0 i) : Formula A) = 1 := by
  simp [size,depth]

#print axioms RawSubstitution.size_preserved
#print axioms RawSubstitution.depth_increases_at_most_one
#print axioms RawSubstitution.nullary_count_size_depth
end RawSubstitution
