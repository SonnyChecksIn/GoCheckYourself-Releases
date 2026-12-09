import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace AlphabetFormula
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

theorem size_preserved {A B : Type*} (ρ : A → B) (f : Formula A) :
    size (subst (fun a => Formula.atom (ρ a)) f) = size f := by
  induction f with
  | atom a => rfl
  | neg f ih => simp [subst,size,ih]
  | disj n fs ih => simp [subst,size,ih]
  | count p r n fs ih => simp [subst,size,ih]

theorem depth_preserved {A B : Type*} (ρ : A → B) (f : Formula A) (b : Bool) :
    depth b (subst (fun a => Formula.atom (ρ a)) f) = depth b f := by
  induction f generalizing b with
  | atom a => rfl
  | neg f ih => simp [subst,depth,ih]
  | disj n fs ih => simp [subst,depth,ih]
  | count p r n fs ih => simp [subst,depth,ih]

def AllAtoms {A : Type*} (P : A → Prop) : Formula A → Prop
  | .atom a => P a
  | .neg f => AllAtoms P f
  | .disj _ fs => ∀ i, AllAtoms P (fs i)
  | .count _ _ _ fs => ∀ i, AllAtoms P (fs i)

theorem renamed_atoms {A B : Type*} (ρ : A → B) (P : B → Prop)
    (hρ : ∀ a, P (ρ a)) (f : Formula A) :
    AllAtoms P (subst (fun a => Formula.atom (ρ a)) f) := by
  induction f with
  | atom a => exact hρ a
  | neg f ih => exact ih
  | disj n fs ih => exact ih
  | count p r n fs ih => exact ih

def normalizeAtom {A : Type*} [DecidableEq A] (inputs : Finset A) (z a : A) : A :=
  if a ∈ inputs then a else z

theorem input_fixed {A : Type*} [DecidableEq A] (inputs : Finset A) (z a : A)
    (ha : a ∈ inputs) : normalizeAtom inputs z a = a := by simp [normalizeAtom,ha]

theorem normalized_atoms_are_inputs {A : Type*} [DecidableEq A]
    (inputs : Finset A) (z : A) (hz : z ∈ inputs) (f : Formula A) :
    AllAtoms (fun a => a ∈ inputs)
      (subst (fun a => Formula.atom (normalizeAtom inputs z a)) f) := by
  apply renamed_atoms
  intro a
  by_cases ha : a ∈ inputs <;> simp [normalizeAtom,ha,hz]

#print axioms AlphabetFormula.size_preserved
#print axioms AlphabetFormula.depth_preserved
#print axioms AlphabetFormula.renamed_atoms
#print axioms AlphabetFormula.input_fixed
#print axioms AlphabetFormula.normalized_atoms_are_inputs
end AlphabetFormula
