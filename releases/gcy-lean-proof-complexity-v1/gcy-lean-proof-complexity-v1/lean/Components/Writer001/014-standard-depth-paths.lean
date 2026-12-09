import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
namespace StandardDepth
inductive Gate | disj | neg | count
  deriving DecidableEq

def charge : Bool → List Gate → ℕ
  | _, [] => 0
  | b, .disj :: p => (if b then 0 else 1) + charge true p
  | _, .neg :: p => 1 + charge false p
  | _, .count :: p => 1 + charge false p

theorem state_bounds (p : List Gate) :
    charge true p ≤ charge false p ∧ charge false p ≤ charge true p + 1 := by
  cases p with
  | nil => simp [charge]
  | cons g p => cases g <;> simp [charge] <;> omega

theorem prefix_nondecreasing (p : List Gate) (g : Gate) (b : Bool) :
    charge b p ≤ charge b (g::p) := by
  have h := state_bounds p
  cases g <;> cases b <;> simp [charge] <;> omega

theorem retained_path_charge {p q : List Gate} (h : p.Sublist q) (b : Bool) :
    charge b p ≤ charge b q := by
  induction h generalizing b with
  | slnil => simp [charge]
  | cons a h ih => exact Nat.le_trans (ih b) (prefix_nondecreasing _ a b)
  | cons_cons a h ih =>
    cases a with
    | disj => simpa [charge] using Nat.add_le_add_left (ih true) (if b then 0 else 1)
    | neg => simpa [charge] using Nat.add_le_add_left (ih false) 1
    | count => simpa [charge] using Nat.add_le_add_left (ih false) 1

#print axioms StandardDepth.state_bounds
#print axioms StandardDepth.prefix_nondecreasing
#print axioms StandardDepth.retained_path_charge
end StandardDepth
