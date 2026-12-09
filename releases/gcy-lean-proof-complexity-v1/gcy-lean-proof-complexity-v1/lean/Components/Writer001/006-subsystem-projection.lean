import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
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
