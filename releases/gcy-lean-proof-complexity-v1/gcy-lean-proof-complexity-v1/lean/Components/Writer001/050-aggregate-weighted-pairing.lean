import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
/- Author: Sonny. -/
set_option autoImplicit false
namespace AggregatePairing
variable {K X : Type*} [Field K] [Fintype X]
def weighted (w : X → K) : (X → K) →ₗ[K] K :=
  ∑ i, w i • (LinearMap.proj i : (X → K) →ₗ[K] K)
theorem weighted_apply (w f : X → K) : weighted w f = ∑ i, w i*f i := by
  simp [weighted]
theorem aggregate_one (U : Submodule K (X → K)) (u v w : X → K)
    (hu : u∈U) (hzero : ∀ f∈U, weighted w f=0)
    (hnorm : weighted w (fun _ => 1)=1)
    (hid : (fun _ => (1:K))=u+v) : weighted w v=1 := by
  have h := congrArg (weighted w) hid
  rw [map_add,hzero u hu,zero_add,hnorm] at h
  exact h.symm
theorem support_intersects (v w : X → K) (h : weighted w v=1) :
    ∃ i, w i≠0 ∧ v i≠0 := by
  classical
  by_contra hn
  have hz : weighted w v=0 := by
    rw [weighted_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hw : w i=0
    · simp [hw]
    · have hv : v i=0 := by
        by_contra hvi
        exact hn ⟨i,hw,hvi⟩
      simp [hv]
  exact zero_ne_one (hz.symm.trans h)
#print axioms AggregatePairing.weighted_apply
#print axioms AggregatePairing.aggregate_one
#print axioms AggregatePairing.support_intersects
end AggregatePairing
