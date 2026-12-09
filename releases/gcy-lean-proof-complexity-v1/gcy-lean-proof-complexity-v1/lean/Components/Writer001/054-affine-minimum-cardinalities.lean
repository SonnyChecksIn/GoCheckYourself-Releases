import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ENat.Lattice
/- Author: Sonny. -/
set_option autoImplicit false
namespace AffineSupport
variable {K X : Type*} [Field K]
theorem target_outside {V : Type*} [AddCommGroup V] [Module K V] (U : Submodule K V) (t : V) :
    t∉U ↔ ∃ f : V →ₗ[K] K, f t=1 ∧ ∀ u∈U, f u=0 := by
  constructor
  · intro ht
    obtain ⟨f,hft,hU⟩ := U.exists_dual_map_eq_bot_of_notMem ht inferInstance
    refine ⟨(f t)⁻¹ • f,?_,?_⟩
    · simp [hft]
    · intro u hu
      have hz : f u=0 := by
        have hm : f u∈U.map f := ⟨u,hu,rfl⟩
        rw [hU] at hm
        exact hm
      simp [hz]
  · rintro ⟨f,ht,hU⟩ hu
    exact zero_ne_one ((hU t hu).symm.trans ht)

theorem coordinate_representation {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → K) →ₗ[K] K) (v : I → K) :
    f v = ∑ i, f (Pi.single i 1)*v i := by
  have he : (∑ i, v i • Pi.single i (1:K)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← he]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [map_smul,mul_comm]

def restrict (S : Finset X) : (X → K) →ₗ[K] (S → K) where
  toFun f := fun x => f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def Supports (U : Submodule K (X → K)) (S : Finset X) : Prop :=
  ∃ w : S → K, (∑ x, w x)=1 ∧ ∀ u∈U, (∑ x, w x*u x)=0
def Hits (U : Submodule K (X → K)) (S : Finset X) : Prop :=
  ∀ u∈U, ∃ x:S, 1+u x≠0

theorem supports_iff_hits (U : Submodule K (X → K)) (S : Finset X) :
    Supports U S ↔ Hits U S := by
  classical
  constructor
  · rintro ⟨w,hn,hw⟩ u hu
    by_contra h
    have hz : ∀ x:S, 1+u x=0 := by simpa using h
    have he : ∑ x:S, w x*(1+u x)=0 := by simp [hz]
    have hd : ∑ x:S, w x*(1+u x)=(∑ x:S,w x)+(∑ x:S,w x*u x) := by
      simp [mul_add,Finset.sum_add_distrib]
    rw [hd,hn,hw u hu,add_zero] at he
    exact one_ne_zero he
  · intro hh
    have ht : (fun _ : S => (1:K)) ∉ U.map (restrict S) := by
      rintro ⟨u,hu,he⟩
      obtain ⟨x,hx⟩ := hh (-u) (U.neg_mem hu)
      have hu1 : u x=1 := congrFun he x
      apply hx
      change 1 + -u x=0
      rw [hu1,add_neg_cancel]
    obtain ⟨f,hf,hU⟩ := (target_outside (U.map (restrict S)) (fun _ => 1)).mp ht
    refine ⟨fun x => f (Pi.single x 1),?_,?_⟩
    · simpa using (coordinate_representation f (fun _ => 1)).symm.trans hf
    · intro u hu
      have hz : f (restrict S u)=0 := hU _ ⟨u,hu,rfl⟩
      rw [coordinate_representation] at hz
      exact hz

def blockerSizes (U : Submodule K (X → K)) : Set ℕ∞ :=
  {n | ∃ S : Finset X, Supports U S ∧ (S.card:ℕ∞)=n}
def hittingSizes (U : Submodule K (X → K)) : Set ℕ∞ :=
  {n | ∃ S : Finset X, Hits U S ∧ (S.card:ℕ∞)=n}

theorem cardinality_sets (U : Submodule K (X → K)) : blockerSizes U=hittingSizes U := by
  ext n
  simp only [blockerSizes,hittingSizes,Set.mem_setOf_eq,supports_iff_hits]

theorem minimum_cardinalities (U : Submodule K (X → K)) :
    sInf (blockerSizes U)=sInf (hittingSizes U) := by rw [cardinality_sets]

theorem infeasible_infinity (U : Submodule K (X → K))
    (h : ¬ ∃ S : Finset X, Supports U S) :
    sInf (blockerSizes U)=⊤ ∧ sInf (hittingSizes U)=⊤ := by
  have he : blockerSizes U=∅ := by
    ext n
    simp only [blockerSizes,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
    rintro ⟨S,hS,hn⟩
    exact h ⟨S,hS⟩
  rw [← cardinality_sets,he]
  simp

#print axioms AffineSupport.target_outside
#print axioms AffineSupport.coordinate_representation
#print axioms AffineSupport.supports_iff_hits
#print axioms AffineSupport.cardinality_sets
#print axioms AffineSupport.minimum_cardinalities
#print axioms AffineSupport.infeasible_infinity
end AffineSupport
