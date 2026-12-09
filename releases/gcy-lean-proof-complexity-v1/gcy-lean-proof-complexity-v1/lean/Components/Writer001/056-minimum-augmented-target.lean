import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ENat.Lattice
/- Author: Sonny. -/
set_option autoImplicit false
namespace AugmentedColumns
variable {K X I : Type*} [Field K]
def column (rows : I → X → K) (x : X) : (I → K)×K :=
  (fun i => rows i x,1)
def Blocker (rows : I → X → K) (S : Finset X) : Prop :=
  ∃ w : S → K, (∑ x, w x)=1 ∧ ∀ i, (∑ x, w x*rows i x)=0
def TargetSpanned (rows : I → X → K) (S : Finset X) : Prop :=
  ((0,1) : (I → K)×K) ∈ Submodule.span K (Set.range (fun x:S => column rows x))

theorem combination_iff (rows : I → X → K) (S : Finset X) (w : S → K) :
    (∑ x, w x • column rows x)=((0,1) : (I → K)×K) ↔
    (∑ x, w x)=1 ∧ ∀ i, (∑ x, w x*rows i x)=0 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have hs := congrArg Prod.snd h
      simpa [column,Prod.fst_sum,Prod.snd_sum] using hs
    · intro i
      have hf := congrArg (fun p : (I → K)×K => p.1 i) h
      simpa [column,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum] using hf
  · rintro ⟨hn,hr⟩
    apply Prod.ext
    · funext i
      simpa [column,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum] using hr i
    · simpa [column,Prod.fst_sum,Prod.snd_sum] using hn

theorem support_iff_target (rows : I → X → K) (S : Finset X) :
    Blocker rows S ↔ TargetSpanned rows S := by
  classical
  unfold Blocker TargetSpanned
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr (fun w => (combination_iff rows S w).symm)

def blockerSizes (rows : I → X → K) : Set ℕ∞ :=
  {n | ∃ S : Finset X, Blocker rows S ∧ (S.card:ℕ∞)=n}
def spanningSizes (rows : I → X → K) : Set ℕ∞ :=
  {n | ∃ S : Finset X, TargetSpanned rows S ∧ (S.card:ℕ∞)=n}
theorem smallest_target_subset (rows : I → X → K) :
    blockerSizes rows=spanningSizes rows ∧
    sInf (blockerSizes rows)=sInf (spanningSizes rows) := by
  have he : blockerSizes rows=spanningSizes rows := by
    ext n
    simp only [blockerSizes,spanningSizes,Set.mem_setOf_eq,support_iff_target]
  exact ⟨he,congrArg sInf he⟩

#print axioms AugmentedColumns.combination_iff
#print axioms AugmentedColumns.support_iff_target
#print axioms AugmentedColumns.smallest_target_subset
end AugmentedColumns
