import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega
/- Author: Sonny. -/
set_option autoImplicit false
noncomputable section
namespace SparseColumns
variable {K I W : Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup W] [Module K W]
def supp (c : I → K) : Finset I := by classical exact Finset.univ.filter (fun i => c i≠0)
theorem mem_supp (c : I → K) (i : I) : i∈supp c ↔ c i≠0 := by
  classical
  simp [supp]
def Detects (M : (I → K) →ₗ[K] W) (s : ℕ) : Prop :=
  ∀ c, (supp c).card≤s → M c=0 → c=0
def Identifies (M : (I → K) →ₗ[K] W) (s : ℕ) : Prop :=
  ∀ a b, (supp a).card≤s → (supp b).card≤s → M a=M b → a=b
def IndependentColumns (A : I → W) (S : Finset I) : Prop :=
  ∀ c : I → K, supp c⊆S → (∑ i, c i • A i)=0 → c=0

theorem matrix_expansion (M : (I → K) →ₗ[K] W) (c : I → K) :
    M c = ∑ i, c i • M (Pi.single i 1) := by
  classical
  have he : (∑ i, c i • Pi.single i (1:K))=c := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← he]
  simp only [map_sum,map_smul]

theorem detection_columns (M : (I → K) →ₗ[K] W) (s : ℕ) :
    Detects M s ↔ ∀ S : Finset I, S.card≤s →
      IndependentColumns (K:=K) (fun i => M (Pi.single i 1)) S := by
  constructor
  · intro h S hs c hc hz
    apply h c ((Finset.card_le_card hc).trans hs)
    rwa [matrix_expansion]
  · intro h c hc hz
    exact h (supp c) hc c (Finset.Subset.refl _) (by rwa [← matrix_expansion])

theorem sub_support_bound (a b : I → K) :
    (supp (a-b)).card ≤ (supp a).card+(supp b).card := by
  classical
  have hi : supp (a-b)⊆supp a ∪ supp b := by
    intro i hi
    rw [Finset.mem_union,mem_supp,mem_supp]
    by_contra hn
    have ha : a i=0 := by simpa using (not_or.mp hn).1
    have hb : b i=0 := by simpa using (not_or.mp hn).2
    have hne := (mem_supp (a-b) i).mp hi
    exact hne (by simp [ha,hb])
  exact (Finset.card_le_card hi).trans (Finset.card_union_le _ _)

theorem sparse_difference (c : I → K) (s : ℕ) (hc : (supp c).card≤2*s) :
    ∃ a b : I → K, (supp a).card≤s ∧ (supp b).card≤s ∧ c=a-b := by
  classical
  by_cases hsmall : (supp c).card≤s
  · refine ⟨c,0,hsmall,?_,by simp⟩
    simp [supp]
  · obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq (s:=supp c) (n:=s) (by omega)
    let a : I → K := fun i => if i∈T then c i else 0
    let b : I → K := a-c
    have ha : supp a⊆T := by
      intro i hi
      by_contra hn
      exact (mem_supp a i).mp hi (by simp [a,hn])
    have hb : supp b⊆supp c \ T := by
      intro i hi
      have hbi := (mem_supp b i).mp hi
      have hni : i∉T := by
        intro ht
        exact hbi (by simp [b,a,ht])
      have hci : i∈supp c := by
        rw [mem_supp]
        intro hz
        exact hbi (by simp [b,a,hni,hz])
      exact Finset.mem_sdiff.mpr ⟨hci,hni⟩
    refine ⟨a,b,?_,?_,?_⟩
    · exact (Finset.card_le_card ha).trans_eq hcard
    · have hd := Finset.card_sdiff_of_subset hT
      have hbcard := Finset.card_le_card hb
      rw [hd,hcard] at hbcard
      omega
    · change c=a-(a-c)
      abel

theorem identification_detection (M : (I → K) →ₗ[K] W) (s : ℕ) :
    Identifies M s ↔ Detects M (2*s) := by
  constructor
  · intro h c hc hz
    obtain ⟨a,b,ha,hb,he⟩ := sparse_difference c s hc
    have hM : M a=M b := by
      rw [he,map_sub,sub_eq_zero] at hz
      exact hz
    have hab := h a b ha hb hM
    rw [he,hab,sub_self]
  · intro h a b ha hb hab
    have hd : (supp (a-b)).card≤2*s := by
      have hbnd := sub_support_bound a b
      omega
    have hz : M (a-b)=0 := by simp [map_sub,hab]
    exact sub_eq_zero.mp (h (a-b) hd hz)

theorem four_eight (M : (Fin 10 → K) →ₗ[K] W) :
    (Detects M 4 ↔ ∀ S : Finset (Fin 10), S.card≤4 →
      IndependentColumns (K:=K) (fun i => M (Pi.single i 1)) S) ∧
    (Identifies M 4 ↔ ∀ S : Finset (Fin 10), S.card≤8 →
      IndependentColumns (K:=K) (fun i => M (Pi.single i 1)) S) := by
  exact ⟨detection_columns M 4,(identification_detection M 4).trans (detection_columns M 8)⟩

#print axioms SparseColumns.mem_supp
#print axioms SparseColumns.matrix_expansion
#print axioms SparseColumns.detection_columns
#print axioms SparseColumns.sub_support_bound
#print axioms SparseColumns.sparse_difference
#print axioms SparseColumns.identification_detection
#print axioms SparseColumns.four_eight
end SparseColumns
