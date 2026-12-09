-- Author: Sonny.
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/- The Protocol. The degree cutoff D and complete legal row inventory are encoded by rowMapT.
   iota embeds old polynomials; rowMapT combines full extended rows.
   These are not the old/fresh column blocks sometimes called A and B. -/
set_option autoImplicit false
namespace ENSCancellation

variable {K X Y Z : Type} [Field K]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module K X] [Module K Y] [Module K Z]

def cancellationSpace (iota : X →ₗ[K] Y) (rowMapT : Z →ₗ[K] Y) : Submodule K X :=
  (LinearMap.range rowMapT).comap iota

def quotientObstruction (iota : X →ₗ[K] Y) (rowMapT : Z →ₗ[K] Y) :
    X →ₗ[K] Y ⧸ LinearMap.range rowMapT :=
  (LinearMap.range rowMapT).mkQ.comp iota

theorem member_iff_certificate (iota : X →ₗ[K] Y) (rowMapT : Z →ₗ[K] Y) (x : X) :
    x ∈ cancellationSpace iota rowMapT ↔ ∃ z, rowMapT z = iota x := by
  rfl

theorem cancellation_eq_quotient_kernel (iota : X →ₗ[K] Y) (rowMapT : Z →ₗ[K] Y) :
    cancellationSpace iota rowMapT = LinearMap.ker (quotientObstruction iota rowMapT) := by
  unfold quotientObstruction
  rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rfl

theorem member_iff_quotient_zero (iota : X →ₗ[K] Y) (rowMapT : Z →ₗ[K] Y) (x : X) :
    x ∈ cancellationSpace iota rowMapT ↔ quotientObstruction iota rowMapT x = 0 := by
  rw [cancellation_eq_quotient_kernel]
  rfl

/-- This identifies the old-vector image with the intersection, even without injectivity. -/
theorem image_eq_intersection (iota : X →ₗ[K] Y) (rowMapT : Z →ₗ[K] Y) :
    (cancellationSpace iota rowMapT).map iota = LinearMap.range iota ⊓ LinearMap.range rowMapT := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,hx⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,hx,rfl⟩

/-- Algebraic dual separation; finite-dimensional matrix spaces are a special case. -/
theorem member_iff_annihilators (iota : X →ₗ[K] Y) (rowMapT : Z →ₗ[K] Y) (x : X) :
    x ∈ cancellationSpace iota rowMapT ↔
      ∀ ell : Y →ₗ[K] K, (∀ z, ell (rowMapT z) = 0) → ell (iota x) = 0 := by
  change iota x ∈ LinearMap.range rowMapT ↔ _
  constructor
  · rintro ⟨z,hz⟩ ell hell
    rw [← hz]
    exact hell z
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro ell hell
    apply h ell
    intro z
    exact (Submodule.mem_dualAnnihilator ell).mp hell (rowMapT z) ⟨z,rfl⟩

theorem nonmember_iff_separator (iota : X →ₗ[K] Y) (rowMapT : Z →ₗ[K] Y) (x : X) :
    x ∉ cancellationSpace iota rowMapT ↔
      ∃ ell : Y →ₗ[K] K, (∀ z, ell (rowMapT z) = 0) ∧ ell (iota x) ≠ 0 := by
  classical
  rw [member_iff_annihilators]
  push_neg
  rfl

/-- Separate notation: oldPart and freshPart are the two column blocks of a fixed system. -/
theorem fixed_old_extends_iff (oldPart : X →ₗ[K] Y) (freshPart : Z →ₗ[K] Y) (x : X) :
    (∃ z, oldPart x + freshPart z = 0) ↔ oldPart x ∈ LinearMap.range freshPart := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨-z,?_⟩
    rw [map_neg]
    apply neg_eq_iff_add_eq_zero.mpr
    simpa only [add_comm] using hz
  · rintro ⟨z,hz⟩
    refine ⟨-z,?_⟩
    rw [map_neg, hz, add_neg_cancel]

abbrev F2 := ZMod 2

def oldEmbedding : F2 →ₗ[F2] (F2 × F2) where
  toFun x := (x,0)
  map_add' x y := by simp
  map_smul' c x := by simp

def twoRows : (F2 × F2) →ₗ[F2] (F2 × F2) where
  toFun z := (z.1,z.1+z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp [smul_add]

theorem individual_rows_have_fresh_part :
    (twoRows (1,0)).2 ≠ 0 ∧ (twoRows (0,1)).2 ≠ 0 := by
  norm_num [twoRows]

theorem two_rows_cancel_fresh : twoRows (1,1) = oldEmbedding 1 := by
  ext <;> norm_num [twoRows,oldEmbedding]

theorem one_in_cancellation : (1 : F2) ∈ cancellationSpace oldEmbedding twoRows := by
  apply (member_iff_certificate oldEmbedding twoRows 1).mpr
  exact ⟨(1,1),two_rows_cancel_fresh⟩

/-- Each argument is local, but the full block has n distinct old-bit ancestors. -/
def singletonArgumentUnion (n : Nat) : Finset Nat :=
  (Finset.range n).biUnion (fun j => {j})

theorem singleton_argument_union (n : Nat) : singletonArgumentUnion n = Finset.range n := by
  ext j
  simp [singletonArgumentUnion]

theorem local_arguments_global_block (n : Nat) :
    (∀ j ∈ Finset.range n, ({j} : Finset Nat).card = 1) ∧
    (singletonArgumentUnion n).card = n := by
  constructor
  · intro j hj; simp
  · rw [singleton_argument_union, Finset.card_range]

#print axioms member_iff_certificate
#print axioms cancellation_eq_quotient_kernel
#print axioms member_iff_quotient_zero
#print axioms image_eq_intersection
#print axioms member_iff_annihilators
#print axioms nonmember_iff_separator
#print axioms fixed_old_extends_iff
#print axioms individual_rows_have_fresh_part
#print axioms two_rows_cancel_fresh
#print axioms one_in_cancellation
#print axioms singleton_argument_union
#print axioms local_arguments_global_block
end ENSCancellation
