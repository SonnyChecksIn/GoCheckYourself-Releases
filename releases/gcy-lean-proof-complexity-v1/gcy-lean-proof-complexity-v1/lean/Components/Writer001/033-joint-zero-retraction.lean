import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
open scoped BigOperators
namespace ZeroRetraction
variable {K V J I L : Type*} [Field K]
abbrev Old (V : Type*) := V → Bool
abbrev Ext (V J : Type*) := Old V × (J → Bool)
def bit (b : Bool) : K := if b then 1 else 0
def mono {X : Type*} (m : Finset X) (x : X → Bool) : K := ∏ v ∈ m, bit (x v)
def extMono (m : Finset V) (n : Finset J) (a : Ext V J) : K := mono m a.1 * mono n a.2
def oldRow (P : I → Old V → K) (i : I) (m : Finset V) : Old V → K :=
  fun x => mono m x * P i x

def zeroMap : (Ext V J → K) →ₗ[K] (Old V → K) where
  toFun f := fun x => f (x,fun _ => false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def liftMap : (Old V → K) →ₗ[K] (Ext V J → K) where
  toFun f := fun a => f a.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

inductive SourceRow (P : I → Old V → K) (width : I → ℕ) (S : ℕ) : (Old V → K) → Prop
  | mk (i : I) (m : Finset V) : m.card + width i ≤ S → SourceRow P width S (oldRow P i m)

def sourceSpace (P : I → Old V → K) (width : I → ℕ) (S : ℕ) : Submodule K (Old V → K) :=
  Submodule.span K {f | SourceRow P width S f}

inductive Encoding | direct | cnf

inductive ExtendedRow (enc : Encoding) (P : I → Old V → K) (width : I → ℕ)
    (selected : J → I) (input : J → L → Old V → K) (S Q : ℕ) : (Ext V J → K) → Prop
  | source (i : I) (m : Finset V) (n : Finset J) :
      m.card + n.card + width i ≤ S →
      ExtendedRow enc P width selected input S Q (fun a => extMono m n a * P i a.1)
  | direct (j : J) (m : Finset V) (n : Finset J) : enc = .direct →
      m.card + n.card + width (selected j) ≤ Q →
      ExtendedRow enc P width selected input S Q
        (fun a => extMono m n a * (bit (a.2 j) - P (selected j) a.1))
  | binary (j : J) (l : L) (m : Finset V) (n : Finset J) : enc = .cnf →
      m.card + n.card + 2 ≤ Q →
      ExtendedRow enc P width selected input S Q
        (fun a => extMono m n a * (bit (a.2 j) * (1-input j l a.1)))
  | long (j : J) (m : Finset V) (n : Finset J) : enc = .cnf →
      m.card + n.card + width (selected j) + 1 ≤ Q →
      ExtendedRow enc P width selected input S Q
        (fun a => extMono m n a * ((1-bit (a.2 j)) * P (selected j) a.1))

def extendedSpace (enc : Encoding) (P : I → Old V → K) (width : I → ℕ)
    (selected : J → I) (input : J → L → Old V → K) (S Q : ℕ) : Submodule K (Ext V J → K) :=
  Submodule.span K {f | ExtendedRow enc P width selected input S Q f}

theorem mono_zero {X : Type*} [DecidableEq X] (n : Finset X) :
    mono n (fun _ => false) = (if n = ∅ then (1 : K) else 0) := by
  classical
  by_cases hn : n = ∅
  · simp [hn,mono]
  · rw [if_neg hn]
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    exact Finset.prod_eq_zero hj (by rfl)

theorem row_maps (enc : Encoding) (P : I → Old V → K) (width : I → ℕ)
    (selected : J → I) (input : J → L → Old V → K) (S Q : ℕ)
    (hD : enc = .direct → Q ≤ S) (hC : enc = .cnf → Q ≤ S+1)
    {f : Ext V J → K} (hf : ExtendedRow enc P width selected input S Q f) :
    zeroMap f ∈ sourceSpace P width S := by
  classical
  cases hf with
  | source i m n hdeg =>
    by_cases hn : n = ∅
    · subst n
      have hrow : oldRow P i m ∈ sourceSpace P width S :=
        Submodule.subset_span (SourceRow.mk i m (by simpa using hdeg))
      have heq : zeroMap (fun a : Ext V J => extMono m ∅ a * P i a.1) = oldRow P i m := by
        ext x
        simp [zeroMap,extMono,mono_zero,oldRow]
      rw [heq]
      exact hrow
    · have heq : zeroMap (fun a : Ext V J => extMono m n a * P i a.1) = 0 := by
        ext x
        simp [zeroMap,extMono,mono_zero,hn]
      rw [heq]
      exact Submodule.zero_mem _
  | direct j m n henc hdeg =>
    by_cases hn : n = ∅
    · subst n
      have hq := hD henc
      have hb : m.card + width (selected j) ≤ S := by simp at hdeg; omega
      have hrow : oldRow P (selected j) m ∈ sourceSpace P width S :=
        Submodule.subset_span (SourceRow.mk (selected j) m hb)
      have heq : zeroMap (fun a : Ext V J => extMono m ∅ a * (bit (a.2 j) - P (selected j) a.1)) = -oldRow P (selected j) m := by
        ext x
        simp [zeroMap,extMono,mono_zero,oldRow,bit,mul_neg]
      rw [heq]
      exact (sourceSpace P width S).neg_mem hrow
    · have heq : zeroMap (fun a : Ext V J => extMono m n a * (bit (a.2 j) - P (selected j) a.1)) = 0 := by
        ext x
        simp [zeroMap,extMono,mono_zero,hn]
      rw [heq]
      exact Submodule.zero_mem _
  | binary j l m n henc hdeg =>
    have heq : zeroMap (fun a : Ext V J => extMono m n a * (bit (a.2 j) * (1-input j l a.1))) = 0 := by
      ext x
      simp [zeroMap,bit]
    rw [heq]
    exact Submodule.zero_mem _
  | long j m n henc hdeg =>
    by_cases hn : n = ∅
    · subst n
      have hq := hC henc
      have hb : m.card + width (selected j) ≤ S := by simp at hdeg; omega
      have hrow : oldRow P (selected j) m ∈ sourceSpace P width S :=
        Submodule.subset_span (SourceRow.mk (selected j) m hb)
      have heq : zeroMap (fun a : Ext V J => extMono m ∅ a * ((1-bit (a.2 j)) * P (selected j) a.1)) = oldRow P (selected j) m := by
        ext x
        simp [zeroMap,extMono,mono_zero,oldRow,bit]
      rw [heq]
      exact hrow
    · have heq : zeroMap (fun a : Ext V J => extMono m n a * ((1-bit (a.2 j)) * P (selected j) a.1)) = 0 := by
        ext x
        simp [zeroMap,extMono,mono_zero,hn]
      rw [heq]
      exact Submodule.zero_mem _

theorem old_row_lifts (enc : Encoding) (P : I → Old V → K) (width : I → ℕ)
    (selected : J → I) (input : J → L → Old V → K) (S Q : ℕ)
    {f : Old V → K} (hf : SourceRow P width S f) :
    liftMap f ∈ extendedSpace enc P width selected input S Q := by
  cases hf with
  | mk i m hdeg =>
    have hrow : (fun a : Ext V J => extMono m ∅ a * P i a.1) ∈
        extendedSpace enc P width selected input S Q :=
      Submodule.subset_span (ExtendedRow.source i m ∅ (by simpa using hdeg))
    simpa [liftMap,extMono,mono,oldRow] using hrow

theorem certificate_iff (enc : Encoding) (P : I → Old V → K) (width : I → ℕ)
    (selected : J → I) (input : J → L → Old V → K) (S Q : ℕ)
    (hD : enc = .direct → Q ≤ S) (hC : enc = .cnf → Q ≤ S+1) :
    (fun _ => (1 : K)) ∈ extendedSpace enc P width selected input S Q ↔
    (fun _ => (1 : K)) ∈ sourceSpace P width S := by
  have hz : extendedSpace enc P width selected input S Q ≤ (sourceSpace P width S).comap zeroMap :=
    Submodule.span_le.mpr (fun f hf => row_maps enc P width selected input S Q hD hC hf)
  have hl : sourceSpace P width S ≤ (extendedSpace enc P width selected input S Q).comap liftMap :=
    Submodule.span_le.mpr (fun f hf => old_row_lifts enc P width selected input S Q hf)
  constructor
  · intro h
    have hh := hz h
    change (fun _ => (1 : K)) ∈ sourceSpace P width S at hh
    exact hh
  · intro h
    have hh := hl h
    change (fun _ => (1 : K)) ∈ extendedSpace enc P width selected input S Q at hh
    exact hh

theorem ordinary_budget (enc : Encoding) (P : I → Old V → K) (width : I → ℕ)
    (selected : J → I) (input : J → L → Old V → K) (D : ℕ) :
    (fun _ => (1 : K)) ∈ extendedSpace enc P width selected input D D ↔
    (fun _ => (1 : K)) ∈ sourceSpace P width D :=
  certificate_iff enc P width selected input D D (fun _ => le_rfl) (fun _ => Nat.le_succ D)

theorem cnf_weighted_budget (P : I → Old V → K) (width : I → ℕ)
    (selected : J → I) (input : J → L → Old V → K) (S : ℕ) :
    (fun _ => (1 : K)) ∈ extendedSpace .cnf P width selected input S (S+1) ↔
    (fun _ => (1 : K)) ∈ sourceSpace P width S :=
  certificate_iff .cnf P width selected input S (S+1) (by intro h; cases h) (fun _ => le_rfl)

theorem attainable_budgets_equal (enc : Encoding) (P : I → Old V → K) (width : I → ℕ)
    (selected : J → I) (input : J → L → Old V → K) :
    {D | (fun _ => (1 : K)) ∈ extendedSpace enc P width selected input D D} =
    {D | (fun _ => (1 : K)) ∈ sourceSpace P width D} := by
  ext D
  exact ordinary_budget enc P width selected input D

#print axioms ZeroRetraction.mono_zero
#print axioms ZeroRetraction.row_maps
#print axioms ZeroRetraction.old_row_lifts
#print axioms ZeroRetraction.certificate_iff
#print axioms ZeroRetraction.ordinary_budget
#print axioms ZeroRetraction.cnf_weighted_budget
#print axioms ZeroRetraction.attainable_budgets_equal
end ZeroRetraction
