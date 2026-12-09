import TheoremI.Boundary
import TheoremI.TheoremID

/-!
# False variant 5: Theorem I without the per-step (rank) condition, proved false

24 October 2026.

`FV_noPass` is Theorem I_D with the hypothesis "each package is `ℓ₀`-pseudo-completable" (equivalently, passes the
rank test) dropped: a base design and fresh packages alone would preserve the obstruction.  It is false at
`D = 5` on the height-4 Horn pyramid: `ℓ₀` is a base design (`pyr_baseDesign`), the four packages
`d:7, d:337, d:2684, d:2871` are fresh, and their union refutes at budget 5 (`pyr_break4`, the kernel-checked
502-row sum certificate of lean-theorem-i-002).
-/

open ENS ENS.Data ENS.Instances

namespace ENS.Counter

/-- False variant 5: the per-step condition dropped from Theorem I. -/
def FV_noPass : Prop :=
  ∀ (α : Type) [DecidableEq α] (old : Finset α) (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (F : List (Gen α))
    (L : List (Package α)),
    IsBaseDesign old ℓ₀ D F → (∀ f ∈ F, f.poly.VarsIn old) → (∀ E ∈ L, E.GensIn old) →
    (∀ E ∈ L, Disjoint old E.sel) → (L.map Package.sel).Pairwise Disjoint →
    ¬ HasExtRefutation old D F (Package.unionList L)

theorem pyr_wf1 : Enc.wfPackage 32 15 pyrP1 = true := by decide +kernel
theorem pyr_wf2 : Enc.wfPackage 32 15 pyrP2 = true := by decide +kernel
theorem pyr_wf3 : Enc.wfPackage 32 15 pyrP3 = true := by decide +kernel
theorem pyr_wf4 : Enc.wfPackage 32 15 pyrP4 = true := by decide +kernel
theorem pyr_wfF : ∀ g ∈ pyrBase, Enc.wfGen 15 g = true := by decide +kernel

theorem pyr_dis12 : Enc.disjointSel pyrP1 pyrP2 = true := by decide +kernel
theorem pyr_dis13 : Enc.disjointSel pyrP1 pyrP3 = true := by decide +kernel
theorem pyr_dis14 : Enc.disjointSel pyrP1 pyrP4 = true := by decide +kernel
theorem pyr_dis23 : Enc.disjointSel pyrP2 pyrP3 = true := by decide +kernel
theorem pyr_dis24 : Enc.disjointSel pyrP2 pyrP4 = true := by decide +kernel
theorem pyr_dis34 : Enc.disjointSel pyrP3 pyrP4 = true := by decide +kernel

theorem not_FV_noPass : ¬ FV_noPass := by
  intro h
  refine h (Fin 32) pOld pEll 5 pF [pP1, pP2, pP3, pP4] pyr_baseDesign ?_ ?_ ?_ ?_ pyr_break4
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact varsIn_decPoly (wfGen_sound (pyr_wfF g hg)).2
  · intro E hE
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl
    · exact decPackage_gensIn pyr_wf1
    · exact decPackage_gensIn pyr_wf2
    · exact decPackage_gensIn pyr_wf3
    · exact decPackage_gensIn pyr_wf4
  · intro E hE
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl
    · exact disjoint_old_sel pyr_wf1
    · exact disjoint_old_sel pyr_wf2
    · exact disjoint_old_sel pyr_wf3
    · exact disjoint_old_sel pyr_wf4
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, true_and]
    exact ⟨⟨disjointSel_sound pyr_wf1 pyr_wf2 pyr_dis12, disjointSel_sound pyr_wf1 pyr_wf3 pyr_dis13,
        disjointSel_sound pyr_wf1 pyr_wf4 pyr_dis14⟩,
      ⟨disjointSel_sound pyr_wf2 pyr_wf3 pyr_dis23, disjointSel_sound pyr_wf2 pyr_wf4 pyr_dis24⟩,
      disjointSel_sound pyr_wf3 pyr_wf4 pyr_dis34, fun _ h => h.elim⟩

end ENS.Counter
