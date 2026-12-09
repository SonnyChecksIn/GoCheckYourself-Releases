import TheoremA.Main
import TheoremI.Instances
import TheoremI.Refute
import TheoremI.RefuteData

/-!
# Theorem A on concrete instances (kernel-checked)

24 October 2026.

The encoded instances and kernel certificates are those of lean-theorem-i-002 (`TheoremI/*`, reused unchanged).

* `leveledCheck` (+ `leveledCheck_sound`) : a kernel-computable check that an encoded list of blocks is a complete
  leveled package in the sense of `Leveled` (accuracy `≥ 1`, one selector per argument, all selectors distinct and
  new, level-one arguments over the original variables).
* **(a) Small positive instance** (height-2 Horn pyramid, 6 original variables, budget 3, packages `P₁ ∪ P₂`):
  the package is leveled (`small_leveled`), Theorem A gives `C_D(F, P₁ ∪ P₂) = R_D(F)` for `D ≤ 4`
  (`small_theoremA`), hence `1 ∉ C_3` from the base design; the same conclusion is reached independently by
  Theorem I with a product design checked literally row by row (`small_agree`).
* **(b) Boundary instance** (height-4 Horn pyramid, 15 original variables): for the leveled union
  `U₄ = d:7 ∪ d:337 ∪ d:2684 ∪ d:2871`, `1 ∈ C_5(F, U₄)` (the 502-row sum certificate) but `1 ∉ R_5(F)` (the
  degree-5 base design), so `C_5 ≠ R_5` (`pyr_C5_ne_R5`): **Theorem A fails at `D = 5`**.  With Theorem A at
  `D ≤ 4`: `d_ENS(F) = 5` exactly while `d_NS(F) ≥ 6` (`pyr_dENS_eq_five`, `pyr_dNS_ge_six`), so the floor
  `min(d_NS, 5)` is attained and `min(d_NS, 6) ≤ d_ENS` is false (`pyr_floor_six_false`).
-/

open ENS ENS.Data ENS.Instances

noncomputable section

namespace ENS

namespace Enc

/-- Kernel-computable check of `Leveled` for encoded level-one blocks. -/
def leveledCheck (n nold : Nat) (blocks : List EBlock) : Bool :=
  (blocks.all fun B => decide (1 ≤ B.sel.length) && (B.sel.all fun row => row.length == B.args.length) &&
    B.args.all fun g => g.all fun c => decide (c < 2 ^ nold)) &&
  nodupB (blocks.flatMap fun B => B.sel.flatten) &&
  (blocks.flatMap fun B => B.sel.flatten).all fun v => decide (nold ≤ v) && decide (v < n)

end Enc

theorem flatMap_sel_decBlock (n : ℕ) [NeZero n] (blocks : List EBlock) :
    (blocks.map (decBlock n)).flatMap (fun B => B.sel.flatten) =
      (blocks.flatMap fun B => B.sel.flatten).map (Fin.ofNat n) := by
  induction blocks with
  | nil => rfl
  | cons B bs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, List.map_append, decBlock_sel, List.map_flatten]

/-- **Soundness of `leveledCheck`.** -/
theorem leveledCheck_sound {n nold : ℕ} [NeZero n] {blocks : List EBlock}
    (h : Enc.leveledCheck n nold blocks = true) : Leveled (oldSet n nold) (blocks.map (decBlock n)) := by
  simp only [Enc.leveledCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hB, hnd⟩, hfr⟩ := h
  have hsel : ∀ v ∈ blocks.flatMap fun B => B.sel.flatten, nold ≤ v ∧ v < n := hfr
  refine leveled_level _ _ (fun B hBm => ?_) ?_ ?_
  · obtain ⟨B0, hB0, rfl⟩ := List.mem_map.1 hBm
    obtain ⟨⟨h1, h2⟩, h3⟩ := hB B0 hB0
    refine ⟨by rw [decBlock_h]; exact h1, fun l hl => ?_, fun g hg => ?_⟩
    · rw [decBlock_sel] at hl
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hl
      rw [List.length_map, decBlock_args, List.length_map]
      exact h2 row hrow
    · rw [decBlock_args] at hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact varsIn_decPoly (h3 g0 hg0)
  · rw [flatMap_sel_decBlock]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (nodupB_sound _ hnd)
    have hx' := (hsel x hx).2
    have hy' := (hsel y hy).2
    have := congrArg Fin.val hxy
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
  · intro v hv
    rw [flatMap_sel_decBlock] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have hw' := hsel w hw
    simp only [oldSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_ofNat,
      Nat.mod_eq_of_lt hw'.2, not_lt]
    exact hw'.1

end ENS

namespace ENS.Instances

/-! ## (a) The small positive instance -/

theorem small_leveled_check : Enc.leveledCheck 10 smallNold (smallP1.blocks ++ smallP2.blocks) = true := by
  decide +kernel

/-- The union `P₁ ∪ P₂` of the small instance is a complete leveled package. -/
theorem small_leveled : Leveled sOld (sE1.union sE2).blocks := by
  have h := leveledCheck_sound small_leveled_check
  simpa [Package.union, decPackage, List.map_append] using h

/-- **Theorem A on the small instance**: `C_D(F, P₁ ∪ P₂) = R_D(F)` for every `D ≤ 4`. -/
theorem small_theoremA {D : ℕ} (hD : D ≤ 4) : C sOld D sF (sE1.union sE2) = R sOld D sF :=
  theoremA sOld small_F_old _ small_leveled hD

/-- Hence no extended refutation of degree `3` (`1 ∉ R_3` by the base design). -/
theorem small_no_ext3 : ¬ HasExtRefutation sOld 3 sF (sE1.union sE2) := by
  rw [hasExtRefutation_iff sOld small_F_old _ small_leveled (by norm_num)]
  intro h1
  have := small_baseDesign.2 1 h1
  rw [small_baseDesign.1] at this
  exact one_ne_zero this

/-- The two independent routes agree: Theorem A (with the base design) and Theorem I (with the product design
checked literally row by row) both give `1 ∉ C_3(F, P₁ ∪ P₂)`. -/
theorem small_agree : ¬ HasExtRefutation sOld smallD sF (sE1.union sE2) ∧
    ¬ HasExtRefutation sOld 3 sF (sE1.union sE2) :=
  ⟨not_hasExtRefutation_of_isDesign sOld small_literal, small_no_ext3⟩

/-! ## (b) The boundary instance: the height-4 Horn pyramid -/

theorem pF_old : ∀ f ∈ pF, f.poly.VarsIn pOld := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have hwfF : ∀ g ∈ pyrBase, Enc.wfGen 15 g = true := by decide +kernel
  exact varsIn_decPoly (wfGen_sound (hwfF g hg)).2

/-- The union of the four packages. -/
abbrev pU4 : Package (Fin 32) := Package.unionList [pP1, pP2, pP3, pP4]

theorem pU4_blocks : pU4.blocks = (pyrP1.blocks ++ pyrP2.blocks ++ pyrP3.blocks ++ pyrP4.blocks).map (decBlock 32) := by
  simp [Package.unionList, Package.union, Package.empty, decPackage, List.map_append]

theorem pyr_leveled_check :
    Enc.leveledCheck 32 15 (pyrP1.blocks ++ pyrP2.blocks ++ pyrP3.blocks ++ pyrP4.blocks) = true := by
  decide +kernel

/-- `U₄` is a complete leveled package (accuracy one, one fresh selector per argument, all distinct). -/
theorem pyr_leveled : Leveled pOld pU4.blocks := by
  rw [pU4_blocks]
  exact leveledCheck_sound pyr_leveled_check

set_option maxRecDepth 1000000 in
theorem pyrA_sumCert :
    Enc.checkSum 32 15 5 pyrBase [(pyrP1, 0), (pyrP2, 5), (pyrP3, 9), (pyrP4, 14)] pyrSumCert = true := by
  decide +kernel

/-- `1 ∈ C_5(F, U₄)` (the battery's sum certificate, kernel-checked). -/
theorem pyrA_break : HasExtRefutation pOld 5 pF pU4 := by
  have h := checkSum_sound pyrA_sumCert
  simp only [List.map_cons, List.map_nil] at h
  exact one_mem_C_unionList_of_mem_sup _ _ h

/-- `1 ∉ R_D(F)` for every `D ≤ 5` (the degree-5 base design). -/
theorem pyr_not_R {D : ℕ} (hD : D ≤ 5) : (1 : Poly (Fin 32)) ∉ R pOld D pF := by
  intro h1
  have := pyr_baseDesign.2 1 (W_mono_D hD pF pOld h1)
  rw [pyr_baseDesign.1] at this
  exact one_ne_zero this

/-- **Theorem A fails at `D = 5`**: `C_5(F, U₄) ≠ R_5(F)` for a complete leveled package. -/
theorem pyr_C5_ne_R5 : C pOld 5 pF pU4 ≠ R pOld 5 pF := by
  intro h
  have h1 : (1 : Poly (Fin 32)) ∈ C pOld 5 pF pU4 := pyrA_break
  rw [h] at h1
  exact pyr_not_R le_rfl h1

/-- Theorem A applied: no complete leveled package refutes the pyramid at degree `≤ 4`. -/
theorem pyr_no_ext_le_four (E : Package (Fin 32)) (hE : Leveled pOld E.blocks) :
    ∀ D ≤ 4, ¬ HasExtRefutation pOld D pF E :=
  no_ext_refutation_le_four pOld pF_old (fun D hD => pyr_not_R (by omega)) E hE

theorem pyr_dNS_ge_six : 6 ≤ dNS pOld pF := by
  refine le_iInf fun D => le_iInf fun h1 => ?_
  by_contra hlt
  have : D ≤ 5 := by
    have : (D : ℕ∞) < 6 := lt_of_not_ge hlt
    exact_mod_cast Order.le_of_lt_add_one (by simpa using this)
  exact pyr_not_R this h1

/-- **The floor is attained**: `d_ENS = 5` for the height-4 pyramid. -/
theorem pyr_dENS_eq_five : dENS pOld pF = 5 := by
  apply le_antisymm
  · exact iInf_le_of_le 5 (iInf_le_of_le pU4 (iInf_le_of_le ⟨pyr_leveled, pyrA_break⟩ (by norm_num)))
  · have h := degree_floor pOld pF_old
    have h6 : (5 : ℕ∞) ≤ dNS pOld pF := le_trans (by norm_num) pyr_dNS_ge_six
    rwa [min_eq_right h6] at h

/-- **The floor cannot be raised to six**: `min(d_NS, 6) ≤ d_ENS` is false for the height-4 pyramid. -/
theorem pyr_floor_six_false : ¬ min (dNS pOld pF) 6 ≤ dENS pOld pF := by
  rw [pyr_dENS_eq_five, min_eq_right pyr_dNS_ge_six]
  norm_num

end ENS.Instances

end
