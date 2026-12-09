import TheoremI.SoundRefusal
import TheoremI.SmallData
import TheoremI.PyramidData

/-!
# Requirement 6: the theorem on a small positive instance and on the Horn-pyramid boundary

23 October 2026.

Every `decide +kernel` below is evaluated by the Lean kernel on the encoded data (no `native_decide`, no extra
axioms).  The soundness theorems of `Sound.lean` / `SoundRefusal.lean` turn each verdict into a statement about
the abstract model of `Model.lean`, and Theorem I (`TheoremI.lean`) is then applied.

## (a) Small positive instance
Height-2 Horn pyramid (6 old variables), budget `D = 3` (its NS degree is 4, so `1 ∉ R_3`), base design `ℓ₀` of
support 22, two accuracy-one affine blocks `P₁` (selectors 6, 7) and `P₂` (selectors 8, 9).  Both pass the
per-step test; Theorem I then gives `1 ∉ C_3(F, P₁ ∪ P₂)`, and the product design is also checked literally on
every admitted row of the union.

## (b) Horn-pyramid boundary
Height-4 Horn pyramid (15 old variables), budget 5, the battery's chain `d:7, d:337, d:2684, d:2871`, with the
base design `ℓ₀` of induction-candidate-001 CHECKS.md table B (old part of a literal design of `P1 ∪ P2 ∪ P3`).
* `d:7` passes (certificate `φ`): `1 ∉ C_5(F, d:7)` with the product design;
* `d:337`, `d:2684`, `d:2871` are REFUSED for this `ℓ₀`: no pseudo-completion exists (refusal certificates).
  At `d:2871`, `1` enters `Σ C_5` (Python, CHECKS.md) so the refusal is forced by Proposition I.5; at `d:337` and
  `d:2684` the obstruction survives (`1 ∉ C_5` of the unions, Python) although the test refuses: Proposition I.6.
-/

open ENS ENS.Data

namespace ENS.Instances

/-! ## (a) The small positive instance (universe `Fin 10`: old `0..5`, selectors `6..9`) -/

set_option maxRecDepth 100000 in
theorem small_check1 : Enc.checkPseudo 10 smallNold smallD smallBase smallP1 smallEll0 smallPhi1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem small_check2 : Enc.checkPseudo 10 smallNold smallD smallBase smallP2 smallEll0 smallPhi2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem small_checkUnion :
    Enc.checkUnionProduct 10 smallNold smallD smallBase smallP1 smallP2 smallEll0 smallPhi1 smallPhi2 = true := by
  decide +kernel

theorem small_disjoint : Enc.disjointSel smallP1 smallP2 = true := by decide +kernel

/-- The abstract objects of the small instance. -/
noncomputable abbrev sOld : Finset (Fin 10) := oldSet 10 smallNold
noncomputable abbrev sF : List (Gen (Fin 10)) := smallBase.map (decGen 10)
noncomputable abbrev sEll : Poly (Fin 10) →ₗ[ZMod 2] ZMod 2 := decEll 10 smallEll0
noncomputable abbrev sE1 : Package (Fin 10) := decPackage 10 smallP1
noncomputable abbrev sE2 : Package (Fin 10) := decPackage 10 smallP2

theorem small_baseDesign : IsBaseDesign sOld sEll smallD sF := (checkPseudo_sound small_check1).1

theorem small_pass1 : IsPseudoCompletion sOld sEll smallD sF sE1 (decPhi 10 smallPhi1) :=
  (checkPseudo_sound small_check1).2

theorem small_pass2 : IsPseudoCompletion sOld sEll smallD sF sE2 (decPhi 10 smallPhi2) :=
  (checkPseudo_sound small_check2).2

theorem small_wf1 : Enc.wfPackage 10 smallNold smallP1 = true := by decide +kernel
theorem small_wf2 : Enc.wfPackage 10 smallNold smallP2 = true := by decide +kernel
theorem small_wfF : ∀ g ∈ smallBase, Enc.wfGen smallNold g = true := by decide +kernel

theorem small_F_old : ∀ f ∈ sF, f.poly.VarsIn sOld := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  exact varsIn_decPoly (wfGen_sound (small_wfF g hg)).2

/-- **Theorem I on the small instance (two steps).** The union `P₁ ∪ P₂` is pseudo-completable with the product
polynomials, the product functional is a design of the union, and `1 ∉ C_3(F, P₁ ∪ P₂)`. -/
theorem small_theoremI :
    IsPseudoCompletion sOld sEll smallD sF (sE1.union sE2)
        (prodPhi sE1.sel sE2.sel (decPhi 10 smallPhi1) (decPhi 10 smallPhi2)) ∧
    IsDesign sOld (ellPhi sOld sEll (prodPhi sE1.sel sE2.sel (decPhi 10 smallPhi1) (decPhi 10 smallPhi2)))
        smallD sF (sE1.union sE2) ∧
    ¬ HasExtRefutation sOld smallD sF (sE1.union sE2) :=
  theoremI_step sOld small_baseDesign.1 small_F_old small_pass1 small_pass2
    (decPackage_gensIn small_wf1) (decPackage_gensIn small_wf2)
    (disjoint_old_sel small_wf1) (disjoint_old_sel small_wf2)
    (disjointSel_sound small_wf1 small_wf2 small_disjoint)

/-- The same product design, checked literally row by row on the union (independently of Theorem I). -/
theorem small_literal :
    IsDesign sOld (ellPhi sOld sEll (prodPhi sE1.sel sE2.sel (decPhi 10 smallPhi1) (decPhi 10 smallPhi2)))
      smallD sF (sE1.union sE2) :=
  (checkUnionProduct_sound small_checkUnion).2

/-- The per-step test passes for both packages (the rank condition holds). -/
theorem small_passes : Passes sOld sEll smallD sF sE1 ∧ Passes sOld sEll smallD sF sE2 :=
  ⟨⟨_, small_pass1⟩, ⟨_, small_pass2⟩⟩

/-! ## (b) The Horn-pyramid boundary (universe `Fin 32`: old `0..14`, selectors `15..31`) -/

set_option maxRecDepth 1000000 in
theorem pyr_check1 : Enc.checkPseudo 32 15 5 pyrBase pyrP1 pyrEll0 pyrPhi1 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pyr_refuse2 : Enc.checkRefusal 32 15 5 pyrBase pyrP2 pyrEll0 pyrCert2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pyr_refuse3 : Enc.checkRefusal 32 15 5 pyrBase pyrP3 pyrEll0 pyrCert3 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem pyr_refuse4 : Enc.checkRefusal 32 15 5 pyrBase pyrP4 pyrEll0 pyrCert4 = true := by decide +kernel

noncomputable abbrev pOld : Finset (Fin 32) := oldSet 32 15
noncomputable abbrev pF : List (Gen (Fin 32)) := pyrBase.map (decGen 32)
noncomputable abbrev pEll : Poly (Fin 32) →ₗ[ZMod 2] ZMod 2 := decEll 32 pyrEll0
noncomputable abbrev pP1 : Package (Fin 32) := decPackage 32 pyrP1
noncomputable abbrev pP2 : Package (Fin 32) := decPackage 32 pyrP2
noncomputable abbrev pP3 : Package (Fin 32) := decPackage 32 pyrP3
noncomputable abbrev pP4 : Package (Fin 32) := decPackage 32 pyrP4

/-- `ℓ₀` is a degree-5 base design of the height-4 pyramid. -/
theorem pyr_baseDesign : IsBaseDesign pOld pEll 5 pF := (checkPseudo_sound pyr_check1).1

/-- **Step 1 accepted:** `d:7` is `ℓ₀`-pseudo-completable with the certificate `φ`. -/
theorem pyr_pass1 : IsPseudoCompletion pOld pEll 5 pF pP1 (decPhi 32 pyrPhi1) := (checkPseudo_sound pyr_check1).2

/-- Hence the degree-five obstruction holds for `d:7`: `1 ∉ C_5(F, d:7)`, with the explicit product design. -/
theorem pyr_obstruction1 : IsDesign pOld (ellPhi pOld pEll (decPhi 32 pyrPhi1)) 5 pF pP1 ∧
    ¬ HasExtRefutation pOld 5 pF pP1 :=
  ⟨pyr_pass1.isDesign pOld pyr_baseDesign.1,
   not_hasExtRefutation_of_isDesign pOld (pyr_pass1.isDesign pOld pyr_baseDesign.1)⟩

/-- **Steps 2, 3 refused (Proposition I.6 behaviour):** for this `ℓ₀`, `d:337` and `d:2684` have no
pseudo-completion, although the obstruction survives (CHECKS.md table B; not checked in Lean). -/
theorem pyr_refused2 : ¬ Passes pOld pEll 5 pF pP2 := checkRefusal_sound pyr_refuse2
theorem pyr_refused3 : ¬ Passes pOld pEll 5 pF pP3 := checkRefusal_sound pyr_refuse3

/-- **Step 4 refused (the boundary):** for this `ℓ₀`, `d:2871` has no pseudo-completion; this is where `1` enters
`R_5 + Σ C_5` (CHECKS.md table B), so the refusal is forced by Proposition I.5 (`forced_refusal_step`). -/
theorem pyr_refused4 : ¬ Passes pOld pEll 5 pF pP4 := checkRefusal_sound pyr_refuse4

/-- The rank form of the refusals: `rank M < rank [M | b]` for the solver's system (companion rows). -/
theorem pyr_rank_refused4 :
    (sysM pOld pEll 5 pP4.gens (pOld ∪ pP4.sel) pP4.sel).rank ≠
      (augment (sysM pOld pEll 5 pP4.gens (pOld ∪ pP4.sel) pP4.sel) (sysb pOld pEll 5 pP4.gens (pOld ∪ pP4.sel))).rank := by
  have hwf : Enc.wfPackage 32 15 pyrP4 = true := by decide +kernel
  have hF : ∀ f ∈ pF, f.poly.VarsIn pOld := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    have hwfF : ∀ g ∈ pyrBase, Enc.wfGen 15 g = true := by decide +kernel
    exact varsIn_decPoly (wfGen_sound (hwfF g hg)).2
  intro h
  exact pyr_refused4 ((passes_iff_rank_eq_companions pOld pyr_baseDesign hF (decPackage_gensIn hwf)).2 h)

/-- The rank form of the acceptance: `rank M = rank [M | b]` for `d:7`. -/
theorem pyr_rank_accepted1 :
    (sysM pOld pEll 5 pP1.gens (pOld ∪ pP1.sel) pP1.sel).rank =
      (augment (sysM pOld pEll 5 pP1.gens (pOld ∪ pP1.sel) pP1.sel) (sysb pOld pEll 5 pP1.gens (pOld ∪ pP1.sel))).rank := by
  have hwf : Enc.wfPackage 32 15 pyrP1 = true := by decide +kernel
  have hF : ∀ f ∈ pF, f.poly.VarsIn pOld := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    have hwfF : ∀ g ∈ pyrBase, Enc.wfGen 15 g = true := by decide +kernel
    exact varsIn_decPoly (wfGen_sound (hwfF g hg)).2
  exact (passes_iff_rank_eq_companions pOld pyr_baseDesign hF (decPackage_gensIn hwf)).1 ⟨_, pyr_pass1⟩

end ENS.Instances

#print axioms ENS.Instances.small_theoremI
#print axioms ENS.Instances.small_literal
#print axioms ENS.Instances.pyr_obstruction1
#print axioms ENS.Instances.pyr_refused2
#print axioms ENS.Instances.pyr_refused3
#print axioms ENS.Instances.pyr_refused4
#print axioms ENS.Instances.pyr_rank_refused4
#print axioms ENS.Instances.pyr_rank_accepted1
