import TheoremI.Instances
import TheoremI.Refute
import TheoremI.RefuteData
import TheoremP.Examples

/-!
# Theorem P and Corollary P2 on concrete instances, and the boundary where their hypotheses fail

24 October 2026. Every `decide +kernel` is evaluated by the Lean kernel on encoded data
(no `native_decide`); the soundness theorems of lean-theorem-i-002 (`Sound.lean`, `Refute.lean`, reused
byte-identically) turn each verdict into a statement about the model.

## (a) Small positive instance (height-2 Horn pyramid, `Fin 10`, old `0..5`, budget `D = 3`)
`E = P₁` (selectors 6, 7; i-002's small instance) and `E' = A`, the arity-one accuracy-one block with argument
`x₀` and selector 8.  `A` has the affine completion `σ(r) = 1` (Example (b)); Corollary P2 gives
`C_3(F, P₁ ∪ A) = C_3(F, P₁)`, and the companion row of `A` IS admitted at `D = 3` (charge 3), so the equality
is not vacuous.  Theorem P is applied twice: to `P₁ ∪ P₂` (i-002's certificates) and, through
`BaseCompletion.isPseudoCompletion`, to `P₁ ∪ A`; both give `1 ∉ C_3`.

## (b) Boundary (height-4 Horn pyramid, `Fin 32`, old `0..14`, budget 5; the battery's `d:7, d:337, d:2684, d:2871`)
`1 ∈ C_5(F, d:7 ∪ d:337 ∪ d:2684 ∪ d:2871)` (the battery's 502-row certificate, kernel-checked) while
`1 ∉ R_5(F) = C_5(F, ∅)` (base design `ℓ₀`, kernel-checked).  Hence: the four-package union has NO base
completion (Corollary P2, contrapositive); Corollary P2 without its completion hypothesis is false; Theorem P
with only one package lifted is false (`d:7` lifts for `ℓ₀`, the union still refutes); Theorem P without
`ℓ(1) = 1` is false (`ℓ = 0` lifts everything); and no base functional with `ℓ(1) = 1` lifts all four.
-/

open ENS ENS.Data ENS.Instances

namespace ENS.PInstances

/-! ## (a) The small positive instance -/

/-- `A`: one block, argument `x₀` (code `1`), accuracy one, selector `8`. -/
def smallA : EPackage := ⟨[⟨[[1]], [[8]]⟩]⟩

theorem smallA_wf : Enc.wfPackage 10 smallNold smallA = true := by decide +kernel
theorem smallA_disj : Enc.disjointSel smallP1 smallA = true := by decide +kernel
theorem smallA_charges : ∀ g ∈ Enc.egens 10 smallA, g.charge = 3 := by decide +kernel
theorem smallA_ne : Enc.egens 10 smallA ≠ [] := by decide +kernel

noncomputable abbrev sA : Package (Fin 10) := decPackage 10 smallA

theorem sA_eq : sA = oneRowPkg [decPoly 10 [1]] [Fin.ofNat 10 8] := rfl

/-- `A` is affinely completable (`σ(r) = 1`): Example (b), arity one. -/
theorem sA_affine : AffineCompletion sOld sA (fun _ => 1) := by
  rw [sA_eq]
  exact arityOne_affineCompletion sOld _ _ (varsIn_decPoly (by decide)) (by decide)

/-- **Corollary P2 at the instance:** `C_3(F, P₁ ∪ A) = C_3(F, P₁)`. -/
theorem small_P2 : C sOld smallD sF (sE1.union sA) = C sOld smallD sF sE1 :=
  corollaryP2_affine sOld small_F_old sA_affine (decPackage_gensIn small_wf1)
    (disjoint_old_sel smallA_wf) (disjointSel_sound small_wf1 smallA_wf smallA_disj)

/-- Non-vacuity: a companion row of `A` (charge 3) is an admitted row of `P₁ ∪ A` at budget `D = 3`. -/
theorem sA_row_admitted :
    ∃ c ∈ sA.gens, c.charge = 3 ∧ X 1 * c.poly ∈ Wext sOld smallD sF (sE1.union sA) := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ smallA_ne
  have hgens : sA.gens = (Enc.egens 10 smallA).map (decGen 10) := decPackage_gens (by decide) smallA_wf
  have hc : decGen 10 g ∈ sA.gens := by rw [hgens]; exact List.mem_map_of_mem hg
  refine ⟨decGen 10 g, hc, smallA_charges g hg, ?_⟩
  refine row_mem_W ?_ (by simp) ?_
  · rw [Package.gens_union]; exact List.mem_append_right _ (List.mem_append_right _ hc)
  · show (1 : Mono (Fin 10)).deg + g.charge ≤ smallD
    rw [smallA_charges g hg]; decide

/-- The obstruction of `P₁` survives adjoining `A`: `1 ∉ C_3(F, P₁ ∪ A)` (via Corollary P2). -/
theorem small_P2_obstruction : ¬ HasExtRefutation sOld smallD sF (sE1.union sA) := by
  show (1 : Poly (Fin 10)) ∉ C sOld smallD sF (sE1.union sA)
  rw [small_P2]
  exact not_hasExtRefutation_of_isDesign sOld (small_pass1.isDesign sOld small_baseDesign.1)

/-- Cases (i)/(ii): the completion of `A` is an `ℓ₀`-pseudo-completion (`φ_s = Π σ(r)`). -/
theorem sA_pseudo : IsPseudoCompletion sOld sEll smallD sF sA (completionPhi sA.sel (fun _ => 1)) :=
  (sA_affine.baseCompletion sOld sF).isPseudoCompletion sOld small_baseDesign.2 small_F_old
    (decPackage_gensIn smallA_wf) (disjoint_old_sel smallA_wf)

/-- **Theorem P at the instance (second route):** `P₁` and `A` lift for `ℓ₀`, so `1 ∉ C_3(F, P₁ ∪ A)` and
`C_3(F, P₁ ∪ A) ⊆ ker ℓ₀`. -/
theorem small_theoremP_A :
    (∀ p ∈ C sOld smallD sF (sE1.union sA), sEll p = 0) ∧ ¬ HasExtRefutation sOld smallD sF (sE1.union sA) := by
  have h := theoremP sOld small_F_old small_pass1 sA_pseudo (decPackage_gensIn small_wf1)
    (decPackage_gensIn smallA_wf) (disjoint_old_sel small_wf1) (disjoint_old_sel smallA_wf)
    (disjointSel_sound small_wf1 smallA_wf smallA_disj)
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2 small_baseDesign.1⟩

/-- **Theorem P on i-002's certified pair `P₁ ∪ P₂`**, in the written form: the product functional extends `ℓ₀`
and kills `W^∪_3`; `C_3(F, P₁ ∪ P₂) ⊆ ker ℓ₀`; `1 ∉ C_3(F, P₁ ∪ P₂)`. -/
theorem small_theoremP_P12 :
    (∀ p ∈ Wext sOld smallD sF (sE1.union sE2),
      ellPhi sOld sEll (prodPhi sE1.sel sE2.sel (decPhi 10 smallPhi1) (decPhi 10 smallPhi2)) p = 0) ∧
    (∀ p ∈ C sOld smallD sF (sE1.union sE2), sEll p = 0) ∧ ¬ HasExtRefutation sOld smallD sF (sE1.union sE2) := by
  have h := theoremP sOld small_F_old small_pass1 small_pass2 (decPackage_gensIn small_wf1)
    (decPackage_gensIn small_wf2) (disjoint_old_sel small_wf1) (disjoint_old_sel small_wf2)
    (disjointSel_sound small_wf1 small_wf2 small_disjoint)
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 small_baseDesign.1⟩

/-- The base charges of the small instance are at least the degrees (kernel check). -/
theorem small_base_charges : ∀ g ∈ smallBase, Enc.edeg 10 g.poly ≤ g.charge := by decide +kernel

/-- `GensDegLE` discharged at the instance: base generators by the kernel check, companions by
`Package.gens_degLE`. -/
theorem small_F_degLE : ∀ f ∈ sF, f.poly.DegLE f.charge := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  obtain ⟨hnd, hlt⟩ := wfGen_sound (small_wfF g hg)
  have hlt' : ∀ c ∈ g.poly, c < 2 ^ 10 := fun c hc =>
    lt_of_lt_of_le (hlt c hc) (Nat.pow_le_pow_right (by norm_num) (by decide))
  refine (Poly.degLE_deg _).mono ?_
  show (decPoly 10 g.poly).deg ≤ g.charge
  rw [deg_decPoly g.poly hnd hlt']
  exact small_base_charges g hg

/-- **Domain fidelity at the instance:** any functional that agrees with `ℓ₀` on `A_{≤3}` only (values elsewhere
arbitrary) lifts `P₁` and `A` with the same polynomials. -/
theorem small_domain_fidelity (ℓ' : Poly (Fin 10) →ₗ[ZMod 2] ZMod 2)
    (h : ∀ q : Poly (Fin 10), q.VarsIn sOld → q.DegLE smallD → sEll q = ℓ' q) :
    IsPseudoCompletion sOld ℓ' smallD sF sE1 (decPhi 10 smallPhi1) ∧
    IsPseudoCompletion sOld ℓ' smallD sF sA (completionPhi sA.sel (fun _ => 1)) :=
  ⟨small_pass1.congr_ell sOld (gensDegLE_of_base small_F_degLE _) h,
   sA_pseudo.congr_ell sOld (gensDegLE_of_base small_F_degLE _) h⟩

/-! ## (b) The pyramid boundary -/

theorem pyr_wf1 : Enc.wfPackage 32 15 pyrP1 = true := by decide +kernel
theorem pyr_wf2 : Enc.wfPackage 32 15 pyrP2 = true := by decide +kernel
theorem pyr_wf3 : Enc.wfPackage 32 15 pyrP3 = true := by decide +kernel
theorem pyr_wf4 : Enc.wfPackage 32 15 pyrP4 = true := by decide +kernel
theorem pyr_d12 : Enc.disjointSel pyrP1 pyrP2 = true := by decide +kernel
theorem pyr_d13 : Enc.disjointSel pyrP1 pyrP3 = true := by decide +kernel
theorem pyr_d14 : Enc.disjointSel pyrP1 pyrP4 = true := by decide +kernel
theorem pyr_d23 : Enc.disjointSel pyrP2 pyrP3 = true := by decide +kernel
theorem pyr_d24 : Enc.disjointSel pyrP2 pyrP4 = true := by decide +kernel
theorem pyr_d34 : Enc.disjointSel pyrP3 pyrP4 = true := by decide +kernel
theorem pyr_wfF : ∀ g ∈ pyrBase, Enc.wfGen 15 g = true := by decide +kernel

theorem pyr_F_old : ∀ f ∈ pF, f.poly.VarsIn pOld := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  exact varsIn_decPoly (wfGen_sound (pyr_wfF g hg)).2

/-- The union of the battery's four packages. -/
noncomputable abbrev U4 : Package (Fin 32) := Package.unionList [pP1, pP2, pP3, pP4]
/-- The union of the last three. -/
noncomputable abbrev U3 : Package (Fin 32) := Package.unionList [pP2, pP3, pP4]

theorem U3_gensIn : U3.GensIn pOld := by
  refine Package.gensIn_unionList pOld fun E hE => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl
  · exact decPackage_gensIn pyr_wf2
  · exact decPackage_gensIn pyr_wf3
  · exact decPackage_gensIn pyr_wf4

theorem U3_old : Disjoint pOld U3.sel := by
  refine Package.disjoint_old_sel_unionList pOld fun E hE => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl
  · exact disjoint_old_sel pyr_wf2
  · exact disjoint_old_sel pyr_wf3
  · exact disjoint_old_sel pyr_wf4

theorem P1_U3_disj : Disjoint pP1.sel U3.sel := by
  refine Package.disjoint_sel_unionList fun E hE => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl
  · exact disjointSel_sound pyr_wf1 pyr_wf2 pyr_d12
  · exact disjointSel_sound pyr_wf1 pyr_wf3 pyr_d13
  · exact disjointSel_sound pyr_wf1 pyr_wf4 pyr_d14

theorem U4_gensIn : U4.GensIn pOld := by
  show (pP1.union U3).GensIn pOld
  intro g hg
  rw [Package.gens_union, List.mem_append] at hg
  rw [Package.sel_union]
  rcases hg with hg | hg
  · exact (decPackage_gensIn pyr_wf1 g hg).mono (Finset.union_subset_union_right Finset.subset_union_left)
  · exact (U3_gensIn g hg).mono (Finset.union_subset_union_right Finset.subset_union_right)

theorem U4_old : Disjoint pOld U4.sel := by
  show Disjoint pOld (pP1.union U3).sel
  rw [Package.sel_union]
  exact Finset.disjoint_union_right.2 ⟨disjoint_old_sel pyr_wf1, U3_old⟩

set_option maxRecDepth 1000000 in
/-- The battery's 502-row certificate (as re-encoded in i-002), checked by the kernel. -/
theorem pyr_sumCert_P :
    Enc.checkSum 32 15 5 pyrBase [(pyrP1, 0), (pyrP2, 5), (pyrP3, 9), (pyrP4, 14)] pyrSumCert = true := by
  decide +kernel

/-- `1 ∈ C_5(F, d:7 ∪ d:337 ∪ d:2684 ∪ d:2871)`. -/
theorem U4_refutes : HasExtRefutation pOld 5 pF U4 := by
  have h := checkSum_sound pyr_sumCert_P
  simp only [List.map_cons, List.map_nil] at h
  exact one_mem_C_unionList_of_mem_sup pOld _ h

/-- `1 ∉ C_5(F, ∅) = R_5(F)` (the base design `ℓ₀`). -/
theorem one_not_mem_C_empty : (1 : Poly (Fin 32)) ∉ C pOld 5 pF Package.empty := by
  intro h
  have h' : (1 : Poly (Fin 32)) ∈ R pOld 5 pF := by
    rw [R_eq_Wext_empty]; exact (Submodule.mem_inf.1 h).1
  have := pyr_baseDesign.2 1 h'
  rw [pyr_baseDesign.1] at this
  exact one_ne_zero this

/-- **Boundary of Corollary P2:** adding the four-package union to the empty package changes `C_5`. -/
theorem pyr_P2_boundary : C pOld 5 pF (Package.empty.union U4) ≠ C pOld 5 pF Package.empty := by
  intro h
  apply one_not_mem_C_empty
  rw [← h]
  exact U4_refutes

/-- **Contrapositive of Corollary P2 at the instance:** the four-package union has no base completion (and so
no affine completion), for any `σ`. -/
theorem U4_no_baseCompletion (σ : Fin 32 → Poly (Fin 32)) : ¬ BaseCompletion pOld pF U4 σ := fun hσ =>
  pyr_P2_boundary (corollaryP2 pOld pyr_F_old hσ (E := Package.empty) (by simp [Package.GensIn]) U4_old
    (by simp))

theorem U4_no_affineCompletion (σ : Fin 32 → Poly (Fin 32)) : ¬ AffineCompletion pOld U4 σ := fun hσ =>
  U4_no_baseCompletion σ (hσ.baseCompletion pOld pF)

/-- **False variant 1 (Corollary P2 without the completion hypothesis) is false.** -/
theorem P2_needs_completion :
    ¬ ∀ E E' : Package (Fin 32), E.GensIn pOld → E'.GensIn pOld → Disjoint pOld E'.sel →
      Disjoint E.sel E'.sel → C pOld 5 pF (E.union E') = C pOld 5 pF E :=
  fun h => pyr_P2_boundary (h _ _ (by simp [Package.GensIn]) U4_gensIn U4_old (by simp))

/-- **False variant 2 (Theorem P with only the initial package lifted) is false.** `d:7` lifts for `ℓ₀` with
`ℓ₀(1) = 1`, the rest is fresh, and still `d:7 ∪ (d:337 ∪ d:2684 ∪ d:2871)` refutes at degree 5. -/
theorem P_needs_both_lifts :
    IsPseudoCompletion pOld pEll 5 pF pP1 (decPhi 32 pyrPhi1) ∧ pEll 1 = 1 ∧
    ¬ ∀ E₂ : Package (Fin 32), E₂.GensIn pOld → Disjoint pOld E₂.sel → Disjoint pP1.sel E₂.sel →
      ¬ HasExtRefutation pOld 5 pF (pP1.union E₂) :=
  ⟨pyr_pass1, pyr_baseDesign.1, fun h => h U3 U3_gensIn U3_old P1_U3_disj U4_refutes⟩

/-- Theorem P, contrapositive at the instance: the union of the last three packages does not lift for `ℓ₀`. -/
theorem U3_not_passes : ¬ Passes pOld pEll 5 pF U3 := fun ⟨_, hφ⟩ =>
  (theoremP pOld pyr_F_old pyr_pass1 hφ (decPackage_gensIn pyr_wf1) U3_gensIn (disjoint_old_sel pyr_wf1)
    U3_old P1_U3_disj).2.2.2.2.2 pyr_baseDesign.1 U4_refutes

/-- `ℓ = 0` lifts every package with `φ ≡ 1`. -/
theorem zero_lifts {α : Type*} [DecidableEq α] (old : Finset α) (D : ℕ) (F : List (Gen α)) (E : Package α) :
    IsPseudoCompletion old 0 D F E (fun _ => 1) :=
  ⟨rfl, fun _ => Poly.varsIn_one, fun _ => Poly.degLE_one, fun _ _ => rfl⟩

/-- **False variant 3 (Theorem P (f) without `ℓ(1) = 1`) is false.** -/
theorem P_needs_normalisation :
    ¬ ∀ ℓ : Poly (Fin 32) →ₗ[ZMod 2] ZMod 2, IsPseudoCompletion pOld ℓ 5 pF pP1 (fun _ => 1) →
      IsPseudoCompletion pOld ℓ 5 pF U3 (fun _ => 1) → ¬ HasExtRefutation pOld 5 pF (pP1.union U3) :=
  fun h => h 0 (zero_lifts _ _ _ _) (zero_lifts _ _ _ _) U4_refutes

/-- **Theorem P (list form), contrapositive at the instance:** no base functional with `ℓ(1) = 1` lifts all
four packages. -/
theorem no_common_lift :
    ¬ ∃ (ℓ : Poly (Fin 32) →ₗ[ZMod 2] ZMod 2) (φ₁ φ₂ φ₃ φ₄ : Finset (Fin 32) → Poly (Fin 32)), ℓ 1 = 1 ∧
      IsPseudoCompletion pOld ℓ 5 pF pP1 φ₁ ∧ IsPseudoCompletion pOld ℓ 5 pF pP2 φ₂ ∧
      IsPseudoCompletion pOld ℓ 5 pF pP3 φ₃ ∧ IsPseudoCompletion pOld ℓ 5 pF pP4 φ₄ := by
  rintro ⟨ℓ, φ₁, φ₂, φ₃, φ₄, h1, h₁, h₂, h₃, h₄⟩
  have d12 := disjointSel_sound pyr_wf1 pyr_wf2 pyr_d12
  have d13 := disjointSel_sound pyr_wf1 pyr_wf3 pyr_d13
  have d14 := disjointSel_sound pyr_wf1 pyr_wf4 pyr_d14
  have d23 := disjointSel_sound pyr_wf2 pyr_wf3 pyr_d23
  have d24 := disjointSel_sound pyr_wf2 pyr_wf4 pyr_d24
  have d34 := disjointSel_sound pyr_wf3 pyr_wf4 pyr_d34
  have h := theoremP_list_of_ne_nil (ℓ := ℓ) (D := 5) pOld pyr_F_old [(pP1, φ₁), (pP2, φ₂), (pP3, φ₃), (pP4, φ₄)]
    (by simp) ?_ ?_ ?_ ?_
  · exact h.2.2 h1 U4_refutes
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact decPackage_gensIn pyr_wf1
    · exact decPackage_gensIn pyr_wf2
    · exact decPackage_gensIn pyr_wf3
    · exact decPackage_gensIn pyr_wf4
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact disjoint_old_sel pyr_wf1
    · exact disjoint_old_sel pyr_wf2
    · exact disjoint_old_sel pyr_wf3
    · exact disjoint_old_sel pyr_wf4
  · simp [List.pairwise_cons, d12, d13, d14, d23, d24, d34]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

end ENS.PInstances

#print axioms ENS.PInstances.sA_affine
#print axioms ENS.PInstances.small_P2
#print axioms ENS.PInstances.sA_row_admitted
#print axioms ENS.PInstances.small_P2_obstruction
#print axioms ENS.PInstances.sA_pseudo
#print axioms ENS.PInstances.small_theoremP_A
#print axioms ENS.PInstances.small_theoremP_P12
#print axioms ENS.PInstances.small_F_degLE
#print axioms ENS.PInstances.small_domain_fidelity
#print axioms ENS.PInstances.U4_refutes
#print axioms ENS.PInstances.one_not_mem_C_empty
#print axioms ENS.PInstances.pyr_P2_boundary
#print axioms ENS.PInstances.U4_no_baseCompletion
#print axioms ENS.PInstances.U4_no_affineCompletion
#print axioms ENS.PInstances.P2_needs_completion
#print axioms ENS.PInstances.P_needs_both_lifts
#print axioms ENS.PInstances.U3_not_passes
#print axioms ENS.PInstances.P_needs_normalisation
#print axioms ENS.PInstances.no_common_lift
