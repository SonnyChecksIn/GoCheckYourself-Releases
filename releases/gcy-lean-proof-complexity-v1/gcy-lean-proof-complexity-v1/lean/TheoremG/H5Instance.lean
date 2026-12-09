import TheoremG.EncCheck
import TheoremG.H5Data

/-!
# Theorem G on the real height-5 certificate (instance layer)

24 October 2026.

The height-5 Horn pyramid (21 original variables) with the package p25 of theorem-i-degrees-001 (one block,
three arguments, accuracy one).  Every `decide +kernel` below is evaluated by the Lean kernel on the encoded data
of `H5Data.lean` (no `native_decide`, no extra axioms); the soundness theorems of `EncCheck.lean` turn each
verdict into a statement about the decoded objects.

* `h5_ext7`       : `1 ∈ C_7(H5, p25)` — theorem-i-degrees-001's 279-row degree-7 extended refutation.
* `h5_completion` : the table `σ` is a 2-completion of p25.
* `h5_theoremG`   : Theorem G applied to the two: `1 ∈ R_13(H5)` (`D* = 7 + (2 - 1)(7 - 1) = 13`).
* `h5_ns8`        : `1 ∈ R_8(H5)` — rung2-001's exported 262-row degree-8 Nullstellensatz refutation
  (obtained there by substituting `σ` into the degree-7 certificate; the bound 13 of Theorem G is loose by 5).
-/

namespace ENS.H5

theorem check_ext7 : Enc.checkExt 24 21 7 base p25 ext7 = true := by decide +kernel

theorem check_completion : Enc.checkCompletion 24 21 2 p25 sigma = true := by decide +kernel

theorem check_ns8 : Enc.checkExt 24 21 8 base ⟨[]⟩ ns8 = true := by decide +kernel

theorem check_base : base.all (fun g => Enc.wfGen 21 g && decide (1 ≤ g.charge)) = true := by decide +kernel

theorem check_wf : Enc.wfPackage 24 21 p25 = true := by decide +kernel

theorem h5_ext7 : HasExtRefutation (oldSet 24 21) 7 (base.map (decGen 24)) (decPackage 24 p25) :=
  checkExt_sound check_ext7

theorem h5_completion : IsCompletion (oldSet 24 21) 2 (decPackage 24 p25) (decSigma 24 sigma) :=
  checkCompletion_sound check_completion

theorem h5_base_varsIn : ∀ f ∈ base.map (decGen 24), f.poly.VarsIn (oldSet 24 21) := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have h := List.all_eq_true.1 check_base g hg
  simp only [Bool.and_eq_true] at h
  exact (wfGen_sound h.1).2 |> fun hlt => varsIn_decPoly hlt

theorem h5_base_charge : ∀ f ∈ base.map (decGen 24), f.poly ≠ 0 → 1 ≤ f.charge := by
  intro f hf _
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have h := List.all_eq_true.1 check_base g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- **Theorem G on the real certificate**: the degree-7 extended refutation with the 2-completable package p25
yields a Nullstellensatz refutation of degree `13`. -/
theorem h5_theoremG : (1 : Poly (Fin 24)) ∈ R (oldSet 24 21) 13 (base.map (decGen 24)) := by
  have h := completionFloor_refutation (old := oldSet 24 21) (D := 7) (e := 2) (cF := 1)
    (F := base.map (decGen 24)) (E := decPackage 24 p25) (σ := decSigma 24 sigma)
    h5_base_varsIn h5_base_charge (disjoint_old_sel check_wf) h5_completion h5_ext7
  have h13 : 7 + (2 - 1) * (7 - 1) = 13 := by norm_num
  rw [h13] at h
  exact h

/-- The exported degree-8 Nullstellensatz refutation of the height-5 pyramid. -/
theorem h5_ns8 : (1 : Poly (Fin 24)) ∈ R (oldSet 24 21) 8 (base.map (decGen 24)) :=
  checkExt_sound_R check_ns8

/-! ## The planted false variants are false (their negations, proved; `FalseG.lean` must reject the plants) -/

theorem plant1_false : Enc.checkCompletion 24 21 2 p25 sigmaZero = false := by decide +kernel
theorem plant2_false : Enc.checkCompletion 24 21 1 p25 sigma = false := by decide +kernel
theorem plant3_false : Enc.checkExt 24 21 8 base ⟨[]⟩ ns8.tail = false := by decide +kernel
theorem plant4_false : Enc.checkExt 24 21 7 base ⟨[]⟩ ns8 = false := by decide +kernel
theorem plant5_false : Enc.checkExt 24 21 6 base p25 ext7 = false := by decide +kernel
theorem plant6_false : ¬ 6 ≤ (17 / 2 + (2 - 1)) / 2 + 1 := by decide

end ENS.H5
