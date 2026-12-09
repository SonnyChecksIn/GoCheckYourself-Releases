import TheoremI.Instances
import TheoremI.Refute
import TheoremI.RefuteData
import TheoremI.Survival2
import TheoremI.Survival12

/-!
# Requirement 6(b), the two sides of the Horn-pyramid boundary, both checked by the Lean kernel

23 October 2026.

Height-4 Horn pyramid, budget 5, base design `ℓ₀` (CHECKS.md table B), chain `d:7, d:337, d:2684, d:2871`
(`Instances.lean`: `d:7` accepted, the other three refused for `ℓ₀`).

* **Survival where the test refuses (Proposition I.6).** Literal degree-5 designs of `(F, d:337)` and of
  `(F, d:7 ∪ d:337)` (found by Gaussian elimination in Python, stored as mask trees in `DesignData.lean`) are
  re-checked row by row by the kernel (`Survival2.lean`, `Survival12.lean`, through `checkDesign_of_parts`):
  `1 ∉ C_5(F, d:337)` and `1 ∉ C_5(F, d:7 ∪ d:337)`, although `d:337` is refused for `ℓ₀`.  So the per-step
  condition is sufficient (Theorem I) but not necessary (`converse_false`): "`1 ∉ C_5(F, E)` implies `E` passes
  for `ℓ₀`" is refuted inside the build.
* **The break at `d:2871` (Proposition I.5 and Proposition 6).** The battery's 502-row certificate, re-encoded as a
  sum certificate (`RefuteData.lean`), is checked by the kernel (`checkSum`): `1 ∈ R_5 + Σ_{i≤4} C_5(F, P_i)`, hence
  `1 ∈ C_5(F, P_1 ∪ P_2 ∪ P_3 ∪ P_4)` (the obstruction breaks at the fourth package), and by `forced_refusal_step`
  EVERY base functional with `ℓ 1 = 1` that passes `d:7`, `d:337`, `d:2684` must refuse `d:2871`.
-/

open ENS ENS.Data ENS.Instances

namespace ENS.Instances

/-! ## Survival: literal designs where the per-step test refuses -/

/-- `1 ∉ C_5(F, d:337)`: a literal design exists, although `d:337` is refused for `ℓ₀` (`pyr_refused2`). -/
theorem pyr_survive2 : ¬ HasExtRefutation pOld 5 pF pP2 := checkDesign_not_hasExtRefutation s2_check

/-- `1 ∉ C_5(F, d:7 ∪ d:337)`: the obstruction survives the second step although the test refuses it. -/
theorem pyr_survive12 : ¬ HasExtRefutation pOld 5 pF (pP1.union pP2) := by
  have h := checkDesign_not_hasExtRefutation s12_check
  rwa [decPackage_union] at h

/-- **Proposition I.6, formally.** For the base design `ℓ₀` of the pyramid, the converse of Theorem I's step is
false: `1 ∉ C_5(F, E)` does not imply that `E` passes the per-step test for `ℓ₀`. -/
theorem converse_false :
    ¬ ∀ E : Package (Fin 32), ¬ HasExtRefutation pOld 5 pF E → Passes pOld pEll 5 pF E :=
  fun h => pyr_refused2 (h pP2 pyr_survive2)

/-- The same with the union: the test refuses `d:337` while `1 ∉ C_5(F, d:7 ∪ d:337)`. -/
theorem pyr_refused_but_survives :
    ¬ Passes pOld pEll 5 pF pP2 ∧ ¬ HasExtRefutation pOld 5 pF pP2 ∧ ¬ HasExtRefutation pOld 5 pF (pP1.union pP2) :=
  ⟨pyr_refused2, pyr_survive2, pyr_survive12⟩

/-! ## The break: the sum certificate at `d:2871` -/

set_option maxRecDepth 1000000 in
theorem pyr_sumCert :
    Enc.checkSum 32 15 5 pyrBase [(pyrP1, 0), (pyrP2, 5), (pyrP3, 9), (pyrP4, 14)] pyrSumCert = true := by
  decide +kernel

/-- `1 ∈ Σ_{i≤4} C_5(F, P_i)` (base rows included through `C_5(F, P_1) ⊇ R_5`). -/
theorem pyr_one_mem_sum : (1 : Poly (Fin 32)) ∈ ⨆ E ∈ [pP1, pP2, pP3, pP4], C pOld 5 pF E := by
  have h := checkSum_sound pyr_sumCert
  simp only [List.map_cons, List.map_nil] at h
  exact h

/-- **The obstruction breaks at the fourth package** (Proposition 6): `1 ∈ C_5(F, d:7 ∪ d:337 ∪ d:2684 ∪ d:2871)`. -/
theorem pyr_break4 : HasExtRefutation pOld 5 pF (Package.unionList [pP1, pP2, pP3, pP4]) :=
  one_mem_C_unionList_of_mem_sup _ _ pyr_one_mem_sum

/-- **Proposition I.5 at the boundary.** Every base functional with `ℓ 1 = 1` that passes the initial three packages
refuses `d:2871`; the refusal of `ℓ₀` there (`pyr_refused4`) is forced, not a weakness of `ℓ₀`. -/
theorem pyr_forced_any (ℓ : Poly (Fin 32) →ₗ[ZMod 2] ZMod 2) (h1 : ℓ 1 = 1)
    (hpass : ∀ E ∈ [pP1, pP2, pP3], Passes pOld ℓ 5 pF E) : ¬ Passes pOld ℓ 5 pF pP4 :=
  forced_refusal_step pOld h1 [pP1, pP2, pP3] pP4 hpass pyr_one_mem_sum

/-- The two sides together: the chain survives through step 2 where the test refuses, and breaks at step 4 where
the test must refuse. -/
theorem pyr_boundary :
    ¬ HasExtRefutation pOld 5 pF pP1 ∧ ¬ HasExtRefutation pOld 5 pF (pP1.union pP2) ∧
    HasExtRefutation pOld 5 pF (Package.unionList [pP1, pP2, pP3, pP4]) :=
  ⟨pyr_obstruction1.2, pyr_survive12, pyr_break4⟩

end ENS.Instances

#print axioms ENS.Instances.pyr_survive2
#print axioms ENS.Instances.pyr_survive12
#print axioms ENS.Instances.converse_false
#print axioms ENS.Instances.pyr_refused_but_survives
#print axioms ENS.Instances.pyr_one_mem_sum
#print axioms ENS.Instances.pyr_break4
#print axioms ENS.Instances.pyr_forced_any
#print axioms ENS.Instances.pyr_boundary
