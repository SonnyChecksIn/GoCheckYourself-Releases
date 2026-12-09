import Lean
import Mathlib
import Solution

namespace GcyAudit

/-- Independent pure-Mathlib statement of Theorem 1.1 on `ℓ²(ℕ, ℂ)` (zero upstream symbols). -/
def GcyOnL2 : Prop :=
  ∃ T : ↥(lp (fun _ : ℕ => ℂ) 2) →L[ℂ] ↥(lp (fun _ : ℕ => ℂ) 2),
    ∀ M : Submodule ℂ ↥(lp (fun _ : ℕ => ℂ) 2),
      IsClosed (M : Set ↥(lp (fun _ : ℕ => ℂ) 2)) →
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- Independent pure-Mathlib statement of the Hilbert-space Invariant Subspace Problem (zero upstream symbols). -/
def GcyISP : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

/-- Independent pure-Mathlib existential form (zero upstream symbols). -/
def GcyHilbertSpaceForm : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
    ∃ T : H →L[ℂ] H, ∀ M : Submodule ℂ H,
      IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

theorem gcy_onL2 : GcyOnL2 := Solution.onL2
theorem gcy_not_ISP : ¬ GcyISP := Solution.not_ISP
theorem gcy_hilbert_space_form : GcyHilbertSpaceForm := Solution.hilbert_space_form

#print axioms Solution.onL2
#print axioms Solution.not_ISP
#print axioms Solution.hilbert_space_form
#print axioms IspMinimal.exists_no_invariant_subspace
#print axioms IspMinimal.theorem
#print axioms GcyAudit.gcy_onL2
#print axioms GcyAudit.gcy_not_ISP
#print axioms GcyAudit.gcy_hilbert_space_form

section ConeCensus
open Lean

private def isUpstreamName (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "IspMinimal" || s.startsWith "Statement" || s.startsWith "Solution"

#eval show MetaM Unit from do
  let env ← getEnv
  let roots : Array Name := #[
    `Solution.onL2,
    `Solution.not_ISP,
    `Solution.hilbert_space_form,
    `GcyAudit.gcy_onL2,
    `GcyAudit.gcy_not_ISP,
    `GcyAudit.gcy_hilbert_space_form
  ]
  let mut q : Array Name := roots
  let mut seen : NameSet := {}
  let mut idx := 0
  let mut ax := 0
  let mut axCore := 0
  let mut axUpstream := 0
  let mut op := 0
  let mut opCore := 0
  let mut opUpstream := 0
  let mut thm := 0
  let mut df := 0
  let mut ind := 0
  let mut ct := 0
  let mut rc := 0
  let mut qt := 0
  let mut sorryCnt := 0
  let mut reduceBoolCnt := 0
  let mut trustCompilerCnt := 0
  while idx < q.size do
    let n := q[idx]!
    idx := idx + 1
    if !seen.contains n then
      seen := seen.insert n
      if n == ``sorryAx then sorryCnt := sorryCnt + 1
      if n == `Lean.ofReduceBool then reduceBoolCnt := reduceBoolCnt + 1
      if n == `Lean.trustCompiler then trustCompilerCnt := trustCompilerCnt + 1
      if let some ci := env.find? n then
        match ci with
        | .axiomInfo _ =>
          ax := ax + 1
          if isUpstreamName n then
            axUpstream := axUpstream + 1
            IO.println s!"CONE_AXIOM_UPSTREAM={n}"
          else
            axCore := axCore + 1
            IO.println s!"CONE_AXIOM_CORE={n}"
        | .opaqueInfo _ =>
          op := op + 1
          if isUpstreamName n then
            opUpstream := opUpstream + 1
            IO.println s!"CONE_OPAQUE_UPSTREAM={n}"
          else
            opCore := opCore + 1
            IO.println s!"CONE_OPAQUE_CORE={n}"
        | .thmInfo _ => thm := thm + 1
        | .defnInfo _ => df := df + 1
        | .inductInfo _ => ind := ind + 1
        | .ctorInfo _ => ct := ct + 1
        | .recInfo _ => rc := rc + 1
        | .quotInfo _ => qt := qt + 1
        for u in ci.type.getUsedConstants do q := q.push u
        if let some v := ci.value? true then
          for u in v.getUsedConstants do q := q.push u
  IO.println s!"CONE_STATS total={seen.size} ax={ax} (core_mathlib={axCore} upstream={axUpstream}) op={op} (core_mathlib={opCore} upstream={opUpstream}) thm={thm} def={df} ind={ind} ctor={ct} rec={rc} quot={qt} sorryAx={sorryCnt} Lean.ofReduceBool={reduceBoolCnt} Lean.trustCompiler={trustCompilerCnt}"

end ConeCensus

end GcyAudit
