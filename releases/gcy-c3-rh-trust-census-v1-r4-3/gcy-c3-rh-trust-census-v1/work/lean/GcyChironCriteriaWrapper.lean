import Lean
import Mathlib
import RHCriteriaOnGRH

namespace GcyChironCriteriaAudit

#print axioms _root_.riemannHypothesis
#print axioms LeanClassics.FCRH.RiemannHypothesis.li_criterion_rhs
#print axioms LeanClassics.FCRH.RiemannHypothesis.beurling_nyman_criterion_rhs
#print axioms LeanClassics.FCRH.RiemannHypothesis.weil_positivity_criterion_rhs

section ConeCensus
open Lean

private def isUpstreamName (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "LeanClassics" || s.startsWith "Zeta23" || s.startsWith "GRH"

#eval show MetaM Unit from do
  let env ← getEnv
  let roots : Array Name := #[
    `LeanClassics.FCRH.RiemannHypothesis.li_criterion_rhs,
    `LeanClassics.FCRH.RiemannHypothesis.beurling_nyman_criterion_rhs,
    `LeanClassics.FCRH.RiemannHypothesis.weil_positivity_criterion_rhs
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

end GcyChironCriteriaAudit
