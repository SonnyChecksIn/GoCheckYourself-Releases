import Lean
import OAI.Geometry.SmoothPoincare

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let root : Name := `OAI.Geometry.SmoothPoincare.smooth_dimension_four_false
  let mut q : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut idx := 0
  while idx < q.size do
    let n := q[idx]!
    idx := idx + 1
    if !seen.contains n then
      seen := seen.insert n
      if let some ci := env.find? n then
        for u in ci.type.getUsedConstants do q := q.push u
        if let some v := ci.value? true then
          for u in v.getUsedConstants do q := q.push u
  IO.println s!"SMOOTH_POINCARE_BFS_SIZE={seen.size}"
  let targets : Array Name := #[
    `OAI.GeometricTopology.InvarianceOfDomain.open_eqdim,
    `OAI.GeometricTopology.InvarianceOfDomain.image_mem_nhds,
    `OAI.GeometricTopology.Schoenflies.interior_homeomorphic_of_double,
    `OAI.GeometricTopology.Schoenflies.ProperQuotient.homeomorphic_of_one_fiber,
    `OAI.Analysis.Sard.measure_criticalValues,
    `OAI.AlgebraicTopology.VanKampen.StarCover.mapping,
    `OAI.Yamabe.Uhlenbeck.Compactness.compact_fixed,
    `OAI.Yamabe.Uhlenbeck.Compactness.compact,
    `OAI.DifferentialTopology.hadamard_lemma,
    `OAI.DifferentialTopology.SmoothAt.morse_lemma,
    `OAI.Analysis.Fredholm.isFredholm_of_parametrices,
    `OAI.Yamabe.Dirac.weitzenbock,
    `OAI.Yamabe.Dirac.lichnerowicz,
    `OAI.AlgebraicTopology.AugmentedSingular.excision,
    `OAI.GeometricTopology.Shrinking.BingCondition.approximable,
    `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2,
    `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler,
    `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy
  ]
  for t in targets do
    IO.println s!"IN_SP_CONE {t} = {seen.contains t}"
