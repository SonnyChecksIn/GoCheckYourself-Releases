import Lean
import Mathlib.Geometry.Manifold.PoincareConjecture
import OAI.Geometry.SmoothPoincare
import OAI.Yamabe.ExoticSphere
import OAI.Yamabe.Surgery.EulerCharacteristic.FillingConnected
import OAI.GeometricTopology.SphereRecognition.EulerCharacteristic

namespace GcyFreedmanAudit

open scoped Manifold ContDiff ContinuousMap

/-- Pure-Mathlib statement of Freedman's topological 4D Poincaré conjecture
restricted to compact, Hausdorff, smooth (C^∞) 4-manifolds (no `OAI.*` symbols in type). -/
def GcySmoothTopPoincareFour : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M],
    Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

theorem gcy_smooth_top_poincare_4 : GcySmoothTopPoincareFour := by
  intro M _ _ _ _ _ heq
  exact OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy heq

/-- Verify `SecondCountableTopology M` is derived internally from `[ChartedSpace] [CompactSpace]`. -/
theorem second_countable_of_compact_chart
    (M : Type) [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] :
    SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M

#check OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy
#check OAI.GeometricTopology.SphereRecognition.homeomorphic_of_disk_extensions
#check OAI.GeometricTopology.SphereRecognition.homotopy_of_H2
#check OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2
#check OAI.GeometricTopology.SphereRecognition.H2_of_euler
#check OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler
#check OAI.GeometricTopology.SphereRecognition.recognize_doubled_level
#check OAI.DifferentialTopology.Handles.sphere_recognition_of_handle_moves
#check OAI.DifferentialTopology.Handles.handle_slide_principle
#check OAI.DifferentialTopology.Handles.finger_move_principle
#check OAI.DifferentialTopology.Handles.WhitneyDisk.whitney_move_of_tower_filling
#check OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk

#print axioms gcy_smooth_top_poincare_4
#print axioms second_countable_of_compact_chart
#print axioms OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy
#print axioms OAI.GeometricTopology.SphereRecognition.homeomorphic_of_disk_extensions
#print axioms OAI.GeometricTopology.SphereRecognition.homotopy_of_H2
#print axioms OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2
#print axioms OAI.GeometricTopology.SphereRecognition.H2_of_euler
#print axioms OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler
#print axioms OAI.GeometricTopology.SphereRecognition.recognize_doubled_level
#print axioms OAI.DifferentialTopology.Handles.sphere_recognition_of_handle_moves
#print axioms OAI.DifferentialTopology.Handles.handle_slide_principle
#print axioms OAI.DifferentialTopology.Handles.finger_move_principle
#print axioms OAI.DifferentialTopology.Handles.WhitneyDisk.whitney_move_of_tower_filling
#print axioms OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk

section DirectEdgesAndCone
open Lean

private def directDeps (env : Environment) (a : Name) : Array Name :=
  match env.find? a with
  | none => #[]
  | some ci => Id.run do
    let mut s : NameSet := {}
    for u in ci.type.getUsedConstants do
      s := s.insert u
    if let some v := ci.value? true then
      for u in v.getUsedConstants do
        s := s.insert u
    return s.toList.toArray

private def directUses (env : Environment) (a b : Name) : Bool :=
  (directDeps env a).contains b

private def printDirectOai (env : Environment) (a : Name) : IO Unit := do
  let oais := (directDeps env a).filter (fun n => n.toString.startsWith "OAI.")
  IO.println s!"DIRECT_OAI_DEPS {a}: {oais.toList}"

private def runBfs (env : Environment) (root : Name) (tag : String) : IO Unit := do
  let mut q : Array Name := #[root]
  let mut seen : NameSet := {}
  let mut idx := 0
  let mut ax := 0
  let mut op := 0
  let mut thm := 0
  let mut df := 0
  let mut ind := 0
  let mut ct := 0
  let mut rc := 0
  let mut qt := 0
  while idx < q.size do
    let n := q[idx]!
    idx := idx + 1
    if !seen.contains n then
      seen := seen.insert n
      if let some ci := env.find? n then
        match ci with
        | .axiomInfo _ =>
            ax := ax + 1
            IO.println s!"{tag}_AXIOM={n}"
        | .opaqueInfo _ =>
            op := op + 1
            if n.toString.startsWith "OAI." then
              IO.println s!"{tag}_OAI_OPAQUE={n}"
        | .thmInfo _ => thm := thm + 1
        | .defnInfo _ => df := df + 1
        | .inductInfo _ => ind := ind + 1
        | .ctorInfo _ => ct := ct + 1
        | .recInfo _ => rc := rc + 1
        | .quotInfo _ => qt := qt + 1
        for u in ci.type.getUsedConstants do q := q.push u
        if let some v := ci.value? true then
          for u in v.getUsedConstants do q := q.push u
  IO.println s!"{tag}_STATS total={seen.size} ax={ax} op={op} thm={thm} def={df} ind={ind} ctor={ct} rec={rc} quot={qt}"

#eval show MetaM Unit from do
  let env ← getEnv
  let edges : Array (Name × Name) := #[
    (`GcyFreedmanAudit.gcy_smooth_top_poincare_4, `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy),
    (`OAI.Yamabe.Surgery.filling_homeomorphic, `OAI.Yamabe.Surgery.ExceptionalCap.recognize),
    (`OAI.Yamabe.Surgery.ExceptionalCap.recognize, `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler),
    (`OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler, `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2),
    (`OAI.GeometricTopology.SphereRecognition.homeomorphic_of_euler, `OAI.GeometricTopology.SphereRecognition.H2_of_euler),
    (`OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2, `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy),
    (`OAI.GeometricTopology.SphereRecognition.homeomorphic_of_H2, `OAI.GeometricTopology.SphereRecognition.homotopy_of_H2),
    (`OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy, `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_disk_extensions),
    (`OAI.GeometricTopology.SphereRecognition.homeomorphic_of_disk_extensions, `OAI.GeometricTopology.SphereRecognition.recognize_doubled_level),
    (`OAI.GeometricTopology.SphereRecognition.recognize_doubled_level, `OAI.DifferentialTopology.Handles.sphere_recognition_of_handle_moves),
    (`OAI.GeometricTopology.SphereRecognition.recognize_doubled_level, `OAI.DifferentialTopology.Handles.handle_slide_principle),
    (`OAI.GeometricTopology.SphereRecognition.recognize_doubled_level, `OAI.DifferentialTopology.Handles.finger_move_principle),
    (`OAI.GeometricTopology.SphereRecognition.recognize_doubled_level, `OAI.DifferentialTopology.Handles.WhitneyDisk.whitney_move_of_tower_filling),
    (`OAI.GeometricTopology.SphereRecognition.recognize_doubled_level, `OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk)
  ]
  for (a, b) in edges do
    IO.println s!"DIRECT_EDGE {a} -> {b} : {directUses env a b}"
  printDirectOai env `OAI.Yamabe.Surgery.filling_homeomorphic
  printDirectOai env `OAI.Yamabe.Surgery.ExceptionalCap.recognize
  printDirectOai env `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy
  printDirectOai env `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_disk_extensions
  printDirectOai env `OAI.GeometricTopology.SphereRecognition.recognize_doubled_level
  runBfs env `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy "SPHERE_HOMO"
  runBfs env `GcyFreedmanAudit.gcy_smooth_top_poincare_4 "GCY_FREEDMAN"

end DirectEdgesAndCone

end GcyFreedmanAudit
