/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay verifier (`trustLevel := 0`),
  using Lean's built-in `Lean.Kernel.Environment.replay` kernel checker.

  Usage (after compiling `<Module>.lean` to `<Module>.olean` with LEAN_PATH set):
    lean --run CheckReplay.lean <ModuleName> <TargetDecl1> <TargetDecl2> ...

  Checks enforced:
    1. Imports `<ModuleName>` with `trustLevel := 0`.
    2. Inspects every constant defined in `<ModuleName>`:
       - Rejects any custom `axiomInfo` declaration.
       - Rejects any `unsafe` declaration.
       - Rejects any `opaqueInfo` (uninspected opaque definitions).
    3. Replays ALL constants defined in `<ModuleName>` through the Lean 4.34.1 kernel
       via `Lean.Kernel.Environment.replay` from a clean `trustLevel := 0` import of its dependencies.
    4. Walks every transitive constant dependency of every `<TargetDecl>` directly inside
       the replayed `Kernel.Environment` and enforces that ONLY standard Lean axioms
       (`propext`, `Classical.choice`, `Quot.sound`) appear — explicitly rejecting `sorryAx`,
       `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

import Lean

open Lean

def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

partial def collectKernelAxioms (kenv : Kernel.Environment) (root : Name) : Array Name :=
  let rec visit (stack : List Name) (seen : Std.HashSet Name) (axs : Array Name) : Array Name :=
    match stack with
    | [] => axs
    | nm :: rest =>
      if seen.contains nm then
        visit rest seen axs
      else
        let seen' := seen.insert nm
        match kenv.find? nm with
        | none => visit rest seen' axs
        | some (.axiomInfo _) => visit rest seen' (axs.push nm)
        | some cinfo =>
          let deps := cinfo.getUsedConstantsAsSet.toList
          visit (deps ++ rest) seen' axs
  visit [root] {} #[]

def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    IO.eprintln "Usage: lean --run CheckReplay.lean <ModuleName> <Decl1> [Decl2 ...]"
    IO.Process.exit 2
  | modStr :: declStrs =>
    initSearchPath (← findSysroot)
    let modName := modStr.toName
    let env ← importModules #[{ module := modName }] {} (trustLevel := 0)
    let some modIdx := env.getModuleIdx? modName
      | throw <| IO.userError s!"Module {modName} not found in imported environment"
    let modData := env.header.moduleData[modIdx.toNat]!
    let mut newConsts : Std.HashMap Name ConstantInfo := {}
    let mut constCount : Nat := 0
    for cName in modData.constNames do
      match env.find? cName with
      | none =>
        throw <| IO.userError s!"Constant {cName} listed in module data but missing from env"
      | some cinfo =>
        if cinfo.isUnsafe then
          throw <| IO.userError s!"REJECTED: unsafe constant {cName}"
        match cinfo with
        | .axiomInfo _ =>
          throw <| IO.userError s!"REJECTED: custom axiom {cName}"
        | .opaqueInfo _ =>
          throw <| IO.userError s!"REJECTED: opaque constant {cName}"
        | _ => pure ()
        newConsts := newConsts.insert cName cinfo
        constCount := constCount + 1
    -- Replay all module constants through Lean 4.34.1 Kernel.Environment.replay at trustLevel := 0
    let depImports := modData.imports.filter (fun imp => imp.module != modName)
    let baseEnv ← importModules depImports {} (trustLevel := 0)
    let replayedKEnv ← Kernel.Environment.replay newConsts baseEnv.toKernelEnv
    -- Verify each target declaration exists in replayedKEnv and uses only allowed axioms
    for dStr in declStrs do
      let dName := dStr.toName
      if (replayedKEnv.find? dName).isNone then
        throw <| IO.userError s!"REJECTED: target declaration {dName} missing after kernel replay"
      let axs := collectKernelAxioms replayedKEnv dName
      for ax in axs do
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {dName}"
      let axList := axs.toList.map toString
      IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}]"
    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} trustLevel=0"
