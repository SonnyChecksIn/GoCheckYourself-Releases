/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay verifier (`trustLevel := 0`).
  Enforces:
    1. No custom axioms (`axiomInfo`), no `opaque` constants (`opaqueInfo`), no `unsafe` constants.
    2. Zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`
       across ALL local declarations in the module and all target declarations.
    3. Full kernel replay via `Lean.Kernel.Environment.replay` from a clean `trustLevel := 0` base env.
    4. Exact canonical `(levelParams, Expr)` type serialization (`DECL_TYPE`) for every target
       declaration AND exact canonical `(kind, levelParams, type, value)` serialization (`LOCAL_DECL`)
       for every local non-theorem declaration used transitively by the target declarations —
       defeating both `: True := trivial` theorem spoofing and `def helper := ...` helper spoofing.

  Usage:
    lean --run CheckReplay.lean <ModuleName> <TargetDecl1> <TargetDecl2> ...
-/

import Lean

open Lean

def allowedAxioms : List Name :=
  [`propext, `Quot.sound]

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

partial def collectTransitiveLocal (kenv : Kernel.Environment) (localSet : Std.HashSet Name) (roots : List Name) : Array Name :=
  let rec visit (stack : List Name) (seen : Std.HashSet Name) (acc : Array Name) : Array Name :=
    match stack with
    | [] => acc
    | nm :: rest =>
      if seen.contains nm then
        visit rest seen acc
      else
        let seen' := seen.insert nm
        match kenv.find? nm with
        | none => visit rest seen' acc
        | some cinfo =>
          let acc' := if localSet.contains nm then acc.push nm else acc
          let deps := cinfo.getUsedConstantsAsSet.toList.filter (fun d => localSet.contains d)
          visit (deps ++ rest) seen' acc'
  visit roots {} #[]

partial def levelCanon : Level → String
  | .zero => "0"
  | .succ u => "(S " ++ levelCanon u ++ ")"
  | .max u v => "(M " ++ levelCanon u ++ " " ++ levelCanon v ++ ")"
  | .imax u v => "(I " ++ levelCanon u ++ " " ++ levelCanon v ++ ")"
  | .param n => "(P " ++ toString n ++ ")"
  | .mvar id => "(MV " ++ toString id.name ++ ")"

def levelParamsCanon (ps : List Name) : String :=
  "[" ++ String.intercalate "," (ps.map toString) ++ "]"

partial def exprCanon : Expr → String
  | .bvar i => "#" ++ toString i
  | .fvar id => "(F " ++ toString id.name ++ ")"
  | .mvar id => "(M " ++ toString id.name ++ ")"
  | .sort u => "(U " ++ levelCanon u ++ ")"
  | .const n us =>
      "(C " ++ toString n ++ " [" ++ String.intercalate "," (us.map levelCanon) ++ "])"
  | .app f a => "(" ++ exprCanon f ++ " " ++ exprCanon a ++ ")"
  | .lam _ ty body _ => "(L " ++ exprCanon ty ++ " " ++ exprCanon body ++ ")"
  | .forallE _ ty body _ => "(Pi " ++ exprCanon ty ++ " " ++ exprCanon body ++ ")"
  | .letE _ ty val body _ =>
      "(Let " ++ exprCanon ty ++ " " ++ exprCanon val ++ " " ++ exprCanon body ++ ")"
  | .lit (.natVal v) => "(N " ++ toString v ++ ")"
  | .lit (.strVal s) => "(Str " ++ reprStr s ++ ")"
  | .mdata _ e => exprCanon e
  | .proj n i e => "(Proj " ++ toString n ++ " " ++ toString i ++ " " ++ exprCanon e ++ ")"

def localDeclCanon (cinfo : ConstantInfo) : Option String :=
  let lp := levelParamsCanon cinfo.levelParams
  let ty := exprCanon cinfo.type
  match cinfo with
  | .defnInfo v =>
      some s!"defn {lp} {ty} ||| {exprCanon v.value}"
  | .inductInfo v =>
      let ctors := String.intercalate "," (v.ctors.map toString)
      some s!"induct {lp} {ty} ||| params={v.numParams} indices={v.numIndices} ctors=[{ctors}]"
  | .ctorInfo v =>
      some s!"ctor {lp} {ty} ||| induct={v.induct} cidx={v.cidx} params={v.numParams} fields={v.numFields}"
  | .recInfo v =>
      let rules := String.intercalate ";" (v.rules.map fun r => s!"{r.ctor}:{r.nfields}:{exprCanon r.rhs}")
      some s!"rec {lp} {ty} ||| rules=[{rules}]"
  | .quotInfo v =>
      let k := match v.kind with
        | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
      some s!"quot {lp} {ty} ||| kind={k}"
  | .thmInfo _ => none
  | .axiomInfo _ => some s!"axiom {lp} {ty}"
  | .opaqueInfo _ => some s!"opaque {lp} {ty}"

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
    let mut localSet : Std.HashSet Name := {}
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
        localSet := localSet.insert cName
        constCount := constCount + 1
    let depImports := modData.imports.filter (fun imp => imp.module != modName)
    let baseEnv ← importModules depImports {} (trustLevel := 0)
    let replayedKEnv ← Kernel.Environment.replay newConsts baseEnv.toKernelEnv

    -- Enforce zero Classical.choice and allow-listed axioms across ALL local declarations
    let mut classicalCount : Nat := 0
    for cName in modData.constNames do
      let axs := collectKernelAxioms replayedKEnv cName
      for ax in axs do
        if ax == `Classical.choice then
          classicalCount := classicalCount + 1
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in local declaration {cName}"

    let targetNames := declStrs.map String.toName
    for dName in targetNames do
      let some cinfo := replayedKEnv.find? dName
        | throw <| IO.userError s!"REJECTED: target declaration {dName} missing after kernel replay"
      let axs := collectKernelAxioms replayedKEnv dName
      for ax in axs do
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {dName}"
      let axList := (axs.toList.map toString).mergeSort (· ≤ ·)
      IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}]"
      IO.println s!"  DECL_TYPE {dName} {levelParamsCanon cinfo.levelParams} {exprCanon cinfo.type}"

    -- B3+: Emit canonical (kind, levelParams, type, value) for EVERY local non-theorem declaration in the module
    let sortedLocal := (modData.constNames.toList.map toString).mergeSort (· ≤ ·)
    let mut localDeclCount : Nat := 0
    for nmStr in sortedLocal do
      let nm := nmStr.toName
      if let some cinfo := replayedKEnv.find? nm then
        if let some canon := localDeclCanon cinfo then
          IO.println s!"  LOCAL_DECL {nm} {canon}"
          localDeclCount := localDeclCount + 1

    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} localDefs={localDeclCount} classicalChoice={classicalCount} trustLevel=0"
