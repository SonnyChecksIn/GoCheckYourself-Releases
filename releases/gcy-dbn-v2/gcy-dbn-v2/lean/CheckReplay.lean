/-
  CheckReplay.lean
  Standalone zero-Mathlib Lean 4.34.1 kernel-replay verifier (`trustLevel := 0`).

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
    4. Walks every transitive constant dependency of EVERY local constant in `<ModuleName>`
       and every `<TargetDecl>` directly inside the replayed `Kernel.Environment` and enforces
       that ONLY `propext` may appear — explicitly rejecting `Classical.choice`, `Quot.sound`,
       `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
    5. Emits:
       - `CANONICAL_HELPER <cName> levels=[...] type=<expr> val=<expr>` for EVERY local non-theorem
         constant (definitions, inductives, constructors, recursors) so downstream verification
         pins transitive helper values (preventing helper-redefinition forgery);
       - `DECL_OK <TargetDecl> axioms=[...]` with exact sorted axiom sets;
       - `DECL_TYPE <TargetDecl> levels=[...] <expr>` with exact canonical kernel `Expr` types
         (preventing weakened counterfeit statements such as `theorem foo : True := trivial`).
-/

import Lean

open Lean

def allowedAxioms : List Name :=
  [`propext]

partial def exprCanonical : Expr -> String
  | .bvar idx => s!"(bvar {idx})"
  | .fvar id => s!"(fvar {id.name})"
  | .mvar id => s!"(mvar {id.name})"
  | .sort u => s!"(sort {u})"
  | .const nm lvls =>
    let ls := String.intercalate "," (lvls.map toString)
    s!"(const {nm} [{ls}])"
  | .app f a => s!"(app {exprCanonical f} {exprCanonical a})"
  | .lam _ ty body bi => s!"(lam {reprStr bi} {exprCanonical ty} {exprCanonical body})"
  | .forallE _ ty body bi => s!"(forall {reprStr bi} {exprCanonical ty} {exprCanonical body})"
  | .letE _ ty val body nondep =>
    s!"(let {nondep} {exprCanonical ty} {exprCanonical val} {exprCanonical body})"
  | .lit (.natVal n) => s!"(nat {n})"
  | .lit (.strVal s) => s!"(str {reprStr s})"
  | .mdata _ e => exprCanonical e
  | .proj nm idx s => s!"(proj {nm} {idx} {exprCanonical s})"

def fmtLevels (lvls : List Name) : String :=
  "[" ++ String.intercalate "," (lvls.map toString) ++ "]"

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
    let depImports := modData.imports.filter (fun imp => imp.module != modName)
    let baseEnv ← importModules depImports {} (trustLevel := 0)
    let replayedKEnv ← Kernel.Environment.replay newConsts baseEnv.toKernelEnv
    -- Check axioms across ALL local module constants and emit canonical body pins for all non-theorem constants
    for cName in modData.constNames do
      let some cinfo := replayedKEnv.find? cName
        | throw <| IO.userError s!"REJECTED: local constant {cName} missing after kernel replay"
      let cAxs := collectKernelAxioms replayedKEnv cName
      for ax in cAxs do
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in local constant {cName}"
      match cinfo with
      | .thmInfo _ => pure ()
      | .defnInfo d =>
        IO.println s!"  CANONICAL_HELPER {cName} levels={fmtLevels d.levelParams} type={exprCanonical d.type} val={exprCanonical d.value}"
      | other =>
        IO.println s!"  CANONICAL_HELPER {cName} levels={fmtLevels other.levelParams} type={exprCanonical other.type} val=<non-defn:{other.name}>"
    for dStr in declStrs do
      let dName := dStr.toName
      let some cinfo := replayedKEnv.find? dName
        | throw <| IO.userError s!"REJECTED: target declaration {dName} missing after kernel replay"
      let axs := collectKernelAxioms replayedKEnv dName
      for ax in axs do
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {dName}"
      let axList := (axs.toList.map toString).mergeSort (· < ·)
      IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}]"
      IO.println s!"  DECL_TYPE {dName} levels={fmtLevels cinfo.levelParams} {exprCanonical cinfo.type}"
    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} trustLevel=0"
