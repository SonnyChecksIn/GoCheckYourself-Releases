/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay verifier (`trustLevel := 0`).
  Enforces:
  - No custom axioms, no opaque constants, no unsafe constants.
  - Zero `Classical.choice` across ALL local module declarations (`allowedAxioms := [`propext, `Quot.sound]`).
  - Full kernel replay via `Kernel.Environment.replay`.
  - Canonical structural `Expr` serialization of:
      (a) EVERY target theorem's `(levelParams, type)` (`CANONICAL_TARGET` / `DECL_TYPE`), and
      (b) EVERY local non-theorem definition/inductive/ctor/recursor's `(levelParams, type, value)`
          (`CANONICAL_HELPER` / `LOCAL_DEF` / `LOCAL_IND` / `LOCAL_CTOR` / `LOCAL_REC`)
    so neither weakened theorem statements (`: True := trivial`) nor mutated local helper bodies
    can slip past kernel replay.

  Usage:
    lean --run CheckReplay.lean [--emit-canonical] <ModuleName> <TargetDecl1> [TargetDecl2 ...]
-/

import Lean

open Lean

def allowedAxioms : List Name :=
  [`propext, `Quot.sound]

partial def levelSig : Level → String
  | .zero => "0"
  | .succ l => s!"S({levelSig l})"
  | .max l1 l2 => s!"M({levelSig l1},{levelSig l2})"
  | .imax l1 l2 => s!"I({levelSig l1},{levelSig l2})"
  | .param n => s!"P({n})"
  | .mvar m => s!"MV({m.name})"

partial def exprCanon : Expr → String
  | .bvar i => s!"B({i})"
  | .fvar id => s!"F({id.name})"
  | .mvar id => s!"MV({id.name})"
  | .sort l => s!"U({levelSig l})"
  | .const n ls => s!"C({n};[{String.intercalate "," (ls.map levelSig)}])"
  | .app f a => s!"A({exprCanon f},{exprCanon a})"
  | .lam _ t b _ => s!"L({exprCanon t},{exprCanon b})"
  | .forallE _ t b _ => s!"Pi({exprCanon t},{exprCanon b})"
  | .letE _ t v b _ => s!"Let({exprCanon t},{exprCanon v},{exprCanon b})"
  | .lit (.natVal n) => s!"N({n})"
  | .lit (.strVal s) => s!"Str({s.length}:{s})"
  | .mdata _ e => exprCanon e
  | .proj n i e => s!"Pr({n},{i},{exprCanon e})"

def lpSig (lps : List Name) : String :=
  String.intercalate "," (lps.map toString)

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
  let (emitCanonical, restArgs) :=
    match args with
    | "--emit-canonical" :: tl => (true, tl)
    | other => (true, other)
  match restArgs with
  | [] =>
    IO.eprintln "Usage: lean --run CheckReplay.lean [--emit-canonical] <ModuleName> <Decl1> [Decl2 ...]"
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

    -- Check ALL local kernel declarations in replayedKEnv for zero Classical.choice
    -- and emit canonical non-theorem helper signatures (B3+).
    let mut classicalAllCount : Nat := 0
    let sortedNames := modData.constNames.qsort (fun a b => toString a < toString b)
    for cName in sortedNames do
      match replayedKEnv.find? cName with
      | none => pure ()
      | some ciLocal =>
        let axsAll := collectKernelAxioms replayedKEnv cName
        for ax in axsAll do
          if ax == `Classical.choice then
            classicalAllCount := classicalAllCount + 1
          if !(allowedAxioms.contains ax) then
            throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in local constant {cName}"
        if emitCanonical then
          match ciLocal with
          | .defnInfo d =>
            IO.println s!"  CANONICAL_HELPER DEF {cName} lp=[{lpSig d.levelParams}] type={exprCanon d.type} val={exprCanon d.value}"
          | .inductInfo ind =>
            let cs := String.intercalate "," (ind.ctors.map toString)
            IO.println s!"  CANONICAL_HELPER IND {cName} lp=[{lpSig ind.levelParams}] np={ind.numParams} type={exprCanon ind.type} ctors=[{cs}]"
          | .ctorInfo ct =>
            IO.println s!"  CANONICAL_HELPER CTOR {cName} lp=[{lpSig ct.levelParams}] type={exprCanon ct.type}"
          | .recInfo rc =>
            IO.println s!"  CANONICAL_HELPER REC {cName} lp=[{lpSig rc.levelParams}] type={exprCanon rc.type}"
          | .thmInfo _ => pure ()
          | _ =>
            throw <| IO.userError s!"REJECTED: unexpected constant kind for {cName}"

    let mut classicalCount : Nat := 0
    for dStr in declStrs do
      let dName := dStr.toName
      let some ci := replayedKEnv.find? dName
        | throw <| IO.userError s!"REJECTED: target declaration {dName} missing after kernel replay"
      let axs := collectKernelAxioms replayedKEnv dName
      for ax in axs do
        if ax == `Classical.choice then
          classicalCount := classicalCount + 1
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {dName}"
      let axList := (axs.qsort (fun a b => toString a < toString b)).toList.map toString
      IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}]"
      if emitCanonical then
        IO.println s!"  CANONICAL_TARGET {dName} lp=[{lpSig ci.levelParams}] type={exprCanon ci.type}"
    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} classicalChoice={classicalCount} classicalChoiceAll={classicalAllCount} trustLevel=0"
