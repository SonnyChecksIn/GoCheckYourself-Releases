/-
  CheckReplay.lean
  Unified Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay verifier (`trustLevel := 0`)
  for all 4 standalone Hodge Conjecture corpus modules:
    1. HodgeFermatPhase01  (23 public target theorems)
    2. HodgeAllFermatLane  (35 public target theorems)
    3. HodgeTurn2ACM       (41 public target theorems)
    4. HodgeTurn2BDelsarte (27 public target theorems)
  Total: 126 pinned target theorems + 100% of transitive local helper/data definitions.

  Enforces:
  - No custom axioms (`axiomInfo`), no opaque constants (`opaqueInfo`), no unsafe constants (`isUnsafe`).
  - Zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool` (`allowedAxioms := [`propext, `Quot.sound]`).
  - Full kernel replay via `Kernel.Environment.replay` at `trustLevel := 0` for every module.
  - Strict B3+ canonical structural `(levelParams, Expr)` serialization of every target `.thmInfo`
    type (`CANONICAL_TARGET`) AND every transitive local helper/data definition occurring in those
    theorem types (`CANONICAL_HELPER`), hashed and verified against pinned FIPS 180-4 SHA-256
    digests by `scripts/verify_bundle.py`.

  Usage:
    lean --run CheckReplay.lean <Module1> <Target1,Target2,...> [<Module2> <Target1,...> ...]
-/

import Lean

open Lean

def allowedAxioms : List Name :=
  [`propext, `Quot.sound]

partial def levelToCanonical : Level → String
  | .zero => "0"
  | .succ l => "(S " ++ levelToCanonical l ++ ")"
  | .max a b => "(max " ++ levelToCanonical a ++ " " ++ levelToCanonical b ++ ")"
  | .imax a b => "(imax " ++ levelToCanonical a ++ " " ++ levelToCanonical b ++ ")"
  | .param n => "(param " ++ toString n ++ ")"
  | .mvar id => "(lmvar " ++ toString id.name ++ ")"

def biToCanonical : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "si"
  | .instImplicit => "ii"

partial def exprCanonAux (e : Expr) (acc : Array String) : Array String :=
  match e with
  | .bvar i => acc.push ("(bv " ++ toString i ++ ")")
  | .fvar id => acc.push ("(fv " ++ toString id.name ++ ")")
  | .mvar id => acc.push ("(mv " ++ toString id.name ++ ")")
  | .sort l => acc.push ("(sort " ++ levelToCanonical l ++ ")")
  | .const n ls =>
    acc.push ("(c " ++ toString n ++ " [" ++ String.intercalate "," (ls.map levelToCanonical) ++ "])")
  | .app f a =>
    let acc := acc.push "(a "
    let acc := exprCanonAux f acc
    let acc := acc.push " "
    let acc := exprCanonAux a acc
    acc.push ")"
  | .lam _ t b bi =>
    let acc := acc.push ("(lam " ++ biToCanonical bi ++ " ")
    let acc := exprCanonAux t acc
    let acc := acc.push " "
    let acc := exprCanonAux b acc
    acc.push ")"
  | .forallE _ t b bi =>
    let acc := acc.push ("(pi " ++ biToCanonical bi ++ " ")
    let acc := exprCanonAux t acc
    let acc := acc.push " "
    let acc := exprCanonAux b acc
    acc.push ")"
  | .letE _ t v b nd =>
    let acc := acc.push ("(let " ++ toString nd ++ " ")
    let acc := exprCanonAux t acc
    let acc := acc.push " "
    let acc := exprCanonAux v acc
    let acc := acc.push " "
    let acc := exprCanonAux b acc
    acc.push ")"
  | .lit (.natVal k) => acc.push ("(nat " ++ toString k ++ ")")
  | .lit (.strVal s) => acc.push ("(str " ++ reprStr s ++ ")")
  | .mdata _ inner => exprCanonAux inner acc
  | .proj n i s =>
    let acc := acc.push ("(proj " ++ toString n ++ " " ++ toString i ++ " ")
    let acc := exprCanonAux s acc
    acc.push ")"

def exprCanon (e : Expr) : String :=
  String.join (exprCanonAux e #[]).toList

def serializeTheoremSig (dName : Name) (tinfo : TheoremVal) : String :=
  let lvls := String.intercalate "," (tinfo.levelParams.map toString)
  "thm|" ++ toString dName ++ "|[" ++ lvls ++ "]|" ++ exprCanon tinfo.type

def serializeLocalConst (cName : Name) (cinfo : ConstantInfo) : String :=
  let lvls := String.intercalate "," (cinfo.levelParams.map toString)
  match cinfo with
  | .defnInfo v =>
    "def|" ++ toString cName ++ "|[" ++ lvls ++ "]|" ++ exprCanon v.type ++ "|" ++ exprCanon v.value
  | .inductInfo v =>
    let ctors := String.intercalate "," (v.ctors.map toString)
    "ind|" ++ toString cName ++ "|[" ++ lvls ++ "]|" ++ toString v.numParams ++ "|" ++
      toString v.numIndices ++ "|" ++ ctors ++ "|" ++ exprCanon v.type
  | .ctorInfo v =>
    "ctor|" ++ toString cName ++ "|[" ++ lvls ++ "]|" ++ toString v.induct ++ "|" ++
      toString v.cidx ++ "|" ++ toString v.numParams ++ "|" ++ toString v.numFields ++ "|" ++
      exprCanon v.type
  | .recInfo v =>
    "rec|" ++ toString cName ++ "|[" ++ lvls ++ "]|" ++ toString v.numParams ++ "|" ++
      toString v.numIndices ++ "|" ++ toString v.numMotives ++ "|" ++ toString v.numMinors ++ "|" ++
      exprCanon v.type
  | .thmInfo v =>
    "thm|" ++ toString cName ++ "|[" ++ lvls ++ "]|" ++ exprCanon v.type
  | _ =>
    "other|" ++ toString cName ++ "|[" ++ lvls ++ "]|" ++ exprCanon cinfo.type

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

partial def collectLocalTypeDeps
    (kenv : Kernel.Environment)
    (localSet : Std.HashSet Name)
    (roots : List Name) : List Name :=
  let rec visit (stack : List Name) (seen : Std.HashSet Name) (acc : List Name) : List Name :=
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
          let extra :=
            match cinfo with
            | .inductInfo v => v.ctors
            | _ => []
          let used := (cinfo.getUsedConstantsAsSet.toList ++ extra).filter localSet.contains
          visit (used ++ rest) seen' (nm :: acc)
  let init := roots.filter localSet.contains
  (visit init {} []).mergeSort (fun a b => toString a < toString b)

def replayOneModule (modStr : String) (declStrs : List String) : IO (Nat × Nat × Nat × Nat) := do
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

  let mut classicalCount : Nat := 0
  let mut typeRootDeps : List Name := []
  for dStr in declStrs do
    let dName := dStr.toName
    let tinfo ←
      match replayedKEnv.find? dName with
      | none =>
        throw <| IO.userError s!"REJECTED: target declaration {dName} missing after kernel replay"
      | some (.thmInfo ti) => pure ti
      | some _ =>
        throw <| IO.userError s!"REJECTED: target declaration {dName} is not a kernel theorem (.thmInfo)"
    let sig := serializeTheoremSig dName tinfo
    for dep in tinfo.type.getUsedConstantsAsSet.toList do
      if localSet.contains dep then
        typeRootDeps := dep :: typeRootDeps
    let axs := collectKernelAxioms replayedKEnv dName
    for ax in axs do
      if ax == `Classical.choice then
        classicalCount := classicalCount + 1
      if !(allowedAxioms.contains ax) then
        throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {dName}"
    let axList := axs.toList.map toString
    IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}]"
    IO.println s!"  CANONICAL_TARGET {dName} {sig}"

  let helperDeps := collectLocalTypeDeps replayedKEnv localSet typeRootDeps
  for hName in helperDeps do
    let some cinfo := replayedKEnv.find? hName
      | throw <| IO.userError s!"REJECTED: helper {hName} missing after kernel replay"
    let sig := serializeLocalConst hName cinfo
    IO.println s!"  CANONICAL_HELPER {hName} {sig}"

  IO.println s!"MODULE_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} helpers={helperDeps.length} classicalChoice={classicalCount} trustLevel=0"
  return (constCount, declStrs.length, helperDeps.length, classicalCount)

def parsePairs : List String → IO (List (String × List String))
  | [] => pure []
  | [single] =>
    throw <| IO.userError s!"Odd CLI argument count near {single}; expected <Module> <CommaSeparatedDecls>"
  | modStr :: csvStr :: rest => do
    let decls := (csvStr.splitOn ",").filter (fun s => !s.isEmpty)
    let tail ← parsePairs rest
    pure ((modStr, decls) :: tail)

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.eprintln "Usage: lean --run CheckReplay.lean <Mod1> <Decl1,Decl2,...> [<Mod2> <Decl1,...> ...]"
    IO.Process.exit 2
  initSearchPath (← findSysroot)
  let pairs ← parsePairs args
  let mut totalConsts : Nat := 0
  let mut totalTargets : Nat := 0
  let mut totalHelpers : Nat := 0
  let mut totalClassical : Nat := 0
  for (modStr, decls) in pairs do
    let (c, t, h, cc) ← replayOneModule modStr decls
    totalConsts := totalConsts + c
    totalTargets := totalTargets + t
    totalHelpers := totalHelpers + h
    totalClassical := totalClassical + cc
  IO.println s!"KERNEL_REPLAY_OK modules={pairs.length} constants={totalConsts} targets={totalTargets} helpers={totalHelpers} classicalChoice={totalClassical} trustLevel=0"
