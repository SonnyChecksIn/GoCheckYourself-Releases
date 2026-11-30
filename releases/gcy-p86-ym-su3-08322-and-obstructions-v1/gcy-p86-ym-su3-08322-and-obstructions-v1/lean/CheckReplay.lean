/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and B3+ type/helper-pinning verifier (`trustLevel := 0`).
  Enforces:
  - No custom axioms, no opaque constants, no unsafe constants.
  - Zero `Classical.choice` (`allowedAxioms := [`propext, `Quot.sound]`).
  - Full kernel replay via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Strict B3+ theorem-statement and transitive local-helper SHA-256 expression pinning
    against `b3_expr_pins.json`.

  Usage:
    lean --run CheckReplay.lean --emit-pins <PinsJsonPath> <ModuleName> <TargetDecl1> ...
    lean --run CheckReplay.lean --verify-pins <PinsJsonPath> <ModuleName> <TargetDecl1> ...
-/

import Lean

open Lean

namespace Sha256

def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def hexDigit (n : UInt32) : Char :=
  let idx := (n &&& 0xf).toNat
  if idx < 10 then Char.ofNat (48 + idx) else Char.ofNat (87 + idx)

def u32ToHex (x : UInt32) : String :=
  Id.run do
    let mut chars : List Char := []
    for i in [0:8] do
      let shift : UInt32 := UInt32.ofNat ((7 - i) * 4)
      chars := chars ++ [hexDigit (x >>> shift)]
    return String.ofList chars

def sha256Hex (s : String) : String :=
  Id.run do
    let raw := s.toUTF8
    let bitLen : UInt64 := UInt64.ofNat raw.size * 8
    let mut msg := raw.data.push 0x80
    while (msg.size % 64) != 56 do
      msg := msg.push 0x00
    for i in [0:8] do
      let shift : UInt64 := UInt64.ofNat ((7 - i) * 8)
      msg := msg.push ((bitLen >>> shift).toUInt8)
    let mut h0 : UInt32 := 0x6a09e667
    let mut h1 : UInt32 := 0xbb67ae85
    let mut h2 : UInt32 := 0x3c6ef372
    let mut h3 : UInt32 := 0xa54ff53a
    let mut h4 : UInt32 := 0x510e527f
    let mut h5 : UInt32 := 0x9b05688c
    let mut h6 : UInt32 := 0x1f83d9ab
    let mut h7 : UInt32 := 0x5be0cd19
    let nBlocks := msg.size / 64
    for blk in [0:nBlocks] do
      let base := blk * 64
      let mut w : Array UInt32 := Array.replicate 64 0
      for i in [0:16] do
        let o := base + i * 4
        let word : UInt32 :=
          (msg[o]!.toUInt32 <<< 24) |||
          (msg[o + 1]!.toUInt32 <<< 16) |||
          (msg[o + 2]!.toUInt32 <<< 8) |||
          msg[o + 3]!.toUInt32
        w := w.set! i word
      for i in [16:64] do
        let wm15 := w[i - 15]!
        let wm2 := w[i - 2]!
        let s0 := (rotr32 wm15 7) ^^^ (rotr32 wm15 18) ^^^ (wm15 >>> 3)
        let s1 := (rotr32 wm2 17) ^^^ (rotr32 wm2 19) ^^^ (wm2 >>> 10)
        w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
      let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
      let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
      for i in [0:64] do
        let S1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
        let ch := (e &&& f) ^^^ ((~~~e) &&& g)
        let temp1 := h + S1 + ch + kTable[i]! + w[i]!
        let S0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let temp2 := S0 + maj
        h := g; g := f; f := e; e := d + temp1
        d := c; c := b; b := a; a := temp1 + temp2
      h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
      h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
    return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
           u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

end Sha256

def allowedAxioms : List Name :=
  [`propext, `Quot.sound]

partial def levelToCanonical : Level → String
  | .zero => "0"
  | .succ l => s!"(S {levelToCanonical l})"
  | .max a b => s!"(max {levelToCanonical a} {levelToCanonical b})"
  | .imax a b => s!"(imax {levelToCanonical a} {levelToCanonical b})"
  | .param n => s!"(param {n})"
  | .mvar id => s!"(lmvar {id.name})"

def biToCanonical : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "si"
  | .instImplicit => "ii"

partial def exprToCanonical : Expr → String
  | .bvar i => s!"(bv {i})"
  | .fvar id => s!"(fv {id.name})"
  | .mvar id => s!"(mv {id.name})"
  | .sort l => s!"(sort {levelToCanonical l})"
  | .const n ls => s!"(c {n} [{String.intercalate "," (ls.map levelToCanonical)}])"
  | .app f a => s!"(a {exprToCanonical f} {exprToCanonical a})"
  | .lam _ t b bi => s!"(lam {biToCanonical bi} {exprToCanonical t} {exprToCanonical b})"
  | .forallE _ t b bi => s!"(pi {biToCanonical bi} {exprToCanonical t} {exprToCanonical b})"
  | .letE _ t v b nd => s!"(let {nd} {exprToCanonical t} {exprToCanonical v} {exprToCanonical b})"
  | .lit (.natVal k) => s!"(nat {k})"
  | .lit (.strVal s) => s!"(str {reprStr s})"
  | .mdata _ e => exprToCanonical e
  | .proj n i s => s!"(proj {n} {i} {exprToCanonical s})"

def serializeTheoremSig (dName : Name) (tinfo : TheoremVal) : String :=
  let lvls := String.intercalate "," (tinfo.levelParams.map toString)
  s!"thm|{dName}|[{lvls}]|{exprToCanonical tinfo.type}"

def serializeLocalConst (cName : Name) (cinfo : ConstantInfo) : String :=
  let lvls := String.intercalate "," (cinfo.levelParams.map toString)
  match cinfo with
  | .defnInfo v =>
    s!"def|{cName}|[{lvls}]|{exprToCanonical v.type}|{exprToCanonical v.value}"
  | .inductInfo v =>
    let ctors := String.intercalate "," (v.ctors.map toString)
    s!"ind|{cName}|[{lvls}]|{v.numParams}|{v.numIndices}|{ctors}|{exprToCanonical v.type}"
  | .ctorInfo v =>
    s!"ctor|{cName}|[{lvls}]|{v.induct}|{v.cidx}|{v.numParams}|{v.numFields}|{exprToCanonical v.type}"
  | .recInfo v =>
    s!"rec|{cName}|[{lvls}]|{v.numParams}|{v.numIndices}|{v.numMotives}|{v.numMinors}|{exprToCanonical v.type}"
  | .thmInfo v =>
    s!"thm|{cName}|[{lvls}]|{exprToCanonical v.type}"
  | _ =>
    s!"other|{cName}|[{lvls}]|{exprToCanonical cinfo.type}"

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

def jsonEscape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

def parsePinsJson (content : String) : IO (Std.HashMap String String × Std.HashMap String String) := do
  match Json.parse content with
  | .error e => throw <| IO.userError s!"REJECTED: invalid pins JSON: {e}"
  | .ok j =>
    let mut tMap : Std.HashMap String String := {}
    let mut hMap : Std.HashMap String String := {}
    match j.getObjVal? "target_type_pins" with
    | .ok (.obj kvs) =>
      for (k, v) in kvs.toList do
        match v.getStr? with
        | .ok h => tMap := tMap.insert k h
        | .error _ => throw <| IO.userError s!"REJECTED: non-string hash for target {k}"
    | _ => throw <| IO.userError "REJECTED: missing target_type_pins object"
    match j.getObjVal? "helper_def_pins" with
    | .ok (.obj kvs) =>
      for (k, v) in kvs.toList do
        match v.getStr? with
        | .ok h => hMap := hMap.insert k h
        | .error _ => throw <| IO.userError s!"REJECTED: non-string hash for helper {k}"
    | _ => throw <| IO.userError "REJECTED: missing helper_def_pins object"
    return (tMap, hMap)

def main (args : List String) : IO Unit := do
  if Sha256.sha256Hex "abc" != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
    throw <| IO.userError "INTERNAL ERROR: SHA-256 self-check failed"

  let (mode, pinsPath, restArgs) ←
    match args with
    | "--emit-pins" :: p :: tl => pure ("emit", p, tl)
    | "--verify-pins" :: p :: tl => pure ("verify", p, tl)
    | _ =>
      IO.eprintln "Usage: lean --run CheckReplay.lean (--emit-pins|--verify-pins) <PinsJson> <ModuleName> <Decl1> ..."
      IO.Process.exit 2

  match restArgs with
  | [] =>
    IO.eprintln "Missing ModuleName"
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

    let mut targetPairs : List (String × String) := []
    let mut classicalCount : Nat := 0
    let mut typeRootDeps : List Name := []

    let (expectedTargetMap, expectedHelperMap) ←
      if mode == "verify" then
        let txt ← IO.FS.readFile pinsPath
        parsePinsJson txt
      else
        pure ({}, {})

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
      let actualHash := Sha256.sha256Hex sig
      targetPairs := targetPairs ++ [(toString dName, actualHash)]
      if mode == "verify" then
        let some expH := expectedTargetMap.get? (toString dName)
          | throw <| IO.userError s!"REJECTED: unpinned target declaration {dName}"
        if actualHash != expH then
          throw <| IO.userError
            s!"REJECTED: theorem type mismatch on {dName} (got sha256={actualHash}, expected={expH})"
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
      IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}] type_sha256={actualHash}"

    let helperDeps := collectLocalTypeDeps replayedKEnv localSet typeRootDeps
    let mut helperPairs : List (String × String) := []
    for hName in helperDeps do
      let some cinfo := replayedKEnv.find? hName
        | throw <| IO.userError s!"REJECTED: helper {hName} missing after kernel replay"
      let sig := serializeLocalConst hName cinfo
      let actualHash := Sha256.sha256Hex sig
      helperPairs := helperPairs ++ [(toString hName, actualHash)]
      if mode == "verify" then
        let some expH := expectedHelperMap.get? (toString hName)
          | throw <| IO.userError s!"REJECTED: unexpected unpinned local helper {hName}"
        if actualHash != expH then
          throw <| IO.userError
            s!"REJECTED: local helper definition mismatch on {hName} (got sha256={actualHash}, expected={expH})"

    if mode == "verify" then
      if helperDeps.length != expectedHelperMap.size then
        throw <| IO.userError
          s!"REJECTED: local type-helper count mismatch (got {helperDeps.length}, expected {expectedHelperMap.size})"
      if declStrs.length != expectedTargetMap.size then
        throw <| IO.userError
          s!"REJECTED: target count mismatch (got {declStrs.length}, expected {expectedTargetMap.size})"

    if mode == "emit" then
      let fmtEntries (xs : List (String × String)) : String :=
        String.intercalate ",\n" (xs.map (fun (k, v) => s!"    \"{jsonEscape k}\": \"{jsonEscape v}\""))
      let outJson :=
        "{\n" ++
        s!"  \"module\": \"{jsonEscape modStr}\",\n" ++
        "  \"trust_level\": 0,\n" ++
        s!"  \"constants\": {constCount},\n" ++
        s!"  \"target_count\": {targetPairs.length},\n" ++
        s!"  \"helper_count\": {helperPairs.length},\n" ++
        "  \"target_type_pins\": {\n" ++ fmtEntries targetPairs ++ "\n  },\n" ++
        "  \"helper_def_pins\": {\n" ++ fmtEntries helperPairs ++ "\n  }\n" ++
        "}\n"
      IO.FS.writeFile pinsPath outJson
      IO.println s!"EMITTED_B3_PINS path={pinsPath} targets={targetPairs.length} helpers={helperPairs.length}"

    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} pinnedHelpers={helperDeps.length} classicalChoice={classicalCount} trustLevel=0"
