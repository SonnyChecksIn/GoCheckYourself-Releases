/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and type-pinning verifier (`trustLevel := 0`).
  Enforces:
  - No custom axioms, no opaque constants, no unsafe constants.
  - Zero `Classical.choice` and zero `Quot.sound` (`allowedAxioms := [`propext]`, with 5 targets strictly `[]`).
  - Full kernel replay via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Strict theorem-statement type pinning: every one of the 14 target declarations must be a
    kernel `.thmInfo` whose canonical structural `(levelParams, Expr)` serialization matches its
    pinned FIPS 180-4 SHA-256 digest, AND every one of the 27 local helper definitions/structures/
    constructors/projections occurring transitively in those theorem types must match its pinned
    canonical `(levelParams, type, value/ctors)` SHA-256 digest.

  Usage:
    lean --run CheckReplay.lean [--emit-canonical] <ModuleName> <TargetDecl1> <TargetDecl2> ...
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
  [`propext]

def emptyAxiomTargets : List Name :=
  [ `NSClay2000Certified.clay_clause_inclusions_and_monotonicity
  , `NSClay2000Certified.readings_sum_consistency_cert
  , `NSClay2000Certified.erratum_sign_pattern_exact_polynomial_test_cert
  , `NSClay2000Certified.heat_shear_sign_bracket_and_factorial_bounds_cert
  , `NSClay2000Certified.triage_71_count_consistency_cert
  ]

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`NSClay2000Certified.clay_clause_inclusions_and_monotonicity,
     "a4abd47c1efc664a9b064a244027b355a226ee473df084a07c0b3f6b7c6d725c")
  , (`NSClay2000Certified.weak_identity_sign_reduction_algebra,
     "1decf1a58461ae187371e1a9773a9f1948fc28231745a4c13498f30ee3b89982")
  , (`NSClay2000Certified.slide_escape_galilean_residual_cancellation,
     "c79da5fbecf8e3b67809e9a50bd6b786120d491a23f33895a8dd8f6c2bee54ed")
  , (`NSClay2000Certified.escape_pressure_periodicity_criterion_algebra,
     "2b58da7d1156aeec6e456bc3a829c13f518936a7935acc70b414a8079bc0d355")
  , (`NSClay2000Certified.cubic_irrational_small_divisor_descent,
     "dfffc110db1aa0ee466509c58599302c6208e735bd724e57adf8fd9e5afb5119")
  , (`NSClay2000Certified.additive_shear_orthogonal_projection_obstruction,
     "a2928a07223991afebbbef76204c2ff69a52f3fd35342b50863e75d94a691311")
  , (`NSClay2000Certified.linear_plus_periodic_period_defect_and_decomposition,
     "bd00705b7292bba35b926d1dc16b230161eee5aa071afcd8c3f3ff79ad80c8c7")
  , (`NSClay2000Certified.period_defect_pressure_cancellation_and_weight_bounds,
     "eb7c74301d1fbc790a3824b857a195d05f7e87f5263be9f93a2ac69f6d9f4a0d")
  , (`NSClay2000Certified.one_cell_face_jump_extraction_algebra,
     "2ce6ac2da3c028e5b59e26a79f18b9bfe4c80f038fe28f4156ff83583567ebd9")
  , (`NSClay2000Certified.weak_zero_mean_combine_and_margins,
     "a1405ab70180f9192c567aac0c04d7ac2eac61208c3d0f2b7b177237ee3a2ad0")
  , (`NSClay2000Certified.readings_sum_consistency_cert,
     "5dee37c50e017de2b482978c03519f639db0ed47d76ab1dbd30e07cd9d0053e2")
  , (`NSClay2000Certified.erratum_sign_pattern_exact_polynomial_test_cert,
     "ae4dcc8ad6a72a10682ad51e0f5e65a4328f346290b593d54ad64a766682a4d6")
  , (`NSClay2000Certified.heat_shear_sign_bracket_and_factorial_bounds_cert,
     "0fb65aa8e784131b7e4b3a33eb25306c8b31e9ae0272341ef6ba0542ecba6ddf")
  , (`NSClay2000Certified.triage_71_count_consistency_cert,
     "87957bf2f721b6a14995af5417239fd71c3dbbb1ccca90936aea7a39cbd02df2")
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`NSClay2000Certified.ErratumIntendedClass,
     "15ec2c961f038dbff424a11277a0d0f4e7042e8880248b66c7714e69a4d73e6a")
  , (`NSClay2000Certified.ErratumIntendedClass.mk,
     "cf7e77ffbaefd5fbbb55a4edec6c4b3fd821ac90ca5af2453f1d08543aa08aae")
  , (`NSClay2000Certified.LiteralPerPClass,
     "52b2e945422e468fe3a03b5f8f687cf9b3e8050e0c8622ac9b4cb1f5fa187575")
  , (`NSClay2000Certified.LiteralPerPClass.mk,
     "3ccd420fcbc1391e0dd9dbe4f69e3f4f485e1190f844efd96ac9a2b2f4d5978f")
  , (`NSClay2000Certified.Mat3,
     "285c45cc497f98c5ffc924e37494a2a690b02510f49b62b6a11597618162c269")
  , (`NSClay2000Certified.Mat3.mk,
     "d0e87bf16f889ba0eef13f966927c42371933f0837052d3377a5f26593a1886f")
  , (`NSClay2000Certified.Mat3.r1,
     "f1501de999a09f991f4834b8278768d55fb2a9142c2104cb86d9eaab673586ad")
  , (`NSClay2000Certified.Mat3.r2,
     "39c9f08a1571e7aa3604c8b215bbce17b8519ed4196edfd235400bf2b1fecc75")
  , (`NSClay2000Certified.Mat3.r3,
     "30f4cec00474212a88661520e4cd28f54aeea022f298e6318246f477ab0b3c29")
  , (`NSClay2000Certified.PrintedClass,
     "66f81bb8972082db5eb7cf480579c83e87227bac3c477321a5066e6e0b3b641d")
  , (`NSClay2000Certified.PrintedClass.mk,
     "a39d272ace8c23e7a3650f311893467549956a7c015abcc6c77683349c2d85cd")
  , (`NSClay2000Certified.Vec3,
     "3cee4db47f77ae3f8b0a861430ba38a366f7fc96e0cdc01e3fbb67e9dbfedb6f")
  , (`NSClay2000Certified.Vec3.mk,
     "9a517a3d622870c9b5e8516679263a4b41bf418aa7b49c62b8b65f67bb18a27a")
  , (`NSClay2000Certified.Vec3.x1,
     "e48e4a7f6b779cb93fb03c4302ea6ab246c941bfe9fed6f07b5acd798e2b8f3a")
  , (`NSClay2000Certified.Vec3.x2,
     "7bf1382e85ded73789aa7cf40167fed892c908f88b0e3f07fc6494b31d7e3678")
  , (`NSClay2000Certified.Vec3.x3,
     "c559f8f87fa90e31f22ea89ce7a45406ad5167c8a305a44516386daa1c947b93")
  , (`NSClay2000Certified.add3,
     "ed2c53e06e94527035ab0abcd19a6ca336077b8ebbab2f302787e48ceb963e9a")
  , (`NSClay2000Certified.addM,
     "8919191588acb39b47eba7f1e54c2cecb4b484728627af96e967a068daa81506")
  , (`NSClay2000Certified.col1,
     "ce5ad6f762ba72c6b7fd826537a7e4a87ba1f551d890cced8c89f3c3d3ecc5fc")
  , (`NSClay2000Certified.col2,
     "fa41f18a63cb89cbc218206f4a6f0e05b282b50b75cfe61b27ed41f9a2308dfd")
  , (`NSClay2000Certified.col3,
     "689ef5229724a6e330edbecca103b3c42bd448d3619e9fe8c742c0409d2e4c9f")
  , (`NSClay2000Certified.dot3,
     "b26c1b317902f628d0982ca5cffa9234bfdac5ed28394d22a278f4091eed41ca")
  , (`NSClay2000Certified.mulMM,
     "ae354e61cbefa85a56623cab8a3f47f0b5f76ec70ab929a6ae90599cefdea2b6")
  , (`NSClay2000Certified.mulMV,
     "91a0fdd6947bf0766be284127f113bd583f46bf7059af78ab4436be70722de70")
  , (`NSClay2000Certified.smul3,
     "81bd1a655bcd20737ac99b794c20a169d301d2825df9cb4d314678a7f1b23dba")
  , (`NSClay2000Certified.sub3,
     "bcbbd551e9656a61c0ed5bcce6f7ba47c3598c35129d77db0522f84472a926f3")
  , (`NSClay2000Certified.zero3,
     "9cf07a725e92b1490b92f6d57dbe87f3daa50716187180d055f43aa5855bdf22")
  ]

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

def main (args : List String) : IO Unit := do
  -- FIPS 180-4 self-check before any verification
  if Sha256.sha256Hex "abc" != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
    throw <| IO.userError "INTERNAL ERROR: SHA-256 self-check failed"

  let (emitCanonical, restArgs) :=
    match args with
    | "--emit-canonical" :: tl => (true, tl)
    | other => (false, other)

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

    let mut targetPinMap : Std.HashMap Name String := {}
    for (n, h) in pinnedTargetTypeHashes do
      targetPinMap := targetPinMap.insert n h
    let mut helperPinMap : Std.HashMap Name String := {}
    for (n, h) in pinnedHelperDefHashes do
      helperPinMap := helperPinMap.insert n h

    let mut classicalCount : Nat := 0
    let mut quotCount : Nat := 0
    let mut typeRootDeps : List Name := []
    for dStr in declStrs do
      let dName := dStr.toName
      let some expectedHash := targetPinMap.get? dName
        | throw <| IO.userError s!"REJECTED: unpinned target declaration {dName}"
      let tinfo ←
        match replayedKEnv.find? dName with
        | none =>
          throw <| IO.userError s!"REJECTED: target declaration {dName} missing after kernel replay"
        | some (.thmInfo ti) => pure ti
        | some _ =>
          throw <| IO.userError s!"REJECTED: target declaration {dName} is not a kernel theorem (.thmInfo)"
      let sig := serializeTheoremSig dName tinfo
      let actualHash := Sha256.sha256Hex sig
      if actualHash != expectedHash then
        throw <| IO.userError
          s!"REJECTED: theorem type mismatch on {dName} (got sha256={actualHash}, expected={expectedHash})"
      for dep in tinfo.type.getUsedConstantsAsSet.toList do
        if localSet.contains dep then
          typeRootDeps := dep :: typeRootDeps

      let axs := collectKernelAxioms replayedKEnv dName
      for ax in axs do
        if ax == `Classical.choice then
          classicalCount := classicalCount + 1
        if ax == `Quot.sound then
          quotCount := quotCount + 1
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {dName}"
      if emptyAxiomTargets.contains dName && !axs.isEmpty then
        throw <| IO.userError s!"REJECTED: expected empty axiom set on {dName}, got {axs.toList}"
      let axList := axs.toList.map toString
      IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}] type_sha256={actualHash}"
      if emitCanonical then
        IO.println s!"  CANONICAL_TARGET {dName} {sig}"

    let helperDeps := collectLocalTypeDeps replayedKEnv localSet typeRootDeps
    if helperDeps.length != pinnedHelperDefHashes.length then
      throw <| IO.userError
        s!"REJECTED: local type-helper count mismatch (got {helperDeps.length}, expected {pinnedHelperDefHashes.length})"
    for hName in helperDeps do
      let some expectedHelperHash := helperPinMap.get? hName
        | throw <| IO.userError s!"REJECTED: unexpected unpinned local helper {hName} referenced in theorem types"
      let some cinfo := replayedKEnv.find? hName
        | throw <| IO.userError s!"REJECTED: helper {hName} missing after kernel replay"
      let sig := serializeLocalConst hName cinfo
      let actualHash := Sha256.sha256Hex sig
      if actualHash != expectedHelperHash then
        throw <| IO.userError
          s!"REJECTED: local helper definition mismatch on {hName} (got sha256={actualHash}, expected={expectedHelperHash})"
      if emitCanonical then
        IO.println s!"  CANONICAL_HELPER {hName} {sig}"

    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} pinnedTypes={declStrs.length} pinnedHelpers={helperDeps.length} classicalChoice={classicalCount} quotSound={quotCount} trustLevel=0"
