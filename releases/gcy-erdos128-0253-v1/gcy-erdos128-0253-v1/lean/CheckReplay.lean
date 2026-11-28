/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and type-pinning verifier (`trustLevel := 0`).
  Enforces:
  - No custom axioms, no opaque constants, no unsafe constants.
  - Zero `Classical.choice` (`allowedAxioms := [`propext, `Quot.sound]`, with 2 targets strictly `[]`).
  - Full kernel replay via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Strict theorem-statement type pinning: every one of the 12 target declarations must be a
    kernel `.thmInfo` whose canonical structural `(levelParams, Expr)` serialization matches its
    pinned FIPS 180-4 SHA-256 digest, AND every one of the 41 local helper definitions/structures/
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
  [`propext, `Quot.sound]

def emptyAxiomTargets : List Name :=
  [ `Erdos128Certified.threshold_chain_and_gaps
  , `Erdos128Certified.sampling_denominators_and_census_cert
  ]

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`Erdos128Certified.threshold_chain_and_gaps,
     "764415d7d27cb67fb9b986a66cd2e8aac243903fc37031e52364c180437344d4")
  , (`Erdos128Certified.cardinality_threshold_equiv_floor_half,
     "bba9ab011375a998190c1e41d5a15ffe1f4a13ea56addfeb559aea3d6a21d14a")
  , (`Erdos128Certified.vertex_and_edge_padding_halves_valid,
     "557d3dcb1ab511501b1e6b6d158d0f1ccd6f6a9e2b8c53a7ea0f8a2f95e9920a")
  , (`Erdos128Certified.cside_pair_halves_validity_and_cleared_algebra,
     "150b7b3aab5664acd15abe5369acb8f34026ee3f56b7465f9a5607aa90b4b93c")
  , (`Erdos128Certified.nside_pair_half_validity_and_boundary_tie,
     "c8d45facac8418c2abe7d617f7be396e6a072c19337192dfed98a574dabebeb6")
  , (`Erdos128Certified.sum_of_squares_psd_nonneg,
     "607c1e71fbe36e30d07620dc3bdba4f0cd863ccce4491d5f3a859ae3952c6af9")
  , (`Erdos128Certified.coherent_pair_bucket_max_dominance,
     "555d3ddf8d5a04aa21bf119a5e1427a2fe0b4b6a4c9c838af3a580d7768979b1")
  , (`Erdos128Certified.weighted_host_average_strictly_negative,
     "780c8db7b30b6416ceea54dc2fa59ab3388963d1b54bac858c1503588d2687a1")
  , (`Erdos128Certified.finite_blowup_collision_contradiction,
     "a99d4ab0d6a583d97a093d960dfe73d825cf824e74d4041e30aa9a1e3a7344bd")
  , (`Erdos128Certified.pipage_concavity_and_odd_downward_rounding,
     "d324bd87ac5653792d30ef6b6a3dcedff6d1e4983c261d29d9531a44091b8ede")
  , (`Erdos128Certified.sampling_denominators_and_census_cert,
     "d1d4d6055ac504f1893b166a14a9d6b6a93cc0237040558441fa5d926281e3ce")
  , (`Erdos128Certified.large_degree_independent_half_and_dichotomy,
     "db7baa37305259f179dfa0cae2ed600bf654be7aba16a76532ef32a444cce555")
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`Erdos128Certified.PairBucket,
     "041e2f29f87ad5a5b1cd91e9eeaa5217c4a5e4ac6c14047d976aef9dc5a682d4")
  , (`Erdos128Certified.PairBucket.cVal,
     "fbbe5605e1c0e1d4f0093479fb9fc1c4bf20ba804afbe321e9524ea3d8a0d3a9")
  , (`Erdos128Certified.PairBucket.chooseC,
     "3727141169a3e601d0994ce08cfe3ab80c33e661d2cbfa0b2660515aac925887")
  , (`Erdos128Certified.PairBucket.mk,
     "bb8e6fbc129bf5d0d4b1c1aa585264a6301ec6f805555b8773a637a2a2949943")
  , (`Erdos128Certified.PairBucket.nVal,
     "cbe4851159bc46c012fc040a06cf0283a9a541bf6a05d98681af81aab2206801")
  , (`Erdos128Certified.binom,
     "84a6c1764e54bb9f00a55c001a203258164f71b77a4807b731ed4a7d46e47f23")
  , (`Erdos128Certified.binom._f,
     "c67789b82806006d461f9ed0640658dcf3d89f6b07b03d6b92bddae4bb7b71d2")
  , (`Erdos128Certified.bucketMax,
     "2219ff47b2f82d0196adf150e420e78e56dc32165fa452ef2ae72c8413a9f76a")
  , (`Erdos128Certified.bucketSelected,
     "13bae79ce1208ef695a09cebef3cc0738a8b937055f275941ab3f626d2bfdf12")
  , (`Erdos128Certified.c5Edges,
     "b7ececdffe54c751e5c8f204be17829677b7571d3c9f7fde9cbd9ec12843b375")
  , (`Erdos128Certified.c5EveryCeilingHalfHasEdge,
     "a2f40cbce46ace84f462606d8125776d2777423cf7e2ead2c319da43f9e7abaa")
  , (`Erdos128Certified.c5FloorHalfStats,
     "2d758e60bab96abab7a04e6da6c508cff47dd7bf3102bdab30dd736430f83c4f")
  , (`Erdos128Certified.c5Size,
     "ea911a547a737b1e27d54b46a75afd455490b2fcd5f229c1ecaad2b1ae6e0a9b")
  , (`Erdos128Certified.dotVec,
     "a2c73e04358d064da59440adf239fe5f29467f38d23eb8caa97b0045991e08de")
  , (`Erdos128Certified.dotVec._f,
     "8d02cdd45052ee2560d1f83de4f2edfc55b3f5670a9903514cf5e3f203883440")
  , (`Erdos128Certified.dotVec.match_1,
     "a1750269981c6d961bfba30cf27c93a1d00741423ab8b42ae62c1895533a62a2")
  , (`Erdos128Certified.fact,
     "2ac91e20e600ef457b5745f77d254ed49538c8832ad2e666bdc6c6df8500434b")
  , (`Erdos128Certified.fact._f,
     "486a69ddc57ec5d263a6b2d3b29f6f153c902add26d2ab746cfc057d91c88981")
  , (`Erdos128Certified.fact.match_1,
     "8325bf0d914e4f57da0396c77ad99c67e173f26f324cbaabe11cf3bcdf6c516e")
  , (`Erdos128Certified.fallingFact,
     "1a1c9243aafd16e4ecab840fa1681a368a8ed5ebad8cae930cefb4c98dc2b20b")
  , (`Erdos128Certified.fallingFact._f,
     "58d6e3a9fe973c17f43cd72a0e9d76687eeedbce0fd2c1bad8a8b36a4ff602a0")
  , (`Erdos128Certified.fallingFact.match_1,
     "525a2bbc77d882dd207ec5bd4918283a0f5338b1bc0b1e309b16a70736fb3a2b")
  , (`Erdos128Certified.intMax,
     "08c0aa1741930a1cb688cb41dc25e542e522325202aef939d3e555430d5d7db9")
  , (`Erdos128Certified.intMin,
     "e450a447a2f7cf751617fed36273c167ce84223e038a8bca30d133d6f3f5a6c0")
  , (`Erdos128Certified.locDenom,
     "463afc0c650b2e3ee3116e727e7b02106b7a0db3facfb292e552ecaae935330d")
  , (`Erdos128Certified.multDenom,
     "3e6cb0ab50f5bea14f2ee5fe51a6c29349e1511568726fc028807622f6dbcd7e")
  , (`Erdos128Certified.pipageDelta,
     "c9629072252d50768acff5167942b71e82cc23465eba497326deafb40342925b")
  , (`Erdos128Certified.sosEval,
     "a099ec1b488c7a3b91b1435d5dda9af2823003b1d6f20508da17944fce363533")
  , (`Erdos128Certified.sosEval._f,
     "e05830bdd1f48bbb3953613348299160746fb09362f4f05f9756a0e073306571")
  , (`Erdos128Certified.sosEval.match_1,
     "dd97a8a4e9641e42bb1d282e34c2ba83e7f56766a249539da4383909ea23c45f")
  , (`Erdos128Certified.squareDenom,
     "3015e0e33a3bc666cec16517499894d8ba253f37186f6b1bb0e3e12fd7515557")
  , (`Erdos128Certified.sumBucketMax,
     "cb1dc4c01983a6c922a61b451d95440a17adea8da297a6f20344494816eb795c")
  , (`Erdos128Certified.sumBucketMax._f,
     "cdf7cf485a7aee5c09f172362cf670a99fccbe5c669d800af4e861e15f0c2282")
  , (`Erdos128Certified.sumSelected,
     "3033c38af0ffb45ed39e0658f3836dd09373a838c238fa877372e8821bd10fa4")
  , (`Erdos128Certified.sumSelected._f,
     "0c1aa1577e802e548fc7f7273a5e1ef511f919c8d80dd955d9c4d0fde99c7898")
  , (`Erdos128Certified.sumSelected.match_1,
     "4de08a48f01faf9c5f98e189d0c56247187f221f2f99e39ba552c236f1cadd05")
  , (`Erdos128Certified.totalWeight,
     "b898e9846fb2df88b5dc74391735f9a9646c3678d4b501600adb315c6c019705")
  , (`Erdos128Certified.totalWeight._f,
     "5dd91b52326af0ad25aaeac405c135faaa5520cf67f317b68041b6763b61ca7d")
  , (`Erdos128Certified.weightedSum,
     "75d9253ef9f7a42d2d1079d7104cd9ba7702b6d6b44094caec3c019bb1926f93")
  , (`Erdos128Certified.weightedSum._f,
     "133bd1a20c5e6ae7a3365f05030b872c150bfa90e9f9a8502e7a2a1d166b4ce5")
  , (`Erdos128Certified.weightedSum.match_1,
     "7df9e094cb7546082dfdee3ff47adb991e740bb0948ab04b687ec2b55b81194b")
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

    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} pinnedTypes={declStrs.length} pinnedHelpers={helperDeps.length} classicalChoice={classicalCount} trustLevel=0"
