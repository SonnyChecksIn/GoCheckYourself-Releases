/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay, exact-axiom, and canonical-Expr
  type-and-helper-pinning verifier (`trustLevel := 0`, GCY-2 B3+ / B4+ Standard).

  Enforces:
  - FIPS 180-4 SHA-256 self-check at startup.
  - No custom axioms, no opaque constants, no unsafe constants anywhere in the module.
  - Zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool` / `Lean.trustCompiler`
    across ALL 322 local constants in the module.
  - Full kernel replay via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Exact per-target axiom sets (`==`, not merely `<=`) on all 40 target theorems:
      * 3 targets strictly `axioms = []`,
      * 3 targets strictly `axioms = [propext]`,
      * 34 targets strictly `axioms = [Quot.sound, propext]`.
  - Strict B3+ statement & helper pinning:
      * Every one of the 40 target declarations must be a kernel `.thmInfo` whose canonical
        structural `(levelParams, Expr)` serialization matches its pinned SHA-256 digest.
      * Every one of the 29 local helper definitions/structures/constructors/projections
        occurring transitively in those theorem types must match its pinned canonical
        `(levelParams, type, value/ctors)` SHA-256 digest.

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
  [ `ThreeBodyCertified.conditional_kam_implication
  , `ThreeBodyCertified.twist_alone_insufficient
  , `ThreeBodyCertified.certified_orbit_count_ledger
  ]

def propextOnlyTargets : List Name :=
  [ `ThreeBodyCertified.reversorR_involutive
  , `ThreeBodyCertified.eulerStart_is_R_fixed
  , `ThreeBodyCertified.sylvester_kernel_pinning_2x2
  ]

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`ThreeBodyCertified.iabs_nonneg,
     "b6301a2cd2895b052247609fcad4c09e34393733d1338d6df9474950417881ea")
  , (`ThreeBodyCertified.iabs_zero_iff,
     "691d56dbe0819570f891cb59708a05667960605a4cc30901de3d5058c126cb3f")
  , (`ThreeBodyCertified.iabs_sub_comm,
     "ab76a4d971c8885ffaae83f7ede226bfff502fe4fe56312028eaad770d730330")
  , (`ThreeBodyCertified.iabs_triangle,
     "3551062a2652b8923f31defea83a487e63eb662e4c242e0020aa4e9a2f5ad489")
  , (`ThreeBodyCertified.iabs_sub_triangle,
     "c8d5fbae8df481d050d13f46faf35ac2865308434072954fc93bcae405a2cf4b")
  , (`ThreeBodyCertified.iabs_le_iff,
     "2d4ee61146ea7def50c3cd6e770181adca7c372f2614f194a14bc5b0c457c791")
  , (`ThreeBodyCertified.iabs_lt_iff,
     "c73a0534834b4398a25275084d2a2237a06bcedfc6d99f6408a4b1869075b3d5")
  , (`ThreeBodyCertified.krawczyk_1d_strict_inclusion,
     "cdb13a76939cd40006faa04c619ff99d1ac6b23cc80235dd410dbe696902a6d1")
  , (`ThreeBodyCertified.krawczyk_1d_uniqueness,
     "5ea676da1a58a228fa7562d26af1c2d6043a4fc47cef511084a7a2f5f59fef08")
  , (`ThreeBodyCertified.krawczyk_1d_root_bound,
     "66e335cba2789fd533f3983b5e6f98424f83a35e44e8bdc76ce897d34fd41020")
  , (`ThreeBodyCertified.normInf2_nonneg,
     "9f14df32b8737f956b3317f1c0c03f32d630d2969eda13d302fbe0cd2e202caa")
  , (`ThreeBodyCertified.normInf2_zero_iff,
     "e54c589638673059f8e6a7b0a1b486047febcb224dcdde197879b89b1419a2a4")
  , (`ThreeBodyCertified.normInf2_sub_triangle,
     "d9aade3599064cd7d42234412ca235b08452f0f421d4e9842057c0145d292da7")
  , (`ThreeBodyCertified.krawczyk_2d_strict_inclusion,
     "9aedf116e5032eb26c1a0a5d7b077acd4ba91d24ba53756eddbd22c739c9d3ae")
  , (`ThreeBodyCertified.krawczyk_2d_uniqueness,
     "5d096b1808abc719f53fc621892fe86d75e14376b2a7d35eda6d34b21682f6ff")
  , (`ThreeBodyCertified.symplectic2_identity,
     "5b126bf28fceb5391c9cfb9f6c3445dbb0b9cd6f254a0eeba34c5ed3a247a2aa")
  , (`ThreeBodyCertified.symplectic2_elliptic_disc_neg,
     "2934833f3be5d26e80936107870126f21fd9b15f3d00178c3275cbe741208701")
  , (`ThreeBodyCertified.symplectic2_hyperbolic_disc_pos,
     "62b301469c549d96289ac41a40ecb3e648a3c0c342a6d1ca8a95bfa64a809132")
  , (`ThreeBodyCertified.monodromy_quartic_discriminant,
     "2ab74060caffdc5bcad40d89e36d30894c52241db33840227dd3db6d5bba31a0")
  , (`ThreeBodyCertified.monodromy_trace_bound_of_elliptic,
     "d1359db648f42b41bcd8559f230748e9cfe5751aa5230345f89b676047c4baed")
  , (`ThreeBodyCertified.quartic_roots_strictly_elliptic,
     "aff4eb94969d938b4298ed4c2d5a5905f7ae5fe0ee2a512f2f2e2858a430f713")
  , (`ThreeBodyCertified.reversorR_involutive,
     "002cb55ab876035d05c963feafb5d4358d464155df8adce346b4a78c42697289")
  , (`ThreeBodyCertified.eulerStart_is_R_fixed,
     "ad065206b5cb3d9d81851e624283d41c8d4b663a8d6665abaf847554e2e8fb38")
  , (`ThreeBodyCertified.eulerStart_conservation,
     "ee41eeab03efe8efc04d37c5e01c05596fa6d825e5e889c53ad384ec3f43f3da")
  , (`ThreeBodyCertified.sq_nonneg_int,
     "c681f5909c194901238b1ad3f59bb964c76686cc9d41fc45fa623f7e0793c685")
  , (`ThreeBodyCertified.lagrange_2d_int,
     "a959108afbe8cd1e8b589a3943d33372ec2c7247ba73b4a8489ba8d1d7c2a29f")
  , (`ThreeBodyCertified.three_eq_shooting_implies_R_fixed,
     "a450b81569e72ece0eb61b5c441d99ec56bab90b7794aa13afb8b9355fcc3c83")
  , (`ThreeBodyCertified.eulerStart_energy_rational_m3,
     "377cff51d4bce63c282edc7973ff469158903b40c365e681082650d6cccfd76e")
  , (`ThreeBodyCertified.energy_identity_m3_97_80,
     "be18bf2cc82309707265207d69c7374fdbda1c2e97b1e82d7ca5274fd8c4dac4")
  , (`ThreeBodyCertified.energy_identity_equal_mass,
     "d27ee7bc28d7ce11b273312de0e9e8339f5c56a43ccddfd709450b0b8dc34bed")
  , (`ThreeBodyCertified.sylvester_kernel_pinning_2x2,
     "63aa7510ad44f2c23cf941e0ad9433bf70219979e3a7f0b764fe6e2a0663b480")
  , (`ThreeBodyCertified.iabs_mul,
     "67cc51363f2a460218e1d3bc7d4532958c03e74f87ed8e1bf49d694fe5fe6fd4")
  , (`ThreeBodyCertified.strict_diag_dom_2x2_injective,
     "a621dd85aa703bc47fca38527cf2b57cfd4b9452444ad76667559f9dd7e8aad9")
  , (`ThreeBodyCertified.rump_homotopy_strict_diag_dom_2x2,
     "954f9a78f0b72cd27cd79cad5f5825fdb7b0d536631e03fd09e81fb3c3989283")
  , (`ThreeBodyCertified.conditional_kam_implication,
     "59d1626c2c4720aa5bfb1cd638a0eb905b9fc09c232e4f7b8833834bdc710a3c")
  , (`ThreeBodyCertified.twist_alone_insufficient,
     "70de64c90cf01b5006cdb49cb369e6421c0bdd3c51f411615123a223d1afa40e")
  , (`ThreeBodyCertified.rational_strict_neg_interval,
     "24f0da3f964e440c67e5c94688889277eae374752a29111f8739507a80b1c857")
  , (`ThreeBodyCertified.moth_97_80_twist_outward_neg,
     "bf5a6b4fc3f457cc59906a5c798a61a6658319c39e64e59d7c6e17045b7bfd43")
  , (`ThreeBodyCertified.moth_equal_mass_twist_outward_neg,
     "6264a6975b039520caae6d142b23a27c0aebaed6d5c846c31c1c1f4d037e60f0")
  , (`ThreeBodyCertified.certified_orbit_count_ledger,
     "c97f5317760b4827197f1284a5b26291f99d4bbd31b19d8cd0a6173fc8a30c4d")
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`ThreeBodyCertified.J2,
     "01fdc79de34ea0a5719b9f5c537b0904825c2bf79b2d7f1a0e1b81e8fd3e889c")
  , (`ThreeBodyCertified.KAMHypotheses,
     "e6a633f8910a3227eb772763b3cd019a643ab2181fbdfab148d0c30e3578657a")
  , (`ThreeBodyCertified.KAMHypotheses.mk,
     "15469c91df5525a0581193cf2101de44747614e8fa6bf9e063dcf9e9ac92e9bd")
  , (`ThreeBodyCertified.Mat2,
     "ffda27ea5496c0d879bf24f6fcf7af2faec4f1c4c7a7db032ff935ddad1a6c4b")
  , (`ThreeBodyCertified.Mat2.a,
     "e6f5d863000933555c48a6cb534f5420e65f3defff1263ffb59449752ad59ce8")
  , (`ThreeBodyCertified.Mat2.b,
     "66a605fbb00d741fc16333621dd218ef6b0ed4c90d71d7c15a914419efdb2b30")
  , (`ThreeBodyCertified.Mat2.c,
     "6385e848279e890248b8ec6f2bb66ab0fd859d8029741b03ef33605dc3538eb6")
  , (`ThreeBodyCertified.Mat2.d,
     "f52c2b266c74cbf5d28e2d2f32279fc805fdc5f672e5250eaf39b430612776b0")
  , (`ThreeBodyCertified.Mat2.det,
     "c48d071445c540dafccf5a8b0015b8779801dd265a3db4737e277e978e0c68f0")
  , (`ThreeBodyCertified.Mat2.mk,
     "404ff74c5e023b5bbe83762720a3ac4c37a3223497b2bead849d924000f1b032")
  , (`ThreeBodyCertified.Mat2.mul,
     "62a794c23e87aedacd4cf8f25a2bcb51d7c396e8f9468a3581e937a0d6900b94")
  , (`ThreeBodyCertified.Mat2.scale,
     "88382cac2956c835092e5f293ee24ce3a741e24cebd10f6bbf8bc52ca2177b30")
  , (`ThreeBodyCertified.Mat2.trace,
     "7c5d7dd39dab7b64470fbc978ec3d8f003fb6b080a7cd000d5bd69362cadb0c2")
  , (`ThreeBodyCertified.Mat2.transpose,
     "70b0d25f9e8ecb350cb287adad388e3abef56f162d5fa48b5e95b1e92444d913")
  , (`ThreeBodyCertified.State8,
     "e9661817bece6294aa53b39db7d1fdadceb25028a26df8764a235d6f027896a4")
  , (`ThreeBodyCertified.State8.mk,
     "4bf8f10fefebe9c38ea6cc1bd82e8e8167540c300718000a3578420c28d19beb")
  , (`ThreeBodyCertified.State8.q1x,
     "e1ecb1760cae4e0895509801baefd2800c8a7cd0b092a2ba699b7ffa54848efd")
  , (`ThreeBodyCertified.State8.q1y,
     "679b4dfd4a8a9b5c97c73f286d6a8264fc367de6b65c7b878637e2a33663281a")
  , (`ThreeBodyCertified.State8.q2x,
     "401dda103cd57fe7ebf4714c775eafa211234eacf91a5bfb5e387505ae6b68c3")
  , (`ThreeBodyCertified.State8.q2y,
     "68a8a3ec49b071cad158cb92b541216f79e6636ecfa2cf67e6709a189eb31f77")
  , (`ThreeBodyCertified.State8.v1x,
     "b77178c038177350d5de40fbc71ce6d09abdb9862cd1d28ac198b6391fff5e3a")
  , (`ThreeBodyCertified.State8.v1y,
     "176f6811b222c3f8465f9a272f0c77933601d8d3441346eb1cd10069dae94d14")
  , (`ThreeBodyCertified.State8.v2x,
     "b5c4b7b974fdbafc3dcf55c76754506d0f8fa567bf8fb518e94dfc0f0fd1aac8")
  , (`ThreeBodyCertified.State8.v2y,
     "60a48fdf824c699d1aa14adc7acbe9579b8c6e54e271de06b35142d319905f56")
  , (`ThreeBodyCertified.eulerStart,
     "547bbe6373c74ef376a458c45bcd68cbf5997b6c006a258aba9ac867f7ccdb45")
  , (`ThreeBodyCertified.iabs,
     "2c14cade1bb30139ef14d82c8f95e96383174553685892dedb559d5da3ef83f7")
  , (`ThreeBodyCertified.normInf2,
     "d701a09cf8ccf6ffffaca31a3462c63ddfdf56825313097d43521c5780301b69")
  , (`ThreeBodyCertified.reversorR,
     "2fd4ac58cec3a5a037f54ebae8fe7eb24a0e0089e7bf281e67496272472ad423")
  , (`ThreeBodyCertified.sub2,
     "895e61c3d1652cc4754260699530077b16f34e907b0ae3cce925b94b39815e19")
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

    -- Verify 0 Classical.choice, 0 sorryAx, 0 native_decide across ALL local constants in the module
    let mut moduleClassicalCount : Nat := 0
    for cName in modData.constNames do
      let axsAll := collectKernelAxioms replayedKEnv cName
      for ax in axsAll do
        if ax == `Classical.choice then
          moduleClassicalCount := moduleClassicalCount + 1
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in module constant {cName}"

    let mut targetPinMap : Std.HashMap Name String := {}
    for (n, h) in pinnedTargetTypeHashes do
      targetPinMap := targetPinMap.insert n h
    let mut helperPinMap : Std.HashMap Name String := {}
    for (n, h) in pinnedHelperDefHashes do
      helperPinMap := helperPinMap.insert n h

    if declStrs.length != pinnedTargetTypeHashes.length then
      throw <| IO.userError
        s!"REJECTED: target count mismatch (got {declStrs.length}, expected {pinnedTargetTypeHashes.length})"

    let mut typeRootDeps : List Name := []
    let mut emptyCount : Nat := 0
    let mut propextOnlyCount : Nat := 0
    let mut propextQuotCount : Nat := 0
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

      let axs := (collectKernelAxioms replayedKEnv dName).toList.mergeSort (fun a b => toString a < toString b)
      for ax in axs do
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {dName}"
      let expectedAxs : List Name :=
        if emptyAxiomTargets.contains dName then []
        else if propextOnlyTargets.contains dName then [`propext]
        else [`Quot.sound, `propext]
      if axs != expectedAxs then
        throw <| IO.userError
          s!"REJECTED: exact axiom set mismatch on {dName} (got {axs}, expected {expectedAxs})"
      if axs == [] then
        emptyCount := emptyCount + 1
      else if axs == [`propext] then
        propextOnlyCount := propextOnlyCount + 1
      else
        propextQuotCount := propextQuotCount + 1
      let axList := axs.map toString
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

    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} pinnedTypes={declStrs.length} pinnedHelpers={helperDeps.length} emptyAxioms={emptyCount} propextOnly={propextOnlyCount} propextQuot={propextQuotCount} classicalChoice={moduleClassicalCount} trustLevel=0"
