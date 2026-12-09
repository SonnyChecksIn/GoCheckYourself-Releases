/-
  CheckReplay.lean
  Author: Sonny
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and B3+ type/helper-pinning verifier (`trustLevel := 0`).
  Enforces:
  - No custom axioms (`axiomInfo`), no `opaque` constants (`opaqueInfo`), no `unsafe` constants
    across both `AreaLawChecker` and `VerifyAll`.
  - Allowed axioms: `[propext]` only (zero `Quot.sound`, zero `sorryAx`, zero `Lean.ofReduceBool`,
    zero `Lean.trustCompiler`, zero `Classical.choice`).
  - Full kernel replay of `AreaLawChecker` and `VerifyAll` via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Strict B3+ pinning: every target theorem's canonical `(levelParams, Expr)` type serialization
    and every transitive local helper definition/inductive/ctor/rec matches its pinned SHA-256 digest.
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

def flaggedAxioms : List Name :=
  [`Lean.ofReduceBool, `Lean.trustCompiler, `sorryAx, `Classical.choice, `Quot.sound]

def defaultTargets : List Name :=
  [ `cert_d2_perim_ok
  , `cert_d3_perim_ok
  , `cert_d4_perim_ok
  , `cert_d5_perim_ok
  , `cert_d2_allrect_ok
  , `cert_d3_allrect_ok
  , `cert_d4_allrect_ok
  , `cert_d5_allrect_ok
  , `all_ym_arealaw_certs_ok
  , `cert_d2_perim_trunc_b3_ok
  , `cert_d3_perim_trunc_b3_ok
  , `cert_d4_perim_trunc_b3_ok
  , `cert_d5_perim_trunc_b3_ok
  , `cert_d2_allrect_trunc_b3_ok
  , `cert_d3_allrect_trunc_b3_ok
  , `cert_d4_allrect_trunc_b3_ok
  , `cert_d5_allrect_trunc_b3_ok
  , `all_ym_trunc_b3_certs_ok
  , `geom_invariants_verified
  , `YmAreaLawLean.geom_invariants_exact
  ]

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`cert_d2_perim_ok,
     "184387970dba04f30ffadbaa13841deed0fd4a59a279d37d7e08252101f77e77")
  , (`cert_d3_perim_ok,
     "63099aa1d1b0486da120221226605797876b9bab743e9168877ae2e185e8af1b")
  , (`cert_d4_perim_ok,
     "c0a59ddf6323464d04a9e817551b3bb6765f1c450592946eda1a6ab214455919")
  , (`cert_d5_perim_ok,
     "8cd07018ed33e4315fcd767fb7ac3d747a2a0d1acd25e8c6d4a3000305122275")
  , (`cert_d2_allrect_ok,
     "212c6b7dfaeda464beaa6bfa32a47eb0432682d505e59c6360f3a0f6ccd9bbd3")
  , (`cert_d3_allrect_ok,
     "5adb6f7009c5eb685a16eed677d55913c008d74e9bfddbef9aa61c22665a11df")
  , (`cert_d4_allrect_ok,
     "200368c86e8028bfba4215bde4fb5c700c44d42eaad5c5298efee3ab29131295")
  , (`cert_d5_allrect_ok,
     "1e6b2f25f563934c58f437e37b5f1d0dac93dac2ee600c5936560fd929ece4c3")
  , (`all_ym_arealaw_certs_ok,
     "f30fedf7b778bff500a79c6ee077c4661affb97e99ec42c5edbad433aa41ace6")
  , (`cert_d2_perim_trunc_b3_ok,
     "78bc6c4f9795e80fe431e9abeeb83bb34c6f32b1998751565dedb4461ebf2cc1")
  , (`cert_d3_perim_trunc_b3_ok,
     "213b931c895d960716593ef33aa06612846e19585cb845f5c24547f985278c24")
  , (`cert_d4_perim_trunc_b3_ok,
     "2a5be9d3f3420ba9435b0b84889cd79e634f49112ab6649b55ec0ba3530be1ff")
  , (`cert_d5_perim_trunc_b3_ok,
     "c16b9fb44f6c331358b09a60e896418e0fd1238037c7759fabef7409e8f22c23")
  , (`cert_d2_allrect_trunc_b3_ok,
     "7c77c24afac907de8be0dc7c44ff8e1fbc39f829a5b990cd862bfed4e28a22cd")
  , (`cert_d3_allrect_trunc_b3_ok,
     "7e198ab8efadb68c5048f0fb3208297db46b76e11967a784709b28faab4a57f1")
  , (`cert_d4_allrect_trunc_b3_ok,
     "8db50cad0951d6df0adce786c1a1416d3a95cc04b04bd520eefe76329695cb32")
  , (`cert_d5_allrect_trunc_b3_ok,
     "7d06b7922b08f517b2db7f9725e0a22ee3e60bd537bc192808ed2bbb46775ce7")
  , (`all_ym_trunc_b3_certs_ok,
     "86e0830b1f0949187847bcd901f59c3a508bbbb8fb9c22c774c56f6dec6d9479")
  , (`geom_invariants_verified,
     "d1f8f64dc18ff09ae9f48b15e26f4ecfc8c3e9f79d9c79d309a9713f1233414c")
  , (`YmAreaLawLean.geom_invariants_exact,
     "d73395f84919afe1ca8036ed20230a33124c8531f9c8e5f2b26a493bff734a30")
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`YmAreaLawLean.DimCert,
     "748f8afe9720ff8f8a95a17e42240b4317d007d0dda8dadf1e625e85988bc46f")
  , (`YmAreaLawLean.DimCert.allRect,
     "92df15f282bb77f73a41bb6c568282fe800d92e610e9a184eb2e3cbc28d7889c")
  , (`YmAreaLawLean.DimCert.bMin,
     "c1a91f4add4b319f517092f3166c4742e40db1bf82b65da1610c37f7025cc326")
  , (`YmAreaLawLean.DimCert.bTrunc,
     "0f63e80a7ceff791dce6a3b3478dd36a3cf4bbc50fa547c315fd3e529d5fcb29")
  , (`YmAreaLawLean.DimCert.beta0,
     "db92b7f3a8efcf241bd59554cf98e8afbd3cfc7a0609a2de611ba30bddf92cd3")
  , (`YmAreaLawLean.DimCert.cQ,
     "eeba58275ee453dad0021f6266c0f65f2070ee1df769720da8a592168065d1ef")
  , (`YmAreaLawLean.DimCert.d,
     "26eda41735ac8a51a3120fa90fba0fec7c1d45e814842e134d87c894f1e7cf7c")
  , (`YmAreaLawLean.DimCert.expRLo,
     "16965a79c685b9d84dcb0ead840d896afb73e65e9d385f0faefe4b3378dc46f6")
  , (`YmAreaLawLean.DimCert.lEta,
     "f2214c1f3ee47542daa6c3b9dbaf7023f821beacc5cb362765c1b4ff2f5a94b9")
  , (`YmAreaLawLean.DimCert.mk,
     "606411ef17580034bfb06dac5615bc6e9393aa99065e0ee7a9dc134d12bb2a5e")
  , (`YmAreaLawLean.DimCert.n0,
     "6e9be1af13d370e2f82bbdcdb42c5b83a7391b5af2c5dd595e2001a7b41856b8")
  , (`YmAreaLawLean.DimCert.n0Trunc,
     "83fa38b947de407ddd0e2704d004a0f7dd1a049ffaaa966b5f9d99f666957f5b")
  , (`YmAreaLawLean.DimCert.rNetWitness,
     "46a1896a2989b295d9150653f596c0405d0c58cb22ab8af28b5bdcfb7dee8421")
  , (`YmAreaLawLean.DimCert.rho,
     "2ecffb19909026fa2428dbd0d0541cdcb52329653f36860f58c4f9c3c95955bc")
  , (`YmAreaLawLean.DimCert.theta12,
     "8966273fe704298edee97d11551b59400396c08faf60b561706c6a02744e44aa")
  , (`YmAreaLawLean.DimCert.theta3,
     "91fac7ce41b2f1c0fd51a2d14abab2051fe80114309f2050c80ca6f086b20818")
  , (`YmAreaLawLean.DimCert.theta4,
     "2453889f94ceb7a46dd3efad6ce6e589df7269c730bc8bd99e38a5c6c208f5c9")
  , (`YmAreaLawLean.DimCert.uBad,
     "1c4f5e4bd961d8b3b92d28b45be9537b396193a951a17adbb66239c925e0fac2")
  , (`YmAreaLawLean.QPos,
     "a8dfcdce9b086f3a0378324eb808908b29fe1d1b15d8ad8ca772377ecc06dc1b")
  , (`YmAreaLawLean.QPos.add,
     "d20e8aebeeab79d64336b4d8df027578fa398f20675d945bb6766f6b4780b3c9")
  , (`YmAreaLawLean.QPos.den,
     "d6aeefa4d9b22e23b4f23f7fe091c6fcbaf979c5bc872eaedcc0fbe4722e4ffa")
  , (`YmAreaLawLean.QPos.div,
     "5336bf6910fbcb0ff1626b47aff32b0480b954c9695e56ce8a53e62ed3b127da")
  , (`YmAreaLawLean.QPos.inv,
     "243461e0ede4335806f844bc560a67eeb44e13002d3d95c709264101947d209e")
  , (`YmAreaLawLean.QPos.le,
     "ffbd349faccd2eaa9ffc1e0019d43317c69e45221cb4796a3aed5f5711509d20")
  , (`YmAreaLawLean.QPos.lt,
     "b76780668fae454e8bcb674c12b95ac2f38c81aefbcd791014e29fa9c046f64e")
  , (`YmAreaLawLean.QPos.mk,
     "f82349b3b7212c76268473c90f4cb46724e5bdb556992e978e00da4920962c2a")
  , (`YmAreaLawLean.QPos.mkNorm,
     "1ef8e14ba1a49fe9f2ddb1300de78f64df33e26d65554a06a19a6217014165b9")
  , (`YmAreaLawLean.QPos.mul,
     "6b33c45d72daeb7b3967280582672aa7e82206fd30b0902bf89a3fe49f39ba1d")
  , (`YmAreaLawLean.QPos.norm,
     "b8904608d228cc19aabc8309cc895b52acc38659d10ada1d1d754b702b89bbfe")
  , (`YmAreaLawLean.QPos.num,
     "b7779b1aa65bb2156514094155fd39ab25e86494efdae9586a11cee976517403")
  , (`YmAreaLawLean.QPos.ofNat,
     "fd583a5829522b502545320fa2a046f8068222403c356f33e618f0dea1d54d04")
  , (`YmAreaLawLean.QPos.pow,
     "62328862ff6062e9ea11050878fa6406dadd757dde490c8f9b0d54b685d8cc3c")
  , (`YmAreaLawLean.QPos.powAux,
     "b74ffb1ae19a4b245108033bd3987d0c6aa616a7de23643ffa94d1eebe665448")
  , (`YmAreaLawLean.QPos.powAux._f,
     "701c1d8a6d0edee58f33aca66ac7d67d92f0a3c2c6e74cf39400c9086e32f3d2")
  , (`YmAreaLawLean.QPos.powAux.match_1,
     "7e85b64f2e0b20009a417c7b0bd77d9162faad2c4ee61954e001006e4c2b2710")
  , (`YmAreaLawLean.QPos.sub?,
     "52b00ea29e49001183a3126181b283d03bdd3b91bf7a9cb77b83172a74aa7ede")
  , (`YmAreaLawLean.expTaylorBounds,
     "929ead2d07d85da6fb8c508c1781fce5626117445da3087024ae289321b36bd7")
  , (`YmAreaLawLean.expTaylorBounds.go,
     "de690b9a608efc290a137d309f80cc86d7c3e72b3e4ddb46e0b9d75b3605b35f")
  , (`YmAreaLawLean.expTaylorBounds.go._f,
     "2263498cb760dc38daa58a6c044a1707c79226a7d41ef38ee57c72796afaaab2")
  , (`YmAreaLawLean.expTaylorBounds.match_1,
     "d8242bb910e2245454dcab5dbac1d42f2aba8dca36ea079e30b133ac772b9446")
  , (`YmAreaLawLean.expTaylorBounds.match_3,
     "5db78279e05d22c60146213be39594e240daa143e5ccf8333b8d03e808a3164c")
  , (`YmAreaLawLean.verifyDimCert,
     "205db164cbcccc5103ff6b42e9195751e6814cd505f9816ce01a5a6b39e1a119")
  , (`YmAreaLawLean.verifyDimCert.match_1,
     "1c18067897bb95a4f2f9bcda7bfd1d124df9b413ff0cb69a1941118da9c8bb02")
  , (`YmAreaLawLean.verifyLemmaB3At,
     "7b221283024983b0d4b3050f4abe98bc93c377df0f3df0f3fd8421bb94e191fd")
  , (`YmAreaLawLean.verifyLemmaB3At._sparseCasesOn_1,
     "fc3d4a77d19525126e107d7802f7dbaa0961deba465f9135359e62ac302a867d")
  , (`YmAreaLawLean.verifyLemmaB3At.match_1,
     "2b077d310f3979b9d75addfd8e12d8b789dc4f6b12e2e153c339c44c097f64d5")
  , (`YmAreaLawLean.verifyLemmaB3At.match_4,
     "3f1b718d522c78be3cd1222f6cb0c9fbda831436bdf7a29010e827f37e66a888")
  , (`YmAreaLawLean.verifyLemmaB3At.match_6,
     "05b6390451cb97055cad0a5eefd151e7d1d00833334ed86ad9e3f21f2be4ac16")
  , (`YmAreaLawLean.verifyTruncB3Cert,
     "4dc73e9cc3f9d59559eebaf252918a25bbe44aea2dc4a3c0bf3799d5e2ef9cfe")
  , (`allCertsList,
     "fa8d1c059998c0e62493bd94b03cbaf0996b7d74696877c5744c58d34b47828b")
  , (`certD2AllRect,
     "eea31263aae65f974456c57107887c4e2a98687188a4c8320b138f480a0e5229")
  , (`certD2Perim,
     "ba2cd47e643c51821b51a9ea4f90d90fc4fb98e486ee5c1f603723a79431de39")
  , (`certD3AllRect,
     "3ab6f4ea0a5e256126d6deda19c7f037a2af8900e708f22fba592c3b51721f02")
  , (`certD3Perim,
     "9c5915a77d7ede1afb596396d0957e722edad87e92ac3ab2e69a43be4263a071")
  , (`certD4AllRect,
     "182afac2b981e7317f356469616de3534509ca7063afbdef3e82dad2a68c3d49")
  , (`certD4Perim,
     "70e866356051ecd5a853e590787f7894f85f9d3c5dc62a903e75867689044053")
  , (`certD5AllRect,
     "a129b3cd64880401c1b0ec6646c672d88dca10c764cd0249e83f1a93833b7715")
  , (`certD5Perim,
     "583ad34ab284f2529febe43148269de6320e32303206fca00e674f9e185bc57c")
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

def replayModule (modName : Name) : IO (Kernel.Environment × Array Name) := do
  let env ← importModules #[{ module := modName }] {} (trustLevel := 0)
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"Module {modName} not found in imported environment"
  let modData := env.header.moduleData[modIdx.toNat]!
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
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
  let depImports := modData.imports.filter (fun imp => imp.module != modName)
  let baseEnv ← importModules depImports {} (trustLevel := 0)
  let replayedKEnv ← Kernel.Environment.replay newConsts baseEnv.toKernelEnv
  for cName in modData.constNames do
    for ax in collectKernelAxioms replayedKEnv cName do
      if flaggedAxioms.contains ax then
        throw <| IO.userError s!"REJECTED: flagged axiom {ax} in {cName}"
      if !(allowedAxioms.contains ax) then
        throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {cName}"
  return (replayedKEnv, modData.constNames)

def main (args : List String) : IO Unit := do
  if Sha256.sha256Hex "abc" != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" then
    throw <| IO.userError "INTERNAL ERROR: SHA-256 self-check failed"
  let (emitCanonical, _rest) :=
    match args with
    | "--emit-canonical" :: tl => (true, tl)
    | other => (false, other)

  initSearchPath (← findSysroot)
  let (kenvBase, baseConsts) ← replayModule `AreaLawChecker
  let (kenvFull, fullConsts) ← replayModule `VerifyAll

  let mut localSet : Std.HashSet Name := {}
  let mut constCount : Nat := 0
  for cName in baseConsts do
    if !localSet.contains cName then
      localSet := localSet.insert cName
      constCount := constCount + 1
  for cName in fullConsts do
    if !localSet.contains cName then
      localSet := localSet.insert cName
      constCount := constCount + 1

  let mut targetPinMap : Std.HashMap Name String := {}
  for (n, h) in pinnedTargetTypeHashes do
    targetPinMap := targetPinMap.insert n h
  let mut helperPinMap : Std.HashMap Name String := {}
  for (n, h) in pinnedHelperDefHashes do
    helperPinMap := helperPinMap.insert n h

  let mut typeRootDeps : List Name := []
  for dName in defaultTargets do
    let kenv := match kenvFull.find? dName with | some _ => kenvFull | none => kenvBase
    let tinfo ←
      match kenv.find? dName with
      | none =>
        throw <| IO.userError s!"REJECTED: target declaration {dName} missing after kernel replay"
      | some (.thmInfo ti) => pure ti
      | some _ =>
        throw <| IO.userError s!"REJECTED: target declaration {dName} is not a kernel theorem (.thmInfo)"
    let sig := serializeTheoremSig dName tinfo
    let actualHash := Sha256.sha256Hex sig
    if !pinnedTargetTypeHashes.isEmpty then
      let some expectedHash := targetPinMap.get? dName
        | throw <| IO.userError s!"REJECTED: unpinned target declaration {dName}"
      if actualHash != expectedHash then
        throw <| IO.userError
          s!"REJECTED: theorem type mismatch on {dName} (got sha256={actualHash}, expected={expectedHash})"
    for dep in tinfo.type.getUsedConstantsAsSet.toList do
      if localSet.contains dep then
        typeRootDeps := dep :: typeRootDeps
    let axs := (collectKernelAxioms kenv dName).toList.mergeSort (fun a b => toString a < toString b)
    for ax in axs do
      if !(allowedAxioms.contains ax) then
        throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in {dName}"
    let axList := axs.map toString
    IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}] type_sha256={actualHash}"
    if emitCanonical then
      IO.println s!"  CANONICAL_TARGET {dName} {sig}"

  let helperDeps := collectLocalTypeDeps kenvFull localSet typeRootDeps
  if !pinnedHelperDefHashes.isEmpty then
    if helperDeps.length != pinnedHelperDefHashes.length then
      throw <| IO.userError
        s!"REJECTED: local type-helper count mismatch (got {helperDeps.length}, expected {pinnedHelperDefHashes.length})"
  for hName in helperDeps do
    let some cinfo := kenvFull.find? hName
      | throw <| IO.userError s!"REJECTED: helper {hName} missing after kernel replay"
    let sig := serializeLocalConst hName cinfo
    let actualHash := Sha256.sha256Hex sig
    if !pinnedHelperDefHashes.isEmpty then
      let some expectedHelperHash := helperPinMap.get? hName
        | throw <| IO.userError s!"REJECTED: unexpected unpinned local helper {hName}"
      if actualHash != expectedHelperHash then
        throw <| IO.userError
          s!"REJECTED: local helper definition mismatch on {hName} (got sha256={actualHash}, expected={expectedHelperHash})"
    IO.println s!"  HELPER_SHA256 {hName} {actualHash}"
    if emitCanonical then
      IO.println s!"  CANONICAL_HELPER {hName} {sig}"

  let pinState := if pinnedTargetTypeHashes.isEmpty || pinnedHelperDefHashes.isEmpty then "UNPINNED" else "PINNED"
  IO.println s!"KERNEL_REPLAY_OK modules=[AreaLawChecker, VerifyAll] constants={constCount} targets={defaultTargets.length} helpers={helperDeps.length} types={pinState} allowedAxioms=[propext] trustLevel=0"
