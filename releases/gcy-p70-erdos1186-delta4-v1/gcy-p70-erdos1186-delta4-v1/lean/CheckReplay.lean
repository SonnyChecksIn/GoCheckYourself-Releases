/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and type-pinning verifier (`trustLevel := 0`).
  Enforces:
  - No custom axioms, no opaque constants, no unsafe constants.
  - Zero `Classical.choice` (`allowedAxioms := [`propext, `Quot.sound]`, with 2 targets strictly `[]`
    and 1 target strictly `[propext]`).
  - Full kernel replay via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Strict theorem-statement type pinning: every one of the 12 target declarations must be a
    kernel `.thmInfo` whose canonical structural `(levelParams, Expr)` serialization matches its
    pinned FIPS 180-4 SHA-256 digest, AND every one of the 107 local helper definitions/structures/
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
  [ `Erdos1186Certified.exact_rational_delta4_bounds_and_order
  , `Erdos1186Certified.cyclic_coloring_33_and_11_exact_densities
  ]

def propextOnlyTargets : List Name :=
  [ `Erdos1186Certified.prs_l128_palindrome_and_bound_cert
  ]

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`Erdos1186Certified.lemmaB_window_injection_and_landing,
     "b414dcafce3859770b52a8901f56cbd97641ce8446a4f20bc3037ad0f4307607")
  , (`Erdos1186Certified.lemmaB_finite_counting_ineq,
     "f868ad8403321c17e94fe4454ac625e30edf0f2822b23430add7aa355341e483")
  , (`Erdos1186Certified.window_count_closed_form_and_error_bound,
     "a2e8f69a07258a65c4c11ac31b6e56ed22423494dba9680382b1c595b205f869")
  , (`Erdos1186Certified.finite_n_density_lower_bound,
     "f65f9f4b4420bc52c5f2ebae0b577aa2f4ab8570131cd46ad1dfc088d74f77e7")
  , (`Erdos1186Certified.covBound_of_grid,
     "a80e3f3c47bffa9226376ec416dd0cb830374938698eec3eccf4af9f237a77d9")
  , (`Erdos1186Certified.vdw_search_sound_and_len34_witness,
     "7962297b8db5d94adfa275a4382e4dea64cee7d788f7c7bbbb408d818be49616")
  , (`Erdos1186Certified.exact_rational_delta4_bounds_and_order,
     "10c6cef77941e626b43d62f686c77e17d904e765c3bdd8c7fff209ee13b3e418")
  , (`Erdos1186Certified.degree_le3_minorant_obstacle,
     "6006fb71af9f2ac1d69550ddf951da6c12659538c19e8c775e74e64ee7b76dbb")
  , (`Erdos1186Certified.cyclic_coloring_33_and_11_exact_densities,
     "e1f04380a3cd36cc464ea72b4bd59c962493a0d147c7250692e5458e44da2765")
  , (`Erdos1186Certified.prs_reversal_invariance_all_even,
     "541c462e0b700b7b5a00050e96e3ea86e9ce6008461557117f1d0f602924d841")
  , (`Erdos1186Certified.centrosymmetric_block_psd_and_convex_avg,
     "bb6e07641b0124c9b21ac809eb88a211ab286e7e670d26d368b8ee0e76b3045e")
  , (`Erdos1186Certified.prs_l128_palindrome_and_bound_cert,
     "15fbae4bb96a0c3ba9a5fbbb80915058be76899a3174de5b5609414b1297e4f7")
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`Erdos1186Certified.DegLe3Poly,
     "2bbab5118b387d0031688f01ca19f587026a412b783d54027c6bfefc7416b8a1")
  , (`Erdos1186Certified.DegLe3Poly.c0,
     "8203c0ef7b9f404ce1eb0eeab4d145751dc41e680b87133258c3e152f3b70df6")
  , (`Erdos1186Certified.DegLe3Poly.c1,
     "9d26beaf437a3bd4b7055102cf5065e8d942bd8eefc53aca30c23115c804dc1b")
  , (`Erdos1186Certified.DegLe3Poly.c12,
     "942059321bd8bf8d6372c7e87ce641bde708b4b5547a5d2668357d7e07fb0b54")
  , (`Erdos1186Certified.DegLe3Poly.c123,
     "dc222a6a3e02678a0a2ac9ef6961daf38832713854d8983838765a6aaff1cf00")
  , (`Erdos1186Certified.DegLe3Poly.c124,
     "69d58aa9483d2f66d1bb56c1c0d8fe522bd76f68f1390eacf7aed79dd97f1461")
  , (`Erdos1186Certified.DegLe3Poly.c13,
     "6842e568b552fa0fdd2c90533cf670f52b63cd0e29997d2731a47c3d1ed241a4")
  , (`Erdos1186Certified.DegLe3Poly.c134,
     "bc369ce88c779387ed0ed05f409fbd7b8fa95ca4299d4d2323854a062fb21b33")
  , (`Erdos1186Certified.DegLe3Poly.c14,
     "345b02d7f2c69a404eda0496cadf5c5ff6e8393dd015631e5fc944f6d63f3e5a")
  , (`Erdos1186Certified.DegLe3Poly.c2,
     "a1598390b9832bdeff61842ea678e5a01096e6ae6a9fc18af15f092e3ff2cf29")
  , (`Erdos1186Certified.DegLe3Poly.c23,
     "9e9e9fe4596cbfe705f47b71ba4f6dade2ed24933d50011be117c41a4f97b75f")
  , (`Erdos1186Certified.DegLe3Poly.c234,
     "a30707cb8efbbe43b547bbe32b4aabb685f0c326db35113ddff79d91faa580a8")
  , (`Erdos1186Certified.DegLe3Poly.c24,
     "0e80ffd2514100432f77c11f8e6121741804b634ddd9dc1d240717ca4b4d7155")
  , (`Erdos1186Certified.DegLe3Poly.c3,
     "3be35105092891113b1cfed5405d6ae85c85b409d8fb4f203d610bf5242d7677")
  , (`Erdos1186Certified.DegLe3Poly.c34,
     "06c47d5c49b292cf89990b0128d9bc9a3088c2aac67cd1deb7d9cb42ec9ec773")
  , (`Erdos1186Certified.DegLe3Poly.c4,
     "b58a7318fe492ede03c4d898456aa55f2df745efdf09028078d66f9092f899c3")
  , (`Erdos1186Certified.DegLe3Poly.eval,
     "987ddce88ae7354b48ec5b7ff2a2a02f41432157240f783a5a95c7f0c43005d3")
  , (`Erdos1186Certified.DegLe3Poly.mk,
     "d7a4dd6950f52c6666483a6dab5b1a97c7ea12d2ca2df5354921238aba545acb")
  , (`Erdos1186Certified.LemmaBData,
     "a00521f673497d7173607ee77d1968d1ca50d42e8fc2692c73e8718a6e1956b4")
  , (`Erdos1186Certified.LemmaBData.A,
     "0087c2c0e4f68cbfc775b2e57da63e74cf595112c4ec3ecf025992e871963ea9")
  , (`Erdos1186Certified.LemmaBData.B,
     "ebff649434bc073182240f20f90331d7b86dbc3afe5b8a1bf3dff9963d5049aa")
  , (`Erdos1186Certified.LemmaBData.CovBound,
     "4678dd0d84f91cce4a545a0833bf9d63c36faf4f4966e58e72545e0a53e5ac77")
  , (`Erdos1186Certified.LemmaBData.InPoly,
     "7b446de1e3012bc0730eb438b28753dc46cd6637fbd5d9f87d5ebad1934fbfca")
  , (`Erdos1186Certified.LemmaBData.K,
     "b6a04bf9c9810ce5b6c82d72dc0ddcfc5f5cd5c650b0b4179922270ecdd54c16")
  , (`Erdos1186Certified.LemmaBData.Q,
     "ebe09338b0db2c4f0aee3b75cd54964ffa8af0db97e7996fb46e5d1d978ede6a")
  , (`Erdos1186Certified.LemmaBData.R,
     "a641066b2db46f5f3f0c6f715747e80ada57d10c13a95dc392637914319b1887")
  , (`Erdos1186Certified.LemmaBData.S,
     "741378674a157065558a8bc31a8db9dccc26326e7b261e2fdaf728fe65d5d084")
  , (`Erdos1186Certified.LemmaBData.Tsum,
     "05530b7afebdc250ffe6db9897b1ad0351361a2ea1cf496572c9618d4b589984")
  , (`Erdos1186Certified.LemmaBData.Vnum,
     "de3f49437172ac79530bdb1693d7ad864658d35185fbf494f2e987c55d4fe9bb")
  , (`Erdos1186Certified.LemmaBData.W,
     "2442a590a8122c9c6e80e1a323aff5fa0d17f2c2b3276d0a684c7cb747fc7ac3")
  , (`Erdos1186Certified.LemmaBData.WindowMin,
     "567c114d936bc61d2a58f2e10f9174082b7e5f5b3abb6f637c3aa8e7ed15d6b2")
  , (`Erdos1186Certified.LemmaBData.Znum,
     "a1e6dae525654147538cd73b96e54a635ca7852ab0043edfd31aad0be4d6d233")
  , (`Erdos1186Certified.LemmaBData.bnd,
     "1eb389681bc0805697ae6d6d5affd51236bfe4fe403e3ca8124825de906f65b3")
  , (`Erdos1186Certified.LemmaBData.cov,
     "2a767130fa73a13fc4ac2f98c00058e73b0015ea887a70faef051648c7f6e253")
  , (`Erdos1186Certified.LemmaBData.g,
     "9dd8d657d183366aca5a557debd50039e15b5cca7e8025d703374894f855e7b4")
  , (`Erdos1186Certified.LemmaBData.gridOK,
     "e71a66b679c4bb175491f666b1361a7768d58cb18d68b056c43f46d265b0b171")
  , (`Erdos1186Certified.LemmaBData.gridRow,
     "ec66d6e75c0fa3d7cfe2cac054366cf59748588b203c768e2fb55ffba8c340eb")
  , (`Erdos1186Certified.LemmaBData.lo,
     "6a6b0cf301f72c7fe3a659a29e9d943d456354a7980d5b4ec4334a123f7093ea")
  , (`Erdos1186Certified.LemmaBData.m,
     "468e6dc9a750317c0232ed0109722e2547d53cf3f04976257d854980b9ed1eea")
  , (`Erdos1186Certified.LemmaBData.mk,
     "82211a4d9183119cec692dd4b559873acc49c1a3285387f7fc91c17188c5c54e")
  , (`Erdos1186Certified.LemmaBData.t,
     "654b65af53794739024795fcf4953c31711c8890d1d732a457b20138f95e5d4d")
  , (`Erdos1186Certified.LemmaBData.val,
     "0b1f6cc9e845e45c88ea30908679754a014c123ceb68ff4f6e062c057c05fdf6")
  , (`Erdos1186Certified.allRange,
     "970990b8fd4008526d9cec2877349c3ef845c835dcf28d0c362f21a73faafa46")
  , (`Erdos1186Certified.allRange._f,
     "79f6af6ee6254b6bbbbacfae74a1c4d0ab7c6ffe94003117ee1893a275ce535b")
  , (`Erdos1186Certified.allRange.match_1,
     "4de9ef2282d44c5401ba00f1fd4f422c31e06d4b34a17cb71fb5c5cf43fa040b")
  , (`Erdos1186Certified.anyRange,
     "26effeffada440b03bf3a060948c5b477709aa8b27926e8d1adba2db75612cca")
  , (`Erdos1186Certified.anyRange._f,
     "5a6b4a6ae0e89f72a1ecba8628b73c881b529df85c9d9945313d0f44890aea7e")
  , (`Erdos1186Certified.binAt,
     "83133876b8cd2a1258cb87c62ed9809bc1931257025192ddf5d3a825722996a7")
  , (`Erdos1186Certified.cert35Data,
     "028de61477988a65927920101049e2e72d71e24a52d2e131bde5bbe81adb5d8c")
  , (`Erdos1186Certified.cert35Den,
     "8b7a24286742802db3faeeeaaa1322f9cef4b12f574b83746615c2f62e179a99")
  , (`Erdos1186Certified.cert35Num,
     "8945208afa906f947c7b327a5436e7a47f85a75d396ec091180c29de6c443507")
  , (`Erdos1186Certified.cert35RList,
     "bd4f540e55b02cbc3281dbbcd276c9067869de9c8da350337f00e77599988856")
  , (`Erdos1186Certified.cert41ClosedData,
     "4356df0c9d125013f27288060ee9fd4d0d1d758458d46beb97e2a4da61d7559a")
  , (`Erdos1186Certified.cert41ClosedDen,
     "a00989fd2251a5bfb9fab509fb86f56f0229d04791af52fd88d2937a43dbdbdf")
  , (`Erdos1186Certified.cert41ClosedNum,
     "0ea2b261dd59a7ccb3523500222960573ddafac64daa96b9c56fa1691aed3299")
  , (`Erdos1186Certified.cert41PlantedData,
     "8325af4d7921815473951e00d3d359b3afc80511ea31e38728b1ba2a9249a2f0")
  , (`Erdos1186Certified.cert41RList,
     "3c07a76df9a1644f97eb4ac921b32da1e8a0d6a0952a7f1ec47e32524636ef80")
  , (`Erdos1186Certified.cert41SharpData,
     "4d4556babd30ee6546b74953741e574cda7cd08964a036623a4ff00b6e58edb2")
  , (`Erdos1186Certified.cert41SharpDen,
     "80d6637dc44fb6fd61ad12e184dea8a75630e990c9e9ef98319751d9c094c6b4")
  , (`Erdos1186Certified.cert41SharpNum,
     "bfdb93fb05edf783a1a7a436dad6c233600a579984a7ae47ec9020bcf6262395")
  , (`Erdos1186Certified.cert41TList,
     "b1c199b6286e8eec59277dfb6d0692bdd180a7be28dfa22953e0a87c12abdd2d")
  , (`Erdos1186Certified.cert41WList,
     "12744dbe27222d00e1fd3c67d038429f2554ac61ce45989a6e1482185ce8fd5b")
  , (`Erdos1186Certified.cyclic11Pattern,
     "1b77dec41168c55654555ae9f5b787f825fb4291e923a1be860d0e86680c221a")
  , (`Erdos1186Certified.cyclic33Pattern,
     "8b11ca9dc2ae3d991d09acf8d402105b7253ee382bd81d35dc0462417a12b502")
  , (`Erdos1186Certified.cyclicMonoSum,
     "c7fbca586ab7c9e24cb6a242bb0e5b9b6d8bab3dd0c912eff4b3e8b0cfae4a0a")
  , (`Erdos1186Certified.cyclicOnesCount,
     "d431a802e97baaa4348dcf4a4311428d7b5e76db2eea7a1762912fec06ac60b0")
  , (`Erdos1186Certified.endsMono,
     "3c0ecde2bf5b68159ee3c25d6268de052f45e58ad5a35fa7e9b83ca710a3179e")
  , (`Erdos1186Certified.gramMat,
     "d388d681decb922c4cba76f16f03761ca6c41cd5c56a65e5c18342e828902363")
  , (`Erdos1186Certified.hasNoMono4AP,
     "bf7686c7245a41b764ce6b80853c86b1a21f5340bb7cffb4dd8c1f66bb294b5a")
  , (`Erdos1186Certified.inPolyBool,
     "72a48bc9476bce8c3e5c76d9861cc21c20cc7bc33673441be98468aaff393d14")
  , (`Erdos1186Certified.isMono4APBool,
     "6098a5ac22c7e9beb4b10fafc626e6110403559fb4baf23d13f3f9e74c0eb631")
  , (`Erdos1186Certified.isWinBool,
     "f6bd6f087b2d60ef7f25de4fc0097b3498b8156859ba72f699887c746c2a6174")
  , (`Erdos1186Certified.lemmaBValueMatches,
     "fc86d78feaf59a11fa320e9609443a5b13d33bd44e28fd9b06ec921a2e9da068")
  , (`Erdos1186Certified.listAllPos,
     "a87ed5c7a56da26efac1db51c3647b5411563488689606aa7e3f5869ecbce03f")
  , (`Erdos1186Certified.listAllPos._f,
     "e72eaf5065414ec589e6f80709ce2c4c1b86b0ba09b2de77849c293de2b1c556")
  , (`Erdos1186Certified.listGetD,
     "d322d9192167ec8b15c292b9f57f5cc856b44b336ddd25a47b8d35524a63864e")
  , (`Erdos1186Certified.listGetD._f,
     "1b427c24f72ca3ce1691fb55a7b8664e037f2479a97ac6d90fd475e8bd211b1e")
  , (`Erdos1186Certified.listGetD.match_1,
     "2c848e8b8d6e67830705018dadbd1706349f281c8bb4bf74d899265f8a25321c")
  , (`Erdos1186Certified.listSum,
     "4b2b28524d0297d5d47d0a52d8275c2cb987d8c8118ee3cda7b75eec59c3b10b")
  , (`Erdos1186Certified.listSum._f,
     "806c34d7d361866a5162d5f5baefd0a204b1c338c155be74490a6362e555087b")
  , (`Erdos1186Certified.listSum.match_1,
     "7462ec5bdffd0ad3c2e6103e2ca1d23a704fac644320853e113d94ea97a95233")
  , (`Erdos1186Certified.minusBlock,
     "2043d4808a9b46db0d10f2699bcae09bc6ac6ec8778a20d39b61d9b5911f105a")
  , (`Erdos1186Certified.mono4Sign,
     "b045260f5e3b65bd25b895001f2c768009eee5f24bf676f08408a47048ce4691")
  , (`Erdos1186Certified.monoCount4,
     "b24a7cb5f28635527392008ddd711515967856d57d17c746db8bd843e28f2a91")
  , (`Erdos1186Certified.nonCentroCounterex,
     "777b87dffae0dba4b1eaf33dc07900c51012cb38028e8d9887b449b04d94bfbc")
  , (`Erdos1186Certified.plusBlock,
     "54e5cef57c1295685ce179b760098b9789a9790f4c1cd0873e01db0cb8eeb4dd")
  , (`Erdos1186Certified.prsA,
     "1a4000383af3555f60de55c8ddb09414ba9a9d1c232be8afe5453bc34c6c1bcc")
  , (`Erdos1186Certified.prsB,
     "210c07db73fce46b522591af58434f3bb8ecd464de4df1f6edf5c72d4aa3ffd8")
  , (`Erdos1186Certified.prsL128Diag,
     "735a0a7c652e28402fddda77b2abedbc28e8b828f61ba1540a19f757b5a12453")
  , (`Erdos1186Certified.prsL128Half,
     "852ba7890706f6fc67fa4436f697313d934eb9e907903b96de251acaf139b989")
  , (`Erdos1186Certified.quadForm,
     "1f8b354750c85195f9cb9e4f73bb069f3514d58d7c918cf9af23618b263e5e71")
  , (`Erdos1186Certified.revMatrix,
     "e50b29a36f390fc2460292b424be5d681b979df3a7310e0e395daa4f5f2f6224")
  , (`Erdos1186Certified.setAt,
     "c35034702906c77eef3cd8d663a490ba7a774603e7e3b4b7007a54b6da36ad06")
  , (`Erdos1186Certified.signOf,
     "f9136d94027fc2725b4dfad5d3ec7b0a44407af665eab6bfaea796ad1b075e06")
  , (`Erdos1186Certified.stepMono,
     "1265b2b7dbb0e2d080da6ffbe6e6dbc9dd082327661c10dc7c3a68f9f0c7f5dd")
  , (`Erdos1186Certified.sumInt,
     "32bb09d85c16c6adffb3c38f54f47e948c767db6a80a17c3cecbe587cc4fb7aa")
  , (`Erdos1186Certified.sumInt._f,
     "2e63abece82d49f8a35cf6f4eee3fe20c45e11a5afca195482272818194e1021")
  , (`Erdos1186Certified.sumInt.match_1,
     "3a0a554bcddd82fbdbbd59ffe80fc598f331953bb9d41f78a8ff70c8bb6f253a")
  , (`Erdos1186Certified.sumOddParity,
     "2f31a9b547c15c0290d5ef0491f2046198f6ee0c7db7cc40ffd296b14f057a87")
  , (`Erdos1186Certified.sumRange,
     "bfbf0eaab8b5b9133992fc82d6c0746e0726b4a8fe92316618f3cfa6754f6b42")
  , (`Erdos1186Certified.sumRange._f,
     "8c0b43de9b71472824c644330a1d75168a3d51fb16a16dadb2255f0e29fc0a8b")
  , (`Erdos1186Certified.sumRange.match_1,
     "3f430b57c3f60bc0a899a786e90dd7b3db259b1aebe9ab4edda4463264b1c923")
  , (`Erdos1186Certified.vdwSearch,
     "90770263886257aece10481a1a9b1760e1822427f62c95ddea639287d809d075")
  , (`Erdos1186Certified.vdwSearch._f,
     "025653d436a31581e4def667086c2cff66a229c227f457e9343c341f45019d15")
  , (`Erdos1186Certified.vdwSearch.match_1,
     "354596478c48016605fb02ae25155bb8bf382eee1008573fc30be81f0009077c")
  , (`Erdos1186Certified.vdwWitness34,
     "3838d821a6717a712cf724e0866bc7f318c08ee9b0de31fa9f18cef398359f04")
  , (`Erdos1186Certified.winCount,
     "eb0ad0a80318045df7c2ba2b85f93413e542f227312829cc337ab23770406745")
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
      if propextOnlyTargets.contains dName && axs.toList != [`propext] then
        throw <| IO.userError s!"REJECTED: expected [propext] axiom set on {dName}, got {axs.toList}"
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
