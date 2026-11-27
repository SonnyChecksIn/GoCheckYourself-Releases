/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and B3+ pinning verifier (`trustLevel := 0`).

  Enforces:
  1. FIPS 180-4 SHA-256 self-test at startup (`sha256("abc")`).
  2. Imports `<ModuleName>` with `trustLevel := 0`; rejects any `isUnsafe`, custom `.axiomInfo`,
     or `.opaqueInfo` declaration across the entire module.
  3. Replays ALL 799 constants through the Lean 4.34.1 kernel via
     `Kernel.Environment.replay` from a clean `trustLevel := 0` import of dependencies.
  4. Walks every local declaration in `<ModuleName>` and enforces constructive-only axioms
     (`propext`, `Quot.sound`) with ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
     and ZERO `Lean.trustCompiler` across ALL 799 local declarations.
  5. Enforces EXACT (`==`) per-target axiom sets on all 6 headline targets
     (2 strictly `[]`, 1 strictly `[propext]`, 3 strictly `[Quot.sound, propext]`).
  6. B3+ anti-counterfeit pinning: verifies canonical `(levelParams, Expr)` SHA-256 digests of all
     6 target theorem types (`.thmInfo` only) AND canonical `(levelParams, type, value/ctors)`
     SHA-256 digests of all 112 transitive local helper definitions, inductives, constructors,
     and recursors referenced in target types (so mutating `monDim`, `fallFact`, `powNat`, `annEvenDim`,
     etc. is immediately caught).

  Usage:
    lean --run CheckReplay.lean [--emit-canonical] <ModuleName> <TargetDecl1> [TargetDecl2 ...]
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

def pinnedTargetExactAxioms : List (Name × List Name) :=
  [ (`ENSCount3.theorem1_all_arity_step_r_mixed_degree_and_decay_nogo, [`Quot.sound, `propext])
  , (`ENSCount3.theorem2_matching_complex_koszul_and_triangle_euler_law, [`Quot.sound, `propext])
  , (`ENSCount3.theorem3_symplectic_nonfactorable_annihilators_ai_and_composite_additivity, [`Quot.sound, `propext])
  , (`ENSCount3.theorem4_constructive_reed_muller_seam1b_and_recursion, [`propext])
  , (`ENSCount3.theorem4_zero_axiom_seam1b_arithmetic_and_recursion, [])
  , (`ENSCount3.theorem4_zero_axiom_finite_witness_ledger, [])
  ]

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`ENSCount3.theorem1_all_arity_step_r_mixed_degree_and_decay_nogo,
     "d7fff9ba852aa32be0d04473070585251ad7dedef9f98c29717d837ff20869a3")
  , (`ENSCount3.theorem2_matching_complex_koszul_and_triangle_euler_law,
     "1e6f114049229666525de66614e6960edbb07a47e2f46bc9bcdeef21ae0dcdde")
  , (`ENSCount3.theorem3_symplectic_nonfactorable_annihilators_ai_and_composite_additivity,
     "6c8699065611ad7a5f3474c8be42e9be976bd66d5b400f1c4a1db817f670579c")
  , (`ENSCount3.theorem4_constructive_reed_muller_seam1b_and_recursion,
     "c6f43219d95a8a56436ea8da7292cfce535d5c0e1a97d37be66b114ec7ef69ba")
  , (`ENSCount3.theorem4_zero_axiom_seam1b_arithmetic_and_recursion,
     "8fcc96902321fb42ac722aa4b5cde3b7092eb43abdb1057e762566d2d33c3da1")
  , (`ENSCount3.theorem4_zero_axiom_finite_witness_ledger,
     "9c3e947bfa344d90524025665c6db41daf186f791cd65628cff7fffcb3654985")
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`ENSCount3.BoolPoly,
     "43405833fe9c44b53234b499763870efc62348841c69b7691a3cb4d61b3516bf")
  , (`ENSCount3.BoolPoly.below,
     "200fb0af4dbb1525792748fdd1d9077419d8a0c53e6933781d770890aa4e7ae7")
  , (`ENSCount3.BoolPoly.brecOn,
     "2d6135f936933be29ad41b0eaa9c7ee667af1ba902d75dc5ba07858978d9edaf")
  , (`ENSCount3.BoolPoly.brecOn.go,
     "0f4885656c442f6de4b0b1b4ec7335a42df485efa3a21e3bf457904db4a51ef7")
  , (`ENSCount3.BoolPoly.casesOn,
     "2670355429c17b098ddcf27f8c823298a5359ce62fce647ad3485bc51abb12bf")
  , (`ENSCount3.BoolPoly.const,
     "30056c455ba50e368d6d4320dc94110d089c7348e9ae778742670e24041ebad6")
  , (`ENSCount3.BoolPoly.rec,
     "c4226e20ffa2cb5f790bb644186cec49d9bb2f53376126a0af4f4070be91b036")
  , (`ENSCount3.BoolPoly.split,
     "e237718f1ca061ea3c46d7a0ceef890a526f58e35e30865d8594a183772fab52")
  , (`ENSCount3.GenPoly,
     "55a8b3c570953d43349a015382bb3043e3cd8216d89688b16b4e640caa0f22dd")
  , (`ENSCount3.GenPoly.base,
     "e485a02d5d2f2c5ab48e309bedea8b11e5c13ad723700d7c178f7315e8b0bc3a")
  , (`ENSCount3.GenPoly.below,
     "6db733d0911c56980c29cab940f1f44a9506335a4d5e16848bc0420a99ccf801")
  , (`ENSCount3.GenPoly.brecOn,
     "ffc1ffc4ad719207048de65a5ebbff829dbf6c3db72e07ab69d72da3d91f2f03")
  , (`ENSCount3.GenPoly.brecOn.go,
     "9ea7f65883149b91454bc07b20bba4e955efdb06575579416c223f322bd12073")
  , (`ENSCount3.GenPoly.casesOn,
     "ae72cfd0a2abda66bbfffa9efc1b92655f57accbe3ac9de7f94fecb5a9c0c1aa")
  , (`ENSCount3.GenPoly.rec,
     "6de7c4c5b55ca96064a62941549b5e1b29bf17f3c7f1b3101a4064aa8198f7fd")
  , (`ENSCount3.GenPoly.split,
     "3474de0699aeadbb7a88bab62262168b5f296f2a4f0ca7e3b0f0b7adf42060ee")
  , (`ENSCount3.HasF2Dim,
     "f49864d8f1bb634cf5b0a0b46a565794036e515bd68e2fbe32c04f3aaf43a075")
  , (`ENSCount3.VecBool,
     "fb6a270ba3e789716d0e5e5eca3f890e64b96b249ff20de4b57549b6d9afe1cf")
  , (`ENSCount3.VecBool.below,
     "1c30f72ccf08eb3dbc973777238ecf9af9a823e205e0ada4e637fd63d8e9d4aa")
  , (`ENSCount3.VecBool.brecOn,
     "b5e5fa8ffe22abfe8d8b6fba81351d435840b44a966fd55da2410728bec4e8d2")
  , (`ENSCount3.VecBool.brecOn.go,
     "0d6673cea18b629db6de5be774ec35fc718c7ed238785d135417a833b9a84023")
  , (`ENSCount3.VecBool.casesOn,
     "93023ce63aac86f4c9214f3d4f7a8c4714be626c0c2cf7a88b34204bc4d89233")
  , (`ENSCount3.VecBool.cons,
     "208c2767d665525e69b269a2eea8300b9aaf367ecd953daf333e3744139773a5")
  , (`ENSCount3.VecBool.nil,
     "c043bc5258493269e020787f2adedbc45c7e6398f0a6fe0507dde68707542bd3")
  , (`ENSCount3.VecBool.rec,
     "9c9130e480b687107de7b4e93971f9a323d5d1e28f744b69f8cbc1d8c8b2de24")
  , (`ENSCount3.addPoly,
     "92db30d0cd16119f6a9ba32dd29a81ecb5f7b76ffaa9e109d2e0d8d541b9f8f1")
  , (`ENSCount3.addPoly._f,
     "6f237c0d6e88c49a787774dd33b49a5f08f54ecba5f844ad14ab6bca37ba784a")
  , (`ENSCount3.addPoly.match_1,
     "518a3d6e1cdbc24c1133a4cd48227485bdd24f60e4870c37ce5d9824ac00c152")
  , (`ENSCount3.altBinomSum,
     "13786e442d5f09cde80af6aed1d0c4104b366790523554926d5bbc3250ae9386")
  , (`ENSCount3.altBinomSum._f,
     "35a40a527f197c7e3ee84526788aa74dbe044334150090ab365caaf06d6f8be7")
  , (`ENSCount3.altSign,
     "58c32863181b010749606eb80b69b3abbd0b7e3ebe27225ddf7f523b7b16efa1")
  , (`ENSCount3.altSign._f,
     "63d38606410d208a75383fcda20e84b84d7ca507b41686482991687be8f3528a")
  , (`ENSCount3.andEdgeList,
     "973ec3e0d5f52ac71b502b2ae1ed4d23c19d1c78ef80eaaf026d01d6cb47c6d3")
  , (`ENSCount3.andEdgeList._f,
     "fc6b1eeb81c4fd9bf23cae249239803d5779ec6e8a2e770d3d2af4bb6766ef86")
  , (`ENSCount3.andEdgeList.match_1,
     "bbeabc559389bfbab95f22cd380e6fbd9c96b76fab0ad4b99fc071134c3f3dfa")
  , (`ENSCount3.annEvenDim,
     "fa18dfd7741ef312fac21f9a0db640878117d20b140993ebe4c0464ca48559b7")
  , (`ENSCount3.annEvenDim._f,
     "183f9dfd9434a4ecb484533f2540020b83aaf949f3a74c45e4782fa88878e2f7")
  , (`ENSCount3.annEvenDim.match_1,
     "fed848c1c1198551576fcef9219eb3e78bce3b5e380637a3cfe5403ab758ce5f")
  , (`ENSCount3.annOddDim,
     "36bd02e79c354580a3cdfdb9c6690a6f5795b49e63b90008447a6861de459683")
  , (`ENSCount3.annOddDim._f,
     "9c2f785bc928dd2dcfeeccab956c274666afb5cf111e953b8d1732551fd81226")
  , (`ENSCount3.arf1Poly,
     "a9608e89405c77c6c1dbcfba2088d5e8f65d7e696f7074b43e4f0163b0630903")
  , (`ENSCount3.choose,
     "66cf6162c43e2c6fd4674d5bfbfe47667690ab1b270812f099934f2fd93a03b2")
  , (`ENSCount3.choose._f,
     "9332e3a44d742a97c4c39f379ca9459237e09efb84a664d73db90248e2a303e2")
  , (`ENSCount3.choose.match_1,
     "479dce209abb69257d42a6e85f59322f0833aeff9fe402e55c342fa390aa54a1")
  , (`ENSCount3.dummyLift,
     "cc02933456d2fb1fa7188711f3a56abca2201b26bd004cc3d10816a8c709fcf5")
  , (`ENSCount3.dummyLift._f,
     "c400036c81be65c3ef19f6e260d1ef3ef527d33d2cbf56b5b231726a58b40f43")
  , (`ENSCount3.evalBoolPoly,
     "cb1ef4c8b15fc265bb63f09b7b4a9beabdccfa5aaefbf6e09f2add3f0f9c4a2f")
  , (`ENSCount3.evalBoolPoly._f,
     "6ef13d8277e606839a1da3575e831f3bf3f139643bfa36be6c75a2027f4e02fa")
  , (`ENSCount3.evalBoolPoly.match_1,
     "356c5f6787a0f3ae677f40c0819d34236f649f61acec33903576aa0665ecdf1f")
  , (`ENSCount3.fallFact,
     "08952ddf4e5e60b13f5a1cfdc6c7a970ce33b5c38c51a2a575f9d897cdc3201e")
  , (`ENSCount3.fallFact._f,
     "a895cb4afeec501098a72bde67180d4997cb2f12721e7d69996a3d01d7772582")
  , (`ENSCount3.finiteWitnessLedger,
     "1af835104fc58a70378269f6783bb1de9136464b422f1e543255dcf2b7a87c01")
  , (`ENSCount3.flipLeadPair,
     "7654b4b59fc42fc5c49519749da4e90df5614c079943aee21327c00a84eeca9d")
  , (`ENSCount3.flipLeadPair.match_1,
     "d6933d22badcda171468efeb1e1b88dd1e7ebd7a654d83325188b51555d7b836")
  , (`ENSCount3.genIsZero,
     "70f03a0be395d5e91d231e292c47b8071d67bcb98713fa3285e2163ca9b4141f")
  , (`ENSCount3.genIsZero._f,
     "ed83a60210e7407b21f399da58a915fa2814b85cb2aa7581f00f6be88532c18f")
  , (`ENSCount3.genIsZero.match_1,
     "b1f5d2c2f208a56aab1e557f2fedba1a15cd866e994c5da380c07169a3c818a4")
  , (`ENSCount3.genTotalDeg,
     "000cf5891edf3377b42d1615c02ebb5d7083d6599708884cdfe293635d9742bb")
  , (`ENSCount3.genTotalDeg._f,
     "fc8b2ee3188fc49f716dc2978a8f1a56e84844d5232fff9842220942a28535f0")
  , (`ENSCount3.isZero,
     "d4fbf4c4708356d0b2efb9d48750d9f6e0e9c7996f02d43ceb306510eb124320")
  , (`ENSCount3.isZero._f,
     "e74cb126362da68c933621e2c44eeb9826a11172bdddf31cadf56bcaeeb535a0")
  , (`ENSCount3.isZero.match_1,
     "1d152efeb192ca7d76a097c4be1c3bd081d4ac095e57805f81aedb7732d5bb81")
  , (`ENSCount3.liftDummy,
     "493190a45068f071cef5a2d516e751b1ef2d76cfbcf06583e8c4285ccb28ef3a")
  , (`ENSCount3.liftDummy._f,
     "a0ccd2bf3afa87da4338a7956462a96282200a44f1cc395eea593f140c05ea10")
  , (`ENSCount3.liftDummy.match_1,
     "a56cf1d99cacd3ebfaf3cc88c2d06c04103a0ec81e75d329d1c0772e28eac551")
  , (`ENSCount3.maxNat,
     "6248940475e7dce17521d7d0c3fae895373c703bfa1a7e6267d997cf2a5e828a")
  , (`ENSCount3.maxNat._f,
     "d37b0945563f8990406050299a8a19f918ff55fc179ee39c97e42e78cb5625b4")
  , (`ENSCount3.maxNat.match_1,
     "b576989ce7ee73b349dd3e2d41073f8bebb58e757b26085c485c00280f319296")
  , (`ENSCount3.minWeightWitnessPoly,
     "9f29a81a44d3ea13224b639dc3f43a7b7c5d3f0e0fcf472f4bf9d7aec316e657")
  , (`ENSCount3.minWeightWitnessPoly._f,
     "28a1fc4615bddef5de2d5cc792ed957a6a7d20098551179024f41f65c128c5af")
  , (`ENSCount3.monDim,
     "5fddad09c2405df2adf3414c412de29ff9b23022740eacafe583b0a171e613b5")
  , (`ENSCount3.monDim._f,
     "d58708b2f2f068778d1e6bc4a07c85c196e61764057f5f2eb05902aa5a344dfe")
  , (`ENSCount3.monDim.match_1,
     "165f05b032c6e65e74f9675d12325dfe7e9cfb8c4350156935a30f2ae459cc94")
  , (`ENSCount3.mulPoly,
     "cfdbacb7dd460eedcc2abce950d489c7521d72b322a52f2803ff163fd2856327")
  , (`ENSCount3.mulPoly._f,
     "53910bcec3a198ae1a46e19f347781dc08793a6ce9b49d7600fd46a9c0f56f9c")
  , (`ENSCount3.oddSympPoly,
     "0f2eec45f646518f8f92264614a9b90791e2f0cc663ca88fc313aed4facc9a84")
  , (`ENSCount3.onePoly,
     "b4d8f8ab4dfb717ef7f55b8716325a7ca668257a4052d747c9382b91b5463a22")
  , (`ENSCount3.onePoly._f,
     "505e07460cccaac0119e73663059ca8dc734b34ae62c1e4015d0ec2d5bfc6ecb")
  , (`ENSCount3.polyDeg,
     "ebc424878bc5a2f8896e66e6ff8b190082086fed7827003006d6156b4855d29b")
  , (`ENSCount3.polyDeg._f,
     "f6760c5f2a73f7c4000b648263ccae28b76c272dbf673f7deae211f14abe6762")
  , (`ENSCount3.polyWt,
     "cff40e333b2beabc61b6b079c4315ff7676239670599b654a2986dca759dd473")
  , (`ENSCount3.polyWt._f,
     "f04ddd4d11914bc5c7b698754a00c25af646a58bd073d56fd2a225b0309108e9")
  , (`ENSCount3.polyWt.match_1,
     "383ce21d46cd2d9da0fd4ae959196b3259b8c652bed4e5d60fa6274d50fc9f8b")
  , (`ENSCount3.pow2,
     "03b22f7421240110875bfb98ab946ae754c6ed74e835c7c13b8cb882c4b1944a")
  , (`ENSCount3.pow2._f,
     "1794896c8c73889dc0856570a5b7d92435cfb4e3e2715254f8845578deecb32c")
  , (`ENSCount3.pow2.match_1,
     "436f81191c02c7f032d2935809de2c7b37cb0ce30aea9c7f128352c41d63a018")
  , (`ENSCount3.powNat,
     "4d6b14e1c03c7621ea192c70531439765496f16b33b3dfe018a9f9440368fe58")
  , (`ENSCount3.powNat._f,
     "4dabec75d4aa6848e5582456b05cc713d10e628a2f5f202419f67efa8a9a7765")
  , (`ENSCount3.slice1,
     "74abae43ad2a6ac57e649125cd65a45a6d7cd90aeaac23abd6143971a744ffa9")
  , (`ENSCount3.slice1._f,
     "52dd18186d489c5011d029bd9ea1777f3a6822bc6b5e751ba3a6fce287ffff84")
  , (`ENSCount3.slice1.match_1,
     "306429e7021b65c6e3e38b2d492b3fe1e5e433d494aaa04c9c6ce632bc034599")
  , (`ENSCount3.slice2,
     "a743b9ae7b1b6ecd1fd49a4f20bda06c8f4809f96e8735223cdd6c4dbef7af96")
  , (`ENSCount3.slice2._f,
     "c48fb3673320e408d419ddef1d1b1937d4dedadad8184e9a03e2d687ff18c61c")
  , (`ENSCount3.starSumEval,
     "d96c39d888b997c4ae6b1b4a76250f5ed271137289ddc7fd061e60e0974e07a3")
  , (`ENSCount3.sumStrataCodim,
     "65b3f7f805d34dee49b3ada1226f8c3ff06804125d215eeab7dd01930ebf0b26")
  , (`ENSCount3.sumStrataCodim._f,
     "ffa09a77f2583291feeb1c3b82ba4f0086ce0b8322c8c154261c76c15f4bd0b0")
  , (`ENSCount3.sumStrataCodim.match_1,
     "0a8ef240baefedf56387ae6c3aeffef99d9b48969b64ad352a073bae2aebc89d")
  , (`ENSCount3.sumStrataWeights,
     "c316d85fef389ddaa371463db7677aab7f674886180edccad126d9c0843e8d9b")
  , (`ENSCount3.sumStrataWeights._f,
     "f0c44b85dbbb4104f86c780d0a516bebdf296d6038ec1ca3cb21bc8ea845b7cc")
  , (`ENSCount3.sympPoly,
     "b41e791ac8725d96870de9fcd72cf4c8a7a282e42b0289f9fc7db99fd1f5b146")
  , (`ENSCount3.sympPoly._f,
     "99d9aaf106aefabb8db9e4874dfed036b4584c0087eaea05b97e84812ab2dcb6")
  , (`ENSCount3.twoT,
     "6fabc2f5a33d25546489d5d464ff6fc0e2800a79703530294f59e94e5eeaf96b")
  , (`ENSCount3.twoT._f,
     "e7dd6fc9a2a75a5a67c70106ab84b2d70e6baccb5d94e246e5d88abcaeb716f9")
  , (`ENSCount3.vecAdd,
     "a2632a8949680e617d1f0a1287038623c635237df99d08cde53e97cbcb20a9c3")
  , (`ENSCount3.vecAdd._f,
     "5f2fede3d55078a26a667ce93c860903b8fcd2001d860a2cf1d7ce2554b095bf")
  , (`ENSCount3.vecAdd.match_1,
     "697975780c5fc5d2ac27fcb7fb0bdc5bfee4ab0c262b639f715855d770714aee")
  , (`ENSCount3.vertexAxiomEval,
     "d87310ceb0d8f85ba35e3756af959b90edc1d75ad3ffdbcac55cdbc373374cf3")
  , (`ENSCount3.xorBoolList,
     "274705d195f14ef94d4d240656304472e38aaa7bc5a120da61de218240670568")
  , (`ENSCount3.xorBoolList._f,
     "7414af6d0ee846dd1b5493a847f4ea8e257b63de235db7473cf67fc82c56b74c")
  , (`ENSCount3.xorBoolList.match_1,
     "35346980abbe4c066b21a5f26dbf9fcb5394a78c1ac069d9ddb7d9fdd4297f86")
  , (`ENSCount3.zeroPoly,
     "cc66a18965bd15457b6c924a8cf2c1b78024571fa1303c509fefaa9a42174f75")
  , (`ENSCount3.zeroPoly._f,
     "3ec68d9b8f1582797e6f76a4d9d6616abddfc3fc1894dda6599b96d0f19d4001")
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
  -- FIPS 180-4 SHA-256 self-check before any verification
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

    -- Enforce constructive-only axioms (0 Classical.choice, 0 sorryAx, 0 custom) across ALL local declarations
    let mut allLocalClassicalChoice : Nat := 0
    for cName in modData.constNames do
      let cAxs := collectKernelAxioms replayedKEnv cName
      for ax in cAxs do
        if ax == `Classical.choice then
          allLocalClassicalChoice := allLocalClassicalChoice + 1
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in local declaration {cName}"

    let mut targetPinMap : Std.HashMap Name String := {}
    for (n, h) in pinnedTargetTypeHashes do
      targetPinMap := targetPinMap.insert n h
    let mut targetAxMap : Std.HashMap Name (List Name) := {}
    for (n, axl) in pinnedTargetExactAxioms do
      targetAxMap := targetAxMap.insert n axl
    let mut helperPinMap : Std.HashMap Name String := {}
    for (n, h) in pinnedHelperDefHashes do
      helperPinMap := helperPinMap.insert n h

    let mut typeRootDeps : List Name := []
    for dStr in declStrs do
      let dName := dStr.toName
      let some expectedHash := targetPinMap.get? dName
        | throw <| IO.userError s!"REJECTED: unpinned target declaration {dName}"
      let some expectedAxList := targetAxMap.get? dName
        | throw <| IO.userError s!"REJECTED: missing exact axiom pin for {dName}"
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

      let axsSorted := (collectKernelAxioms replayedKEnv dName).toList.mergeSort (fun a b => toString a < toString b)
      let expSorted := expectedAxList.mergeSort (fun a b => toString a < toString b)
      if axsSorted != expSorted then
        throw <| IO.userError
          s!"REJECTED: exact axiom set mismatch on {dName} (got {axsSorted}, expected {expSorted})"
      let axStrList := axsSorted.map toString
      IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axStrList}] type_sha256={actualHash}"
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

    IO.println s!"KERNEL_REPLAY_OK module={modName} constants={constCount} targets={declStrs.length} pinnedTypes={declStrs.length} pinnedHelpers={helperDeps.length} allLocalClassicalChoice={allLocalClassicalChoice} trustLevel=0"
