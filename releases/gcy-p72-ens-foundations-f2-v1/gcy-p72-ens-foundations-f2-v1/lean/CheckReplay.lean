/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and type-pinning verifier (`trustLevel := 0`).
  Enforces:
  - No custom axioms, no opaque constants, no unsafe constants.
  - Zero `Classical.choice` (`allowedAxioms := [`propext, `Quot.sound]`).
  - Full kernel replay via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Strict theorem-statement type pinning: every target declaration must be a kernel `.thmInfo`
    whose canonical structural `(levelParams, Expr)` serialization matches its pinned FIPS 180-4
    SHA-256 digest, AND every local helper definition/structure/constructor/projection occurring
    transitively in those theorem types must match its pinned canonical SHA-256 digest.

  Usage:
    lean --run CheckReplay.lean [--emit-canonical] <ModuleName> <TargetDecl1> ...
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

def emptyAxiomTargets : List Name := []

def propextOnlyTargets : List Name := []

def quotOnlyTargets : List Name := [
  `EnsFoundationsF2Certified.table_designs_sections_stifling_and_retraction
]

def pinnedTargetTypeHashes : List (Name × String) := [
  (`EnsFoundationsF2Certified.boolean_ring_and_row_calculus_foundations, "d63b883f33b2c6125331b8410d907c65c64b0e44bbb2683612f14dc516edb922"),
  (`EnsFoundationsF2Certified.theorem_a_degree_five_floor, "5384d8b92ae8288292dc818926ce1499a313fe81f5393c0acdf2a135c58894b0"),
  (`EnsFoundationsF2Certified.theorem_c2_two_bit_preservation, "dfceb2f22e6da935f018def71d0ef5474acf99a4f1d7fb7c2b0172761033436d"),
  (`EnsFoundationsF2Certified.theorem_p_product_survival_and_cor_p2_inert, "51da5748e003cfb64e572a7f401d11ee1583bf9d8c53e8c79d1d545d309baa07"),
  (`EnsFoundationsF2Certified.theorem_i_column_theorem_all_degrees, "c7037fe465559c545b3825ff4b5a6c6fad748b891b6a061a981cb9e38677bd89"),
  (`EnsFoundationsF2Certified.theorem_g_completion_floor_and_mixed_substitution, "7c9a364b044e4a1fd5176ba6d97c26eaf28c04bcf247acf6c4f4c5ad2ca469fa"),
  (`EnsFoundationsF2Certified.php_restriction_monotonicity_gateway_and_parity_obstruction, "81d1f78fb43c9176c967982026e6533fa25f33bb8491a9d3b7b07ca3956fc8f2"),
  (`EnsFoundationsF2Certified.table_designs_sections_stifling_and_retraction, "4281e1f1e59da70ba93af044fc4f2da66104a6d2440824b77cb0cba1993db479"),
  (`EnsFoundationsF2Certified.pair_survival_exact_counting_bounds, "85832d142cd04bf80a3fffd9d06e9ba101e86478bac01ba56f3f01d3cea60684"),
  (`EnsFoundationsF2Certified.small_column_theorem_product_survival_witness, "a201b4b5a9265651a5f3e208890a2dbb97dafa36bfbb061f7b0b4f7c281bd2bc"),
  (`EnsFoundationsF2Certified.horn_pyramid_h4_degree_five_drop_and_refusals, "173c024bb9d66ff6cd0393b48f6f04a8ea37eb1b91586c457a73f01e483ddfe4"),
  (`EnsFoundationsF2Certified.horn_pyramid_h5_completion_floor_certificate, "87fdcbf809bc5c1305893e2c6f3b07787bf0523353c7735fd47c0dc056b10ae0")
]

def pinnedHelperDefHashes : List (String × String) := [
  ("EnsFoundationsF2Certified.BPoly", "1a1ba7a5f4ad2e6c028c899fffb27ebbf7aade04a0d715cee622c26411a7e7bc"),
  ("EnsFoundationsF2Certified.BPoly.DegLE", "5ac3a4dbb0aff9809a06cbbeaf284fbc22f921733cffd4beb060a41ce72dd729"),
  ("EnsFoundationsF2Certified.BPoly.VarsIn", "c6a16551183c0a42b6598b404f95ef27ff69a88cdab4bdff7f3caf5e0531368c"),
  ("EnsFoundationsF2Certified.BPoly.X", "50b6b20b27d957ab538d7ec1812ad1a5aec542d00fbaf8631193b58c8ab6ea67"),
  ("EnsFoundationsF2Certified.BPoly.X._proof_1", "1aec5bd88e775af4e68838ec18ac8a89f8e4c0f416b7b37f4977621dc07555c1"),
  ("EnsFoundationsF2Certified.BPoly.Xv", "bcc575cb6a441e57815cffd80020f6964d7edebab1e941348fb3afcd169b0469"),
  ("EnsFoundationsF2Certified.BPoly.add", "70eb80f9b63a991ace1a208ef9257506721fd91c407b37d3ed59269ca053f943"),
  ("EnsFoundationsF2Certified.BPoly.add._proof_1", "92b2bbfe2edc797efda3e8b1315fb6afa9d808cffa147c4e2b315edb667bec36"),
  ("EnsFoundationsF2Certified.BPoly.deg", "549ebe2f4407de9a66a8f908ddc4e2d6a1dc3302e7f18241db2c5af9990cdd46"),
  ("EnsFoundationsF2Certified.BPoly.evalAt", "186aed0f9b7e42016c36c2a932258cd962415db33712f7e4408ca2783c78e9cf"),
  ("EnsFoundationsF2Certified.BPoly.evalMonoAt", "e90983f7a6f7aa577aa9547baf89426b5180a5b1dddb5a459d989cdf120af745"),
  ("EnsFoundationsF2Certified.BPoly.evalMonoAtAux", "5bd03d12ceec367bf3baa44161bcaa0fa30de24f08856e4aa0f0b709839d48aa"),
  ("EnsFoundationsF2Certified.BPoly.evalMonoAtAux._unary", "2c183855c470fc15e7fb682746dcde415342eac37be41342a1001ae6342420e5"),
  ("EnsFoundationsF2Certified.BPoly.evalMonoAtAux._unary._proof_1", "7affaac5660ba78c9980d6ad7c0fa62b3ad8ccb9ac9c511c8501baaf6ed33170"),
  ("EnsFoundationsF2Certified.BPoly.linMap", "e6303616d78d1d0ba50d768358d7bb69a1b7a9a237d452840a09fe3c9cff803d"),
  ("EnsFoundationsF2Certified.BPoly.mk", "8c697563643c7069a45cd7d8c0581d296157db7eed86c251597032c828f1ba4b"),
  ("EnsFoundationsF2Certified.BPoly.mul", "671c7887a47936f74f4362cd59d7a00428325a4292f6e36cd208e650ef994e0e"),
  ("EnsFoundationsF2Certified.BPoly.mulMono", "65b15dca05ac7e32a746b69fb542c4a09943089fb8b7a4f3bf3f87db538cf15b"),
  ("EnsFoundationsF2Certified.BPoly.ofList", "f5015b12b9377f5c2f5c8a8659d41c35815b0ddcfeecd199ec117f7c57870b80"),
  ("EnsFoundationsF2Certified.BPoly.one", "1852c9b3216f32e0faf32d582e428ecd70c667790031751b388bb7b512963d52"),
  ("EnsFoundationsF2Certified.BPoly.prodList", "60611eaf7b3e668a9a5b981cfac57d79df62c9bad076c722bbe704aedcb32a3a"),
  ("EnsFoundationsF2Certified.BPoly.prodList._f", "4cf8c5ec669a711a66addf895eeb2b35560970e2f430a40f92f436eaa06c5bf7"),
  ("EnsFoundationsF2Certified.BPoly.selSubst", "7f20e9a96272d0202bbbe737019743f819bdcf24ae87b0c805c7f2dbd48ddb84"),
  ("EnsFoundationsF2Certified.BPoly.sorted", "d41b0d3abc083b525e8ab3de475ee905ccdb2abe415268a2eebe45473064154f"),
  ("EnsFoundationsF2Certified.BPoly.subst", "10fb7fb74c3d925311889e97204776685e7257455a4ba98400304b7739c23c6c"),
  ("EnsFoundationsF2Certified.BPoly.substMono", "9b4e418ae596b58e675180dd5cd431db52ebab53f56dc7cc8da84835ccc081e4"),
  ("EnsFoundationsF2Certified.BPoly.substMonoAux", "46e1fcc86572376d7363b351551e81e501c7a2525ab9e082b93e35c2825a8d1b"),
  ("EnsFoundationsF2Certified.BPoly.substMonoAux._unary", "dc2b25b337f20f46f057602e8ae32dac34ea19c458906bd989337f31e63fcde9"),
  ("EnsFoundationsF2Certified.BPoly.substMonoAux._unary._proof_1", "e993abf178fab0378de788858b24373a006b496df13264a2e898b72bd3f3bba1"),
  ("EnsFoundationsF2Certified.BPoly.sumList", "71cbcead9de937aea4e04529a0f3326db2b6ed64e5375f32dc5efa7a87175420"),
  ("EnsFoundationsF2Certified.BPoly.sumList._f", "abe6fe55229d064d93c731ec6ad0647069b623afd2c0fb4aa3249a585d4588e2"),
  ("EnsFoundationsF2Certified.BPoly.sumList.match_1", "d50c570977a7e4fdca56eea4ee58d2247c085bc1db3b51297de1a96487ce8cea"),
  ("EnsFoundationsF2Certified.BPoly.terms", "c1cdb78cb8e7a065584494bc2ba5eafaf9625a3cdbb9b75407cb01692dbc71a3"),
  ("EnsFoundationsF2Certified.BPoly.zero", "4099281c5d02c109b678d8e34ef738b6d21957e758b3c49d46150367b3d9d914"),
  ("EnsFoundationsF2Certified.BPoly.zero._proof_1", "eabcd206e35a1e75305f56a907b51f67e1fdc20f8905d25177fdfcce8c3c05c2"),
  ("EnsFoundationsF2Certified.BaseCompletion", "de8fc840d334ff45b6e21f49c6ea22888f2feac0d6bd226c2318b77e69ebffcd"),
  ("EnsFoundationsF2Certified.BaseCompletion.mk", "e50a751414c432fc8cb209e566b39d58b1e089b17f537995bfb21d1d9b99688a"),
  ("EnsFoundationsF2Certified.Block", "eea225f14593c0af503d27e77cd8716c33fd48eafdb86d52ec4e46bcebe81aa2"),
  ("EnsFoundationsF2Certified.Block.WF", "c10d51faf8c4c0d994e05f8ea50a75fb9b62ba1ebd1306521282d4e0f79da758"),
  ("EnsFoundationsF2Certified.Block.WF.mk", "adb4b0f9a16eb529e6ed25d2745df2e07f6fe97028de821a3b6f8dbb4c749723"),
  ("EnsFoundationsF2Certified.Block.argDeg", "240f5b2ce3908e2732561f103baebbedcfaf99adb3beb69b798989a9228e6412"),
  ("EnsFoundationsF2Certified.Block.args", "6e7b43b019a5a24f453247022f2e5852da73031bc244c0d7acfcad44b2c2b179"),
  ("EnsFoundationsF2Certified.Block.companions", "b3a9d9de369ef88e6a908bdc0e86b6f22edb8f50b822ea2c49f328a56370e1b3"),
  ("EnsFoundationsF2Certified.Block.factor", "5940fa770b9126017cba88908424374c5438431f281310902f17e5f828bb390e"),
  ("EnsFoundationsF2Certified.Block.h", "4cfeec7c027bf1a4cb278df12fe5f39df9cf3bd44ac32d546cbd9e819b5247d6"),
  ("EnsFoundationsF2Certified.Block.mk", "fb956d7fd2cce2c285731827a478ddb65965c509a5cf81468eea8faead268d42"),
  ("EnsFoundationsF2Certified.Block.sel", "3a710a09a043a4ad249570f65d222ffcaa4eecc6beada96d50c53a632e863853"),
  ("EnsFoundationsF2Certified.Block.selSum", "25f149043853fe0e7ab09bbc99f737debdbcefe387cff8efc3ac8b4a01cc1c16"),
  ("EnsFoundationsF2Certified.Block.selectors", "15541cf98628c5188a81a46b6f7d72d088f4ef018c3a6f24c3c6d0181e990643"),
  ("EnsFoundationsF2Certified.C", "892c06ec50cb9e445999f6002c8a126c4ac34183b6b8675eccdf93c18ac146d3"),
  ("EnsFoundationsF2Certified.Gen", "9516b8ba17a33687e881eb8c5d9b46fd0841e9288a0738b01f5d5eb7343e06a8"),
  ("EnsFoundationsF2Certified.Gen.charge", "41d7391a414b6c95af29d2b5017a4d973cc35112d1b1ffeae5ab263fe782c7a7"),
  ("EnsFoundationsF2Certified.Gen.mk", "ed4564e60cb2ef8db59910df5aaf43eb2df298fea5ca8c011ad5a8538ad3f49f"),
  ("EnsFoundationsF2Certified.Gen.poly", "f714106b321353347dcfc8dc7384cb52385db04683b9b03abdb7992a3faedfb2"),
  ("EnsFoundationsF2Certified.HasExtRefutation", "d2a37be991345405b05f5b610b2896ddd062843287220559ed1acaafaa2121eb"),
  ("EnsFoundationsF2Certified.IsBaseDesign", "551cbb964f0f5f5cbd360ee9626bd6f632e1b9cee06ca448ccaa88fde64dd7ed"),
  ("EnsFoundationsF2Certified.IsCompletion", "75150527063fab9c838e27cd3246479f712116a4720e664c1447e4bdc96cba4a"),
  ("EnsFoundationsF2Certified.IsCompletion.mk", "29406ffa89db2a7cfd3be73150732fdb087e9500d872695feab831a55167523b"),
  ("EnsFoundationsF2Certified.IsDesign", "cc480ca14f736a66bc100c853e4b885c5d542f1aabe6fe720e2bcbbaa0614fea"),
  ("EnsFoundationsF2Certified.IsHoleSymmetric", "583ac0ce617550708b6d6845b80e18f59a865fb9b7124606aff89510f4dbc5a4"),
  ("EnsFoundationsF2Certified.IsPseudoCompletion", "cec3e677b27a12e6fe597b567d545b8ef2e0e66de274111853ce5f76af0878ec"),
  ("EnsFoundationsF2Certified.IsPseudoCompletion.mk", "df5f0b4d9e2914961c738964a2c29de46144d311acde97e3ca094face7a13d35"),
  ("EnsFoundationsF2Certified.LevelPackage", "28c0a8a85413d58396a5dae5fa0bc3bbfb251758412874d5d821a3515ba0fafb"),
  ("EnsFoundationsF2Certified.LevelPackage.WF", "033f70e519b3067ab82a371073021d5bfbfbb92761d6af57f61a2b17a0a17ce0"),
  ("EnsFoundationsF2Certified.LevelPackage.levels", "a445cea10777722da39454ed4af2528eb6a56d7cb38cd7b35987af35f7dd4c07"),
  ("EnsFoundationsF2Certified.LevelPackage.mk", "03cbaa342f85c271dbf77a873513444bc25da370d968c2e9edcb3804105f2af8"),
  ("EnsFoundationsF2Certified.LevelPackage.toPackage", "5e100b2a3a8e343a1bd8a564a92beee52fd662d0a24baf0312bf4ef0218c073c"),
  ("EnsFoundationsF2Certified.Leveled", "8ca4dfa74c80f0f99dba180d81694b28e8c396c230fcf319f4b766a4529c45a3"),
  ("EnsFoundationsF2Certified.Leveled._f", "dd6d3a1334794187447d8a747a8e5b0dd3c2c26241e5a93a58ffdd0e7c89b998"),
  ("EnsFoundationsF2Certified.Leveled.match_1", "f2e50024595d61758ea69948b5de5d9871cc16d1a23bf81bf402cd75c5ac2c37"),
  ("EnsFoundationsF2Certified.LevelsOK", "5d73225600653dd04662056040177e1b73d83ff07e39fefabd768ce606dfccd6"),
  ("EnsFoundationsF2Certified.LevelsOK._f", "b917d5700a2541737470931f0aeb9eaa181230d91c0984cdb5dc94558ea95dd9"),
  ("EnsFoundationsF2Certified.LevelsOK.match_1", "263b9b117fbe59480aa4a352061cd7bec09a780ac23c3c944ce3a44d81c45b05"),
  ("EnsFoundationsF2Certified.LinFun", "3569ab508e02a36a7074f3e5b8b0f4df0f2f512fe7a9c92f29ff603f13c59e23"),
  ("EnsFoundationsF2Certified.LinFun.eval", "80fe58e36fc02825e77d413a3549873c650248f71368496b83831114f8dab807"),
  ("EnsFoundationsF2Certified.LinFun.f", "e9daff4ff96995145ad1a6dae4f94d328f613f8524e6e904565f20c1e4f6a5e0"),
  ("EnsFoundationsF2Certified.LinFun.mk", "014b55908387ea0396331709c584caf333c3d4a65182822fc5fc7fdfa96691c4"),
  ("EnsFoundationsF2Certified.MaskSet", "25ec327daf36ef1bc4eedbbca379786a3f69b06fd574bf3f7d5517d8ddbe26a5"),
  ("EnsFoundationsF2Certified.MaskSet.bits", "89ee0476307dcbf1683b8c038aad9b7c5b51c9045892b823c1a47d7a447b0b8b"),
  ("EnsFoundationsF2Certified.MaskSet.mem", "1b0f4c1feff84c13d597cba0a48d87cf78c1019e1e78752054a164d598b4cc63"),
  ("EnsFoundationsF2Certified.MaskSet.mk", "4c3467fc99b6dbdd3278c27ba29078053b9764db127a2b947f95151dcd2fec9f"),
  ("EnsFoundationsF2Certified.MaskSet.toLinFun", "2be7ccea014ea98492edf0608173a8e42f4be3379420b1b1001b4f59590c1ee3"),
  ("EnsFoundationsF2Certified.Package", "be77b5c529e7a49c6f34a58983b300f1829e71ccd26899d2e3bf44908de4f29e"),
  ("EnsFoundationsF2Certified.Package.AffineL1", "be2edd3b509e5303cbe8424ea396099bef62c63361ff4412a58645c2326cbb9e"),
  ("EnsFoundationsF2Certified.Package.GensIn", "9e28262ae7ae9ce28cb27054caa36b912f08edb6e32ce2eaa30ff00ba3269428"),
  ("EnsFoundationsF2Certified.Package.blocks", "a62f986649b6d0055bae4c1fa665818a27b44b89f6b60ed9f63788e84cd85214"),
  ("EnsFoundationsF2Certified.Package.empty", "4e41e404b23047e3fd831caa4e40bde9157b8e17931fd64a2bd7d7f91249c1b7"),
  ("EnsFoundationsF2Certified.Package.gens", "d92a2bd19a3bb2de80913333c38c885464b8549213267a3a1112b3b51510b55b"),
  ("EnsFoundationsF2Certified.Package.mk", "c09a73f4942304c9f9d1bea64b40d3d14085aa0150044164d750092f25bebd29"),
  ("EnsFoundationsF2Certified.Package.sel", "7dbbd832e0fb5e9cb5cf17db7f84ed5f9f77af33daee5554379e19f90fa3075b"),
  ("EnsFoundationsF2Certified.Package.union", "8d9624d38e9b284f32dc2916c4f8e364c83cfc7a4fec5c9e10b9d14213787382"),
  ("EnsFoundationsF2Certified.Package.unionList", "70a68fda6b98323945c6272d4c4e5da50968ac38473b3b7efd2fccf958c4ff51"),
  ("EnsFoundationsF2Certified.Package.unionList._f", "6e2620c2d0de03f7a492d2742ec38f88fe310d887128d491a1c189a460164885"),
  ("EnsFoundationsF2Certified.Package.unionList.match_1", "e3bf026fbe7ff9f3f090348f1d46b0d1afd15e7b9c0a0a32adc0bf4a35f850d8"),
  ("EnsFoundationsF2Certified.Passes", "b98a1c28ed280a8d3307b738013d1addaf0e60c1d65e1bbc876c1a737407dcc6"),
  ("EnsFoundationsF2Certified.Psi", "29dbfc9f326989735e7471a1a2474e68307082f0d0f093ce51e321b3f8565f2a"),
  ("EnsFoundationsF2Certified.R", "574fde12f206b09d17200c936485557ffb31fd44e47735df36763e035babc3a3"),
  ("EnsFoundationsF2Certified.RowSelBound", "3e33bd0c7d01614ec1ede98f208005c9b443ddcaf535a26573dcf0ac0e049d14"),
  ("EnsFoundationsF2Certified.TwoVarBlock", "a78fef3223a8aac20eecfdfda60817410475a9afff7146701199135a47171f19"),
  ("EnsFoundationsF2Certified.W", "536624599902fccb420cd47b9467b522babda14cb9c17eb1d38a6b55f1e0d800"),
  ("EnsFoundationsF2Certified.W.add", "0421a7dfceb44fea6e38a0b42ab8744f0f5840e70f8f05b8b471c857a23db8c1"),
  ("EnsFoundationsF2Certified.W.row", "1edcbcb23783b8fbc64c81986cc849623241e8aeb7431afeea38768610abe8b1"),
  ("EnsFoundationsF2Certified.W.zero", "b589e4d47723e18d45a1ea8929ff1efaab2977d510f50c48068ca591e896d629"),
  ("EnsFoundationsF2Certified.Wext", "e3a412889c698126ada4cb24ddd45c0761a7172c35dc957aba401717bafe7b31"),
  ("EnsFoundationsF2Certified.addTerms", "c264011b6be3d0f55ae0966d7d17aa017adb65f6e3c32f51fefba2f10ba01258"),
  ("EnsFoundationsF2Certified.addTerms._f", "1c2a76f37f1cd82e51a1eaa302ca8dab76062bce73b5fd2441adbbb32e414a0c"),
  ("EnsFoundationsF2Certified.addTerms.match_1", "0a8579b3eab2976ec8d8f1f46ad83ff83e87e1e47e1fdc93823c5dd245ce36c9"),
  ("EnsFoundationsF2Certified.addTerms_sorted", "7e827b9b1a892bd51d4b03c041689393232cc5858b1f275e91268c59a33a0d97"),
  ("EnsFoundationsF2Certified.aff2", "e886f19a9a63860150b94f6febdd6bf36920591b9724faf16db1edb08c61ab4a"),
  ("EnsFoundationsF2Certified.aff3", "f230357b247c1807fac47b511ff83bd279724c732018ddafdee8e1c5e6ad8923"),
  ("EnsFoundationsF2Certified.bitCount.match_1", "1aae9ceef2d8ae15c06fc77f4dda2b67ff086ef17cbd37ef9f0ef4730c0d4576"),
  ("EnsFoundationsF2Certified.countOrthPairs", "1d73268edbb9e69c27ecd68d51f435b58572bc8efeaaa72f2f62a64f37c3ef51"),
  ("EnsFoundationsF2Certified.disjMask", "c8f4ea85ee9ba662a333b6ac5f4752fe01b0c5b9e2d61c7e75a66a2ab42cf5b0"),
  ("EnsFoundationsF2Certified.dotMod", "13c97222afa5af841e80728a8eccdd9de67af88161848c0c6b70611f5392a34e"),
  ("EnsFoundationsF2Certified.ellPhi", "8cda846eea88c8711ac35ac311ac0a5534b1dd07e842f11d4f93ee68e3cd4f7b"),
  ("EnsFoundationsF2Certified.h4Base", "86cb4138a03c294461bb588f56490d034dbeb0ea1e39e305746eb23130dcbb54"),
  ("EnsFoundationsF2Certified.h4Base._proof_1", "5461e10f6c20d6d75e756c0491640d44e8064310d8388ca5595d4fff878bd25e"),
  ("EnsFoundationsF2Certified.h4Base._proof_10", "f562ffba36a826f05e9b9210a9ef69ff119f39691a2f8b1568995c72be3539e8"),
  ("EnsFoundationsF2Certified.h4Base._proof_11", "13367a6f01fcc9510b53e892e20b2ba0255e9b6ed76adefdd3bff7fb5ac7d0a7"),
  ("EnsFoundationsF2Certified.h4Base._proof_12", "06caa07381e30e8916124a6673d1de6bf0072ebf8ed341d4f7ad8e1eb39dd34f"),
  ("EnsFoundationsF2Certified.h4Base._proof_13", "fa3a61ad3e26a156bd9b387f14be944657c01239f73925d90e8711d41ad7f2f1"),
  ("EnsFoundationsF2Certified.h4Base._proof_2", "d9e1aa8e9f3b0f6185a62eb2d97b255d2d97a84d77ae266bb58832548ae0e8c5"),
  ("EnsFoundationsF2Certified.h4Base._proof_3", "3093805e4f4f9591e0e7fa3f3840d023090c2427c1c44ef5314d71735ce9a77f"),
  ("EnsFoundationsF2Certified.h4Base._proof_4", "0c0dbb6a802f4afbf4e69d533105b6f2b4448ec17280acfd8c6904ba2a36030f"),
  ("EnsFoundationsF2Certified.h4Base._proof_5", "6fc30fa2996aa0a3543a922711b5a791359f99ab05dcd3aa7883abefa04e5c17"),
  ("EnsFoundationsF2Certified.h4Base._proof_6", "0f2dfe1197143446d1c9c52b08c2b74763f90df5a1c8d84cc4b9221fc4b419ce"),
  ("EnsFoundationsF2Certified.h4Base._proof_7", "378a8562c8d6c8ed5ddd24ef2324301fdb11ff7c22c63ac0b4de6db661edcf1b"),
  ("EnsFoundationsF2Certified.h4Base._proof_8", "6bcb5b7bdee108519ed7726bb73971cf349bcad8b3b5bcdfaa377e0f2c293277"),
  ("EnsFoundationsF2Certified.h4Base._proof_9", "adecd1ea11733c18c1864eb2d01347c026063ec6d7fbd77e11ff214d7002aec6"),
  ("EnsFoundationsF2Certified.h4EllSet", "7d7666311e415cc620e626799f1a7703417d2b83bdd3ab5cda0b2e7d75e98072"),
  ("EnsFoundationsF2Certified.h4Old", "c6198899b14468ca3c239748e081e176eb66c41ae0c2d0b9663f8f6959186076"),
  ("EnsFoundationsF2Certified.h4P1", "e6e10364256c77f1bc8598a91efbd807058ba42ab10de1a9efbf9027648f698b"),
  ("EnsFoundationsF2Certified.h4P1._proof_1", "981c39231756bdd444ad9b9b96a9dd128ce78359baca9cb5891d8fc9d1484980"),
  ("EnsFoundationsF2Certified.h4P1._proof_2", "78a7ebdc0b3f45ae5d2a1422a271632a5495dfe64ee585ec6bb1ba4a7237a5d5"),
  ("EnsFoundationsF2Certified.h4P1._proof_3", "fdea2a9067d0e70afd7b809ab0f6bbd23f680506c2cd477a64563c2cb71fd387"),
  ("EnsFoundationsF2Certified.h4P2", "e194077dcb174f45198da1404b0d10998073f2c88f552bba7fff070dd32cdb03"),
  ("EnsFoundationsF2Certified.h4P2._proof_1", "c83ad4d45afc94fb402695d97cd38ddd5027560d35b5b6a91f6fb740c15c5e23"),
  ("EnsFoundationsF2Certified.h4P2._proof_2", "cb14d703269ee78dbbcf81d355a3fd8b47214e6a61344048a2bed36d3928e81c"),
  ("EnsFoundationsF2Certified.h4P2._proof_3", "2ed8237ef1fbd375ef1ef205befab99a62e1c319c95a4b2f68c0344e3ad25516"),
  ("EnsFoundationsF2Certified.h4P2._proof_4", "5f20adc5e29aa51441a63e23ee416daf620683092ddfbf27d34d0c5ceaa52df4"),
  ("EnsFoundationsF2Certified.h4P3", "3a3e7cc5426bdf8107a067aeeba23fc564dc8b46d4ac2594038bbba48d80b32a"),
  ("EnsFoundationsF2Certified.h4P3._proof_1", "eea7b390898f1552dad2124d2a9faecdd415b33603b5871d4650cde08783783d"),
  ("EnsFoundationsF2Certified.h4P3._proof_2", "2de922691d3ceb91ab780804b80bbbea826cfaf606907bd0aa3044553f9fb55a"),
  ("EnsFoundationsF2Certified.h4P3._proof_3", "af53070040d637354045cd346924a0d29a26e8ab19720e91ee8fead7744c3bc3"),
  ("EnsFoundationsF2Certified.h4P3._proof_4", "2b96be4500e3ba5afe5cc8f6ed709a3c9943cd08de069f3fab44a72ba072b8fd"),
  ("EnsFoundationsF2Certified.h4P4", "134bc9114813804b730247b3d7833a71fdca1efec71bf6b4e07169b59cb1ec05"),
  ("EnsFoundationsF2Certified.h4P4._proof_1", "f058f5ca5b6403dd7e17ce0b58500d4a8174141cc4b4b294292e89844ed8e118"),
  ("EnsFoundationsF2Certified.h4P4._proof_2", "b19d90132c11008dccd7f0143b7cdbf3d6808961fd9d3371b679731449374467"),
  ("EnsFoundationsF2Certified.h5Base", "fa5bc1b431d58571bac3a14394097c3a50b9f1dc060d066f7b46e08a31268917"),
  ("EnsFoundationsF2Certified.h5Base._proof_1", "10f694a972deb4b4ea8d4ee77afd78530907237e2e8c13594d05a07552785fc9"),
  ("EnsFoundationsF2Certified.h5Base._proof_10", "931a7bd571e341fe113a46afb979b3774b930f9955566b90b77fda719b19d68e"),
  ("EnsFoundationsF2Certified.h5Base._proof_11", "3980eb262ca3df1d7c0709a1d2f4bf280bee68556cdfea9618a1c5214e7beeba"),
  ("EnsFoundationsF2Certified.h5Base._proof_12", "331afdd117b5ac2833add410ca6e1ccdb8295ce743a760dd0446fb0f817aa15e"),
  ("EnsFoundationsF2Certified.h5Base._proof_13", "331c17d76b1ce229f49444b5edc47121a4ae6eb5a6ab50b678d3fca6339e753d"),
  ("EnsFoundationsF2Certified.h5Base._proof_14", "89dda55f0496eebadd5720d9cef7d25f5160f10ce52a2fddff77ec6673624123"),
  ("EnsFoundationsF2Certified.h5Base._proof_15", "e8ca6ab08e6deaead24d85b0ed19b025e2dfdbafe5a9489b330ad46114c340bb"),
  ("EnsFoundationsF2Certified.h5Base._proof_16", "edb3807cdee0902013dd7a2fd2622395f3624c84a0e60f44287d8eb2e6745b2f"),
  ("EnsFoundationsF2Certified.h5Base._proof_2", "9fbe241f7b683a092d4c5788fdeb1aaf3523d314be1b8f0dabfc64d0dc9d4ad2"),
  ("EnsFoundationsF2Certified.h5Base._proof_3", "6080d1e6567bd72546b9932fce88451b8779ee9e6496ee43fac8789a52a0fab7"),
  ("EnsFoundationsF2Certified.h5Base._proof_4", "04fe782a2c5a20e534f0057491ca9da5fd646b9c7b5f9dd680f6509a33abbab9"),
  ("EnsFoundationsF2Certified.h5Base._proof_5", "896c8de4acff0f2c2f7f49c608d64ea9ecbc06318231d217dea2b63f54d9e15f"),
  ("EnsFoundationsF2Certified.h5Base._proof_6", "859d3fcd2842a48f8e0a0530ab716e15b6dc644435201b17827d1257e3013623"),
  ("EnsFoundationsF2Certified.h5Base._proof_7", "d2e71b7815b448b9a04fa8dc9e96d06b76116a3725ca24add0eab839941b2e92"),
  ("EnsFoundationsF2Certified.h5Base._proof_8", "6d5c08c3dfcac5e5c3c99799015f7e72c3b7315d67aee5e5221b0314e4410cb9"),
  ("EnsFoundationsF2Certified.h5Base._proof_9", "7930ad5f683b483d9bdd582f168b84d688c7aa047b84eb9d496a77564e8ef0a2"),
  ("EnsFoundationsF2Certified.h5Old", "0e1e08a9f68ce20e409a64bc77512f0b58a8cd65ccfb9932b568cf2163e8c379"),
  ("EnsFoundationsF2Certified.h5P25", "084af78aadfa123f3c24c428c24f19d2155ee4fbd749e573ab4a14111d4f4c42"),
  ("EnsFoundationsF2Certified.h5P25._proof_1", "b697a7ac06e0d1415d0ae6efbea10cfd87c89bdc34cf732344b482964cebd558"),
  ("EnsFoundationsF2Certified.h5P25._proof_2", "489f1f5bff4abf6ff39094cb8d6704a796e143be8a2f0411416e0d35e392b721"),
  ("EnsFoundationsF2Certified.h5Sigma", "05496b0a703ed0427963854a5b8e70d9b9922061bcd25a94661d8ca289fa43fd"),
  ("EnsFoundationsF2Certified.h5Sigma._proof_1", "e835de5cdcb74742ef7e44f8e8f9782488ad9160dd8bf291e15a3e947530e641"),
  ("EnsFoundationsF2Certified.h5Sigma._proof_2", "370099ce725b4b5c8f9a2bd0a60a3b84622e7a79c7c7ac8aacdefd8c350b363c"),
  ("EnsFoundationsF2Certified.h5Sigma._proof_3", "b6d8b42d743d6761590537cf23ee7aee326934ee897d3c7fd3c59aba664aaa5c"),
  ("EnsFoundationsF2Certified.insertSorted", "7f7b679ccb89e860b672568a039d23b109074d92f6ba8ea37757375b8d8090ab"),
  ("EnsFoundationsF2Certified.insertSorted._f", "1b1c08dc4de2f5afb375f1e44002b51dcf05c2e4fd37024748bf8ab2b6dd1fff"),
  ("EnsFoundationsF2Certified.insertSorted.eq_def", "725a27aac234aa15dfb2110b6e8eb3abeb16d35efb11095cdf703477797a8420"),
  ("EnsFoundationsF2Certified.insertSorted.match_1", "fbb29b20d8191a578f16628dac462be9fbe0387e8044e9311c45c47a15757eaa"),
  ("EnsFoundationsF2Certified.insertSorted_mem_subset", "d00dd05b6ce40436d13377fc3ee89509d966a62971bb09c950427bb38f086485"),
  ("EnsFoundationsF2Certified.insertSorted_mem_subset._simp_1_4", "a1d009212b92bd4c3e2390c6b654685c1c23b24632fbaee98823038e22ec6ccd"),
  ("EnsFoundationsF2Certified.insertSorted_sorted", "df641f93c97d9185e527fe28dd5b564c1c7b070b4ecb03e77f4c9c70b734b0fa"),
  ("EnsFoundationsF2Certified.isSorted", "bb003ee04e67c8ecb8b59120db837d07eb5d039148946f1718a033aed0eff159"),
  ("EnsFoundationsF2Certified.isSorted._f", "6bd3c760121e977a5c7ee2dece3261ab1d91212d5ef83305b8170798ac3f5206"),
  ("EnsFoundationsF2Certified.isSorted.match_1", "13176b35215cf1ac1a26b3b4ea106ede7231124ad17740610ee6d0fd84476c1c"),
  ("EnsFoundationsF2Certified.isSorted_cons_of_lt_all", "a836b59eca8e6d2623a8cbe9cb50db34357410e5eef714d057ca91b73e207419"),
  ("EnsFoundationsF2Certified.isSorted_lt_all", "cef3af34e2a60b43dacf7a2d83c71c236a6cc98d71f9d4bb362a5794e687da01"),
  ("EnsFoundationsF2Certified.isSorted_tail", "12f07615e71e18a53f470361fc5f1fcba25d6c00662bba0e6adec2234906acb5"),
  ("EnsFoundationsF2Certified.levelSels", "87927f5664f55d35fb120f4035c7997527a856f0f6deb6c21c5142dcb102fe0b"),
  ("EnsFoundationsF2Certified.listMask", "16cd3b500e891a5c63c2712d48ede66dabfbd9fc5c638f6ab5d77d8eeeb8c1aa"),
  ("EnsFoundationsF2Certified.maskDiff", "3b1513f200bb1274e03d3f99ba987155e638453dca13e2129332791f536fb15e"),
  ("EnsFoundationsF2Certified.matVecMod", "40d208838701709a1750913b8b542eb266c8a974cc52e3d0e9b389c0f762f20e"),
  ("EnsFoundationsF2Certified.monoDeg", "c470ae50257e769e283ca2608801da7d5cf192505a857e59c5503a793202bb03"),
  ("EnsFoundationsF2Certified.monoDeg._proof_1", "ad69823ce859a191bcf879c33af1a643689df75a770ab2fa26940c29209288d9"),
  ("EnsFoundationsF2Certified.monoDeg.match_1", "45d6a04670d5fca5348aa70b9221170779c0f71c85dd5b3bc9a33f343e220530"),
  ("EnsFoundationsF2Certified.pairGen", "fe3f5c425520918e5e02c8bc93531bc57b086665df0fd96ff4e6fe44fbde8fab"),
  ("EnsFoundationsF2Certified.phiOf", "2832d93c95b6781c622bef3b070351e8df886be795f58c81b0dfb0dd8570678a"),
  ("EnsFoundationsF2Certified.php", "4791619f4fcea5d12405779fa9ad7c87d14b3aa5359ba7d73c03db71f2ced361"),
  ("EnsFoundationsF2Certified.phpN", "9ad9a09ab016d746d587ed20034004a893194208e61844644a041846928e699d"),
  ("EnsFoundationsF2Certified.phpOldN", "91bdacf49811289c05afabc665553990ab0cbe4ee08e26c3c95279d49c81154a"),
  ("EnsFoundationsF2Certified.phpVars", "55c08c208a3d185379582d9a451887f8e99b73067c699f675e5a57556ff040e6"),
  ("EnsFoundationsF2Certified.pigeonGen", "dc732c7361e3b4ed0accc088304fd49871f92fb6f28fe5b9e2b875b8123f807b"),
  ("EnsFoundationsF2Certified.prodPhi", "9675d46cbb9f22647b76dbc229c4062bb9b2620d144179a04f950eded4107d30"),
  ("EnsFoundationsF2Certified.prodPhiList", "d421997eb8220ced586a296f07f06273758859b2af90b5caf668648c4f32befd"),
  ("EnsFoundationsF2Certified.prodPhiList._f", "e5ad81de994a0a99e790bc1ab0aaef835e1fe28c2916ad0432254eee497b882c"),
  ("EnsFoundationsF2Certified.prodPhiList.match_1", "6213864dc96985e91043e8dd69de5eb24ef0fe923d52787bfe5fe611ff6c1149"),
  ("EnsFoundationsF2Certified.selOf", "9f454189633100b0f7804a509106f0d38e2d516c6c4686e6e6abe125a77ea63a"),
  ("EnsFoundationsF2Certified.sigmaOf", "64aadfb1321eb3c2b7bb825c2cee6f632dec4b2c984c40811b6dddbd291246e5"),
  ("EnsFoundationsF2Certified.smBase", "c0190d03908b3805a2203cf6fb1485e8fc6b6e2d2d93beec1a6122c87f5dc87d"),
  ("EnsFoundationsF2Certified.smBase._proof_1", "c601ed8260052b259198c7b5eb4c400d8d45155b6194fb6aa3bf35655c281cb8"),
  ("EnsFoundationsF2Certified.smBase._proof_2", "6cf2fc98534dc134b3533a7870ae244e6e22630a6bb8610d39a0465e93958337"),
  ("EnsFoundationsF2Certified.smBase._proof_3", "196e737f93e4ddc55cc8869207e72319c8da83a6bb3b9a1273215a3cc8f1e80f"),
  ("EnsFoundationsF2Certified.smBase._proof_4", "4b658952107a2019517fcc54aff014bbb54e56b88ceef27636da43f18505c08e"),
  ("EnsFoundationsF2Certified.smBase._proof_5", "51167accb859039cb4d8687b6a5458cec8a5bff69b432e2acfb1692f9ff3050f"),
  ("EnsFoundationsF2Certified.smBase._proof_6", "2b8c0244e495d4ff031fbb2f16ecf67736751ac64da49ba0d6e289a553945b9a"),
  ("EnsFoundationsF2Certified.smBase._proof_7", "bdbd545eb8011ce97df3774937de5662cd3c604d19e6c829e641cec17aa011aa"),
  ("EnsFoundationsF2Certified.smEllSet", "cafa54b55e306f03cbfa8b1d99c4a57d1fd0de915e90ad7b02c68cfe130ed0ea"),
  ("EnsFoundationsF2Certified.smOld", "d26e4b688d33a3bdfa18dfc3074cf98b5f860d41fcf5d4e7c6ca7f53752c76f2"),
  ("EnsFoundationsF2Certified.smP1", "73281d47526d5afc9e8984b79f9e680cba284430a8aef7cc1d5868b77e61a051"),
  ("EnsFoundationsF2Certified.smP1._proof_1", "1de08592592b4d2e3ab87108315800e3c2ac1ddeb90325f90983c170964a1c6d"),
  ("EnsFoundationsF2Certified.smP2", "4f532099a249ec34736c22a2d4666414c31c10099aca422e85239c9ac1d81db4"),
  ("EnsFoundationsF2Certified.smP2._proof_1", "ff8c4092e900a558394ced4c38107e1cae94c2287c2d6d03d339620020d42501"),
  ("EnsFoundationsF2Certified.smP2._proof_2", "7a0d820ab4a75a90c442a4c868c143313b6df0dc045e6f9e7bec10ab9cd8d781"),
  ("EnsFoundationsF2Certified.smPhi1", "a53f24f6865e37a007d0a8420bb9021352b7ec8c7410f9549257f461be24b290"),
  ("EnsFoundationsF2Certified.smPhi1._proof_1", "b7395ac47fe2336628ece4dccba5da02c8847bdea44a599c7c63d6a1c2c279b7"),
  ("EnsFoundationsF2Certified.smPhi2", "517087250ed121cc2508eb4d0d65889cd822cc2d3f193a48ac36ca07ab4b1512"),
  ("EnsFoundationsF2Certified.subMask", "1366ff3940a83775e60bea5f5f17d5585928c15e924f0468f72b5d3dd6171177"),
  ("EnsFoundationsF2Certified.tbThreeBase", "752c88e0cf7482a1a6a109d223bcaf8a7efff6cebaa6dcaaaa31dc0d6751e378"),
  ("EnsFoundationsF2Certified.tbThreeBlock", "f1e3ebf2a1a37219d6a3504d5f745fdeaf676516fb196f3824e1e0bd65649515"),
  ("EnsFoundationsF2Certified.tbThreeOld", "8cef8631a4dec5dad89f2e1f510cc9b58d70476c78c6cff943fbce3f70da4c06"),
  ("EnsFoundationsF2Certified.tbThreePkg", "24d71e51899bfb96c0e735dcc8728bd4a1117634bfbaf883888e6855f01bb553"),
  ("EnsFoundationsF2Certified.tbThreeQ", "00b6cf8417f454db359df1c6fc80a41893b8eae5fbe1107d758f2dab1435404f"),
  ("EnsFoundationsF2Certified.tdChannel", "c6d976026128f459761177b6fb3e19ee86af1a4ba8a222deb44b95054fa969ab"),
  ("EnsFoundationsF2Certified.tdIdx", "c35727147ad08f22418f3c5600274ac897ac63f275506d9282fb6adde1a6c7bb"),
  ("EnsFoundationsF2Certified.tdIp", "641c6a7884567a85c5d09b2da9bad23326e9868a56c8aa3c0e02a95730c08851"),
  ("EnsFoundationsF2Certified.tdMaj", "cbbc0c4ab30312b8037ea5a318791209128e280595b513a66ffc35dd32e7033c"),
  ("EnsFoundationsF2Certified.updateSel.match_1", "28b3d035ad495a173ce0dc29c51f0d7dd1517b705b032a4411ebb769d13ba1de"),
  ("EnsFoundationsF2Certified.vecDigits", "347ad38e290f1e869498ae1effb695b93d7f87da6279f38bbd261e39db6fadd6"),
  ("EnsFoundationsF2Certified.vecDigits._f", "a8d2ede11863d75d55d40b2215a33eb483b0dadb7b435ac37a7491df478fc7e8"),
  ("EnsFoundationsF2Certified.xorList", "4abce559a5a5924f6666270e79aa851bb754c978812780bf60c3d0e3274da6ac"),
  ("EnsFoundationsF2Certified.xorList._f", "9150cc9a862e7fe89ec93de5615d59981acd624c3d74fd10de558ae7be0280f7"),
  ("EnsFoundationsF2Certified.xorList.match_1", "ec56cca8de23a217957e11fa2707f4a2ca98647ff77e9808f408e9963e3bff88"),
  ("_private.EnsFoundationsF2Certified.0.EnsFoundationsF2Certified.insertSorted.match_1.splitter", "38c8760207676d1af37d8f83551d36cddd5e1e68fcd11638635d734bcf39cfa4")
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
    let mut helperPinMap : Std.HashMap String String := {}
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
      if quotOnlyTargets.contains dName && axs.toList != [`Quot.sound] then
        throw <| IO.userError s!"REJECTED: expected [Quot.sound] axiom set on {dName}, got {axs.toList}"
      let axList := axs.toList.map toString
      IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axList}] type_sha256={actualHash}"
      if emitCanonical then
        IO.println s!"  CANONICAL_TARGET {dName} {sig}"

    let helperDeps := collectLocalTypeDeps replayedKEnv localSet typeRootDeps
    if helperDeps.length != pinnedHelperDefHashes.length then
      throw <| IO.userError
        s!"REJECTED: local type-helper count mismatch (got {helperDeps.length}, expected {pinnedHelperDefHashes.length})"
    for hName in helperDeps do
      let some expectedHelperHash := helperPinMap.get? (toString hName)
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
