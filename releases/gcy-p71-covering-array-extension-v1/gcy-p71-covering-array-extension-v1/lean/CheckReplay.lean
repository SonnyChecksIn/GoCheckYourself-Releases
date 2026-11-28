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
    lean --run CheckReplay.lean [--dump-pins | --emit-canonical] <ModuleName> <TargetDecl1> ...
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

def pinnedTargetTypeHashes : List (Name × String) := [
  (`CoveringArrayExtensionCertified.class_lemma_and_extension_iff, "f81e76df88e30f8cee24abda413763ce55fffd6d329f851ceb59ff7a24857e83"),
  (`CoveringArrayExtensionCertified.strength_four_defs_equiv_and_width_bound, "6b6238677787519b4125865600d3b7db6fc555b66e6c753765a3f0235a714b00"),
  (`CoveringArrayExtensionCertified.repeated_row_and_uncolorable_class_cover, "6001380c469b802e0109efe0936cdd4e4e7e6b140dbab6890c9c7a85fff3cf6e"),
  (`CoveringArrayExtensionCertified.minimal_hitting_set_and_duality_foundations, "e5d1440a4d4443807bc6ef4e2f7bf72169e83a7d24f716c894e7705dc1ec029c"),
  (`CoveringArrayExtensionCertified.strength2_forward_clutter_reduction, "c96e9e76c8fad2795c6585cbd53d49f9f1c86c25fc00a4758e9ed1c74af70f51"),
  (`CoveringArrayExtensionCertified.strength2_total_reverse_reduction, "997e414620ae9576a6b830995d1d5ed90db040a8963952a655d5dcb5fbae8aa1"),
  (`CoveringArrayExtensionCertified.raising_reduction_and_size_bound, "20c5cca451413cf6b870eaaae9bd136b13548f1b7a5c518b3aabe8da467e6fb0"),
  (`CoveringArrayExtensionCertified.hub_strength_and_extension_iff_nae3sat, "40a3e39472ba35bdb1aec963d823a3ac66fbc51f0a9ec57c7bb203049f859da8"),
  (`CoveringArrayExtensionCertified.hub_total_output_reduction, "a0c6110d0ba16f68b8269d2c28f04acbedde2b2f583c6c5a8544d4f64cbebb25"),
  (`CoveringArrayExtensionCertified.hub_row_count_and_padding_cubic_bound, "ed7bf11436746eda9feab0006ebd3248982df7e9e2a4db88b9852197bb57cf51"),
  (`CoveringArrayExtensionCertified.padding_four_tightness_witness_and_counterexample, "c8a2b70bd7deb511b2bdec4b431039a018c7c85a07be570627f70d501488e7c5"),
  (`CoveringArrayExtensionCertified.small_parameter_nonextendible_and_exact_witnesses, "364a6558a166abb26bad2188b848ca41feb11f1bba43966f03e57d4ed85bbdcb")
]

def pinnedHelperDefHashes : List (Name × String) := [
  (`CoveringArrayExtensionCertified.AppendCol3, "b339b03da6d7c8442bda5eb5949323457af0f2410cb872eb06535992f4040c68"),
  (`CoveringArrayExtensionCertified.AppendCol3.match_1, "b773572dfb219549f8c9fa66afb7a7cf66dede48fc19bfe62771889e3402c90c"),
  (`CoveringArrayExtensionCertified.CA4, "b8161f355434693805a49642c5f64632219d239edb7ac401b8e450363189a330"),
  (`CoveringArrayExtensionCertified.Clutter, "e0590e5e35765b45508ef1e20ea89447a8ba25df609fc02d60e794f3aec3033f"),
  (`CoveringArrayExtensionCertified.Covers, "78cde64df8a2e33824b029b4cec4c0c0fa721544cffa9a24bb236a93b814b780"),
  (`CoveringArrayExtensionCertified.CubeArr, "aa44241d4ca0ad6046d5d4f0cf87e94ce11fecb688fb4a47412d2c0a9d884b33"),
  (`CoveringArrayExtensionCertified.CubeArr.match_1, "29c9ac09eff4f744500e932a32e794c2d2c468aefb9ee84bd0d6fd8a8b4ee695"),
  (`CoveringArrayExtensionCertified.CubeParity, "defe461ad3e4ce8b5f490298123c07be5471387ed7c97a45b8f313b50bcea4c8"),
  (`CoveringArrayExtensionCertified.CubeParity._proof_1, "4d1e8c000f3d67c33d2c30f2c45fc36754e4c843654dbaf82e51d7267bfa266a"),
  (`CoveringArrayExtensionCertified.Extends, "aab1e5492e12812c1b29474aa26c942f303204923c5b0204f6f8dcc4a1e8b948"),
  (`CoveringArrayExtensionCertified.Extends3, "bd6b157faef12db1c877809f13f8bdc4f8be935003d28cf50ec85a6c72877871"),
  (`CoveringArrayExtensionCertified.FiniteBinTable, "10dc10901cff7b9ee65fd122b7f61d375d454b9fd9c954c6bf5a0a587f01dee7"),
  (`CoveringArrayExtensionCertified.FiniteBinTable.cols, "24cc7200ed69430ca4081229b5c4a21fe1c5d2b1923fc55d4c590e36bc024682"),
  (`CoveringArrayExtensionCertified.FiniteBinTable.entry, "b8e080aa94f966aa19bf3957319e4d04f304cfd7bd992d45ed3b7cb208ebd9ef"),
  (`CoveringArrayExtensionCertified.FiniteBinTable.mk, "854544fed33f74d1d659ed0a77dbe2fc6e14e88e6689b55ea268caea4f3d37a2"),
  (`CoveringArrayExtensionCertified.FiniteBinTable.rows, "2eb0af6e1e7416c27afb8f3bb659a5b300232a778fd5875a2f76a18777844180"),
  (`CoveringArrayExtensionCertified.FiniteStr3Array, "bc1bb31233f856dad11e71b264c88ff93e6e46d6ec8f213ab83d4dfbca62afad"),
  (`CoveringArrayExtensionCertified.FiniteStr3Array.ColT, "bdd26902fe43cc52e636b0433e77fc405c57acd14704988767500eb8918f6d00"),
  (`CoveringArrayExtensionCertified.FiniteStr3Array.RowT, "2b8074803f2e08edcc3ee36a792cf9238b4085f7989a630032909063c8310ff7"),
  (`CoveringArrayExtensionCertified.FiniteStr3Array.entry, "e21927a676f2935ded51b4ea797416a5c4264642cf968b847f80207d59157990"),
  (`CoveringArrayExtensionCertified.FiniteStr3Array.mk, "616a97631831c70de0bba9829cd8fd3e468b6878ad82791a0c77d6301684c919"),
  (`CoveringArrayExtensionCertified.Hits, "824858197353ee8a47f2cce51bf11b158ef3903f20222ff70cb8aa29ca1fa9d3"),
  (`CoveringArrayExtensionCertified.HubArray, "369ec23ef1c26700675721036cf46b45b8aa6377cb258bf814d94a06b0646127"),
  (`CoveringArrayExtensionCertified.HubCol, "200746f743181a85b844ccbf25a895c21555a09bedf3d516ed4a62542ad1b007"),
  (`CoveringArrayExtensionCertified.HubCol.casesOn, "562795f2e0df9b827a501f5c5e290061c1804c13b8fb2109160521fd586fbb45"),
  (`CoveringArrayExtensionCertified.HubCol.ctorIdx, "32b022703c263e9da3a8609f2cab80afc2b4e1e523389b169a4240cbfd775601"),
  (`CoveringArrayExtensionCertified.HubCol.noConfusion, "9ccfe72c3867fd40e8df081467e4c8c69e89608a7702cd37ae7e872dc0a8503a"),
  (`CoveringArrayExtensionCertified.HubCol.noConfusionType, "e1b1c727a3f5bd2841cda3a3110df1b9e6738617999527bdbb88d53b947e16eb"),
  (`CoveringArrayExtensionCertified.HubCol.ofFin, "fd31e95b64954bfdda88574a5c15deaf0f07529a21e5984d2a486fab3e621628"),
  (`CoveringArrayExtensionCertified.HubCol.ofFin._proof_1, "58ca6352654c71a83d54774cb7ab5a871d99c3af9a7223aa85bd995c2376d26a"),
  (`CoveringArrayExtensionCertified.HubCol.ofFin._proof_3, "9a490bf0ae650d260708cf7be5ae75f0a058303f4e647d346c9488ef9e051739"),
  (`CoveringArrayExtensionCertified.HubCol.ofFin.match_1, "9f640510d540d036e66291bdc3010de0ce2994494720839f17c096d0e9f0cc24"),
  (`CoveringArrayExtensionCertified.HubCol.owned, "6da1fe97c56f1381ec4d4f3c7867b981bbb19f3dd7e285c44742cc1126c21457"),
  (`CoveringArrayExtensionCertified.HubCol.owned.noConfusion, "32eee1247d187ebf3d9400ec761057d246daf9bc268b0989d214e2f3c5d12a97"),
  (`CoveringArrayExtensionCertified.HubCol.owner, "0a23f369424dbcb0db37d73967cdc5ccd0e1e84bd3a2c144d02f739092e86ef4"),
  (`CoveringArrayExtensionCertified.HubCol.rec, "96c0d6619feb55c1f54924f1ef3f13eba4c770f7f26011a84bff3f0bcf4dc01c"),
  (`CoveringArrayExtensionCertified.HubCol.root, "9d9c39404ebcaf86e4efd87e5a34a0e79becd610b3a475cbe416de67b320f7b8"),
  (`CoveringArrayExtensionCertified.HubCol.root.noConfusion, "2e750b75c9511d931eb2bb9ad1da3839daee4018d6a92a48af9bd8af2e9fe722"),
  (`CoveringArrayExtensionCertified.HubCol.side, "b40c15323d762d319328e6b61de68e90e7989b15fc4734de01d5c881738b0b7b"),
  (`CoveringArrayExtensionCertified.HubCol.side.match_1, "1b52b8a2bfa7ee9706d9c987beb521024e861546fe60614bf9bb5486ef14bc15"),
  (`CoveringArrayExtensionCertified.HubCol.toFin, "a502eb85583bfc850b6e3a84987fd40767b1d281abb97fd309e1015463a7be74"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_1, "283a15dd4aaa4fb395fbba0210a64dac12c11ef24ba5bd2d855697a7b9cd3a48"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_10, "5ce414c49baa8e2f7e7a94ab3bb4097431152e469156f74506e328936837cc59"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_11, "a22266b9a193de8f1bc008fc25689d0df67b4952843b56217b7719db848055aa"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_12, "873d651cfedd00199cf184f83e9ca23d8a5ca3ef0587ec5e6d7fa30ac79500ff"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_2, "4673a321d14c7d5c6c9d0ad0d61796fcd986c7d7a4e0b8ea874c6fef8d552f19"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_3, "aa747158d00016a51f7a43c6bd8db7d6d9db233a6703f8f2a7111ce3a6c05f38"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_4, "75dd43d63273c174c996d3a82cd04229af99600c8df067c948899ef895312592"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_5, "1ed4fa853ab147c1fcbd49ca80de6d690b8f62182185074da88390af5773935e"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_6, "08ee5cac0aee2ad3a5f26a4c526b32268a38f1cb277fb25087722fdf2127f8fb"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_7, "225e9eb92bccc9b370dea77ac95751b851d8526de452776ce0bf8192aea05276"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_8, "40ffa6a69239dc65a1b1af1d0876c7412dc4ab6985c865ef66b4d6ea66bf06a1"),
  (`CoveringArrayExtensionCertified.HubCol.toFin._proof_9, "2fbe2b928290e7d42c451baee1e34e162487258b15583a4a8c56fbba0f4c542f"),
  (`CoveringArrayExtensionCertified.HubCol.toFin.match_1, "f94ef16244c74bed8eab01308bab7e0463dedacec31bec2015cf68fb41998ec6"),
  (`CoveringArrayExtensionCertified.HubRow, "0db100990140534772691300138d2930f45c6fe80352538755a653ed2fcd026d"),
  (`CoveringArrayExtensionCertified.HubRow.casesOn, "87da8b24d1d1000fc03e13950754c55f9b25122f56eecfe59c8da4d96a36c822"),
  (`CoveringArrayExtensionCertified.HubRow.hub, "777938f9faa072ef1ad02feb1e1ac88fa546b2eeafae13521fe840f86700f859"),
  (`CoveringArrayExtensionCertified.HubRow.padding, "77cdeea165d27b399f813d16854b6645ef9528a2d0f711990f5a1cd3c977e279"),
  (`CoveringArrayExtensionCertified.HubRow.rec, "407e3c91b270d5cb47573f702f54090770847af3b283e7bca028292f1beec3ab"),
  (`CoveringArrayExtensionCertified.HubRow.vertex, "3fe99a633c171bea7b9964e852a99f58cfffd33b915e2d75712fbe3d53be6e93"),
  (`CoveringArrayExtensionCertified.ListedInput, "6005f8105d87ebd91a64bfc4fc1bdb1c4ea73fd3dd2529340ba161d1de713dff"),
  (`CoveringArrayExtensionCertified.ListedInput.HasColouring, "d509394cc7d3ff26ef1a4bdc10fd6fb737bc89ebabccac4842671b3977eab5a1"),
  (`CoveringArrayExtensionCertified.ListedInput.Output, "1e63b175196b42207e3e2772747079a823e7397cc319bb90302b885a11e19970"),
  (`CoveringArrayExtensionCertified.ListedInput.Output._proof_1, "19716def5addcd01177acd3091fd2a93c80c56735720776d8404163eba319acc"),
  (`CoveringArrayExtensionCertified.ListedInput.SourceSatisfiable, "6a4c53a70d132ecc625582a74f794211af6db23f937bf6bda843cca73445531a"),
  (`CoveringArrayExtensionCertified.ListedInput.WellFormed, "9d1ac0596c766b3b48adbb7b23a17b5eb70ab75d623b98b13e2d227e435f9414"),
  (`CoveringArrayExtensionCertified.ListedInput.clauses, "bca69531c7397a67117f0ddc59c5822177467e4b86265e31b2c0417e18de1260"),
  (`CoveringArrayExtensionCertified.ListedInput.dedupClauses, "d284427ac38807e105c7d7b3357b9c77bb8c9291cbd317b35d94e3eb7d842bf2"),
  (`CoveringArrayExtensionCertified.ListedInput.mk, "3355672ffd16b0c9e215bc1ec80231615123bf2fc8bce8cda9d2b90821f7dc17"),
  (`CoveringArrayExtensionCertified.ListedInput.varCount, "b42119f86e4da595b08754776ee3dfa1eefbac87f8bda32c0ac68dc7d47bb018"),
  (`CoveringArrayExtensionCertified.ListedInput.wellFormedBool, "8913584c1f9da9b8a46cc015523cd6415dc6913a61568636a145a3b37add2ea8"),
  (`CoveringArrayExtensionCertified.Mask, "f980607165b7c03f963383adc5e06adb178e0a1fe25b338f7c0f68ca3291b668"),
  (`CoveringArrayExtensionCertified.MinHit, "2c0357f27235b295704b4ee36942810b740e36fb531fe8d55118e6f0860a3d85"),
  (`CoveringArrayExtensionCertified.MinHitPred, "05cc22ea67d0ffdcb54b24c58c7524abc4e9f7304536bae185ec395664e61a60"),
  (`CoveringArrayExtensionCertified.NAESatisfiable, "43603080544cc601ed36a96d79045c829986c21c48d6acf570be1a84f1035f55"),
  (`CoveringArrayExtensionCertified.NonDuality, "a552c4d88e82b4567685426dbf323b6b68a295f20b8ae1884d21b5423917d29e"),
  (`CoveringArrayExtensionCertified.NonemptyMask, "a8b1736ced2707b0ff7d93e7034f7c401f5c780d688e63c6b4d4fab98d0d30e8"),
  (`CoveringArrayExtensionCertified.OddParityArr, "fa93a9eb2f3c9d3d40094815176c8362e9ff1803a7e9e5a7d6630fdd181feab1"),
  (`CoveringArrayExtensionCertified.SameMask, "758eb5ed1da95c6a54e1fc5246c2c50cc73f78d81e17161a0bbb96d54e3a5fbe"),
  (`CoveringArrayExtensionCertified.Splits, "f37a99126ffe6fe393ace873930371aaadc88a8315ce9aa899f3dccb7863a611"),
  (`CoveringArrayExtensionCertified.Strength, "24ce1006e7bd4f054067557d864929d3ded8d40c66f9364268c6223cff7d2a83"),
  (`CoveringArrayExtensionCertified.Strength3, "73b33675236db3b39bbab8b497b5f2f38e3ce98f6c7b2d851fc4ff90ffdfc1cf"),
  (`CoveringArrayExtensionCertified.StrengthLe, "48cd950922ee6207fe1840f64516e8c2fa829794e45a9e7e1c9195db0343314b"),
  (`CoveringArrayExtensionCertified.SubMask, "2d209f20cd61051b4cc31ffb2c4415c7d91edc0a4d0e2efa02a37693ba184f07"),
  (`CoveringArrayExtensionCertified.allHubCols, "340c369ff80805d1cc59fa1e091923ee20d23bf0e47677581390174ec8ae4b08"),
  (`CoveringArrayExtensionCertified.anchoredArr, "fb3ee50f6a066c494dc69c998e8ec63b9b36bd034a9fd46d0479c000e3bd57c6"),
  (`CoveringArrayExtensionCertified.anchoredArr._proof_1, "7a50d10675744d1880be84ee98721437be22abcd781f4663b9ee9071f26c672b"),
  (`CoveringArrayExtensionCertified.anchoredArr._proof_2, "d51cb3be57b34eebf5ff7580a61b0864a59fbace5bfa23e5e8b9f509091cefbe"),
  (`CoveringArrayExtensionCertified.appendCol, "8420eea2232fe3368d5a2673fdcad3bca18e6011fadc4e8dace7a85fbe9690d9"),
  (`CoveringArrayExtensionCertified.badCandidatesList, "c2a62eff9844e3db697dbb04b9b98eb1e5740c486f3b62d3b3dfe7ed2a41005d"),
  (`CoveringArrayExtensionCertified.badListOf, "7f57beab93cb5c7239b4dcb944d15517c000bb1c72731b60a6448093861758ad"),
  (`CoveringArrayExtensionCertified.bitAt, "5cd254b516c54838cf407ebf0f82e55f3b473934bd7bbf37f41320963f279d66"),
  (`CoveringArrayExtensionCertified.ca12Rows, "113e6adabd07257d38a50ea28bdba2c128c0269e4d9675e6cace16a1a0b87f11"),
  (`CoveringArrayExtensionCertified.ca12x6, "abda357d5b51a64f71a85efebb99863d52755dabd7f5858aacbe2aa867809b85"),
  (`CoveringArrayExtensionCertified.cardMask, "bf19417926844612b76d5ef15a2e699f553cde5e27b8fa103ec1d86b059a2557"),
  (`CoveringArrayExtensionCertified.chooseNat, "7a97c226585ab7fd723f3252fce628fe08e3a951eace21e8bca6c70e757cad50"),
  (`CoveringArrayExtensionCertified.chooseNat._f, "51e8d58d930e885d00770295886075b6fe2ea8cce076b748de4a7d4cc313d618"),
  (`CoveringArrayExtensionCertified.chooseNat.match_1, "aab6f5ba2fb2ea1620715f5a72730279685f9af5df1e3cd677daf1925eecf6d5"),
  (`CoveringArrayExtensionCertified.clauseListToMask, "9c3935f6b5d21f8fac01237bcc4f51ef99e164ab90329164e30e952d7fe87af5"),
  (`CoveringArrayExtensionCertified.complMask, "546d86b1e4c8b1ae4acaf17e222fb36f1622907dfb9e9ae7244f71a0c32c55d7"),
  (`CoveringArrayExtensionCertified.countAux, "35969cef4bc01d94c1eee1132ee2d3d35135213311bd3f8fd7ebef6234649273"),
  (`CoveringArrayExtensionCertified.countAux._f, "1c8147be1d178c778f9585dd9cb0043dbebb910d832c99fa4e680b29a1137591"),
  (`CoveringArrayExtensionCertified.dedupMasks, "afbc0548e1533a151aa4006562ec998ee65299418987d68881cf6d198c51a2bc"),
  (`CoveringArrayExtensionCertified.dedupMasks._f, "18019fc6de78004eae95650b9326ce1344a73f95230f2f453f1a97ec412c3049"),
  (`CoveringArrayExtensionCertified.dedupMasks.match_1, "2cf8231d679bdcab55a90cd84e2270da2af9ff6ebddf9b2396c8f3a1ef94cc22"),
  (`CoveringArrayExtensionCertified.designatedBool, "63d90688fc77f991f76dd38b26b90be77f362a74511811e97c4ea6666c54a579"),
  (`CoveringArrayExtensionCertified.designatedBool._sparseCasesOn_1, "cd19fa65ad09388ec349bbf5317577192eb045f922c1b5cd40a005b7f8f4dc59"),
  (`CoveringArrayExtensionCertified.designatedBool.match_1, "2e5b14823860e41e922a50828e5ae59b84e505a52d523ce1c33ac4c101608413"),
  (`CoveringArrayExtensionCertified.emptyMask, "75d12e4374ec27735d94a10c82851963aed305d745346aa69df40ccc9ac026d0"),
  (`CoveringArrayExtensionCertified.eraseMask, "41a2518acbfb195daded0e95ae441799a7f85c5ddd9c7b1a9be1c44aa79686c5"),
  (`CoveringArrayExtensionCertified.exactSmallTableCheck, "62ac87eaa5ef1ac28b2e27af363680e1063a32a0449e8b1f3a284b899ef59652"),
  (`CoveringArrayExtensionCertified.extendMask, "ea1a883eed8d67ed3eed0f16c76d3ae93b237308c16016f7a02a02b48f125db1"),
  (`CoveringArrayExtensionCertified.fanoClauses, "c1d28415940025eeaa78b1659e44265b1fa878c70aebdea35a62de7cf5a6de2f"),
  (`CoveringArrayExtensionCertified.fanoClauses._proof_1, "911afda8c45aba929172dcdc0897fb3bca4901777219f900554689c8b5ef3a7d"),
  (`CoveringArrayExtensionCertified.fanoLines, "cab9f5db80018c4ec0c18caa8b329fc09fcee03065391e5ef9916e9606a3a832"),
  (`CoveringArrayExtensionCertified.fanoLines._proof_1, "dcd3edf78c325d2c2e80b6cdd71d809e5018961394be94e473f3a38f3eb9ec4b"),
  (`CoveringArrayExtensionCertified.fanoMinusOneClauses, "22448701483a7e2ce7dc2a3c66d799ec2ce2991f01b3ea05cc721566cf409fb7"),
  (`CoveringArrayExtensionCertified.fanoMinusOneClauses._proof_1, "62579cee2704cd9ff3ab695232aa6aca3bc4df30524fedf317482565757e0aa6"),
  (`CoveringArrayExtensionCertified.finAll, "a0c97567401b4c26c41343188a69992b46e678e078faf8ed0a8586f22a8767e1"),
  (`CoveringArrayExtensionCertified.finAllAux, "907b3c271764976a734354ee89f56b6574608faa312a98bc14bc6a83157619bc"),
  (`CoveringArrayExtensionCertified.finAllAux._f, "f7417de18d3db44cf08aea46824bdba71f3b603fc9053c3941b2b85f9c8c9939"),
  (`CoveringArrayExtensionCertified.finAllAux.match_1, "55c0bd2a481a95e71a0f514c12274a02fa3a1134d7d25481799de18ebe584c25"),
  (`CoveringArrayExtensionCertified.finAny, "06ca2409b6d3022adc6e99733677e2455035d1bd1297df3606e9b83a776e8a27"),
  (`CoveringArrayExtensionCertified.finAnyAux, "afbb03e1a47fb4b645407a11e8fbe96141f2ab119005b2dfe1c155df5d159f27"),
  (`CoveringArrayExtensionCertified.finAnyAux._f, "41db8a6d582111f0a73987c10bc2cf3036ef39eb452a5d2f369e3dc0ab2a30f6"),
  (`CoveringArrayExtensionCertified.finList, "3d0eab2e4018eb9869bc141a650ab780c64406681723d69d387efbf6b20642e0"),
  (`CoveringArrayExtensionCertified.finList._f, "c005f4f06f087816297b668ee0ec43270859853d433f144632c7f4d1715d9959"),
  (`CoveringArrayExtensionCertified.fixedYesArr, "9b695c1391eaf140aad6e814d97a13374e4bfe41bbea2c99f69539b67fd80a96"),
  (`CoveringArrayExtensionCertified.flipArr, "9fd5fbc08b42731e319d8784a07c827551cf82b0e531a08f919128db9069adad"),
  (`CoveringArrayExtensionCertified.fourSlotList, "2c4b1be28903c39c0678c0259dff34ebbd9322abf124506ddde0834248690102"),
  (`CoveringArrayExtensionCertified.fourSlotList_len, "bc7ec9c5764bee4328023504dc67aeaeca332e6456be2d5ad268a71807c1c6d3"),
  (`CoveringArrayExtensionCertified.hitsBool, "70795e3693f79a2fc43feb439fd69623546e9f58a437bed154ae5a4c910a5cd2"),
  (`CoveringArrayExtensionCertified.hubPadIndepBool, "af4c8112d8b8bf4de37e04cd55c74bac3120d1474d64a164fb528e7534ca7fba"),
  (`CoveringArrayExtensionCertified.hubPadList, "a107e0833431e6c5d31de780b6e2980d651bd0938aab1ef3c1b2fda4dca6a77e"),
  (`CoveringArrayExtensionCertified.hubZero, "98f03b53d3a4a5472099d40e01a45fded3738a1fc835f465eae71a9e21581dbe"),
  (`CoveringArrayExtensionCertified.hubZero._proof_1, "b8e0f34b675b19b31e4b8245bee92886f592a4c9f00d9715236aeaad1c34b21e"),
  (`CoveringArrayExtensionCertified.hubZero.match_1, "8959c785d07f4d5b3589afbff85750848269977aa33e6b1538ec9fd3e82cbf25"),
  (`CoveringArrayExtensionCertified.hubZero.match_3, "cb9f0ac938a90b73364090655b5e33e48ff3326e99482c77f69f41c8addfc918"),
  (`CoveringArrayExtensionCertified.insertMask, "8fc8a1a2652e68d5387aad4f8b47be574d5ad09ccc937a1d00444963156ce87e"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol, "3f7e0747e3bbe71f9ae85cdc95be90764d2c94c34e0605d6143e55ce97ada77c"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq, "1b3835d3569580f48adde9f0785783da0f1302daaca9993fca97f1fb7a84bd51"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_1, "5e261be145f0cc4ba048f2def84f7b36616fcc0b31b707742454414e6edcc332"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_2, "4ed580f90b073b255e8635b79f5ade59ab4eb89e510f5a80cdc850ce5c6a46d3"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_3, "a128bffdefe21759beddea53ef2780e3c334b142f469aa9d2687eb775c60ee85"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_4, "5e2262b61102d9a6587e287103c09253abbc2b0957c3d08679b62107628e0108"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_5, "de6beb9092bf1b2e18a844b7af614415a1fd3586ff82ce2485f9ac075c70db15"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_6, "862edd41f839e8fc3ef4b50bea398817f307f9fd69071b7f8cf1c99fd0c3626d"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_7, "81d4de0a5f8dc5e9ce01eac4c10c95cc9ae218b23bda0938aab50d33eb07ff5a"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq._proof_8, "a7f04311ac1961cdc64490bf5192e06df5aaaa6de07ef6a1de8a03bc3cb39c79"),
  (`CoveringArrayExtensionCertified.instDecidableEqHubCol.decEq.match_1, "1087138fabc93d7a8a713685381a70abf7ff5d6f3a4e2198b5bb99aabd544f03"),
  (`CoveringArrayExtensionCertified.localPairBool, "7ca7a51290bcbc030a0b3d77728f3d79a1bdc46d6d1b3d17e5dbafde2b9b1764"),
  (`CoveringArrayExtensionCertified.minHitBool, "807b065417129face93a3a9d2e1e08afaef0cfc983366f02c82e2653412225aa"),
  (`CoveringArrayExtensionCertified.minimize, "766d3f8827b38a028e85244c93e5006201266ce74cb56e88b827c76d919a5d54"),
  (`CoveringArrayExtensionCertified.normalizedFam, "b3ac866c1343ff6a26e97dd1dad134e2e2e08440428253bd22a058764d095481"),
  (`CoveringArrayExtensionCertified.normalizedFam._proof_1, "9f529340f6f4072038d2b7d5d6298ade8fbde6a611192cffe8ea5b4685abe116"),
  (`CoveringArrayExtensionCertified.pad4SelectionCount, "d3f2bf22331eb694cea84731bf3a3732fd995d77b911cbd0272b2cf7c2f32651"),
  (`CoveringArrayExtensionCertified.padMasks, "0279afccf9c70938c8eadcaad99ece5859f0ba12947e8a07645ef43322532b91"),
  (`CoveringArrayExtensionCertified.padMasks._f, "b3455e7537ef1117105447ff0785d281c7e669b5dc0ef59b62ce652b0f72308b"),
  (`CoveringArrayExtensionCertified.padMasks.match_1, "2b8648b6afd989a5e257048e920ef5df8b83a4a4e40d866c7e2c26d18ee53373"),
  (`CoveringArrayExtensionCertified.paritySeed16x5, "03150eb80a6d4cf9ee9b3f91ac2171bdbc44e15c89a49267a6e6c22dcd4a1c34"),
  (`CoveringArrayExtensionCertified.paritySeed16x5.match_1, "c2964258b75e0d535828c1086a0e436d8cb5ccae064cb852c99453a7aadc31bf"),
  (`CoveringArrayExtensionCertified.primalList, "98b08bb546b5ae6f451851176bb533f1603a412d6860c36e6aadf29619c1b69a"),
  (`CoveringArrayExtensionCertified.raisedArr, "c3d30ba43f64e96236dd5aa35dbe45345a97e984dfab8afcfb0b8cbba3e0f27c"),
  (`CoveringArrayExtensionCertified.raisedArr._proof_1, "baed2d8dfe45042da2cc258edb25a72277f33cbdf3adc9d8d0fe943f95d746dd"),
  (`CoveringArrayExtensionCertified.raisedArr._proof_2, "198504157902baaef9f6af7d6e177b7bfebfd8922fc3b2528c213c0dacb35b11"),
  (`CoveringArrayExtensionCertified.reverseTable, "93e37b947172bdf25cdccf8d3743a74c0ff4fde567b53428b9ec2db05d2c7575"),
  (`CoveringArrayExtensionCertified.sameMaskBool, "cdf9396e6afa2be0f3551c87bfc8086259ed02480a6698b1588b97d1e69aaaea"),
  (`CoveringArrayExtensionCertified.selectionMask4, "7625e7860c55ba59db40df0c04255a1ba86657459ab3b5fc5a7ba228930bb0e5"),
  (`CoveringArrayExtensionCertified.selectionMask4._sparseCasesOn_1, "0c978ce33be0403d6ce603cc045a9db9fc0bebf9f16121dea3d0e85b936ccfe9"),
  (`CoveringArrayExtensionCertified.selectionMask4._sparseCasesOn_2, "8cc6c22323b8a03f1b4e6deb510e6458e0aa9417014ebfb475529b189de1641f"),
  (`CoveringArrayExtensionCertified.selectionMask4.match_1, "30e608ddaf01d3b94a0bd46d708b1f7e7af45d5b84fd0cfe8aff33dd7cf1a701"),
  (`CoveringArrayExtensionCertified.selectionMaskOfIdx, "9807ede835d9ea8a9b33244eb9758dff9fb999d44e1a01c45b5efb705a20dfb9"),
  (`CoveringArrayExtensionCertified.selectionMaskOfIdx._proof_1, "f8ec89447803408aee3ab8db2ecfbc96492394f76b0328d0ed498b26f41f2267"),
  (`CoveringArrayExtensionCertified.selectionMaskOfIdx._proof_2, "ae3951a806e79df6e467897ab9261afed0c20145adf7b6a68fff75d97220f011"),
  (`CoveringArrayExtensionCertified.selectionMaskOfIdx._proof_3, "d3bb3e32a9414fdbedd227560f9de8cb69a4b9b3a671baf69d1a8397801714ce"),
  (`CoveringArrayExtensionCertified.selectionMaskOfIdx._proof_4, "fdcabe0d53db91946386df864309c0f98b883345a4755969fb32253afe9e012c"),
  (`CoveringArrayExtensionCertified.slotToHubCol4, "d73427dcf059cd800dbf1ec6f339f93927c5bfacc439697bd43529f134f0b2d7"),
  (`CoveringArrayExtensionCertified.slotToHubCol4._proof_1, "5285b33fe0d7e16ed0e9deee933c82e43431cdb3c6afbd8883904546ea686aeb"),
  (`CoveringArrayExtensionCertified.slotToHubCol4._proof_2, "fe9900e98ac0289b528d726dd8d621a0bdc552d16866b5eb231ff70dddcea2f9"),
  (`CoveringArrayExtensionCertified.subMaskBool, "3616b3ebdcdc10aae1469806f92e99eaf1e8ad8f46534fcf3706b4abce422420"),
  (`CoveringArrayExtensionCertified.sumChoose, "e8d7622f8b1fd36a328f45710991bfb5117d0ce208b5b6e89e0ec8a6dca234c4"),
  (`CoveringArrayExtensionCertified.sumChoose._f, "47a7e83e1dc9312a71d40bd0a8e009746b31ac2e40ae838827fd598dfd5f176a"),
  (`CoveringArrayExtensionCertified.sumChoose.match_1, "e7c0bd0aa9525d756ed1aac925d1e0e270e184ad0850f5ab022d3b9e6c4b2ed3"),
  (`CoveringArrayExtensionCertified.symFam, "32d2dbfe0db7b249d893e680e6757894cc86fa2c563a13687cc55e8baf96d74c"),
  (`CoveringArrayExtensionCertified.symFam._proof_1, "7f0d64ac87d69ca53cf077dd14e838e1910cb656049d6ca19c6f35f250ca2d63"),
  (`CoveringArrayExtensionCertified.symFam._proof_2, "36d8d604a75afe44e2e3d1e62036ebd1dfcc3a68a3531b49260ecf82452ccac2"),
  (`CoveringArrayExtensionCertified.tiny4x4, "7007704640d3e82999de5d69bd3929f73aafbc86bfe520b389bcd8d29557e91f"),
  (`CoveringArrayExtensionCertified.validPad4At4, "4300fcceb9e775710826d8f69e3559317d4990782fcc84df524b0cb21d88732d")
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
