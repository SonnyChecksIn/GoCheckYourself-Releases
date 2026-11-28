/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and type-pinning verifier (`trustLevel := 0`).

  Enforces on `QuantumRoutingCertified`:
  - No custom axioms (`.axiomInfo`), no opaque constants (`.opaqueInfo`), no unsafe constants (`isUnsafe`).
  - Zero `Classical.choice` (`allowedAxioms := [`propext, `Quot.sound]`) with exact per-target axiom sets
    (8 targets strictly `[]`, 9 targets `[propext]`, 10 targets `[Quot.sound, propext]`).
  - Full kernel replay of all 619 local constants onto clean `Std` via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Strict B3+ cryptographic pinning: every one of the 27 target declarations must be a kernel `.thmInfo`
    whose canonical structural `(levelParams, Expr)` serialization matches its pinned FIPS 180-4 SHA-256 digest,
    AND every one of the 206 transitive local helper definitions, structures, constructors, recursors,
    projections, and proof obligations occurring in those theorem types must match its pinned canonical
    `(levelParams, type, value/ctors)` SHA-256 digest.

  Usage:
    lean --run CheckReplay.lean [--emit-canonical] <TargetDecl1> <TargetDecl2> ...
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

def localModules : List Name :=
  [`QuantumRoutingCertified]

def pinnedTargetAxioms : List (Name × List String) :=
  [ (`QuantumRoutingCertified.invisible_add_damping, ["propext"])
  , (`QuantumRoutingCertified.jointInvisible_add_feedback, ["propext"])
  , (`QuantumRoutingCertified.jointInvisible_add_port_damping, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.invisibleUpTo_eq_invisible_of_monic, ["propext"])
  , (`QuantumRoutingCertified.column_iff, ["propext"])
  , (`QuantumRoutingCertified.captureIsIdentity_iff, ["propext"])
  , (`QuantumRoutingCertified.captureIsIdentity_iff_finite_moments, ["propext"])
  , (`QuantumRoutingCertified.routingSpace_disjoint, [])
  , (`QuantumRoutingCertified.routingSpace_orthogonal_of_output_balance, [])
  , (`QuantumRoutingCertified.routes_iff_diagonal_and_no_cross, ["propext"])
  , (`QuantumRoutingCertified.route_from_balance, ["propext"])
  , (`QuantumRoutingCertified.bridge_multiport_dark_of_gen_orth, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.bridge_multiport_re_inner_gen, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.bridge_multiport_dissipative_nonpos, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.bridge_discrete_telescoping_balance, [])
  , (`QuantumRoutingCertified.gaussInt_modP_add, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.gaussInt_modP_mul, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.gaussInt_nonzero_of_modP_nonzero, ["propext"])
  , (`QuantumRoutingCertified.census_primes_i_square_valid, [])
  , (`QuantumRoutingCertified.rational_invariant_basis_sound, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.exceptional_n3_poly_identity, [])
  , (`QuantumRoutingCertified.poly_invariance_preserves_dark, [])
  , (`QuantumRoutingCertified.halfSplit_planted_shortcut_fails, [])
  , (`QuantumRoutingCertified.passive_copy_and_overlap_obstruction, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.positive_dimer_and_connected_path_controls, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.stepH0_16_eq_matVecInt, ["Quot.sound", "propext"])
  , (`QuantumRoutingCertified.balanced_splitter_n8_certified, [])
  ]

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`QuantumRoutingCertified.invisible_add_damping,
     "f41177813e8327803f4bf78f48e664dcbf2347343dd2f81b14b950f0eae7a23b")
  , (`QuantumRoutingCertified.jointInvisible_add_feedback,
     "5e234004cee6340ae82d58ab7e57f6350c14aa4dd6d395d4ff99cc57d8a5f1dd")
  , (`QuantumRoutingCertified.jointInvisible_add_port_damping,
     "cff92c7818633655b34f984de953cebadb21145d402b60f4463d6573ae2cd924")
  , (`QuantumRoutingCertified.invisibleUpTo_eq_invisible_of_monic,
     "b975126d50c62e7544c09971355a6816dc81639225a72d181bb5c15c145c484a")
  , (`QuantumRoutingCertified.column_iff,
     "ad933e32bb38d1d718333c53dd4c0d466185cdc8b052aa023bfa65b5e3176c92")
  , (`QuantumRoutingCertified.captureIsIdentity_iff,
     "b65259b631d25034d4c6c85e3587272693048719b2aaf76e7fc7439241974173")
  , (`QuantumRoutingCertified.captureIsIdentity_iff_finite_moments,
     "439805c9271a47b52d7b4101f8e9ee155c49bf1d0275f9349bb472e45f52821e")
  , (`QuantumRoutingCertified.routingSpace_disjoint,
     "1cb51f691722dbac1611e99f8132f07d9c56de9e92bd09a164de79d8325ce455")
  , (`QuantumRoutingCertified.routingSpace_orthogonal_of_output_balance,
     "27bd355fb54fad0f09c77f226b939a2f762fd7ab69a1b381f09409875495abbe")
  , (`QuantumRoutingCertified.routes_iff_diagonal_and_no_cross,
     "4920ffcad2b5ab7bccdeffa9318f696bddc83f565b714598678689f18528b8fa")
  , (`QuantumRoutingCertified.route_from_balance,
     "8cf7cc15c265becd43b696d2971b6f3343c37fcd6bb3bdd00c6a7538b8c43d46")
  , (`QuantumRoutingCertified.bridge_multiport_dark_of_gen_orth,
     "694ab64434775e30d321c96918ebf1d0daddb3b45e6c9cdff299b8bece685d42")
  , (`QuantumRoutingCertified.bridge_multiport_re_inner_gen,
     "68cb000e93c281b0e2c8955d1cf30d2f03af5c405d5025e93d717dd622be4bb4")
  , (`QuantumRoutingCertified.bridge_multiport_dissipative_nonpos,
     "93ec34b2936f908ca7d92082c3e22974b4686ff1d7320e3fb1abe2dd070a9d7a")
  , (`QuantumRoutingCertified.bridge_discrete_telescoping_balance,
     "c07b1357186288f8588a13a36b98c14fe479de96af665c2ee0f3bb71c8a19fdb")
  , (`QuantumRoutingCertified.gaussInt_modP_add,
     "e27a30f731f3e6adc50c0cd522360c498d1681cb0d2db76535171a1a466a4dea")
  , (`QuantumRoutingCertified.gaussInt_modP_mul,
     "c21fb69946feae1b79ecbb3212258254b05c826b68ba862d8d963e37e604c5fc")
  , (`QuantumRoutingCertified.gaussInt_nonzero_of_modP_nonzero,
     "3df7932c34971b506b582c359345f7e9e69fe066693fa0e9c93df5c422310cef")
  , (`QuantumRoutingCertified.census_primes_i_square_valid,
     "74ad3f216b1a857e7a595b8d8a9c86463ee2fb7432c650238e05edaf648d46fa")
  , (`QuantumRoutingCertified.rational_invariant_basis_sound,
     "b8e13a4e8eefc6814cd709f1958010065e27d7a218d0bd36c8b9fe6cb376f63b")
  , (`QuantumRoutingCertified.exceptional_n3_poly_identity,
     "40026b8e01da522b6cd7f0a8c6bd09be23cc3766e67e6e1201faeb63f3beec68")
  , (`QuantumRoutingCertified.poly_invariance_preserves_dark,
     "7edf79f290588298e0e514c3c2a3ca5549b097edacb3813d5c952b319e0f8279")
  , (`QuantumRoutingCertified.halfSplit_planted_shortcut_fails,
     "8a4d6313a38705233204dba41944229c7d7c9ee8f0b354a95c31e372d8565b31")
  , (`QuantumRoutingCertified.passive_copy_and_overlap_obstruction,
     "4cc02718a1f535939d418d9063b77ef563ba7d39de6ab71112cea664e58377cd")
  , (`QuantumRoutingCertified.positive_dimer_and_connected_path_controls,
     "86886afc44c447c4fbdbc98c3cdd8216b3fadd76e845cf6fa68c1a07ff6ded8b")
  , (`QuantumRoutingCertified.stepH0_16_eq_matVecInt,
     "c78b9af8788132946ee07031ad13e944839f3b060cbcd79e2c946592846e9875")
  , (`QuantumRoutingCertified.balanced_splitter_n8_certified,
     "16546994b749c240b5609d15b54583d34383dac0be6b4884ba07fefc5425d30e")
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`QuantumRoutingCertified.CaptureIsIdentity,
     "e01c1eab9b21ed6bdbf4a4416a86a1b83ee22efe525cf2433fc1b7cbed41ad3e")
  , (`QuantumRoutingCertified.CaptureModel,
     "1a701e26452c8ceaa086d6a9b83a314d1db5cf24b41d35cd4c32f14d942a78c9")
  , (`QuantumRoutingCertified.CaptureModel.bright,
     "b14f1b01be0313847121b20a6306973cda47ea218f16ae8c4f052b99825b7e53")
  , (`QuantumRoutingCertified.CaptureModel.mk,
     "9225d8bac02be2c0f7eed6f5d977d324e0188c1df80a484d4b3d1b35aa9e0ae7")
  , (`QuantumRoutingCertified.CaptureModel.normSq,
     "eac0ad4762c9c4b326f98f703e6b5d3375359ad13c34388019afdd370783fc0e")
  , (`QuantumRoutingCertified.CaptureModel.q,
     "b58b706d95a45675260db6e7ca2086ef3b19c54a617cd38537716817615895a4")
  , (`QuantumRoutingCertified.CommRingCore,
     "51cd58866d02dce821dbfd0312cea5bbba7a10e714470af7b9cd3277ad3b6424")
  , (`QuantumRoutingCertified.CommRingCore.add,
     "c7222bd3369d5bbcdf39c79e5b57a785d83cb00ed64b8ce953b575fa9cd3d68b")
  , (`QuantumRoutingCertified.CommRingCore.add_assoc,
     "e17d232b5f72d02d8d044a8e9dbbc28cadc95656cf6008986dab5c4cfeeebc99")
  , (`QuantumRoutingCertified.CommRingCore.add_comm,
     "423152816c6f6d6cda84d90789fd9db558412e12db3d0fe4203ceeb2ca03e7ac")
  , (`QuantumRoutingCertified.CommRingCore.add_neg_cancel,
     "951f267516dc446b0b00482053be84a60867c5b32ac8c9e3ee1d5fad2f07916e")
  , (`QuantumRoutingCertified.CommRingCore.add_zero,
     "9c8b02cff9a21d9cd801fb617fa581624f2b65110a3af61e26255eb9bd07e1e1")
  , (`QuantumRoutingCertified.CommRingCore.left_distrib,
     "b082288bfa946ff0b1a8bf8f764ee1c1a6f63ce25beb827e02bd977544389ffa")
  , (`QuantumRoutingCertified.CommRingCore.mk,
     "b9796322bb959928cd142fa317ab962077b967a6b53ce687f47fef8dcdb60618")
  , (`QuantumRoutingCertified.CommRingCore.mul,
     "604182b17cd3e2ac04599332520f702482df552c51f8a799c295a0f2e0c78043")
  , (`QuantumRoutingCertified.CommRingCore.mul_assoc,
     "725ec13f0f6802e8d3f8a85a4cd3ffbaf2212aa0cf5ddebf3ef1fdbb8e5e1d3e")
  , (`QuantumRoutingCertified.CommRingCore.mul_comm,
     "37c67dfcf8e402848aa366f2eb228131acccf5d37043604450a8a79204c616c2")
  , (`QuantumRoutingCertified.CommRingCore.mul_neg,
     "758e62db8576171941a935ac582252f49452cac4fba51260660c286a2739c7a5")
  , (`QuantumRoutingCertified.CommRingCore.mul_zero,
     "7566cd1922bfabe04b4ec7f50caf07aa157e8d0186ba5248e18d1a4ed44cebc9")
  , (`QuantumRoutingCertified.CommRingCore.neg,
     "155a2ff0e6830f02f2de4ea0c9ef71646d1a4f8e696878339eee34a3bd27796d")
  , (`QuantumRoutingCertified.CommRingCore.neg_add,
     "9cf7da5e1ac9ea75e0b0ccd97229b8bcbea1a928a3985f2ac864689c190788d6")
  , (`QuantumRoutingCertified.CommRingCore.neg_add_cancel,
     "4f7e3c9358a20da299017169ceae730f223b8c5279052e67cf04651119c66351")
  , (`QuantumRoutingCertified.CommRingCore.neg_eq_of_add_eq_zero,
     "8cbec93be3bb400db02728d2b5c83993ef9c44bcf9616a132ecfc1437b9b5f52")
  , (`QuantumRoutingCertified.CommRingCore.neg_mul,
     "713897dc5b4bc679deaed20910a410aedf2943ac3426ead5f466b9e11089aa4a")
  , (`QuantumRoutingCertified.CommRingCore.neg_zero,
     "ee9ae9868febce01ef045b46969614e5a7efdec5b37a93f571ba1e2ceb867425")
  , (`QuantumRoutingCertified.CommRingCore.one,
     "8a4d57281c0fd39d73ecd7f7666bf8148491abddf9b8edb33a57b70c335c1408")
  , (`QuantumRoutingCertified.CommRingCore.one_mul,
     "ad2461fc5ec79e8cf5e2f9f9a00d587a8321346596cbbac1c00f0c3dd36595a6")
  , (`QuantumRoutingCertified.CommRingCore.right_distrib,
     "3858c2728c9cf059a7a5f65a1d8f8f4237116c764852cf8728416ee44d81f254")
  , (`QuantumRoutingCertified.CommRingCore.sub,
     "1a9cddcf21aefea767e763ded609a9482c0d5a8fa9ca4b6151c5ef529e92fe0e")
  , (`QuantumRoutingCertified.CommRingCore.zero,
     "9dde99d96e3a31abd02d444513a6545517643df1046dc456333dbfc49f75872e")
  , (`QuantumRoutingCertified.CommRingCore.zero_add,
     "6e41c881eb7c07a9e3aefede294a2f0b95b13759648cff2f9989f1ff8dfbd7ea")
  , (`QuantumRoutingCertified.CommRingCore.zero_mul,
     "95a7e38a79ba9d867e6253594b821b3aab9d5442b09be7fb4faea4114ffd87a6")
  , (`QuantumRoutingCertified.ComplexInnerCore,
     "85b6df1624bd08ab34056f9f5386c205a77d01c45d5241023ebb2ee11059b5a0")
  , (`QuantumRoutingCertified.ComplexInnerCore.inner,
     "2624ef43070dcf74555d8326f6d59bba31672ccdece1bc42f969970ec07570e7")
  , (`QuantumRoutingCertified.ComplexInnerCore.mk,
     "d283779d589ce639d8494abb51f3e461a78034f0213cadf84d1dfa9474a2df9c")
  , (`QuantumRoutingCertified.ComplexPair,
     "288ca010eea3e6130c9abe8ac56829a89df2558065d38351c6e095a877ea260d")
  , (`QuantumRoutingCertified.ComplexPair.add,
     "a3ea2c8187b8409fe7ad12892f4a7c223ba48b43c0f2138e338e43b387105e92")
  , (`QuantumRoutingCertified.ComplexPair.casesOn,
     "ed299006616b075be8c5907ff9b3da93fe97fa8cd117504c265b3b1b2d49cf8e")
  , (`QuantumRoutingCertified.ComplexPair.conj,
     "02baa1cb8e995c568ce1412a71f02a8e8d2315dec9d0c6e8d1b0b32bab2d0522")
  , (`QuantumRoutingCertified.ComplexPair.im,
     "4da477834aa43953378673c154ec7efb38b309be1a4b0a6e87ae5dae7b790a69")
  , (`QuantumRoutingCertified.ComplexPair.mk,
     "2a168d8e85ee61f716f9e680238c8d9903c698f4a77dc8ace9d056c975ff5457")
  , (`QuantumRoutingCertified.ComplexPair.mul,
     "8f457601a91272b4d4a406f7615efc4832333dbdfb71ddd06f0bb248e96a0745")
  , (`QuantumRoutingCertified.ComplexPair.neg,
     "b16babb86c7a5de72653e637f95f9ad22fa249d6893d8a9655d5d6b00f3cf892")
  , (`QuantumRoutingCertified.ComplexPair.negImagI,
     "6454dab25479ba5c68f15848e34d43cf1a96f5713fb0af86f095bd77d02e85f3")
  , (`QuantumRoutingCertified.ComplexPair.normSq,
     "26eb9e96aafbf616eefc84697d62dcfad991294133f0730f3fb4424819880333")
  , (`QuantumRoutingCertified.ComplexPair.ofReal,
     "7c0bbed9810e3134028667264c5af1e305423bb754103426d3d8b021ff486bf9")
  , (`QuantumRoutingCertified.ComplexPair.one,
     "48f62ebfc5c4bd1e51b2a97aa8f75f109b4b75f8115fc5707343f6073de06493")
  , (`QuantumRoutingCertified.ComplexPair.powC,
     "edcfc88bf4807fedb0b457579a18d8a5e87879bf72478339748afb76be7aa2f1")
  , (`QuantumRoutingCertified.ComplexPair.powC._f,
     "85613c31ec2a2d3d24ee983663686720fbc23d0acd44e9c560c0ea6921dcadb3")
  , (`QuantumRoutingCertified.ComplexPair.powC.match_1,
     "027cdaa80309951fc2570eb26cbfa000e0e3141028cbcd877ab84fbc40bbef1b")
  , (`QuantumRoutingCertified.ComplexPair.re,
     "3f672960264797b99f012786c87dee603376d4c7a86333d06e65f14289c62dd1")
  , (`QuantumRoutingCertified.ComplexPair.rec,
     "073ec9f2169790167cf1e55d2a202b709e77935dca1093da49a97c4e5fe0bc4e")
  , (`QuantumRoutingCertified.ComplexPair.ringCore,
     "131942a58f5dc5ccdee4697e6179f06ab0c8d2208cf226c8e063b606323a8725")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_1,
     "9573b0fd1cf1ce9cbabaea5069a222cb0d2d7cc302176d4643220244de3cbee4")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_2,
     "d4e8420dc395443f6ba145e4c3887f3e1e53957aeb206494a19d46452927153e")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_3,
     "ab1240637b7fafb1cb80ee74f0d6ca04340067b1d6d61a5d852951f6da809778")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_4,
     "4800e7321956d5b2f3d3d6d403c6a1727d60f9d26eff6aec329b09132d3a525e")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_5,
     "a934f5e82247f1ec7d48209873e507e4b2d3a8366d0f33f79b03a3d1cced7b19")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_6,
     "9851bc092e6a1e90978d482169618e03ced7862bc348988a775600c2af78b062")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_7,
     "f8bfcf1c6465c61bfd34fa75e42b281d2a3dee1084652d219e7a845c4f791bd8")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_8,
     "53f4b0a5d8c6daf859820acb33d4e9350d853489371d1de00d5788d67e604973")
  , (`QuantumRoutingCertified.ComplexPair.ringCore._proof_9,
     "42bfa3972c6883bfca0d2ec3497a8b470fca876b29d457251f740d6163e35f44")
  , (`QuantumRoutingCertified.ComplexPair.zero,
     "573f9aeb613051ef0f08d00aecba55f2b59c288d2ce371ae129d7d9a011965c1")
  , (`QuantumRoutingCertified.GaussInt,
     "9fcdd111c887dad0f7c0dcefe2edfdbac6f7651a71795aaada63f4d6902c58d1")
  , (`QuantumRoutingCertified.H0_n3_untwisted,
     "c1e67e3a6102192e9abb4664efa5d2457dfceee66ee5097de2013f458775e3fd")
  , (`QuantumRoutingCertified.H0_n8_twisted,
     "fa76cd38763f141a847bbbe5405897e5ee4bcad978d36ebba2598fa7ad21c75a")
  , (`QuantumRoutingCertified.HC_n3_cut123,
     "61b1b632fb228a3fe727d3c1c10e5684cb818664535a321071b68a48f6193064")
  , (`QuantumRoutingCertified.HC_n8_twisted_key2,
     "ed82041bfa295d8abb31ad87856027f0d04da56ca09d9529992e0ddd307969d8")
  , (`QuantumRoutingCertified.H_two_dimer,
     "985cc782693a4e8124554ab1fd36e59fa1d460b899ea21d2bafa3bf625ab4b23")
  , (`QuantumRoutingCertified.InRoutingSpace,
     "dcf0691ff7a2711bde152a8b1a274e2da288df65eaaecd69ec1b15a570c5485c")
  , (`QuantumRoutingCertified.InWrongPortKernel,
     "bc9789bf6f7326b707e2cc48fca3e77dd3e16703d121388d71357f48bc6202be")
  , (`QuantumRoutingCertified.IsInvisible,
     "d4bc9523800056aea26bc2870a8f9e5949bf8eac129d280e48177b26c8c896da")
  , (`QuantumRoutingCertified.IsInvisibleUpTo,
     "885309c0ec61c750344c4e95ed3753b2f85b6e9c20f2ef9e3fe979cce2e26985")
  , (`QuantumRoutingCertified.IsJointInvisible,
     "f0a13b927ddd0b96a4fc37e63767bc49eda25ae550008d80f4d6a7b04718c59a")
  , (`QuantumRoutingCertified.LinEndCore,
     "4aeb769c03a62ac37f743b1df5ea076424df99e0538dffc3dfa5debed97ba704")
  , (`QuantumRoutingCertified.LinFuncCore,
     "8add324b523c1b642f647773af6520ea2af2b296133d02cf470e5bad731d39b6")
  , (`QuantumRoutingCertified.LinFuncCore.apply,
     "e3ed6ca1b127de2f95121b9d4c178bcdd513a34af3450c0bdedf15eda276e68f")
  , (`QuantumRoutingCertified.LinFuncCore.map_add,
     "444edde98fb893605080ec30011f35a66c161907da00f9808ef7f83672d0375c")
  , (`QuantumRoutingCertified.LinFuncCore.map_smul,
     "895e447289e0d03117fc4b7d71c849bf7eadf0fe100d632e8c27333b2f65f49d")
  , (`QuantumRoutingCertified.LinFuncCore.map_zero,
     "7e1d66469b798f6138d0dd79517d7c53ff031b7e2f5fc6475d03d5f82a46b66d")
  , (`QuantumRoutingCertified.LinFuncCore.mk,
     "ed2468ed54eedeffa7277fc781cd2be44e3610d99a4c4d4e0eb4a590483fda2d")
  , (`QuantumRoutingCertified.LinMapCore,
     "fb9e4f4d35d30f1e17207f881f4af08e523e86b4c68f3dd3288ccc85290649e0")
  , (`QuantumRoutingCertified.LinMapCore.apply,
     "1a545c1cc520ea489caca34805f75fc737269214d651e5993be56371004d467d")
  , (`QuantumRoutingCertified.LinMapCore.map_add,
     "95b6e6eb270b21dc5589afbc2666fcfa5e4679999cec87be528fb9296a1137d3")
  , (`QuantumRoutingCertified.LinMapCore.map_smul,
     "b5331b3f8b5f944c65fdf79363a4d283b28990695013a6d9447c04969fab4e71")
  , (`QuantumRoutingCertified.LinMapCore.map_zero,
     "4a545e4e5ab9f13c7b71dd62a1e464eec51f0ed14988bbc933780a826f451f7b")
  , (`QuantumRoutingCertified.LinMapCore.mk,
     "89520d7a93981c52c418452f7365c85e5bff988f971a9689ac09a77245e04730")
  , (`QuantumRoutingCertified.LinearSpaceCore,
     "09f9083e9e3a56cafa9ab098185c1abbbbe4d9ccb0cf9bd2fef4126c9db25e3f")
  , (`QuantumRoutingCertified.LinearSpaceCore.add,
     "47407d091d51e36f9de91c61c9c2bf8cbd41461dbd3205f24128161780bf7698")
  , (`QuantumRoutingCertified.LinearSpaceCore.add_assoc,
     "83348829302d2285e8cb7a13d90194ee9eccc4cc5af831dd2039e7d450c9901d")
  , (`QuantumRoutingCertified.LinearSpaceCore.add_comm,
     "ca83d63c101a8069e3102e0b166f8d85bcb4c44b06ea0fc9d93a5505995eeecc")
  , (`QuantumRoutingCertified.LinearSpaceCore.add_neg_cancel,
     "3e8d67c2d3b62dca5dda56d6234480b571c21ef8ddf41c30d7057ae81e793a6e")
  , (`QuantumRoutingCertified.LinearSpaceCore.add_smul,
     "f92be4b9bd3e8cdd85263e33452e1ff384a4c231d2c9a105824f28f784e79886")
  , (`QuantumRoutingCertified.LinearSpaceCore.add_zero,
     "9e19a4fe7f563f636ac33b5e066a403e5f160726ed29c575a13a4c4a8099ad5b")
  , (`QuantumRoutingCertified.LinearSpaceCore.mk,
     "703cb06e42a59f4f321b805b1772ea758ec44275f5ce3266373f2d661acdf4df")
  , (`QuantumRoutingCertified.LinearSpaceCore.mul_smul,
     "54236bc46f49eaf04c9e65bcc16dc73bd9772669fee9307c32e8fc78f2c0d1cc")
  , (`QuantumRoutingCertified.LinearSpaceCore.neg,
     "7ca8721d4b518fae795c8db9f0600e5c1cf95bb71c1d9cab320bbe0da5ef8eb4")
  , (`QuantumRoutingCertified.LinearSpaceCore.neg_add_cancel,
     "a7098233228420aeba10558310a9cad1fac7cc123bd2bde44292c72368e6645a")
  , (`QuantumRoutingCertified.LinearSpaceCore.neg_eq_of_add_eq_zero,
     "4cf939103d3486178a57cfc49063bebc695a94b1f6805225618f683cf70e91b9")
  , (`QuantumRoutingCertified.LinearSpaceCore.neg_zero,
     "596f47baf838fbe6ff64f5d879e9305a272713e966c82b86ddeecc01d748a95f")
  , (`QuantumRoutingCertified.LinearSpaceCore.smul,
     "7327b917672c3f9b0282c987dae0c083ca6d79c717bbd08c62e358379080daac")
  , (`QuantumRoutingCertified.LinearSpaceCore.smul_add,
     "cd1f340ad920a0ce3b908be20f141b80b97180855339534d9846bf3c187dece7")
  , (`QuantumRoutingCertified.LinearSpaceCore.smul_neg,
     "cda3ae8ce233d353a4e9b3e2ded5ccd299bdf201f1952d8de25c95869902e492")
  , (`QuantumRoutingCertified.LinearSpaceCore.smul_zero,
     "81383680b4b004929d85733524d3f8b9e77f536dc9588cabcd830700464b8335")
  , (`QuantumRoutingCertified.LinearSpaceCore.sub,
     "c2f4bb547b4b0b510f2d0fdab94ea20ff4146068bebbd987f69af69f29a5a7c5")
  , (`QuantumRoutingCertified.LinearSpaceCore.sub_zero,
     "a44a1c813f060c169ae3a28a1fccf083cf286b31713937f4a7ce693e19b1d993")
  , (`QuantumRoutingCertified.LinearSpaceCore.zero,
     "1b847cfc3d0380ae438c4e60a1f5d9d3c716cbc87f32df489f3e8d4f5c39bebd")
  , (`QuantumRoutingCertified.LinearSpaceCore.zero_add,
     "e83f446afe80b7e9d98bed4c4b0a77733b461ff4d9c8014855b8f80bede8f473")
  , (`QuantumRoutingCertified.LinearSpaceCore.zero_smul,
     "1c387cddf044de07e7738dcae041e89b64e11079a283ab769bd7ed10e421ce4f")
  , (`QuantumRoutingCertified.MatInt,
     "d69b702b384dfe2b1e8e7ef4399a9a2fbc56574de2d63bc4c29dc82bbc4ac65c")
  , (`QuantumRoutingCertified.MatrixRoutes,
     "c0c85a8a24efc344dfc54677593f2e3d6c4da358ce04d90e1e3844ff3620709d")
  , (`QuantumRoutingCertified.OrderedCommRingCore,
     "f3723a675dfbcb445da9c29d14c8206e789118fba54a83c1cba96582102414dc")
  , (`QuantumRoutingCertified.OrderedCommRingCore.le,
     "332d9d787e254807c59c797c5621fd409c9a9896590e7a94f724ef99e9c1322d")
  , (`QuantumRoutingCertified.OrderedCommRingCore.mk,
     "56a5102a12136ce960d1692cb2b2fc7ed6bc0eb8c1062eee287eb4fb2862c0b5")
  , (`QuantumRoutingCertified.OrderedCommRingCore.toCommRingCore,
     "95b833e384d143e0b55edab8e77a748c3bb398571dab375d7bd708b160a06bd1")
  , (`QuantumRoutingCertified.SatisfiesMonicPoly,
     "2aaa070d65cb9eade28761be9700a7cffffc2b7b3f9490e3c21cda5cd356e71a")
  , (`QuantumRoutingCertified.Vec16,
     "864bdf49f15d29164e061815e53260c0df0b10035e284debac4edb2aa9a2c592")
  , (`QuantumRoutingCertified.Vec16.mk,
     "366377c6353bd8e3de0e79c72368838dc16a79b3effd39eeca49886669b41596")
  , (`QuantumRoutingCertified.Vec16.v0,
     "f8ffb8e14457fa7addf1411c10dddb9b362abf95638524561972927ad6b9c783")
  , (`QuantumRoutingCertified.Vec16.v1,
     "b291daf63e99771d751763e8d44ebeb25825e391b87736b432b382f384b3b9de")
  , (`QuantumRoutingCertified.Vec16.v10,
     "fc1c94115af46a62d03bacfee9db07fdf8b1a16654e4b186de7506375f26e68a")
  , (`QuantumRoutingCertified.Vec16.v11,
     "098cc7371963c08f74b107825d2d387359f41f4531b0a8497d274cece9b020ed")
  , (`QuantumRoutingCertified.Vec16.v12,
     "fd6f676d431e142fec3e2d0486b077591677112b7f97a9bb436b1fb0863549bc")
  , (`QuantumRoutingCertified.Vec16.v13,
     "521f405c5b8578d4ddbc6a9c8a1ad85252837a7b91ec105623739b787ab755c6")
  , (`QuantumRoutingCertified.Vec16.v14,
     "95eb160ec47d5f7d1b8bae1a3a17d92e83e6d8514043cab1a74ae857eb009829")
  , (`QuantumRoutingCertified.Vec16.v15,
     "8e515587c9de352c731d4facc85d78e3a18bd0c456eb8b79e0aa4f4eee87996c")
  , (`QuantumRoutingCertified.Vec16.v2,
     "0bfae79434baae2367599757e86525f94eb4c2e0764dec7dc7047819322a9228")
  , (`QuantumRoutingCertified.Vec16.v3,
     "4f4ffe94cc1df878d229eb1f95798d815342a80a2f982ee1082e7813dd1d5298")
  , (`QuantumRoutingCertified.Vec16.v4,
     "0853a8bf38f95312708baaed797e38698c6611ba1a695a4b2edbd990366dfd30")
  , (`QuantumRoutingCertified.Vec16.v5,
     "ab90f2bfed4b5ccd58a2d94fd23e216b07b188c97a7fe14fec8eb9feb002a0a0")
  , (`QuantumRoutingCertified.Vec16.v6,
     "7575cf4dd3a75756f5f0ae3d9311a699b41845e68e54addb32142e216f6b659e")
  , (`QuantumRoutingCertified.Vec16.v7,
     "66c9b93bdd4fa0b67a98c633f59775ca59222f49c403029ac9905e0ecd9c1491")
  , (`QuantumRoutingCertified.Vec16.v8,
     "6eafc3f3011663acf3ada0c5e4392cfb58e91e75c833a70661738c7c0bfc0792")
  , (`QuantumRoutingCertified.Vec16.v9,
     "5c5460950edc69c63073fa07f5635bfcb5c8c679f3a4e8616814589206e00bfd")
  , (`QuantumRoutingCertified.det3Gauss,
     "beb93e4746734b992f0daaa9f7c6d5705480ef841d0113467e9d0b4a8186fba8")
  , (`QuantumRoutingCertified.endAdd,
     "bb408ddaa54b0783a9f8bbb54200b72f519d2a850a3c01bc125382582576902a")
  , (`QuantumRoutingCertified.endAdd._proof_1,
     "86731f65097799f2e231bdac84f46da12c77d8e1bc34feb16bdfe084be50f053")
  , (`QuantumRoutingCertified.endAdd._proof_2,
     "eae4fc63fb9dd6504e70f3571a5694d2f040fab0b3047958c4861c340e8cbe8b")
  , (`QuantumRoutingCertified.endAdd._proof_3,
     "206f42fb970b998c0394fa0e3f9c866d7e04a672377d71988adda598b6a543f2")
  , (`QuantumRoutingCertified.endSub,
     "1d0546b81570b30e9fca244a16480333b8abd9976b5b2bf725299a7c45e4a50c")
  , (`QuantumRoutingCertified.endSub._proof_1,
     "7801ff2c271a3e58e0a49473205e56a8775e3d6809d40263030d207e464a63e2")
  , (`QuantumRoutingCertified.endSub._proof_2,
     "05ec037ecd914ac7b63a10c1e2ebd6054d501c7ee64098348e67e00928beccd1")
  , (`QuantumRoutingCertified.endSub._proof_3,
     "0344f37451adc6381869edf89cb331ea87cf2a7a66f3ab8264ef5c1fd383a1ed")
  , (`QuantumRoutingCertified.evalModP,
     "21423f4b6adf80742ac71ed51f341ceec9e4a0781be06e90aeb39a62e40e5bb4")
  , (`QuantumRoutingCertified.finSumInt,
     "1c872d10cc55c90ec785c4dffde5b091ed42152eee6bf52622ce216ce5e176f5")
  , (`QuantumRoutingCertified.finSumInt._f,
     "4c86259c4490fbd0e82512fc3208e2697c4551cc06fe59702a23d2fbd29f4a5c")
  , (`QuantumRoutingCertified.finSumInt.match_1,
     "3d3ed78b2c373e17211c9abaca078309bc79cebe0d574638fb4d2a84793cc3b4")
  , (`QuantumRoutingCertified.finSumR,
     "3aa59352d04f726062b4f4b233638817de4de1dd0d2c419dead2d7e013f62819")
  , (`QuantumRoutingCertified.finSumR._f,
     "59f336af65742ee5f9e2106cb60489817531f86a1bdba2907070eb7d843488ee")
  , (`QuantumRoutingCertified.finSumR._proof_1,
     "9de9f8d93b30ab075eda26a916b5338a263eea7718daeda5a3a12779559c5af9")
  , (`QuantumRoutingCertified.finSumR.match_1,
     "96c60fc0a17c8b46f3a793433e7d7c0d087952334ad3c78de4d00a7e77d87c87")
  , (`QuantumRoutingCertified.finSumV,
     "54bba28ea13b577b4895711f770d422ba34d1f8e49b7cde6e54d93bcdf25ccf1")
  , (`QuantumRoutingCertified.finSumV._f,
     "e6544059334d9e674c60b7766907c7ece24bf760f46686152835ba9a60a0c21a")
  , (`QuantumRoutingCertified.finSumV_zero,
     "d116958fa72413eaa35e42b21079c0179163ebe088fc8f4900b3c0b04ef34e74")
  , (`QuantumRoutingCertified.finSumV_zero._f,
     "b6bd12231f1d2199967cc2899e1dcfba3a4d5afeca021e0a7dd2d2094a374d7d")
  , (`QuantumRoutingCertified.finSumV_zero.match_1_1,
     "191c81937d5b76129278f2c55b563a290c961a23f90b551f5d48fc0745c789f2")
  , (`QuantumRoutingCertified.gAdd,
     "f1ac1a72f73e5313d393f0263ca19e4eb49e012cb1479d77ef7f728f7b28c86d")
  , (`QuantumRoutingCertified.gMul,
     "f9f2aeca7de4a3ac7c3ea14f680f43e5b7677f4eadeb1f51a7002223cc375608")
  , (`QuantumRoutingCertified.gOne,
     "0c249f7e04b6f308e76cf5e9870ad4d44c7b8051b57ae585fbfd2d0a3a27eb0e")
  , (`QuantumRoutingCertified.gSub,
     "1b8e6dd3dc7f92d56beb50346041bbb89935a6035b55336b6b55d8708b1233f8")
  , (`QuantumRoutingCertified.gZero,
     "8bb6737426abbbb2950611a57e4db1e7cd60a35f38d054c781cce455652ce195")
  , (`QuantumRoutingCertified.halfSplitScaledQ,
     "ac6c3b731d80a864b6f89300ab1badbc10bc335f6a8266353743328774e8179d")
  , (`QuantumRoutingCertified.intOrderedRingCore,
     "103e0f769af9f90c0f19f3e3cbc7871a57ea5e43a53f64fa20733b4b55cbee90")
  , (`QuantumRoutingCertified.intOrderedRingCore._proof_1,
     "ceb6e6801a6c538c2c35b25f4ef1c9cf36da892e4a48d3b558618abb0deb77cd")
  , (`QuantumRoutingCertified.intOrderedRingCore._proof_2,
     "0e557560dc21cfd1674af0bab69ee72050bf45db8e5ba7f3a146b08244ec0af4")
  , (`QuantumRoutingCertified.intOrderedRingCore._proof_3,
     "04b106b6aa6ccbabb740b5dc937557ba3025fe8bdefc0878544a47e95d6f622b")
  , (`QuantumRoutingCertified.intOrderedRingCore._proof_4,
     "5af46e78a38330f5141b8aca996f5112e35a3ffbffa890280e429b6ca724d3f3")
  , (`QuantumRoutingCertified.intOrderedRingCore._proof_5,
     "c3e42791c61911e5790ad29b950a3d1834a6f45522b9d8726341fb711e650a96")
  , (`QuantumRoutingCertified.intRingCore,
     "e891527a887e525bc6315c2950d5effb71c805a4f75b3e4b9d0d396306ef581e")
  , (`QuantumRoutingCertified.int_sq_nonneg,
     "3ff114fbae480d6fb0716dc9515b414dca763c0ffac9ce5f773473cbd46a6c2e")
  , (`QuantumRoutingCertified.int_sq_nonneg._proof_1_1,
     "5f7a8979f5576b89af1ad5df2ffab15395cd1821b0ba0cb04b8c9cac7f828b11")
  , (`QuantumRoutingCertified.iterEnd,
     "fd75743f4a6e459a452f21e8d205786b80dc48dfe23070e989ba7c865008e278")
  , (`QuantumRoutingCertified.iterEnd._f,
     "d4f2c01b712f2dc27e901a538609c192d146132efdc63e99b9dd5fe8f42748cc")
  , (`QuantumRoutingCertified.iterEnd.match_1,
     "9953ac5177f00043444f2a0da5e77008824a3d77bb30f98519c89b1d4936d7e4")
  , (`QuantumRoutingCertified.matEyeInt,
     "d8da1d1c531e4b01353ee6885b1fd1ad3f4cf58af53be6564ecf649d10a5ed2c")
  , (`QuantumRoutingCertified.matMulInt,
     "ac42c956b7a13b08f84dc5a66535ded3088f562c7d1f4059881b7bd87c3b4625")
  , (`QuantumRoutingCertified.matPowVecInt,
     "bef919ae5ae55164a57171147b5f7d29560b9482d01f4f0b3cd712a8ce7f2716")
  , (`QuantumRoutingCertified.matPowVecInt._f,
     "10882e31de5ad0215596058d8fafdd538ab109a84c08280dc79fefd53a151896")
  , (`QuantumRoutingCertified.matPowVecInt.match_1,
     "49684e4bd8535bb60deccd54a36837c68071877869417f5050959ab2aafb4c7f")
  , (`QuantumRoutingCertified.matVecInt,
     "dc58822a69bcd30185cb6f81c02b570ce6ed0284a731c9596bc842d8661d2c13")
  , (`QuantumRoutingCertified.multiPortDampingEnd,
     "851172d75ca9646752ef5632da4b23df3f20217d6cbf3eef141712da070c9e0f")
  , (`QuantumRoutingCertified.multiPortDampingEnd._proof_1,
     "77a5c277eb38a5e79b9f83c4a65988a091503dbc5916c2cb180c70430419c1fe")
  , (`QuantumRoutingCertified.multiPortDampingEnd._proof_2,
     "785a9b27be9766100656c9839e3ffdcd7418260c4fbbd383aa4f2c4b4af01858")
  , (`QuantumRoutingCertified.multiPortDampingEnd._proof_3,
     "842673f1db7eacf52fec339136a851a9948dbae9b5bd87b1648b821d23a05a33")
  , (`QuantumRoutingCertified.powStepH0_16,
     "b34fd984066a716b917c374ce45b53b61dae974258fd9a549d1b1507e2d6ca6d")
  , (`QuantumRoutingCertified.powStepH0_16._f,
     "38c3ed9f9fb65bfc67b97fe7924fc49f1b6d248db3bc1c943655ffb57cbf1a87")
  , (`QuantumRoutingCertified.powStepH0_16.match_1,
     "bf05c9d11fd6675c621e602774ff559ac57f96e603ed619f21d7e027b55f79cf")
  , (`QuantumRoutingCertified.railSwap16,
     "3a37586258b550dbbcb5cdba3f5d8288df1df487dcfe69b56bf67275662f3e24")
  , (`QuantumRoutingCertified.railSwap16._proof_1,
     "c71c90071d769aeffd94f176b0f212c3576dbb2d4a5c7f499c6d30fad20cfabe")
  , (`QuantumRoutingCertified.rankOneEnd,
     "4f2eacc44c3cdd06994e7c7f1aed22d8a1fb3de380a50587a799cef270943c03")
  , (`QuantumRoutingCertified.rankOneEnd._proof_1,
     "09d412d2ccf28cfd8bd9c0a0469adeab81ffcd1ae620de92d4840b3fbb0291e6")
  , (`QuantumRoutingCertified.rankOneEnd._proof_2,
     "3768ed14ae7a51e358027fc96418b79ba9386f4b0971f65d35a6f4e6423a7c5d")
  , (`QuantumRoutingCertified.rankOneEnd._proof_3,
     "69f83fb3c787c5a5493e3c859ca439366435e089d5eff74298a7caba34349c9c")
  , (`QuantumRoutingCertified.scaledMultiPortGen,
     "35c6e0011ad79e7832b3b0925709b9c25e5a6fb929613243af85cbdbecfc9db4")
  , (`QuantumRoutingCertified.scaledMultiPortGen._proof_1,
     "41d42d4079162ee98138f05a66a7ce2f2469186258659a41f4d93f59171de6ec")
  , (`QuantumRoutingCertified.scaledMultiPortGen._proof_2,
     "85a711c3f5f7e4ce37e9a0d8d6d17172377754858f944043dda933b3b88f482a")
  , (`QuantumRoutingCertified.scaledMultiPortGen._proof_3,
     "5c3834c1c6640a4052fe078761072fa9664484b1ac19e0daefd2a4da6d69f385")
  , (`QuantumRoutingCertified.splitterX0,
     "fbd22d94286b3201f4959af589e2968983a2d5b76638d9a2f2c7d97f0df74094")
  , (`QuantumRoutingCertified.splitterX0Vec,
     "61d21c2a9281cfa05b39d2f1b434f7d9328bcbab242df7bef187a4d03f2d48b1")
  , (`QuantumRoutingCertified.splitterX1,
     "5fe0a1c37bb90447e907a0d00bdab208c1eb9421cb3102e05b3b3c1f64584ee6")
  , (`QuantumRoutingCertified.splitterX1Vec,
     "700c9643abe169f9f1f35f0a38399bb0e7659f0ce73877248315f11bfa403b3e")
  , (`QuantumRoutingCertified.stepAccum,
     "88d74a712bf9d06860027f9cd4585f040fac26cc5bba717573a9a43bdb62342a")
  , (`QuantumRoutingCertified.stepAccum._f,
     "973782b0de483c01e379dfbe26554c99f15b0317c4e6e99ccd175defa5c4442a")
  , (`QuantumRoutingCertified.stepH0_16,
     "f0b6366cf0d5dbfeb5b85a68b2db6f246455e911c7721a3a71bb8e401e1b15b6")
  , (`QuantumRoutingCertified.vecAt16,
     "5eeede38750efcd33ab9e992a911a11aa77e750d62e926e74ab59ac4fb5b71a5")
  , (`QuantumRoutingCertified.vecAt16.match_1,
     "9ea183846e1e19d71e97dc494fb615bb44861afd6be35a58fd143c25b3067c7c")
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

  let (emitCanonical, declStrs) :=
    match args with
    | "--emit-canonical" :: tl => (true, tl)
    | other => (false, other)

  if declStrs.isEmpty then
    IO.eprintln "Usage: lean --run CheckReplay.lean [--emit-canonical] <Decl1> [Decl2 ...]"
    IO.Process.exit 2

  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `QuantumRoutingCertified }] {} (trustLevel := 0)

  let mut allNewConsts : Std.HashMap Name ConstantInfo := {}
  let mut localSet : Std.HashSet Name := {}
  let mut constCount : Nat := 0
  for modName in localModules do
    let some modIdx := env.getModuleIdx? modName
      | throw <| IO.userError s!"Module {modName} not found in imported environment"
    let modData := env.header.moduleData[modIdx.toNat]!
    for cName in modData.constNames do
      match env.find? cName with
      | none =>
        throw <| IO.userError s!"Constant {cName} listed in module data for {modName} but missing from env"
      | some cinfo =>
        if cinfo.isUnsafe then
          throw <| IO.userError s!"REJECTED: unsafe constant {cName} in {modName}"
        match cinfo with
        | .axiomInfo _ =>
          throw <| IO.userError s!"REJECTED: custom axiom {cName} in {modName}"
        | .opaqueInfo _ =>
          throw <| IO.userError s!"REJECTED: opaque constant {cName} in {modName}"
        | _ => pure ()
        allNewConsts := allNewConsts.insert cName cinfo
        localSet := localSet.insert cName
        constCount := constCount + 1

  let baseEnv ← importModules #[{ module := `Std }] {} (trustLevel := 0)
  let replayedKEnv ← Kernel.Environment.replay allNewConsts baseEnv.toKernelEnv

  let mut targetPinMap : Std.HashMap Name String := {}
  for (n, h) in pinnedTargetTypeHashes do
    targetPinMap := targetPinMap.insert n h
  let mut targetAxMap : Std.HashMap Name (List String) := {}
  for (n, ax) in pinnedTargetAxioms do
    targetAxMap := targetAxMap.insert n ax
  let mut helperPinMap : Std.HashMap Name String := {}
  for (n, h) in pinnedHelperDefHashes do
    helperPinMap := helperPinMap.insert n h

  let mut classicalCount : Nat := 0
  let mut typeRootDeps : List Name := []
  for dStr in declStrs do
    let dName := dStr.toName
    let some expectedHash := targetPinMap.get? dName
      | throw <| IO.userError s!"REJECTED: unpinned target declaration {dName}"
    let some expectedAxs := targetAxMap.get? dName
      | throw <| IO.userError s!"REJECTED: target declaration {dName} missing expected axiom profile"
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
    let axSorted := (axs.toList.map toString).mergeSort (fun a b => a < b)
    if axSorted != expectedAxs then
      throw <| IO.userError
        s!"REJECTED: axiom set mismatch on {dName} (got {axSorted}, expected {expectedAxs})"
    IO.println s!"  DECL_OK {dName} axioms=[{String.intercalate ", " axSorted}] type_sha256={actualHash}"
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

  IO.println s!"KERNEL_REPLAY_OK modules=1 constants={constCount} targets={declStrs.length} pinnedTypes={declStrs.length} pinnedHelpers={helperDeps.length} classicalChoice={classicalCount} trustLevel=0"
