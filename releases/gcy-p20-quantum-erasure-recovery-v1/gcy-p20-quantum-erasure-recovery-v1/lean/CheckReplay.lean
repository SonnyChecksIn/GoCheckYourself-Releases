/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and type-pinning verifier (`trustLevel := 0`).

  Enforces across all four local zero-Mathlib modules (`QuantumErasureData`, `QuantumErasureKL`,
  `QuantumErasureRecovery`, `QuantumErasureFieldRecovery`):
  - No custom axioms (`.axiomInfo`), no opaque constants (`.opaqueInfo`), no unsafe constants (`isUnsafe`).
  - Zero `Classical.choice` (`allowedAxioms := [`propext, `Quot.sound]`) with exact per-target axiom sets
    (2 targets strictly `[]`, 2 targets `[Quot.sound]`, 11 targets `[propext]`, 10 targets `[Quot.sound, propext]`).
  - Full kernel replay of all 167 local constants onto clean `Std` via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Strict B3+ cryptographic pinning: every one of the 25 target declarations must be a kernel `.thmInfo`
    whose canonical structural `(levelParams, Expr)` serialization matches its pinned FIPS 180-4 SHA-256 digest,
    AND every one of the 78 transitive local helper definitions, structures, constructors, recursors, projections,
    and proof obligations occurring across the four modules in those theorem types must match its pinned canonical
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
  [ `QuantumErasureData
  , `QuantumErasureKL
  , `QuantumErasureRecovery
  , `QuantumErasureFieldRecovery
  ]

def pinnedTargetAxioms : List (Name × List String) :=
  [ (`QuantumErasure.scaled_isometry_entries, [])
  , (`QuantumErasure.scaled_isometry, ["Quot.sound"])
  , (`QuantumErasure.erasure_complete_entries, ["Quot.sound", "propext"])
  , (`QuantumErasure.all_knill_laflamme_entries, [])
  , (`QuantumErasure.all_knill_laflamme, ["Quot.sound"])
  , (`QuantumErasure.two_erasure_obstruction, ["propext"])
  , (`QuantumErasure.two_erasure_obstruction_01, ["propext"])
  , (`QuantumErasure.two_erasure_obstruction_03, ["propext"])
  , (`QuantumErasure.two_erasure_obstruction_12, ["propext"])
  , (`QuantumErasure.two_erasure_obstruction_13, ["propext"])
  , (`QuantumErasure.two_erasure_obstruction_23, ["propext"])
  , (`QuantumErasure.all_six_two_erasure_obstructions, ["Quot.sound", "propext"])
  , (`QuantumErasure.wrong_codeword_obstruction, ["propext"])
  , (`QuantumErasure.inverse_injective, ["propext"])
  , (`QuantumErasure.inverse_surjective, ["Quot.sound", "propext"])
  , (`QuantumErasure.unitary_early_entries, ["propext"])
  , (`QuantumErasure.unitary_late_entries, ["propext"])
  , (`QuantumErasure.recovery_unitary_entries, ["propext"])
  , (`QuantumErasure.recovery_basis_entries, ["Quot.sound", "propext"])
  , (`QuantumErasure.recovery_basis, ["Quot.sound", "propext"])
  , (`QuantumErasure.recovery_all_matrices_field, ["Quot.sound", "propext"])
  , (`QuantumErasure.recovery_arbitrary_reference_field, ["Quot.sound", "propext"])
  , (`QuantumErasure.exists_exact_recovery_field, ["Quot.sound", "propext"])
  , (`QuantumErasure.recovery_complex_pair, ["Quot.sound", "propext"])
  , (`QuantumErasure.recovery_complex_pair_reference, ["Quot.sound", "propext"])
  ]

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`QuantumErasure.scaled_isometry_entries,
     "22e31ee7135fc1c46e663e57693c46368a8bdcbb929945d8d3004a51ef1f7602")
  , (`QuantumErasure.scaled_isometry,
     "93bee29ff20a176eb3a7ef68c840d319703960985176c4a8e7b14bc76ec24d03")
  , (`QuantumErasure.erasure_complete_entries,
     "f5cba1a694f2a68fd876667cb872c55714d6fa5ec1b07213875f1493904f0f87")
  , (`QuantumErasure.all_knill_laflamme_entries,
     "bb7a9a6c72635a2f891c23b4ce52aafefb965cee886327b1a1d323a73fc80ffd")
  , (`QuantumErasure.all_knill_laflamme,
     "bb26329b33fc629eebcba8cf524008a21c18dab10cddc99c32f556edfbe89ee6")
  , (`QuantumErasure.two_erasure_obstruction,
     "b0c103b838b34e974d7452efbca5fea9357e1094225c3850bb2a9db2546d19ad")
  , (`QuantumErasure.two_erasure_obstruction_01,
     "db6b383e41b6a5e37b658b882e2b6bc213cae59fe76f665c7251e7d178424b1f")
  , (`QuantumErasure.two_erasure_obstruction_03,
     "0e76c0e3c25d38f380eaa4e3a4c8ef3c27c3fcbfc99c5da8935b627ec5a67027")
  , (`QuantumErasure.two_erasure_obstruction_12,
     "b1c6f144dfefb3670e986d0e67aca05429f9c3b94122399133bea9b67f9fd313")
  , (`QuantumErasure.two_erasure_obstruction_13,
     "ba1c018e8c612adf9dd2da7a041bb243714bc5dad48e71162e611ccdade19c0a")
  , (`QuantumErasure.two_erasure_obstruction_23,
     "9859c97ff0c88075a987541247dfb994e81783b375bfb40650041d1a44018689")
  , (`QuantumErasure.all_six_two_erasure_obstructions,
     "a7fcccc263c0a83ffeca4da3a0dba749b8d998a580469a6c0cbf398da87b98f8")
  , (`QuantumErasure.wrong_codeword_obstruction,
     "5551f96ef4c5617b14713f5797334923813c2f38148f088f041e50d430ca6410")
  , (`QuantumErasure.inverse_injective,
     "6ad04fc30152c48f6bbcece7df08a021d2829706a3d831b8d7e506f44a56bcef")
  , (`QuantumErasure.inverse_surjective,
     "862129a0c9b3195d2778e309c2de94bf77c839cc601d2c6f192cb0916d464f9c")
  , (`QuantumErasure.unitary_early_entries,
     "ad3dee6ef2437ce306d987bc2c68cda889133c0e33f892c8c8205e7a5f0fcb8a")
  , (`QuantumErasure.unitary_late_entries,
     "3d2d6d5452f2cd7e7df3a83500ad2a3ecc41499a70a0e0f87f7c9d52dc783968")
  , (`QuantumErasure.recovery_unitary_entries,
     "b58a7adc4cc09326ec293456da47a96c2e65e2fb9afbd1c48bc6484cf1299506")
  , (`QuantumErasure.recovery_basis_entries,
     "2c16f90b8f8cf8d2d034e35605aef58fe017d2583b039388d02ba82a7f9acb08")
  , (`QuantumErasure.recovery_basis,
     "4585358bef69796f1b1bacc764c52a89e8e6a260739e55c62ddea5fdfdc5e299")
  , (`QuantumErasure.recovery_all_matrices_field,
     "96168f920df34374080d5fada8c824695dd6a27d08d183f6bda9ea30814367e0")
  , (`QuantumErasure.recovery_arbitrary_reference_field,
     "6ac8c0ac64d35195f0b3afc44efa49452475e7ba95a3c5a7fc713c05fe40e0a1")
  , (`QuantumErasure.exists_exact_recovery_field,
     "8c7aad22a19a7e6fb0f32d4377bc3d85acecb9a0cf4ec4e07a0afcf7acc32389")
  , (`QuantumErasure.recovery_complex_pair,
     "a2444775af1dc405155f60fb1ea090c026b01d12a6f588428d96258e48fc86d0")
  , (`QuantumErasure.recovery_complex_pair_reference,
     "f0a2a78f20bba2ddbf67696fe30c8abe5f4179081d976027e9529b61d83152f2")
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`QuantumErasure.ComplexPair,
     "84226e871c35c6ee1b9f19c13ebead3e69c9632c194124d3368b293c11f760a5")
  , (`QuantumErasure.ComplexPair.casesOn,
     "a59557773b9250809023fad60987fbbd183166d3d92b2a2c48100758b259d4ae")
  , (`QuantumErasure.ComplexPair.im,
     "d68d6828eccab78276c6c09aa040f27f168127e3041813c30113bf79cddedcfc")
  , (`QuantumErasure.ComplexPair.mk,
     "8dc52bf65192a8440fd897fdf158a254a9fb66c2f4158a6fd526c7c390671a13")
  , (`QuantumErasure.ComplexPair.re,
     "4b7c59cb2cabca06f24cd79f06d0f038a79e2ec6bd4fec0474441069f831b6eb")
  , (`QuantumErasure.ComplexPair.rec,
     "d9255e3861515a01e9d3c370a70acc89c688a1be2557d2844b10e48c934b258e")
  , (`QuantumErasure.FieldWithHalf,
     "e47d1246e5568d163f6897ca545b9fb21c48292d007ef4bb2c5e2b0afe12653c")
  , (`QuantumErasure.FieldWithHalf.add,
     "edf90a8e3ef451f40af6bdb1fd0c0ad07d80752c39129220907d0bdc656442b1")
  , (`QuantumErasure.FieldWithHalf.add_assoc,
     "0563768f70cc76642ed16ba91c5ebca14632f542448fe6abc37fc5c0db667c73")
  , (`QuantumErasure.FieldWithHalf.add_zero,
     "8245dbae709563ce9ff1160cae4d33c3a4f67b9a76cfe240c00ae6b041776ca5")
  , (`QuantumErasure.FieldWithHalf.half,
     "fcc4a74115fc067fe95af817ed05ffdc8bc88e8901cfa8fd81d20edb4359d4a9")
  , (`QuantumErasure.FieldWithHalf.half_add_half,
     "f1d479fcda34dce9cc9340e081d7f26c59a3c075070eef571130f0b12ac9fd2a")
  , (`QuantumErasure.FieldWithHalf.mk,
     "be1412a9f217e27a3e2f6062eb9116c19a0705d8b8bddb6bad478850c57f6239")
  , (`QuantumErasure.FieldWithHalf.mul,
     "10700800c1510521d7a198f90175c0dd9bc389a56d60f1fc777c6fb404a64f9d")
  , (`QuantumErasure.FieldWithHalf.mul_one,
     "2a1d9665d7e9ff7cd4ec0370b16c1749899bc8735a2ed278d660724fd7cae912")
  , (`QuantumErasure.FieldWithHalf.mul_zero,
     "617e4bddeca3f118ff7cdc1fcb2d697313f5ecc9f47c857ace9ff70dcb466797")
  , (`QuantumErasure.FieldWithHalf.one,
     "af6117093166adf5349c022e0d6cd5d3515d2ec59cc693c34814a46acdce3edc")
  , (`QuantumErasure.FieldWithHalf.one_mul,
     "29a3a9100884206d40011deb3225341426a36d989934d1e5553792f1290ff4f7")
  , (`QuantumErasure.FieldWithHalf.zero,
     "f8d50ca6b3ee9470a5fd3fc7df0b1f524cc95211f1a34ec4f349b8871136ad6f")
  , (`QuantumErasure.FieldWithHalf.zero_add,
     "b03042be924010a1e72ffbbbb44e46f7232d91aaf8555e8371b2ac61508c7e2d")
  , (`QuantumErasure.FieldWithHalf.zero_mul,
     "068c66ef929cb921271de407c0211e52471494cb4fa5820a9672352750a93e5c")
  , (`QuantumErasure.Logical,
     "79797e0c8f15d661145ac724773ab1e3eb5194e059ff2cd760fb90c65380922a")
  , (`QuantumErasure.Mat,
     "53375d8baaac0ca497280193ce11350e9e9c5024b6ea4a8c1f47e0b2a918ba8a")
  , (`QuantumErasure.Physical,
     "1128fc7d3aba6a5b2d3349be850e3f0a941f73db29ce1e8938d0f02179b070a0")
  , (`QuantumErasure.Survivor,
     "e34529129d3071ddcf668875ffe1df035c1be1b66c0d0fc0db294db85784fdb4")
  , (`QuantumErasure.W,
     "decefc0cd8f326e00dd71bcb14b7b52df53075be747d213499deabcd331903ec")
  , (`QuantumErasure.attachZero,
     "7e9036d274ea48ac9ff6475a6c3afe4e3e8f1fd1b5f7de25efd33aba25b32b7d")
  , (`QuantumErasure.bit,
     "54beabe94a2343d241e865fb487edc62e729f162e1bfb42143aad46d9247d006")
  , (`QuantumErasure.complexPairField,
     "b5bbb7d25b1e22b0d9034855b296bd3302e04bc609e4692f42b02f3704accf26")
  , (`QuantumErasure.complexPairField._proof_1,
     "b8e904fee5d24c4721c2820d72992981187e2a49e5db50709d2d606300b63554")
  , (`QuantumErasure.complexPairField._proof_2,
     "741cb386e0cda85b2ae84a248c1ab355bf0c12f8feaed290f9151e821acd1af7")
  , (`QuantumErasure.complexPairField._proof_3,
     "1ee77ecd4ffcbeac6b4efff89c25f8d0f4abe7187fd9fab2e7ce89e0bc26b246")
  , (`QuantumErasure.complexPairField._proof_4,
     "bc2772c1c214b8bd4d266891318737874abbe49d0cfb9b26d25d3db9406ef10a")
  , (`QuantumErasure.complexPairField._proof_5,
     "49fe1f6ef81fe6e8d2b57996ce9651a26a66320b371c7188a22b61e41c0a6696")
  , (`QuantumErasure.complexPairField._proof_6,
     "216a955b1270d75afc01229b722432f6ceadbf6205abc299342ed56f31cea074")
  , (`QuantumErasure.complexPairField._proof_7,
     "6cab4dd0aa0a463592e7d63f65e4331e3d868f652cf9773acaa213aeb6b5c8ae")
  , (`QuantumErasure.complexPairField._proof_8,
     "397188cd509fb4bc43bec5e81f622945990c6b6f24756f0316398f15719e028c")
  , (`QuantumErasure.embedW,
     "ec3a4b1140f32c86c88b81e751ded5f82c16946118cdcabcb5375daa0239ec9c")
  , (`QuantumErasure.encodedScaled,
     "be1abf239ab9fcf267895acccf2b440dc3c67be1c503a2dd3323ccb35ab26612")
  , (`QuantumErasure.erase,
     "b63d1e847ac06bf5795caf5dfa27ecfb83aad1b754af6fd575bacb2711ed6762")
  , (`QuantumErasure.erasureKraus,
     "9a724001fef1858b26d7cdc7696240f3991818686c928c9ef4a7cd33fd607e6e")
  , (`QuantumErasure.eye,
     "5445d310b50196602cfe42d6797136152c9f84bd8ab5ef827f40764b68d38a4a")
  , (`QuantumErasure.inserted,
     "8e35e66397c82d179c0b78e74ff0682752cc7bb728453ec1a777bdca396e6e0c")
  , (`QuantumErasure.inserted._proof_1,
     "944a9adceb3433e428721a028812add338a0b26a465707b138c145ae9eaaba9e")
  , (`QuantumErasure.inserted._proof_2,
     "a7b51bdb85b4549d7dcaee44a41354d3a3e186b76019ddcdf46ae250b4d48b2d")
  , (`QuantumErasure.inserted._proof_3,
     "955293afa363159c3bde9cd0977c982efd9a6de4a9268903e20428fbaba095c7")
  , (`QuantumErasure.inserted._proof_4,
     "344896f993ae4f0d589280a38bf6eff7a318e7f4bb4e43c6b58cdf1f7fce9857")
  , (`QuantumErasure.inserted._proof_5,
     "b6a1b318cd0393b03179cce1848c5b3598118115446895f76afac53aea204ffd")
  , (`QuantumErasure.inserted._proof_6,
     "f3bce829c831809221c26a0bd18a6871b1108d9adea3db88418c64c7f08b248c")
  , (`QuantumErasure.inserted._proof_7,
     "1bbda0fa507e43d99339099a6bdfece80e00c9adb0a2d89f9a45b40d180c69c5")
  , (`QuantumErasure.inserted._proof_8,
     "f6cbceecda24e1ff0f4ed584f67b4d7ca7d26fc278c8a6631fecf137183aa1b2")
  , (`QuantumErasure.inverseIndex,
     "a8bedc751e9ff6d7c78b6450db0d262f4af4a1f3928ab0e118985e132c508405")
  , (`QuantumErasure.inverseIndex._proof_1,
     "eb68b7caad8af0fd2d0dda6c8119864093cd4079d67d3010ef862415f3cdd127")
  , (`QuantumErasure.inverseIndex._proof_2,
     "6f9d4f2c53b86b2962ba7495e78c61f0a14dd5119a3d77c2d112826d88099d48")
  , (`QuantumErasure.localUnit,
     "cedcfd01f82a4f3d917cf6c6f2604eeb12aa93f0e64546cee39520f2a6164ae3")
  , (`QuantumErasure.logicalUnit,
     "021b87a1d37a09311cce676b6042da39a3328d5827afcff4f497624a6c6f7491")
  , (`QuantumErasure.lowIndex,
     "debe10b9f07c131dd25116ba98ce0cf41d9f27118a8f071f7ac9e65a1e7b6026")
  , (`QuantumErasure.lowIndex._proof_1,
     "eb64f114fe284bd4ec64720f115ad682c4165dbfc8b437cb94ff2b2a866ac2f0")
  , (`QuantumErasure.lowIndex._proof_2,
     "24db8fd0c84a113a3b371aa8cd0a54e129ad65c51b5bbe44a3afa8cc8a258910")
  , (`QuantumErasure.mul,
     "a78511d0f012c09a7d3675c36627dd4bc3be797790ecff5d17e3458f98fd43f2")
  , (`QuantumErasure.outputIndex,
     "fe34ff31c4e2f8feae29745e33ef04017c3fa05de7970c0e913d9bad4f65cef7")
  , (`QuantumErasure.outputIndex._proof_1,
     "8d78e71814603ff350f6ad9a6bb3e794f813c2b512c8a45630c69b81af063bf3")
  , (`QuantumErasure.outputIndex._proof_2,
     "5e7728f77889941571d9925ae2e959d16da86260a104564654f782a9a75a8738")
  , (`QuantumErasure.pairProjector02,
     "cb279c79e9880cf4d67078425a1c735533babfdbc497ae82264775ee0657c21c")
  , (`QuantumErasure.pairProjector02._proof_1,
     "e129e04ac7c08533ae0654a2053b3e448730c1b8ddc7f028a0c1dd7641ad5948")
  , (`QuantumErasure.pairUnit,
     "47b9ebe06149202c0c02b645bf66292d458203a14c70dd39eb9ad21f7353ff15")
  , (`QuantumErasure.recover,
     "e1280706c0f1951c67967fc2c28c1a0307524167303311445e4ed122c0c3c7e2")
  , (`QuantumErasure.recoveryUnitary,
     "995a92359fa879ff348bf459ae51f1c32ee71d9e112cc4b5143894f75e4fd594")
  , (`QuantumErasure.recoveryWithReferenceF,
     "7eff31d763bab8a60555a207cb5063c75701c411fb6ffc5223a12acbcac73f25")
  , (`QuantumErasure.stateAttachZeroF,
     "aba6cbeb51b920f261038316411dae25aff1ff0d047e0e6805b15dade6540b9b")
  , (`QuantumErasure.stateEncodeF,
     "e4b9ccbe8340997da3e57a946ef526e5b65637121e5d2e8921a6065056f1c1e0")
  , (`QuantumErasure.stateEraseF,
     "fee9e2beadbc2d87d86a38e192ca52ca7e78f53e549761b92a92ddbbc1f200f2")
  , (`QuantumErasure.stateRecoverF,
     "baa006a0600521467057f673f911c6e9aafd757e052496c5f952c1b9f9870935")
  , (`QuantumErasure.stateSumF,
     "49656586bbec6349391bf6c158871b63e1b2d09c72ad18f47f91568257710951")
  , (`QuantumErasure.sumFin,
     "9e415e03a2857c423be8d2cbb573c25cf8bb31750cdbe9d0292a18634a034dd4")
  , (`QuantumErasure.transpose,
     "f01555f9e784fc2512d790759dfd4a50975b86344e25327071b5a64fc65eb90a")
  , (`QuantumErasure.unitaryConjugation,
     "b370858deec83ca5d969803094636c884c80b75f7f2ead001b0875e43c28a8de")
  , (`QuantumErasure.wrongW,
     "660a7f99921c99b09278926f8251f82a52cbfb13ed14a7f3fd7f50aef3d96f57")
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
  let env ← importModules #[{ module := `QuantumErasureKL }, { module := `QuantumErasureFieldRecovery }] {} (trustLevel := 0)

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

  IO.println s!"KERNEL_REPLAY_OK modules=4 constants={constCount} targets={declStrs.length} pinnedTypes={declStrs.length} pinnedHelpers={helperDeps.length} classicalChoice={classicalCount} trustLevel=0"
