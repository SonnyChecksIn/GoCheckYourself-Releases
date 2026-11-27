/-
  CheckReplay.lean
  Author: Sonny
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and B3+ type/helper pinning verifier
  (trustLevel := 0) for gcy-ns-type1-418-v1.

  Enforces:
  - Zero custom axioms, zero opaque constants, zero unsafe constants across the module.
  - Zero Classical.choice across ALL local declarations in the module (only propext and Quot.sound
    permitted where pinned; exact axiom set == enforced per target declaration).
  - Full kernel replay via Kernel.Environment.replay at trustLevel := 0.
  - Strict B3+ pinning: every one of the 43 target declarations must be a kernel .thmInfo
    whose canonical structural (levelParams, Expr) serialization matches its pinned FIPS 180-4
    SHA-256 digest, AND every one of the 69 local helper definitions, structures,
    inductives, constructors, projections, and certified polynomial matrices occurring transitively
    in those theorem types must match its pinned canonical (levelParams, type, value/ctors) SHA-256.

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

def pinnedTargetTypeHashes : List (Name × String) :=
  [ (`NSType1Cert418.pareto_branch1_general_dom,
     "acb6c0f4c13a472dbfebef2fd6a6259dcd82ae7d938611f7e622e425978f4162")
  , (`NSType1Cert418.pareto_theta_7_10_dom,
     "b807e308c0b79d2e4256cc081090e84bfa47b45baa5535be315a988c3fe43166")
  , (`NSType1Cert418.cauchy_schwarz_ceiling_ge,
     "9d77ddbd2c5b85cb65cec9c1601600075351c7f138ce67bb1a3b0c6e8e46b196")
  , (`NSType1Cert418.poloidal_P1_reduced_strain_identity,
     "e4c0f116916ed3e43a2ac877c473dda71824b54727c511aa955e6859122119b7")
  , (`NSType1Cert418.glin_orthogonal_norm_split,
     "ebdce6c19c06ba721063d0668b18b2caac9027b18e3a5b4b659e258064b3f479")
  , (`NSType1Cert418.mode_adaptive_sphere_orthogonality,
     "5a88f8c64a29439805fb32752835699049be736441b46ca7dbb54fc7e005cc04")
  , (`NSType1Cert418.ess_escape_pointwise_peak_algebra,
     "74925466d20e1a17523d61c6fa3565db17d45158b7fdda6f72ee8433de26f92d")
  , (`NSType1Cert418.prodi_serrin_closure_and_threshold_order,
     "4b722e1d5b7195094d34f30d92473d8c559eea8532815afa3a35be18147ec4c0")
  , (`NSType1Cert418.quadFormConst_nonneg_of_strictDiagDom,
     "12f949e0d2e25ad318ae7a91b03732b25264965d4b8b0a7ed7c81b85556be3e3")
  , (`NSType1Cert418.checkMatrixSOS_sound,
     "b7e0ca4d024b2e4832607be0224aacf41027df26b7d3da003954c7e368e0a473")
  , (`NSType1Cert418.infinite_tail_quadratic_dom,
     "6ce40e0b4074f20ba76a3bbd1c64e3e70b99eab6943429ce7a93273c9051e504")
  , (`NSType1Cert418.eta_minus_half_nonneg,
     "9e55a6306d0d0df5d612f956aac1b12f7aed888515ca7a559182a2999e380bb3")
  , (`NSType1Cert418.four_minus_eta_nonneg,
     "ba992a0f0492e16f15fc2538c76c3a0009d9a7d236379213c78790a4421b3605")
  , (`NSType1Cert418.one_plus_phi_T1_minus_tenth_nonneg,
     "18751d46bf517b78c2dac4fdb596d639b4e52b4d25393d560f7dd380849cc7fd")
  , (`NSType1Cert418.c_T1_minus_tenth_nonneg,
     "d66f9ab9d58ab7aa119d3b44f40b819905e0c5c74e9bb6b6227942342e594c51")
  , (`NSType1Cert418.c_BG_minus_tenth_nonneg,
     "eeaba68ef2c3b3517250405eb444b8a926baba784c75f0cee8af8dde26393dda")
  , (`NSType1Cert418.c_P1_minus_twentieth_nonneg,
     "c70f82546497714950a01bcf09dc43c36b88bdf363be9107ecfc38a10c09a557")
  , (`NSType1Cert418.c_P2_minus_twentieth_nonneg,
     "0568bb9b38038e7849cae8a9d33a7bb6a2b9c007ff46689e923eb0c58739a99f")
  , (`NSType1Cert418.seven_fifths_minus_w_P1_nonneg,
     "a2d56df43d0204bb8b0a03f68a455ecb1f347bc1950c1e8f05e63994e7bf72d0")
  , (`NSType1Cert418.seven_fifths_minus_w_P2_nonneg,
     "f672463e0c859d26c4a6481c3da39aa532e881c9addf6f4790223e458f34a9cf")
  , (`NSType1Cert418.seven_fifths_minus_w_T1_nonneg,
     "ed65670024579cae220893514b99feafc66a628cfe18d0b5a3667680f3a3e98e")
  , (`NSType1Cert418.seven_fifths_minus_w_BG_nonneg,
     "4353477e39440a701e05e176d7096636acb47ee6b2770b3497016b3744fb8bf6")
  , (`NSType1Cert418.thmA_T1_psd,
     "3807b2c96fe5ffea406420449bac82d953a4febfb7241b92df6e92ac2c627a98")
  , (`NSType1Cert418.thmA_P1_psd,
     "9a67e58dc1f8dd3df9d8650df748ca4fcc076924842c09c9cab8598ec35a6932")
  , (`NSType1Cert418.thmA_P2_psd,
     "0675bbd26d4fe7b81e7bc410f6ee4c5a3f1da478cd4cf6fe3ae54a7e84036280")
  , (`NSType1Cert418.thmA_Ttail_M2_psd,
     "33dd7c835b4f3fd2e89ddde684878dcf11ef67bff988bc4ed877254c3e769faf")
  , (`NSType1Cert418.thmA_Ttail_M0_psd,
     "4c8dfd3cad2a58510403a06326785074ed11dc2551bf824cc649734e5a7744bb")
  , (`NSType1Cert418.thmA_Ttail_M1_psd,
     "5e937c79894d647aefdb4a94b745953c5041d42281bfa681a57999171b99ba53")
  , (`NSType1Cert418.thmA_Ptail_M0_psd,
     "c362d0a1b9e1f377fdd2f726bb6753291a1ccb8a88338e9b455c3b97ae450c03")
  , (`NSType1Cert418.thmA_Ptail_M1_psd,
     "9d9684945aa7383b99d74ecb03ec8cb003ccc7dca1582a2ca29685023b5236de")
  , (`NSType1Cert418.thmA_Ptail_M2_psd,
     "e4e8c3914e91109febe7042da2931b8e59571f3ee7b23070dff05a5eaeb5e648")
  , (`NSType1Cert418.thmA_Ttail_all_l_ge_2,
     "7c9b7dcd4691d50f0556a56429263fbe5544dcdece1e5649d4faa7c0c0996565")
  , (`NSType1Cert418.thmA_Ptail_all_l_ge_3,
     "e0a7e0588364c5c00315cec7bbaf6b74e4dee7ae2697acc02ce7d67db3f0d932")
  , (`NSType1Cert418.propB_T1_psd,
     "cc81a888e54326eb57fb8976c69607a313230d94ec7d98d47a6b221b7735cb9f")
  , (`NSType1Cert418.propB_P1_psd,
     "d1ecc42b1d80aa0fc1d8e42caf9d7fcae330de75a7235799bd64aa9785c49e64")
  , (`NSType1Cert418.propB_P2_psd,
     "afe4b8f074f53d7992b1b048ba8388eae93e2b992a59938a04bf6dc9d0c8f0b3")
  , (`NSType1Cert418.propB_Ttail_M0_psd,
     "b0983798b31e5aeed341d2f0fc8fc4dd2c98bd37744ff260ffa50fcd3a9fdf6e")
  , (`NSType1Cert418.propB_Ttail_M1_psd,
     "084821c27d001cb921470d9d0fa28b3fba1feb1221f7801ad7a81a86d6d02451")
  , (`NSType1Cert418.propB_Ptail_M0_psd,
     "0d6983e0b6d89a1b3ac911066754318020adc3c2463443df2310bf32ae1a1fac")
  , (`NSType1Cert418.propB_Ptail_M1_psd,
     "ce0cc23f2f0569a36b30576002de5c37ff26f3e958ece2003b91eb2fededa3f3")
  , (`NSType1Cert418.propB_Ptail_M2_psd,
     "8be8645d20282ffd3151b6828ab339d7a8fc1e236fd5091f8e5ef1013941fefc")
  , (`NSType1Cert418.propB_Ttail_all_l_ge_2,
     "c377b1889221b78c4bf65be0e3dbeb108f7aab0e8503afc8de2edbb7f748c8fe")
  , (`NSType1Cert418.propB_Ptail_all_l_ge_3,
     "10395aae14a6606de3b7e8c71ee9279426306290eb2289ab5121fe046af1bc0a")
  ]

def pinnedTargetAxioms : List (Name × List Name) :=
  [ (`NSType1Cert418.pareto_branch1_general_dom, [`Quot.sound, `propext])
  , (`NSType1Cert418.pareto_theta_7_10_dom, [`Quot.sound, `propext])
  , (`NSType1Cert418.cauchy_schwarz_ceiling_ge, [`Quot.sound, `propext])
  , (`NSType1Cert418.poloidal_P1_reduced_strain_identity, [`Quot.sound, `propext])
  , (`NSType1Cert418.glin_orthogonal_norm_split, [`Quot.sound, `propext])
  , (`NSType1Cert418.mode_adaptive_sphere_orthogonality, [`propext])
  , (`NSType1Cert418.ess_escape_pointwise_peak_algebra, [`Quot.sound, `propext])
  , (`NSType1Cert418.prodi_serrin_closure_and_threshold_order, [])
  , (`NSType1Cert418.quadFormConst_nonneg_of_strictDiagDom, [`Quot.sound, `propext])
  , (`NSType1Cert418.checkMatrixSOS_sound, [`Quot.sound, `propext])
  , (`NSType1Cert418.infinite_tail_quadratic_dom, [`Quot.sound, `propext])
  , (`NSType1Cert418.eta_minus_half_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.four_minus_eta_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.one_plus_phi_T1_minus_tenth_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.c_T1_minus_tenth_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.c_BG_minus_tenth_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.c_P1_minus_twentieth_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.c_P2_minus_twentieth_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.seven_fifths_minus_w_P1_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.seven_fifths_minus_w_P2_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.seven_fifths_minus_w_T1_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.seven_fifths_minus_w_BG_nonneg, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_T1_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_P1_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_P2_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_Ttail_M2_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_Ttail_M0_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_Ttail_M1_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_Ptail_M0_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_Ptail_M1_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_Ptail_M2_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_Ttail_all_l_ge_2, [`Quot.sound, `propext])
  , (`NSType1Cert418.thmA_Ptail_all_l_ge_3, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_T1_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_P1_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_P2_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_Ttail_M0_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_Ttail_M1_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_Ptail_M0_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_Ptail_M1_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_Ptail_M2_psd, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_Ttail_all_l_ge_2, [`Quot.sound, `propext])
  , (`NSType1Cert418.propB_Ptail_all_l_ge_3, [`Quot.sound, `propext])
  ]

def pinnedHelperDefHashes : List (Name × String) :=
  [ (`NSType1Cert418.MatrixSOSCert,
     "39212a05fc4bb039f39bdf502c23fe80e8f76f574bc02be14b307088e6153320")
  , (`NSType1Cert418.MatrixSOSCert.A,
     "1c975151e00b2833642b6fc1438b1267b3eb277f38dd25b0ba0c5a297a4bb641")
  , (`NSType1Cert418.MatrixSOSCert.B,
     "462a2440813d4505edf7116d74188aab22a2cb2c13c41aca210841636ac4810f")
  , (`NSType1Cert418.MatrixSOSCert.D,
     "1454033efa70570459661acbd9914afcd32c0ca35c62131343a3eced29a89cf2")
  , (`NSType1Cert418.MatrixSOSCert.M,
     "c83fbd4e8363e0dec4fcac23791a9de469a80093f5493d0395e0a67d85104dad")
  , (`NSType1Cert418.MatrixSOSCert.dim,
     "842cc35a513e9afc7e5995d3fdcd9204b9cc1655576d09d6ee82b690d3a2e114")
  , (`NSType1Cert418.MatrixSOSCert.kScale,
     "d04371811c2c05cfe70d15c7b25cf250b450bcc973f05499d8a1f6d25441eb9e")
  , (`NSType1Cert418.MatrixSOSCert.mk,
     "eb5a15125608660fa4dfb0cfde423fd965b0c8397a923f9f050cf764636deea4")
  , (`NSType1Cert418.absInt,
     "cc6ab67f6d30f117b3dd7303b5ab7d130c3de3408295932643862b3f1a5db835")
  , (`NSType1Cert418.checkMatrixSOS,
     "77b9f2fa78e78f9f1c53f91f1c22ab5b1965e37cd7d2454d486c5aadd9eda5b4")
  , (`NSType1Cert418.checkStrictDiagDom,
     "fd1915496defc314b1a3edd9db44111d3ff3210c6a369fc2007151340f85831c")
  , (`NSType1Cert418.evalPoly,
     "01a1d343a8ac1aa23a264c75a79528f49ba3c2c0431b797bbe7b01f2fd67eacd")
  , (`NSType1Cert418.evalPoly._f,
     "6f01a7ef6ede69f74c2472102c1088eac47f747c5385b109a1fe85d9872ab27d")
  , (`NSType1Cert418.evalPoly.match_1,
     "386feef73a7e02e9123cab03badaad6c053dc2f8cdce23e5ee393a9f19a6475f")
  , (`NSType1Cert418.getMat,
     "ccd3b409414423fb340e8be432c44df4a452a499fd6c5e1e3fe36d85ab03a61f")
  , (`NSType1Cert418.getPolyMat,
     "14aea57b20942b5422faca0639294c678c4670dacf49d1776005c6142c4cd9bc")
  , (`NSType1Cert418.mat_PropB_P1,
     "e54162245fcd335da0b3adc5f0d2c42c866b2fc9b3b5e8467e1dc62bfb6154be")
  , (`NSType1Cert418.mat_PropB_P2,
     "bae9c14b822f0898c0ee03f598e01efcba76814cdc425c3d016f91e32b98601e")
  , (`NSType1Cert418.mat_PropB_Ptail_M0,
     "2708db60d3fe22b898512124d3199eefbff7683334ec14069ea4e75a52bc6041")
  , (`NSType1Cert418.mat_PropB_Ptail_M1,
     "03e81acabdf0f7bdf01fcbe916487043143579b17528c5797f36cd7c23d0bfd1")
  , (`NSType1Cert418.mat_PropB_Ptail_M2,
     "1fb75a369b6b0646c3e98cd9937fe60755f0ece85e3630730c28dc30c16ce294")
  , (`NSType1Cert418.mat_PropB_T1,
     "1dcd48a400a2687da53d60428572c9156ccb6437be9678deac6640c8141c7907")
  , (`NSType1Cert418.mat_PropB_Ttail_M0,
     "79eca3015bfdadb6fe8aed774479d3deeeddaca09deba00829a26b74781768b5")
  , (`NSType1Cert418.mat_PropB_Ttail_M1,
     "4ef3a6a237dbf9ed8da3ffaea398fef5be9efcce49c0b984426ad7e4627a959d")
  , (`NSType1Cert418.mat_ThmA_P1,
     "8b65de6108e313d9b8c488a6f25c02bc3d480fda142a2c90f00e3e782c60ddd7")
  , (`NSType1Cert418.mat_ThmA_P2,
     "c3172e08b2e2f4e55969654d44bfeeab03c18cbba9fbe5a8cc236ca019fbc8fb")
  , (`NSType1Cert418.mat_ThmA_Ptail_M0,
     "94d2e8e189454b09cc2602b521a1f173db4259933eafba78eb563e772e496f1a")
  , (`NSType1Cert418.mat_ThmA_Ptail_M1,
     "d400d4804f79ad3abf8699fe81100b2f1b047e3468277809c04fb9bf1cdc907d")
  , (`NSType1Cert418.mat_ThmA_Ptail_M2,
     "461588c03c794b831d90b02cee89e480e7b9b52c00fa7c26d06998e143fd49e7")
  , (`NSType1Cert418.mat_ThmA_T1,
     "d6dde20564c2467b7a30b09c2613505c0b4fe1b78cd152bffd7e50ef9d085656")
  , (`NSType1Cert418.mat_ThmA_Ttail_M0,
     "aa3eb177c8071dce75d05772e16e0c5f3a68e063c7a7aa6addaa60b90fa76bf3")
  , (`NSType1Cert418.mat_ThmA_Ttail_M1,
     "9e37aee5631384d0856a9501c09ab2b1dc1c5f0d4b9d41347e756591be0f429d")
  , (`NSType1Cert418.mat_ThmA_Ttail_M2,
     "9c7f48af5885bf10f3bbbd81241acb5113a9fcea0caaf998fb2c17e3a571bcad")
  , (`NSType1Cert418.mat_four_minus_eta,
     "8dbc935802f716474945d70c08fb833120c2d6f4a69ffb02b37523b25756c30b")
  , (`NSType1Cert418.mat_seven_fifths_minus_w_P1,
     "dd5a06464e7667d95da5c10680210f4b5842ffeeafe39e1ac2adf3c753acaae7")
  , (`NSType1Cert418.mat_seven_fifths_minus_w_T1,
     "944c5e8729556a70f86642edc95a0045e01ede05b36f5bcc0ec15957f08f85a1")
  , (`NSType1Cert418.polyAdd,
     "9820946c52484fc96b4102d91e9bda2214ed1080d6c9ffbdfab390dbff002e84")
  , (`NSType1Cert418.polyAdd._f,
     "f5e2fc1cb5dea6c313b50d6aebe88b5f7c234b44745f3bda0e7ff593e96c7e14")
  , (`NSType1Cert418.polyAdd.match_1,
     "a53a36335cf2e6d60e15a8b2130dab1ba8e111e0081aec4897f03cae3fe9cb23")
  , (`NSType1Cert418.polyEqZero,
     "fd3e4a2a497bd36010bf8a26671e23ed3491f2bd8329b3ca6a9b0225bfff858a")
  , (`NSType1Cert418.polyEqZero._f,
     "d70d87afe93150d8401ba804e4dce9bf31452cc88973e309f4de866e89006d0d")
  , (`NSType1Cert418.polyMul,
     "5a79210e168605797f63087cb17311670bbe6b7cb35004cc7c46c55b32577cda")
  , (`NSType1Cert418.polyMul._f,
     "af69092d61b2eee9dc35bb92d6c6236811d19689fe59d17b6cdd72db270d87e0")
  , (`NSType1Cert418.polyMul.match_1,
     "b2df5da65aaeb51ceb155eb30abd0270c646cc5c8b55c1bba8b09109255a298d")
  , (`NSType1Cert418.polyScale,
     "bc15cd2593925c6e150ceeb9cdea1d7193b9e2c4cb9d0f4aa4487ef3e781d174")
  , (`NSType1Cert418.polyScale._f,
     "8fdce964fa4b15e3ea06501baa4956ed1e75380a71e8da980a4019edd462895a")
  , (`NSType1Cert418.polyScale.match_1,
     "0347bd084d454cdcccb76f9ecd0da9b8c029f70a5e0fe206b539e5e8db6239ff")
  , (`NSType1Cert418.polyScaleEq,
     "fc33da0456ff45714ca888ecf6481eba5c3ff2e89a4533adfe8b8c68bfd19c06")
  , (`NSType1Cert418.polyScaleEq._f,
     "60502b76eed6222520a3f386ffaf57a14ec7fb4be1c52a433a57e935daefa135")
  , (`NSType1Cert418.poly_c_BG_minus_tenth,
     "527b9d50ef48c251849f3480937072d7f2ef0b1f91e259a9d2a2a3573b99be15")
  , (`NSType1Cert418.poly_c_P1_minus_twentieth,
     "f5bd6cdcb1a3b40decb36b69e4ee3d3cfb369c11a50e540b0728368b2dcdffeb")
  , (`NSType1Cert418.poly_c_P2_minus_twentieth,
     "52fc50168e271fde7447a7e09a9059a7e8690d8f2d8462fb4af38f39a2a22f83")
  , (`NSType1Cert418.poly_c_T1_minus_tenth,
     "626a27eaaf3b8f08c4b8c9679363991d28a34316d07b716b7a0f9c29c2537f68")
  , (`NSType1Cert418.poly_eta_minus_half,
     "25c393b8cfce774c021b0939b74263cb5bc3d663f3c72f559e0f3a1fbe631f21")
  , (`NSType1Cert418.poly_one_plus_phi_T1_minus_tenth,
     "83b081294710845dc6b8f746aaca51a28f02acd0a17aa4c8e29038199cd59530")
  , (`NSType1Cert418.poly_seven_fifths_minus_w_BG,
     "82b11c383c74e7a256060b260eaa4b4b1c19f020e3c2c112cc0a2181a0b67b72")
  , (`NSType1Cert418.poly_seven_fifths_minus_w_P2,
     "af588c34c9be8f1d24e9341bc7329d988589236c4402976b23d234a53b7fb8b2")
  , (`NSType1Cert418.quadFormConst,
     "1b4c084a8d18d253659b6e78a99bf41ad022560a954480411ec876cf24aea872")
  , (`NSType1Cert418.quadFormPoly,
     "2df2d8b379de36441704fdbd8d1c56d1113ab0d8f54182e3fab2ddafbf4ff72e")
  , (`NSType1Cert418.reconPoly,
     "863994d694d2108663f43a5b23a6de477b3523c10a75103549c04dd33087b3c4")
  , (`NSType1Cert418.reconPolyA,
     "2b73f2bfc742203dd56da035f7830e9ab5ae9398418baef0be731116680a5afa")
  , (`NSType1Cert418.reconPolyA._f,
     "1dad07c72ae77d7536fbc7c3631b431984f87232d34630d035a42efb47fd82b6")
  , (`NSType1Cert418.reconPolyA.match_1,
     "23b40282e4cccfe74d3b6f748e836e95f6b625e94eb1aed9a28ff0b8b53e09c7")
  , (`NSType1Cert418.reconPolyD,
     "6987a1cd14092f192d753cd56526cdfeb1f8a01f83ff41da79d1f357c7560a6d")
  , (`NSType1Cert418.reconPolyD._f,
     "49d1fefdb2bcd8ce5fafff38f3b165e218d7c00e8f29c964658118a0a7090afc")
  , (`NSType1Cert418.rowOffDiagAbsSum,
     "6fc858d12a5d94bf6628069b213b5c44b8295924f9ea928fec8909a924968a7a")
  , (`NSType1Cert418.sumRange,
     "8ea22ec140b5ba080599ba76f19cc94a0d44976e5a3a2221eff09e3d96bd5ed4")
  , (`NSType1Cert418.sumRange._f,
     "0a18958a5597157d0105c876cb0a6b1f29e07e4fe99a640e7c6557613a038b7c")
  , (`NSType1Cert418.sumRange.match_1,
     "aef43cd1536b817f7092047b096a3055e6bce29cce0976b9c8b104b3af08f644")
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

partial def pushExpr (e : Expr) (acc : Array String) : Array String :=
  match e with
  | .bvar i => acc.push s!"(bv {i})"
  | .fvar id => acc.push s!"(fv {id.name})"
  | .mvar id => acc.push s!"(mv {id.name})"
  | .sort l => acc.push s!"(sort {levelToCanonical l})"
  | .const n ls =>
    acc.push s!"(c {n} [{String.intercalate "," (ls.map levelToCanonical)}])"
  | .app f a =>
    let acc := acc.push "(a "
    let acc := pushExpr f acc
    let acc := acc.push " "
    let acc := pushExpr a acc
    acc.push ")"
  | .lam _ t b bi =>
    let acc := acc.push s!"(lam {biToCanonical bi} "
    let acc := pushExpr t acc
    let acc := acc.push " "
    let acc := pushExpr b acc
    acc.push ")"
  | .forallE _ t b bi =>
    let acc := acc.push s!"(pi {biToCanonical bi} "
    let acc := pushExpr t acc
    let acc := acc.push " "
    let acc := pushExpr b acc
    acc.push ")"
  | .letE _ t v b nd =>
    let acc := acc.push s!"(let {nd} "
    let acc := pushExpr t acc
    let acc := acc.push " "
    let acc := pushExpr v acc
    let acc := acc.push " "
    let acc := pushExpr b acc
    acc.push ")"
  | .lit (.natVal k) => acc.push s!"(nat {k})"
  | .lit (.strVal s) => acc.push s!"(str {reprStr s})"
  | .mdata _ e' => pushExpr e' acc
  | .proj n i s =>
    let acc := acc.push s!"(proj {n} {i} "
    let acc := pushExpr s acc
    acc.push ")"

def exprToCanonical (e : Expr) : String :=
  String.join (pushExpr e #[]).toList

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

    -- Enforce zero Classical.choice and zero disallowed axioms across ALL local declarations
    let mut classicalCount : Nat := 0
    for cName in modData.constNames do
      let axsAll := collectKernelAxioms replayedKEnv cName
      for ax in axsAll do
        if ax == `Classical.choice then
          classicalCount := classicalCount + 1
        if !(allowedAxioms.contains ax) then
          throw <| IO.userError s!"REJECTED: disallowed axiom {ax} in local constant {cName}"

    let mut targetPinMap : Std.HashMap Name String := {}
    for (n, h) in pinnedTargetTypeHashes do
      targetPinMap := targetPinMap.insert n h
    let mut targetAxMap : Std.HashMap Name (List Name) := {}
    for (n, axs) in pinnedTargetAxioms do
      targetAxMap := targetAxMap.insert n axs
    let mut helperPinMap : Std.HashMap Name String := {}
    for (n, h) in pinnedHelperDefHashes do
      helperPinMap := helperPinMap.insert n h

    let mut typeRootDeps : List Name := []
    for dStr in declStrs do
      let dName := dStr.toName
      let some expectedHash := targetPinMap.get? dName
        | throw <| IO.userError s!"REJECTED: unpinned target declaration {dName}"
      let some expectedAxs := targetAxMap.get? dName
        | throw <| IO.userError s!"REJECTED: missing axiom pin for {dName}"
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
      let expSorted := expectedAxs.mergeSort (fun a b => toString a < toString b)
      if axsSorted != expSorted then
        throw <| IO.userError
          s!"REJECTED: exact axiom set mismatch on {dName} (got {axsSorted}, expected {expSorted})"
      let axList := axsSorted.map toString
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
