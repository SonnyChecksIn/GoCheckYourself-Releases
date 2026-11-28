/-
  CheckReplay.lean
  Zero-Mathlib Lean 4.34.1 anti-spoofing kernel-replay and type-pinning verifier (`trustLevel := 0`).
  Enforces:
  - No custom axioms, no opaque constants, no unsafe constants.
  - Zero `Classical.choice` (`allowedAxioms := [`propext, `Quot.sound]`).
  - Full kernel replay via `Kernel.Environment.replay` at `trustLevel := 0`.
  - Exact target axiom classification (`[]`, `[propext]`, `[propext, Quot.sound]`).
  - Strict B3+ theorem-statement and transitive local-helper pinning: every target declaration must
    be a kernel `.thmInfo` whose canonical structural `(levelParams, Expr)` serialization matches
    its pinned FIPS 180-4 SHA-256 digest, AND every transitive local helper definition/structure/
    constructor/projection/recursor referenced in target theorem types must match its pinned
    canonical SHA-256 digest.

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

def emptyAxiomTargets : List Name := [
  `YMUvInterfaceCertified.has_excitations_dependent_transport_bridge,
  `YMUvInterfaceCertified.lf2_peierls_entropy_threshold_monotone_and_nogo_wall,
  `YMUvInterfaceCertified.chemical_distance_subadditivity_along_polymer_chains
]

def propextOnlyTargets : List Name := [
  `YMUvInterfaceCertified.has_excitations_intertwiner_collapse_and_factorization,
  `YMUvInterfaceCertified.lf1_boundary_pocket_hessian_stability_and_halo_sufficiency,
  `YMUvInterfaceCertified.lf1_collar_depth_geometric_decay_envelope
]

def pinnedTargetTypeHashes : List (Name × String) := [
  (`YMUvInterfaceCertified.has_excitations_intertwiner_collapse_and_factorization, "64d6a8c6bc88259bbdbf199aad026e70780b9d64c8fc51c9e875842dd687be71"),
  (`YMUvInterfaceCertified.has_excitations_dependent_transport_bridge, "070d77f441dff88e4a16aed5272681d1aff151903ee13a3637680ad3e3ca394b"),
  (`YMUvInterfaceCertified.has_excitations_complete_p7_instantiation, "8638e459ed58067b3d85d871a53019d60e24bd07540ef3879a23eedcbff119e3"),
  (`YMUvInterfaceCertified.has_excitations_finite_mass_upper_bound_witness, "a5bf580307e575a5401816484b1e9018b7f6cf842a7d78c19f916116b701735c"),
  (`YMUvInterfaceCertified.chessboard_scale_delay_honest_d4_crossover, "47990ab25bfd40f713622308f308a64f1805f40aebf2738ec2d4316d5a2edb7a"),
  (`YMUvInterfaceCertified.lf2_monitor_one_fifth_algebraic_barrier, "ae4901a4dedb2e76ec5875870e393c0f1c071bf992e962bc356df7b5e901c2a2"),
  (`YMUvInterfaceCertified.lf2_tile_volume_and_sequential_1d_sweep_reduction, "1406fbc3fdfb17056e343ad8d1f28e777934d99d288f7bdbea00c5255c233e88"),
  (`YMUvInterfaceCertified.lf2_matched_gaussian_and_direct_action_exponent_collapse, "aa530bfcc7631aa9560c73661522ff8dda31c14f0f9e12f287d2446d391989d0"),
  (`YMUvInterfaceCertified.lf2_peierls_entropy_threshold_monotone_and_nogo_wall, "59a6d344ac997903ca99427a9a725172cdde733fe286bf5257f8404902029fc1"),
  (`YMUvInterfaceCertified.quenched_polymer_ratio_overhead_cancel_and_cov_bound, "978141f949f87488deabdd8253ba14a2ce5b3437d2624c52f05e3528c2004abd"),
  (`YMUvInterfaceCertified.chemical_distance_subadditivity_along_polymer_chains, "1c2b2185ee3c358b84e8f0b920ad33aa14d354cd39c14f1d7e284c44c8a165e8"),
  (`YMUvInterfaceCertified.unified_path_percolation_island_entropy_absorption, "f63c69bf97c9c7afbabf25c6e0dbc67a7e3327627f3625b6543bb4d7c891fe15"),
  (`YMUvInterfaceCertified.lf1_conditional_kp_mixed_boundary_dominance, "a06c2d9057739d1e320b2eb760d0f3efe1ed4e739ba8411151f1df0fb6d82845"),
  (`YMUvInterfaceCertified.lf1_smooth_collar_markov_factorization_and_ratio_cancel, "245ac5a74026e2a6ad34f53bf9bdeac14892571f081d8fe7690c83f27c123e13"),
  (`YMUvInterfaceCertified.lf1_boundary_pocket_hessian_stability_and_halo_sufficiency, "3d0e11dd555f4aa60e520054bbfd94850a0164854b1c49ba1827d9dc29301985"),
  (`YMUvInterfaceCertified.lf1_su2_frustrated_shared_plaquette_s2_zero_mode_identity, "33dce9aacb2504ed81f7cbb5b2fdc1916288040369fab2dc0a5111c534d2d737"),
  (`YMUvInterfaceCertified.lf1_collar_depth_geometric_decay_envelope, "502160660c8443ff971f72bc13d364f3ec4e67ad51ff127e1a99e27e048c495c"),
  (`YMUvInterfaceCertified.open_uv1_offcenter_drake_spacing_without_fs, "92cd39fb898021bffe44c2d66924caefcd41625553783477ede9005ccc0e808d"),
  (`YMUvInterfaceCertified.open_uv2_label_free_menu_couple_finite_carry, "747e446f92e2212480693e22f5a1a4768334a07b65a2d3f1cad35b7482c02166")
]

def pinnedHelperDefHashes : List (Name × String) := [
  (`YMUvInterfaceCertified.AbstractP7Certificate, "7676b3163f434b30f2e48b36b30d45fe8dbab5f160e178aaa04c5180b07766ab"),
  (`YMUvInterfaceCertified.AbstractP7Certificate.H_W, "830b648159e28dca09a90273567f07646a494cdfbe9b8722946f2c5b7d3098fb"),
  (`YMUvInterfaceCertified.AbstractP7Certificate.PW, "e9638ceac47ca42751ca87c7dc6b7be0f3a6c1ae8f49fb21469e1da408906248"),
  (`YMUvInterfaceCertified.AbstractP7Certificate.WType, "43f56726a8f92a40d05f3bfa78382ac9956e96f023b1d73665294d7a5d78dce4"),
  (`YMUvInterfaceCertified.AbstractP7Certificate.act, "56fe6d25800cb444cc129c6d88c3fd4723fe103365888d44c29da2b0f5e1e71c"),
  (`YMUvInterfaceCertified.AbstractP7Certificate.mk, "33b1b9170479fb1e65d413a88f7aa5da2f7ba628c0a20cdc293b9dff2058ad8c"),
  (`YMUvInterfaceCertified.AbstractP7Certificate.zW, "45fb79e8be2c19d011799f0501d7427081e62850c4b90283ecdc7b8bac971dba"),
  (`YMUvInterfaceCertified.DiscMetric, "62f9d507e3abc0ef6cff49f1ed61a8ecbe61d5e3c4fb4f66daf4c527183d7504"),
  (`YMUvInterfaceCertified.DiscMetric.mk, "94a649d04076977a0e32d242f6636b817b75e0a6089246dd97030c3e4cce774a"),
  (`YMUvInterfaceCertified.DiscMetric.sep, "711a08e09925aed7fcaaad1cdff2f71dc192c5d0572cbd029e8ff5531362b63f"),
  (`YMUvInterfaceCertified.LatPath, "f56e744130da1b22f5eca9d0f04c70b40631da8373d65a1242da5b4a9f684fc4"),
  (`YMUvInterfaceCertified.LatPath.below, "06d62b703002a42ecac1a8232f224eda0425f4d927e498d978f33a9a33357b5d"),
  (`YMUvInterfaceCertified.LatPath.brecOn, "90bf396688bb9323c12de526399087ff6e17d1dd16efcbeb84c90966e06d7391"),
  (`YMUvInterfaceCertified.LatPath.brecOn.go, "5a98defc3436f6bafe598b77e8d9bd5b32cec298c21ad3709223c7c8b9ced950"),
  (`YMUvInterfaceCertified.LatPath.casesOn, "c3c13df2f7bb7680fff35895e3d3c0f609bcea46cb3706aae42ef558bdd67d4e"),
  (`YMUvInterfaceCertified.LatPath.cons, "d18fb4e6f8e987026f9cef316f192aa9c1e1011e162c619f4c5f5d3d281e8c12"),
  (`YMUvInterfaceCertified.LatPath.nil, "d314e53173a2288eeda383d4bb62ff70ae617a2378243abf2411c1ed3e18051c"),
  (`YMUvInterfaceCertified.LatPath.rec, "4c6d4998802fbac071a6a0db5b61f8d1674412d7c03a6413a69387284fb43dc2"),
  (`YMUvInterfaceCertified.PolyChain, "62b7dfc70acd26274e1f0b809ca150dff9ca5854d2afac946cca5d5c2e802395"),
  (`YMUvInterfaceCertified.PolyChain.link, "a707c39d0d9f8912381f7e63a78cdf158b64f486bcdce083289250153896705d"),
  (`YMUvInterfaceCertified.PolyChain.single, "0500acdf8f5ed6054272bc67c81569f005ebc54b97dcdcdf4f5ed207acbd5c56"),
  (`YMUvInterfaceCertified.PosRat, "d6f1e5ecc06a073e74c829fe98dbbe5a1405b76b66f9c269513781c62afdb228"),
  (`YMUvInterfaceCertified.PosRat.add, "c5c39dc961471d9d01588c9807cbaaf0db57f96c3ab7e2a791a4bfdd1de81c42"),
  (`YMUvInterfaceCertified.PosRat.add._proof_1, "8addbef4edbb8aabd329d5716c609290ebdcf346b9960726c497b9291fcca671"),
  (`YMUvInterfaceCertified.PosRat.add._proof_2, "c1f632aa61571322e62227b3bd6f30bfffe5a44410a7e5972b6ab97e417d7fda"),
  (`YMUvInterfaceCertified.PosRat.den, "82c8daa83a44175e1299c1ba23e6fc9f905ec0f7612b874510b4a149fc9de0bf"),
  (`YMUvInterfaceCertified.PosRat.den_pos, "e075fc019d60d38fe671281513005af31f1538e3e6639a0a27d70a53546a4574"),
  (`YMUvInterfaceCertified.PosRat.four, "d07dd1b03b68b0f070e86a3b5c864889484c1e87cb435f00022fce89c9b7682e"),
  (`YMUvInterfaceCertified.PosRat.four._proof_1, "bab7155c24f951000f7e4fee16e030e16b26799960e5aa15a9f579d52094f426"),
  (`YMUvInterfaceCertified.PosRat.le, "2c26dc59860040188adb8d338bfdd1981609a7b9dec250ddac7ad81973f81334"),
  (`YMUvInterfaceCertified.PosRat.mk, "30ba85808178613d88a686c767f82d63d00c1c9bdd555103016c4a054e18a19b"),
  (`YMUvInterfaceCertified.PosRat.mul, "a6aff634c3abcdbced9e862dc76f32364d2872c2cd7bb076ca79152235a22577"),
  (`YMUvInterfaceCertified.PosRat.mul._proof_1, "1f7cddb944bf191f5620f75cc26d5a1baaba7970e89b583be5433d629ab78b96"),
  (`YMUvInterfaceCertified.PosRat.num, "802bc81078b0b0aed9bf5ad9fbcf973d6c877deb5d41eea3e48cbc3e3fecf3fc"),
  (`YMUvInterfaceCertified.PosRat.num_pos, "2460c11082e57722f629d195da3be4f8566c27e62b55352c58a852933b26cdcf"),
  (`YMUvInterfaceCertified.PosRat.ofPosNat, "a212101015f29f754e3d9af006fa6e77daf03f6d6c10d86a66c13b9ba2da184c"),
  (`YMUvInterfaceCertified.PosRat.one, "e98436dbd9a19c32c3b8c176472e766597a8779eaa8bce2a5272caa4acde450f"),
  (`YMUvInterfaceCertified.PosRat.one._proof_1, "9fcbb943e2626762a1dc07b13c8d1acd38b63d53c4545e2cc3945d38a35ff887"),
  (`YMUvInterfaceCertified.PosRat.pow, "b0257760a9ec6124652fbd39e7f59062989ae31497efb25b96ec76489a1f195f"),
  (`YMUvInterfaceCertified.PosRat.pow._f, "8781ec7a160fede8bd16a0ebec892c0fa4cb24754e458e00fb4a84e8edb3019e"),
  (`YMUvInterfaceCertified.PosRat.pow.match_1, "21a9e6b67daa92b0c4171368b2af476d10e99d3071ee3b8d15cdfb157536c72d"),
  (`YMUvInterfaceCertified.PosRat.two, "92b72eec9ff6511c7e426b788dac955d0adb375d28c88110c0cbc5666b8018fa"),
  (`YMUvInterfaceCertified.PosRat.two._proof_1, "c2e2bdf926e4b790e338b50bd116a0e6ce706fbd2c0d42520c15d8e65049f763"),
  (`YMUvInterfaceCertified.VacuumPairing, "ed00fbb715d90e82e81b331841a5738d68d3eb81ce210d515f5485476b0bde25"),
  (`YMUvInterfaceCertified.VacuumPairing.ip, "1a3dca9c9c3e6cba86cbef7ab0643855222d94e598036c69f47229936972663a"),
  (`YMUvInterfaceCertified.VacuumPairing.mk, "e9fa567f6a9689ac6020642fb58c62d411dde2c5a40e3771b5c73351fc07249d"),
  (`YMUvInterfaceCertified.VacuumPairing.omega, "eef680a8145d7b7cd7bebfabab4ee697c931ab374aba545f05f4109cf2633bc4"),
  (`YMUvInterfaceCertified.VacuumPairing.smul, "5ed927f26d35d025fc67166159c5a4cf45b715d36b52307358a345a213e455f7"),
  (`YMUvInterfaceCertified.geomTailNum, "df5d84df2d3de87fe4888d4e18160a813c16ba686f523c4e0a24d7fe5fbc4162"),
  (`YMUvInterfaceCertified.geomTailNum._f, "0c143c5566b8d7949c82058775bcf19f13e609ad4acef3093dd793b400e5fefc"),
  (`YMUvInterfaceCertified.marchRec, "f0b8e3839c8b4e57fb4a3df352e826f078fffc27432c693fe77eaa5b7f9395da"),
  (`YMUvInterfaceCertified.marchRec._f, "6463866f6bc9f0fd6c5eab0c0fb8149069e5614ff865de59832a5a9180d3c751"),
  (`YMUvInterfaceCertified.pathSfCost, "4d92b80ef86746a83c9f6dd18ae76eeed8c6f7e5da6b9fa34a239f9f1797e1f4"),
  (`YMUvInterfaceCertified.pathSfCost._f, "6ee076a51fa36784a59ac596e29d7e726ac29c93c7641b1fd153e4088f3c4f3b"),
  (`YMUvInterfaceCertified.pathSfCost.match_1, "03f98d570063b1ae6d888a020f4063b44ff9a3024969e41010122d9e9962cffa"),
  (`YMUvInterfaceCertified.posSum, "bed927b86bd366146a91ba4eb16707c3f164ab0bdce6cf019c15d42143306b94"),
  (`YMUvInterfaceCertified.posSum._f, "c4920a639b2727bd0ebb1f6b64a8ff1e2e928da37dfa07f44973b6ddd3f7475e"),
  (`YMUvInterfaceCertified.sfBit, "76c6e7a956fead10aec3200318d0e61479f13a330f696abd0c9cfd917dfed1a7")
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
