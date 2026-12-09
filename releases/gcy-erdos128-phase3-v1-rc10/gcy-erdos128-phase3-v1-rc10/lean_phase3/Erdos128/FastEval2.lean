module

public import Erdos128.FastEval2Comb
public import Erdos128.FastEval2VMat
public import Erdos128.CertQAvg

@[expose] public section

namespace Erdos128

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

def famTreeB4 (idx : Nat) : NatTree :=
  match idx with
  | 3 => famTree_4_6_0
  | 4 => famTree_4_6_32
  | 5 => famTree_4_6_48
  | 6 => famTree_4_6_56
  | 7 => famTree_4_6_12
  | 8 => famTree_4_6_44
  | _ => famTree_4_6_30

def litBs4VMAvg : List (Nat × List (Nat × Nat) × Nat × V192 (V192 Int)) := [
  (3, [(0, 0), (0, 0), (0, 0), (0, 0)], 0, vm8_b3_avg),
  (4, [(0, 0), (0, 0), (1, 0), (1, 4)], 576, vm8_b4_avg),
  (5, [(0, 0), (1, 0), (1, 0), (2, 6)], 1096, vm8_b5_avg),
  (6, [(1, 0), (1, 0), (1, 0), (3, 7)], 1609, vm8_b6_avg),
  (7, [(1, 0), (1, 0), (1, 2), (1, 1)], 585, vm8_b7_avg),
  (8, [(1, 0), (1, 0), (2, 2), (2, 5)], 1161, vm8_b8_avg),
  (9, [(2, 0), (2, 0), (2, 3), (2, 3)], 1170, vm8_b9_avg)
]

def litBs6VMAvg : List (Nat × List (Nat × Nat) × Nat × V64 (V64 Int)) := [
  (10, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], 0, vm6_b10_avg),
  (11, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 16)], 36864, vm6_b11_avg),
  (12, [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (2, 24)], 70144, vm6_b12_avg),
  (13, [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (3, 28)], 102976, vm6_b13_avg),
  (14, [(0, 0), (0, 0), (1, 0), (1, 0), (1, 8), (1, 4)], 37440, vm6_b14_avg),
  (15, [(0, 0), (0, 0), (1, 0), (1, 0), (2, 8), (2, 20)], 74304, vm6_b15_avg),
  (16, [(0, 0), (0, 0), (2, 0), (2, 0), (2, 12), (2, 12)], 74880, vm6_b16_avg),
  (17, [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (4, 30)], 135752, vm6_b17_avg),
  (18, [(0, 0), (1, 0), (1, 0), (2, 0), (2, 12), (2, 10)], 74824, vm6_b18_avg),
  (19, [(0, 0), (1, 0), (2, 0), (2, 0), (3, 14), (2, 12)], 107656, vm6_b19_avg),
  (20, [(0, 0), (2, 0), (2, 0), (2, 0), (3, 14), (3, 14)], 111760, vm6_b20_avg),
  (21, [(0, 0), (2, 0), (2, 0), (2, 4), (2, 10), (2, 6)], 74896, vm6_b21_avg),
  (22, [(0, 0), (1, 0), (1, 2), (1, 0), (1, 0), (2, 24)], 70216, vm6_b22_avg),
  (23, [(0, 0), (1, 0), (2, 2), (1, 0), (1, 0), (3, 28)], 107080, vm6_b23_avg),
  (24, [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (5, 31)], 168521, vm6_b24_avg),
  (25, [(1, 0), (1, 0), (1, 0), (1, 0), (2, 12), (2, 3)], 74313, vm6_b25_avg),
  (26, [(1, 0), (1, 0), (1, 0), (1, 0), (3, 12), (3, 19)], 111177, vm6_b26_avg),
  (27, [(1, 0), (1, 0), (2, 0), (2, 0), (3, 14), (3, 13)], 111753, vm6_b27_avg),
  (28, [(1, 0), (1, 0), (1, 0), (1, 4), (1, 2), (1, 1)], 37449, vm6_b28_avg),
  (29, [(1, 0), (2, 0), (2, 0), (2, 4), (2, 10), (3, 7)], 107665, vm6_b29_avg),
  (30, [(1, 0), (1, 0), (1, 0), (2, 0), (2, 9), (3, 14)], 107593, vm6_b30_avg),
  (31, [(1, 0), (1, 0), (2, 0), (2, 0), (4, 15), (2, 12)], 140425, vm6_b31_avg),
  (32, [(1, 0), (2, 0), (2, 0), (2, 0), (4, 15), (3, 14)], 144529, vm6_b32_avg),
  (33, [(2, 0), (2, 0), (2, 0), (2, 0), (4, 15), (4, 15)], 148626, vm6_b33_avg),
  (34, [(2, 0), (2, 0), (2, 0), (2, 6), (2, 5), (2, 3)], 74898, vm6_b34_avg),
  (35, [(2, 0), (2, 0), (3, 2), (3, 2), (3, 13), (3, 13)], 112338, vm6_b35_avg),
  (36, [(1, 0), (1, 0), (2, 2), (2, 1), (1, 0), (3, 28)], 107593, vm6_b36_avg),
  (37, [(1, 0), (1, 0), (2, 2), (2, 1), (2, 8), (2, 20)], 74889, vm6_b37_avg),
  (38, [(1, 0), (1, 0), (3, 2), (3, 5), (2, 8), (2, 20)], 111753, vm6_b38_avg),
  (39, [(2, 0), (2, 0), (2, 2), (2, 1), (3, 12), (3, 19)], 111762, vm6_b39_avg),
  (40, [(3, 0), (3, 0), (3, 0), (3, 7), (3, 7), (3, 7)], 112347, vm6_b40_avg),
  (41, [(1, 0), (1, 1), (1, 0), (1, 0), (1, 0), (3, 28)], 102985, vm6_b41_avg),
  (42, [(1, 0), (1, 1), (1, 0), (1, 0), (2, 8), (2, 20)], 74313, vm6_b42_avg),
  (43, [(1, 0), (1, 1), (2, 0), (2, 0), (2, 12), (2, 12)], 74889, vm6_b43_avg),
  (44, [(1, 0), (2, 1), (1, 0), (1, 0), (1, 0), (4, 30)], 139849, vm6_b44_avg),
  (45, [(1, 0), (2, 1), (2, 0), (2, 0), (3, 14), (2, 12)], 107665, vm6_b45_avg),
  (46, [(1, 0), (3, 1), (2, 0), (2, 0), (3, 14), (3, 14)], 112273, vm6_b46_avg),
  (47, [(2, 0), (2, 1), (2, 0), (2, 0), (3, 14), (3, 13)], 111762, vm6_b47_avg)
]

def extMask6QR (g : Nat → Nat → Bool) (revRoots : List Nat) (u : Nat) : Nat × Nat :=
  match revRoots with
  | [r5, r4, r3, r2, r1, r0] =>
    ((if g r3 u then 1 else 0) + (if g r4 u then 2 else 0) + (if g r5 u then 4 else 0),
     (if g r0 u then 1 else 0) + (if g r1 u then 2 else 0) + (if g r2 u then 4 else 0))
  | _ => (0, 0)

def evalB0Fast (code : Nat) : Int :=
  11520000 * sumList stSub4 (fun (y, z) =>
    qGetSym qm3_b0
      (famTree_0_4_0.getD 0 (inducedCode4 code y))
      (famTree_0_4_0.getD 0 (inducedCode4 code z)))

def evalB4Fast (g : Nat → Nat → Bool) : Int :=
  160000 * sumList stSub4 (fun (sub, rem4) =>
    let sd := subDegsNat g sub
    let rec go : List (Nat × List (Nat × Nat) × Nat × V192 (V192 Int)) → Int
      | [] => 0
      | (idx, reqs, _, vm) :: rest =>
        match matchFirstRootRev g reqs sd [] 0 with
        | none => go rest
        | some revRoots =>
          let ft := famTreeB4 idx
          sumUnordPairs2_4 rem4 (fun x0 x1 y0 y1 =>
            let cy := extMask4Rev g revRoots x0 + 16 * extMask4Rev g revRoots x1 + (if g x0 x1 then 256 else 0)
            let cz := extMask4Rev g revRoots y0 + 16 * extMask4Rev g revRoots y1 + (if g y0 y1 then 256 else 0)
            V192.getNat (V192.getNat vm (ft.getD 0 cy)) (ft.getD 0 cz))
    go litBs4VMAvg)

def evalB6Fast (g : Nat → Nat → Bool) : Int :=
  40000 * sumList stSub6 (fun (rem2, sub) =>
    match rem2 with
    | [u, v] =>
      let sd := subDegsNat g sub
      let rec go : List (Nat × List (Nat × Nat) × Nat × V64 (V64 Int)) → Int
        | [] => 0
        | (_, reqs, _, vm) :: rest =>
          match matchFirstRootRev g reqs sd [] 0 with
          | none => go rest
          | some revRoots =>
            let qu := extMask6QR g revRoots u
            let qv := extMask6QR g revRoots v
            V64.getQR (V64.getQR vm qu.1 qu.2) qv.1 qv.2
      go litBs6VMAvg
    | _ => 0)

def sumSubs3_5 (s : List Nat) (f : Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d, e] =>
    f a b c + f a b d + f a b e + f a c d + f a c e + f a d e +
    f b c d + f b c e + f b d e + f c d e
  | _ => 0

def sumUnordPairs2_5 (s : List Nat) (f : Nat → Nat → Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d, e] =>
    sumUnordPairs2_4 [b, c, d, e] f + sumUnordPairs2_4 [a, c, d, e] f +
    sumUnordPairs2_4 [a, b, d, e] f + sumUnordPairs2_4 [a, b, c, e] f +
    sumUnordPairs2_4 [a, b, c, d] f
  | _ => 0

def sumSubs2_4_half (s : List Nat) (f : Nat → Nat → Int) : Int :=
  match s with
  | [a, b, c, d] => f a b + f a c + f a d + f b c + f b d + f c d
  | _ => 0

def evalK1Fast (g : Nat → Nat → Bool) : Int :=
  let wC : Int := 1000000000000000000000000
  let cSum := sumList stK1 (fun (r0, rem7) =>
    let d1c := sumSubs1_7 rem7 (fun x0 v1 v2 v3 v4 v5 v6 =>
      let gv := gapD1 false g r0 r0 x0
      let r6 := [v1, v2, v3, v4, v5, v6]
      let c0s := sumUnord3_6 r6 (fun y0 y1 y2 z0 z1 z2 =>
        Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0 y0 y1 y2)) +
        Int.ofNat (consLamTree_0.getD 0 (codeK1Ext3 g r0 z0 z1 z2)))
      let c4s := Int.ofNat ((consLamBST_1_7.find? (sigKey1_7 g r0 v1 v2 v3 v4 v5 v6)).getD 0)
      gv * (36 * c0s + 720 * c4s))
    let d4c := sumSubs3_7 rem7 (fun u v w x0 x1 x2 x3 =>
      6 * gapV_pad g r0 x0 x1 x2 x3 * Int.ofNat (consLamTree_1.getD 0 (codeK1Ext3 g r0 u v w)))
    d1c + d4c)
  let lSum := sumList stK1 (fun (r0, rem7) =>
    let d1l := sumSubs1_7 rem7 (fun x0 v1 v2 v3 v4 v5 v6 =>
      72 * gapD1 false g r0 r0 x0 * sumUnord3_6 [v1, v2, v3, v4, v5, v6] (fun y0 y1 y2 z0 z1 z2 =>
        qm4_l10.getRaw (famTree_1_4_0.getD 0 (codeK1Ext3 g r0 y0 y1 y2))
                       (famTree_1_4_0.getD 0 (codeK1Ext3 g r0 z0 z1 z2))))
    let d4l := sumSubs3_7 rem7 (fun u v w x0 x1 x2 x3 =>
      let fu := famTree_1_2_0.getD 0 (if g r0 u then 1 else 0)
      let fv := famTree_1_2_0.getD 0 (if g r0 v then 1 else 0)
      let fw := famTree_1_2_0.getD 0 (if g r0 w then 1 else 0)
      2 * gapV_pad g r0 x0 x1 x2 x3 * (qm1_l9.getRaw fu fv + qm1_l9.getRaw fu fw + qm1_l9.getRaw fv fw))
    d1l + d4l)
  wC * cSum + lSum

-- Precomputed per-(i, j) K2 caches (6 vertices, 15 pairs, 20 triples)
def evalK2PairTrue (g : Nat → Nat → Bool) (i j : Nat) (a b c d e f : Nat) : Int :=
  let wC : Int := 1000000000000000000000000
  let ca := codeExt1 g i j a; let cb := codeExt1 g i j b; let cc := codeExt1 g i j c
  let cd := codeExt1 g i j d; let ce := codeExt1 g i j e; let cf := codeExt1 g i j f
  let f0 := famTree_2_3_1.getD 0 ca; let f1 := famTree_2_3_1.getD 0 cb
  let f2 := famTree_2_3_1.getD 0 cc; let f3 := famTree_2_3_1.getD 0 cd
  let f4 := famTree_2_3_1.getD 0 ce; let f5 := famTree_2_3_1.getD 0 cf
  let c2ab := ca + 4 * cb + (if g a b then 16 else 0)
  let c2ac := ca + 4 * cc + (if g a c then 16 else 0)
  let c2ad := ca + 4 * cd + (if g a d then 16 else 0)
  let c2ae := ca + 4 * ce + (if g a e then 16 else 0)
  let c2af := ca + 4 * cf + (if g a f then 16 else 0)
  let c2bc := cb + 4 * cc + (if g b c then 16 else 0)
  let c2bd := cb + 4 * cd + (if g b d then 16 else 0)
  let c2be := cb + 4 * ce + (if g b e then 16 else 0)
  let c2bf := cb + 4 * cf + (if g b f then 16 else 0)
  let c2cd := cc + 4 * cd + (if g c d then 16 else 0)
  let c2ce := cc + 4 * ce + (if g c e then 16 else 0)
  let c2cf := cc + 4 * cf + (if g c f then 16 else 0)
  let c2de := cd + 4 * ce + (if g d e then 16 else 0)
  let c2df := cd + 4 * cf + (if g d f then 16 else 0)
  let c2ef := ce + 4 * cf + (if g e f then 16 else 0)
  let c3abc := c2ab + 32 * cc + (if g a c then 128 else 0) + (if g b c then 256 else 0)
  let c3abd := c2ab + 32 * cd + (if g a d then 128 else 0) + (if g b d then 256 else 0)
  let c3abe := c2ab + 32 * ce + (if g a e then 128 else 0) + (if g b e then 256 else 0)
  let c3abf := c2ab + 32 * cf + (if g a f then 128 else 0) + (if g b f then 256 else 0)
  let c3acd := c2ac + 32 * cd + (if g a d then 128 else 0) + (if g c d then 256 else 0)
  let c3ace := c2ac + 32 * ce + (if g a e then 128 else 0) + (if g c e then 256 else 0)
  let c3acf := c2ac + 32 * cf + (if g a f then 128 else 0) + (if g c f then 256 else 0)
  let c3ade := c2ad + 32 * ce + (if g a e then 128 else 0) + (if g d e then 256 else 0)
  let c3adf := c2ad + 32 * cf + (if g a f then 128 else 0) + (if g d f then 256 else 0)
  let c3aef := c2ae + 32 * cf + (if g a f then 128 else 0) + (if g e f then 256 else 0)
  let c3bcd := c2bc + 32 * cd + (if g b d then 128 else 0) + (if g c d then 256 else 0)
  let c3bce := c2bc + 32 * ce + (if g b e then 128 else 0) + (if g c e then 256 else 0)
  let c3bcf := c2bc + 32 * cf + (if g b f then 128 else 0) + (if g c f then 256 else 0)
  let c3bde := c2bd + 32 * ce + (if g b e then 128 else 0) + (if g d e then 256 else 0)
  let c3bdf := c2bd + 32 * cf + (if g b f then 128 else 0) + (if g d f then 256 else 0)
  let c3bef := c2be + 32 * cf + (if g b f then 128 else 0) + (if g e f then 256 else 0)
  let c3cde := c2cd + 32 * ce + (if g c e then 128 else 0) + (if g d e then 256 else 0)
  let c3cdf := c2cd + 32 * cf + (if g c f then 128 else 0) + (if g d f then 256 else 0)
  let c3cef := c2ce + 32 * cf + (if g c f then 128 else 0) + (if g e f then 256 else 0)
  let c3def := c2de + 32 * cf + (if g d f then 128 else 0) + (if g e f then 256 else 0)
  let q5 x := famTree_2_5_1.getD 0 x
  let b2 := 1440000 * (
    qGetSym qm6_b2_avg (q5 c3abc) (q5 c3def) + qGetSym qm6_b2_avg (q5 c3abd) (q5 c3cef) +
    qGetSym qm6_b2_avg (q5 c3abe) (q5 c3cdf) + qGetSym qm6_b2_avg (q5 c3abf) (q5 c3cde) +
    qGetSym qm6_b2_avg (q5 c3acd) (q5 c3bef) + qGetSym qm6_b2_avg (q5 c3ace) (q5 c3bdf) +
    qGetSym qm6_b2_avg (q5 c3acf) (q5 c3bde) + qGetSym qm6_b2_avg (q5 c3ade) (q5 c3bcf) +
    qGetSym qm6_b2_avg (q5 c3adf) (q5 c3bce) + qGetSym qm6_b2_avg (q5 c3aef) (q5 c3bcd))
  let term c2 fx fy x0 x1 x2 x3 :=
    let ge1 := gapE_mu true g i j x0 x1 x2 x3
    let ge2 := gapE_mu false g i j x0 x1 x2 x3
    2 * wC * (ge1 * Int.ofNat (lam23A.getD 0 c2) + ge2 * Int.ofNat (lam23B.getD 0 c2)) +
    2 * (ge1 * qm2_l78A.getRaw fx fy + ge2 * qm2_l78B.getRaw fx fy)
  let d4 :=
    term c2ab f0 f1 c d e f + term c2ac f0 f2 b d e f + term c2ad f0 f3 b c e f +
    term c2ae f0 f4 b c d f + term c2af f0 f5 b c d e + term c2bc f1 f2 a d e f +
    term c2bd f1 f3 a c e f + term c2be f1 f4 a c d f + term c2bf f1 f5 a c d e +
    term c2cd f2 f3 a b e f + term c2ce f2 f4 a b d f + term c2cf f2 f5 a b d e +
    term c2de f3 f4 a b c f + term c2df f3 f5 a b c e + term c2ef f4 f5 a b c d
  b2 + d4

def evalK2PairFalse (g : Nat → Nat → Bool) (i j : Nat) (a b c d e f : Nat) : Int :=
  let wC : Int := 1000000000000000000000000
  let ca := codeExt1 g i j a; let cb := codeExt1 g i j b; let cc := codeExt1 g i j c
  let cd := codeExt1 g i j d; let ce := codeExt1 g i j e; let cf := codeExt1 g i j f
  let fa := famTree_2_3_0.getD 0 ca; let fb := famTree_2_3_0.getD 0 cb
  let fc := famTree_2_3_0.getD 0 cc; let fd := famTree_2_3_0.getD 0 cd
  let fe := famTree_2_3_0.getD 0 ce; let ff := famTree_2_3_0.getD 0 cf
  let c2ab := ca + 4 * cb + (if g a b then 16 else 0)
  let c2ac := ca + 4 * cc + (if g a c then 16 else 0)
  let c2ad := ca + 4 * cd + (if g a d then 16 else 0)
  let c2ae := ca + 4 * ce + (if g a e then 16 else 0)
  let c2af := ca + 4 * cf + (if g a f then 16 else 0)
  let c2bc := cb + 4 * cc + (if g b c then 16 else 0)
  let c2bd := cb + 4 * cd + (if g b d then 16 else 0)
  let c2be := cb + 4 * ce + (if g b e then 16 else 0)
  let c2bf := cb + 4 * cf + (if g b f then 16 else 0)
  let c2cd := cc + 4 * cd + (if g c d then 16 else 0)
  let c2ce := cc + 4 * ce + (if g c e then 16 else 0)
  let c2cf := cc + 4 * cf + (if g c f then 16 else 0)
  let c2de := cd + 4 * ce + (if g d e then 16 else 0)
  let c2df := cd + 4 * cf + (if g d f then 16 else 0)
  let c2ef := ce + 4 * cf + (if g e f then 16 else 0)
  let p4ab := famTree_2_4_0.getD 0 c2ab; let p4ac := famTree_2_4_0.getD 0 c2ac
  let p4ad := famTree_2_4_0.getD 0 c2ad; let p4ae := famTree_2_4_0.getD 0 c2ae
  let p4af := famTree_2_4_0.getD 0 c2af; let p4bc := famTree_2_4_0.getD 0 c2bc
  let p4bd := famTree_2_4_0.getD 0 c2bd; let p4be := famTree_2_4_0.getD 0 c2be
  let p4bf := famTree_2_4_0.getD 0 c2bf; let p4cd := famTree_2_4_0.getD 0 c2cd
  let p4ce := famTree_2_4_0.getD 0 c2ce; let p4cf := famTree_2_4_0.getD 0 c2cf
  let p4de := famTree_2_4_0.getD 0 c2de; let p4df := famTree_2_4_0.getD 0 c2df
  let p4ef := famTree_2_4_0.getD 0 c2ef
  let c3abc := c2ab + 32 * cc + (if g a c then 128 else 0) + (if g b c then 256 else 0)
  let c3abd := c2ab + 32 * cd + (if g a d then 128 else 0) + (if g b d then 256 else 0)
  let c3abe := c2ab + 32 * ce + (if g a e then 128 else 0) + (if g b e then 256 else 0)
  let c3abf := c2ab + 32 * cf + (if g a f then 128 else 0) + (if g b f then 256 else 0)
  let c3acd := c2ac + 32 * cd + (if g a d then 128 else 0) + (if g c d then 256 else 0)
  let c3ace := c2ac + 32 * ce + (if g a e then 128 else 0) + (if g c e then 256 else 0)
  let c3acf := c2ac + 32 * cf + (if g a f then 128 else 0) + (if g c f then 256 else 0)
  let c3ade := c2ad + 32 * ce + (if g a e then 128 else 0) + (if g d e then 256 else 0)
  let c3adf := c2ad + 32 * cf + (if g a f then 128 else 0) + (if g d f then 256 else 0)
  let c3aef := c2ae + 32 * cf + (if g a f then 128 else 0) + (if g e f then 256 else 0)
  let c3bcd := c2bc + 32 * cd + (if g b d then 128 else 0) + (if g c d then 256 else 0)
  let c3bce := c2bc + 32 * ce + (if g b e then 128 else 0) + (if g c e then 256 else 0)
  let c3bcf := c2bc + 32 * cf + (if g b f then 128 else 0) + (if g c f then 256 else 0)
  let c3bde := c2bd + 32 * ce + (if g b e then 128 else 0) + (if g d e then 256 else 0)
  let c3bdf := c2bd + 32 * cf + (if g b f then 128 else 0) + (if g d f then 256 else 0)
  let c3bef := c2be + 32 * cf + (if g b f then 128 else 0) + (if g e f then 256 else 0)
  let c3cde := c2cd + 32 * ce + (if g c e then 128 else 0) + (if g d e then 256 else 0)
  let c3cdf := c2cd + 32 * cf + (if g c f then 128 else 0) + (if g d f then 256 else 0)
  let c3cef := c2ce + 32 * cf + (if g c f then 128 else 0) + (if g e f then 256 else 0)
  let c3def := c2de + 32 * cf + (if g d f then 128 else 0) + (if g e f then 256 else 0)
  let p5abc := famTree_2_5_0.getD 0 c3abc; let p5abd := famTree_2_5_0.getD 0 c3abd
  let p5abe := famTree_2_5_0.getD 0 c3abe; let p5abf := famTree_2_5_0.getD 0 c3abf
  let p5acd := famTree_2_5_0.getD 0 c3acd; let p5ace := famTree_2_5_0.getD 0 c3ace
  let p5acf := famTree_2_5_0.getD 0 c3acf; let p5ade := famTree_2_5_0.getD 0 c3ade
  let p5adf := famTree_2_5_0.getD 0 c3adf; let p5aef := famTree_2_5_0.getD 0 c3aef
  let p5bcd := famTree_2_5_0.getD 0 c3bcd; let p5bce := famTree_2_5_0.getD 0 c3bce
  let p5bcf := famTree_2_5_0.getD 0 c3bcf; let p5bde := famTree_2_5_0.getD 0 c3bde
  let p5bdf := famTree_2_5_0.getD 0 c3bdf; let p5bef := famTree_2_5_0.getD 0 c3bef
  let p5cde := famTree_2_5_0.getD 0 c3cde; let p5cdf := famTree_2_5_0.getD 0 c3cdf
  let p5cef := famTree_2_5_0.getD 0 c3cef; let p5def := famTree_2_5_0.getD 0 c3def
  let l5abc := Int.ofNat (lam5_avg.getD 0 c3abc); let l5abd := Int.ofNat (lam5_avg.getD 0 c3abd)
  let l5abe := Int.ofNat (lam5_avg.getD 0 c3abe); let l5abf := Int.ofNat (lam5_avg.getD 0 c3abf)
  let l5acd := Int.ofNat (lam5_avg.getD 0 c3acd); let l5ace := Int.ofNat (lam5_avg.getD 0 c3ace)
  let l5acf := Int.ofNat (lam5_avg.getD 0 c3acf); let l5ade := Int.ofNat (lam5_avg.getD 0 c3ade)
  let l5adf := Int.ofNat (lam5_avg.getD 0 c3adf); let l5aef := Int.ofNat (lam5_avg.getD 0 c3aef)
  let l5bcd := Int.ofNat (lam5_avg.getD 0 c3bcd); let l5bce := Int.ofNat (lam5_avg.getD 0 c3bce)
  let l5bcf := Int.ofNat (lam5_avg.getD 0 c3bcf); let l5bde := Int.ofNat (lam5_avg.getD 0 c3bde)
  let l5bdf := Int.ofNat (lam5_avg.getD 0 c3bdf); let l5bef := Int.ofNat (lam5_avg.getD 0 c3bef)
  let l5cde := Int.ofNat (lam5_avg.getD 0 c3cde); let l5cdf := Int.ofNat (lam5_avg.getD 0 c3cdf)
  let l5cef := Int.ofNat (lam5_avg.getD 0 c3cef); let l5def := Int.ofNat (lam5_avg.getD 0 c3def)
  let l6abc := Int.ofNat (lam6_avg.getD 0 c3abc); let l6abd := Int.ofNat (lam6_avg.getD 0 c3abd)
  let l6abe := Int.ofNat (lam6_avg.getD 0 c3abe); let l6abf := Int.ofNat (lam6_avg.getD 0 c3abf)
  let l6acd := Int.ofNat (lam6_avg.getD 0 c3acd); let l6ace := Int.ofNat (lam6_avg.getD 0 c3ace)
  let l6acf := Int.ofNat (lam6_avg.getD 0 c3acf); let l6ade := Int.ofNat (lam6_avg.getD 0 c3ade)
  let l6adf := Int.ofNat (lam6_avg.getD 0 c3adf); let l6aef := Int.ofNat (lam6_avg.getD 0 c3aef)
  let l6bcd := Int.ofNat (lam6_avg.getD 0 c3bcd); let l6bce := Int.ofNat (lam6_avg.getD 0 c3bce)
  let l6bcf := Int.ofNat (lam6_avg.getD 0 c3bcf); let l6bde := Int.ofNat (lam6_avg.getD 0 c3bde)
  let l6bdf := Int.ofNat (lam6_avg.getD 0 c3bdf); let l6bef := Int.ofNat (lam6_avg.getD 0 c3bef)
  let l6cde := Int.ofNat (lam6_avg.getD 0 c3cde); let l6cdf := Int.ofNat (lam6_avg.getD 0 c3cdf)
  let l6cef := Int.ofNat (lam6_avg.getD 0 c3cef); let l6def := Int.ofNat (lam6_avg.getD 0 c3def)
  let dca := gapD1 true g i j a; let dcb := gapD1 true g i j b; let dcc := gapD1 true g i j c
  let dcd := gapD1 true g i j d; let dce := gapD1 true g i j e; let dcf := gapD1 true g i j f
  let dna := -dca; let dnb := -dcb; let dnc := -dcc
  let dnd := -dcd; let dne := -dce; let dnf := -dcf
  let k2a_1 := sigKey2_7 g i j b c d e f; let k2a_2 := sigKey2_7 g j i b c d e f
  let k2b_1 := sigKey2_7 g i j a c d e f; let k2b_2 := sigKey2_7 g j i a c d e f
  let k2c_1 := sigKey2_7 g i j a b d e f; let k2c_2 := sigKey2_7 g j i a b d e f
  let k2d_1 := sigKey2_7 g i j a b c e f; let k2d_2 := sigKey2_7 g j i a b c e f
  let k2e_1 := sigKey2_7 g i j a b c d f; let k2e_2 := sigKey2_7 g j i a b c d f
  let k2f_1 := sigKey2_7 g i j a b c d e; let k2f_2 := sigKey2_7 g j i a b c d e
  let bst12 k1 k2 := Int.ofNat ((consLamBST_2_7_C.find? k1).getD 0 + (consLamBST_2_7_C.find? k2).getD 0)
  let bst13 k1 k2 := Int.ofNat ((consLamBST_2_7_N.find? k1).getD 0 + (consLamBST_2_7_N.find? k2).getD 0)
  let sum5_l5_na := l5bcd + l5bce + l5bcf + l5bde + l5bdf + l5bef + l5cde + l5cdf + l5cef + l5def
  let sum5_l5_nb := l5acd + l5ace + l5acf + l5ade + l5adf + l5aef + l5cde + l5cdf + l5cef + l5def
  let sum5_l5_nc := l5abd + l5abe + l5abf + l5ade + l5adf + l5aef + l5bde + l5bdf + l5bef + l5def
  let sum5_l5_nd := l5abc + l5abe + l5abf + l5ace + l5acf + l5aef + l5bce + l5bcf + l5bef + l5cef
  let sum5_l5_ne := l5abc + l5abd + l5abf + l5acd + l5acf + l5adf + l5bcd + l5bcf + l5bdf + l5cdf
  let sum5_l5_nf := l5abc + l5abd + l5abe + l5acd + l5ace + l5ade + l5bcd + l5bce + l5bde + l5cde
  let sum5_l6_na := l6bcd + l6bce + l6bcf + l6bde + l6bdf + l6bef + l6cde + l6cdf + l6cef + l6def
  let sum5_l6_nb := l6acd + l6ace + l6acf + l6ade + l6adf + l6aef + l6cde + l6cdf + l6cef + l6def
  let sum5_l6_nc := l6abd + l6abe + l6abf + l6ade + l6adf + l6aef + l6bde + l6bdf + l6bef + l6def
  let sum5_l6_nd := l6abc + l6abe + l6abf + l6ace + l6acf + l6aef + l6bce + l6bcf + l6bef + l6cef
  let sum5_l6_ne := l6abc + l6abd + l6abf + l6acd + l6acf + l6adf + l6bcd + l6bcf + l6bdf + l6cdf
  let sum5_l6_nf := l6abc + l6abd + l6abe + l6acd + l6ace + l6ade + l6bcd + l6bce + l6bde + l6cde
  let c1_C :=
    dca * (12 * sum5_l5_na + 120 * bst12 k2a_1 k2a_2) +
    dcb * (12 * sum5_l5_nb + 120 * bst12 k2b_1 k2b_2) +
    dcc * (12 * sum5_l5_nc + 120 * bst12 k2c_1 k2c_2) +
    dcd * (12 * sum5_l5_nd + 120 * bst12 k2d_1 k2d_2) +
    dce * (12 * sum5_l5_ne + 120 * bst12 k2e_1 k2e_2) +
    dcf * (12 * sum5_l5_nf + 120 * bst12 k2f_1 k2f_2)
  let c1_N :=
    dna * (12 * sum5_l6_na + 120 * bst13 k2a_1 k2a_2) +
    dnb * (12 * sum5_l6_nb + 120 * bst13 k2b_1 k2b_2) +
    dnc * (12 * sum5_l6_nc + 120 * bst13 k2c_1 k2c_2) +
    dnd * (12 * sum5_l6_nd + 120 * bst13 k2d_1 k2d_2) +
    dne * (12 * sum5_l6_ne + 120 * bst13 k2e_1 k2e_2) +
    dnf * (12 * sum5_l6_nf + 120 * bst13 k2f_1 k2f_2)
  let l10 x := Int.ofNat (lam10_avg.getD 0 x)
  let l10ab := l10 c2ab; let l10ac := l10 c2ac; let l10ad := l10 c2ad; let l10ae := l10 c2ae; let l10af := l10 c2af
  let l10bc := l10 c2bc; let l10bd := l10 c2bd; let l10be := l10 c2be; let l10bf := l10 c2bf
  let l10cd := l10 c2cd; let l10ce := l10 c2ce; let l10cf := l10 c2cf
  let l10de := l10 c2de; let l10df := l10 c2df; let l10ef := l10 c2ef
  let homC x0 x1 s4 v2 v3 v4 v5 :=
    let gc := gapC_hom g i j x0 x1
    let c14 := Int.ofNat ((consLamBST_2_6.find? (sigKey2_6 g i j v2 v3 v4 v5)).getD 0 +
                          (consLamBST_2_6.find? (sigKey2_6 g j i v2 v3 v4 v5)).getD 0)
    gc * (4 * s4 + 24 * c14)
  let c2_C :=
    homC a b (l10cd + l10ce + l10cf + l10de + l10df + l10ef) c d e f +
    homC a c (l10bd + l10be + l10bf + l10de + l10df + l10ef) b d e f +
    homC a d (l10bc + l10be + l10bf + l10ce + l10cf + l10ef) b c e f +
    homC a e (l10bc + l10bd + l10bf + l10cd + l10cf + l10df) b c d f +
    homC a f (l10bc + l10bd + l10be + l10cd + l10ce + l10de) b c d e +
    homC b c (l10ad + l10ae + l10af + l10de + l10df + l10ef) a d e f +
    homC b d (l10ac + l10ae + l10af + l10ce + l10cf + l10ef) a c e f +
    homC b e (l10ac + l10ad + l10af + l10cd + l10cf + l10df) a c d f +
    homC b f (l10ac + l10ad + l10ae + l10cd + l10ce + l10de) a c d e +
    homC c d (l10ab + l10ae + l10af + l10be + l10bf + l10ef) a b e f +
    homC c e (l10ab + l10ad + l10af + l10bd + l10bf + l10df) a b d f +
    homC c f (l10ab + l10ad + l10ae + l10bd + l10be + l10de) a b d e +
    homC d e (l10ab + l10ac + l10af + l10bc + l10bf + l10cf) a b c f +
    homC d f (l10ab + l10ac + l10ae + l10bc + l10be + l10ce) a b c e +
    homC e f (l10ab + l10ac + l10ad + l10bc + l10bd + l10cd) a b c d
  let shru x0 x1 x2 c3 :=
    6 * (gapC_shr_u g i j x0 x1 x2 * Int.ofNat (lam78A.getD 0 c3) +
         gapC_shr_u g j i x0 x1 x2 * Int.ofNat (lam78B.getD 0 c3))
  let c3_C :=
    shru a b c c3def + shru a b d c3cef + shru a b e c3cdf + shru a b f c3cde +
    shru a c d c3bef + shru a c e c3bdf + shru a c f c3bde +
    shru a d e c3bcf + shru a d f c3bce + shru a e f c3bcd +
    shru b c d c3aef + shru b c e c3adf + shru b c f c3ade +
    shru b d e c3acf + shru b d f c3ace + shru b e f c3acd +
    shru c d e c3abf + shru c d f c3abe + shru c e f c3abd +
    shru d e f c3abc
  let shrsym c2 x0 x1 x2 x3 := 2 * gapC_shr_sym g i j x0 x1 x2 x3 * Int.ofNat (lam9_avg.getD 0 c2)
  let c4_C :=
    shrsym c2ab c d e f + shrsym c2ac b d e f + shrsym c2ad b c e f +
    shrsym c2ae b c d f + shrsym c2af b c d e + shrsym c2bc a d e f +
    shrsym c2bd a c e f + shrsym c2be a c d f + shrsym c2bf a c d e +
    shrsym c2cd a b e f + shrsym c2ce a b d f + shrsym c2cf a b d e +
    shrsym c2de a b c f + shrsym c2df a b c e + shrsym c2ef a b c d
  let npad c2 x0 x1 x2 x3 := 2 * gapN_pad g i j x0 x1 x2 x3 * Int.ofNat (lam11_avg.getD 0 c2)
  let c4_N :=
    npad c2ab c d e f + npad c2ac b d e f + npad c2ad b c e f +
    npad c2ae b c d f + npad c2af b c d e + npad c2bc a d e f +
    npad c2bd a c e f + npad c2be a c d f + npad c2bf a c d e +
    npad c2cd a b e f + npad c2ce a b d f + npad c2cf a b d e +
    npad c2de a b c f + npad c2df a b c e + npad c2ef a b c d
  let q0 p q := qm4_l0_avg.getRaw p q
  let q1 p q := qm4_l1_avg.getRaw p q
  let q6 p q := qm4_l6_avg.getRaw p q
  let u2_4 q x12 x13 x14 x23 x24 x34 := q x12 x34 + q x13 x24 + q x14 x23
  let u2_5 q p12 p13 p14 p15 p23 p24 p25 p34 p35 p45 :=
    u2_4 q p23 p24 p25 p34 p35 p45 +
    u2_4 q p13 p14 p15 p34 p35 p45 +
    u2_4 q p12 p14 p15 p24 p25 p45 +
    u2_4 q p12 p13 p15 p23 p25 p35 +
    u2_4 q p12 p13 p14 p23 p24 p34
  let l1_C :=
    8 * dca * u2_5 q0 p4bc p4bd p4be p4bf p4cd p4ce p4cf p4de p4df p4ef +
    8 * dcb * u2_5 q0 p4ac p4ad p4ae p4af p4cd p4ce p4cf p4de p4df p4ef +
    8 * dcc * u2_5 q0 p4ab p4ad p4ae p4af p4bd p4be p4bf p4de p4df p4ef +
    8 * dcd * u2_5 q0 p4ab p4ac p4ae p4af p4bc p4be p4bf p4ce p4cf p4ef +
    8 * dce * u2_5 q0 p4ab p4ac p4ad p4af p4bc p4bd p4bf p4cd p4cf p4df +
    8 * dcf * u2_5 q0 p4ab p4ac p4ad p4ae p4bc p4bd p4be p4cd p4ce p4de
  let l1_N :=
    8 * dna * u2_5 q1 p4bc p4bd p4be p4bf p4cd p4ce p4cf p4de p4df p4ef +
    8 * dnb * u2_5 q1 p4ac p4ad p4ae p4af p4cd p4ce p4cf p4de p4df p4ef +
    8 * dnc * u2_5 q1 p4ab p4ad p4ae p4af p4bd p4be p4bf p4de p4df p4ef +
    8 * dnd * u2_5 q1 p4ab p4ac p4ae p4af p4bc p4be p4bf p4ce p4cf p4ef +
    8 * dne * u2_5 q1 p4ab p4ac p4ad p4af p4bc p4bd p4bf p4cd p4cf p4df +
    8 * dnf * u2_5 q1 p4ab p4ac p4ad p4ae p4bc p4bd p4be p4cd p4ce p4de
  let l2_C :=
    8 * gapC_hom g i j a b * u2_4 q6 p4cd p4ce p4cf p4de p4df p4ef +
    8 * gapC_hom g i j a c * u2_4 q6 p4bd p4be p4bf p4de p4df p4ef +
    8 * gapC_hom g i j a d * u2_4 q6 p4bc p4be p4bf p4ce p4cf p4ef +
    8 * gapC_hom g i j a e * u2_4 q6 p4bc p4bd p4bf p4cd p4cf p4df +
    8 * gapC_hom g i j a f * u2_4 q6 p4bc p4bd p4be p4cd p4ce p4de +
    8 * gapC_hom g i j b c * u2_4 q6 p4ad p4ae p4af p4de p4df p4ef +
    8 * gapC_hom g i j b d * u2_4 q6 p4ac p4ae p4af p4ce p4cf p4ef +
    8 * gapC_hom g i j b e * u2_4 q6 p4ac p4ad p4af p4cd p4cf p4df +
    8 * gapC_hom g i j b f * u2_4 q6 p4ac p4ad p4ae p4cd p4ce p4de +
    8 * gapC_hom g i j c d * u2_4 q6 p4ab p4ae p4af p4be p4bf p4ef +
    8 * gapC_hom g i j c e * u2_4 q6 p4ab p4ad p4af p4bd p4bf p4df +
    8 * gapC_hom g i j c f * u2_4 q6 p4ab p4ad p4ae p4bd p4be p4de +
    8 * gapC_hom g i j d e * u2_4 q6 p4ab p4ac p4af p4bc p4bf p4cf +
    8 * gapC_hom g i j d f * u2_4 q6 p4ab p4ac p4ae p4bc p4be p4ce +
    8 * gapC_hom g i j e f * u2_4 q6 p4ab p4ac p4ad p4bc p4bd p4cd
  let l23t x0 x1 x2 u v w :=
    let l23a := qm2_l23A.getRaw u v + qm2_l23A.getRaw u w + qm2_l23A.getRaw v w
    let l23b := qm2_l23B.getRaw u v + qm2_l23B.getRaw u w + qm2_l23B.getRaw v w
    2 * (gapC_shr_u g i j x0 x1 x2 * l23a + gapC_shr_u g j i x0 x1 x2 * l23b)
  let l3_C :=
    l23t a b c fd fe ff + l23t a b d fc fe ff + l23t a b e fc fd ff + l23t a b f fc fd fe +
    l23t a c d fb fe ff + l23t a c e fb fd ff + l23t a c f fb fd fe +
    l23t a d e fb fc ff + l23t a d f fb fc fe + l23t a e f fb fc fd +
    l23t b c d fa fe ff + l23t b c e fa fd ff + l23t b c f fa fd fe +
    l23t b d e fa fc ff + l23t b d f fa fc fe + l23t b e f fa fc fd +
    l23t c d e fa fb ff + l23t c d f fa fb fe + l23t c e f fa fb fd +
    l23t d e f fa fb fc
  let l4t fu fv x0 x1 x2 x3 := 2 * gapC_shr_sym g i j x0 x1 x2 x3 * qm2_l4_avg.getRaw fu fv
  let l4_C :=
    l4t fa fb c d e f + l4t fa fc b d e f + l4t fa fd b c e f + l4t fa fe b c d f + l4t fa ff b c d e +
    l4t fb fc a d e f + l4t fb fd a c e f + l4t fb fe a c d f + l4t fb ff a c d e +
    l4t fc fd a b e f + l4t fc fe a b d f + l4t fc ff a b d e +
    l4t fd fe a b c f + l4t fd ff a b c e + l4t fe ff a b c d
  let l5t fu fv x0 x1 x2 x3 := 2 * gapN_pad g i j x0 x1 x2 x3 * qm2_l5_avg.getRaw fu fv
  let l4_N :=
    l5t fa fb c d e f + l5t fa fc b d e f + l5t fa fd b c e f + l5t fa fe b c d f + l5t fa ff b c d e +
    l5t fb fc a d e f + l5t fb fd a c e f + l5t fb fe a c d f + l5t fb ff a c d e +
    l5t fc fd a b e f + l5t fc fe a b d f + l5t fc ff a b d e +
    l5t fd fe a b c f + l5t fd ff a b c e + l5t fe ff a b c d
  let su q :=
    q p5abc p5def + q p5abd p5cef + q p5abe p5cdf + q p5abf p5cde +
    q p5acd p5bef + q p5ace p5bdf + q p5acf p5bde +
    q p5ade p5bcf + q p5adf p5bce + q p5aef p5bcd
  let b1 := 1440000 * su (qGetSym qm6_b1_avg)
  let l11 := 1440000 * su (qGetSym qm6_l11_avg)
  let l12 := 1440000 * su (qGetSym qm6_l12_avg)
  let cVal := wC * (c1_C + c2_C + c3_C + c4_C) + (l1_C + l2_C + l3_C + l4_C + l11)
  let nVal := wC * (c1_N + c4_N) + (l1_N + l4_N + l12)
  b1 + intMax cVal nVal

def evalK2Fast (g : Nat → Nat → Bool) : Int :=
  sumList stPairsLt (fun (i, j, rem6) =>
    match rem6 with
    | [a, b, c, d, e, f] =>
      if g i j then evalK2PairTrue g i j a b c d e f
      else evalK2PairFalse g i j a b c d e f
    | _ => 0)

def evalHostFast4 (code : Nat) : Int :=
  let gm := mkGMat code
  let g := gm.get
  evalB0Fast code + evalB4Fast g + evalB6Fast g + evalK1Fast g + evalK2Fast g

theorem host61_fast_neg : evalHostFast4 14712832 < 0 := by decide
theorem host380_fast_neg : evalHostFast4 218271960 < 0 := by decide
theorem host0_fast_neg : evalHostFast4 0 < 0 := by decide

end Erdos128
