module

public import Erdos128.CertFlagFams
public import Erdos128.CertSquares0
public import Erdos128.CertSquares1
public import Erdos128.CertSquares2
public import Erdos128.CertSquares3
public import Erdos128.CertSquares4
public import Erdos128.CertSquares5
public import Erdos128.CertSquares6
public import Erdos128.CertSquares7

@[expose] public section

namespace Erdos128

/-!
# Exact Integer-Scaled Level-8 Certificate (`cert0253`) for `253/10000`
-/

def cert0253Blocks : List FastBlock := [
  { k := 0, a := 4, typeCode := 0, weight := 20000, fam := (fun cy => famTree_0_4_0.getD 0 (cy >>> 0)), squaresPN := blockSquares_0_p0 ++ blockSquares_0_p1 },
  { k := 2, a := 3, typeCode := 0, weight := 20000, fam := (fun cy => famTree_2_5_0.getD 0 (cy >>> 1)), squaresPN := blockSquares_1_p0 ++ blockSquares_1_p1 ++ blockSquares_1_p2 ++ blockSquares_1_p3 ++ blockSquares_1_p4 ++ blockSquares_1_p5 ++ blockSquares_1_p6 ++ blockSquares_1_p7 ++ blockSquares_1_p8 ++ blockSquares_1_p9 ++ blockSquares_1_p10 ++ blockSquares_1_p11 },
  { k := 2, a := 3, typeCode := 1, weight := 20000, fam := (fun cy => famTree_2_5_1.getD 0 (cy >>> 1)), squaresPN := blockSquares_2_p0 ++ blockSquares_2_p1 ++ blockSquares_2_p2 ++ blockSquares_2_p3 ++ blockSquares_2_p4 ++ blockSquares_2_p5 ++ blockSquares_2_p6 },
  { k := 4, a := 2, typeCode := 0, weight := 20000, fam := (fun cy => famTree_4_6_0.getD 0 (cy >>> 6)), squaresPN := blockSquares_3_p0 ++ blockSquares_3_p1 ++ blockSquares_3_p2 ++ blockSquares_3_p3 ++ blockSquares_3_p4 ++ blockSquares_3_p5 ++ blockSquares_3_p6 ++ blockSquares_3_p7 ++ blockSquares_3_p8 ++ blockSquares_3_p9 ++ blockSquares_3_p10 ++ blockSquares_3_p11 ++ blockSquares_3_p12 ++ blockSquares_3_p13 ++ blockSquares_3_p14 ++ blockSquares_3_p15 ++ blockSquares_3_p16 ++ blockSquares_3_p17 ++ blockSquares_3_p18 ++ blockSquares_3_p19 ++ blockSquares_3_p20 ++ blockSquares_3_p21 ++ blockSquares_3_p22 ++ blockSquares_3_p23 ++ blockSquares_3_p24 ++ blockSquares_3_p25 ++ blockSquares_3_p26 ++ blockSquares_3_p27 ++ blockSquares_3_p28 ++ blockSquares_3_p29 ++ blockSquares_3_p30 ++ blockSquares_3_p31 ++ blockSquares_3_p32 ++ blockSquares_3_p33 ++ blockSquares_3_p34 ++ blockSquares_3_p35 },
  { k := 4, a := 2, typeCode := 32, weight := 20000, fam := (fun cy => famTree_4_6_32.getD 0 (cy >>> 6)), squaresPN := blockSquares_4_p0 ++ blockSquares_4_p1 ++ blockSquares_4_p2 ++ blockSquares_4_p3 ++ blockSquares_4_p4 ++ blockSquares_4_p5 ++ blockSquares_4_p6 ++ blockSquares_4_p7 ++ blockSquares_4_p8 ++ blockSquares_4_p9 ++ blockSquares_4_p10 ++ blockSquares_4_p11 ++ blockSquares_4_p12 ++ blockSquares_4_p13 ++ blockSquares_4_p14 ++ blockSquares_4_p15 ++ blockSquares_4_p16 ++ blockSquares_4_p17 ++ blockSquares_4_p18 ++ blockSquares_4_p19 ++ blockSquares_4_p20 ++ blockSquares_4_p21 },
  { k := 4, a := 2, typeCode := 48, weight := 20000, fam := (fun cy => famTree_4_6_48.getD 0 (cy >>> 6)), squaresPN := blockSquares_5_p0 ++ blockSquares_5_p1 ++ blockSquares_5_p2 ++ blockSquares_5_p3 ++ blockSquares_5_p4 ++ blockSquares_5_p5 ++ blockSquares_5_p6 ++ blockSquares_5_p7 ++ blockSquares_5_p8 ++ blockSquares_5_p9 ++ blockSquares_5_p10 ++ blockSquares_5_p11 ++ blockSquares_5_p12 ++ blockSquares_5_p13 ++ blockSquares_5_p14 ++ blockSquares_5_p15 ++ blockSquares_5_p16 },
  { k := 4, a := 2, typeCode := 56, weight := 20000, fam := (fun cy => famTree_4_6_56.getD 0 (cy >>> 6)), squaresPN := blockSquares_6_p0 ++ blockSquares_6_p1 ++ blockSquares_6_p2 ++ blockSquares_6_p3 ++ blockSquares_6_p4 ++ blockSquares_6_p5 ++ blockSquares_6_p6 ++ blockSquares_6_p7 ++ blockSquares_6_p8 ++ blockSquares_6_p9 ++ blockSquares_6_p10 ++ blockSquares_6_p11 ++ blockSquares_6_p12 ++ blockSquares_6_p13 },
  { k := 4, a := 2, typeCode := 12, weight := 20000, fam := (fun cy => famTree_4_6_12.getD 0 (cy >>> 6)), squaresPN := blockSquares_7_p0 ++ blockSquares_7_p1 ++ blockSquares_7_p2 ++ blockSquares_7_p3 ++ blockSquares_7_p4 ++ blockSquares_7_p5 ++ blockSquares_7_p6 ++ blockSquares_7_p7 ++ blockSquares_7_p8 ++ blockSquares_7_p9 ++ blockSquares_7_p10 ++ blockSquares_7_p11 ++ blockSquares_7_p12 ++ blockSquares_7_p13 },
  { k := 4, a := 2, typeCode := 44, weight := 20000, fam := (fun cy => famTree_4_6_44.getD 0 (cy >>> 6)), squaresPN := blockSquares_8_p0 ++ blockSquares_8_p1 ++ blockSquares_8_p2 ++ blockSquares_8_p3 ++ blockSquares_8_p4 ++ blockSquares_8_p5 ++ blockSquares_8_p6 ++ blockSquares_8_p7 ++ blockSquares_8_p8 ++ blockSquares_8_p9 ++ blockSquares_8_p10 ++ blockSquares_8_p11 },
  { k := 4, a := 2, typeCode := 30, weight := 20000, fam := (fun cy => famTree_4_6_30.getD 0 (cy >>> 6)), squaresPN := blockSquares_9_p0 ++ blockSquares_9_p1 ++ blockSquares_9_p2 ++ blockSquares_9_p3 ++ blockSquares_9_p4 ++ blockSquares_9_p5 ++ blockSquares_9_p6 ++ blockSquares_9_p7 ++ blockSquares_9_p8 ++ blockSquares_9_p9 },
  { k := 6, a := 1, typeCode := 0, weight := 20000, fam := (fun cy => famTree_6_7_0.getD 0 (cy >>> 15)), squaresPN := blockSquares_10_p0 ++ blockSquares_10_p1 ++ blockSquares_10_p2 ++ blockSquares_10_p3 ++ blockSquares_10_p4 ++ blockSquares_10_p5 ++ blockSquares_10_p6 ++ blockSquares_10_p7 ++ blockSquares_10_p8 ++ blockSquares_10_p9 ++ blockSquares_10_p10 ++ blockSquares_10_p11 ++ blockSquares_10_p12 },
  { k := 6, a := 1, typeCode := 16384, weight := 20000, fam := (fun cy => famTree_6_7_16384.getD 0 (cy >>> 15)), squaresPN := blockSquares_11_p0 ++ blockSquares_11_p1 ++ blockSquares_11_p2 ++ blockSquares_11_p3 ++ blockSquares_11_p4 ++ blockSquares_11_p5 ++ blockSquares_11_p6 ++ blockSquares_11_p7 ++ blockSquares_11_p8 ++ blockSquares_11_p9 },
  { k := 6, a := 1, typeCode := 24576, weight := 20000, fam := (fun cy => famTree_6_7_24576.getD 0 (cy >>> 15)), squaresPN := blockSquares_12_p0 ++ blockSquares_12_p1 ++ blockSquares_12_p2 ++ blockSquares_12_p3 ++ blockSquares_12_p4 ++ blockSquares_12_p5 ++ blockSquares_12_p6 ++ blockSquares_12_p7 },
  { k := 6, a := 1, typeCode := 28672, weight := 20000, fam := (fun cy => famTree_6_7_28672.getD 0 (cy >>> 15)), squaresPN := blockSquares_13_p0 ++ blockSquares_13_p1 ++ blockSquares_13_p2 ++ blockSquares_13_p3 ++ blockSquares_13_p4 ++ blockSquares_13_p5 ++ blockSquares_13_p6 ++ blockSquares_13_p7 },
  { k := 6, a := 1, typeCode := 4608, weight := 20000, fam := (fun cy => famTree_6_7_4608.getD 0 (cy >>> 15)), squaresPN := blockSquares_14_p0 ++ blockSquares_14_p1 ++ blockSquares_14_p2 ++ blockSquares_14_p3 ++ blockSquares_14_p4 ++ blockSquares_14_p5 ++ blockSquares_14_p6 ++ blockSquares_14_p7 },
  { k := 6, a := 1, typeCode := 20992, weight := 20000, fam := (fun cy => famTree_6_7_20992.getD 0 (cy >>> 15)), squaresPN := blockSquares_15_p0 ++ blockSquares_15_p1 ++ blockSquares_15_p2 ++ blockSquares_15_p3 ++ blockSquares_15_p4 ++ blockSquares_15_p5 ++ blockSquares_15_p6 },
  { k := 6, a := 1, typeCode := 13056, weight := 20000, fam := (fun cy => famTree_6_7_13056.getD 0 (cy >>> 15)), squaresPN := blockSquares_16_p0 ++ blockSquares_16_p1 ++ blockSquares_16_p2 ++ blockSquares_16_p3 ++ blockSquares_16_p4 ++ blockSquares_16_p5 },
  { k := 6, a := 1, typeCode := 30720, weight := 20000, fam := (fun cy => famTree_6_7_30720.getD 0 (cy >>> 15)), squaresPN := blockSquares_17_p0 ++ blockSquares_17_p1 ++ blockSquares_17_p2 ++ blockSquares_17_p3 ++ blockSquares_17_p4 ++ blockSquares_17_p5 ++ blockSquares_17_p6 },
  { k := 6, a := 1, typeCode := 11008, weight := 20000, fam := (fun cy => famTree_6_7_11008.getD 0 (cy >>> 15)), squaresPN := blockSquares_18_p0 ++ blockSquares_18_p1 ++ blockSquares_18_p2 ++ blockSquares_18_p3 ++ blockSquares_18_p4 ++ blockSquares_18_p5 },
  { k := 6, a := 1, typeCode := 13184, weight := 20000, fam := (fun cy => famTree_6_7_13184.getD 0 (cy >>> 15)), squaresPN := blockSquares_19_p0 ++ blockSquares_19_p1 ++ blockSquares_19_p2 ++ blockSquares_19_p3 ++ blockSquares_19_p4 },
  { k := 6, a := 1, typeCode := 15232, weight := 20000, fam := (fun cy => famTree_6_7_15232.getD 0 (cy >>> 15)), squaresPN := blockSquares_20_p0 ++ blockSquares_20_p1 ++ blockSquares_20_p2 ++ blockSquares_20_p3 ++ blockSquares_20_p4 },
  { k := 6, a := 1, typeCode := 6816, weight := 20000, fam := (fun cy => famTree_6_7_6816.getD 0 (cy >>> 15)), squaresPN := blockSquares_21_p0 ++ blockSquares_21_p1 ++ blockSquares_21_p2 ++ blockSquares_21_p3 ++ blockSquares_21_p4 },
  { k := 6, a := 1, typeCode := 24580, weight := 20000, fam := (fun cy => famTree_6_7_24580.getD 0 (cy >>> 15)), squaresPN := blockSquares_22_p0 ++ blockSquares_22_p1 ++ blockSquares_22_p2 ++ blockSquares_22_p3 ++ blockSquares_22_p4 ++ blockSquares_22_p5 },
  { k := 6, a := 1, typeCode := 28676, weight := 20000, fam := (fun cy => famTree_6_7_28676.getD 0 (cy >>> 15)), squaresPN := blockSquares_23_p0 ++ blockSquares_23_p1 ++ blockSquares_23_p2 ++ blockSquares_23_p3 ++ blockSquares_23_p4 ++ blockSquares_23_p5 },
  { k := 6, a := 1, typeCode := 31744, weight := 20000, fam := (fun cy => famTree_6_7_31744.getD 0 (cy >>> 15)), squaresPN := blockSquares_24_p0 ++ blockSquares_24_p1 ++ blockSquares_24_p2 ++ blockSquares_24_p3 ++ blockSquares_24_p4 ++ blockSquares_24_p5 ++ blockSquares_24_p6 },
  { k := 6, a := 1, typeCode := 3840, weight := 20000, fam := (fun cy => famTree_6_7_3840.getD 0 (cy >>> 15)), squaresPN := blockSquares_25_p0 ++ blockSquares_25_p1 ++ blockSquares_25_p2 ++ blockSquares_25_p3 ++ blockSquares_25_p4 },
  { k := 6, a := 1, typeCode := 20224, weight := 20000, fam := (fun cy => famTree_6_7_20224.getD 0 (cy >>> 15)), squaresPN := blockSquares_26_p0 ++ blockSquares_26_p1 ++ blockSquares_26_p2 ++ blockSquares_26_p3 ++ blockSquares_26_p4 },
  { k := 6, a := 1, typeCode := 14208, weight := 20000, fam := (fun cy => famTree_6_7_14208.getD 0 (cy >>> 15)), squaresPN := blockSquares_27_p0 ++ blockSquares_27_p1 ++ blockSquares_27_p2 ++ blockSquares_27_p3 ++ blockSquares_27_p4 },
  { k := 6, a := 1, typeCode := 1184, weight := 20000, fam := (fun cy => famTree_6_7_1184.getD 0 (cy >>> 15)), squaresPN := blockSquares_28_p0 ++ blockSquares_28_p1 ++ blockSquares_28_p2 ++ blockSquares_28_p3 ++ blockSquares_28_p4 ++ blockSquares_28_p5 },
  { k := 6, a := 1, typeCode := 7840, weight := 20000, fam := (fun cy => famTree_6_7_7840.getD 0 (cy >>> 15)), squaresPN := blockSquares_29_p0 ++ blockSquares_29_p1 ++ blockSquares_29_p2 ++ blockSquares_29_p3 },
  { k := 6, a := 1, typeCode := 14912, weight := 20000, fam := (fun cy => famTree_6_7_14912.getD 0 (cy >>> 15)), squaresPN := blockSquares_30_p0 ++ blockSquares_30_p1 ++ blockSquares_30_p2 ++ blockSquares_30_p3 ++ blockSquares_30_p4 },
  { k := 6, a := 1, typeCode := 13248, weight := 20000, fam := (fun cy => famTree_6_7_13248.getD 0 (cy >>> 15)), squaresPN := blockSquares_31_p0 ++ blockSquares_31_p1 ++ blockSquares_31_p2 ++ blockSquares_31_p3 ++ blockSquares_31_p4 },
  { k := 6, a := 1, typeCode := 15296, weight := 20000, fam := (fun cy => famTree_6_7_15296.getD 0 (cy >>> 15)), squaresPN := blockSquares_32_p0 ++ blockSquares_32_p1 ++ blockSquares_32_p2 ++ blockSquares_32_p3 },
  { k := 6, a := 1, typeCode := 16320, weight := 20000, fam := (fun cy => famTree_6_7_16320.getD 0 (cy >>> 15)), squaresPN := blockSquares_33_p0 ++ blockSquares_33_p1 ++ blockSquares_33_p2 ++ blockSquares_33_p3 },
  { k := 6, a := 1, typeCode := 3440, weight := 20000, fam := (fun cy => famTree_6_7_3440.getD 0 (cy >>> 15)), squaresPN := blockSquares_34_p0 ++ blockSquares_34_p1 ++ blockSquares_34_p2 ++ blockSquares_34_p3 },
  { k := 6, a := 1, typeCode := 14164, weight := 20000, fam := (fun cy => famTree_6_7_14164.getD 0 (cy >>> 15)), squaresPN := blockSquares_35_p0 ++ blockSquares_35_p1 ++ blockSquares_35_p2 ++ blockSquares_35_p3 },
  { k := 6, a := 1, typeCode := 28684, weight := 20000, fam := (fun cy => famTree_6_7_28684.getD 0 (cy >>> 15)), squaresPN := blockSquares_36_p0 ++ blockSquares_36_p1 ++ blockSquares_36_p2 ++ blockSquares_36_p3 ++ blockSquares_36_p4 },
  { k := 6, a := 1, typeCode := 21004, weight := 20000, fam := (fun cy => famTree_6_7_21004.getD 0 (cy >>> 15)), squaresPN := blockSquares_37_p0 ++ blockSquares_37_p1 ++ blockSquares_37_p2 ++ blockSquares_37_p3 ++ blockSquares_37_p4 },
  { k := 6, a := 1, typeCode := 21036, weight := 20000, fam := (fun cy => famTree_6_7_21036.getD 0 (cy >>> 15)), squaresPN := blockSquares_38_p0 ++ blockSquares_38_p1 ++ blockSquares_38_p2 ++ blockSquares_38_p3 },
  { k := 6, a := 1, typeCode := 20236, weight := 20000, fam := (fun cy => famTree_6_7_20236.getD 0 (cy >>> 15)), squaresPN := blockSquares_39_p0 ++ blockSquares_39_p1 ++ blockSquares_39_p2 ++ blockSquares_39_p3 },
  { k := 6, a := 1, typeCode := 7672, weight := 20000, fam := (fun cy => famTree_6_7_7672.getD 0 (cy >>> 15)), squaresPN := blockSquares_40_p0 ++ blockSquares_40_p1 ++ blockSquares_40_p2 },
  { k := 6, a := 1, typeCode := 28673, weight := 20000, fam := (fun cy => famTree_6_7_28673.getD 0 (cy >>> 15)), squaresPN := blockSquares_41_p0 ++ blockSquares_41_p1 ++ blockSquares_41_p2 ++ blockSquares_41_p3 ++ blockSquares_41_p4 ++ blockSquares_41_p5 },
  { k := 6, a := 1, typeCode := 20993, weight := 20000, fam := (fun cy => famTree_6_7_20993.getD 0 (cy >>> 15)), squaresPN := blockSquares_42_p0 ++ blockSquares_42_p1 ++ blockSquares_42_p2 ++ blockSquares_42_p3 ++ blockSquares_42_p4 },
  { k := 6, a := 1, typeCode := 13057, weight := 20000, fam := (fun cy => famTree_6_7_13057.getD 0 (cy >>> 15)), squaresPN := blockSquares_43_p0 ++ blockSquares_43_p1 ++ blockSquares_43_p2 ++ blockSquares_43_p3 ++ blockSquares_43_p4 },
  { k := 6, a := 1, typeCode := 30721, weight := 20000, fam := (fun cy => famTree_6_7_30721.getD 0 (cy >>> 15)), squaresPN := blockSquares_44_p0 ++ blockSquares_44_p1 ++ blockSquares_44_p2 ++ blockSquares_44_p3 ++ blockSquares_44_p4 ++ blockSquares_44_p5 },
  { k := 6, a := 1, typeCode := 13185, weight := 20000, fam := (fun cy => famTree_6_7_13185.getD 0 (cy >>> 15)), squaresPN := blockSquares_45_p0 ++ blockSquares_45_p1 ++ blockSquares_45_p2 ++ blockSquares_45_p3 },
  { k := 6, a := 1, typeCode := 15233, weight := 20000, fam := (fun cy => famTree_6_7_15233.getD 0 (cy >>> 15)), squaresPN := blockSquares_46_p0 ++ blockSquares_46_p1 ++ blockSquares_46_p2 ++ blockSquares_46_p3 },
  { k := 6, a := 1, typeCode := 14209, weight := 20000, fam := (fun cy => famTree_6_7_14209.getD 0 (cy >>> 15)), squaresPN := blockSquares_47_p0 ++ blockSquares_47_p1 ++ blockSquares_47_p2 ++ blockSquares_47_p3 }
]

def cert0253Cons : List FastCons := [
  { name := .V_deg, a := 3, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_0.getD 0 (cy >>> 0)) },
  { name := .V_pad, a := 3, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_1.getD 0 (cy >>> 0)) },
  { name := .E_mu1, a := 2, typeCode := 1, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_2.getD 0 (cy >>> 1)) },
  { name := .E_mu2, a := 2, typeCode := 1, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_3.getD 0 (cy >>> 1)) },
  { name := .V_deg, a := 6, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => (consLamBST_1_7.find? (sigKey 1 7 cy)).getD 0) },
  { name := .C_reg, a := 3, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_5.getD 0 (cy >>> 1)) },
  { name := .N_reg, a := 3, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_6.getD 0 (cy >>> 1)) },
  { name := .C_shr_u, a := 3, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_7.getD 0 (cy >>> 1)) },
  { name := .C_shr_w, a := 3, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_8.getD 0 (cy >>> 1)) },
  { name := .C_shr_sym, a := 2, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_9.getD 0 (cy >>> 1)) },
  { name := .C_hom, a := 2, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_10.getD 0 (cy >>> 1)) },
  { name := .N_pad, a := 2, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => consLamTree_11.getD 0 (cy >>> 1)) },
  { name := .C_reg, a := 5, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => (consLamBST_2_7_C.find? (sigKey 2 7 cy)).getD 0) },
  { name := .N_reg, a := 5, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => (consLamBST_2_7_N.find? (sigKey 2 7 cy)).getD 0) },
  { name := .C_hom, a := 4, typeCode := 0, weight := 1000000000000000000000000, lam := (fun cy => (consLamBST_2_6.find? (sigKey 2 6 cy)).getD 0) }
]

def cert0253Locs : List FastLoc := [
  { name := .C_reg, a := 2, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_4_0.getD 0 (cy >>> 1)), squaresPN := locSquares_0_p0 ++ locSquares_0_p1 ++ locSquares_0_p2 },
  { name := .N_reg, a := 2, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_4_0.getD 0 (cy >>> 1)), squaresPN := locSquares_1_p0 ++ locSquares_1_p1 ++ locSquares_1_p2 },
  { name := .C_shr_u, a := 1, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_3_0.getD 0 (cy >>> 1)), squaresPN := locSquares_2 },
  { name := .C_shr_w, a := 1, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_3_0.getD 0 (cy >>> 1)), squaresPN := locSquares_3 },
  { name := .C_shr_sym, a := 1, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_3_0.getD 0 (cy >>> 1)), squaresPN := locSquares_4 },
  { name := .N_pad, a := 1, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_3_0.getD 0 (cy >>> 1)), squaresPN := locSquares_5 },
  { name := .C_hom, a := 2, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_4_0.getD 0 (cy >>> 1)), squaresPN := locSquares_6_p0 ++ locSquares_6_p1 ++ locSquares_6_p2 },
  { name := .E_mu1, a := 1, typeCode := 1, weight := 1, fam := (fun cy => famTree_2_3_1.getD 0 (cy >>> 1)), squaresPN := locSquares_7 },
  { name := .E_mu2, a := 1, typeCode := 1, weight := 1, fam := (fun cy => famTree_2_3_1.getD 0 (cy >>> 1)), squaresPN := locSquares_8 },
  { name := .V_pad, a := 1, typeCode := 0, weight := 1, fam := (fun cy => famTree_1_2_0.getD 0 (cy >>> 0)), squaresPN := locSquares_9 },
  { name := .V_deg, a := 3, typeCode := 0, weight := 1, fam := (fun cy => famTree_1_4_0.getD 0 (cy >>> 0)), squaresPN := locSquares_10_p0 ++ locSquares_10_p1 ++ locSquares_10_p2 },
  { name := .C_sq, a := 3, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_5_0.getD 0 (cy >>> 1)), squaresPN := locSquares_11_p0 ++ locSquares_11_p1 ++ locSquares_11_p2 ++ locSquares_11_p3 ++ locSquares_11_p4 ++ locSquares_11_p5 ++ locSquares_11_p6 ++ locSquares_11_p7 ++ locSquares_11_p8 ++ locSquares_11_p9 ++ locSquares_11_p10 ++ locSquares_11_p11 },
  { name := .N_sq, a := 3, typeCode := 0, weight := 1, fam := (fun cy => famTree_2_5_0.getD 0 (cy >>> 1)), squaresPN := locSquares_12_p0 ++ locSquares_12_p1 ++ locSquares_12_p2 ++ locSquares_12_p3 ++ locSquares_12_p4 ++ locSquares_12_p5 ++ locSquares_12_p6 ++ locSquares_12_p7 ++ locSquares_12_p8 ++ locSquares_12_p9 ++ locSquares_12_p10 ++ locSquares_12_p11 }
]

def cert0253Fast : FastCertData :=
  { blocks := cert0253Blocks, cons := cert0253Cons, locs := cert0253Locs }

def cert0253 : CertData8 :=
  cert0253Fast.toCertData8

def cert0253MetaValidBool : Bool :=
  (cert0253Fast.blocks.all fun b => b.k + 2 * b.a == 8) &&
  (cert0253Fast.cons.all fun c =>
    (specMeta c.name).1 + (specMeta c.name).2.1 + c.a ≤ 8 &&
    c.typeCode == (if c.name == .E_mu1 || c.name == .E_mu2 then 1 else 0)) &&
  (cert0253Fast.locs.all fun l =>
    (specMeta l.name).1 + (specMeta l.name).2.1 + 2 * l.a ≤ 8 &&
    l.typeCode == (if l.name == .E_mu1 || l.name == .E_mu2 then 1 else 0))

theorem cert0253MetaValidBool_true : cert0253MetaValidBool = true := by decide

theorem cert0253_valid : CertDataValid cert0253 := by
  have hm := cert0253MetaValidBool_true
  unfold cert0253MetaValidBool at hm
  have h12 := Bool.and_eq_true _ _ |>.mp hm
  have h1 := Bool.and_eq_true _ _ |>.mp h12.1
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨fb, hfb, rfl⟩ := List.mem_map.mp hb
    exact of_decide_eq_true (List.all_eq_true.mp h1.1 fb hfb)
  · intro c hc
    obtain ⟨fc, hfc, rfl⟩ := List.mem_map.mp hc
    have hok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h1.2 fc hfc)
    refine ⟨of_decide_eq_true hok.1, of_decide_eq_true hok.2, fun _ => ?_⟩
    exact (by decide : permIndex ([] : List AdjSwap8) ⟨0, by decide⟩ ≠ permIndex ([] : List AdjSwap8) ⟨1, by decide⟩)
  · intro l hl
    obtain ⟨fl, hfl, rfl⟩ := List.mem_map.mp hl
    have hok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h12.2 fl hfl)
    refine ⟨of_decide_eq_true hok.1, of_decide_eq_true hok.2, fun _ => ?_⟩
    exact (by decide : permIndex ([] : List AdjSwap8) ⟨0, by decide⟩ ≠ permIndex ([] : List AdjSwap8) ⟨1, by decide⟩)

theorem cert0253_fastInv : FastCertInv cert0253Fast := by
  have hm := cert0253MetaValidBool_true
  unfold cert0253MetaValidBool at hm
  have h12 := Bool.and_eq_true _ _ |>.mp hm
  have h1 := Bool.and_eq_true _ _ |>.mp h12.1
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have hk := of_decide_eq_true (List.all_eq_true.mp h1.1 b hb)
    refine ⟨hk, ?_⟩
    simp only [cert0253Fast, cert0253Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_0_4_0_lt _, famTree_0_4_0_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_2_5_0_lt _, famTree_2_5_0_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_2_5_1_lt _, famTree_2_5_1_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_4_6_0_lt _, famTree_4_6_0_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_4_6_32_lt _, famTree_4_6_32_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_4_6_48_lt _, famTree_4_6_48_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_4_6_56_lt _, famTree_4_6_56_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_4_6_12_lt _, famTree_4_6_12_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_4_6_44_lt _, famTree_4_6_44_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_4_6_30_lt _, famTree_4_6_30_perm_inv⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_0_lt _, famPermInv_singleton 6 0 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_16384_lt _, famPermInv_singleton 6 16384 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_24576_lt _, famPermInv_singleton 6 24576 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_28672_lt _, famPermInv_singleton 6 28672 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_4608_lt _, famPermInv_singleton 6 4608 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_20992_lt _, famPermInv_singleton 6 20992 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_13056_lt _, famPermInv_singleton 6 13056 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_30720_lt _, famPermInv_singleton 6 30720 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_11008_lt _, famPermInv_singleton 6 11008 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_13184_lt _, famPermInv_singleton 6 13184 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_15232_lt _, famPermInv_singleton 6 15232 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_6816_lt _, famPermInv_singleton 6 6816 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_24580_lt _, famPermInv_singleton 6 24580 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_28676_lt _, famPermInv_singleton 6 28676 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_31744_lt _, famPermInv_singleton 6 31744 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_3840_lt _, famPermInv_singleton 6 3840 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_20224_lt _, famPermInv_singleton 6 20224 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_14208_lt _, famPermInv_singleton 6 14208 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_1184_lt _, famPermInv_singleton 6 1184 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_7840_lt _, famPermInv_singleton 6 7840 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_14912_lt _, famPermInv_singleton 6 14912 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_13248_lt _, famPermInv_singleton 6 13248 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_15296_lt _, famPermInv_singleton 6 15296 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_16320_lt _, famPermInv_singleton 6 16320 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_3440_lt _, famPermInv_singleton 6 3440 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_14164_lt _, famPermInv_singleton 6 14164 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_28684_lt _, famPermInv_singleton 6 28684 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_21004_lt _, famPermInv_singleton 6 21004 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_21036_lt _, famPermInv_singleton 6 21036 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_20236_lt _, famPermInv_singleton 6 20236 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_7672_lt _, famPermInv_singleton 6 7672 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_28673_lt _, famPermInv_singleton 6 28673 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_20993_lt _, famPermInv_singleton 6 20993 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_13057_lt _, famPermInv_singleton 6 13057 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_30721_lt _, famPermInv_singleton 6 30721 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_13185_lt _, famPermInv_singleton 6 13185 _⟩
    rcases hb with rfl | hb
    · exact ⟨fun cy => famTree_6_7_15233_lt _, famPermInv_singleton 6 15233 _⟩
    subst hb; exact ⟨fun cy => famTree_6_7_14209_lt _, famPermInv_singleton 6 14209 _⟩
  · intro c hc
    have hok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h1.2 c hc)
    refine ⟨of_decide_eq_true hok.1, of_decide_eq_true hok.2, ?_⟩
    simp only [cert0253Fast, cert0253Cons, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc
    · exact consLamTree_0_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_1_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_2_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_3_perm_inv
    rcases hc with rfl | hc
    · exact famPermInv_of_sigKey 1 6 0 (fun s => (consLamBST_1_7.find? s).getD 0)
    rcases hc with rfl | hc
    · exact consLamTree_5_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_6_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_7_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_8_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_9_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_10_perm_inv
    rcases hc with rfl | hc
    · exact consLamTree_11_perm_inv
    rcases hc with rfl | hc
    · exact famPermInv_of_sigKey 2 5 0 (fun s => (consLamBST_2_7_C.find? s).getD 0)
    rcases hc with rfl | hc
    · exact famPermInv_of_sigKey 2 5 0 (fun s => (consLamBST_2_7_N.find? s).getD 0)
    subst hc; exact famPermInv_of_sigKey 2 4 0 (fun s => (consLamBST_2_6.find? s).getD 0)
  · intro l hl
    have hok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h12.2 l hl)
    refine ⟨of_decide_eq_true hok.1, of_decide_eq_true hok.2, ?_⟩
    simp only [cert0253Fast, cert0253Locs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_4_0_lt _, famTree_2_4_0_perm_inv⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_4_0_lt _, famTree_2_4_0_perm_inv⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_3_0_lt _, famPermInv_singleton 2 0 _⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_3_0_lt _, famPermInv_singleton 2 0 _⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_3_0_lt _, famPermInv_singleton 2 0 _⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_3_0_lt _, famPermInv_singleton 2 0 _⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_4_0_lt _, famTree_2_4_0_perm_inv⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_3_1_lt _, famPermInv_singleton 2 1 _⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_3_1_lt _, famPermInv_singleton 2 1 _⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_1_2_0_lt _, famPermInv_singleton 1 0 _⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_1_4_0_lt _, famTree_1_4_0_perm_inv⟩
    rcases hl with rfl | hl
    · exact ⟨fun cy => famTree_2_5_0_lt _, famTree_2_5_0_perm_inv⟩
    subst hl; exact ⟨fun cy => famTree_2_5_0_lt _, famTree_2_5_0_perm_inv⟩

end Erdos128

end