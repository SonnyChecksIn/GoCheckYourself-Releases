module

public import Erdos128.CertQColsChk0
public import Erdos128.CertQColsChk1
public import Erdos128.CertQColsChk2
public import Erdos128.CertQColsChk3
public import Erdos128.CertQColsChk4
public import Erdos128.CertQColsChk5
public import Erdos128.CertQColsChk6
public import Erdos128.CertQColsChk7
public import Erdos128.CertQColsChk8
public import Erdos128.CertQ_S00
public import Erdos128.CertQ_S01
public import Erdos128.CertQ_S02
public import Erdos128.CertQ_S03
public import Erdos128.CertQ_S04
public import Erdos128.CertQ_S05
public import Erdos128.CertQ_S06
public import Erdos128.CertQ_S07
public import Erdos128.CertQ_S08
public import Erdos128.CertQ_S09
public import Erdos128.CertQ_S10
public import Erdos128.CertQ_S11
public import Erdos128.CertQ_S12
public import Erdos128.CertQ_S13
public import Erdos128.CertQ_S14
public import Erdos128.CertQ_S15
public import Erdos128.CertQ_S16
public import Erdos128.CertQ_S17
public import Erdos128.CertQ_S18
public import Erdos128.CertQ_S19
public import Erdos128.CertQ_S20
public import Erdos128.CertQ_S21
public import Erdos128.CertQ_S22
public import Erdos128.CertQ_S23
public import Erdos128.CertQ_S24
public import Erdos128.CertQ_S25
public import Erdos128.CertQ_S26
public import Erdos128.CertQ_S27
public import Erdos128.CertQ_S28
public import Erdos128.CertQ_S29
public import Erdos128.CertQ_S30
public import Erdos128.CertQ_S31
public import Erdos128.CertQ_S32
public import Erdos128.CertQ_S33
public import Erdos128.CertQ_S34
public import Erdos128.CertQ_S35
public import Erdos128.CertQ_S36
public import Erdos128.CertQ_S37
public import Erdos128.CertQ_S38
public import Erdos128.CertQ_S39
public import Erdos128.CertQ_S40

@[expose] public section

namespace Erdos128

theorem checkMatSlicesFrom_step {ws : List Nat} {cols : List (List SInt)}
    {start n next : Nat} {sl : List (List Int)} {sls : List (List (List Int))}
    (h1 : checkMatSlicePN ws cols start sl = true)
    (hlen : sl.length = n)
    (hnext : start + n = next)
    (h2 : checkMatSlicesFrom ws cols next sls = true) :
    checkMatSlicesFrom ws cols start (sl :: sls) = true := by
  subst hnext; simp [checkMatSlicesFrom, h1, hlen, h2]

theorem checkColsSlicesFrom_step {sqs : List (Nat × VecTree)}
    {start n next : Nat} {sl : List (List SInt)} {sls : List (List (List SInt))}
    (h1 : checkColsRange sqs start sl = true)
    (hlen : sl.length = n)
    (hnext : start + n = next)
    (h2 : checkColsSlicesFrom sqs next sls = true) :
    checkColsSlicesFrom sqs start (sl :: sls) = true := by
  subst hnext; simp [checkColsSlicesFrom, h1, hlen, h2]

theorem famTree_0_4_0_lt_nf_7 (idx : Nat) : famTree_0_4_0.getD 0 idx < 7 :=
  NatTree.allLt_sound 7 famTree_0_4_0 (by decide) idx

theorem famTree_2_5_0_lt_nf_57 (idx : Nat) : famTree_2_5_0.getD 0 idx < 57 :=
  NatTree.allLt_sound 57 famTree_2_5_0 (by decide) idx

theorem famTree_2_5_1_lt_nf_34 (idx : Nat) : famTree_2_5_1.getD 0 idx < 34 :=
  NatTree.allLt_sound 34 famTree_2_5_1 (by decide) idx

theorem famTree_4_6_0_lt_nf_177 (idx : Nat) : famTree_4_6_0.getD 0 idx < 177 :=
  NatTree.allLt_sound 177 famTree_4_6_0 (by decide) idx

theorem famTree_4_6_32_lt_nf_110 (idx : Nat) : famTree_4_6_32.getD 0 idx < 110 :=
  NatTree.allLt_sound 110 famTree_4_6_32 (by decide) idx

theorem famTree_4_6_48_lt_nf_81 (idx : Nat) : famTree_4_6_48.getD 0 idx < 81 :=
  NatTree.allLt_sound 81 famTree_4_6_48 (by decide) idx

theorem famTree_4_6_56_lt_nf_67 (idx : Nat) : famTree_4_6_56.getD 0 idx < 67 :=
  NatTree.allLt_sound 67 famTree_4_6_56 (by decide) idx

theorem famTree_4_6_12_lt_nf_70 (idx : Nat) : famTree_4_6_12.getD 0 idx < 70 :=
  NatTree.allLt_sound 70 famTree_4_6_12 (by decide) idx

theorem famTree_4_6_44_lt_nf_57 (idx : Nat) : famTree_4_6_44.getD 0 idx < 57 :=
  NatTree.allLt_sound 57 famTree_4_6_44 (by decide) idx

theorem famTree_4_6_30_lt_nf_46 (idx : Nat) : famTree_4_6_30.getD 0 idx < 46 :=
  NatTree.allLt_sound 46 famTree_4_6_30 (by decide) idx

theorem famTree_6_7_0_lt_nf_64 (idx : Nat) : famTree_6_7_0.getD 0 idx < 64 :=
  NatTree.allLt_sound 64 famTree_6_7_0 (by decide) idx

theorem famTree_6_7_16384_lt_nf_48 (idx : Nat) : famTree_6_7_16384.getD 0 idx < 48 :=
  NatTree.allLt_sound 48 famTree_6_7_16384 (by decide) idx

theorem famTree_6_7_24576_lt_nf_40 (idx : Nat) : famTree_6_7_24576.getD 0 idx < 40 :=
  NatTree.allLt_sound 40 famTree_6_7_24576 (by decide) idx

theorem famTree_6_7_28672_lt_nf_36 (idx : Nat) : famTree_6_7_28672.getD 0 idx < 36 :=
  NatTree.allLt_sound 36 famTree_6_7_28672 (by decide) idx

theorem famTree_6_7_4608_lt_nf_36 (idx : Nat) : famTree_6_7_4608.getD 0 idx < 36 :=
  NatTree.allLt_sound 36 famTree_6_7_4608 (by decide) idx

theorem famTree_6_7_20992_lt_nf_32 (idx : Nat) : famTree_6_7_20992.getD 0 idx < 32 :=
  NatTree.allLt_sound 32 famTree_6_7_20992 (by decide) idx

theorem famTree_6_7_13056_lt_nf_28 (idx : Nat) : famTree_6_7_13056.getD 0 idx < 28 :=
  NatTree.allLt_sound 28 famTree_6_7_13056 (by decide) idx

theorem famTree_6_7_30720_lt_nf_34 (idx : Nat) : famTree_6_7_30720.getD 0 idx < 34 :=
  NatTree.allLt_sound 34 famTree_6_7_30720 (by decide) idx

theorem famTree_6_7_11008_lt_nf_26 (idx : Nat) : famTree_6_7_11008.getD 0 idx < 26 :=
  NatTree.allLt_sound 26 famTree_6_7_11008 (by decide) idx

theorem famTree_6_7_13184_lt_nf_24 (idx : Nat) : famTree_6_7_13184.getD 0 idx < 24 :=
  NatTree.allLt_sound 24 famTree_6_7_13184 (by decide) idx

theorem famTree_6_7_15232_lt_nf_22 (idx : Nat) : famTree_6_7_15232.getD 0 idx < 22 :=
  NatTree.allLt_sound 22 famTree_6_7_15232 (by decide) idx

theorem famTree_6_7_6816_lt_nf_22 (idx : Nat) : famTree_6_7_6816.getD 0 idx < 22 :=
  NatTree.allLt_sound 22 famTree_6_7_6816 (by decide) idx

theorem famTree_6_7_24580_lt_nf_30 (idx : Nat) : famTree_6_7_24580.getD 0 idx < 30 :=
  NatTree.allLt_sound 30 famTree_6_7_24580 (by decide) idx

theorem famTree_6_7_28676_lt_nf_28 (idx : Nat) : famTree_6_7_28676.getD 0 idx < 28 :=
  NatTree.allLt_sound 28 famTree_6_7_28676 (by decide) idx

theorem famTree_6_7_31744_lt_nf_33 (idx : Nat) : famTree_6_7_31744.getD 0 idx < 33 :=
  NatTree.allLt_sound 33 famTree_6_7_31744 (by decide) idx

theorem famTree_6_7_3840_lt_nf_25 (idx : Nat) : famTree_6_7_3840.getD 0 idx < 25 :=
  NatTree.allLt_sound 25 famTree_6_7_3840 (by decide) idx

theorem famTree_6_7_20224_lt_nf_24 (idx : Nat) : famTree_6_7_20224.getD 0 idx < 24 :=
  NatTree.allLt_sound 24 famTree_6_7_20224 (by decide) idx

theorem famTree_6_7_14208_lt_nf_21 (idx : Nat) : famTree_6_7_14208.getD 0 idx < 21 :=
  NatTree.allLt_sound 21 famTree_6_7_14208 (by decide) idx

theorem famTree_6_7_1184_lt_nf_27 (idx : Nat) : famTree_6_7_1184.getD 0 idx < 27 :=
  NatTree.allLt_sound 27 famTree_6_7_1184 (by decide) idx

theorem famTree_6_7_7840_lt_nf_19 (idx : Nat) : famTree_6_7_7840.getD 0 idx < 19 :=
  NatTree.allLt_sound 19 famTree_6_7_7840 (by decide) idx

theorem famTree_6_7_14912_lt_nf_23 (idx : Nat) : famTree_6_7_14912.getD 0 idx < 23 :=
  NatTree.allLt_sound 23 famTree_6_7_14912 (by decide) idx

theorem famTree_6_7_13248_lt_nf_22 (idx : Nat) : famTree_6_7_13248.getD 0 idx < 22 :=
  NatTree.allLt_sound 22 famTree_6_7_13248 (by decide) idx

theorem famTree_6_7_15296_lt_nf_20 (idx : Nat) : famTree_6_7_15296.getD 0 idx < 20 :=
  NatTree.allLt_sound 20 famTree_6_7_15296 (by decide) idx

theorem famTree_6_7_16320_lt_nf_19 (idx : Nat) : famTree_6_7_16320.getD 0 idx < 19 :=
  NatTree.allLt_sound 19 famTree_6_7_16320 (by decide) idx

theorem famTree_6_7_3440_lt_nf_18 (idx : Nat) : famTree_6_7_3440.getD 0 idx < 18 :=
  NatTree.allLt_sound 18 famTree_6_7_3440 (by decide) idx

theorem famTree_6_7_14164_lt_nf_16 (idx : Nat) : famTree_6_7_14164.getD 0 idx < 16 :=
  NatTree.allLt_sound 16 famTree_6_7_14164 (by decide) idx

theorem famTree_6_7_28684_lt_nf_22 (idx : Nat) : famTree_6_7_28684.getD 0 idx < 22 :=
  NatTree.allLt_sound 22 famTree_6_7_28684 (by decide) idx

theorem famTree_6_7_21004_lt_nf_21 (idx : Nat) : famTree_6_7_21004.getD 0 idx < 21 :=
  NatTree.allLt_sound 21 famTree_6_7_21004 (by decide) idx

theorem famTree_6_7_21036_lt_nf_20 (idx : Nat) : famTree_6_7_21036.getD 0 idx < 20 :=
  NatTree.allLt_sound 20 famTree_6_7_21036 (by decide) idx

theorem famTree_6_7_20236_lt_nf_17 (idx : Nat) : famTree_6_7_20236.getD 0 idx < 17 :=
  NatTree.allLt_sound 17 famTree_6_7_20236 (by decide) idx

theorem famTree_6_7_7672_lt_nf_15 (idx : Nat) : famTree_6_7_7672.getD 0 idx < 15 :=
  NatTree.allLt_sound 15 famTree_6_7_7672 (by decide) idx

theorem famTree_6_7_28673_lt_nf_27 (idx : Nat) : famTree_6_7_28673.getD 0 idx < 27 :=
  NatTree.allLt_sound 27 famTree_6_7_28673 (by decide) idx

theorem famTree_6_7_20993_lt_nf_24 (idx : Nat) : famTree_6_7_20993.getD 0 idx < 24 :=
  NatTree.allLt_sound 24 famTree_6_7_20993 (by decide) idx

theorem famTree_6_7_13057_lt_nf_21 (idx : Nat) : famTree_6_7_13057.getD 0 idx < 21 :=
  NatTree.allLt_sound 21 famTree_6_7_13057 (by decide) idx

theorem famTree_6_7_30721_lt_nf_26 (idx : Nat) : famTree_6_7_30721.getD 0 idx < 26 :=
  NatTree.allLt_sound 26 famTree_6_7_30721 (by decide) idx

theorem famTree_6_7_13185_lt_nf_19 (idx : Nat) : famTree_6_7_13185.getD 0 idx < 19 :=
  NatTree.allLt_sound 19 famTree_6_7_13185 (by decide) idx

theorem famTree_6_7_15233_lt_nf_18 (idx : Nat) : famTree_6_7_15233.getD 0 idx < 18 :=
  NatTree.allLt_sound 18 famTree_6_7_15233 (by decide) idx

theorem famTree_6_7_14209_lt_nf_17 (idx : Nat) : famTree_6_7_14209.getD 0 idx < 17 :=
  NatTree.allLt_sound 17 famTree_6_7_14209 (by decide) idx

theorem famTree_2_4_0_lt_nf_15 (idx : Nat) : famTree_2_4_0.getD 0 idx < 15 :=
  NatTree.allLt_sound 15 famTree_2_4_0 (by decide) idx

theorem famTree_2_3_0_lt_nf_4 (idx : Nat) : famTree_2_3_0.getD 0 idx < 4 :=
  NatTree.allLt_sound 4 famTree_2_3_0 (by decide) idx

theorem famTree_2_3_1_lt_nf_3 (idx : Nat) : famTree_2_3_1.getD 0 idx < 3 :=
  NatTree.allLt_sound 3 famTree_2_3_1 (by decide) idx

theorem famTree_1_2_0_lt_nf_2 (idx : Nat) : famTree_1_2_0.getD 0 idx < 2 :=
  NatTree.allLt_sound 2 famTree_1_2_0 (by decide) idx

theorem famTree_1_4_0_lt_nf_12 (idx : Nat) : famTree_1_4_0.getD 0 idx < 12 :=
  NatTree.allLt_sound 12 famTree_1_4_0 (by decide) idx

def qSls_b_0 : List (List (List Int)) := [qRows_b_0_s0]
def qMat_b_0 : QMat := QMat.ofUpperRows qSls_b_0.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_0 : BlockQValid (cert0253Blocks[0]!) qMat_b_0 := by
  refine blockQValid_of_lit_slices _ 7 (by decide) (fun cy => famTree_0_4_0_lt_nf_7 (cy >>> 0)) bWs_0 chkWs_b_0 bCols_0 bColSls_0 rfl rfl ?_ qSls_b_0 (by decide) ?_
  · dsimp only [bColSls_0]
    refine checkColsSlicesFrom_step chkC_b_0_c0 lenC_b_0_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_0 7
  · dsimp only [qSls_b_0]
    refine checkMatSlicesFrom_step chkQ_b_0_s0 lenQ_b_0_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_0 bCols_0 7

def qSls_b_1 : List (List (List Int)) := [qRows_b_1_s0, qRows_b_1_s1, qRows_b_1_s2]
def qMat_b_1 : QMat := QMat.ofUpperRows qSls_b_1.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_1 : BlockQValid (cert0253Blocks[1]!) qMat_b_1 := by
  refine blockQValid_of_lit_slices _ 57 (by decide) (fun cy => famTree_2_5_0_lt_nf_57 (cy >>> 1)) bWs_1 chkWs_b_1 bCols_1 bColSls_1 rfl rfl ?_ qSls_b_1 (by decide) ?_
  · dsimp only [bColSls_1]
    refine checkColsSlicesFrom_step chkC_b_1_c0 lenC_b_1_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_1 57
  · dsimp only [qSls_b_1]
    refine checkMatSlicesFrom_step chkQ_b_1_s0 lenQ_b_1_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_1_s1 lenQ_b_1_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_1_s2 lenQ_b_1_s2 rfl ?_
    exact checkMatSlicesFrom_nil bWs_1 bCols_1 57

def qSls_b_2 : List (List (List Int)) := [qRows_b_2_s0]
def qMat_b_2 : QMat := QMat.ofUpperRows qSls_b_2.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_2 : BlockQValid (cert0253Blocks[2]!) qMat_b_2 := by
  refine blockQValid_of_lit_slices _ 34 (by decide) (fun cy => famTree_2_5_1_lt_nf_34 (cy >>> 1)) bWs_2 chkWs_b_2 bCols_2 bColSls_2 rfl rfl ?_ qSls_b_2 (by decide) ?_
  · dsimp only [bColSls_2]
    refine checkColsSlicesFrom_step chkC_b_2_c0 lenC_b_2_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_2 34
  · dsimp only [qSls_b_2]
    refine checkMatSlicesFrom_step chkQ_b_2_s0 lenQ_b_2_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_2 bCols_2 34

def qSls_b_3 : List (List (List Int)) := [qRows_b_3_s0, qRows_b_3_s1, qRows_b_3_s2, qRows_b_3_s3, qRows_b_3_s4, qRows_b_3_s5, qRows_b_3_s6, qRows_b_3_s7, qRows_b_3_s8, qRows_b_3_s9, qRows_b_3_s10, qRows_b_3_s11, qRows_b_3_s12, qRows_b_3_s13, qRows_b_3_s14, qRows_b_3_s15, qRows_b_3_s16, qRows_b_3_s17, qRows_b_3_s18, qRows_b_3_s19, qRows_b_3_s20, qRows_b_3_s21, qRows_b_3_s22, qRows_b_3_s23, qRows_b_3_s24, qRows_b_3_s25, qRows_b_3_s26, qRows_b_3_s27, qRows_b_3_s28, qRows_b_3_s29, qRows_b_3_s30, qRows_b_3_s31, qRows_b_3_s32, qRows_b_3_s33, qRows_b_3_s34, qRows_b_3_s35, qRows_b_3_s36, qRows_b_3_s37, qRows_b_3_s38, qRows_b_3_s39, qRows_b_3_s40, qRows_b_3_s41, qRows_b_3_s42, qRows_b_3_s43, qRows_b_3_s44, qRows_b_3_s45, qRows_b_3_s46, qRows_b_3_s47, qRows_b_3_s48, qRows_b_3_s49, qRows_b_3_s50, qRows_b_3_s51, qRows_b_3_s52, qRows_b_3_s53, qRows_b_3_s54, qRows_b_3_s55, qRows_b_3_s56, qRows_b_3_s57, qRows_b_3_s58, qRows_b_3_s59, qRows_b_3_s60, qRows_b_3_s61, qRows_b_3_s62, qRows_b_3_s63, qRows_b_3_s64, qRows_b_3_s65, qRows_b_3_s66, qRows_b_3_s67, qRows_b_3_s68, qRows_b_3_s69, qRows_b_3_s70, qRows_b_3_s71, qRows_b_3_s72, qRows_b_3_s73, qRows_b_3_s74, qRows_b_3_s75, qRows_b_3_s76, qRows_b_3_s77, qRows_b_3_s78, qRows_b_3_s79, qRows_b_3_s80, qRows_b_3_s81, qRows_b_3_s82, qRows_b_3_s83, qRows_b_3_s84, qRows_b_3_s85, qRows_b_3_s86, qRows_b_3_s87, qRows_b_3_s88, qRows_b_3_s89, qRows_b_3_s90, qRows_b_3_s91, qRows_b_3_s92, qRows_b_3_s93, qRows_b_3_s94, qRows_b_3_s95, qRows_b_3_s96, qRows_b_3_s97, qRows_b_3_s98, qRows_b_3_s99, qRows_b_3_s100, qRows_b_3_s101, qRows_b_3_s102, qRows_b_3_s103, qRows_b_3_s104, qRows_b_3_s105, qRows_b_3_s106]
def qMat_b_3 : QMat := QMat.ofUpperRows qSls_b_3.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_3 : BlockQValid (cert0253Blocks[3]!) qMat_b_3 := by
  refine blockQValid_of_lit_slices _ 177 (by decide) (fun cy => famTree_4_6_0_lt_nf_177 (cy >>> 6)) bWs_3 chkWs_b_3 bCols_3 bColSls_3 rfl rfl ?_ qSls_b_3 (by decide) ?_
  · dsimp only [bColSls_3]
    refine checkColsSlicesFrom_step chkC_b_3_c0 lenC_b_3_c0 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_3_c1 lenC_b_3_c1 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_3_c2 lenC_b_3_c2 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_3_c3 lenC_b_3_c3 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_3_c4 lenC_b_3_c4 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_3_c5 lenC_b_3_c5 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_3_c6 lenC_b_3_c6 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_3_c7 lenC_b_3_c7 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_3_c8 lenC_b_3_c8 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_3 177
  · dsimp only [qSls_b_3]
    refine checkMatSlicesFrom_step chkQ_b_3_s0 lenQ_b_3_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s1 lenQ_b_3_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s2 lenQ_b_3_s2 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s3 lenQ_b_3_s3 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s4 lenQ_b_3_s4 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s5 lenQ_b_3_s5 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s6 lenQ_b_3_s6 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s7 lenQ_b_3_s7 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s8 lenQ_b_3_s8 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s9 lenQ_b_3_s9 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s10 lenQ_b_3_s10 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s11 lenQ_b_3_s11 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s12 lenQ_b_3_s12 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s13 lenQ_b_3_s13 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s14 lenQ_b_3_s14 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s15 lenQ_b_3_s15 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s16 lenQ_b_3_s16 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s17 lenQ_b_3_s17 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s18 lenQ_b_3_s18 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s19 lenQ_b_3_s19 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s20 lenQ_b_3_s20 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s21 lenQ_b_3_s21 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s22 lenQ_b_3_s22 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s23 lenQ_b_3_s23 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s24 lenQ_b_3_s24 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s25 lenQ_b_3_s25 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s26 lenQ_b_3_s26 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s27 lenQ_b_3_s27 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s28 lenQ_b_3_s28 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s29 lenQ_b_3_s29 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s30 lenQ_b_3_s30 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s31 lenQ_b_3_s31 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s32 lenQ_b_3_s32 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s33 lenQ_b_3_s33 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s34 lenQ_b_3_s34 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s35 lenQ_b_3_s35 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s36 lenQ_b_3_s36 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s37 lenQ_b_3_s37 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s38 lenQ_b_3_s38 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s39 lenQ_b_3_s39 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s40 lenQ_b_3_s40 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s41 lenQ_b_3_s41 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s42 lenQ_b_3_s42 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s43 lenQ_b_3_s43 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s44 lenQ_b_3_s44 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s45 lenQ_b_3_s45 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s46 lenQ_b_3_s46 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s47 lenQ_b_3_s47 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s48 lenQ_b_3_s48 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s49 lenQ_b_3_s49 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s50 lenQ_b_3_s50 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s51 lenQ_b_3_s51 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s52 lenQ_b_3_s52 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s53 lenQ_b_3_s53 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s54 lenQ_b_3_s54 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s55 lenQ_b_3_s55 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s56 lenQ_b_3_s56 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s57 lenQ_b_3_s57 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s58 lenQ_b_3_s58 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s59 lenQ_b_3_s59 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s60 lenQ_b_3_s60 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s61 lenQ_b_3_s61 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s62 lenQ_b_3_s62 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s63 lenQ_b_3_s63 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s64 lenQ_b_3_s64 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s65 lenQ_b_3_s65 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s66 lenQ_b_3_s66 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s67 lenQ_b_3_s67 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s68 lenQ_b_3_s68 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s69 lenQ_b_3_s69 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s70 lenQ_b_3_s70 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s71 lenQ_b_3_s71 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s72 lenQ_b_3_s72 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s73 lenQ_b_3_s73 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s74 lenQ_b_3_s74 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s75 lenQ_b_3_s75 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s76 lenQ_b_3_s76 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s77 lenQ_b_3_s77 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s78 lenQ_b_3_s78 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s79 lenQ_b_3_s79 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s80 lenQ_b_3_s80 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s81 lenQ_b_3_s81 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s82 lenQ_b_3_s82 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s83 lenQ_b_3_s83 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s84 lenQ_b_3_s84 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s85 lenQ_b_3_s85 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s86 lenQ_b_3_s86 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s87 lenQ_b_3_s87 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s88 lenQ_b_3_s88 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s89 lenQ_b_3_s89 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s90 lenQ_b_3_s90 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s91 lenQ_b_3_s91 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s92 lenQ_b_3_s92 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s93 lenQ_b_3_s93 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s94 lenQ_b_3_s94 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s95 lenQ_b_3_s95 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s96 lenQ_b_3_s96 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s97 lenQ_b_3_s97 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s98 lenQ_b_3_s98 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s99 lenQ_b_3_s99 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s100 lenQ_b_3_s100 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s101 lenQ_b_3_s101 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s102 lenQ_b_3_s102 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s103 lenQ_b_3_s103 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s104 lenQ_b_3_s104 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s105 lenQ_b_3_s105 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_3_s106 lenQ_b_3_s106 rfl ?_
    exact checkMatSlicesFrom_nil bWs_3 bCols_3 177

def qSls_b_4 : List (List (List Int)) := [qRows_b_4_s0, qRows_b_4_s1, qRows_b_4_s2, qRows_b_4_s3, qRows_b_4_s4, qRows_b_4_s5, qRows_b_4_s6, qRows_b_4_s7, qRows_b_4_s8, qRows_b_4_s9, qRows_b_4_s10, qRows_b_4_s11, qRows_b_4_s12, qRows_b_4_s13, qRows_b_4_s14, qRows_b_4_s15, qRows_b_4_s16, qRows_b_4_s17, qRows_b_4_s18, qRows_b_4_s19, qRows_b_4_s20, qRows_b_4_s21]
def qMat_b_4 : QMat := QMat.ofUpperRows qSls_b_4.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_4 : BlockQValid (cert0253Blocks[4]!) qMat_b_4 := by
  refine blockQValid_of_lit_slices _ 110 (by decide) (fun cy => famTree_4_6_32_lt_nf_110 (cy >>> 6)) bWs_4 chkWs_b_4 bCols_4 bColSls_4 rfl rfl ?_ qSls_b_4 (by decide) ?_
  · dsimp only [bColSls_4]
    refine checkColsSlicesFrom_step chkC_b_4_c0 lenC_b_4_c0 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_4_c1 lenC_b_4_c1 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_4_c2 lenC_b_4_c2 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_4_c3 lenC_b_4_c3 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_4 110
  · dsimp only [qSls_b_4]
    refine checkMatSlicesFrom_step chkQ_b_4_s0 lenQ_b_4_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s1 lenQ_b_4_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s2 lenQ_b_4_s2 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s3 lenQ_b_4_s3 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s4 lenQ_b_4_s4 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s5 lenQ_b_4_s5 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s6 lenQ_b_4_s6 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s7 lenQ_b_4_s7 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s8 lenQ_b_4_s8 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s9 lenQ_b_4_s9 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s10 lenQ_b_4_s10 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s11 lenQ_b_4_s11 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s12 lenQ_b_4_s12 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s13 lenQ_b_4_s13 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s14 lenQ_b_4_s14 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s15 lenQ_b_4_s15 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s16 lenQ_b_4_s16 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s17 lenQ_b_4_s17 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s18 lenQ_b_4_s18 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s19 lenQ_b_4_s19 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s20 lenQ_b_4_s20 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_4_s21 lenQ_b_4_s21 rfl ?_
    exact checkMatSlicesFrom_nil bWs_4 bCols_4 110

def qSls_b_5 : List (List (List Int)) := [qRows_b_5_s0, qRows_b_5_s1, qRows_b_5_s2, qRows_b_5_s3, qRows_b_5_s4, qRows_b_5_s5, qRows_b_5_s6, qRows_b_5_s7, qRows_b_5_s8]
def qMat_b_5 : QMat := QMat.ofUpperRows qSls_b_5.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_5 : BlockQValid (cert0253Blocks[5]!) qMat_b_5 := by
  refine blockQValid_of_lit_slices _ 81 (by decide) (fun cy => famTree_4_6_48_lt_nf_81 (cy >>> 6)) bWs_5 chkWs_b_5 bCols_5 bColSls_5 rfl rfl ?_ qSls_b_5 (by decide) ?_
  · dsimp only [bColSls_5]
    refine checkColsSlicesFrom_step chkC_b_5_c0 lenC_b_5_c0 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_5_c1 lenC_b_5_c1 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_5 81
  · dsimp only [qSls_b_5]
    refine checkMatSlicesFrom_step chkQ_b_5_s0 lenQ_b_5_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_5_s1 lenQ_b_5_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_5_s2 lenQ_b_5_s2 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_5_s3 lenQ_b_5_s3 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_5_s4 lenQ_b_5_s4 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_5_s5 lenQ_b_5_s5 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_5_s6 lenQ_b_5_s6 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_5_s7 lenQ_b_5_s7 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_5_s8 lenQ_b_5_s8 rfl ?_
    exact checkMatSlicesFrom_nil bWs_5 bCols_5 81

def qSls_b_6 : List (List (List Int)) := [qRows_b_6_s0, qRows_b_6_s1, qRows_b_6_s2, qRows_b_6_s3, qRows_b_6_s4]
def qMat_b_6 : QMat := QMat.ofUpperRows qSls_b_6.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_6 : BlockQValid (cert0253Blocks[6]!) qMat_b_6 := by
  refine blockQValid_of_lit_slices _ 67 (by decide) (fun cy => famTree_4_6_56_lt_nf_67 (cy >>> 6)) bWs_6 chkWs_b_6 bCols_6 bColSls_6 rfl rfl ?_ qSls_b_6 (by decide) ?_
  · dsimp only [bColSls_6]
    refine checkColsSlicesFrom_step chkC_b_6_c0 lenC_b_6_c0 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_6_c1 lenC_b_6_c1 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_6 67
  · dsimp only [qSls_b_6]
    refine checkMatSlicesFrom_step chkQ_b_6_s0 lenQ_b_6_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_6_s1 lenQ_b_6_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_6_s2 lenQ_b_6_s2 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_6_s3 lenQ_b_6_s3 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_6_s4 lenQ_b_6_s4 rfl ?_
    exact checkMatSlicesFrom_nil bWs_6 bCols_6 67

def qSls_b_7 : List (List (List Int)) := [qRows_b_7_s0, qRows_b_7_s1, qRows_b_7_s2, qRows_b_7_s3, qRows_b_7_s4, qRows_b_7_s5]
def qMat_b_7 : QMat := QMat.ofUpperRows qSls_b_7.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_7 : BlockQValid (cert0253Blocks[7]!) qMat_b_7 := by
  refine blockQValid_of_lit_slices _ 70 (by decide) (fun cy => famTree_4_6_12_lt_nf_70 (cy >>> 6)) bWs_7 chkWs_b_7 bCols_7 bColSls_7 rfl rfl ?_ qSls_b_7 (by decide) ?_
  · dsimp only [bColSls_7]
    refine checkColsSlicesFrom_step chkC_b_7_c0 lenC_b_7_c0 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_7_c1 lenC_b_7_c1 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_7 70
  · dsimp only [qSls_b_7]
    refine checkMatSlicesFrom_step chkQ_b_7_s0 lenQ_b_7_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_7_s1 lenQ_b_7_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_7_s2 lenQ_b_7_s2 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_7_s3 lenQ_b_7_s3 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_7_s4 lenQ_b_7_s4 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_7_s5 lenQ_b_7_s5 rfl ?_
    exact checkMatSlicesFrom_nil bWs_7 bCols_7 70

def qSls_b_8 : List (List (List Int)) := [qRows_b_8_s0, qRows_b_8_s1, qRows_b_8_s2]
def qMat_b_8 : QMat := QMat.ofUpperRows qSls_b_8.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_8 : BlockQValid (cert0253Blocks[8]!) qMat_b_8 := by
  refine blockQValid_of_lit_slices _ 57 (by decide) (fun cy => famTree_4_6_44_lt_nf_57 (cy >>> 6)) bWs_8 chkWs_b_8 bCols_8 bColSls_8 rfl rfl ?_ qSls_b_8 (by decide) ?_
  · dsimp only [bColSls_8]
    refine checkColsSlicesFrom_step chkC_b_8_c0 lenC_b_8_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_8 57
  · dsimp only [qSls_b_8]
    refine checkMatSlicesFrom_step chkQ_b_8_s0 lenQ_b_8_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_8_s1 lenQ_b_8_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_8_s2 lenQ_b_8_s2 rfl ?_
    exact checkMatSlicesFrom_nil bWs_8 bCols_8 57

def qSls_b_9 : List (List (List Int)) := [qRows_b_9_s0, qRows_b_9_s1]
def qMat_b_9 : QMat := QMat.ofUpperRows qSls_b_9.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_9 : BlockQValid (cert0253Blocks[9]!) qMat_b_9 := by
  refine blockQValid_of_lit_slices _ 46 (by decide) (fun cy => famTree_4_6_30_lt_nf_46 (cy >>> 6)) bWs_9 chkWs_b_9 bCols_9 bColSls_9 rfl rfl ?_ qSls_b_9 (by decide) ?_
  · dsimp only [bColSls_9]
    refine checkColsSlicesFrom_step chkC_b_9_c0 lenC_b_9_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_9 46
  · dsimp only [qSls_b_9]
    refine checkMatSlicesFrom_step chkQ_b_9_s0 lenQ_b_9_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_9_s1 lenQ_b_9_s1 rfl ?_
    exact checkMatSlicesFrom_nil bWs_9 bCols_9 46

def qSls_b_10 : List (List (List Int)) := [qRows_b_10_s0, qRows_b_10_s1, qRows_b_10_s2, qRows_b_10_s3]
def qMat_b_10 : QMat := QMat.ofUpperRows qSls_b_10.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_10 : BlockQValid (cert0253Blocks[10]!) qMat_b_10 := by
  refine blockQValid_of_lit_slices _ 64 (by decide) (fun cy => famTree_6_7_0_lt_nf_64 (cy >>> 15)) bWs_10 chkWs_b_10 bCols_10 bColSls_10 rfl rfl ?_ qSls_b_10 (by decide) ?_
  · dsimp only [bColSls_10]
    refine checkColsSlicesFrom_step chkC_b_10_c0 lenC_b_10_c0 rfl ?_
    refine checkColsSlicesFrom_step chkC_b_10_c1 lenC_b_10_c1 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_10 64
  · dsimp only [qSls_b_10]
    refine checkMatSlicesFrom_step chkQ_b_10_s0 lenQ_b_10_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_10_s1 lenQ_b_10_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_10_s2 lenQ_b_10_s2 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_10_s3 lenQ_b_10_s3 rfl ?_
    exact checkMatSlicesFrom_nil bWs_10 bCols_10 64

def qSls_b_11 : List (List (List Int)) := [qRows_b_11_s0, qRows_b_11_s1]
def qMat_b_11 : QMat := QMat.ofUpperRows qSls_b_11.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_11 : BlockQValid (cert0253Blocks[11]!) qMat_b_11 := by
  refine blockQValid_of_lit_slices _ 48 (by decide) (fun cy => famTree_6_7_16384_lt_nf_48 (cy >>> 15)) bWs_11 chkWs_b_11 bCols_11 bColSls_11 rfl rfl ?_ qSls_b_11 (by decide) ?_
  · dsimp only [bColSls_11]
    refine checkColsSlicesFrom_step chkC_b_11_c0 lenC_b_11_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_11 48
  · dsimp only [qSls_b_11]
    refine checkMatSlicesFrom_step chkQ_b_11_s0 lenQ_b_11_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_b_11_s1 lenQ_b_11_s1 rfl ?_
    exact checkMatSlicesFrom_nil bWs_11 bCols_11 48

def qSls_b_12 : List (List (List Int)) := [qRows_b_12_s0]
def qMat_b_12 : QMat := QMat.ofUpperRows qSls_b_12.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_12 : BlockQValid (cert0253Blocks[12]!) qMat_b_12 := by
  refine blockQValid_of_lit_slices _ 40 (by decide) (fun cy => famTree_6_7_24576_lt_nf_40 (cy >>> 15)) bWs_12 chkWs_b_12 bCols_12 bColSls_12 rfl rfl ?_ qSls_b_12 (by decide) ?_
  · dsimp only [bColSls_12]
    refine checkColsSlicesFrom_step chkC_b_12_c0 lenC_b_12_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_12 40
  · dsimp only [qSls_b_12]
    refine checkMatSlicesFrom_step chkQ_b_12_s0 lenQ_b_12_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_12 bCols_12 40

def qSls_b_13 : List (List (List Int)) := [qRows_b_13_s0]
def qMat_b_13 : QMat := QMat.ofUpperRows qSls_b_13.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_13 : BlockQValid (cert0253Blocks[13]!) qMat_b_13 := by
  refine blockQValid_of_lit_slices _ 36 (by decide) (fun cy => famTree_6_7_28672_lt_nf_36 (cy >>> 15)) bWs_13 chkWs_b_13 bCols_13 bColSls_13 rfl rfl ?_ qSls_b_13 (by decide) ?_
  · dsimp only [bColSls_13]
    refine checkColsSlicesFrom_step chkC_b_13_c0 lenC_b_13_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_13 36
  · dsimp only [qSls_b_13]
    refine checkMatSlicesFrom_step chkQ_b_13_s0 lenQ_b_13_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_13 bCols_13 36

def qSls_b_14 : List (List (List Int)) := [qRows_b_14_s0]
def qMat_b_14 : QMat := QMat.ofUpperRows qSls_b_14.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_14 : BlockQValid (cert0253Blocks[14]!) qMat_b_14 := by
  refine blockQValid_of_lit_slices _ 36 (by decide) (fun cy => famTree_6_7_4608_lt_nf_36 (cy >>> 15)) bWs_14 chkWs_b_14 bCols_14 bColSls_14 rfl rfl ?_ qSls_b_14 (by decide) ?_
  · dsimp only [bColSls_14]
    refine checkColsSlicesFrom_step chkC_b_14_c0 lenC_b_14_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_14 36
  · dsimp only [qSls_b_14]
    refine checkMatSlicesFrom_step chkQ_b_14_s0 lenQ_b_14_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_14 bCols_14 36

def qSls_b_15 : List (List (List Int)) := [qRows_b_15_s0]
def qMat_b_15 : QMat := QMat.ofUpperRows qSls_b_15.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_15 : BlockQValid (cert0253Blocks[15]!) qMat_b_15 := by
  refine blockQValid_of_lit_slices _ 32 (by decide) (fun cy => famTree_6_7_20992_lt_nf_32 (cy >>> 15)) bWs_15 chkWs_b_15 bCols_15 bColSls_15 rfl rfl ?_ qSls_b_15 (by decide) ?_
  · dsimp only [bColSls_15]
    refine checkColsSlicesFrom_step chkC_b_15_c0 lenC_b_15_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_15 32
  · dsimp only [qSls_b_15]
    refine checkMatSlicesFrom_step chkQ_b_15_s0 lenQ_b_15_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_15 bCols_15 32

def qSls_b_16 : List (List (List Int)) := [qRows_b_16_s0]
def qMat_b_16 : QMat := QMat.ofUpperRows qSls_b_16.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_16 : BlockQValid (cert0253Blocks[16]!) qMat_b_16 := by
  refine blockQValid_of_lit_slices _ 28 (by decide) (fun cy => famTree_6_7_13056_lt_nf_28 (cy >>> 15)) bWs_16 chkWs_b_16 bCols_16 bColSls_16 rfl rfl ?_ qSls_b_16 (by decide) ?_
  · dsimp only [bColSls_16]
    refine checkColsSlicesFrom_step chkC_b_16_c0 lenC_b_16_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_16 28
  · dsimp only [qSls_b_16]
    refine checkMatSlicesFrom_step chkQ_b_16_s0 lenQ_b_16_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_16 bCols_16 28

def qSls_b_17 : List (List (List Int)) := [qRows_b_17_s0]
def qMat_b_17 : QMat := QMat.ofUpperRows qSls_b_17.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_17 : BlockQValid (cert0253Blocks[17]!) qMat_b_17 := by
  refine blockQValid_of_lit_slices _ 34 (by decide) (fun cy => famTree_6_7_30720_lt_nf_34 (cy >>> 15)) bWs_17 chkWs_b_17 bCols_17 bColSls_17 rfl rfl ?_ qSls_b_17 (by decide) ?_
  · dsimp only [bColSls_17]
    refine checkColsSlicesFrom_step chkC_b_17_c0 lenC_b_17_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_17 34
  · dsimp only [qSls_b_17]
    refine checkMatSlicesFrom_step chkQ_b_17_s0 lenQ_b_17_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_17 bCols_17 34

def qSls_b_18 : List (List (List Int)) := [qRows_b_18_s0]
def qMat_b_18 : QMat := QMat.ofUpperRows qSls_b_18.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_18 : BlockQValid (cert0253Blocks[18]!) qMat_b_18 := by
  refine blockQValid_of_lit_slices _ 26 (by decide) (fun cy => famTree_6_7_11008_lt_nf_26 (cy >>> 15)) bWs_18 chkWs_b_18 bCols_18 bColSls_18 rfl rfl ?_ qSls_b_18 (by decide) ?_
  · dsimp only [bColSls_18]
    refine checkColsSlicesFrom_step chkC_b_18_c0 lenC_b_18_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_18 26
  · dsimp only [qSls_b_18]
    refine checkMatSlicesFrom_step chkQ_b_18_s0 lenQ_b_18_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_18 bCols_18 26

def qSls_b_19 : List (List (List Int)) := [qRows_b_19_s0]
def qMat_b_19 : QMat := QMat.ofUpperRows qSls_b_19.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_19 : BlockQValid (cert0253Blocks[19]!) qMat_b_19 := by
  refine blockQValid_of_lit_slices _ 24 (by decide) (fun cy => famTree_6_7_13184_lt_nf_24 (cy >>> 15)) bWs_19 chkWs_b_19 bCols_19 bColSls_19 rfl rfl ?_ qSls_b_19 (by decide) ?_
  · dsimp only [bColSls_19]
    refine checkColsSlicesFrom_step chkC_b_19_c0 lenC_b_19_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_19 24
  · dsimp only [qSls_b_19]
    refine checkMatSlicesFrom_step chkQ_b_19_s0 lenQ_b_19_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_19 bCols_19 24

def qSls_b_20 : List (List (List Int)) := [qRows_b_20_s0]
def qMat_b_20 : QMat := QMat.ofUpperRows qSls_b_20.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_20 : BlockQValid (cert0253Blocks[20]!) qMat_b_20 := by
  refine blockQValid_of_lit_slices _ 22 (by decide) (fun cy => famTree_6_7_15232_lt_nf_22 (cy >>> 15)) bWs_20 chkWs_b_20 bCols_20 bColSls_20 rfl rfl ?_ qSls_b_20 (by decide) ?_
  · dsimp only [bColSls_20]
    refine checkColsSlicesFrom_step chkC_b_20_c0 lenC_b_20_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_20 22
  · dsimp only [qSls_b_20]
    refine checkMatSlicesFrom_step chkQ_b_20_s0 lenQ_b_20_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_20 bCols_20 22

def qSls_b_21 : List (List (List Int)) := [qRows_b_21_s0]
def qMat_b_21 : QMat := QMat.ofUpperRows qSls_b_21.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_21 : BlockQValid (cert0253Blocks[21]!) qMat_b_21 := by
  refine blockQValid_of_lit_slices _ 22 (by decide) (fun cy => famTree_6_7_6816_lt_nf_22 (cy >>> 15)) bWs_21 chkWs_b_21 bCols_21 bColSls_21 rfl rfl ?_ qSls_b_21 (by decide) ?_
  · dsimp only [bColSls_21]
    refine checkColsSlicesFrom_step chkC_b_21_c0 lenC_b_21_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_21 22
  · dsimp only [qSls_b_21]
    refine checkMatSlicesFrom_step chkQ_b_21_s0 lenQ_b_21_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_21 bCols_21 22

def qSls_b_22 : List (List (List Int)) := [qRows_b_22_s0]
def qMat_b_22 : QMat := QMat.ofUpperRows qSls_b_22.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_22 : BlockQValid (cert0253Blocks[22]!) qMat_b_22 := by
  refine blockQValid_of_lit_slices _ 30 (by decide) (fun cy => famTree_6_7_24580_lt_nf_30 (cy >>> 15)) bWs_22 chkWs_b_22 bCols_22 bColSls_22 rfl rfl ?_ qSls_b_22 (by decide) ?_
  · dsimp only [bColSls_22]
    refine checkColsSlicesFrom_step chkC_b_22_c0 lenC_b_22_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_22 30
  · dsimp only [qSls_b_22]
    refine checkMatSlicesFrom_step chkQ_b_22_s0 lenQ_b_22_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_22 bCols_22 30

def qSls_b_23 : List (List (List Int)) := [qRows_b_23_s0]
def qMat_b_23 : QMat := QMat.ofUpperRows qSls_b_23.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_23 : BlockQValid (cert0253Blocks[23]!) qMat_b_23 := by
  refine blockQValid_of_lit_slices _ 28 (by decide) (fun cy => famTree_6_7_28676_lt_nf_28 (cy >>> 15)) bWs_23 chkWs_b_23 bCols_23 bColSls_23 rfl rfl ?_ qSls_b_23 (by decide) ?_
  · dsimp only [bColSls_23]
    refine checkColsSlicesFrom_step chkC_b_23_c0 lenC_b_23_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_23 28
  · dsimp only [qSls_b_23]
    refine checkMatSlicesFrom_step chkQ_b_23_s0 lenQ_b_23_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_23 bCols_23 28

def qSls_b_24 : List (List (List Int)) := [qRows_b_24_s0]
def qMat_b_24 : QMat := QMat.ofUpperRows qSls_b_24.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_24 : BlockQValid (cert0253Blocks[24]!) qMat_b_24 := by
  refine blockQValid_of_lit_slices _ 33 (by decide) (fun cy => famTree_6_7_31744_lt_nf_33 (cy >>> 15)) bWs_24 chkWs_b_24 bCols_24 bColSls_24 rfl rfl ?_ qSls_b_24 (by decide) ?_
  · dsimp only [bColSls_24]
    refine checkColsSlicesFrom_step chkC_b_24_c0 lenC_b_24_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_24 33
  · dsimp only [qSls_b_24]
    refine checkMatSlicesFrom_step chkQ_b_24_s0 lenQ_b_24_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_24 bCols_24 33

def qSls_b_25 : List (List (List Int)) := [qRows_b_25_s0]
def qMat_b_25 : QMat := QMat.ofUpperRows qSls_b_25.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_25 : BlockQValid (cert0253Blocks[25]!) qMat_b_25 := by
  refine blockQValid_of_lit_slices _ 25 (by decide) (fun cy => famTree_6_7_3840_lt_nf_25 (cy >>> 15)) bWs_25 chkWs_b_25 bCols_25 bColSls_25 rfl rfl ?_ qSls_b_25 (by decide) ?_
  · dsimp only [bColSls_25]
    refine checkColsSlicesFrom_step chkC_b_25_c0 lenC_b_25_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_25 25
  · dsimp only [qSls_b_25]
    refine checkMatSlicesFrom_step chkQ_b_25_s0 lenQ_b_25_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_25 bCols_25 25

def qSls_b_26 : List (List (List Int)) := [qRows_b_26_s0]
def qMat_b_26 : QMat := QMat.ofUpperRows qSls_b_26.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_26 : BlockQValid (cert0253Blocks[26]!) qMat_b_26 := by
  refine blockQValid_of_lit_slices _ 24 (by decide) (fun cy => famTree_6_7_20224_lt_nf_24 (cy >>> 15)) bWs_26 chkWs_b_26 bCols_26 bColSls_26 rfl rfl ?_ qSls_b_26 (by decide) ?_
  · dsimp only [bColSls_26]
    refine checkColsSlicesFrom_step chkC_b_26_c0 lenC_b_26_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_26 24
  · dsimp only [qSls_b_26]
    refine checkMatSlicesFrom_step chkQ_b_26_s0 lenQ_b_26_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_26 bCols_26 24

def qSls_b_27 : List (List (List Int)) := [qRows_b_27_s0]
def qMat_b_27 : QMat := QMat.ofUpperRows qSls_b_27.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_27 : BlockQValid (cert0253Blocks[27]!) qMat_b_27 := by
  refine blockQValid_of_lit_slices _ 21 (by decide) (fun cy => famTree_6_7_14208_lt_nf_21 (cy >>> 15)) bWs_27 chkWs_b_27 bCols_27 bColSls_27 rfl rfl ?_ qSls_b_27 (by decide) ?_
  · dsimp only [bColSls_27]
    refine checkColsSlicesFrom_step chkC_b_27_c0 lenC_b_27_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_27 21
  · dsimp only [qSls_b_27]
    refine checkMatSlicesFrom_step chkQ_b_27_s0 lenQ_b_27_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_27 bCols_27 21

def qSls_b_28 : List (List (List Int)) := [qRows_b_28_s0]
def qMat_b_28 : QMat := QMat.ofUpperRows qSls_b_28.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_28 : BlockQValid (cert0253Blocks[28]!) qMat_b_28 := by
  refine blockQValid_of_lit_slices _ 27 (by decide) (fun cy => famTree_6_7_1184_lt_nf_27 (cy >>> 15)) bWs_28 chkWs_b_28 bCols_28 bColSls_28 rfl rfl ?_ qSls_b_28 (by decide) ?_
  · dsimp only [bColSls_28]
    refine checkColsSlicesFrom_step chkC_b_28_c0 lenC_b_28_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_28 27
  · dsimp only [qSls_b_28]
    refine checkMatSlicesFrom_step chkQ_b_28_s0 lenQ_b_28_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_28 bCols_28 27

def qSls_b_29 : List (List (List Int)) := [qRows_b_29_s0]
def qMat_b_29 : QMat := QMat.ofUpperRows qSls_b_29.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_29 : BlockQValid (cert0253Blocks[29]!) qMat_b_29 := by
  refine blockQValid_of_lit_slices _ 19 (by decide) (fun cy => famTree_6_7_7840_lt_nf_19 (cy >>> 15)) bWs_29 chkWs_b_29 bCols_29 bColSls_29 rfl rfl ?_ qSls_b_29 (by decide) ?_
  · dsimp only [bColSls_29]
    refine checkColsSlicesFrom_step chkC_b_29_c0 lenC_b_29_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_29 19
  · dsimp only [qSls_b_29]
    refine checkMatSlicesFrom_step chkQ_b_29_s0 lenQ_b_29_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_29 bCols_29 19

def qSls_b_30 : List (List (List Int)) := [qRows_b_30_s0]
def qMat_b_30 : QMat := QMat.ofUpperRows qSls_b_30.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_30 : BlockQValid (cert0253Blocks[30]!) qMat_b_30 := by
  refine blockQValid_of_lit_slices _ 23 (by decide) (fun cy => famTree_6_7_14912_lt_nf_23 (cy >>> 15)) bWs_30 chkWs_b_30 bCols_30 bColSls_30 rfl rfl ?_ qSls_b_30 (by decide) ?_
  · dsimp only [bColSls_30]
    refine checkColsSlicesFrom_step chkC_b_30_c0 lenC_b_30_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_30 23
  · dsimp only [qSls_b_30]
    refine checkMatSlicesFrom_step chkQ_b_30_s0 lenQ_b_30_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_30 bCols_30 23

def qSls_b_31 : List (List (List Int)) := [qRows_b_31_s0]
def qMat_b_31 : QMat := QMat.ofUpperRows qSls_b_31.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_31 : BlockQValid (cert0253Blocks[31]!) qMat_b_31 := by
  refine blockQValid_of_lit_slices _ 22 (by decide) (fun cy => famTree_6_7_13248_lt_nf_22 (cy >>> 15)) bWs_31 chkWs_b_31 bCols_31 bColSls_31 rfl rfl ?_ qSls_b_31 (by decide) ?_
  · dsimp only [bColSls_31]
    refine checkColsSlicesFrom_step chkC_b_31_c0 lenC_b_31_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_31 22
  · dsimp only [qSls_b_31]
    refine checkMatSlicesFrom_step chkQ_b_31_s0 lenQ_b_31_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_31 bCols_31 22

def qSls_b_32 : List (List (List Int)) := [qRows_b_32_s0]
def qMat_b_32 : QMat := QMat.ofUpperRows qSls_b_32.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_32 : BlockQValid (cert0253Blocks[32]!) qMat_b_32 := by
  refine blockQValid_of_lit_slices _ 20 (by decide) (fun cy => famTree_6_7_15296_lt_nf_20 (cy >>> 15)) bWs_32 chkWs_b_32 bCols_32 bColSls_32 rfl rfl ?_ qSls_b_32 (by decide) ?_
  · dsimp only [bColSls_32]
    refine checkColsSlicesFrom_step chkC_b_32_c0 lenC_b_32_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_32 20
  · dsimp only [qSls_b_32]
    refine checkMatSlicesFrom_step chkQ_b_32_s0 lenQ_b_32_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_32 bCols_32 20

def qSls_b_33 : List (List (List Int)) := [qRows_b_33_s0]
def qMat_b_33 : QMat := QMat.ofUpperRows qSls_b_33.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_33 : BlockQValid (cert0253Blocks[33]!) qMat_b_33 := by
  refine blockQValid_of_lit_slices _ 19 (by decide) (fun cy => famTree_6_7_16320_lt_nf_19 (cy >>> 15)) bWs_33 chkWs_b_33 bCols_33 bColSls_33 rfl rfl ?_ qSls_b_33 (by decide) ?_
  · dsimp only [bColSls_33]
    refine checkColsSlicesFrom_step chkC_b_33_c0 lenC_b_33_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_33 19
  · dsimp only [qSls_b_33]
    refine checkMatSlicesFrom_step chkQ_b_33_s0 lenQ_b_33_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_33 bCols_33 19

def qSls_b_34 : List (List (List Int)) := [qRows_b_34_s0]
def qMat_b_34 : QMat := QMat.ofUpperRows qSls_b_34.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_34 : BlockQValid (cert0253Blocks[34]!) qMat_b_34 := by
  refine blockQValid_of_lit_slices _ 18 (by decide) (fun cy => famTree_6_7_3440_lt_nf_18 (cy >>> 15)) bWs_34 chkWs_b_34 bCols_34 bColSls_34 rfl rfl ?_ qSls_b_34 (by decide) ?_
  · dsimp only [bColSls_34]
    refine checkColsSlicesFrom_step chkC_b_34_c0 lenC_b_34_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_34 18
  · dsimp only [qSls_b_34]
    refine checkMatSlicesFrom_step chkQ_b_34_s0 lenQ_b_34_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_34 bCols_34 18

def qSls_b_35 : List (List (List Int)) := [qRows_b_35_s0]
def qMat_b_35 : QMat := QMat.ofUpperRows qSls_b_35.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_35 : BlockQValid (cert0253Blocks[35]!) qMat_b_35 := by
  refine blockQValid_of_lit_slices _ 16 (by decide) (fun cy => famTree_6_7_14164_lt_nf_16 (cy >>> 15)) bWs_35 chkWs_b_35 bCols_35 bColSls_35 rfl rfl ?_ qSls_b_35 (by decide) ?_
  · dsimp only [bColSls_35]
    refine checkColsSlicesFrom_step chkC_b_35_c0 lenC_b_35_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_35 16
  · dsimp only [qSls_b_35]
    refine checkMatSlicesFrom_step chkQ_b_35_s0 lenQ_b_35_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_35 bCols_35 16

def qSls_b_36 : List (List (List Int)) := [qRows_b_36_s0]
def qMat_b_36 : QMat := QMat.ofUpperRows qSls_b_36.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_36 : BlockQValid (cert0253Blocks[36]!) qMat_b_36 := by
  refine blockQValid_of_lit_slices _ 22 (by decide) (fun cy => famTree_6_7_28684_lt_nf_22 (cy >>> 15)) bWs_36 chkWs_b_36 bCols_36 bColSls_36 rfl rfl ?_ qSls_b_36 (by decide) ?_
  · dsimp only [bColSls_36]
    refine checkColsSlicesFrom_step chkC_b_36_c0 lenC_b_36_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_36 22
  · dsimp only [qSls_b_36]
    refine checkMatSlicesFrom_step chkQ_b_36_s0 lenQ_b_36_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_36 bCols_36 22

def qSls_b_37 : List (List (List Int)) := [qRows_b_37_s0]
def qMat_b_37 : QMat := QMat.ofUpperRows qSls_b_37.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_37 : BlockQValid (cert0253Blocks[37]!) qMat_b_37 := by
  refine blockQValid_of_lit_slices _ 21 (by decide) (fun cy => famTree_6_7_21004_lt_nf_21 (cy >>> 15)) bWs_37 chkWs_b_37 bCols_37 bColSls_37 rfl rfl ?_ qSls_b_37 (by decide) ?_
  · dsimp only [bColSls_37]
    refine checkColsSlicesFrom_step chkC_b_37_c0 lenC_b_37_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_37 21
  · dsimp only [qSls_b_37]
    refine checkMatSlicesFrom_step chkQ_b_37_s0 lenQ_b_37_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_37 bCols_37 21

def qSls_b_38 : List (List (List Int)) := [qRows_b_38_s0]
def qMat_b_38 : QMat := QMat.ofUpperRows qSls_b_38.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_38 : BlockQValid (cert0253Blocks[38]!) qMat_b_38 := by
  refine blockQValid_of_lit_slices _ 20 (by decide) (fun cy => famTree_6_7_21036_lt_nf_20 (cy >>> 15)) bWs_38 chkWs_b_38 bCols_38 bColSls_38 rfl rfl ?_ qSls_b_38 (by decide) ?_
  · dsimp only [bColSls_38]
    refine checkColsSlicesFrom_step chkC_b_38_c0 lenC_b_38_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_38 20
  · dsimp only [qSls_b_38]
    refine checkMatSlicesFrom_step chkQ_b_38_s0 lenQ_b_38_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_38 bCols_38 20

def qSls_b_39 : List (List (List Int)) := [qRows_b_39_s0]
def qMat_b_39 : QMat := QMat.ofUpperRows qSls_b_39.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_39 : BlockQValid (cert0253Blocks[39]!) qMat_b_39 := by
  refine blockQValid_of_lit_slices _ 17 (by decide) (fun cy => famTree_6_7_20236_lt_nf_17 (cy >>> 15)) bWs_39 chkWs_b_39 bCols_39 bColSls_39 rfl rfl ?_ qSls_b_39 (by decide) ?_
  · dsimp only [bColSls_39]
    refine checkColsSlicesFrom_step chkC_b_39_c0 lenC_b_39_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_39 17
  · dsimp only [qSls_b_39]
    refine checkMatSlicesFrom_step chkQ_b_39_s0 lenQ_b_39_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_39 bCols_39 17

def qSls_b_40 : List (List (List Int)) := [qRows_b_40_s0]
def qMat_b_40 : QMat := QMat.ofUpperRows qSls_b_40.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_40 : BlockQValid (cert0253Blocks[40]!) qMat_b_40 := by
  refine blockQValid_of_lit_slices _ 15 (by decide) (fun cy => famTree_6_7_7672_lt_nf_15 (cy >>> 15)) bWs_40 chkWs_b_40 bCols_40 bColSls_40 rfl rfl ?_ qSls_b_40 (by decide) ?_
  · dsimp only [bColSls_40]
    refine checkColsSlicesFrom_step chkC_b_40_c0 lenC_b_40_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_40 15
  · dsimp only [qSls_b_40]
    refine checkMatSlicesFrom_step chkQ_b_40_s0 lenQ_b_40_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_40 bCols_40 15

def qSls_b_41 : List (List (List Int)) := [qRows_b_41_s0]
def qMat_b_41 : QMat := QMat.ofUpperRows qSls_b_41.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_41 : BlockQValid (cert0253Blocks[41]!) qMat_b_41 := by
  refine blockQValid_of_lit_slices _ 27 (by decide) (fun cy => famTree_6_7_28673_lt_nf_27 (cy >>> 15)) bWs_41 chkWs_b_41 bCols_41 bColSls_41 rfl rfl ?_ qSls_b_41 (by decide) ?_
  · dsimp only [bColSls_41]
    refine checkColsSlicesFrom_step chkC_b_41_c0 lenC_b_41_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_41 27
  · dsimp only [qSls_b_41]
    refine checkMatSlicesFrom_step chkQ_b_41_s0 lenQ_b_41_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_41 bCols_41 27

def qSls_b_42 : List (List (List Int)) := [qRows_b_42_s0]
def qMat_b_42 : QMat := QMat.ofUpperRows qSls_b_42.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_42 : BlockQValid (cert0253Blocks[42]!) qMat_b_42 := by
  refine blockQValid_of_lit_slices _ 24 (by decide) (fun cy => famTree_6_7_20993_lt_nf_24 (cy >>> 15)) bWs_42 chkWs_b_42 bCols_42 bColSls_42 rfl rfl ?_ qSls_b_42 (by decide) ?_
  · dsimp only [bColSls_42]
    refine checkColsSlicesFrom_step chkC_b_42_c0 lenC_b_42_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_42 24
  · dsimp only [qSls_b_42]
    refine checkMatSlicesFrom_step chkQ_b_42_s0 lenQ_b_42_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_42 bCols_42 24

def qSls_b_43 : List (List (List Int)) := [qRows_b_43_s0]
def qMat_b_43 : QMat := QMat.ofUpperRows qSls_b_43.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_43 : BlockQValid (cert0253Blocks[43]!) qMat_b_43 := by
  refine blockQValid_of_lit_slices _ 21 (by decide) (fun cy => famTree_6_7_13057_lt_nf_21 (cy >>> 15)) bWs_43 chkWs_b_43 bCols_43 bColSls_43 rfl rfl ?_ qSls_b_43 (by decide) ?_
  · dsimp only [bColSls_43]
    refine checkColsSlicesFrom_step chkC_b_43_c0 lenC_b_43_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_43 21
  · dsimp only [qSls_b_43]
    refine checkMatSlicesFrom_step chkQ_b_43_s0 lenQ_b_43_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_43 bCols_43 21

def qSls_b_44 : List (List (List Int)) := [qRows_b_44_s0]
def qMat_b_44 : QMat := QMat.ofUpperRows qSls_b_44.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_44 : BlockQValid (cert0253Blocks[44]!) qMat_b_44 := by
  refine blockQValid_of_lit_slices _ 26 (by decide) (fun cy => famTree_6_7_30721_lt_nf_26 (cy >>> 15)) bWs_44 chkWs_b_44 bCols_44 bColSls_44 rfl rfl ?_ qSls_b_44 (by decide) ?_
  · dsimp only [bColSls_44]
    refine checkColsSlicesFrom_step chkC_b_44_c0 lenC_b_44_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_44 26
  · dsimp only [qSls_b_44]
    refine checkMatSlicesFrom_step chkQ_b_44_s0 lenQ_b_44_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_44 bCols_44 26

def qSls_b_45 : List (List (List Int)) := [qRows_b_45_s0]
def qMat_b_45 : QMat := QMat.ofUpperRows qSls_b_45.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_45 : BlockQValid (cert0253Blocks[45]!) qMat_b_45 := by
  refine blockQValid_of_lit_slices _ 19 (by decide) (fun cy => famTree_6_7_13185_lt_nf_19 (cy >>> 15)) bWs_45 chkWs_b_45 bCols_45 bColSls_45 rfl rfl ?_ qSls_b_45 (by decide) ?_
  · dsimp only [bColSls_45]
    refine checkColsSlicesFrom_step chkC_b_45_c0 lenC_b_45_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_45 19
  · dsimp only [qSls_b_45]
    refine checkMatSlicesFrom_step chkQ_b_45_s0 lenQ_b_45_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_45 bCols_45 19

def qSls_b_46 : List (List (List Int)) := [qRows_b_46_s0]
def qMat_b_46 : QMat := QMat.ofUpperRows qSls_b_46.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_46 : BlockQValid (cert0253Blocks[46]!) qMat_b_46 := by
  refine blockQValid_of_lit_slices _ 18 (by decide) (fun cy => famTree_6_7_15233_lt_nf_18 (cy >>> 15)) bWs_46 chkWs_b_46 bCols_46 bColSls_46 rfl rfl ?_ qSls_b_46 (by decide) ?_
  · dsimp only [bColSls_46]
    refine checkColsSlicesFrom_step chkC_b_46_c0 lenC_b_46_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_46 18
  · dsimp only [qSls_b_46]
    refine checkMatSlicesFrom_step chkQ_b_46_s0 lenQ_b_46_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_46 bCols_46 18

def qSls_b_47 : List (List (List Int)) := [qRows_b_47_s0]
def qMat_b_47 : QMat := QMat.ofUpperRows qSls_b_47.flatten
set_option maxRecDepth 2048 in
theorem blockQValid_47 : BlockQValid (cert0253Blocks[47]!) qMat_b_47 := by
  refine blockQValid_of_lit_slices _ 17 (by decide) (fun cy => famTree_6_7_14209_lt_nf_17 (cy >>> 15)) bWs_47 chkWs_b_47 bCols_47 bColSls_47 rfl rfl ?_ qSls_b_47 (by decide) ?_
  · dsimp only [bColSls_47]
    refine checkColsSlicesFrom_step chkC_b_47_c0 lenC_b_47_c0 rfl ?_
    exact checkColsSlicesFrom_nil bSqs_47 17
  · dsimp only [qSls_b_47]
    refine checkMatSlicesFrom_step chkQ_b_47_s0 lenQ_b_47_s0 rfl ?_
    exact checkMatSlicesFrom_nil bWs_47 bCols_47 17

def qSls_l_0 : List (List (List Int)) := [qRows_l_0_s0]
def qMat_l_0 : QMat := QMat.ofUpperRows qSls_l_0.flatten
set_option maxRecDepth 2048 in
theorem locQValid_0 : LocQValid (cert0253Locs[0]!) qMat_l_0 := by
  refine locQValid_of_lit_slices _ 15 (by decide) (fun cy => famTree_2_4_0_lt_nf_15 (cy >>> 1)) lWs_0 chkWs_l_0 lCols_0 lColSls_0 rfl rfl ?_ qSls_l_0 (by decide) ?_
  · dsimp only [lColSls_0]
    refine checkColsSlicesFrom_step chkC_l_0_c0 lenC_l_0_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_0 15
  · dsimp only [qSls_l_0]
    refine checkMatSlicesFrom_step chkQ_l_0_s0 lenQ_l_0_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_0 lCols_0 15

def qSls_l_1 : List (List (List Int)) := [qRows_l_1_s0]
def qMat_l_1 : QMat := QMat.ofUpperRows qSls_l_1.flatten
set_option maxRecDepth 2048 in
theorem locQValid_1 : LocQValid (cert0253Locs[1]!) qMat_l_1 := by
  refine locQValid_of_lit_slices _ 15 (by decide) (fun cy => famTree_2_4_0_lt_nf_15 (cy >>> 1)) lWs_1 chkWs_l_1 lCols_1 lColSls_1 rfl rfl ?_ qSls_l_1 (by decide) ?_
  · dsimp only [lColSls_1]
    refine checkColsSlicesFrom_step chkC_l_1_c0 lenC_l_1_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_1 15
  · dsimp only [qSls_l_1]
    refine checkMatSlicesFrom_step chkQ_l_1_s0 lenQ_l_1_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_1 lCols_1 15

def qSls_l_2 : List (List (List Int)) := [qRows_l_2_s0]
def qMat_l_2 : QMat := QMat.ofUpperRows qSls_l_2.flatten
set_option maxRecDepth 2048 in
theorem locQValid_2 : LocQValid (cert0253Locs[2]!) qMat_l_2 := by
  refine locQValid_of_lit_slices _ 4 (by decide) (fun cy => famTree_2_3_0_lt_nf_4 (cy >>> 1)) lWs_2 chkWs_l_2 lCols_2 lColSls_2 rfl rfl ?_ qSls_l_2 (by decide) ?_
  · dsimp only [lColSls_2]
    refine checkColsSlicesFrom_step chkC_l_2_c0 lenC_l_2_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_2 4
  · dsimp only [qSls_l_2]
    refine checkMatSlicesFrom_step chkQ_l_2_s0 lenQ_l_2_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_2 lCols_2 4

def qSls_l_3 : List (List (List Int)) := [qRows_l_3_s0]
def qMat_l_3 : QMat := QMat.ofUpperRows qSls_l_3.flatten
set_option maxRecDepth 2048 in
theorem locQValid_3 : LocQValid (cert0253Locs[3]!) qMat_l_3 := by
  refine locQValid_of_lit_slices _ 4 (by decide) (fun cy => famTree_2_3_0_lt_nf_4 (cy >>> 1)) lWs_3 chkWs_l_3 lCols_3 lColSls_3 rfl rfl ?_ qSls_l_3 (by decide) ?_
  · dsimp only [lColSls_3]
    refine checkColsSlicesFrom_step chkC_l_3_c0 lenC_l_3_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_3 4
  · dsimp only [qSls_l_3]
    refine checkMatSlicesFrom_step chkQ_l_3_s0 lenQ_l_3_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_3 lCols_3 4

def qSls_l_4 : List (List (List Int)) := [qRows_l_4_s0]
def qMat_l_4 : QMat := QMat.ofUpperRows qSls_l_4.flatten
set_option maxRecDepth 2048 in
theorem locQValid_4 : LocQValid (cert0253Locs[4]!) qMat_l_4 := by
  refine locQValid_of_lit_slices _ 4 (by decide) (fun cy => famTree_2_3_0_lt_nf_4 (cy >>> 1)) lWs_4 chkWs_l_4 lCols_4 lColSls_4 rfl rfl ?_ qSls_l_4 (by decide) ?_
  · dsimp only [lColSls_4]
    refine checkColsSlicesFrom_step chkC_l_4_c0 lenC_l_4_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_4 4
  · dsimp only [qSls_l_4]
    refine checkMatSlicesFrom_step chkQ_l_4_s0 lenQ_l_4_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_4 lCols_4 4

def qSls_l_5 : List (List (List Int)) := [qRows_l_5_s0]
def qMat_l_5 : QMat := QMat.ofUpperRows qSls_l_5.flatten
set_option maxRecDepth 2048 in
theorem locQValid_5 : LocQValid (cert0253Locs[5]!) qMat_l_5 := by
  refine locQValid_of_lit_slices _ 4 (by decide) (fun cy => famTree_2_3_0_lt_nf_4 (cy >>> 1)) lWs_5 chkWs_l_5 lCols_5 lColSls_5 rfl rfl ?_ qSls_l_5 (by decide) ?_
  · dsimp only [lColSls_5]
    refine checkColsSlicesFrom_step chkC_l_5_c0 lenC_l_5_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_5 4
  · dsimp only [qSls_l_5]
    refine checkMatSlicesFrom_step chkQ_l_5_s0 lenQ_l_5_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_5 lCols_5 4

def qSls_l_6 : List (List (List Int)) := [qRows_l_6_s0]
def qMat_l_6 : QMat := QMat.ofUpperRows qSls_l_6.flatten
set_option maxRecDepth 2048 in
theorem locQValid_6 : LocQValid (cert0253Locs[6]!) qMat_l_6 := by
  refine locQValid_of_lit_slices _ 15 (by decide) (fun cy => famTree_2_4_0_lt_nf_15 (cy >>> 1)) lWs_6 chkWs_l_6 lCols_6 lColSls_6 rfl rfl ?_ qSls_l_6 (by decide) ?_
  · dsimp only [lColSls_6]
    refine checkColsSlicesFrom_step chkC_l_6_c0 lenC_l_6_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_6 15
  · dsimp only [qSls_l_6]
    refine checkMatSlicesFrom_step chkQ_l_6_s0 lenQ_l_6_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_6 lCols_6 15

def qSls_l_7 : List (List (List Int)) := [qRows_l_7_s0]
def qMat_l_7 : QMat := QMat.ofUpperRows qSls_l_7.flatten
set_option maxRecDepth 2048 in
theorem locQValid_7 : LocQValid (cert0253Locs[7]!) qMat_l_7 := by
  refine locQValid_of_lit_slices _ 3 (by decide) (fun cy => famTree_2_3_1_lt_nf_3 (cy >>> 1)) lWs_7 chkWs_l_7 lCols_7 lColSls_7 rfl rfl ?_ qSls_l_7 (by decide) ?_
  · dsimp only [lColSls_7]
    refine checkColsSlicesFrom_step chkC_l_7_c0 lenC_l_7_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_7 3
  · dsimp only [qSls_l_7]
    refine checkMatSlicesFrom_step chkQ_l_7_s0 lenQ_l_7_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_7 lCols_7 3

def qSls_l_8 : List (List (List Int)) := [qRows_l_8_s0]
def qMat_l_8 : QMat := QMat.ofUpperRows qSls_l_8.flatten
set_option maxRecDepth 2048 in
theorem locQValid_8 : LocQValid (cert0253Locs[8]!) qMat_l_8 := by
  refine locQValid_of_lit_slices _ 3 (by decide) (fun cy => famTree_2_3_1_lt_nf_3 (cy >>> 1)) lWs_8 chkWs_l_8 lCols_8 lColSls_8 rfl rfl ?_ qSls_l_8 (by decide) ?_
  · dsimp only [lColSls_8]
    refine checkColsSlicesFrom_step chkC_l_8_c0 lenC_l_8_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_8 3
  · dsimp only [qSls_l_8]
    refine checkMatSlicesFrom_step chkQ_l_8_s0 lenQ_l_8_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_8 lCols_8 3

def qSls_l_9 : List (List (List Int)) := [qRows_l_9_s0]
def qMat_l_9 : QMat := QMat.ofUpperRows qSls_l_9.flatten
set_option maxRecDepth 2048 in
theorem locQValid_9 : LocQValid (cert0253Locs[9]!) qMat_l_9 := by
  refine locQValid_of_lit_slices _ 2 (by decide) (fun cy => famTree_1_2_0_lt_nf_2 (cy >>> 0)) lWs_9 chkWs_l_9 lCols_9 lColSls_9 rfl rfl ?_ qSls_l_9 (by decide) ?_
  · dsimp only [lColSls_9]
    refine checkColsSlicesFrom_step chkC_l_9_c0 lenC_l_9_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_9 2
  · dsimp only [qSls_l_9]
    refine checkMatSlicesFrom_step chkQ_l_9_s0 lenQ_l_9_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_9 lCols_9 2

def qSls_l_10 : List (List (List Int)) := [qRows_l_10_s0]
def qMat_l_10 : QMat := QMat.ofUpperRows qSls_l_10.flatten
set_option maxRecDepth 2048 in
theorem locQValid_10 : LocQValid (cert0253Locs[10]!) qMat_l_10 := by
  refine locQValid_of_lit_slices _ 12 (by decide) (fun cy => famTree_1_4_0_lt_nf_12 (cy >>> 0)) lWs_10 chkWs_l_10 lCols_10 lColSls_10 rfl rfl ?_ qSls_l_10 (by decide) ?_
  · dsimp only [lColSls_10]
    refine checkColsSlicesFrom_step chkC_l_10_c0 lenC_l_10_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_10 12
  · dsimp only [qSls_l_10]
    refine checkMatSlicesFrom_step chkQ_l_10_s0 lenQ_l_10_s0 rfl ?_
    exact checkMatSlicesFrom_nil lWs_10 lCols_10 12

def qSls_l_11 : List (List (List Int)) := [qRows_l_11_s0, qRows_l_11_s1, qRows_l_11_s2]
def qMat_l_11 : QMat := QMat.ofUpperRows qSls_l_11.flatten
set_option maxRecDepth 2048 in
theorem locQValid_11 : LocQValid (cert0253Locs[11]!) qMat_l_11 := by
  refine locQValid_of_lit_slices _ 57 (by decide) (fun cy => famTree_2_5_0_lt_nf_57 (cy >>> 1)) lWs_11 chkWs_l_11 lCols_11 lColSls_11 rfl rfl ?_ qSls_l_11 (by decide) ?_
  · dsimp only [lColSls_11]
    refine checkColsSlicesFrom_step chkC_l_11_c0 lenC_l_11_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_11 57
  · dsimp only [qSls_l_11]
    refine checkMatSlicesFrom_step chkQ_l_11_s0 lenQ_l_11_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_l_11_s1 lenQ_l_11_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_l_11_s2 lenQ_l_11_s2 rfl ?_
    exact checkMatSlicesFrom_nil lWs_11 lCols_11 57

def qSls_l_12 : List (List (List Int)) := [qRows_l_12_s0, qRows_l_12_s1, qRows_l_12_s2]
def qMat_l_12 : QMat := QMat.ofUpperRows qSls_l_12.flatten
set_option maxRecDepth 2048 in
theorem locQValid_12 : LocQValid (cert0253Locs[12]!) qMat_l_12 := by
  refine locQValid_of_lit_slices _ 57 (by decide) (fun cy => famTree_2_5_0_lt_nf_57 (cy >>> 1)) lWs_12 chkWs_l_12 lCols_12 lColSls_12 rfl rfl ?_ qSls_l_12 (by decide) ?_
  · dsimp only [lColSls_12]
    refine checkColsSlicesFrom_step chkC_l_12_c0 lenC_l_12_c0 rfl ?_
    exact checkColsSlicesFrom_nil lSqs_12 57
  · dsimp only [qSls_l_12]
    refine checkMatSlicesFrom_step chkQ_l_12_s0 lenQ_l_12_s0 rfl ?_
    refine checkMatSlicesFrom_step chkQ_l_12_s1 lenQ_l_12_s1 rfl ?_
    refine checkMatSlicesFrom_step chkQ_l_12_s2 lenQ_l_12_s2 rfl ?_
    exact checkMatSlicesFrom_nil lWs_12 lCols_12 57

def cert0253QBlocks : List QMat := [
  qMat_b_0, qMat_b_1, qMat_b_2, qMat_b_3, qMat_b_4, qMat_b_5, qMat_b_6, qMat_b_7, qMat_b_8, qMat_b_9, qMat_b_10, qMat_b_11, qMat_b_12, qMat_b_13, qMat_b_14, qMat_b_15, qMat_b_16, qMat_b_17, qMat_b_18, qMat_b_19, qMat_b_20, qMat_b_21, qMat_b_22, qMat_b_23, qMat_b_24, qMat_b_25, qMat_b_26, qMat_b_27, qMat_b_28, qMat_b_29, qMat_b_30, qMat_b_31, qMat_b_32, qMat_b_33, qMat_b_34, qMat_b_35, qMat_b_36, qMat_b_37, qMat_b_38, qMat_b_39, qMat_b_40, qMat_b_41, qMat_b_42, qMat_b_43, qMat_b_44, qMat_b_45, qMat_b_46, qMat_b_47
]

def cert0253QLocs : List QMat := [
  qMat_l_0, qMat_l_1, qMat_l_2, qMat_l_3, qMat_l_4, qMat_l_5, qMat_l_6, qMat_l_7, qMat_l_8, qMat_l_9, qMat_l_10, qMat_l_11, qMat_l_12
]

theorem cert0253_q_valid : FastCertQValid cert0253Fast cert0253QBlocks cert0253QLocs := by
  refine ⟨?_, ?_⟩
  · exact ListRel.cons blockQValid_0 (ListRel.cons blockQValid_1 (ListRel.cons blockQValid_2 (ListRel.cons blockQValid_3 (ListRel.cons blockQValid_4 (ListRel.cons blockQValid_5 (ListRel.cons blockQValid_6 (ListRel.cons blockQValid_7 (ListRel.cons blockQValid_8 (ListRel.cons blockQValid_9 (ListRel.cons blockQValid_10 (ListRel.cons blockQValid_11 (ListRel.cons blockQValid_12 (ListRel.cons blockQValid_13 (ListRel.cons blockQValid_14 (ListRel.cons blockQValid_15 (ListRel.cons blockQValid_16 (ListRel.cons blockQValid_17 (ListRel.cons blockQValid_18 (ListRel.cons blockQValid_19 (ListRel.cons blockQValid_20 (ListRel.cons blockQValid_21 (ListRel.cons blockQValid_22 (ListRel.cons blockQValid_23 (ListRel.cons blockQValid_24 (ListRel.cons blockQValid_25 (ListRel.cons blockQValid_26 (ListRel.cons blockQValid_27 (ListRel.cons blockQValid_28 (ListRel.cons blockQValid_29 (ListRel.cons blockQValid_30 (ListRel.cons blockQValid_31 (ListRel.cons blockQValid_32 (ListRel.cons blockQValid_33 (ListRel.cons blockQValid_34 (ListRel.cons blockQValid_35 (ListRel.cons blockQValid_36 (ListRel.cons blockQValid_37 (ListRel.cons blockQValid_38 (ListRel.cons blockQValid_39 (ListRel.cons blockQValid_40 (ListRel.cons blockQValid_41 (ListRel.cons blockQValid_42 (ListRel.cons blockQValid_43 (ListRel.cons blockQValid_44 (ListRel.cons blockQValid_45 (ListRel.cons blockQValid_46 (ListRel.cons blockQValid_47 ListRel.nil)))))))))))))))))))))))))))))))))))))))))))))))
  · exact ListRel.cons locQValid_0 (ListRel.cons locQValid_1 (ListRel.cons locQValid_2 (ListRel.cons locQValid_3 (ListRel.cons locQValid_4 (ListRel.cons locQValid_5 (ListRel.cons locQValid_6 (ListRel.cons locQValid_7 (ListRel.cons locQValid_8 (ListRel.cons locQValid_9 (ListRel.cons locQValid_10 (ListRel.cons locQValid_11 (ListRel.cons locQValid_12 ListRel.nil))))))))))))

end Erdos128

end