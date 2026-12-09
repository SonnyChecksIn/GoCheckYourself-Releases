import NistAuditSpec

open NistAuditSpec

def f16 : List Int := [36, -4, -2, -43, 20, 14, 34, 18, -10, -2, -36, 13, -11, -4, 7, -3]
def g16 : List Int := [33, -50, 0, -53, -15, -3, -35, 6, 3, -22, 6, -2, -6, 0, -42, 52]
def F16 : List Int := [-29, 58, -57, -6, -16, 27, 62, -27, 50, 18, -53, 13, -16, -60, -1, -8]
def G16 : List Int := [26, -7, -26, -27, 18, -26, -14, 20, -49, 50, -75, -96, 43, -81, 23, -62]

def coreSvpRows : List CoreSvpRow := [
  { b := 406, cls1000 := 118552, q265_1000 := 107590, q257_1000 := 104342, q250_1000 := 101500 },
  { b := 414, cls1000 := 120888, q265_1000 := 109710, q257_1000 := 106398, q250_1000 := 103500 },
  { b := 483, cls1000 := 141036, q265_1000 := 127995, q257_1000 := 124131, q250_1000 := 120750 },
  { b := 415, cls1000 := 121180, q265_1000 := 109975, q257_1000 := 106655, q250_1000 := 103750 }
]

theorem involutions_exact : involutions256 = [1, 127, 129, 255] := by decide
theorem mlkem512_dmin_exact : mlkem512DMinValid 2140356 = true := by decide
theorem burnside_counts_exact : burnsideSumsValid 65 2667 83392 = true := by decide
theorem fndsa_ntru16_exact : ntruEqValid f16 g16 F16 G16 12289 = true := by decide
theorem core_svp_exact : coreSvpRows.all coreSvpRowValid = true := by decide

theorem all_nist_audit_verified :
    (involutions256 == [1, 127, 129, 255]) &&
    mlkem512DMinValid 2140356 &&
    burnsideSumsValid 65 2667 83392 &&
    ntruEqValid f16 g16 F16 G16 12289 &&
    coreSvpRows.all coreSvpRowValid = true := by
  decide
