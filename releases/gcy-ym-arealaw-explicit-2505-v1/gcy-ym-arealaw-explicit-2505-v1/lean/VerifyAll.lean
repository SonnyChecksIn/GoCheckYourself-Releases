import AreaLawChecker

open YmAreaLawLean

set_option maxRecDepth 131072

def certD2Perim : DimCert :=
  { d := 2, allRect := false
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 1000
    bMin := 17, n0 := 160, bTrunc := 18, n0Trunc := 160, lEta := QPos.mkNorm 4 1
    rNetWitness := QPos.mkNorm 23 10, expRLo := QPos.mkNorm 99 10, uBad := QPos.mkNorm 1 39 }

def certD3Perim : DimCert :=
  { d := 3, allRect := false
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 6000
    bMin := 37, n0 := 658, bTrunc := 18, n0Trunc := 320, lEta := QPos.mkNorm 51 10
    rNetWitness := QPos.mkNorm 34 10, expRLo := QPos.mkNorm 299 10, uBad := QPos.mkNorm 1 127 }

def certD4Perim : DimCert :=
  { d := 4, allRect := false
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 16000
    bMin := 57, n0 := 1520, bTrunc := 18, n0Trunc := 480, lEta := QPos.mkNorm 57 10
    rNetWitness := QPos.mkNorm 4 1, expRLo := QPos.mkNorm 54 1, uBad := QPos.mkNorm 1 214 }

def certD5Perim : DimCert :=
  { d := 5, allRect := false
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 30000
    bMin := 75, n0 := 2667, bTrunc := 18, n0Trunc := 640, lEta := QPos.mkNorm 6 1
    rNetWitness := QPos.mkNorm 43 10, expRLo := QPos.mkNorm 73 1, uBad := QPos.mkNorm 1 300 }

def certD2AllRect : DimCert :=
  { d := 2, allRect := true
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 10000
    bMin := 13, n0 := 160, bTrunc := 18, n0Trunc := 160, lEta := QPos.mkNorm 63 10
    rNetWitness := QPos.mkNorm 47 10, expRLo := QPos.mkNorm 109 1, uBad := QPos.mkNorm 1 380 }

def certD3AllRect : DimCert :=
  { d := 3, allRect := true
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 25000
    bMin := 31, n0 := 552, bTrunc := 18, n0Trunc := 320, lEta := QPos.mkNorm 65 10
    rNetWitness := QPos.mkNorm 49 10, expRLo := QPos.mkNorm 134 1, uBad := QPos.mkNorm 1 504 }

def certD4AllRect : DimCert :=
  { d := 4, allRect := true
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 50000
    bMin := 51, n0 := 1360, bTrunc := 18, n0Trunc := 480, lEta := QPos.mkNorm 68 10
    rNetWitness := QPos.mkNorm 52 10, expRLo := QPos.mkNorm 181 1, uBad := QPos.mkNorm 1 728 }

def certD5AllRect : DimCert :=
  { d := 5, allRect := true
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 90000
    bMin := 71, n0 := 2525, bTrunc := 18, n0Trunc := 640, lEta := QPos.mkNorm 71 10
    rNetWitness := QPos.mkNorm 55 10, expRLo := QPos.mkNorm 240 1, uBad := QPos.mkNorm 1 959 }

theorem cert_d2_perim_ok : verifyDimCert certD2Perim = true := rfl
theorem cert_d3_perim_ok : verifyDimCert certD3Perim = true := rfl
theorem cert_d4_perim_ok : verifyDimCert certD4Perim = true := rfl
theorem cert_d5_perim_ok : verifyDimCert certD5Perim = true := rfl
theorem cert_d2_allrect_ok : verifyDimCert certD2AllRect = true := rfl
theorem cert_d3_allrect_ok : verifyDimCert certD3AllRect = true := rfl
theorem cert_d4_allrect_ok : verifyDimCert certD4AllRect = true := rfl
theorem cert_d5_allrect_ok : verifyDimCert certD5AllRect = true := rfl

theorem cert_d2_perim_trunc_b3_ok : verifyTruncB3Cert certD2Perim = true := rfl
theorem cert_d3_perim_trunc_b3_ok : verifyTruncB3Cert certD3Perim = true := rfl
theorem cert_d4_perim_trunc_b3_ok : verifyTruncB3Cert certD4Perim = true := rfl
theorem cert_d5_perim_trunc_b3_ok : verifyTruncB3Cert certD5Perim = true := rfl
theorem cert_d2_allrect_trunc_b3_ok : verifyTruncB3Cert certD2AllRect = true := rfl
theorem cert_d3_allrect_trunc_b3_ok : verifyTruncB3Cert certD3AllRect = true := rfl
theorem cert_d4_allrect_trunc_b3_ok : verifyTruncB3Cert certD4AllRect = true := rfl
theorem cert_d5_allrect_trunc_b3_ok : verifyTruncB3Cert certD5AllRect = true := rfl

def allCertsList : List DimCert :=
  [certD2Perim, certD3Perim, certD4Perim, certD5Perim,
   certD2AllRect, certD3AllRect, certD4AllRect, certD5AllRect]

theorem all_ym_arealaw_certs_ok : allCertsList.all verifyDimCert = true := rfl
theorem all_ym_trunc_b3_certs_ok : allCertsList.all verifyTruncB3Cert = true := rfl

theorem geom_invariants_verified (d : Nat) (hd : d ≥ 2) :
    let m_d := 2 * (d - 1)
    let delta_d := 4 * (m_d - 1)
    let c_M := 2 * delta_d + 1
    delta_d = 8 * d - 12 ∧ c_M = 16 * d - 23 :=
  geom_invariants_exact d hd
