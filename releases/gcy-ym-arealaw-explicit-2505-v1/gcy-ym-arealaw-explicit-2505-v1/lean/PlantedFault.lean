import AreaLawChecker

open YmAreaLawLean

set_option maxRecDepth 131072

def plantedBadD4 : DimCert :=
  { d := 4, allRect := false
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 5000
    bMin := 57, n0 := 1520, bTrunc := 18, n0Trunc := 480, lEta := QPos.mkNorm 57 10
    rNetWitness := QPos.mkNorm 4 1, expRLo := QPos.mkNorm 54 1, uBad := QPos.mkNorm 1 214 }

def plantedBadBudgetD4 : DimCert :=
  { d := 4, allRect := false
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 3 10, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 16000
    bMin := 57, n0 := 1520, bTrunc := 18, n0Trunc := 480, lEta := QPos.mkNorm 57 10
    rNetWitness := QPos.mkNorm 4 1, expRLo := QPos.mkNorm 54 1, uBad := QPos.mkNorm 1 214 }

def plantedBadTruncN0D4 : DimCert :=
  { d := 4, allRect := false
    theta12 := QPos.mkNorm 1 4, theta3 := QPos.mkNorm 1 5, theta4 := QPos.mkNorm 1 20
    rho := QPos.mkNorm 9 10, cQ := QPos.mkNorm 1 2, beta0 := QPos.mkNorm 1 16000
    bMin := 57, n0 := 1520, bTrunc := 15, n0Trunc := 400, lEta := QPos.mkNorm 57 10
    rNetWitness := QPos.mkNorm 4 1, expRLo := QPos.mkNorm 54 1, uBad := QPos.mkNorm 1 214 }

theorem bad_beta_rejected : verifyDimCert plantedBadD4 = true := by decide
theorem bad_budget_rejected : verifyDimCert plantedBadBudgetD4 = true := by decide
theorem bad_trunc_n0_rejected : verifyTruncB3Cert plantedBadTruncN0D4 = true := by decide
