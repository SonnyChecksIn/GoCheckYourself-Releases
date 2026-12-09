/-
Pure Lean 4 (zero Mathlib, kernel-only decidable checks) kernel checker for
NIST FIPS 206 (FN-DSA / Falcon) parameters, fixed-point FFT / iFFT / LDL* tree
error bounds, Prest (2017) discrete Gaussian Renyi divergence bounds, and Q_s = 2^64 composition.
-/

namespace FndsaChecker

/-- Dyadic scale S = 2^96 for real quantities, S_L = 2^32 for security bit loss. -/
def S : Nat := 2 ^ 96
def SL : Nat := 2 ^ 32
def Qs : Nat := 2 ^ 64
def qMod : Nat := 12289

def ceildiv (a b : Nat) : Nat :=
  if b == 0 then 0 else (a + b - 1) / b

def isqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    if x == 0 then 0
    else
      let nx := (x + n / x) / 2
      if nx >= x then x else isqrtAux n fuel nx

def sqrtCeil (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let x0 := 2 ^ ((Nat.log2 n) / 2 + 1)
    let r := isqrtAux n 200 x0
    if r * r < n then r + 1 else r

def sqrtFloor (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let x0 := 2 ^ ((Nat.log2 n) / 2 + 1)
    let r := isqrtAux n 200 x0
    if r * r > n then r - 1 else r

/-- Alternating Machin arctan series enclosure scaled by S. -/
def atanInvBoundsAux (num d : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, lo, hi => (lo, hi)
  | k + 1, idx, lo, hi =>
    let denom := (2 * idx + 1) * (d ^ (2 * idx + 1))
    let term := num * S / denom
    let termCeil := ceildiv (num * S) denom
    if idx % 2 == 0 then
      let nhi := lo + termCeil
      atanInvBoundsAux num d k (idx + 1) lo nhi
    else
      let nlo := if hi > term then hi - term - 1 else 0
      atanInvBoundsAux num d k (idx + 1) nlo hi

def piBounds : Nat × Nat :=
  let (lo1, hi1) := atanInvBoundsAux 16 5 44 0 0 0
  let (lo2, hi2) := atanInvBoundsAux 4 239 14 0 0 0
  (lo1 - hi2, hi1 - lo2)

/-- atanh(1/3) series for ln(2) = 2 * sum_{k>=0} 1/((2k+1)*3^(2k+1)), scaled by S. -/
def ln2BoundsAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, idx, acc =>
    let denom := (2 * idx + 1) * (3 ^ (2 * idx + 1))
    ln2BoundsAux k (idx + 1) (acc + (2 * S) / denom)

def ln2Bounds : Nat × Nat :=
  let lo := ln2BoundsAux 36 0 0
  let rem := ceildiv (2 * S * 9) (73 * (3 ^ 73) * 8) + 36
  (lo, lo + rem)

/-- Integer repeated-squaring bounds for exp(x/S), 32nd power of exp(x/(32*S)). -/
def expSeriesLowerAux (y_s : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, idx, term, acc =>
    let nt := (term * y_s) / (idx * S)
    expSeriesLowerAux y_s k (idx + 1) nt (acc + nt)

def expSeriesUpperAux (y_s : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, term, acc => (term, acc)
  | k + 1, idx, term, acc =>
    let nt := ceildiv (term * y_s) (idx * S)
    expSeriesUpperAux y_s k (idx + 1) nt (acc + nt)

def pow32Lower (x : Nat) : Nat :=
  let p2 := (x * x) / S
  let p4 := (p2 * p2) / S
  let p8 := (p4 * p4) / S
  let p16 := (p8 * p8) / S
  (p16 * p16) / S

def pow32Upper (x : Nat) : Nat :=
  let p2 := ceildiv (x * x) S
  let p4 := ceildiv (p2 * p2) S
  let p8 := ceildiv (p4 * p4) S
  let p16 := ceildiv (p8 * p8) S
  ceildiv (p16 * p16) S

def expLowerS (x_s : Nat) : Nat :=
  let y_s := x_s / 32
  let base := expSeriesLowerAux y_s 28 1 S S
  pow32Lower base

def expUpperS (x_s : Nat) : Nat :=
  let y_s := ceildiv x_s 32
  let (lastT, sumS) := expSeriesUpperAux y_s 28 1 S S
  let rem := ceildiv (lastT * y_s) (29 * S - y_s)
  pow32Upper (sumS + rem)

structure SchemeParams where
  n          : Nat
  d          : Nat
  lam        : Nat
  tau        : Nat
  sminLo     : Nat
  sminHi     : Nat
  beta2Floor : Nat
  deriving Repr

/-- Verify exact FIPS 206 / Falcon parameters against Machin pi, sqrt(2), sqrt(q), exp(2*pi^2*smin^2), and floor(beta^2). -/
def checkSchemeParams (sp : SchemeParams) : Bool :=
  let n := sp.n
  let d := sp.d
  let lam := sp.lam
  let (piLo, piHi) := piBounds
  let sqrt2Lo := sqrtFloor (2 * S * S)
  let sqrt2Hi := sqrtCeil (2 * S * S)
  let sqrtqLo := sqrtFloor (qMod * S * S)
  let sqrtqHi := sqrtCeil (qMod * S * S)
  let sqrt2nLo := sqrtFloor (2 * n * S * S)
  let sqrt2nHi := sqrtCeil (2 * n * S * S)
  -- Check 2^d == n
  let okDim := (2 ^ d == n)
  -- Check target 4*n*(1 + sqrt(lam * 2^64))
  let sqrtLamQsLo :=
    if lam == 128 then 8 * (2 ^ 32) * sqrt2Lo
    else if lam == 256 then 16 * (2 ^ 32) * S
    else 0
  let sqrtLamQsHi :=
    if lam == 128 then 8 * (2 ^ 32) * sqrt2Hi
    else if lam == 256 then 16 * (2 ^ 32) * S
    else 0
  let targetLo := 4 * n * (S + sqrtLamQsLo)
  let targetHi := 4 * n * (S + sqrtLamQsHi)
  -- Check exp(2 * pi^2 * sminLo^2) <= targetLo and targetHi <= exp(2 * pi^2 * sminHi^2)
  let xLo := (2 * piLo * piLo / S) * ((sp.sminLo * sp.sminLo) / S) / S
  let xHi := ceildiv (ceildiv (2 * piHi * piHi) S * ceildiv (sp.sminHi * sp.sminHi) S) S
  let eLo := expLowerS xLo
  let eHi := expUpperS xHi
  let okSmin := (sp.sminLo < sp.sminHi) && (eLo <= targetLo) && (targetHi <= eHi) && (sqrtLamQsLo > 0)
  -- Check sigma = 1.17 * sqrt(q) * smin and floor(beta^2) where beta = 1.1 * sqrt(2n) * sigma
  let sigLo := (117 * sqrtqLo / 100) * sp.sminLo / S
  let sigHi := ceildiv (ceildiv (117 * sqrtqHi) 100 * sp.sminHi) S
  let betaLo := (11 * sqrt2nLo / 10) * sigLo / S
  let betaHi := ceildiv (ceildiv (11 * sqrt2nHi) 10 * sigHi) S
  let b2Lo := (betaLo * betaLo) / (S * S)
  let b2Hi := ceildiv (betaHi * betaHi) (S * S)
  let okBeta := (sp.beta2Floor <= b2Lo) && (b2Hi <= sp.beta2Floor + 1)
  -- Check sigma_min < sigma_max (1.8205)
  let smaxLo := (18205 * S) / 10000
  let okMax := sp.sminHi < smaxLo
  okDim && okSmin && okBeta && okMax

def sqrtNatScale (k : Nat) (sqrt2Hi : Nat) : Nat :=
  if k % 2 == 0 then (2 ^ (k / 2)) * S
  else (2 ^ (k / 2)) * sqrt2Hi

/-- Stage-by-stage forward FFT l2 upper bound over `steps` stages. -/
def runFftL2Aux (sqrt2Hi nCurSqrtS ninL2S eb ebS2 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, E => E
  | rem + 1, idx, E =>
    let p2 := sqrtNatScale idx sqrt2Hi
    let xs := ceildiv (p2 * ninL2S) S
    let factor := ceildiv (sqrt2Hi * (S + ebS2)) S
    let nE := ceildiv (factor * E) S + ceildiv (ebS2 * xs) S + ceildiv (2 * nCurSqrtS * eb) S
    runFftL2Aux sqrt2Hi nCurSqrtS ninL2S eb ebS2 rem (idx + 1) nE

/-- Stage-by-stage forward FFT l_inf upper bound over `steps` stages. -/
def runFftLinfAux (sqrt2Hi ninLinf ninL2S eb : Nat) : Nat → Nat → Nat → Nat
  | 0, _, M => M
  | rem + 1, idx, M =>
    let xsA := (2 ^ idx) * ninLinf * S
    let xsB := ceildiv (sqrtNatScale idx sqrt2Hi * ninL2S) S
    let xs := if xsA <= xsB then xsA else xsB
    let factor := S + sqrt2Hi + 2 * eb
    let nM := ceildiv (factor * M) S + ceildiv (2 * eb * xs) S + 2 * eb
    runFftLinfAux sqrt2Hi ninLinf ninL2S eb rem (idx + 1) nM

/-- Stage-by-stage inverse FFT (iFFT) l2 upper bound over `steps` stages. -/
def runIfftL2Aux (sqrt2Lo sqrt2Hi nCurSqrt2S ninL2S eb ebS2 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, E => E
  | rem + 1, idx, E =>
    let invP2 := ceildiv (S * S) (sqrtNatScale idx sqrt2Hi)
    let ys := ceildiv (invP2 * ninL2S) S
    let factor := ceildiv ((S + ebS2) * S) sqrt2Lo
    let nE := ceildiv (factor * E) S + ceildiv (eb * ys) S + ceildiv (nCurSqrt2S * eb) S
    runIfftL2Aux sqrt2Lo sqrt2Hi nCurSqrt2S ninL2S eb ebS2 rem (idx + 1) nE

/-- Downward LDL* tree error propagation from level d-1 down to level 1. -/
def runTreeLevelsAux (tau sigmaMaxS rhoLdlHi ampL2Hi sqrt1pRho2Hi sqrt2Hi invSqrt2S eb ebS2 normChatRatio : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, E => E
  | ellPred + 1, ampPow, E =>
    let ell := ellPred + 1
    let nAmpPow := ceildiv (ampPow * ampL2Hi) S
    let sqrtM := sqrtNatScale ell sqrt2Hi
    let sqrtMhalf := sqrtNatScale ellPred sqrt2Hi
    let normTEll := ceildiv (normChatRatio * nAmpPow) S
    let eSplit := ceildiv (E * invSqrt2S) S + ceildiv (ceildiv (normTEll * invSqrt2S) S * ebS2) S + ceildiv (sqrtM * eb) S
    let normZSub := ceildiv (sqrtMhalf * (tau * sigmaMaxS + 2 * S)) S
    let eMerge := if ellPred > 0 then runFftL2Aux sqrt2Hi sqrtMhalf normZSub eb ebS2 ellPred 0 0 else 0
    let resSub := ceildiv (sqrtMhalf * tau * sigmaMaxS) S
    let nE := ceildiv (sqrt1pRho2Hi * eSplit) S + ceildiv (rhoLdlHi * eMerge) S + ceildiv ((resSub + eSplit + eMerge) * ebS2) S + ceildiv (2 * sqrtMhalf * eb) S
    runTreeLevelsAux tau sigmaMaxS rhoLdlHi ampL2Hi sqrt1pRho2Hi sqrt2Hi invSqrt2S eb ebS2 normChatRatio ellPred nAmpPow nE

/-- Compute exact scaled-integer upper bounds (dMuS, dSigS, fftL2S, fftLinfS, ifftL2S) at fractional bit width b. -/
def computeTreeBounds (sp : SchemeParams) (b : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let sqrt2Lo := sqrtFloor (2 * S * S)
  let sqrt2Hi := sqrtCeil (2 * S * S)
  let sqrtqLo := sqrtFloor (qMod * S * S)
  let sigmaMaxS := ceildiv (18205 * S) 10000
  let eb := 2 ^ (96 - b)
  let ebS2 := ceildiv (sqrt2Hi * eb) S
  let rhoLdlHi := ceildiv ((sigmaMaxS * sigmaMaxS - sp.sminLo * sp.sminLo) * S) (sigmaMaxS * sigmaMaxS + sp.sminLo * sp.sminLo)
  let ampL2Hi := sqrtCeil (ceildiv (S * S + rhoLdlHi * rhoLdlHi) 2)
  let sqrt1pRho2Hi := sqrtCeil (S * S + rhoLdlHi * rhoLdlHi)
  let invSqrt2S := ceildiv (S * S) sqrt2Lo

  let sqrtN := sqrtNatScale sp.d sqrt2Hi
  let sqrtNhalf := sqrtNatScale (sp.d - 1) sqrt2Hi
  let sqrt2N := sqrtNatScale (sp.d + 1) sqrt2Hi
  let normC := 6144 * sqrtN

  let eFftC := runFftL2Aux sqrt2Hi sqrtN normC eb ebS2 sp.d 0 0
  let mFftC := runFftLinfAux sqrt2Hi 6144 normC eb sp.d 0 0
  let normChat := ceildiv (sqrtNhalf * normC) S
  let eIfftC := runIfftL2Aux sqrt2Lo sqrt2Hi sqrt2N normChat eb ebS2 sp.d 0 0

  let ratioB := ceildiv (ceildiv (sqrt2Hi * 117) 100 * S) sqrtqLo
  let eT := ceildiv (eFftC * (ratioB + ceildiv ebS2 qMod)) S + ceildiv (normChat * ceildiv ebS2 qMod) S + ceildiv (2 * sqrtN * eb) S

  let normZ1 := ceildiv (normC * ceildiv (117 * S) 100) sqrtqLo + ceildiv (sp.tau * sigmaMaxS * sqrtNhalf) S
  let eMergeRoot := runFftL2Aux sqrt2Hi sqrtNhalf normZ1 eb ebS2 (sp.d - 1) 0 0
  let resRoot := ceildiv (sqrtNhalf * sp.tau * sigmaMaxS) S
  let eRootLeft := 2 * eT + eMergeRoot + ceildiv ((resRoot + eT + eMergeRoot) * ebS2) S + ceildiv (2 * sqrtN * eb) S
  let eStart := if eT >= eRootLeft then eT else eRootLeft
  let normChatRatio := ceildiv (normChat * ratioB) S
  let dMuS := runTreeLevelsAux sp.tau sigmaMaxS rhoLdlHi ampL2Hi sqrt1pRho2Hi sqrt2Hi invSqrt2S eb ebS2 normChatRatio (sp.d - 1) S eStart
  let dSigS := ceildiv (eb * sigmaMaxS) sp.sminLo * (sp.d + 2)
  (dMuS, dSigS, eFftC, mFftC, eIfftC)

/--
Verify certified upper bound on security loss (in bits) at integer order alpha >= 2
against budgetNum / budgetDen (e.g. 1/1 for < 1 bit, 2/1 for < 2 bits).
Includes center shift, variance drift, exact Poisson discrete theta bound, and tailcut term.
-/
def checkRenyiLossUpper (sp : SchemeParams) (b alpha budgetNum budgetDen : Nat) : Bool :=
  if b > 90 || alpha < 2 then false
  else
    let (piLo, piHi) := piBounds
    let (ln2Lo, _) := ln2Bounds
    let sigmaMaxS := ceildiv (18205 * S) 10000
    let (dMuS, dSigS, _, _, _) := computeTreeBounds sp b
    let uS := ceildiv (dMuS * S) sp.sminLo
    let vS := (alpha - 1) * (2 * dSigS + ceildiv (dSigS * dSigS) S)
    if vS >= S then false
    else
      let sStarSqLo := S - vS
      let M := 2 * sp.n * Qs
      -- Center-shift term (scaled by SL = 2^32)
      let contMuL := ceildiv (M * alpha * uS * uS * SL) (2 * sStarSqLo * ln2Lo)
      -- Variance-drift term: bounded cleanly by d_sig^2 * (alpha + 2) / ((1 - v) * ln2)
      let varL := ceildiv (M * dSigS * dSigS * (alpha + 2) * SL) (sStarSqLo * ln2Lo)
      -- Discrete theta term via exp(-2*pi^2*s_lo^2) upper bound
      let rLoS := S - dSigS
      let sLoS := (sp.sminLo * rLoS) / S
      let sStarDenSqS := alpha * S - (alpha - 1) * ((rLoS * rLoS) / S)
      let sStarLoS := (sLoS * S) / (sqrtCeil (sStarDenSqS * S))
      let sMinAllS := if sStarLoS <= sLoS then sStarLoS else sLoS
      let xTheta := (2 * piLo * piLo / S) * ((sMinAllS * sMinAllS) / S) / S
      let expPosLo := expLowerS xTheta
      let invQExpS := expPosLo / S -- >= 1/q_exp
      if invQExpS < 16 then false
      else
        -- theta_bound <= ((4*pi*alpha*dMu/sStarSq + 8*pi^2*smax*dsStar) / (q_exp^-1 - 4)) * (1 + alpha)
        let c1Num := 4 * piHi
        let muStarShiftS := ceildiv (alpha * dMuS * S) sStarSqLo
        let c2Base := ceildiv (8 * piHi * piHi) S
        let c2Num := ceildiv (c2Base * ceildiv (sigmaMaxS * (S + dSigS)) S) S
        let dsStarS := ceildiv (sigmaMaxS * (alpha + 2) * dSigS) S
        let dThetaSumS := ceildiv (c1Num * (muStarShiftS + alpha * dMuS) + c2Num * (dsStarS + alpha * ceildiv (sigmaMaxS * dSigS) S)) S
        let thetaBitsL := ceildiv (M * dThetaSumS * SL) ((alpha - 1) * (invQExpS - 4) * ln2Lo)
        -- Tailcut probability margin: M * 2 * exp(-tau^2/2) * 2^(lam) < 1/2^32 bit for tau >= 20 (512) or tau >= 24 (1024)
        let tauHalfS := (sp.tau * sp.tau * S) / 2 - ceildiv (sp.tau * uS) 1
        let expTailPos := expLowerS tauHalfS
        let tailMarginL := ceildiv (M * 4 * (2 ^ sp.lam) * SL) (expTailPos / S * ln2Lo) + 1
        let mDalphaL := contMuL + varL + thetaBitsL + tailMarginL
        -- Check lam * SL + (alpha - 1) * mDalphaL < alpha * SL * budgetNum / budgetDen
        (sp.lam * SL + (alpha - 1) * mDalphaL) * budgetDen < alpha * SL * budgetNum

/--
Uniform Poisson-summation rate bounds `(invSig2LoS, thetaF2HiS)` (both scaled by `S`) for
discrete-Gaussian single-ULP center shifts on any leaf with `sigma in [sigma_min, sigma_max]`.
Returns `(0, 0)` if `q0 = floor(exp(2 * pi^2 * sminLo^2)) < 16`.
-/
def singleUlpRateBounds (sp : SchemeParams) : Nat × Nat :=
  let (piLo, piHi) := piBounds
  let sigmaMaxHiS := ceildiv (18205 * S) 10000
  let invSig2LoS := (S * S * S) / (sigmaMaxHiS * sigmaMaxHiS)
  let xTheta := (2 * piLo * piLo / S) * ((sp.sminLo * sp.sminLo) / S) / S
  let expPosLo := expLowerS xTheta
  let q0 := expPosLo / S
  if q0 < 16 then (0, 0)
  else
    let denom1 := S * (q0 - 1) * (q0 - 1) * (q0 - 3)
    let denom2 := denom1 * (q0 - 3)
    let term1S := ceildiv (8 * piHi * piHi * q0 * (q0 + 1)) denom1
    let term2S := ceildiv (16 * piHi * piHi * q0 * q0) denom2
    let thetaF2HiS := term1S + term2S
    (invSig2LoS, thetaF2HiS)

/--
Lower bound check proving that fixed-point bit width `b` fails the security budget `lam`
at order `alpha = 2` even under a single-ULP (`2^-b`) center shift on a leaf with
`sigma in [sigma_min, sigma_max]`, explicitly subtracting the uniform Poisson-summation
discrete-Gaussian theta second-difference bound `thetaF2HiS`.
-/
def checkSingleUlpExceedsLam (sp : SchemeParams) (b : Nat) : Bool :=
  if b > 90 then false
  else
    let (_, ln2Hi) := ln2Bounds
    let (invSig2LoS, thetaF2HiS) := singleUlpRateBounds sp
    if invSig2LoS <= thetaF2HiS then false
    else
      let netRateLoS := invSig2LoS - thetaF2HiS
      let eb := 2 ^ (96 - b)
      let M := 2 * sp.n * Qs
      M * eb * eb * netRateLoS > sp.lam * S * S * ln2Hi

/--
All-alpha lower bound across every Renyi order alpha > 1 on the upper-bound gate formula via AM-GM:
Let C = M * (d_mu / smin_hi)^2 / (2 * ln2_hi) (using the upper bound d_mu from computeTreeBounds).
For all alpha > 1, f_C(alpha) = lam/alpha + (alpha - 1)*C >= 2*sqrt(lam*C) - C (and > lam when C > lam).
Rounding C downward to C_L <= C is justified by pointwise monotonicity f_C(alpha) >= f_{C_L}(alpha)
for each fixed alpha > 1 (not by global monotonicity of g(C) = 2*sqrt(lam*C) - C).
Hence C_L > lam (when B <= lam) or 4 * lam * C_L >= (B + C_L)^2 proves the upper-bound gate loss >= B for EVERY Renyi order alpha > 1.
-/
def checkUniversalLossAtLeast (sp : SchemeParams) (b budgetNum budgetDen : Nat) : Bool :=
  if b > 90 then false
  else
    let (_, ln2Hi) := ln2Bounds
    let (dMuS, _, _, _, _) := computeTreeBounds sp b
    let uLoS := (dMuS * S) / sp.sminHi
    let M := 2 * sp.n * Qs
    -- C scaled by SL: C_L = floor(M * uLoS^2 * SL / (2 * S * ln2Hi))
    let cL := (M * uLoS * uLoS * SL) / (2 * S * ln2Hi)
    -- If C >= lam, then for ALL alpha > 1: lam/alpha + (alpha-1)*C = lam + (alpha-1)*(alpha*C - lam)/alpha > lam
    if (cL > sp.lam * SL) && (budgetNum <= sp.lam * budgetDen) then true
    else
      -- Otherwise 2*sqrt(lam*C) - C >= B <==> 4*lam*C >= (B + C)^2
      let lhs := 4 * sp.lam * cL * (budgetDen * budgetDen) * SL
      let rhsBase := budgetNum * SL + cL * budgetDen
      lhs >= rhsBase * rhsBase

end FndsaChecker
