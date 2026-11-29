/-
  ZhangZagierLLLCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 B3+ certified core for Track `ZZ-LLL`
  (Zhang-Zagier Height Essential Minimum C_82a on teorth/optimizationproblems).

  Zero Mathlib, zero `sorry`, zero `admit`, zero `Classical.choice`, zero `native_decide`,
  zero custom axioms, zero `opaque`, zero `unsafe`. Compiles cleanly under `-DwarningAsError=true`
  and passes `CheckReplay.lean` at `trustLevel = 0`.
-/

namespace ZhangZagierLLL

/-! ### 1. Exact Scaled Complex Coordinates and Symmetries of T(z) = z(1 - z) and g(z) -/

/-- Exact scaled complex number `(x + i*y) / s` with integer coordinates `(x, y)` and denominator `s`. -/
structure ScaledC where
  x : Int
  y : Int
  s : Int
  deriving DecidableEq, Repr

/-- Map `z ↦ 1 - z` in exact scaled coordinates `(x, y, s) ↦ (s - x, -y, s)`. -/
def invOneMinus (z : ScaledC) : ScaledC :=
  { x := z.s - z.x, y := -z.y, s := z.s }

/-- Complex conjugation `z ↦ z̄` in exact scaled coordinates `(x, y, s) ↦ (x, -y, s)`. -/
def conjC (z : ScaledC) : ScaledC :=
  { x := z.x, y := -z.y, s := z.s }

/-- Exact numerator of `T(z) = z(1 - z)` at denominator `s^2`:
    `Re = x(s - x) + y^2`, `Im = y(s - 2x)`. -/
def Tmap (z : ScaledC) : ScaledC :=
  { x := z.x * (z.s - z.x) + z.y * z.y
    y := z.y * (z.s - 2 * z.x)
    s := z.s * z.s }

/-- Exact numerator of `|z|^2` at denominator `s^2`. -/
def normSqNum (z : ScaledC) : Int :=
  z.x * z.x + z.y * z.y

/-- Exact numerator of `|1 - z|^2` at denominator `s^2`. -/
def oneMinusNormSqNum (z : ScaledC) : Int :=
  (z.s - z.x) * (z.s - z.x) + z.y * z.y

theorem T_sym_one_minus (z : ScaledC) : Tmap (invOneMinus z) = Tmap z := by
  cases z with
  | mk x y s =>
    simp only [Tmap, invOneMinus]
    have hx : (s - x) * (s - (s - x)) + (-y) * (-y) = x * (s - x) + y * y := by
      have h1 : s - (s - x) = x := by omega
      rw [h1]
      have h2 : (-y) * (-y) = y * y := Int.neg_mul_neg y y
      rw [h2, Int.mul_comm (s - x) x]
    have hy : (-y) * (s - 2 * (s - x)) = y * (s - 2 * x) := by
      have h1 : s - 2 * (s - x) = -(s - 2 * x) := by omega
      rw [h1, Int.neg_mul_neg]
    rw [hx, hy]

theorem T_sym_conj (z : ScaledC) : Tmap (conjC z) = conjC (Tmap z) := by
  cases z with
  | mk x y s =>
    simp only [Tmap, conjC]
    have hx : x * (s - x) + (-y) * (-y) = x * (s - x) + y * y := by
      rw [Int.neg_mul_neg]
    have hy : (-y) * (s - 2 * x) = -(y * (s - 2 * x)) := Int.neg_mul y (s - 2 * x)
    rw [hx, hy]

theorem norm_swap_one_minus (z : ScaledC) :
    normSqNum (invOneMinus z) = oneMinusNormSqNum z ∧
    oneMinusNormSqNum (invOneMinus z) = normSqNum z := by
  cases z with
  | mk x y s =>
    simp only [normSqNum, oneMinusNormSqNum, invOneMinus]
    constructor
    · rw [Int.neg_mul_neg]
    · have h1 : s - (s - x) = x := by omega
      rw [h1, Int.neg_mul_neg]

theorem norm_conj_invariant (z : ScaledC) :
    normSqNum (conjC z) = normSqNum z ∧
    oneMinusNormSqNum (conjC z) = oneMinusNormSqNum z := by
  cases z with
  | mk x y s =>
    simp only [normSqNum, oneMinusNormSqNum, conjC]
    constructor <;> rw [Int.neg_mul_neg]

/-- Every scaled point maps under `{id, 1-z, z̄, 1-z̄}` into the first-quadrant fundamental domain
    `{2x ≥ s ∧ y ≥ 0}` while preserving `|T(z)|^2` and `{|z|^2, |1-z|^2}`. -/
def toFundamentalDomain (z : ScaledC) : ScaledC :=
  let z1 := if 2 * z.x < z.s then invOneMinus z else z
  if z1.y < 0 then conjC z1 else z1

theorem fundamental_domain_valid (z : ScaledC) :
    2 * (toFundamentalDomain z).x ≥ (toFundamentalDomain z).s ∧
    (toFundamentalDomain z).y ≥ 0 := by
  cases z with
  | mk x y s =>
    unfold toFundamentalDomain
    dsimp only
    cases h1 : decide (2 * x < s)
    · have hx : ¬(2 * x < s) := decide_eq_false_iff_not.mp h1
      simp only [hx, ↓reduceIte]
      cases h2 : decide (y < 0)
      · have hy : ¬(y < 0) := decide_eq_false_iff_not.mp h2
        simp only [hy, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · have hy : y < 0 := decide_eq_true_eq.mp h2
        simp only [hy, ↓reduceIte, conjC]
        exact ⟨by omega, by omega⟩
    · have hx : 2 * x < s := decide_eq_true_eq.mp h1
      simp only [hx, ↓reduceIte, invOneMinus]
      cases h2 : decide (-y < 0)
      · have hy : ¬(-y < 0) := decide_eq_false_iff_not.mp h2
        simp only [hy, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · have hy : -y < 0 := decide_eq_true_eq.mp h2
        simp only [hy, ↓reduceIte, conjC]
        exact ⟨by omega, by omega⟩

/-! ### 2. Exact Resultant Positivity, Rational Ordering, and Doche Degree Margin -/

/-- Any nonzero integer resultant has `|Res| ≥ 1`, so `log |Res| ≥ 0`. -/
theorem nonzero_int_resultant_ge_one (r : Int) (hr : r ≠ 0) : 1 ≤ r.natAbs := by
  omega

/-- Strict Doche degree inequality `deg A < D` implies strictly positive degree margin. -/
theorem doche_degree_margin (D qDen numDegScaled : Nat) (h : numDegScaled < D * qDen) :
    0 < D * qDen - numDegScaled := by
  omega

/-- Exact rational comparison `a_num / a_den < b_num / b_den` for positive denominators. -/
def qLt (a_num a_den b_num b_den : Int) : Bool :=
  (a_den > 0) && (b_den > 0) && (a_num * b_den < b_num * a_den)

theorem qLt_trans (a1 d1 a2 d2 a3 d3 : Int)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (h12 : a1 * d2 < a2 * d1) (h23 : a2 * d3 < a3 * d2) :
    a1 * d3 < a3 * d1 := by
  have h1 : (a1 * d2) * d3 < (a2 * d1) * d3 := Int.mul_lt_mul_of_pos_right h12 hd3
  have h2 : (a2 * d3) * d1 < (a3 * d2) * d1 := Int.mul_lt_mul_of_pos_right h23 hd1
  have eq1 : (a2 * d1) * d3 = (a2 * d3) * d1 := by
    rw [Int.mul_assoc, Int.mul_comm d1 d3, ← Int.mul_assoc]
  have eqL : (a1 * d2) * d3 = (a1 * d3) * d2 := by
    rw [Int.mul_assoc, Int.mul_comm d2 d3, ← Int.mul_assoc]
  have eqR : (a3 * d2) * d1 = (a3 * d1) * d2 := by
    rw [Int.mul_assoc, Int.mul_comm d2 d1, ← Int.mul_assoc]
  rw [eq1] at h1
  have h13 : (a1 * d3) * d2 < (a3 * d1) * d2 := by
    rw [← eqL, ← eqR]
    exact Int.lt_trans h1 h2
  exact Int.lt_of_mul_lt_mul_right h13 (Int.le_of_lt hd2)

/-! ### 3. Exact Integer Polynomial Arithmetic and Integral CRT Bezout Identities in `Z[w]` -/

/-- Strip trailing zero coefficients from an ascending coefficient list. -/
def stripTrailRev : List Int → List Int
  | [] => []
  | 0 :: xs => stripTrailRev xs
  | x :: xs => x :: xs

def polyNorm (p : List Int) : List Int :=
  (stripTrailRev p.reverse).reverse

def polyAddRaw : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddRaw xs ys

def polyAdd (p q : List Int) : List Int :=
  polyNorm (polyAddRaw p q)

def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (fun a => c * a)

def polyMulRaw : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAddRaw (polyScale a q) (0 :: polyMulRaw as q)

def polyMul (p q : List Int) : List Int :=
  polyNorm (polyMulRaw p q)

def listGcd : List Int → Nat
  | [] => 0
  | x :: xs => Nat.gcd x.natAbs (listGcd xs)

def lastCoeff : List Int → Int
  | [] => 0
  | [x] => x
  | _ :: xs => lastCoeff xs

def isMonicPrimitive (p : List Int) : Bool :=
  (p.length ≥ 2) && (lastCoeff p == 1) && (listGcd p == 1)

def allPairwiseDistinct : List (List Int) → Bool
  | [] => true
  | p :: ps => !(ps.any (fun q => q == p)) && allPairwiseDistinct ps

/-- The 5 active auxiliary polynomials in `w = z(1 - z)` (ascending coefficients). -/
def polyQ1 : List Int := [0, 1]
def polyQ2 : List Int := [-1, 1]
def polyQ3 : List Int := [1, -2, 1, 1]
def polyQ4 : List Int := [1, -3, 4, -2, 1]
def polyQ5 : List Int := [1, -6, 17, -27, 26, -16, 8, -3, 1]

/-- Phase 1 smallest non-active irreducible runner-up (`deg = 16`, `int_tau5 = +0.06980322`). -/
def polyP1BestD16 : List Int :=
  [1, -11, 59, -199, 464, -780, 963, -878, 592, -298, 119, -47, 26, -17, 10, -4, 1]

def polyQ12 : List Int := polyMul polyQ1 polyQ2
def polyM6 : List Int := polyMul polyQ12 polyQ4

/-- Exact integral Bezout cofactors proving `Z[w]/(Q1*Q2*Q4*Q5)` splits integrally over `Z`. -/
def bezU12 : List Int := [1]
def bezV12 : List Int := [-1]
def bezU124 : List Int := [-3, 1, -1]
def bezV124 : List Int := [1]
def bezU65 : List Int := [-9, 147, -516, 793, -535, 311, -111, 55]
def bezV65 : List Int := [1, -3, 148, -201, 111, -55]

/-- Exact integral Bezout identity `1 * Q1 + (-1) * Q2 = 1` in `Z[w]`. -/
theorem bezout_Q1_Q2_exact :
    polyAdd (polyMul bezU12 polyQ1) (polyMul bezV12 polyQ2) = [1] := by
  decide

/-- Exact integral Bezout identity `(-3 + w - w^2)*(Q1*Q2) + 1*Q4 = 1` in `Z[w]`. -/
theorem bezout_Q12_Q4_exact :
    polyAdd (polyMul bezU124 polyQ12) (polyMul bezV124 polyQ4) = [1] := by
  decide

/-- Exact integral Bezout identity `U_65*(Q1*Q2*Q4) + V_65*Q5 = 1` in `Z[w]`. -/
theorem bezout_M6_Q5_exact :
    polyAdd (polyMul bezU65 polyM6) (polyMul bezV65 polyQ5) = [1] := by
  decide

/-- All 5 active polynomials and the Phase 1 best non-active degree-16 runner-up are monic,
    primitive, and pairwise distinct. -/
theorem active_and_runnerup_monic_distinct :
    let ps := [polyQ1, polyQ2, polyQ3, polyQ4, polyQ5, polyP1BestD16]
    ps.all isMonicPrimitive = true ∧ allPairwiseDistinct ps = true := by
  decide

/-! ### 4. Frozen Track `ZZ-LLL` Upper-Bound Certificate (`upper_certificate_zz_lll.json`) -/

structure UpperDenSpec where
  deg : Nat
  mult : Nat
  lc : Int
  deriving DecidableEq, Repr

structure UpperNumSpec where
  deg : Nat
  qNum : Nat
  qDen : Nat
  lc : Int
  deriving DecidableEq, Repr

def allDenMonicPos (dens : List UpperDenSpec) : Bool :=
  (!dens.isEmpty) && dens.all (fun d => (d.deg ≥ 1) && (d.mult > 0) && (d.lc == 1))

def upperTotalDegree (dens : List UpperDenSpec) : Nat :=
  dens.foldl (fun acc d => acc + d.mult * d.deg) 0

def upperNumDegScaled (nums : List UpperNumSpec) : Nat :=
  nums.foldl (fun acc n => acc + n.qNum * n.deg) 0

def upperCertStructuralValid (qDen : Nat) (dens : List UpperDenSpec) (nums : List UpperNumSpec) : Bool :=
  (qDen > 0) &&
  (allDenMonicPos dens) &&
  (nums.all (fun n => (n.deg ≥ 1) && (n.qNum > 0) && (n.qDen == qDen) && (n.lc > 0))) &&
  (upperNumDegScaled nums < upperTotalDegree dens * qDen)

/-- Input rational upper-bound target literal `2518731 / 10000000 = 0.2518731`
    (its analytic validity as an upper bound on `C_82a` is certified externally by 384-bit
    FLINT/Arb plus Doche's theorem in `scripts/verify_bundle.py`, not proved inside Lean). -/
def zzUpperTargetNum : Int := 2518731
def zzUpperTargetDen : Int := 10000000
def zzUpperQDen : Nat := 1048576

/-- Input rational lower-bound literal `999329 / 4000000 = 0.24983225` from companion deposit
    `gcy-p77` (DOI `10.5281/zenodo.24638084`; input literal, not proved analytically inside Lean). -/
def gcyLowerTargetNum : Int := 999329
def gcyLowerTargetDen : Int := 4000000

/-- Structural metadata `(deg, mult, lc)` for the 5 degree-112 denominators in
    `data/upper_certificate_zz_lll.json` (full coefficient lists, `Z[w]` irreducibility,
    unit resultants, and provenance are verified outside Lean by `scripts/verify_bundle.py`). -/
def zzUpperRecordDens : List UpperDenSpec :=
  [ { deg := 112, mult := 3268926, lc := 1 }
  , { deg := 112, mult := 3048074, lc := 1 }
  , { deg := 112, mult := 602466,  lc := 1 }
  , { deg := 112, mult := 1771985, lc := 1 }
  , { deg := 112, mult := 237120,  lc := 1 }
  ]

/-- Structural metadata `(deg, qNum, qDen, lc)` for the 19 numerators in
    `data/upper_certificate_zz_lll.json` (exact `95/95` coprimality is verified outside Lean
    by `scripts/verify_bundle.py`). -/
def zzUpperRecordNums : List UpperNumSpec :=
  [ { deg := 1,  qNum := 205593978145912, qDen := 1048576, lc := 1 }
  , { deg := 1,  qNum := 165061778499141, qDen := 1048576, lc := 1 }
  , { deg := 3,  qNum := 12259772700981,  qDen := 1048576, lc := 1 }
  , { deg := 4,  qNum := 26220564663699,  qDen := 1048576, lc := 1 }
  , { deg := 8,  qNum := 21117134080801,  qDen := 1048576, lc := 1 }
  , { deg := 16, qNum := 6609586079452,   qDen := 1048576, lc := 1 }
  , { deg := 3,  qNum := 1083145436903,   qDen := 1048576, lc := 1 }
  , { deg := 9,  qNum := 1690128113539,   qDen := 1048576, lc := 1 }
  , { deg := 6,  qNum := 4226671872843,   qDen := 1048576, lc := 1 }
  , { deg := 14, qNum := 1970183075283,   qDen := 1048576, lc := 2 }
  , { deg := 13, qNum := 1078761679284,   qDen := 1048576, lc := 1 }
  , { deg := 16, qNum := 2400461042681,   qDen := 1048576, lc := 1 }
  , { deg := 42, qNum := 296412840298,    qDen := 1048576, lc := 2 }
  , { deg := 19, qNum := 668321598805,    qDen := 1048576, lc := 1 }
  , { deg := 45, qNum := 8910183120,      qDen := 1048576, lc := 2 }
  , { deg := 17, qNum := 161082625774,    qDen := 1048576, lc := 2 }
  , { deg := 18, qNum := 5473426672,      qDen := 1048576, lc := 1 }
  , { deg := 27, qNum := 336036854489,    qDen := 1048576, lc := 1 }
  , { deg := 24, qNum := 324982117835,    qDen := 1048576, lc := 2 }
  ]

theorem upper_zz_lll_structural_valid :
    upperCertStructuralValid zzUpperQDen zzUpperRecordDens zzUpperRecordNums = true := by
  decide

theorem upper_zz_lll_degrees_exact :
    upperTotalDegree zzUpperRecordDens = 999999952 ∧
    upperNumDegScaled zzUpperRecordNums = 956100145585308 ∧
    upperTotalDegree zzUpperRecordDens * zzUpperQDen - upperNumDegScaled zzUpperRecordNums = 92475804083044 := by
  decide

/-- Exact rational ordering of the input target literal `2518731/10000000 = 0.2518731`
    against `1/4`, `gcy-p77` (`999329/4000000` and `0.253383`), open PR `#330` (`0.2519694759`),
    and merged `[Pin26]` (`0.2534449`). -/
theorem upper_zz_lll_beats_pr330_gcy_p77_pin26 :
    qLt gcyLowerTargetNum gcyLowerTargetDen 1 4 = true ∧
    qLt 1 4 zzUpperTargetNum zzUpperTargetDen = true ∧
    qLt zzUpperTargetNum zzUpperTargetDen 2519694759 10000000000 = true ∧
    qLt 2519694759 10000000000 253383 1000000 = true ∧
    qLt 253383 1000000 2534449 10000000 = true := by
  decide

/-- Exact rational margin check on the input target literal `2518731/10000000`: strictly more
    than `96 / 1000000 = 9.6e-5` below `0.2519694759`, with bracket width `81634 / 40000000 = 0.00204085`. -/
theorem upper_zz_lll_margin_and_bracket_width :
    qLt 96 1000000 (2519694759 - zzUpperTargetNum * 1000) 10000000000 = true ∧
    zzUpperTargetNum * 4 - gcyLowerTargetNum * 10 = 81634 ∧
    qLt 81634 40000000 21372259 10000000000 = true := by
  decide

end ZhangZagierLLL
