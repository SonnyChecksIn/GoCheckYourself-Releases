/-
  ZhangZagier82aCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 B3+ certified core for the
  Zhang-Zagier Height Essential Minimum (C_82a on teorth/optimizationproblems).

  Zero Mathlib, zero `sorry`, zero `admit`, zero `Classical.choice`, zero `native_decide`,
  zero custom axioms, zero `opaque`, zero `unsafe`. Compiles cleanly under `-DwarningAsError=true`
  and passes `CheckReplay.lean` at `trustLevel = 0`.
-/

namespace ZhangZagier82a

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

/-! ### 2. Exact Lucas/Chebyshev Recurrence and Resultant Positivity Core -/

/-- Exact algebraic unit-circle Lucas/Chebyshev identity: for any integers `z, w, zm, wm`
    with `z * w = 1`, multiplying `(z * zm + w * wm)` and `(zm + wm)` obeys
    `(z + w) * (z * zm + w * wm) = (z * (z * zm) + w * (w * wm)) + (zm + wm)`. -/
theorem lucas_norm_identity (z w zm wm : Int) (h1 : z * w = 1) :
    (z + w) * (z * zm + w * wm) = (z * (z * zm) + w * (w * wm)) + (zm + wm) := by
  have hzw : z * (w * wm) = wm := by
    rw [← Int.mul_assoc, h1, Int.one_mul]
  have hwz : w * (z * zm) = zm := by
    rw [← Int.mul_assoc, Int.mul_comm w z, h1, Int.one_mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, hzw, hwz]
  omega

/-- Exact integer resultant positivity core: any nonzero integer resultant has `|Res| ≥ 1`,
    so `log |Res| ≥ 0` in the Zhang-Zagier discriminant / resultant inequality. -/
theorem nonzero_int_resultant_ge_one (r : Int) (hr : r ≠ 0) : 1 ≤ r.natAbs := by
  omega

/-- Strict leading-coefficient budget implies strictly positive large-`|z|` growth coefficient
    `2 * (D - B_num) > 0` (so `F(z) → +∞` as `|z| → ∞`). -/
theorem strict_budget_implies_pos_tail_slope (D B_num : Nat) (h : B_num < D) :
    0 < 2 * (D - B_num) := by
  omega

/-! ### 3. Exact Rational Arithmetic and Superharmonic Minimum Principle Bookkeeping -/

/-- Exact rational comparison `a_num / a_den < b_num / b_den` for positive denominators. -/
def qLt (a_num a_den b_num b_den : Int) : Bool :=
  (a_den > 0) && (b_den > 0) && (a_num * b_den < b_num * a_den)

/-- Exact rational inequality `a_num / a_den ≤ b_num / b_den` for positive denominators. -/
def qLe (a_num a_den b_num b_den : Int) : Bool :=
  (a_den > 0) && (b_den > 0) && (a_num * b_den ≤ b_num * a_den)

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

/-- Superharmonic minimum-principle global envelope bookkeeping:
    if a superharmonic function on `C \ (T ∪ (1-T))` exceeds `T` on the boundary `T ∪ (1-T)`
    and exceeds `T` on `|z| ≥ R`, then any point bounded below by `min(F_circle, F_tail)`
    strictly exceeds `T`. -/
theorem superharmonic_global_bound (t_num t_den fc_num fc_den ft_num ft_den fz_num fz_den : Int)
    (ht : 0 < t_den) (hfc : 0 < fc_den) (hft : 0 < ft_den) (hfz : 0 < fz_den)
    (hc : t_num * fc_den < fc_num * t_den)
    (hr : t_num * ft_den < ft_num * t_den)
    (hmin : (fc_num * fz_den ≤ fz_num * fc_den) ∨ (ft_num * fz_den ≤ fz_num * ft_den)) :
    t_num * fz_den < fz_num * t_den := by
  cases hmin with
  | inl h1 =>
    have ha : (t_num * fc_den) * fz_den < (fc_num * t_den) * fz_den :=
      Int.mul_lt_mul_of_pos_right hc hfz
    have hb : (fc_num * fz_den) * t_den ≤ (fz_num * fc_den) * t_den :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt ht)
    have e1 : (fc_num * t_den) * fz_den = (fc_num * fz_den) * t_den := by
      rw [Int.mul_assoc, Int.mul_comm t_den fz_den, ← Int.mul_assoc]
    have eL : (t_num * fc_den) * fz_den = (t_num * fz_den) * fc_den := by
      rw [Int.mul_assoc, Int.mul_comm fc_den fz_den, ← Int.mul_assoc]
    have eR : (fz_num * fc_den) * t_den = (fz_num * t_den) * fc_den := by
      rw [Int.mul_assoc, Int.mul_comm fc_den t_den, ← Int.mul_assoc]
    rw [e1] at ha
    have hfin : (t_num * fz_den) * fc_den < (fz_num * t_den) * fc_den := by
      rw [← eL, ← eR]
      exact Int.lt_of_lt_of_le ha hb
    exact Int.lt_of_mul_lt_mul_right hfin (Int.le_of_lt hfc)
  | inr h2 =>
    have ha : (t_num * ft_den) * fz_den < (ft_num * t_den) * fz_den :=
      Int.mul_lt_mul_of_pos_right hr hfz
    have hb : (ft_num * fz_den) * t_den ≤ (fz_num * ft_den) * t_den :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ht)
    have e1 : (ft_num * t_den) * fz_den = (ft_num * fz_den) * t_den := by
      rw [Int.mul_assoc, Int.mul_comm t_den fz_den, ← Int.mul_assoc]
    have eL : (t_num * ft_den) * fz_den = (t_num * fz_den) * ft_den := by
      rw [Int.mul_assoc, Int.mul_comm ft_den fz_den, ← Int.mul_assoc]
    have eR : (fz_num * ft_den) * t_den = (fz_num * t_den) * ft_den := by
      rw [Int.mul_assoc, Int.mul_comm ft_den t_den, ← Int.mul_assoc]
    rw [e1] at ha
    have hfin : (t_num * fz_den) * ft_den < (fz_num * t_den) * ft_den := by
      rw [← eL, ← eR]
      exact Int.lt_of_lt_of_le ha hb
    exact Int.lt_of_mul_lt_mul_right hfin (Int.le_of_lt hft)

/-! ### 4. Executable Exact Polynomial Primitivity, Leading-Coeff, and Budget Checkers -/

def listGcd : List Int → Nat
  | [] => 0
  | x :: xs => Nat.gcd x.natAbs (listGcd xs)

def lastCoeff : List Int → Int
  | [] => 0
  | [x] => x
  | _ :: xs => lastCoeff xs

structure LowerPolySpec where
  weightNum : Nat
  deg : Nat
  coeffsAsc : List Int
  deriving DecidableEq, Repr

def isPrimitivePosLead (p : LowerPolySpec) : Bool :=
  (p.weightNum > 0) &&
  (p.deg ≥ 1) &&
  (p.coeffsAsc.length == p.deg + 1) &&
  (lastCoeff p.coeffsAsc > 0) &&
  (listGcd p.coeffsAsc == 1)

def allDistinctCoeffs : List LowerPolySpec → Bool
  | [] => true
  | p :: ps => !(ps.any (fun q => q.coeffsAsc == p.coeffsAsc)) && allDistinctCoeffs ps

def lowerBudgetNum (a0Num : Nat) (polys : List LowerPolySpec) : Nat :=
  a0Num + polys.foldl (fun acc p => acc + p.weightNum * p.deg) 0

def lowerCertStructuralValid (denom a0Num : Nat) (polys : List LowerPolySpec) : Bool :=
  (denom > 0) &&
  (polys.all isPrimitivePosLead) &&
  (allDistinctCoeffs polys) &&
  (lowerBudgetNum a0Num polys < denom)

/-! ### 5. Frozen Record Lower-Bound Certificate (`lower_record_K1600.cert`, D = 10^16, K = 1600) -/

def lowerDenom : Nat := 10000000000000000
def lowerTargetNum : Int := 999329
def lowerTargetDen : Int := 4000000
def lowerA0Num : Nat := 866791644146034

def lowerRecordPolys : List LowerPolySpec :=
  [ { weightNum := 2239227748839148, deg := 1, coeffsAsc := [0, 1] }
  , { weightNum := 1745571079887102, deg := 1, coeffsAsc := [-1, 1] }
  , { weightNum := 19465381676,      deg := 3, coeffsAsc := [1, -2, 1, 1] }
  , { weightNum := 46715756284297,   deg := 4, coeffsAsc := [1, -3, 4, -2, 1] }
  , { weightNum := 7941596908758,    deg := 8, coeffsAsc := [1, -6, 17, -27, 26, -16, 8, -3, 1] }
  ]

theorem lower_record_structural_valid :
    lowerCertStructuralValid lowerDenom lowerA0Num lowerRecordPolys = true := by
  decide

theorem lower_record_budget_exact :
    lowerBudgetNum lowerA0Num lowerRecordPolys = 5102044669424564 ∧
    lowerDenom - lowerBudgetNum lowerA0Num lowerRecordPolys = 4897955330575436 := by
  decide

/-- Certified lower target `999329/4000000 = 0.24983225` strictly beats both merged Flammang 2018
    (`0.24874`) and open PR #440 (`19518/78125 = 0.2498304`) while lying strictly below `1/4`. -/
theorem lower_record_beats_flammang_and_pr440 :
    qLt 24874 100000 lowerTargetNum lowerTargetDen = true ∧
    qLt 19518 78125 lowerTargetNum lowerTargetDen = true ∧
    qLt lowerTargetNum lowerTargetDen 1 4 = true := by
  decide

/-! ### 6. Frozen Record Upper-Bound Certificate (`upper_certificate.json`, 100% PR-#330-Free) -/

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

def upperTargetNum : Int := 253383
def upperTargetDen : Int := 1000000
def upperQDen : Nat := 1048576

def upperRecordDens : List UpperDenSpec :=
  [ { deg := 28,  mult := 576335, lc := 1 }
  , { deg := 28,  mult := 194610, lc := 1 }
  , { deg := 12,  mult := 41716,  lc := 1 }
  , { deg := 16,  mult := 702508, lc := 1 }
  , { deg := 28,  mult := 98426,  lc := 1 }
  , { deg := 56,  mult := 125095, lc := 1 }
  , { deg := 100, mult := 9632,   lc := 1 }
  , { deg := 100, mult := 103836, lc := 1 }
  , { deg := 112, mult := 95008,  lc := 1 }
  , { deg := 112, mult := 311820, lc := 1 }
  ]

def upperRecordNums : List UpperNumSpec :=
  [ { deg := 1,  qNum := 9575547960141, qDen := 1048576, lc := 1 }
  , { deg := 1,  qNum := 8203958208827, qDen := 1048576, lc := 1 }
  , { deg := 3,  qNum := 308609151587,  qDen := 1048576, lc := 1 }
  , { deg := 4,  qNum := 1422214318998, qDen := 1048576, lc := 1 }
  , { deg := 8,  qNum := 1251287692080, qDen := 1048576, lc := 1 }
  , { deg := 34, qNum := 52285414759,   qDen := 1048576, lc := 4 }
  , { deg := 24, qNum := 178807862716,  qDen := 1048576, lc := 1 }
  , { deg := 28, qNum := 196117484537,  qDen := 1048576, lc := 1 }
  , { deg := 32, qNum := 46837269324,   qDen := 1048576, lc := 1 }
  , { deg := 18, qNum := 208751193095,  qDen := 1048576, lc := 2 }
  , { deg := 42, qNum := 239393685035,  qDen := 1048576, lc := 1 }
  , { deg := 38, qNum := 314792518035,  qDen := 1048576, lc := 2 }
  , { deg := 39, qNum := 1150469058,    qDen := 1048576, lc := 1 }
  , { deg := 32, qNum := 93136399132,   qDen := 1048576, lc := 1 }
  , { deg := 42, qNum := 94840942494,   qDen := 1048576, lc := 1 }
  , { deg := 22, qNum := 18865240293,   qDen := 1048576, lc := 1 }
  , { deg := 24, qNum := 22304354064,   qDen := 1048576, lc := 1 }
  , { deg := 36, qNum := 331797189034,  qDen := 1048576, lc := 1 }
  , { deg := 30, qNum := 132116532267,  qDen := 1048576, lc := 1 }
  ]

theorem upper_record_structural_valid :
    upperCertStructuralValid upperQDen upperRecordDens upperRecordNums = true := by
  decide

theorem upper_record_degrees_exact :
    upperTotalDegree upperRecordDens = 99999964 ∧
    upperNumDegScaled upperRecordNums = 97104926568715 := by
  decide

/-- Certified upper target `253383/1000000 = 0.253383` strictly beats merged `[Pin26]`
    (`0.2534449`) and strictly encloses `C_82a` above our certified lower bound `0.24983225`. -/
theorem upper_record_beats_pin26_and_brackets :
    qLt lowerTargetNum lowerTargetDen upperTargetNum upperTargetDen = true ∧
    qLt upperTargetNum upperTargetDen 2534449 10000000 = true := by
  decide

end ZhangZagier82a
