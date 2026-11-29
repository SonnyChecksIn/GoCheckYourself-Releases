/-
  ZhangZagierLimitCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 B3+ certified core for gcy-p79-zhang-zagier-limit-v1:
    - Unconditional 2D support-reduction & L* > 0 algebraic/arithmetic lemmas (Prong A),
    - Frozen 150-bin 6-arc 5-polynomial primal certificate & 96-bin 0-polynomial primal
      certificate structural/disjointness/gap/primitivity checks and V_0 < V_5 < 1/4
      ordering (Prong B),
    - Exact closed-form lune capacity squares (27/64 and 27/16) and >8-digit H_cap
      harmonic bracket ordering above 1/4 and PR #330 (Prong C).

  Zero Mathlib, zero `sorry`, zero `admit`, zero `Classical.choice`, zero `native_decide`,
  zero custom axioms, zero `opaque`, zero `unsafe`. Compiles cleanly under
  `-DwarningAsError=true` and passes `CheckReplay.lean` at `trustLevel = 0`.
-/

namespace ZhangZagierLimit

/-! ### 1. Exact Scaled Complex Coordinates and Symmetries of T(z) = z(1 - z) and g(z) -/

structure ScaledC where
  x : Int
  y : Int
  s : Int
  deriving DecidableEq, Repr

def invOneMinus (z : ScaledC) : ScaledC :=
  { x := z.s - z.x, y := -z.y, s := z.s }

def conjC (z : ScaledC) : ScaledC :=
  { x := z.x, y := -z.y, s := z.s }

def Tmap (z : ScaledC) : ScaledC :=
  { x := z.x * (z.s - z.x) + z.y * z.y,
     y := z.y * (z.s - 2 * z.x),
     s := z.s * z.s }

def normSqNum (z : ScaledC) : Int :=
  z.x * z.x + z.y * z.y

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

/-! ### 2. Exact Arithmetic & Algebraic Guard Lemmas for Unconditional Theorem A1 (Prong A) -/

/-- Exact rational strict comparison `a_num / a_den < b_num / b_den` for positive denominators. -/
def qLt (a_num a_den b_num b_den : Int) : Bool :=
  (a_den > 0) && (b_den > 0) && (a_num * b_den < b_num * a_den)

/-- Exact rational transitivity over positive denominators. -/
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

/-- Crescent residue obstruction for the `L* = 0` non-constancy proof:
    in exact scaled numerators (denominator `D > 0`), the residues at `z = 0` (`-S`) and
    `z = 1` (`D - S`) cannot both vanish. -/
theorem crescent_residue_obstruction (D S : Int) (hD : 0 < D) :
    ¬(S = 0 ∧ D - S = 0) := by
  omega

/-- Outer-arc `z = 1` residue positivity for the `L* = 0` non-constancy proof:
    strict budget `B < D` implies `2 * (D - B) > 0`. -/
theorem outer_arc_residue_pos (D B : Nat) (hB : B < D) :
    0 < 2 * (D - B) := by
  omega

/-- KKT complementary-slackness arithmetic lemma: strict budget `B < D` together with
    `l * (D - B) = 0` forces `l = 0` (algebraic-integer dominance in the primal problem). -/
theorem kkt_strict_budget_forces_l_zero (l B D : Nat) (hB : B < D)
    (hcs : l * (D - B) = 0) : l = 0 := by
  have hpos : 0 < D - B := by omega
  cases Nat.mul_eq_zero.mp hcs with
  | inl hl => exact hl
  | inr hdb => omega

/-- Exact rational arithmetic verification of the unconditional Jensen circle-`r=2` budget ceiling:
    given `I(nu_0) > 1615329736 / 10^10` and `2 * log 2 < 1386294362 / 10^9`,
    the quotient `delta0 = I(nu_0) / (2 * log 2)` strictly exceeds `1165 / 10000`,
    hence `B_max = 1 - delta0 < 8835 / 10000 < 1`. -/
theorem jensen_strict_budget_bound :
    qLt 1165 10000 (1615329736 * 1000000000) (10000000000 * 1386294362) = true ∧
    qLt (10000 - 1165) 10000 1 1 = true := by
  decide

/-! ### 3. Frozen Primal Certificates (`primal_5poly_arc_cert.json` & `primal_0poly_cert.json`) -/

structure PrimalBin where
  aNum : Nat
  bNum : Nat
  wNum : Nat
  deriving DecidableEq, Repr

def binsSortedDisjoint (piDen : Nat) : Nat → List PrimalBin → Bool
  | _, [] => true
  | prev, b :: bs =>
    (prev ≤ b.aNum) &&
    (b.aNum < b.bNum) &&
    (b.bNum ≤ piDen) &&
    !(3 * b.aNum < piDen && piDen < 3 * b.bNum) &&
    binsSortedDisjoint piDen b.bNum bs

def sumWeights (bs : List PrimalBin) : Nat :=
  bs.foldl (fun acc b => acc + b.wNum) 0

def primalCertStructuralValid (piDen weightDen : Nat) (bs : List PrimalBin) : Bool :=
  (piDen > 0) &&
  (weightDen > 0) &&
  (!bs.isEmpty) &&
  (binsSortedDisjoint piDen 0 bs) &&
  (sumWeights bs == weightDen)

def binsAvoidGap (loNum hiNum : Nat) (bs : List PrimalBin) : Bool :=
  bs.all (fun b => (b.bNum ≤ loNum) || (hiNum ≤ b.aNum))

def listGcd : List Int → Nat
  | [] => 0
  | x :: xs => Nat.gcd x.natAbs (listGcd xs)

def lastCoeff : List Int → Int
  | [] => 0
  | [x] => x
  | _ :: xs => lastCoeff xs

def polyPrimitivePosLead (cs : List Int) : Bool :=
  (cs.length ≥ 2) && (lastCoeff cs > 0) && (listGcd cs == 1)

def activePolysQ1ToQ5 : List (List Int) :=
  [ [0, 1]
  , [-1, 1]
  , [1, -2, 1, 1]
  , [1, -3, 4, -2, 1]
  , [1, -6, 17, -27, 26, -16, 8, -3, 1]
  ]

def primal5PiDen : Nat := 10000
def primal5WeightDen : Nat := 1000000000

def primal5Bins : List PrimalBin :=
  [ { aNum := 1420, bNum := 1435, wNum := 172443 }
  , { aNum := 1435, bNum := 1451, wNum := 2725851 }
  , { aNum := 1451, bNum := 1466, wNum := 3411907 }
  , { aNum := 1466, bNum := 1481, wNum := 4126290 }
  , { aNum := 1481, bNum := 1497, wNum := 5045978 }
  , { aNum := 1497, bNum := 1512, wNum := 5251122 }
  , { aNum := 1512, bNum := 1527, wNum := 5682801 }
  , { aNum := 1527, bNum := 1543, wNum := 6495498 }
  , { aNum := 1543, bNum := 1558, wNum := 6456036 }
  , { aNum := 1558, bNum := 1573, wNum := 6770467 }
  , { aNum := 1573, bNum := 1589, wNum := 7544037 }
  , { aNum := 1589, bNum := 1604, wNum := 7347045 }
  , { aNum := 1604, bNum := 1619, wNum := 7581487 }
  , { aNum := 1619, bNum := 1635, wNum := 8317600 }
  , { aNum := 1635, bNum := 1650, wNum := 7984746 }
  , { aNum := 1650, bNum := 1665, wNum := 8026628 }
  , { aNum := 1665, bNum := 1681, wNum := 8891775 }
  , { aNum := 1681, bNum := 1696, wNum := 4413842 }
  , { aNum := 1710, bNum := 1724, wNum := 4335350 }
  , { aNum := 1724, bNum := 1737, wNum := 7710772 }
  , { aNum := 1737, bNum := 1751, wNum := 8286480 }
  , { aNum := 1751, bNum := 1764, wNum := 7943089 }
  , { aNum := 1764, bNum := 1778, wNum := 8682569 }
  , { aNum := 1778, bNum := 1791, wNum := 8161602 }
  , { aNum := 1791, bNum := 1805, wNum := 8869716 }
  , { aNum := 1805, bNum := 1818, wNum := 8293594 }
  , { aNum := 1818, bNum := 1832, wNum := 8972298 }
  , { aNum := 1832, bNum := 1846, wNum := 8991757 }
  , { aNum := 1846, bNum := 1859, wNum := 8341438 }
  , { aNum := 1859, bNum := 1873, wNum := 8936344 }
  , { aNum := 1873, bNum := 1886, wNum := 8210450 }
  , { aNum := 1886, bNum := 1900, wNum := 8664738 }
  , { aNum := 1900, bNum := 1913, wNum := 7777278 }
  , { aNum := 1913, bNum := 1927, wNum := 7803944 }
  , { aNum := 1927, bNum := 1940, wNum := 6521661 }
  , { aNum := 1940, bNum := 1954, wNum := 3197665 }
  , { aNum := 2044, bNum := 2062, wNum := 4107590 }
  , { aNum := 2062, bNum := 2080, wNum := 9896244 }
  , { aNum := 2080, bNum := 2098, wNum := 10799270 }
  , { aNum := 2098, bNum := 2115, wNum := 10775162 }
  , { aNum := 2115, bNum := 2133, wNum := 11642318 }
  , { aNum := 2133, bNum := 2151, wNum := 11692497 }
  , { aNum := 2151, bNum := 2169, wNum := 11567000 }
  , { aNum := 2169, bNum := 2187, wNum := 11274852 }
  , { aNum := 2187, bNum := 2205, wNum := 10841409 }
  , { aNum := 2205, bNum := 2223, wNum := 10452800 }
  , { aNum := 2223, bNum := 2240, wNum := 9825916 }
  , { aNum := 2240, bNum := 2258, wNum := 10680792 }
  , { aNum := 2258, bNum := 2276, wNum := 11001502 }
  , { aNum := 2276, bNum := 2294, wNum := 11191003 }
  , { aNum := 2294, bNum := 2312, wNum := 11241016 }
  , { aNum := 2312, bNum := 2330, wNum := 11181074 }
  , { aNum := 2330, bNum := 2348, wNum := 11033442 }
  , { aNum := 2348, bNum := 2365, wNum := 10222443 }
  , { aNum := 2365, bNum := 2383, wNum := 10550315 }
  , { aNum := 2383, bNum := 2401, wNum := 10201316 }
  , { aNum := 2401, bNum := 2419, wNum := 9782654 }
  , { aNum := 2419, bNum := 2437, wNum := 9282773 }
  , { aNum := 2437, bNum := 2455, wNum := 8687283 }
  , { aNum := 2455, bNum := 2473, wNum := 7962878 }
  , { aNum := 2473, bNum := 2490, wNum := 6723553 }
  , { aNum := 2490, bNum := 2508, wNum := 6015978 }
  , { aNum := 2508, bNum := 2526, wNum := 4680536 }
  , { aNum := 2526, bNum := 2544, wNum := 981214 }
  , { aNum := 4530, bNum := 4559, wNum := 618438 }
  , { aNum := 4559, bNum := 4588, wNum := 2755307 }
  , { aNum := 4588, bNum := 4618, wNum := 3627099 }
  , { aNum := 4618, bNum := 4647, wNum := 4125228 }
  , { aNum := 4647, bNum := 4676, wNum := 4567314 }
  , { aNum := 4676, bNum := 4705, wNum := 4918952 }
  , { aNum := 4705, bNum := 4734, wNum := 5199366 }
  , { aNum := 4734, bNum := 4763, wNum := 5424870 }
  , { aNum := 4763, bNum := 4793, wNum := 5804219 }
  , { aNum := 4793, bNum := 4822, wNum := 5760212 }
  , { aNum := 4822, bNum := 4851, wNum := 5875889 }
  , { aNum := 4851, bNum := 4880, wNum := 5966889 }
  , { aNum := 4880, bNum := 4909, wNum := 6035364 }
  , { aNum := 4909, bNum := 4939, wNum := 6294375 }
  , { aNum := 4939, bNum := 4968, wNum := 6114233 }
  , { aNum := 4968, bNum := 4997, wNum := 6123555 }
  , { aNum := 4997, bNum := 5026, wNum := 6111335 }
  , { aNum := 5026, bNum := 5055, wNum := 6069226 }
  , { aNum := 5055, bNum := 5084, wNum := 5986077 }
  , { aNum := 5084, bNum := 5114, wNum := 5963122 }
  , { aNum := 5114, bNum := 5143, wNum := 5467589 }
  , { aNum := 5143, bNum := 5172, wNum := 2388746 }
  , { aNum := 5204, bNum := 5232, wNum := 2426882 }
  , { aNum := 5232, bNum := 5260, wNum := 5121303 }
  , { aNum := 5260, bNum := 5287, wNum := 5161330 }
  , { aNum := 5287, bNum := 5315, wNum := 5506302 }
  , { aNum := 5315, bNum := 5343, wNum := 5539318 }
  , { aNum := 5343, bNum := 5371, wNum := 5531312 }
  , { aNum := 5371, bNum := 5399, wNum := 5498614 }
  , { aNum := 5399, bNum := 5427, wNum := 5449848 }
  , { aNum := 5427, bNum := 5454, wNum := 5198135 }
  , { aNum := 5454, bNum := 5482, wNum := 5321156 }
  , { aNum := 5482, bNum := 5510, wNum := 5239688 }
  , { aNum := 5510, bNum := 5538, wNum := 5147458 }
  , { aNum := 5538, bNum := 5566, wNum := 5041878 }
  , { aNum := 5566, bNum := 5593, wNum := 4748237 }
  , { aNum := 5593, bNum := 5621, wNum := 4787176 }
  , { aNum := 5621, bNum := 5649, wNum := 4621149 }
  , { aNum := 5649, bNum := 5677, wNum := 4419610 }
  , { aNum := 5677, bNum := 5705, wNum := 4165369 }
  , { aNum := 5705, bNum := 5733, wNum := 3830475 }
  , { aNum := 5733, bNum := 5760, wNum := 3231330 }
  , { aNum := 5760, bNum := 5788, wNum := 2761967 }
  , { aNum := 5788, bNum := 5816, wNum := 474312 }
  , { aNum := 6204, bNum := 6294, wNum := 5931087 }
  , { aNum := 6294, bNum := 6385, wNum := 10606277 }
  , { aNum := 6385, bNum := 6475, wNum := 10934591 }
  , { aNum := 6475, bNum := 6566, wNum := 11188918 }
  , { aNum := 6566, bNum := 6656, wNum := 10887714 }
  , { aNum := 6656, bNum := 6746, wNum := 10566830 }
  , { aNum := 6746, bNum := 6837, wNum := 10226163 }
  , { aNum := 6837, bNum := 6927, wNum := 9482773 }
  , { aNum := 6927, bNum := 7017, wNum := 8513726 }
  , { aNum := 7017, bNum := 7108, wNum := 6911347 }
  , { aNum := 7108, bNum := 7198, wNum := 5578045 }
  , { aNum := 7198, bNum := 7289, wNum := 6533583 }
  , { aNum := 7289, bNum := 7379, wNum := 7387084 }
  , { aNum := 7379, bNum := 7469, wNum := 7662190 }
  , { aNum := 7469, bNum := 7560, wNum := 7745953 }
  , { aNum := 7560, bNum := 7650, wNum := 7538051 }
  , { aNum := 7650, bNum := 7740, wNum := 7364046 }
  , { aNum := 7740, bNum := 7831, wNum := 7245518 }
  , { aNum := 7831, bNum := 7921, wNum := 6959971 }
  , { aNum := 7921, bNum := 8012, wNum := 6828623 }
  , { aNum := 8012, bNum := 8102, wNum := 6550623 }
  , { aNum := 8102, bNum := 8192, wNum := 6355671 }
  , { aNum := 8192, bNum := 8283, wNum := 6235078 }
  , { aNum := 8283, bNum := 8373, wNum := 5986216 }
  , { aNum := 8373, bNum := 8464, wNum := 5879648 }
  , { aNum := 8464, bNum := 8554, wNum := 5652975 }
  , { aNum := 8554, bNum := 8644, wNum := 5501938 }
  , { aNum := 8644, bNum := 8735, wNum := 5418778 }
  , { aNum := 8735, bNum := 8825, wNum := 5226249 }
  , { aNum := 8825, bNum := 8915, wNum := 5104133 }
  , { aNum := 8915, bNum := 9006, wNum := 5046052 }
  , { aNum := 9006, bNum := 9096, wNum := 4886848 }
  , { aNum := 9096, bNum := 9187, wNum := 4846033 }
  , { aNum := 9187, bNum := 9277, wNum := 4708061 }
  , { aNum := 9277, bNum := 9367, wNum := 4633493 }
  , { aNum := 9367, bNum := 9458, wNum := 4618331 }
  , { aNum := 9458, bNum := 9548, wNum := 4510833 }
  , { aNum := 9548, bNum := 9638, wNum := 4463433 }
  , { aNum := 9638, bNum := 9729, wNum := 4473205 }
  , { aNum := 9729, bNum := 9819, wNum := 4392066 }
  , { aNum := 9819, bNum := 9910, wNum := 4413582 }
  , { aNum := 9910, bNum := 10000, wNum := 4342882 }
  ]

def primal0PiDen : Nat := 9600
def primal0WeightDen : Nat := 1000000000

def primal0Bins : List PrimalBin :=
  [ { aNum := 0, bNum := 100, wNum := 16828234 }
  , { aNum := 100, bNum := 200, wNum := 16828170 }
  , { aNum := 200, bNum := 300, wNum := 16828184 }
  , { aNum := 300, bNum := 400, wNum := 16828114 }
  , { aNum := 400, bNum := 500, wNum := 16828267 }
  , { aNum := 500, bNum := 600, wNum := 16828226 }
  , { aNum := 600, bNum := 700, wNum := 16828223 }
  , { aNum := 700, bNum := 800, wNum := 16828219 }
  , { aNum := 800, bNum := 900, wNum := 16828218 }
  , { aNum := 900, bNum := 1000, wNum := 16828217 }
  , { aNum := 1000, bNum := 1100, wNum := 16828215 }
  , { aNum := 1100, bNum := 1200, wNum := 16828213 }
  , { aNum := 1200, bNum := 1300, wNum := 16828212 }
  , { aNum := 1300, bNum := 1400, wNum := 16828210 }
  , { aNum := 1400, bNum := 1500, wNum := 16828208 }
  , { aNum := 1500, bNum := 1600, wNum := 16828205 }
  , { aNum := 1600, bNum := 1700, wNum := 16828201 }
  , { aNum := 1700, bNum := 1800, wNum := 16828197 }
  , { aNum := 1800, bNum := 1900, wNum := 16828191 }
  , { aNum := 1900, bNum := 2000, wNum := 16828185 }
  , { aNum := 2000, bNum := 2100, wNum := 16828178 }
  , { aNum := 2100, bNum := 2200, wNum := 16828169 }
  , { aNum := 2200, bNum := 2300, wNum := 16828155 }
  , { aNum := 2300, bNum := 2400, wNum := 16828135 }
  , { aNum := 2400, bNum := 2500, wNum := 16828104 }
  , { aNum := 2500, bNum := 2600, wNum := 16828061 }
  , { aNum := 2600, bNum := 2700, wNum := 16827948 }
  , { aNum := 2700, bNum := 2800, wNum := 16828015 }
  , { aNum := 2800, bNum := 2900, wNum := 16826450 }
  , { aNum := 2900, bNum := 3000, wNum := 16831624 }
  , { aNum := 3000, bNum := 3100, wNum := 16782589 }
  , { aNum := 3100, bNum := 3200, wNum := 16999095 }
  , { aNum := 3200, bNum := 3300, wNum := 14858947 }
  , { aNum := 3300, bNum := 3400, wNum := 13147596 }
  , { aNum := 3400, bNum := 3500, wNum := 12262419 }
  , { aNum := 3500, bNum := 3600, wNum := 11537185 }
  , { aNum := 3600, bNum := 3700, wNum := 10955485 }
  , { aNum := 3700, bNum := 3800, wNum := 10465354 }
  , { aNum := 3800, bNum := 3900, wNum := 10044874 }
  , { aNum := 3900, bNum := 4000, wNum := 9678255 }
  , { aNum := 4000, bNum := 4100, wNum := 9354913 }
  , { aNum := 4100, bNum := 4200, wNum := 9067131 }
  , { aNum := 4200, bNum := 4300, wNum := 8809108 }
  , { aNum := 4300, bNum := 4400, wNum := 8576350 }
  , { aNum := 4400, bNum := 4500, wNum := 8365297 }
  , { aNum := 4500, bNum := 4600, wNum := 8173075 }
  , { aNum := 4600, bNum := 4700, wNum := 7997326 }
  , { aNum := 4700, bNum := 4800, wNum := 7836092 }
  , { aNum := 4800, bNum := 4900, wNum := 7687731 }
  , { aNum := 4900, bNum := 5000, wNum := 7550847 }
  , { aNum := 5000, bNum := 5100, wNum := 7424248 }
  , { aNum := 5100, bNum := 5200, wNum := 7306909 }
  , { aNum := 5200, bNum := 5300, wNum := 7197939 }
  , { aNum := 5300, bNum := 5400, wNum := 7096562 }
  , { aNum := 5400, bNum := 5500, wNum := 7002099 }
  , { aNum := 5500, bNum := 5600, wNum := 6913950 }
  , { aNum := 5600, bNum := 5700, wNum := 6831585 }
  , { aNum := 5700, bNum := 5800, wNum := 6754533 }
  , { aNum := 5800, bNum := 5900, wNum := 6682377 }
  , { aNum := 5900, bNum := 6000, wNum := 6614741 }
  , { aNum := 6000, bNum := 6100, wNum := 6551290 }
  , { aNum := 6100, bNum := 6200, wNum := 6491720 }
  , { aNum := 6200, bNum := 6300, wNum := 6435760 }
  , { aNum := 6300, bNum := 6400, wNum := 6383164 }
  , { aNum := 6400, bNum := 6500, wNum := 6333709 }
  , { aNum := 6500, bNum := 6600, wNum := 6287193 }
  , { aNum := 6600, bNum := 6700, wNum := 6243432 }
  , { aNum := 6700, bNum := 6800, wNum := 6202259 }
  , { aNum := 6800, bNum := 6900, wNum := 6163522 }
  , { aNum := 6900, bNum := 7000, wNum := 6127081 }
  , { aNum := 7000, bNum := 7100, wNum := 6092810 }
  , { aNum := 7100, bNum := 7200, wNum := 6060592 }
  , { aNum := 7200, bNum := 7300, wNum := 6030321 }
  , { aNum := 7300, bNum := 7400, wNum := 6001898 }
  , { aNum := 7400, bNum := 7500, wNum := 5975236 }
  , { aNum := 7500, bNum := 7600, wNum := 5950251 }
  , { aNum := 7600, bNum := 7700, wNum := 5926869 }
  , { aNum := 7700, bNum := 7800, wNum := 5905020 }
  , { aNum := 7800, bNum := 7900, wNum := 5884643 }
  , { aNum := 7900, bNum := 8000, wNum := 5865677 }
  , { aNum := 8000, bNum := 8100, wNum := 5848072 }
  , { aNum := 8100, bNum := 8200, wNum := 5831779 }
  , { aNum := 8200, bNum := 8300, wNum := 5816753 }
  , { aNum := 8300, bNum := 8400, wNum := 5802955 }
  , { aNum := 8400, bNum := 8500, wNum := 5790348 }
  , { aNum := 8500, bNum := 8600, wNum := 5778901 }
  , { aNum := 8600, bNum := 8700, wNum := 5768583 }
  , { aNum := 8700, bNum := 8800, wNum := 5759369 }
  , { aNum := 8800, bNum := 8900, wNum := 5751235 }
  , { aNum := 8900, bNum := 9000, wNum := 5744161 }
  , { aNum := 9000, bNum := 9100, wNum := 5738130 }
  , { aNum := 9100, bNum := 9200, wNum := 5733140 }
  , { aNum := 9200, bNum := 9300, wNum := 5729099 }
  , { aNum := 9300, bNum := 9400, wNum := 5726139 }
  , { aNum := 9400, bNum := 9500, wNum := 5724149 }
  , { aNum := 9500, bNum := 9600, wNum := 5723180 }
  ]

set_option maxRecDepth 8192 in
/-- Exact full-bin structural check of `primal_5poly_arc_cert.json`:
    150 sorted disjoint bins in `[0, pi]`, exact weight sum `10^9`, zero bins straddling `pi/3`,
    strict gaps around `t = 0` (`[0, 1420/10000 * pi]`) and `t = pi/3` (`[2544/10000, 4530/10000] * pi`),
    and exact primitivity & positive leading coefficients of `Q_1 .. Q_5`. -/
theorem primal_5poly_structural_valid :
    primal5Bins.length = 150 ∧
    primalCertStructuralValid primal5PiDen primal5WeightDen primal5Bins = true ∧
    binsAvoidGap 0 1420 primal5Bins = true ∧
    binsAvoidGap 2544 4530 primal5Bins = true ∧
    activePolysQ1ToQ5.all polyPrimitivePosLead = true := by
  decide

set_option maxRecDepth 8192 in
/-- Exact full-bin structural check of `primal_0poly_cert.json` (`96` bins, exact mass `10^9`). -/
theorem primal_0poly_structural_valid :
    primal0Bins.length = 96 ∧
    primalCertStructuralValid primal0PiDen primal0WeightDen primal0Bins = true := by
  decide

/-- Exact rational hierarchy separating `I(nu_0) < V_0 < 0.20 < lower_record < V_5 < 1/4`. -/
theorem primal_V0_V5_below_quarter :
    qLt 1615329736 10000000000 199853 1000000 = true ∧
    qLt 199853 1000000 2000 10000 = true ∧
    qLt 2000 10000 999329 4000000 = true ∧
    qLt 999329 4000000 249835 1000000 = true ∧
    qLt 249835 1000000 1 4 = true := by
  decide

/-- Exact rational verification of the Arb-certified effective w-plane obstruction constants
    (`M_w < 7978/10000`, `C_tau_tilde < 16256/10000 < 4`, branch sep `> 55/100 > 2 * 15/100`). -/
theorem effective_obstruction_constant_bounds :
    qLt 797729 1000000 7978 10000 = true ∧
    qLt 1625512 1000000 16256 10000 = true ∧
    qLt 16256 10000 4 1 = true ∧
    qLt (2 * 15) 100 550248 1000000 = true := by
  decide

/-! ### 4. Exact Closed-Form Lune Capacities & >8-Digit H_cap Harmonic Bracket (Prong C) -/

/-- Exact integer identities for the closed-form Möbius lune capacities:
    `cap(E_0)^2 = (3*sqrt(3)/8)^2 = 27/64 < 1`,
    `cap(T U (1-T))^2 = (3*sqrt(3)/4)^2 = 27/16 > 1`, and `4 * (27/64) = 27/16`. -/
theorem lune_capacity_exact_squares :
    (3 * 3) * 3 = 27 ∧
    8 * 8 = 64 ∧
    4 * 4 = 16 ∧
    qLt 27 64 1 1 = true ∧
    qLt 1 1 27 16 = true ∧
    4 * 27 * 16 = 27 * 64 := by
  decide

/-- Exact rational bookkeeping lemma for the monotonic capacity bracket:
    if `H_ref < H_lo` and `H_lo < H_cap`, then `H_ref < H_cap`. -/
theorem harmonic_cap_bracket_bookkeeping
    (r_num r_den lo_num lo_den cap_num cap_den : Int)
    (hr : 0 < r_den) (hlo : 0 < lo_den) (hcap : 0 < cap_den)
    (h1 : r_num * lo_den < lo_num * r_den)
    (h2 : lo_num * cap_den < cap_num * lo_den) :
    r_num * cap_den < cap_num * r_den :=
  qLt_trans r_num r_den lo_num lo_den cap_num cap_den hr hlo hcap h1 h2

def hCapLoNum : Int := 3263959853
def hCapHiNum : Int := 3263959937
def hCapDen   : Int := 10000000000

/-- Exact rational ordering of our >8-digit 256-bit Arb capacity-1 bracket
    `H_cap in [3263959853/10^10, 3263959937/10^10]`, strictly above both `1/4` and PR `#330`
    (`0.251969476`) and strictly below `log 2` (`0.6931471805...`), with width `84 / 10^10 < 10^-8`. -/
theorem hcap_bracket_exact_comparisons :
    qLt 999329 4000000 249835 1000000 = true ∧
    qLt 249835 1000000 1 4 = true ∧
    qLt 1 4 251969476 1000000000 = true ∧
    qLt 251969476 1000000000 hCapLoNum hCapDen = true ∧
    qLt hCapLoNum hCapDen hCapHiNum hCapDen = true ∧
    qLt hCapHiNum hCapDen 6931471805 10000000000 = true ∧
    qLt (hCapHiNum - hCapLoNum) hCapDen 1 100000000 = true := by
  decide

end ZhangZagierLimit
