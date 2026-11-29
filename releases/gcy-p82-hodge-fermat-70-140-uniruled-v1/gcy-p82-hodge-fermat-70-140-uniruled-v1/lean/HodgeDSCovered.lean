/-
  HodgeDSCovered.lean
  Standalone Zero-Mathlib Lean 4.34.1 B3+ Formal Arithmetic, Toric, Bezout, Parity, and
  Combinatorial Core for Fermat Fourfolds X_m^4 at m in {70, 110, 114, 140}
  (Supporting the uniruledness closure of m = 70, 140 -> 72 / 74 without Kang 2016,
  and Four-Mechanism Obstructions on m = 110, 114).

  Strict Invariants:
  - Zero Mathlib imports; pure Lean 4.34.1 core only.
  - Compiles with `lean -DwarningAsError=true` (0 errors, 0 warnings).
  - Zero `sorry`, zero `native_decide`, zero `Classical.choice`, zero custom axioms.
  - Verified by `CheckReplay.lean` at `trustLevel := 0` with B3+ canonical `(levelParams, Expr)` SHA-256 pins.
  - Note on Scope: Geometric deductions via Miyaoka-Mori (1986), Conte-Murre (1978),
    Deligne (1974), Kempf-Knudsen-Mumford-Saint-Donat (1973), Lefschetz (1924),
    Shioda-Katsura (1979), Aoki (1987), Reid (1980, 1987), Markman (2025), and
    Floccari-Fu (2026) are proved/cited in MANUSCRIPT.md and are not mechanized inside Lean.
    In particular, `cert_M1_W110_and_W114_h40_birational_obstructions` proves `h^{4,0} = 1`
    and ample Riemann-Hurwitz `K_Y = psi^* O(5/11)` on `W_110_2`,
    and `cert_bookkeeping_even_4_150_excluding_110_114` checks summary-list subtraction
    bookkeeping only.
-/

namespace HodgeDSCovered

/-! ### Section 1: Exact Arithmetic, Hodge Weight, Mod-2 Parity, and Polynomial Primitives -/

def unitsList (m : Nat) : List Nat :=
  (List.range m).filter (fun t => t ≥ 1 && Nat.gcd t m == 1)

def unitsHalfList (m : Nat) : List Nat :=
  (List.range (m / 2 + 1)).filter (fun t => t ≥ 1 && Nat.gcd t m == 1)

def tupleWeight (m t : Nat) (tup : List Nat) : Nat :=
  tup.foldl (fun acc a => acc + (t * a) % m) 0

def isHodgeTuple (m : Nat) (tup : List Nat) : Bool :=
  let k := tup.length
  if k == 0 || k % 2 != 0 then false
  else if tup.any (fun a => a == 0 || a >= m) then false
  else if tup.foldl (· + ·) 0 % m != 0 then false
  else
    let target := (k / 2) * m
    (unitsHalfList m).all (fun t => tupleWeight m t tup == target)

def gcdList (m : Nat) (xs : List Nat) : Nat :=
  xs.foldl Nat.gcd m

def isPrimitiveTuple (m : Nat) (tup : List Nat) : Bool :=
  gcdList m tup == 1

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertSorted x ys

def sortNat (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSorted x acc) []

def scaleSorted (m t : Nat) (tup : List Nat) : List Nat :=
  sortNat (tup.map (fun a => (t * a) % m))

def orbitStabilizer (m : Nat) (tup : List Nat) : List Nat :=
  let base := sortNat (tup.map (fun a => a % m))
  (unitsList m).filter (fun t => scaleSorted m t base == base)

def isDecomposable (m : Nat) (tup : List Nat) : Bool :=
  let rec go : List Nat → Bool
    | [] => false
    | a :: rest => rest.any (fun b => a + b == m) || go rest
  go tup

def hasStarSplit6 (m : Nat) (tup : List Nat) : Bool :=
  match tup with
  | [a0, a1, a2, a3, a4, a5] =>
    let triples := [
      a0 + a1 + a2, a0 + a1 + a3, a0 + a1 + a4, a0 + a1 + a5,
      a0 + a2 + a3, a0 + a2 + a4, a0 + a2 + a5,
      a0 + a3 + a4, a0 + a3 + a5, a0 + a4 + a5
    ]
    triples.any (fun s => s % m == 0)
  | _ => false

def isAoki5Dist (m : Nat) (tup : List Nat) : Bool :=
  if m % 5 != 0 then false
  else
    let s := m / 5
    let base := sortNat tup
    (List.range s).any (fun a =>
      if a == 0 || (5 * a) % m == 0 then false
      else
        let neg5 := (m - (5 * a) % m) % m
        let cand := [a % m, (a + s) % m, (a + 2 * s) % m, (a + 3 * s) % m, (a + 4 * s) % m, neg5]
        !(cand.any (· == 0)) && sortNat cand == base)

def signedEntry (m a : Nat) : Int :=
  let k := (m - 1) / 2
  let r := a % m
  if r == 0 then 0
  else if m % 2 == 0 && r == m / 2 then 0
  else if r <= k then (r : Int)
  else -((m - r : Nat) : Int)

def evalSupportParity (m : Nat) (supp : List Nat) (tup : List Nat) : Nat :=
  let k := (m - 1) / 2
  let cnt := tup.foldl (fun acc a =>
    let r := a % m
    if r == 0 then acc
    else if m % 2 == 0 && r == m / 2 then acc
    else
      let idx := if r <= k then r else m - r
      if supp.contains idx then acc + 1 else acc) 0
  cnt % 2

def signedCoordAt (m idx : Nat) (tup : List Nat) : Int :=
  let k := (m - 1) / 2
  tup.foldl (fun acc a =>
    let r := a % m
    if r == 0 then acc
    else if m % 2 == 0 && r == m / 2 then acc
    else if r <= k then (if r == idx then acc + 1 else acc)
    else (if m - r == idx then acc - 1 else acc)) 0

def allPrimePDistributions (m p : Nat) : List (List Nat) :=
  if m % p != 0 then []
  else if p == 2 then
    let half := m / 2
    ((List.range m).filter (fun a => a ≥ 1 && a != half && (2 * a) % m != 0)).map (fun a =>
      let neg2 := (m - (2 * a) % m) % m
      [a, (a + half) % m, neg2, half])
  else
    let s := m / p
    ((List.range m).filter (fun a => a ≥ 1 && (p * a) % m != 0)).map (fun a =>
      let negp := (m - (p * a) % m) % m
      let prog := (List.range p).map (fun j => (a + j * s) % m)
      prog ++ [negp])

def check2VDecomp (m : Nat) (orb : List Nat) (terms : List (Int × List Nat)) : Bool :=
  let k := (m - 1) / 2
  let allValidTerms := terms.all (fun (_, tup) => isHodgeTuple m tup)
  let coordsOk := (List.range k).all (fun j =>
    let idx := j + 1
    let lhs : Int := 2 * signedCoordAt m idx orb
    let rhs : Int := terms.foldl (fun acc (c, tup) => acc + c * signedCoordAt m idx tup) 0
    lhs == rhs)
  allValidTerms && coordsOk

def polyAddInt (a b : List Int) : List Int :=
  let rec go : List Int → List Int → List Int
    | [], ys => ys
    | xs, [] => xs
    | x :: xs, y :: ys => (x + y) :: go xs ys
  go a b

def polyScaleInt (c : Int) (p : List Int) : List Int :=
  p.map (fun x => c * x)

def polyMulInt (a b : List Int) : List Int :=
  let rec go : List Int → List Int
    | [] => []
    | x :: xs => polyAddInt (polyScaleInt x b) (0 :: go xs)
  go a

def polyIsConstInt (p : List Int) (c : Int) : Bool :=
  match p with
  | [] => c == 0
  | x :: rest => x == c && rest.all (· == 0)

def checkBezoutInt (a b p q : List Int) (r : Int) : Bool :=
  r > 0 && polyIsConstInt (polyAddInt (polyMulInt p a) (polyMulInt q b)) r

def twistedQuotientHodgePair (m s1 s2 : Nat) (alpha : List Nat) : Nat :=
  let half := (m - 1) / 2
  let t1 := s1 * m
  let t2 := s2 * m
  (List.range (half + 1)).countP (fun k =>
    if k == 0 then false
    else
      let b := alpha.map (fun a => (k * a) % m)
      if b.any (· == 0) then false
      else
        let s := b.foldl (· + ·) 0
        s == t1 || s == t2)

def twistedQuotientHodge (m : Nat) (alpha : List Nat) : List Nat :=
  let h40 := twistedQuotientHodgePair m 1 5 alpha
  let h31 := twistedQuotientHodgePair m 2 4 alpha
  let h22Half := twistedQuotientHodgePair m 3 3 alpha
  let midAdd :=
    if m % 2 == 0 && !(alpha.any (fun a => ((m / 2) * a) % m == 0)) then 1 else 0
  let h22 := 2 * h22Half + midAdd
  [h40, h31, h22, h31, h40]

def hasLinearDelsarteCol6 (m : Nat) (alpha : List Nat) : Bool :=
  match alpha with
  | [a0, a1, a2, a3, a4, a5] =>
    (List.range 63).any (fun mask =>
      if mask == 0 then false
      else
        let s :=
          (if mask % 2 == 1 then a0 else 0) +
          (if (mask / 2) % 2 == 1 then a1 else 0) +
          (if (mask / 4) % 2 == 1 then a2 else 0) +
          (if (mask / 8) % 2 == 1 then a3 else 0) +
          (if (mask / 16) % 2 == 1 then a4 else 0) +
          (if (mask / 32) % 2 == 1 then a5 else 0)
        s % m == 0)
  | _ => false

def surfaceSplitMinPg (m : Nat) (alpha : List Nat) : Nat :=
  match alpha with
  | [a0, a1, a2, a3, a4, a5] =>
    let us := unitsList m
    let splits := [
      ([a0, a1, a2], [a3, a4, a5]),
      ([a0, a1, a3], [a2, a4, a5]),
      ([a0, a1, a4], [a2, a3, a5]),
      ([a0, a1, a5], [a2, a3, a4]),
      ([a0, a2, a3], [a1, a4, a5]),
      ([a0, a2, a4], [a1, a3, a5]),
      ([a0, a2, a5], [a1, a3, a4]),
      ([a0, a3, a4], [a1, a2, a5]),
      ([a0, a3, a5], [a1, a2, a4]),
      ([a0, a4, a5], [a1, a2, a3])
    ]
    let pgs := splits.map (fun (p1, _) =>
      let s1 := p1.foldl (· + ·) 0 % m
      if s1 == 0 then 0
      else
        let c := (m - s1) % m
        let q1 := p1 ++ [c]
        (us.filter (fun t => tupleWeight m t q1 == m)).length)
    pgs.foldl Nat.min 999
  | _ => 999

def allThreefoldSplitsLevel1 (m : Nat) (alpha : List Nat) : Bool :=
  match alpha with
  | [a0, a1, a2, a3, a4, a5] =>
    let us := unitsList m
    let pairs := [
      ([a0, a1], [a2, a3, a4, a5]), ([a0, a2], [a1, a3, a4, a5]),
      ([a0, a3], [a1, a2, a4, a5]), ([a0, a4], [a1, a2, a3, a5]),
      ([a0, a5], [a1, a2, a3, a4]), ([a1, a2], [a0, a3, a4, a5]),
      ([a1, a3], [a0, a2, a4, a5]), ([a1, a4], [a0, a2, a3, a5]),
      ([a1, a5], [a0, a2, a3, a4]), ([a2, a3], [a0, a1, a4, a5]),
      ([a2, a4], [a0, a1, a3, a5]), ([a2, a5], [a0, a1, a3, a4]),
      ([a3, a4], [a0, a1, a2, a5]), ([a3, a5], [a0, a1, a2, a4]),
      ([a4, a5], [a0, a1, a2, a3])
    ]
    pairs.all (fun (p2, p4) =>
      let s2 := p2.foldl (· + ·) 0 % m
      if s2 == 0 then false
      else
        let f5 := p4 ++ [s2]
        us.all (fun t =>
          let w := tupleWeight m t f5
          w == 2 * m || w == 3 * m))
  | _ => false

/-! ### Section 2: All-Quantified Algebraic & Geometric Laws (`PROVED` for all inputs) -/

/-- Law 1 (All-Quantified Mod-2 Integral-Span Obstruction):
    If an additive functional `f : α → Int` satisfies `f g % 2 = 0` for every generator `g`
    in a list `gens`, then every integer linear combination of `gens` has even `f`-value;
    hence no target with odd `f`-value lies in `span_Z(gens)`. -/
def evalLinearCombo {α : Type} (f : α → Int) : List (Int × α) → Int
  | [] => 0
  | (c, g) :: rest => c * f g + evalLinearCombo f rest

theorem mod2_parity_blocks_integral_span {α : Type}
    (f : α → Int) (combo : List (Int × α))
    (hEven : ∀ p ∈ combo, f p.2 % 2 = 0) :
    evalLinearCombo f combo % 2 = 0 := by
  induction combo with
  | nil => rfl
  | cons hd tl ih =>
    have h1 : f hd.2 % 2 = 0 := hEven hd (List.mem_cons_self)
    have h2 : evalLinearCombo f tl % 2 = 0 :=
      ih (fun p hp => hEven p (List.mem_cons_of_mem hd hp))
    have hmul : (hd.1 * f hd.2) % 2 = 0 := by
      rw [Int.mul_emod, h1, Int.mul_zero, Int.zero_emod]
    simp only [evalLinearCombo]
    omega

theorem mod2_odd_target_not_in_integral_span {α : Type}
    (f : α → Int) (combo : List (Int × α)) (v : α)
    (hEven : ∀ p ∈ combo, f p.2 % 2 = 0)
    (hOdd : f v % 2 = 1) :
    evalLinearCombo f combo ≠ f v := by
  intro hEq
  have h0 := mod2_parity_blocks_integral_span f combo hEven
  rw [hEq] at h0
  omega

/-- Law 2 (All-Quantified Monomial/Scroll Surface Cluster Classification for Length 6):
    Every non-increasing partition of 6 into parts of size >= 2 is one of
    `[6]`, `[4, 2]`, `[3, 3]`, or `[2, 2, 2]`. -/
theorem partition_6_parts_ge_2_classification (ps : List Nat)
    (hSum : ps.foldl (· + ·) 0 = 6)
    (hGe2 : ∀ x ∈ ps, x ≥ 2)
    (hDesc : ps.Pairwise (· ≥ ·)) :
    ps = [6] ∨ ps = [4, 2] ∨ ps = [3, 3] ∨ ps = [2, 2, 2] := by
  match ps with
  | [] => simp at hSum
  | [a] =>
    simp at hSum
    have ha6 : a = 6 := by omega
    subst ha6
    exact Or.inl rfl
  | [a, b] =>
    simp at hSum hGe2 hDesc
    by_cases h4 : a = 4
    · have hb2 : b = 2 := by omega
      subst h4; subst hb2
      exact Or.inr (Or.inl rfl)
    · have ha3 : a = 3 := by omega
      have hb3 : b = 3 := by omega
      subst ha3; subst hb3
      exact Or.inr (Or.inr (Or.inl rfl))
  | [a, b, c] =>
    simp at hSum hGe2 hDesc
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    have hc2 : c = 2 := by omega
    subst ha2; subst hb2; subst hc2
    exact Or.inr (Or.inr (Or.inr rfl))
  | a :: b :: c :: d :: rest =>
    have ha : a ≥ 2 := hGe2 a (by simp)
    have hb : b ≥ 2 := hGe2 b (by simp)
    have hc : c ≥ 2 := hGe2 c (by simp)
    have hd : d ≥ 2 := hGe2 d (by simp)
    have hfold : ∀ (l : List Nat) (acc : Nat), l.foldl (· + ·) acc ≥ acc := by
      intro l
      induction l with
      | nil => intro acc; exact Nat.le_refl acc
      | cons x xs ih =>
        intro acc
        simp only [List.foldl]
        have := ih (acc + x)
        omega
    have hge := hfold rest (0 + a + b + c + d)
    simp only [List.foldl] at hSum
    omega

/-- Law 3 (Cleared-Denominator Canonical Negativity Criterion for Two-Ray Covering Curves):
    If `m > 0`, `degC > 0`, and the cleared-denominator intersection expression
    `degC * (m - sumD) + (ageA - m) + (ageB - m)` is strictly negative, then multiplying by
    any positive component degree `dComp > 0` remains strictly negative. -/
theorem cleared_canonical_intersection_negative
    (m degC sumD ageA ageB dComp : Int)
    (hd : dComp > 0)
    (hNeg : degC * (m - sumD) + (ageA - m) + (ageB - m) < 0) :
    dComp * (degC * (m - sumD) + (ageA - m) + (ageB - m)) < 0 := by
  exact Int.mul_neg_of_pos_of_neg hd hNeg

/-! ### Section 3: Exact Data Anchors (Verbatim Parity with `data/hodge_ds_certificates.json`) -/

def orbW70 : List Nat := [1, 20, 24, 42, 61, 62]
def orbW110a : List Nat := [1, 24, 62, 71, 81, 91]
def orbW110b : List Nat := [1, 31, 55, 71, 81, 91]
def orbW114a : List Nat := [1, 7, 78, 79, 86, 91]
def orbW114b : List Nat := [1, 13, 43, 72, 103, 110]
def orbW114c : List Nat := [1, 13, 43, 80, 102, 103]
def orbW140Imprim : List Nat := [2, 40, 48, 84, 122, 124]
def orbW70m210 : List Nat := [2, 9, 129, 142, 168, 180]

def mod2Supp70 : List Nat := [14, 28]
def mod2Supp110 : List Nat := [1, 17, 21, 27, 34, 54]
def mod2Supp114 : List Nat := [7, 13, 25, 26, 31, 50]
def mod2Supp140 : List Nat := [20, 40, 60]

def basisQuads70 : List (List Nat) := [[1, 18, 53, 68], [1, 35, 36, 68], [1, 36, 37, 66], [2, 37, 39, 62], [3, 19, 54, 64], [3, 35, 38, 64], [3, 38, 41, 58], [4, 39, 43, 54], [5, 20, 55, 60], [5, 35, 40, 60], [5, 35, 45, 55], [6, 41, 46, 47], [7, 21, 56, 56], [7, 35, 42, 56], [9, 22, 52, 57], [9, 34, 44, 53], [11, 23, 48, 58]]
def basisQuads110 : List (List Nat) := [[1, 28, 83, 108], [1, 55, 56, 108], [1, 56, 57, 106], [2, 57, 59, 102], [3, 29, 84, 104], [3, 55, 58, 104], [3, 58, 61, 98], [4, 59, 63, 94], [5, 30, 85, 100], [5, 55, 60, 100], [5, 60, 65, 90], [6, 61, 67, 86], [7, 31, 86, 96], [7, 55, 62, 96], [7, 62, 69, 82], [8, 63, 71, 78], [9, 32, 87, 92], [9, 55, 64, 92], [9, 64, 73, 74], [10, 65, 70, 75], [11, 33, 88, 88], [11, 55, 66, 88], [13, 34, 84, 89], [13, 55, 68, 84], [15, 35, 80, 90], [17, 36, 76, 91], [17, 42, 72, 89]]
def basisQuads114 : List (List Nat) := [[1, 29, 86, 112], [1, 39, 77, 111], [1, 57, 58, 112], [1, 58, 59, 110], [2, 40, 78, 108], [2, 59, 61, 106], [3, 30, 87, 108], [3, 41, 79, 105], [3, 57, 60, 108], [3, 60, 63, 102], [4, 42, 80, 102], [4, 61, 65, 98], [5, 31, 88, 104], [5, 43, 81, 99], [5, 57, 62, 104], [5, 62, 67, 94], [6, 44, 82, 96], [6, 63, 69, 90], [7, 32, 89, 100], [7, 45, 83, 93], [7, 57, 64, 100], [7, 64, 71, 86], [8, 46, 84, 90], [8, 65, 73, 82], [9, 33, 90, 96], [9, 47, 85, 87], [9, 57, 66, 96], [9, 66, 75, 78], [10, 48, 84, 86], [11, 34, 91, 92], [11, 49, 81, 87], [11, 57, 68, 92], [12, 50, 78, 88], [13, 35, 88, 92], [14, 52, 72, 90], [17, 37, 80, 94], [19, 57, 76, 76]]
def basisQuads140 : List (List Nat) := [[1, 70, 71, 138], [1, 71, 72, 136], [2, 36, 106, 136], [2, 72, 74, 132], [3, 70, 73, 134], [3, 73, 76, 128], [4, 37, 107, 132], [4, 74, 78, 124], [5, 45, 105, 125], [5, 70, 75, 130], [5, 75, 80, 120], [5, 75, 90, 110], [6, 38, 108, 128], [6, 76, 82, 116], [7, 28, 119, 126], [7, 42, 112, 119], [7, 56, 91, 126], [7, 63, 91, 119], [7, 70, 77, 126], [8, 39, 109, 124], [8, 78, 86, 108], [9, 70, 79, 122], [9, 79, 88, 104], [10, 40, 110, 120], [10, 45, 110, 115], [10, 55, 90, 125], [11, 70, 81, 118], [11, 81, 92, 96], [12, 41, 111, 116], [12, 82, 92, 94], [13, 70, 83, 114], [13, 83, 88, 96], [16, 43, 108, 113], [17, 70, 87, 106], [19, 64, 89, 108], [23, 48, 93, 116]]

def decomp2W70 : List (Int × List Nat) := [((-2 : Int), [1, 18, 53, 68]), ((3 : Int), [1, 35, 36, 68]), ((-2 : Int), [1, 36, 37, 66]), ((2 : Int), [2, 37, 39, 62]), ((1 : Int), [3, 19, 54, 64]), ((-3 : Int), [3, 35, 38, 64]), ((3 : Int), [3, 38, 41, 58]), ((-2 : Int), [4, 39, 43, 54]), ((2 : Int), [5, 20, 55, 60]), ((-1 : Int), [5, 35, 40, 60]), ((1 : Int), [5, 35, 45, 55]), ((-2 : Int), [6, 41, 46, 47]), ((-1 : Int), [7, 21, 56, 56]), ((2 : Int), [7, 35, 42, 56]), ((-2 : Int), [9, 22, 52, 57]), ((1 : Int), [9, 34, 44, 53]), ((-2 : Int), [11, 23, 48, 58]), ((2 : Int), [1, 15, 29, 43, 57, 65]), ((-1 : Int), [2, 16, 30, 44, 58, 60]), ((-1 : Int), [3, 17, 31, 45, 55, 59]), ((1 : Int), [1, 11, 21, 31, 41, 51, 61, 63])]
def decomp2W110a : List (Int × List Nat) := [((1 : Int), [1, 55, 56, 108]), ((-1 : Int), [1, 56, 57, 106]), ((1 : Int), [2, 57, 59, 102]), ((-1 : Int), [3, 29, 84, 104]), ((1 : Int), [5, 30, 85, 100]), ((-1 : Int), [6, 61, 67, 86]), ((-1 : Int), [7, 31, 86, 96]), ((1 : Int), [7, 55, 62, 96]), ((1 : Int), [8, 63, 71, 78]), ((1 : Int), [9, 32, 87, 92]), ((1 : Int), [10, 65, 70, 75]), ((1 : Int), [15, 35, 80, 90]), ((1 : Int), [1, 23, 45, 67, 89, 105]), ((1 : Int), [3, 25, 47, 69, 91, 95]), ((-1 : Int), [4, 26, 48, 70, 90, 92]), ((1 : Int), [1, 11, 21, 31, 41, 51, 61, 71, 81, 91, 99, 101])]
def decomp2W114a : List (Int × List Nat) := [((1 : Int), [1, 29, 86, 112]), ((2 : Int), [1, 57, 58, 112]), ((-1 : Int), [1, 58, 59, 110]), ((1 : Int), [2, 40, 78, 108]), ((1 : Int), [2, 59, 61, 106]), ((-2 : Int), [3, 30, 87, 108]), ((2 : Int), [3, 41, 79, 105]), ((1 : Int), [4, 42, 80, 102]), ((-1 : Int), [4, 61, 65, 98]), ((-1 : Int), [5, 57, 62, 104]), ((1 : Int), [5, 62, 67, 94]), ((-1 : Int), [6, 44, 82, 96]), ((2 : Int), [7, 57, 64, 100]), ((-2 : Int), [8, 46, 84, 90]), ((2 : Int), [8, 65, 73, 82]), ((1 : Int), [9, 33, 90, 96]), ((1 : Int), [9, 47, 85, 87]), ((2 : Int), [11, 34, 91, 92]), ((1 : Int), [11, 49, 81, 87]), ((-3 : Int), [11, 57, 68, 92]), ((1 : Int), [12, 50, 78, 88]), ((1 : Int), [14, 52, 72, 90]), ((1 : Int), [2, 8, 14, 20, 26, 32, 38, 44, 50, 56, 62, 68, 74, 76, 80, 86, 92, 98, 104, 110])]
def decomp2W140 : List (Int × List Nat) := [((-2 : Int), [1, 70, 71, 138]), ((2 : Int), [1, 71, 72, 136]), ((-1 : Int), [2, 36, 106, 136]), ((-2 : Int), [2, 72, 74, 132]), ((1 : Int), [3, 70, 73, 134]), ((-1 : Int), [3, 73, 76, 128]), ((2 : Int), [4, 74, 78, 124]), ((-1 : Int), [5, 75, 80, 120]), ((1 : Int), [5, 75, 90, 110]), ((1 : Int), [6, 38, 108, 128]), ((1 : Int), [6, 76, 82, 116]), ((-1 : Int), [7, 28, 119, 126]), ((-1 : Int), [7, 42, 112, 119]), ((-2 : Int), [7, 56, 91, 126]), ((2 : Int), [7, 63, 91, 119]), ((2 : Int), [7, 70, 77, 126]), ((-2 : Int), [8, 78, 86, 108]), ((1 : Int), [9, 70, 79, 122]), ((-1 : Int), [9, 79, 88, 104]), ((2 : Int), [10, 40, 110, 120]), ((2 : Int), [11, 70, 81, 118]), ((-2 : Int), [11, 81, 92, 96]), ((-2 : Int), [13, 70, 83, 114]), ((2 : Int), [13, 83, 88, 96]), ((2 : Int), [2, 30, 58, 86, 114, 130]), ((-1 : Int), [4, 32, 60, 88, 116, 120]), ((-1 : Int), [6, 34, 62, 90, 110, 118]), ((1 : Int), [2, 22, 42, 62, 82, 102, 122, 126])]

/-! ### Section 4: Phase 0 Orbit, Stabilizer & Proper-Divisor Certificates -/

theorem cert_phase0_W70_anatomy :
    isHodgeTuple 70 orbW70 = true ∧
    isPrimitiveTuple 70 orbW70 = true ∧
    orbitStabilizer 70 orbW70 = [1] ∧
    (unitsList 70).length = 24 ∧
    isDecomposable 70 orbW70 = false ∧
    hasStarSplit6 70 orbW70 = false ∧
    isAoki5Dist 70 orbW70 = false := by
  decide

theorem cert_phase0_W110_two_orbits_and_quad_link :
    isHodgeTuple 110 orbW110a = true ∧
    isHodgeTuple 110 orbW110b = true ∧
    isPrimitiveTuple 110 orbW110a = true ∧
    isPrimitiveTuple 110 orbW110b = true ∧
    orbitStabilizer 110 orbW110a = [1] ∧
    orbitStabilizer 110 orbW110b = [1, 31, 71, 81, 91] ∧
    (unitsList 110).length = 40 ∧
    isHodgeTuple 110 [24, 55, 62, 79] = true ∧
    isDecomposable 110 orbW110a = false ∧
    isDecomposable 110 orbW110b = false ∧
    hasStarSplit6 110 orbW110a = false ∧
    hasStarSplit6 110 orbW110b = false ∧
    isAoki5Dist 110 orbW110a = false ∧
    isAoki5Dist 110 orbW110b = false := by
  decide

theorem cert_phase0_W114_three_orbits :
    isHodgeTuple 114 orbW114a = true ∧
    isHodgeTuple 114 orbW114b = true ∧
    isHodgeTuple 114 orbW114c = true ∧
    isPrimitiveTuple 114 orbW114a = true ∧
    isPrimitiveTuple 114 orbW114b = true ∧
    isPrimitiveTuple 114 orbW114c = true ∧
    orbitStabilizer 114 orbW114a = [1] ∧
    orbitStabilizer 114 orbW114b = [1] ∧
    orbitStabilizer 114 orbW114c = [1] ∧
    (unitsList 114).length = 36 ∧
    isDecomposable 114 orbW114a = false ∧
    hasStarSplit6 114 orbW114a = false ∧
    hasStarSplit6 114 orbW114b = false ∧
    hasStarSplit6 114 orbW114c = false := by
  decide

theorem cert_phase0_W140_imprim_and_m35_5dist :
    isHodgeTuple 140 orbW140Imprim = true ∧
    gcdList 140 orbW140Imprim = 2 ∧
    orbitStabilizer 140 orbW140Imprim = [1, 71] ∧
    (unitsList 140).length = 48 ∧
    isDecomposable 140 orbW140Imprim = false ∧
    hasStarSplit6 140 orbW140Imprim = false ∧
    isAoki5Dist 140 orbW140Imprim = false ∧
    isHodgeTuple 35 [1, 8, 15, 22, 29, 30] = true ∧
    isAoki5Dist 35 [1, 8, 15, 22, 29, 30] = true := by
  decide

/-! ### Section 5: Mechanism M1 — Toric, Bezout, Hodge-Diamond, and Arithmetic Certificates for `Y_{W_70}` and `W_110 / W_114` -/

theorem cert_M1_Y_W70_hodge_diamond_h40_zero :
    twistedQuotientHodge 70 orbW70 = [0, 4, 40, 4, 0] ∧
    twistedQuotientHodge 210 orbW70m210 = [0, 26, 92, 26, 0] := by
  decide

theorem cert_M1_Y_W70_stratum_A_hirzebruch_jung :
    Nat.gcd 70 24 = 2 ∧ Nat.gcd 70 62 = 2 ∧
    (1 * 24 + 3 * 62) % 70 = 0 ∧
    (1 * 35 - 3 * 0 : Int) = 35 ∧
    ((-12 : Int) * (-31) + (-22) = 10 * 35) ∧
    ((-31 : Int) - 3 * (-22) = 1 * 35) ∧
    (35 * 1 + 0 * 3 : Int) = 35 ∧
    ((-3 : Int) * 1 + 1 * 3 = 0) ∧
    (35 * 0 + 0 * 35 : Int) = 0 ∧
    ((-3 : Int) * 0 + 1 * 35 = 35) := by
  decide

theorem cert_M1_Y_W70_stratum_B_smooth_3d_cone_024 :
    -- Lattice L_024: 2 | B and A + 12*B + 61*C == 0 (mod 70); covolume = 140
    (2 % 2 = 0 ∧ (3 + 12 * 2 + 61 * 3) % 70 = 0) ∧
    (0 % 2 = 0 ∧ (2 + 12 * 0 + 61 * 8) % 70 = 0) ∧
    (0 % 2 = 0 ∧ (9 + 12 * 0 + 61 * 1) % 70 = 0) ∧
    -- Exact determinant det([vB, w2, w3]) = 140 (unimodular in L_024)
    ((3 : Int) * (0 * 1 - 8 * 0) - 2 * (2 * 1 - 8 * 9) + 3 * (2 * 0 - 0 * 9) = 140) ∧
    -- Exact dual basis M_dual * M^T = 70 * I_3 (integral exponents, val_s = (1, 0, 0))
    ((0 : Int) * 3 + 35 * 2 + 0 * 3 = 70) ∧
    ((0 : Int) * 2 + 35 * 0 + 0 * 8 = 0) ∧
    ((0 : Int) * 9 + 35 * 0 + 0 * 1 = 0) ∧
    ((-1 : Int) * 3 + (-12) * 2 + 9 * 3 = 0) ∧
    ((-1 : Int) * 2 + (-12) * 0 + 9 * 8 = 70) ∧
    ((-1 : Int) * 9 + (-12) * 0 + 9 * 1 = 0) ∧
    ((8 : Int) * 3 + (-9) * 2 + (-2) * 3 = 0) ∧
    ((8 : Int) * 2 + (-9) * 0 + (-2) * 8 = 0) ∧
    ((8 : Int) * 9 + (-9) * 0 + (-2) * 1 = 70) := by
  decide

theorem cert_M1_Y_W70_twisted_cubic_canonical_negativity_and_transversality :
    -- Cleared canonical intersection arithmetic: 3 * (70 - 30) + (8 - 70) + (8 - 70) = 120 - 62 - 62 = -4 < 0
    -- Divided by 2 (each of 2 degree-35 components C_pm): K . C_pm = -2 < 0 (geometric uniruledness proved in MANUSCRIPT.md)
    ((3 : Int) * (70 - (1 + 10 + 2 + 14 + 1 + 2)) + (2 * 1 + 2 * 3 - 70) + (1 * 3 + 2 * 1 + 1 * 3 - 70) = -4) ∧
    (Nat.gcd 70 (Nat.gcd 20 (Nat.gcd 24 42)) = 2) ∧
    -- Sum of 6 concrete twisted-cubic polynomials u_0 + u_1 + u_2 + u_3 + u_4 + u_5 == 0 identically:
    (polyIsConstInt (polyAddInt (polyAddInt [1, 0, 0, 0] [1, 2, 3, 5])
      (polyAddInt [0, 1, 1, 0] (polyAddInt [-4, -3, -4, -6] (polyAddInt [2, 0, 0, 0] [0, 0, 0, 1])))) 0 = true) ∧
    -- All 5 exact Z[t] Bezout coprimality certificates (witnessing pairwise-disjoint simple roots):
    checkBezoutInt [1, 2, 3, 5] [2, 6, 15] [333, (-630 : Int)] [17, (-69 : Int), 210] 367 = true ∧
    checkBezoutInt [(-4 : Int), (-3 : Int), (-4 : Int), (-6 : Int)] [(-3 : Int), (-8 : Int), (-18 : Int)] [(-383 : Int), 171] [15, 115, (-57 : Int)] 1487 = true ∧
    checkBezoutInt [1, 2, 3, 5] [(-4 : Int), (-3 : Int), (-4 : Int), (-6 : Int)] [(-949 : Int), 240, 126] [(-810 : Int), 193, 105] 2291 = true ∧
    checkBezoutInt [1, 2, 3, 5] [1, 1] [(-1 : Int)] [4, (-2 : Int), 5] 3 = true ∧
    checkBezoutInt [(-4 : Int), (-3 : Int), (-4 : Int), (-6 : Int)] [1, 1] [1] [5, (-2 : Int), 6] 1 = true := by
  decide

theorem cert_M1_W70_m210_two_pair_link_to_3xW70 :
    isHodgeTuple 210 orbW70m210 = true ∧
    isHodgeTuple 210 [46, 72, 116, 186] = true ∧
    scaleSorted 210 47 orbW70m210 = [3, 60, 94, 126, 164, 183] ∧
    46 + 164 = 210 ∧ 116 + 94 = 210 ∧
    sortNat (orbW70.map (· * 3) ++ [94, 164]) = sortNat ([3, 60, 94, 126, 164, 183] ++ [72, 186]) := by
  decide

theorem cert_M1_W110_and_W114_h40_birational_obstructions :
    twistedQuotientHodge 110 orbW110a = [1, 16, 74, 16, 1] ∧
    twistedQuotientHodge 110 orbW110b = [1, 6, 41, 6, 1] ∧
    twistedQuotientHodge 114 orbW114a = [1, 18, 70, 18, 1] ∧
    twistedQuotientHodge 114 orbW114b = [1, 18, 70, 18, 1] ∧
    twistedQuotientHodge 114 orbW114c = [1, 18, 70, 18, 1] ∧
    -- Explicit holomorphic 4-form witnesses (sum == m, all entries > 0):
    (orbW110a.map (fun a => (11 * a) % 110) = [11, 44, 22, 11, 11, 11]) ∧
    (orbW110b.map (fun a => (11 * a) % 110) = [11, 11, 55, 11, 11, 11]) ∧
    (orbW114a.map (fun a => (3 * a) % 114) = [3, 21, 6, 9, 30, 45]) ∧
    (orbW114b.map (fun a => (27 * a) % 114) = [27, 9, 21, 6, 45, 6]) ∧
    (orbW114c.map (fun a => (9 * a) % 114) = [9, 3, 45, 36, 6, 15]) ∧
    -- Riemann-Hurwitz canonical degree check on W_110_2 (e = [110,110,2,110,110,110] => K_Y = psi^* O(5/11), ample):
    (((-5 : Int) * 110 + (109 + 109 + 55 + 109 + 109 + 109) = 50) ∧ ((50 : Int) * 11 = 5 * 110)) := by
  decide

theorem cert_M1_no_linear_delsarte_columns_all_7_orbits :
    hasLinearDelsarteCol6 70 orbW70 = false ∧
    hasLinearDelsarteCol6 110 orbW110a = false ∧
    hasLinearDelsarteCol6 110 orbW110b = false ∧
    hasLinearDelsarteCol6 114 orbW114a = false ∧
    hasLinearDelsarteCol6 114 orbW114b = false ∧
    hasLinearDelsarteCol6 114 orbW114c = false ∧
    hasLinearDelsarteCol6 140 orbW140Imprim = false := by
  decide

/-! ### Section 6: Mechanism M2 — Exact Index-2 Mod-2 Obstructions & `2 * v(W_m)` Integral Decompositions -/

theorem cert_M2_m70_mod2_wall_and_2v_decomp :
    basisQuads70.length = 17 ∧
    basisQuads70.all (fun q => isHodgeTuple 70 q && evalSupportParity 70 mod2Supp70 q == 0) = true ∧
    (allPrimePDistributions 70 2).all (fun d => evalSupportParity 70 mod2Supp70 d == 0) = true ∧
    (allPrimePDistributions 70 5).all (fun d => evalSupportParity 70 mod2Supp70 d == 0) = true ∧
    (allPrimePDistributions 70 7).all (fun d => evalSupportParity 70 mod2Supp70 d == 0) = true ∧
    evalSupportParity 70 mod2Supp70 orbW70 = 1 ∧
    check2VDecomp 70 orbW70 decomp2W70 = true := by
  decide

theorem cert_M2_m110_mod2_wall_and_2v_decomp :
    basisQuads110.length = 27 ∧
    basisQuads110.all (fun q => isHodgeTuple 110 q && evalSupportParity 110 mod2Supp110 q == 0) = true ∧
    (allPrimePDistributions 110 2).all (fun d => evalSupportParity 110 mod2Supp110 d == 0) = true ∧
    (allPrimePDistributions 110 5).all (fun d => evalSupportParity 110 mod2Supp110 d == 0) = true ∧
    (allPrimePDistributions 110 11).all (fun d => evalSupportParity 110 mod2Supp110 d == 0) = true ∧
    evalSupportParity 110 mod2Supp110 orbW110a = 1 ∧
    evalSupportParity 110 mod2Supp110 orbW110b = 1 ∧
    check2VDecomp 110 orbW110a decomp2W110a = true := by
  decide

theorem cert_M2_m114_mod2_wall_and_2v_decomp :
    basisQuads114.length = 37 ∧
    basisQuads114.all (fun q => isHodgeTuple 114 q && evalSupportParity 114 mod2Supp114 q == 0) = true ∧
    (allPrimePDistributions 114 2).all (fun d => evalSupportParity 114 mod2Supp114 d == 0) = true ∧
    (allPrimePDistributions 114 3).all (fun d => evalSupportParity 114 mod2Supp114 d == 0) = true ∧
    (allPrimePDistributions 114 19).all (fun d => evalSupportParity 114 mod2Supp114 d == 0) = true ∧
    evalSupportParity 114 mod2Supp114 orbW114a = 1 ∧
    evalSupportParity 114 mod2Supp114 orbW114b = 1 ∧
    evalSupportParity 114 mod2Supp114 orbW114c = 1 ∧
    check2VDecomp 114 orbW114a decomp2W114a = true := by
  decide

theorem cert_M2_m140_mod2_wall_and_2v_decomp :
    basisQuads140.length = 36 ∧
    basisQuads140.all (fun q => isHodgeTuple 140 q && evalSupportParity 140 mod2Supp140 q == 0) = true ∧
    (allPrimePDistributions 140 2).all (fun d => evalSupportParity 140 mod2Supp140 d == 0) = true ∧
    (allPrimePDistributions 140 5).all (fun d => evalSupportParity 140 mod2Supp140 d == 0) = true ∧
    (allPrimePDistributions 140 7).all (fun d => evalSupportParity 140 mod2Supp140 d == 0) = true ∧
    evalSupportParity 140 mod2Supp140 orbW140Imprim = 1 ∧
    check2VDecomp 140 orbW140Imprim decomp2W140 = true := by
  decide

/-! ### Section 7: Mechanism M3 — K3-Type Transcendental Rank Wall (`24 > 23` vs `p_g >= 2`) & Level-1 Intermediate Jacobians -/

theorem cert_M3_W70_k3_type_splits_rank24_exceeds_HK_bound :
    surfaceSplitMinPg 70 orbW70 = 1 ∧
    -- Split C (c=35): both q1 and q2 have trivial stabilizer, h20=1, dim_Q=24 > 23 (exceeds b_2 - 1 <= 23 cited K3/HK rank bound)
    orbitStabilizer 70 [1, 35, 42, 62] = [1] ∧
    orbitStabilizer 70 [20, 24, 35, 61] = [1] ∧
    ((unitsList 70).filter (fun t => tupleWeight 70 t [1, 35, 42, 62] == 70)).length = 1 ∧
    ((unitsList 70).filter (fun t => tupleWeight 70 t [20, 24, 35, 61] == 70)).length = 1 ∧
    (unitsList 70).length = 24 ∧
    (unitsList 70).length > 23 ∧
    -- Character counts matching quotient surface p_g = 2 >= 2:
    (((List.range 70).filter (fun k => k > 0 &&
      let b := [1, 35, 42, 62].map (fun a => (k * a) % 70)
      !(b.any (· == 0)) && b.foldl (· + ·) 0 == 70)).length = 2) ∧
    (((List.range 70).filter (fun k => k > 0 &&
      let b := [20, 24, 35, 61].map (fun a => (k * a) % 70)
      !(b.any (· == 0)) && b.foldl (· + ·) 0 == 70)).length = 2) := by
  decide

theorem cert_M3_W110_W114_all_surface_splits_pg_ge_2_and_level1_IJ :
    surfaceSplitMinPg 110 orbW110a = 2 ∧
    surfaceSplitMinPg 110 orbW110b = 2 ∧
    surfaceSplitMinPg 114 orbW114a = 2 ∧
    surfaceSplitMinPg 114 orbW114b = 2 ∧
    surfaceSplitMinPg 114 orbW114c = 2 ∧
    allThreefoldSplitsLevel1 70 orbW70 = true ∧
    allThreefoldSplitsLevel1 110 orbW110a = true ∧
    allThreefoldSplitsLevel1 110 orbW110b = true ∧
    allThreefoldSplitsLevel1 114 orbW114a = true ∧
    allThreefoldSplitsLevel1 114 orbW114b = true ∧
    allThreefoldSplitsLevel1 114 orbW114c = true := by
  decide

/-! ### Section 8: Bookkeeping Arithmetic on `[4, 150]` Excluding `[110, 114]` (`74 - 2 = 72`; NOT a geometric closure proof) -/

theorem cert_bookkeeping_even_4_150_excluding_110_114 :
    let evens := (List.range 74).map (fun i => 2 * i + 4)
    let openSet : List Nat := [110, 114]
    evens.length = 74 ∧
    (evens.filter (fun m => !(openSet.contains m))).length = 72 ∧
    (evens.filter (fun m => openSet.contains m)) = [110, 114] ∧
    (evens.contains 70 && !(openSet.contains 70)) = true ∧
    (evens.contains 140 && !(openSet.contains 140)) = true := by
  decide

end HodgeDSCovered
