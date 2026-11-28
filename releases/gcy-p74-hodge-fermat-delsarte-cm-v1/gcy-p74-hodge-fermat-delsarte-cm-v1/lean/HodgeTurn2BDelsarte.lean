/-
  HodgeTurn2BDelsarte.lean
  Standalone zero-Mathlib Lean 4.34.1 verification core for Hodge Conjecture Lane Turn 2B:

  SECTION 1 — All-Quantified k = 4 Obstruction, Mod-8 Parity, Proper-Divisor Pullback,
              and Dyadic Tower Laws (Constructive, 0 Classical.choice):
    - chi4, psi4K4Int (exact integer-scaled 4 * Psi_{4p, 4} functional for all odd p)
    - psi4K4Int_annihilates_2dist_all_p (vanishes on EVERY 2-distribution at M = 16*p!)
    - psi4K4Int_on_lift4 (exact lift scaling psi4K4Int(4*a) = 4 * chi4(a))
    - psi4K4Int_even_mod8_congruence (even residues satisfy psi4K4Int(a) == a mod 8!)
    - proper_divisor_pullback_annihilates_psi4 (zero proper-divisor pullback breaks psi_{4p}!)
    - dyadic3_annihilates_2dist_all_p (exact 3-term dyadic functional w_p + w_{2p} + w_{4p}
      annihilates EVERY 2-distribution at M = 16*p for ALL odd p!)

  SECTION 2 — Complete End-to-End Unimodular Fermat Reduction Certificates (7 Certified
              Composite Degrees in [101..150], Z_idx = 1, machine-checked re-derivations):
    - Pure Lefschetz (1,1) Length-4 ONLY (zero reliance on Kang 2016):
        m = 108 (2^2*3^3), m = 144 (2^4*3^2)
    - Kang (2016) Fourfold Length-<=6 (including 2 non-5-smooth 3-prime composites):
        m = 110 (2*5*11), m = 114 (2*3*19), m = 120 (2^3*3*5), m = 135 (3^3*5), m = 150 (2*3*5^2)

  SECTION 3 — End-to-End Shioda (1986) Smooth Ordinary Projective P^{n+1} Delsarte/Klein Chain:
    - Kreuzer-Skarke Thom-Sebastiani smoothness (d >= 3, distinct roots, in-degree <= 1) +
      exact monomial domination (A * B = m*I + r*11^T, B >= 0, homogeneous row sums)
      for all 10 certified smooth non-Fermat P^{n+1} families across m_min in [65..150]:
      Phase 1 (6): 72 (chain2 d=9), 80 (loop4 d=4, chain3 d=5, loop2 d=10), 90 (chain2 d=10), 96 (chain6 d=3)
      Turn 2B (4): 108 (chain4 d=4), 110 (chain2 d=11), 120 (loop2 d=12), 150 (chain3 d=6)

  SECTION 4 — Exact {44, 52} k = 4 Obstruction & Length-8 Quadranomial / C_m^4 Reduction Witnesses:
    - Kernel-checked k = 4 (M = 176, 208) dual annihilators killing 100% of the exact HNF basis
      of span_Z(len<=6) while evaluating nonzero on L_4(missing_class)
    - Kernel-checked length-8 quadranomial 4+4 zero-sum splits & C_m^4 codim-2 Weil classes
      on X_44^6 ([1,8,37,42] + [5,9,33,41]) and X_52^6 ([1,9,45,49] + [5,12,37,50])

  Strict zero-Mathlib, zero sorry, zero admit, zero native_decide, zero Classical.choice.
-/

namespace HodgeTurn2BDelsarte

/-! ==========================================================================
    SECTION 1: ALL-QUANTIFIED k = 4 OBSTRUCTION & DYADIC TOWER LAWS
    ========================================================================== -/

def chi4 (a : Int) : Int :=
  if a % 4 = 1 then 1 else if a % 4 = 3 then -1 else 0

/-- Exact integer-scaled lifted functional 4 * Psi_{4p, k=4}(a) at level M = 16*p. -/
def psi4K4Int (a : Int) : Int :=
  if a % 8 = 0 then 0
  else if a % 4 = 0 then 4 * chi4 (a / 4)
  else if a % 2 = 0 then 2 * chi4 (a / 2)
  else chi4 a

theorem chi4_congr (a b : Int) (h : a % 4 = b % 4) : chi4 a = chi4 b := by
  unfold chi4; rw [h]

theorem proper_divisor_pullback_annihilates_psi4 (a : Int) :
    chi4 (2 * a) = 0 ∧ chi4 (4 * a) = 0 := by
  unfold chi4
  constructor
  · split
    · omega
    · split
      · omega
      · rfl
  · split
    · omega
    · split
      · omega
      · rfl

theorem psi4K4Int_on_lift4 (a : Int) : psi4K4Int (4 * a) = 4 * chi4 a := by
  unfold psi4K4Int chi4
  by_cases ha2 : a % 2 = 0
  · have h8 : (4 * a) % 8 = 0 := by omega
    have ha1 : a % 4 ≠ 1 := by omega
    have ha3 : a % 4 ≠ 3 := by omega
    simp [h8, ha1, ha3]
  · have h8 : (4 * a) % 8 ≠ 0 := by omega
    have h4 : (4 * a) % 4 = 0 := by omega
    have hdiv : (4 * a) / 4 = a := by omega
    simp [h8, h4, hdiv]

/-- Exact even-residue mod-8 congruence for 4 * Psi_{4p, 4}:
    for EVERY even integer a, psi4K4Int(a) == a (mod 8)!
    Hence ANY even-entry length-6 tuple with sum(a_i) == 0 (mod 8) has 4*Psi == 0 (mod 8),
    making 4*Psi = +-12 (i.e. Psi = +-3) IMPOSSIBLE on purely even tuples! -/
theorem psi4K4Int_even_mod8_congruence (a : Int) (heven : a % 2 = 0) :
    (psi4K4Int a - a) % 8 = 0 := by
  unfold psi4K4Int chi4
  by_cases h8 : a % 8 = 0
  · simp [h8]; omega
  · by_cases h4 : a % 4 = 0
    · by_cases d1 : (a / 4) % 4 = 1
      · simp [h8, h4, d1]; omega
      · have d3 : (a / 4) % 4 = 3 := by omega
        simp [h8, h4, d3]; omega
    · by_cases d1 : (a / 2) % 4 = 1
      · simp [h8, h4, d1]; omega
      · have d3 : (a / 2) % 4 = 3 := by omega
        simp [h8, h4, d3]; omega

private theorem psi4K4Int_mod16 (a : Int) : psi4K4Int a = psi4K4Int (a % 16) := by
  unfold psi4K4Int chi4
  have m8 : a % 8 = (a % 16) % 8 := by omega
  have m4 : a % 4 = (a % 16) % 4 := by omega
  have m2 : a % 2 = (a % 16) % 2 := by omega
  have d4 : (a / 4) % 4 = ((a % 16) / 4) % 4 := by omega
  have d2 : (a / 2) % 4 = ((a % 16) / 2) % 4 := by omega
  rw [m8, m4, m2, d4, d2]

/-- All-quantified k = 4 2-distribution annihilation theorem:
    For EVERY odd integer p and EVERY b : Int,
      psi4K4Int(b) - psi4K4Int(8*p - b) - psi4K4Int(2*b) = 0! -/
theorem psi4K4Int_annihilates_2dist_all_p (p b : Int) (hp_odd : p % 2 = 1) :
    psi4K4Int b - psi4K4Int (8 * p - b) - psi4K4Int (2 * b) = 0 := by
  rw [psi4K4Int_mod16 b, psi4K4Int_mod16 (8 * p - b), psi4K4Int_mod16 (2 * b)]
  have hsub : (8 * p - b) % 16 = (8 - b % 16) % 16 := by omega
  have h2b : (2 * b) % 16 = (2 * (b % 16)) % 16 := by omega
  rw [hsub, h2b]
  have hr : b % 16 = 0 ∨ b % 16 = 1 ∨ b % 16 = 2 ∨ b % 16 = 3 ∨
            b % 16 = 4 ∨ b % 16 = 5 ∨ b % 16 = 6 ∨ b % 16 = 7 ∨
            b % 16 = 8 ∨ b % 16 = 9 ∨ b % 16 = 10 ∨ b % 16 = 11 ∨
            b % 16 = 12 ∨ b % 16 = 13 ∨ b % 16 = 14 ∨ b % 16 = 15 := by omega
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

/-- Exact 3-term dyadic functional on signed coordinates mod 16*p:
    dyadic3 p a = +1 if a == p, 2p, 4p (mod 16p), -1 if a == 15p, 14p, 12p (mod 16p), else 0. -/
def dyadic3 (p a : Int) : Int :=
  let r := a % (16 * p)
  if r = p ∨ r = 2 * p ∨ r = 4 * p then 1
  else if r = 15 * p ∨ r = 14 * p ∨ r = 12 * p then -1
  else 0

private theorem emod_16p_8p_sub (p b : Int) (hp : p > 0) :
    (8 * p - b) % (16 * p) =
      if b % (16 * p) ≤ 8 * p then 8 * p - b % (16 * p)
      else 24 * p - b % (16 * p) := by
  have hpos : (0 : Int) < 16 * p := by omega
  have hdiv : (16 * p) * (b / (16 * p)) + b % (16 * p) = b := by
    have h := Int.emod_add_mul_ediv b (16 * p)
    omega
  have hr0 : 0 ≤ b % (16 * p) := Int.emod_nonneg b (by omega)
  have hr1 : b % (16 * p) < 16 * p := Int.emod_lt_of_pos b hpos
  split
  · have heq : 8 * p - b = (8 * p - b % (16 * p)) + (16 * p) * (-(b / (16 * p))) := by
      have hm : (16 * p) * (-(b / (16 * p))) = -((16 * p) * (b / (16 * p))) := Int.mul_neg _ _
      omega
    rw [heq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · have heq : 8 * p - b = (24 * p - b % (16 * p)) + (16 * p) * (-(b / (16 * p)) - 1) := by
      have hm1 : (16 * p) * (-(b / (16 * p)) - 1) = (16 * p) * (-(b / (16 * p))) - (16 * p) * 1 := Int.mul_sub _ _ _
      have hm2 : (16 * p) * (-(b / (16 * p))) = -((16 * p) * (b / (16 * p))) := Int.mul_neg _ _
      have hm3 : (16 * p) * 1 = 16 * p := Int.mul_one _
      omega
    rw [heq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem emod_16p_2b (p b : Int) (hp : p > 0) :
    (2 * b) % (16 * p) =
      if b % (16 * p) < 8 * p then 2 * (b % (16 * p))
      else 2 * (b % (16 * p)) - 16 * p := by
  have hpos : (0 : Int) < 16 * p := by omega
  have hdiv : (16 * p) * (b / (16 * p)) + b % (16 * p) = b := by
    have h := Int.emod_add_mul_ediv b (16 * p)
    omega
  have hr0 : 0 ≤ b % (16 * p) := Int.emod_nonneg b (by omega)
  have hr1 : b % (16 * p) < 16 * p := Int.emod_lt_of_pos b hpos
  split
  · have heq : 2 * b = 2 * (b % (16 * p)) + (16 * p) * (2 * (b / (16 * p))) := by
      have hm : (16 * p) * (2 * (b / (16 * p))) = 2 * ((16 * p) * (b / (16 * p))) := by
        rw [← Int.mul_assoc, Int.mul_comm (16 * p) 2, Int.mul_assoc]
      omega
    rw [heq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · have heq : 2 * b = (2 * (b % (16 * p)) - 16 * p) + (16 * p) * (2 * (b / (16 * p)) + 1) := by
      have hm1 : (16 * p) * (2 * (b / (16 * p)) + 1) = (16 * p) * (2 * (b / (16 * p))) + (16 * p) * 1 := Int.mul_add _ _ _
      have hm2 : (16 * p) * (2 * (b / (16 * p))) = 2 * ((16 * p) * (b / (16 * p))) := by
        rw [← Int.mul_assoc, Int.mul_comm (16 * p) 2, Int.mul_assoc]
      have hm3 : (16 * p) * 1 = 16 * p := Int.mul_one _
      omega
    rw [heq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- All-quantified Dyadic 2-Distribution Annihilation Theorem:
    For EVERY odd positive integer p > 0 (p % 2 = 1) and EVERY b : Int,
      dyadic3 p b - dyadic3 p (8*p - b) - dyadic3 p (2*b) = 0! -/
theorem dyadic3_annihilates_2dist_all_p (p b : Int) (hp : p > 0) (hp_odd : p % 2 = 1) :
    dyadic3 p b - dyadic3 p (8 * p - b) - dyadic3 p (2 * b) = 0 := by
  unfold dyadic3
  rw [emod_16p_8p_sub p b hp, emod_16p_2b p b hp]
  have hpos : (0 : Int) < 16 * p := by omega
  have hr0 : 0 ≤ b % (16 * p) := Int.emod_nonneg b (by omega)
  have hr1 : b % (16 * p) < 16 * p := Int.emod_lt_of_pos b hpos
  generalize b % (16 * p) = r at hr0 hr1 ⊢
  dsimp only
  by_cases hle : r ≤ 8 * p
  · by_cases hlt : r < 8 * p
    · simp only [hle, hlt, ↓reduceIte]
      repeat (first | split | omega)
    · simp only [hle, hlt, ↓reduceIte]
      repeat (first | split | omega)
  · have hnlt : ¬(r < 8 * p) := by omega
    simp only [hle, hnlt, ↓reduceIte]
    repeat (first | split | omega)

/-! ==========================================================================
    SECTION 2: COMPLETE UNIMODULAR FERMAT CERTIFICATE KERNEL (ALL 7/7 [101..150])
    ========================================================================== -/

def shiodaEntry (m t a : Nat) : Int :=
  2 * Int.ofNat ((t * a) % m) - Int.ofNat m

def unitsHalfList (m : Nat) : List Nat :=
  (List.range (m / 2 + 1)).filter (fun t => t > 0 && Nat.gcd t m == 1)

def shiodaMatrix (m : Nat) : List (List Int) :=
  let ts := unitsHalfList m
  let k := (m - 1) / 2
  ts.map (fun t => (List.range k).map (fun i => shiodaEntry m t (i + 1)))

def isHodgeTuple (m : Nat) (tup : List Nat) : Bool :=
  let evenLen := tup.length > 0 && tup.length % 2 == 0
  let allInRange := tup.all (fun a => 0 < a && a < m)
  let sumZero := (tup.foldl (· + ·) 0) % m == 0
  let halfExact := if m % 2 == 0 then m / 2 else 0
  let noComp := tup.all (fun a =>
    if m % 2 == 0 && a == halfExact then
      (tup.filter (fun b => b == a)).length < 2
    else
      !(tup.any (fun b => a + b == m)))
  let units := unitsHalfList m
  let allBal := units.all (fun t =>
    (tup.foldl (fun acc a => acc + shiodaEntry m t a) (0 : Int)) == 0)
  evenLen && allInRange && sumZero && noComp && allBal

def tupleToSignedRow (M : Nat) (tup : List Nat) : List Int :=
  let kM := (M - 1) / 2
  let halfExact := if M % 2 == 0 then M / 2 else 0
  (List.range kM).map (fun i =>
    let a := i + 1
    let pos := (tup.filter (fun x => x == a)).length
    let neg := (tup.filter (fun x => x == M - a && !(M % 2 == 0 && x == halfExact))).length
    Int.ofNat pos - Int.ofNat neg)

def liftRow (m k : Nat) (row : List Int) : List Int :=
  let M := k * m
  let kM := (M - 1) / 2
  let halfM := if M % 2 == 0 then M / 2 else 0
  (List.range kM).map (fun j =>
    let b := j + 1
    if b % k == 0 then
      let a := b / k
      if a > 0 && a <= (m - 1) / 2 && !(M % 2 == 0 && b == halfM) then
        (row[a - 1]?).getD 0
      else 0
    else 0)

def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if x == 0 || y == 0 then dotList xs ys else x * y + dotList xs ys

def addScaledVec (c : Int) : List Int → List Int → List Int
  | [], ys => ys
  | _, [] => []
  | x :: xs, y :: ys =>
    (if x == 0 then y else c * x + y) :: addScaledVec c xs ys

def linCombRows (nc : Nat) : List Int → List (List Int) → List Int
  | [], _ => List.replicate nc (0 : Int)
  | _, [] => List.replicate nc (0 : Int)
  | c :: cs, r :: rs =>
    let rest := linCombRows nc cs rs
    if c == 0 then rest else addScaledVec c r rest

def transposeMat (nc : Nat) (M : List (List Int)) : List (List Int) :=
  match nc with
  | 0 => []
  | n + 1 =>
    let heads := M.map (fun r => r.headD 0)
    let tails := M.map (fun r => r.tail)
    heads :: transposeMat n tails

def checkRowsDotId (A BT : List (List Int)) (scale : Int) : Bool :=
  let rec goA (i : Nat) : List (List Int) → Bool
    | [] => true
    | rA :: restA =>
      let rec goB (j : Nat) : List (List Int) → Bool
        | [] => true
        | rB :: restB =>
          (dotList rA rB == (if i == j then scale else 0)) && goB (j + 1) restB
      goB 0 BT && goA (i + 1) restA
  goA 0 A

def certDimOk (m r d : Nat) (Ksat Rsat C : List (List Int)) : Bool :=
  let km := (m - 1) / 2
  r + d == km && Ksat.length == d && Rsat.length == km && C.length == d

def certMinorOk (m r : Nat) (scale : Int) (minorRows minorCols : List Nat)
    (scaledInv : List (List Int)) : Bool :=
  let ts := unitsHalfList m
  let subS := minorRows.map (fun ri =>
    let t := (ts[ri]?).getD 0
    minorCols.map (fun cj => shiodaEntry m t (cj + 1)))
  let invT := transposeMat r scaledInv
  scale > 0 &&
  minorRows.length == r &&
  minorCols.length == r &&
  scaledInv.length == r &&
  checkRowsDotId subS invT scale

def certKerOk (m : Nat) (Ksat : List (List Int)) : Bool :=
  let shMat := shiodaMatrix m
  shMat.all (fun rA => Ksat.all (fun rB => dotList rA rB == 0))

def certSatOk (d : Nat) (Ksat Rsat : List (List Int)) : Bool :=
  let RT := transposeMat d Rsat
  Ksat.length == d && RT.length == d && checkRowsDotId Ksat RT 1

def certTupsOk (M maxLen : Nat) (tuples : List (List Nat)) : Bool :=
  tuples.all (fun tup => tup.length <= maxLen && isHodgeTuple M tup)

def checkMatMulEq (C G T : List (List Int)) (nc : Nat) : Bool :=
  let rec go : List (List Int) → List (List Int) → Bool
    | [], [] => true
    | cRow :: cs, tRow :: ts => (linCombRows nc cRow G == tRow) && go cs ts
    | _, _ => false
  go C T

def certSpanOk (m k : Nat) (Ksat : List (List Int)) (tuples : List (List Nat))
    (C : List (List Int)) : Bool :=
  let M := k * m
  let kM := (M - 1) / 2
  let G := tuples.map (tupleToSignedRow M)
  let T := if k == 1 then Ksat else Ksat.map (liftRow m k)
  checkMatMulEq C G T kM

def checkFullUnimodularCert (m k maxLen r d : Nat) (scale : Int)
    (minorRows minorCols : List Nat) (scaledInv : List (List Int))
    (Ksat Rsat : List (List Int)) (tuples : List (List Nat)) (C : List (List Int)) : Bool :=
  certDimOk m r d Ksat Rsat C &&
  certMinorOk m r scale minorRows minorCols scaledInv &&
  certKerOk m Ksat &&
  certSatOk d Ksat Rsat &&
  certTupsOk (k * m) maxLen tuples &&
  certSpanOk m k Ksat tuples C

theorem checkFullUnimodularCert_of_parts (b1 b2 b3 b4 b5 b6 : Bool)
    (h1 : b1 = true) (h2 : b2 = true) (h3 : b3 = true)
    (h4 : b4 = true) (h5 : b5 = true) (h6 : b6 = true) :
    (b1 && b2 && b3 && b4 && b5 && b6) = true := by
  rw [h1, h2, h3, h4, h5, h6]; rfl

/-! === Complete Unimodular Fermat Certificate: m108_len4 (m=108, k=1, M=108, maxLen=4) === -/

def cert_m108_len4_minorRows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
def cert_m108_len4_minorCols : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
def cert_m108_len4_scaledInv : List (List Int) :=
  [
    ([(-4), 8, (-14), (-2), (-20), (-6), (-10), (-12), (-16), (-16), (-12), (-10), (-6), (-20), (-2), (-14), 8, (-4)] : List Int),
    ([2, (-4), (-12), (-18), 10, (-16), (-14), 6, 8, 8, 6, 24, 22, 10, 20, 26, (-4), 2] : List Int),
    ([2, (-4), (-12), (-18), 10, (-16), 24, 6, 8, 8, 6, 24, (-16), 10, (-18), (-12), (-4), 2] : List Int),
    ([8, (-16), (-10), 4, 2, 12, 20, 24, (-6), (-6), (-14), (-18), (-26), 2, 4, (-10), 22, 8] : List Int),
    ([(-12), (-14), (-4), (-6), 16, 20, 8, 2, (-10), (-10), 2, 8, 20, 16, (-6), (-4), (-14), (-12)] : List Int),
    ([2, (-4), (-12), 20, 10, 22, (-14), 6, (-30), 8, 6, (-14), (-16), (-28), 20, (-12), 34, 2] : List Int),
    ([(-14), (-10), 8, 12, 6, (-2), (-16), (-4), 20, 20, (-4), (-16), (-2), 6, 12, 8, (-10), (-14)] : List Int),
    ([(-12), (-14), 34, 32, (-22), (-18), 8, (-36), 28, (-10), 2, 8, 20, 16, (-44), (-4), (-14), 26] : List Int),
    ([(-10), (-18), 22, 14, (-12), 4, (-6), 8, (-2), (-2), 8, (-6), 4, (-12), 14, 22, (-18), (-10)] : List Int),
    ([2, (-4), 26, 20, (-28), (-16), 24, (-32), 8, 8, 6, (-14), (-16), 10, (-18), (-12), (-4), 40] : List Int),
    ([(-16), (-6), 20, (-8), (-4), 14, (-2), (-10), 12, 12, (-10), (-2), 14, (-4), (-8), 20, (-6), (-16)] : List Int),
    ([(-22), 6, 18, (-30), 4, 24, (-36), 10, 26, (-12), 10, 2, 24, 4, 8, 18, (-32), (-22)] : List Int),
    ([(-20), 2, 6, (-10), 14, 8, (-12), 16, (-4), (-4), 16, (-12), 8, 14, (-10), 6, 2, (-20)] : List Int),
    ([10, 18, (-22), (-14), 12, (-4), 6, 30, (-36), 2, (-8), 6, (-4), (-26), 24, (-22), 18, 10] : List Int),
    ([8, 22, (-10), 4, 2, (-26), 20, (-14), (-6), (-6), (-14), 20, (-26), 2, 4, (-10), 22, 8] : List Int),
    ([(-10), 20, (-16), (-24), 26, 4, (-6), 8, (-2), (-2), 8, (-6), 4, (-12), 14, 22, (-18), (-10)] : List Int),
    ([(-10), 20, (-16), 14, (-12), 4, (-6), 8, (-2), (-2), 8, (-6), 4, (-12), 14, (-16), 20, (-10)] : List Int),
    ([1, 17, (-6), 10, (-14), (-8), 12, (-16), 4, 4, (-16), 12, (-8), 24, (-28), (-6), (-2), 20] : List Int)
  ]

def cert_m108_len4_Ksat : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1)] : List Int),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m108_len4_Rsat : List (List Int) :=
  [
    ([1354156, 0, 0, 0, (-1354156), (-677078), 0, 0, 0, (-1354155), 0, 0, 0, 0, (-1354155), 0, (-1354155), 0, 1354156, 0, 0, 677078, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1354156, 0, 0, 0, (-1354156), (-677078), 0, 0, 0, (-1354155), 0, 0, 0, 0, (-1354155), 0, (-1354155), 0, 1354156, 0, 0, 677078, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1321328, 0, 0, 0, (-1321328), (-660664), 0, 0, 0, (-1321327), 0, 0, 0, 0, (-1321327), 0, (-1321327), 0, 1321328, 0, 0, 660664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1304914, 0, 0, 0, (-1304914), (-652457), 0, 0, 0, (-1304913), 0, 0, (-1), 0, (-1304913), 0, (-1304913), 0, 1304914, 0, 0, 652457, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1272086, 0, 0, 0, (-1272086), (-636043), 0, 0, 0, (-1272085), 0, 0, 0, 0, (-1272085), 0, (-1272085), 0, 1272086, 0, 0, 636043, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1255672, 0, 0, 0, (-1255672), (-627836), 0, 0, 0, (-1255671), 0, 0, 0, 0, (-1255671), 0, (-1255671), 0, 1255672, 0, 0, 627836, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1222844, 0, 0, 0, (-1222844), (-611422), 0, 0, 0, (-1222843), 0, 0, 0, 0, (-1222843), 0, (-1222843), 0, 1222844, 0, 0, 611422, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1206430, 0, 0, 0, (-1206430), (-603215), 0, 0, 0, (-1206429), 0, 0, 0, 0, (-1206429), 0, (-1206429), 0, 1206430, 0, 0, 603215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1173602, 0, 0, 0, (-1173602), (-586801), 0, 0, 0, (-1173601), 0, 0, 0, 0, (-1173601), 0, (-1173601), 0, 1173602, 0, 0, 586801, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1140774, 0, 0, 0, (-1140774), (-570387), 0, 0, 0, (-1140773), 0, 0, 0, 0, (-1140773), 0, (-1140773), 0, 1140774, 1, 0, 570387, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([1124360, 0, 0, 0, (-1124360), (-562180), 0, 0, 0, (-1124359), 0, 0, 0, 0, (-1124359), 0, (-1124359), 0, 1124360, 0, 0, 562180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1091532, 0, 0, 0, (-1091532), (-545766), 0, 0, 0, (-1091531), 0, 0, 0, 0, (-1091531), 0, (-1091531), 0, 1091532, 0, 0, 545766, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1075118, 0, 0, 0, (-1075118), (-537559), 0, 0, 0, (-1075117), 0, 0, 0, 0, (-1075117), 0, (-1075117), 0, 1075118, 0, 0, 537559, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1042290, 0, 0, 0, (-1042290), (-521145), 0, 0, 0, (-1042289), 0, 0, 0, 0, (-1042289), 0, (-1042289), 0, 1042290, 0, 0, 521145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1025876, 0, 0, 0, (-1025876), (-512938), 0, 0, 0, (-1025875), 0, 0, 0, 0, (-1025875), 0, (-1025875), 0, 1025876, 0, 0, 512938, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([993048, 0, 1, 0, (-993048), (-496524), 0, 0, 0, (-993048), 0, 0, (-1), (-1), (-993048), 1, (-993048), 0, 993048, 0, 0, 496524, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([968426, 0, 0, 0, (-968426), (-484213), 0, 0, 0, (-968426), 0, 0, 0, 0, (-968426), 0, (-968426), 0, 968426, 0, 0, 484213, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([935598, 0, 0, 0, (-935598), (-467799), 0, 0, 0, (-935598), 0, 0, 0, 0, (-935598), 0, (-935598), 0, 935598, 0, 0, 467799, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([902770, 0, 0, 0, (-902770), (-451385), 0, 0, 0, (-902770), 0, 0, 0, 0, (-902770), 0, (-902770), 0, 902770, 0, 0, 451385, 0, 0, (-1), 0, 0, 1, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([878150, 0, 0, 0, (-878150), (-439075), 0, 0, 0, (-878150), 0, 0, 0, 0, (-878150), 0, (-878150), 0, 878150, 0, 0, 439075, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([853528, 0, 0, (-1), (-853529), (-426765), 0, 0, 0, (-853528), 0, 0, 0, 0, (-853528), 0, (-853528), 0, 853528, 0, 0, 426765, 0, (-1), 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([837115, 0, 0, 0, (-837114), (-418557), 0, 0, 0, (-837114), 0, 0, 0, 0, (-837114), 0, (-837114), 0, 837114, 0, 0, 418557, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([804287, 0, 0, 0, (-804286), (-402143), 0, (-1), 0, (-804287), 1, (-1), 0, (-1), (-804287), 0, (-804287), 0, 804287, 0, 0, 402143, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, (-1), 0, 0] : List Int),
    ([787873, 0, 0, 0, (-787872), (-393936), 0, 0, 0, (-787872), 0, 0, 0, 0, (-787872), 0, (-787872), 0, 787873, 0, 0, 393936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([755045, 0, (-1), 1, (-755044), (-377522), 0, 0, 0, (-755044), 0, 0, 0, 0, (-755044), 0, (-755044), 0, 755046, 0, 0, 377522, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 1, 1] : List Int),
    ([730423, 0, 0, 0, (-730424), (-365212), 0, 0, 0, (-730422), (-1), 1, 0, 1, (-730422), 0, (-730422), 0, 730423, 0, (-1), 365212, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([705803, 0, 0, 0, (-705802), (-352901), 1, 0, 0, (-705802), 0, 0, 0, 0, (-705802), 0, (-705802), 0, 705803, 0, 0, 352901, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([681181, 0, 0, 0, (-681182), (-340591), 0, 0, 0, (-681180), (-1), 1, (-1), 0, (-681180), 0, (-681180), (-1), 681181, 0, 0, 340591, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([656561, 1, (-1), 1, (-656560), (-328280), 0, 0, 0, (-656560), 0, 0, 0, 0, (-656560), 0, (-656560), 0, 656562, 0, 0, 328280, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 1, 1] : List Int),
    ([623733, 0, (-1), 1, (-623732), (-311866), 0, 0, 0, (-623732), 0, 0, 0, 0, (-623732), 0, (-623732), 0, 623733, 0, 0, 311866, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([590905, 0, 0, 0, (-590904), (-295452), 0, 0, 0, (-590905), 1, (-1), 0, (-1), (-590905), 0, (-590905), 0, 590905, 0, 0, 295452, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, (-1), 0, 0] : List Int),
    ([574491, 0, 0, 0, (-574490), (-287245), 0, 0, 0, (-574491), 1, 0, 0, 0, (-574491), 0, (-574491), 0, 574490, 0, 0, 287245, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([549869, 0, 1, (-1), (-549870), (-274935), 0, 0, 0, (-549869), 0, 0, 0, 0, (-549869), 0, (-549869), 0, 549869, 0, 0, 274935, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([517041, 0, 0, 0, (-517042), (-258521), 0, 0, 0, (-517040), (-1), 1, (-1), 0, (-517041), 0, (-517041), 0, 517042, 0, 0, 258521, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([484213, 0, 0, 0, (-484212), (-242106), 0, 0, 0, (-484214), 1, (-1), 1, 0, (-484214), 0, (-484213), 0, 484212, 0, 0, 242106, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, 0, 0, 0] : List Int),
    ([467799, 0, 0, 0, (-467799), (-233900), 0, 0, 0, (-467799), 0, 0, 0, 0, (-467799), 0, (-467799), 0, 467799, 0, 0, 233900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([451385, 0, 0, 0, (-451384), (-225692), 0, 0, 1, (-451386), 1, (-1), 1, 0, (-451385), 0, (-451385), 0, 451384, 0, 0, 225692, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([418557, 0, 0, 0, (-418558), (-209279), 0, 0, 0, (-418556), (-1), 1, (-1), 0, (-418556), 0, (-418557), 0, 418558, 0, 0, 209279, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([402143, 0, 1, (-1), (-402144), (-201072), 0, 0, 0, (-402143), 0, 0, 0, 0, (-402143), 0, (-402143), 0, 402143, 0, 0, 201072, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([361109, 0, 0, 0, (-361108), (-180554), 0, 0, 0, (-361109), 1, (-1), 1, 0, (-361109), 0, (-361109), 0, 361108, 0, 0, 180554, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([344695, 0, 0, 0, (-344694), (-172347), 0, 0, 0, (-344695), 1, (-1), 0, (-1), (-344695), 0, (-344695), 0, 344695, 0, 0, 172347, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0] : List Int),
    ([303659, 0, (-1), 0, (-303659), (-151829), 0, 0, 0, (-303659), 0, 0, 0, 0, (-303659), 0, (-303659), 0, 303659, 0, 0, 151830, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([287246, 0, 0, 0, (-287246), (-143623), 0, 0, 0, (-287245), 0, 0, 0, 0, (-287245), 0, (-287245), 0, 287246, 0, 0, 143623, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([262624, 0, 0, 0, (-262624), (-131312), 0, 0, 0, (-262623), 0, 0, 0, 0, (-262623), 0, (-262623), 0, 262624, 0, 0, 131312, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([238004, 0, 0, 0, (-238003), (-119001), 1, 0, 0, (-238003), 0, 0, 0, 0, (-238003), 0, (-238003), 0, 238004, 0, 0, 119001, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([213382, 0, 0, 0, (-213382), (-106691), 0, 0, 0, (-213382), 0, 0, 0, 0, (-213382), 0, (-213382), 0, 213382, 0, 0, 106691, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([180554, 0, 0, 0, (-180554), (-90277), 0, 0, 0, (-180554), 0, 0, 0, 0, (-180554), 0, (-180554), 0, 180555, 0, 0, 90277, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([164140, 0, 1, 0, (-164140), (-82070), 0, 0, 0, (-164140), 0, 0, 0, 0, (-164140), 0, (-164140), 0, 164140, 0, 0, 82070, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([131312, 0, 0, 0, (-131312), (-65656), 0, 0, 0, (-131312), 0, 0, 0, 0, (-131312), 0, (-131312), 0, 131312, 0, 0, 65656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([98484, 0, 0, 0, (-98484), (-49242), 0, 0, 0, (-98484), 0, 0, 0, 0, (-98484), 0, (-98484), 0, 98484, 0, 0, 49242, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([65656, 0, 0, 0, (-65656), (-32828), 0, 0, 0, (-65656), 0, 0, 0, 0, (-65656), 0, (-65656), 0, 65656, 0, 0, 32828, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([49242, 0, 0, 0, (-49242), (-24621), 0, 0, 0, (-49242), 0, 0, 1, 1, (-49242), 0, (-49242), 0, 49242, 0, 0, 24621, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m108_len4_tuples : List (List Nat) :=
  [
    [1, 54, 55, 106],
    [2, 54, 56, 104],
    [3, 54, 57, 102],
    [4, 54, 58, 100],
    [5, 54, 59, 98],
    [6, 54, 60, 96],
    [6, 54, 72, 84],
    [7, 54, 61, 94],
    [8, 54, 62, 92],
    [9, 54, 63, 90],
    [9, 54, 72, 81],
    [10, 54, 64, 88],
    [11, 54, 65, 86],
    [12, 54, 66, 84],
    [12, 54, 72, 78],
    [13, 54, 67, 82],
    [14, 54, 68, 80],
    [15, 54, 69, 78],
    [16, 54, 70, 76],
    [17, 54, 71, 74],
    [18, 54, 72, 72],
    [19, 54, 70, 73],
    [20, 54, 68, 74],
    [21, 54, 66, 75],
    [22, 54, 64, 76],
    [23, 54, 62, 77],
    [25, 54, 58, 79],
    [26, 54, 56, 80],
    [1, 37, 73, 105],
    [2, 38, 74, 102],
    [3, 39, 75, 99],
    [4, 40, 76, 96],
    [5, 41, 77, 93],
    [7, 43, 79, 87],
    [8, 44, 80, 84]
  ]

def cert_m108_len4_C : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, (-1), 0, 0, 1] : List Int),
    ([0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, (-1), 0, 0, 1] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, (-1), 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 1, 0, 0, 0, 0, 1, 0, (-1), (-1)] : List Int)
  ]

private theorem cert_m108_len4_p1 :
    certDimOk 108 18 35 cert_m108_len4_Ksat cert_m108_len4_Rsat cert_m108_len4_C = true := by decide

private theorem cert_m108_len4_p2 :
    certMinorOk 108 18 8208 cert_m108_len4_minorRows cert_m108_len4_minorCols cert_m108_len4_scaledInv = true := by decide

private theorem cert_m108_len4_p3 :
    certKerOk 108 cert_m108_len4_Ksat = true := by decide

private theorem cert_m108_len4_p4 :
    certSatOk 35 cert_m108_len4_Ksat cert_m108_len4_Rsat = true := by decide

private theorem cert_m108_len4_p5 :
    certTupsOk 108 4 cert_m108_len4_tuples = true := by decide

private theorem cert_m108_len4_p6 :
    certSpanOk 108 1 cert_m108_len4_Ksat cert_m108_len4_tuples cert_m108_len4_C = true := by decide

theorem hodge_cert_m108_len4_verified :
    checkFullUnimodularCert 108 1 4 18 35 8208
      cert_m108_len4_minorRows cert_m108_len4_minorCols cert_m108_len4_scaledInv
      cert_m108_len4_Ksat cert_m108_len4_Rsat cert_m108_len4_tuples cert_m108_len4_C = true :=
  checkFullUnimodularCert_of_parts _ _ _ _ _ _
    cert_m108_len4_p1 cert_m108_len4_p2 cert_m108_len4_p3 cert_m108_len4_p4 cert_m108_len4_p5 cert_m108_len4_p6

/-! === Complete Unimodular Fermat Certificate: m110_len6 (m=110, k=1, M=110, maxLen=6) === -/

def cert_m110_len6_minorRows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def cert_m110_len6_minorCols : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21]
def cert_m110_len6_scaledInv : List (List Int) :=
  [
    ([(-9), 13, (-3), (-1), (-2), (-8), (-6), 6, (-12), 2, (-6), (-4), 7, (-6), (-9), (-2), 2, (-1), (-4), 3] : List Int),
    ([22, (-34), 4, (-2), (-4), 4, 8, (-18), 16, (-6), 8, 2, (-16), 18, 12, 6, (-6), (-2), 12, (-4)] : List Int),
    ([13, (-21), 1, (-3), (-1), 1, 7, (-7), 9, 1, 7, 3, (-9), 7, 3, (-1), (-9), (-3), 3, (-1)] : List Int),
    ([(-18), 26, (-6), (-2), 1, (-1), (-7), 17, (-9), 9, (-7), (-3), 14, (-17), (-8), 1, 9, 8, (-13), 6] : List Int),
    ([3, (-11), 1, (-3), 4, 6, 2, (-2), 4, (-4), 2, (-2), 1, 2, 3, 4, (-4), (-3), (-2), (-1)] : List Int),
    ([(-3), 1, (-1), 3, 6, 4, (-2), 2, (-4), (-6), (-2), 2, (-1), (-2), (-3), (-4), 4, 3, 2, 1] : List Int),
    ([(-14), 18, (-8), 4, 3, (-3), (-11), 11, (-7), 7, (-1), 1, 12, (-11), (-4), 3, 7, 4, (-9), (-2)] : List Int),
    ([3, (-11), 1, 7, 4, (-4), 2, (-2), 4, (-4), 2, (-2), 1, 2, 3, (-6), (-4), (-3), 8, (-1)] : List Int),
    ([15, (-25), 5, 5, 0, 0, 10, (-10), 10, (-10), 0, 0, (-15), 10, 5, 0, 0, (-5), 10, (-5)] : List Int),
    ([(-15), 25, (-5), 5, (-5), (-5), (-5), 15, (-15), 5, (-5), 5, 5, (-5), (-5), (-5), 5, 5, (-5), 5] : List Int),
    ([(-1), (-3), 3, 1, (-3), 3, 1, (-1), (-3), 3, 1, (-1), 3, 1, (-1), (-3), 3, 1, (-1), (-3)] : List Int),
    ([4, (-8), 8, (-4), (-3), 3, 1, (-11), 7, 3, 1, (-1), (-2), 1, 4, 7, (-7), (-4), (-1), 2] : List Int),
    ([(-7), 9, 1, (-3), (-1), 1, (-3), 3, (-1), 1, (-3), 3, 1, (-3), 3, (-1), 1, 7, (-7), (-1)] : List Int),
    ([(-5), 5, 5, (-5), 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, (-5), 0, 0, (-5), 0, 5] : List Int),
    ([2, (-4), 4, (-2), 1, (-1), 3, (-3), 1, (-1), 3, (-3), (-6), 3, 2, 1, (-1), (-2), 7, (-4)] : List Int),
    ([3, (-1), 1, (-3), (-1), 1, 7, (-7), (-1), 1, (-3), 3, (-9), 7, 3, (-1), 1, (-3), 3, (-1)] : List Int),
    ([(-10), 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, (-10), 0, 0, 0, 0, 0, 0] : List Int),
    ([(-9), 13, (-3), (-1), (-2), 2, (-6), 6, (-2), 2, 4, (-4), 7, (-6), 1, (-2), 2, (-1), (-4), 3] : List Int),
    ([(-2), 4, (-4), 2, (-1), 1, (-3), 3, (-1), 1, (-3), 3, (-4), 7, (-2), (-1), 1, 2, 3, (-6)] : List Int),
    ([(-2), 4, (-4), 2, 4, (-4), 2, (-2), 4, (-4), 2, (-2), (-4), 2, (-2), 4, (-4), 2, (-2), 4] : List Int)
  ]

def cert_m110_len6_Ksat : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)] : List Int),
    ([0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m110_len6_Rsat : List (List Int) :=
  [
    ([0, 0, 475092, (-15851471798), 0, 0, (-15851471798), 475092, 475092, 15851471798, 475092, 31702943596, (-475092), (-475092), (-15850996706), (-15851471798), 0, 15851946890, 15850996706, (-15850996706), 15850996706, 475092, (-15850996706), 475092, 0, 0, 31702943596, 15851471798, 15851946890, 15851471798, (-15851471798), (-475092), 0, 475092] : List Int),
    ([0, 0, 475092, (-15851471798), 0, 0, (-15851471798), 475092, 475092, 15851471798, 475092, 31702943596, (-475092), (-475092), (-15850996706), (-15851471798), 0, 15851946890, 15850996706, (-15850996706), 15850996706, 475092, (-15850996706), 475092, 0, 0, 31702943596, 15851471798, 15851946890, 15851471798, (-15851471798), (-475092), 0, 475092] : List Int),
    ([0, 0, 459695, (-15337767136), 0, 0, (-15337767136), 459695, 459695, 15337767136, 459695, 30675534272, (-459695), (-459695), (-15337307440), (-15337767136), 0, 15338226831, 15337307440, (-15337307440), 15337307441, 459695, (-15337307440), 459695, 0, 0, 30675534272, 15337767136, 15338226831, 15337767136, (-15337767136), (-459695), 0, 459695] : List Int),
    ([0, 0, 457496, (-15264380380), 0, 0, (-15264380380), 457496, 457496, 15264380380, 457496, 30528760760, (-457496), (-457496), (-15263922884), (-15264380380), 0, 15264837876, 15263922884, (-15263922883), 15263922884, 457496, (-15263922884), 457496, 0, 0, 30528760760, 15264380380, 15264837876, 15264380380, (-15264380380), (-457496), 0, 457496] : List Int),
    ([0, 0, 448698, (-14970834671), 0, 0, (-14970834671), 448698, 448698, 14970834671, 448698, 29941669342, (-448698), (-448698), (-14970385973), (-14970834671), 0, 14971283369, 14970385973, (-14970385973), 14970385973, 448698, (-14970385973), 448698, 0, 0, 29941669342, 14970834671, 14971283369, 14970834671, (-14970834671), (-448698), 0, 448698] : List Int),
    ([0, 0, 435501, (-14530515888), 0, 0, (-14530515888), 435501, 435501, 14530515888, 435501, 29061031776, (-435501), (-435501), (-14530080387), (-14530515888), 0, 14530951389, 14530080387, (-14530080387), 14530080387, 435501, (-14530080387), 435501, 0, 0, 29061031776, 14530515888, 14530951389, 14530515888, (-14530515888), (-435501), 0, 435501] : List Int),
    ([0, 0, 431102, (-14383743253), 0, 0, (-14383743253), 431102, 431102, 14383743253, 431102, 28767486506, (-431102), (-431102), (-14383312150), (-14383743253), 0, 14384174355, 14383312151, (-14383312151), 14383312151, 431102, (-14383312151), 431102, 0, 0, 28767486506, 14383743253, 14384174355, 14383743253, (-14383743253), (-431102), 0, 431102] : List Int),
    ([0, 0, 422304, (-14090197105), 0, 0, (-14090197105), 422304, 422304, 14090197105, 422304, 28180394210, (-422304), (-422304), (-14089774801), (-14090197105), 0, 14090619409, 14089774801, (-14089774801), 14089774801, 422304, (-14089774801), 422304, 0, 0, 28180394210, 14090197105, 14090619409, 14090197105, (-14090197105), (-422304), 0, 422304] : List Int),
    ([0, 0, 409107, (-13649878761), 0, 0, (-13649878761), 409107, 409107, 13649878761, 409107, 27299757522, (-409107), (-409107), (-13649469654), (-13649878761), 0, 13650287868, 13649469654, (-13649469654), 13649469654, 409107, (-13649469654), 409107, 0, 0, 27299757522, 13649878761, 13650287868, 13649878761, (-13649878761), (-409107), 0, 409107] : List Int),
    ([0, 0, 404708, (-13503105687), 0, 0, (-13503105687), 404708, 404708, 13503105687, 404708, 27006211374, (-404708), (-404708), (-13502700979), (-13503105687), 0, 13503510395, 13502700979, (-13502700979), 13502700979, 404708, (-13502700979), 404708, 0, 0, 27006211374, 13503105687, 13503510395, 13503105687, (-13503105686), (-404708), 0, 404708] : List Int),
    ([0, 0, 395910, (-13209559978), 0, 0, (-13209559978), 395910, 395910, 13209559978, 395910, 26419119956, (-395910), (-395910), (-13209164068), (-13209559978), 0, 13209955888, 13209164068, (-13209164068), 13209164068, 395910, (-13209164068), 395910, 0, 0, 26419119956, 13209559978, 13209955888, 13209559978, (-13209559978), (-395910), 0, 395910] : List Int),
    ([0, 0, 382713, (-12769241195), 0, 0, (-12769241195), 382713, 382713, 12769241195, 382713, 25538482390, (-382713), (-382713), (-12768858482), (-12769241195), 0, 12769623908, 12768858482, (-12768858482), 12768858482, 382713, (-12768858482), 382713, 0, 0, 25538482390, 12769241195, 12769623908, 12769241195, (-12769241195), (-382713), 0, 382713] : List Int),
    ([0, 0, 373915, (-12475695486), 0, 0, (-12475695486), 373915, 373915, 12475695486, 373915, 24951390972, (-373915), (-373915), (-12475321571), (-12475695486), 0, 12476069401, 12475321571, (-12475321571), 12475321571, 373915, (-12475321571), 373915, 0, 0, 24951390972, 12475695486, 12476069401, 12475695486, (-12475695486), (-373915), 0, 373915] : List Int),
    ([0, 0, 369516, (-12328922851), 0, 0, (-12328922851), 369516, 369516, 12328922851, 369516, 24657845702, (-369516), (-369516), (-12328553335), (-12328922851), 0, 12329292367, 12328553335, (-12328553335), 12328553335, 369516, (-12328553335), 369516, 0, 0, 24657845702, 12328922851, 12329292367, 12328922851, (-12328922851), (-369516), 0, 369516] : List Int),
    ([0, 0, 360718, (-12035376703), 0, 0, (-12035376703), 360718, 360718, 12035376703, 360718, 24070753406, (-360718), (-360718), (-12035015985), (-12035376703), 0, 12035737421, 12035015985, (-12035015985), 12035015985, 360718, (-12035015985), 360718, 0, 0, 24070753406, 12035376703, 12035737421, 12035376703, (-12035376703), (-360718), 0, 360718] : List Int),
    ([0, 0, 347521, (-11595058359), 0, 0, (-11595058359), 347521, 347521, 11595058359, 347521, 23190116718, (-347521), (-347521), (-11594710838), (-11595058359), 0, 11595405880, 11594710838, (-11594710838), 11594710839, 347521, (-11594710838), 347521, 0, 0, 23190116718, 11595058359, 11595405880, 11595058359, (-11595058359), (-347521), 0, 347521] : List Int),
    ([0, 0, 338723, (-11301512211), 0, 0, (-11301512211), 338723, 338723, 11301512211, 338723, 22603024422, (-338723), (-338723), (-11301173488), (-11301512211), 0, 11301850934, 11301173488, (-11301173488), 11301173488, 338723, (-11301173488), 338723, 0, 0, 22603024422, 11301512211, 11301850934, 11301512211, (-11301512211), (-338723), 0, 338723] : List Int),
    ([0, 0, 325526, (-10861193867), 0, 0, (-10861193867), 325526, 325526, 10861193867, 325526, 21722387734, (-325526), (-325526), (-10860868341), (-10861193867), 0, 10861519393, 10860868341, (-10860868341), 10860868341, 325526, (-10860868341), 325526, 1, 0, 21722387734, 10861193867, 10861519393, 10861193867, (-10861193867), (-325526), 0, 325526] : List Int),
    ([0, 0, 321127, (-10714420793), 0, 0, (-10714420793), 321127, 321127, 10714420793, 321127, 21428841586, (-321127), (-321127), (-10714099666), (-10714420793), 0, 10714741920, 10714099666, (-10714099666), 10714099666, 321127, (-10714099666), 321127, 0, 0, 21428841586, 10714420793, 10714741920, 10714420793, (-10714420793), (-321127), 0, 321127] : List Int),
    ([0, 0, 316728, (-10567647719), 0, 0, (-10567647719), 316728, 316728, 10567647719, 316728, 21135295438, (-316728), (-316728), (-10567330991), (-10567647719), 0, 10567964447, 10567330991, (-10567330991), 10567330991, 316728, (-10567330991), 316728, 0, 0, 21135295438, 10567647719, 10567964447, 10567647719, (-10567647718), (-316728), 0, 316729] : List Int),
    ([0, 0, 303531, (-10127329156), 0, 0, (-10127329156), 303531, 303531, 10127329156, 303531, 20254658312, (-303531), (-303531), (-10127025625), (-10127329156), 0, 10127632687, 10127025625, (-10127025625), 10127025625, 303531, (-10127025625), 303531, 0, 0, 20254658312, 10127329156, 10127632687, 10127329156, (-10127329156), (-303531), 0, 303531] : List Int),
    ([1, 0, 299132, (-9980556301), 0, 0, (-9980556301), 299132, 299132, 9980556301, 299132, 19961112602, (-299132), (-299132), (-9980257169), (-9980556301), 0, 9980855433, 9980257169, (-9980257169), 9980257169, 299132, (-9980257169), 299132, 0, 0, 19961112602, 9980556301, 9980855433, 9980556301, (-9980556301), (-299132), 0, 299132] : List Int),
    ([0, 0, 292534, (-9760396910), 0, 0, (-9760396910), 292534, 292534, 9760396910, 292534, 19520793820, (-292534), (-292534), (-9760104376), (-9760396910), 0, 9760689444, 9760104376, (-9760104376), 9760104376, 292534, (-9760104376), 292534, 0, 0, 19520793820, 9760396910, 9760689444, 9760396910, (-9760396910), (-292534), 0, 292534] : List Int),
    ([0, 0, 279336, (-9320078346), 0, 0, (-9320078346), 279336, 279336, 9320078346, 279337, 18640156692, (-279336), (-279336), (-9319799010), (-9320078346), 0, 9320357682, 9319799010, (-9319799010), 9319799010, 279336, (-9319799010), 279336, 0, 0, 18640156692, 9320078346, 9320357682, 9320078346, (-9320078345), (-279337), 0, 279337] : List Int),
    ([0, (-1), 270539, (-9026532637), 0, 0, (-9026532637), 270539, 270539, 9026532638, 270539, 18053065275, (-270539), (-270539), (-9026262099), (-9026532637), 0, 9026803176, 9026262099, (-9026262099), 9026262098, 270539, (-9026262099), 270539, 0, 0, 18053065275, 9026532638, 9026803176, 9026532637, (-9026532637), (-270539), 0, 270539] : List Int),
    ([0, 0, 257342, (-8586213853), 0, 0, (-8586213854), 257341, 257341, 8586213854, 257342, 17172427708, (-257342), (-257342), (-8585956512), (-8586213854), 0, 8586471195, 8585956512, (-8585956512), 8585956512, 257342, (-8585956512), 257342, 0, 0, 17172427708, 8586213854, 8586471195, 8586213854, (-8586213853), (-257342), 0, 257342] : List Int),
    ([0, 0, 246344, (-8219281828), 0, 0, (-8219281828), 246344, 246344, 8219281828, 246344, 16438563655, (-246344), (-246344), (-8219035484), (-8219281827), (-1), 8219528171, 8219035484, (-8219035484), 8219035484, 246344, (-8219035484), 246344, 0, 0, 16438563655, 8219281828, 8219528172, 8219281828, (-8219281828), (-246344), 0, 246344] : List Int),
    ([0, 0, 246344, (-8219281828), 0, 0, (-8219281828), 246344, 246344, 8219281828, 246344, 16438563655, (-246344), (-246344), (-8219035484), (-8219281827), 0, 8219528172, 8219035484, (-8219035484), 8219035484, 246344, (-8219035484), 246344, 0, 0, 16438563655, 8219281828, 8219528172, 8219281828, (-8219281828), (-246344), 0, 246344] : List Int),
    ([0, 0, 233148, (-7778962605), 0, 0, (-7778962606), 233147, 233147, 7778962606, 233148, 15557925212, (-233147), (-233147), (-7778729459), (-7778962606), 0, 7779195753, 7778729459, (-7778729459), 7778729458, 233148, (-7778729459), 233148, 0, 0, 15557925212, 7778962606, 7779195753, 7778962606, (-7778962605), (-233148), 0, 233148] : List Int),
    ([0, 0, 226549, (-7558803653), 0, 0, (-7558803653), 226549, 226549, 7558803654, 226549, 15117607307, (-226549), (-226549), (-7558577105), (-7558803653), 0, 7559030202, 7558577105, (-7558577105), 7558577104, 226549, (-7558577105), 226549, 0, 0, 15117607307, 7558803654, 7559030202, 7558803653, (-7558803653), (-226549), 0, 226549] : List Int),
    ([0, 0, 217751, (-7265257944), 0, 0, (-7265257944), 217750, 217750, 7265257944, 217751, 14530515888, (-217750), (-217750), (-7265040194), (-7265257944), 0, 7265475694, 7265040194, (-7265040194), 7265040194, 217750, (-7265040194), 217750, 0, 0, 14530515888, 7265257944, 7265475694, 7265257944, (-7265257943), (-217751), 0, 217751] : List Int),
    ([0, 0, 208953, (-6971712015), 0, 0, (-6971712016), 208953, 208953, 6971712016, 208953, 13943424032, (-208953), (-208953), (-6971503063), (-6971712016), 0, 6971920969, 6971503063, (-6971503063), 6971503063, 208953, (-6971503063), 208953, 0, 0, 13943424032, 6971712016, 6971920969, 6971712016, (-6971712016), (-208953), 0, 208953] : List Int),
    ([1, 0, 202354, (-6751552624), 1, 0, (-6751552624), 202354, 202354, 6751552624, 202354, 13503105248, (-202354), (-202354), (-6751350270), (-6751552624), 0, 6751754978, 6751350270, (-6751350270), 6751350270, 202354, (-6751350270), 202354, 0, 0, 13503105248, 6751552624, 6751754978, 6751552624, (-6751552624), (-202354), 0, 202354] : List Int),
    ([0, 0, 186958, (-6237847523), 0, 0, (-6237847524), 186958, 186958, 6237847524, 186958, 12475695048, (-186958), (-186958), (-6237660566), (-6237847524), 0, 6238034481, 6237660566, (-6237660566), 6237660566, 186958, (-6237660566), 186958, 0, 0, 12475695048, 6237847524, 6238034481, 6237847524, (-6237847523), (-186958), 0, 186958] : List Int),
    ([0, 0, 182559, (-6091074669), 0, 0, (-6091074669), 182559, 182559, 6091074669, 182559, 12182149339, (-182559), (-182559), (-6090892111), (-6091074669), 0, 6091257228, 6090892111, (-6090892111), 6090892110, 182559, (-6090892111), 182559, 0, 0, 12182149339, 6091074670, 6091257228, 6091074669, (-6091074668), (-182559), (-1), 182560] : List Int),
    ([0, 0, 169362, (-5650756105), 0, 1, (-5650756105), 169362, 169362, 5650756106, 169362, 11301512212, (-169362), (-169362), (-5650586744), (-5650756106), 0, 5650925467, 5650586744, (-5650586744), 5650586744, 169362, (-5650586744), 169362, 0, 0, 11301512212, 5650756106, 5650925467, 5650756106, (-5650756105), (-169362), 0, 169362] : List Int),
    ([0, 0, 156164, (-5210437762), 0, (-1), (-5210437762), 156164, 156164, 5210437761, 156164, 10420875522, (-156164), (-156164), (-5210281597), (-5210437761), 0, 5210593926, 5210281597, (-5210281597), 5210281597, 156164, (-5210281597), 156164, 1, 1, 10420875522, 5210437761, 5210593926, 5210437761, (-5210437762), (-156164), 0, 156164] : List Int),
    ([0, 0, 151765, (-5063664688), 0, 0, (-5063664688), 151765, 151765, 5063664687, 151765, 10127329374, (-151765), (-151765), (-5063512922), (-5063664687), 0, 5063816453, 5063512922, (-5063512922), 5063512922, 151765, (-5063512922), 151765, 0, 0, 10127329374, 5063664687, 5063816453, 5063664687, (-5063664688), (-151765), 0, 151765] : List Int),
    ([0, 0, 138568, (-4623346344), 0, 0, (-4623346343), 138568, 138568, 4623346343, 138568, 9246692686, (-138568), (-138568), (-4623207775), (-4623346343), 0, 4623484911, 4623207775, (-4623207775), 4623207776, 138567, (-4623207775), 138568, 0, 0, 9246692686, 4623346343, 4623484911, 4623346343, (-4623346343), (-138568), 0, 138568] : List Int),
    ([0, 0, 134169, (-4476573050), 0, 0, (-4476573050), 134169, 134169, 4476573050, 134169, 8953146099, (-134169), (-134169), (-4476438880), (-4476573050), 0, 4476707219, 4476438880, (-4476438880), 4476438881, 134169, (-4476438880), 134169, 0, 0, 8953146099, 4476573049, 4476707219, 4476573050, (-4476573050), (-134169), 0, 134169] : List Int),
    ([0, 0, 123172, (-4109641023), 0, 0, (-4109641023), 123172, 123172, 4109641023, 123172, 8219282047, (-123172), (-123172), (-4109517851), (-4109641023), 0, 4109764195, 4109517851, (-4109517851), 4109517851, 123172, (-4109517851), 123172, 0, 0, 8219282047, 4109641023, 4109764195, 4109641023, (-4109641023), (-123172), 0, 123172] : List Int),
    ([0, 0, 116573, (-3889481633), 0, 0, (-3889481632), 116574, 116573, 3889481632, 116573, 7778963264, (-116573), (-116573), (-3889365059), (-3889481632), 0, 3889598206, 3889365059, (-3889365059), 3889365059, 116573, (-3889365059), 116573, 0, 0, 7778963264, 3889481632, 3889598206, 3889481632, (-3889481633), (-116573), 0, 116573] : List Int),
    ([0, 0, 103377, (-3449162849), 0, 0, (-3449162849), 103377, 103377, 3449162849, 103377, 6898325698, (-103377), (-103377), (-3449059472), (-3449162849), 0, 3449266226, 3449059472, (-3449059472), 3449059472, 103377, (-3449059472), 103377, 0, 0, 6898325698, 3449162849, 3449266226, 3449162849, (-3449162850), (-103376), 0, 103376] : List Int),
    ([0, 0, 96778, (-3229003677), 0, 0, (-3229003677), 96778, 96778, 3229003677, 96778, 6458007354, (-96778), (-96778), (-3228906899), (-3229003677), 0, 3229100455, 3228906899, (-3228906899), 3228906899, 96778, (-3228906899), 96778, 0, 0, 6458007354, 3229003677, 3229100455, 3229003677, (-3229003677), (-96778), 0, 96778] : List Int),
    ([0, 0, 87980, (-2935457968), 0, 0, (-2935457968), 87980, 87980, 2935457968, 87980, 5870915936, (-87980), (-87980), (-2935369988), (-2935457968), 0, 2935545948, 2935369988, (-2935369988), 2935369988, 87980, (-2935369988), 87980, 0, 0, 5870915936, 2935457968, 2935545948, 2935457968, (-2935457968), (-87980), 0, 87980] : List Int),
    ([0, 0, 83581, (-2788684894), 0, 0, (-2788684894), 83581, 83581, 2788684894, 83581, 5577369788, (-83581), (-83581), (-2788601313), (-2788684894), 0, 2788768475, 2788601313, (-2788601313), 2788601313, 83581, (-2788601313), 83581, 0, 0, 5577369788, 2788684894, 2788768475, 2788684894, (-2788684894), (-83581), 0, 83581] : List Int),
    ([0, 0, 74783, (-2495138746), 0, 0, (-2495138746), 74783, 74783, 2495138746, 74783, 4990277492, (-74783), (-74783), (-2495063963), (-2495138746), 0, 2495213529, 2495063963, (-2495063963), 2495063963, 74783, (-2495063963), 74783, 0, 0, 4990277492, 2495138746, 2495213529, 2495138746, (-2495138746), (-74783), 0, 74783] : List Int),
    ([0, 0, 61586, (-2054820402), 0, 0, (-2054820402), 61586, 61586, 2054820402, 61586, 4109640804, (-61586), (-61586), (-2054758816), (-2054820402), 0, 2054881988, 2054758816, (-2054758816), 2054758816, 61586, (-2054758816), 61586, 0, 0, 4109640804, 2054820402, 2054881988, 2054820402, (-2054820402), (-61586), 0, 61586] : List Int),
    ([0, 0, 52788, (-1761274693), 0, 0, (-1761274693), 52788, 52788, 1761274693, 52788, 3522549387, (-52788), (-52788), (-1761221905), (-1761274693), 0, 1761327481, 1761221905, (-1761221905), 1761221905, 52788, (-1761221905), 52788, 0, 0, 3522549386, 1761274693, 1761327481, 1761274693, (-1761274693), (-52788), 0, 52788] : List Int),
    ([0, 0, 43990, (-1467728984), 0, 0, (-1467728984), 43990, 43990, 1467728984, 43990, 2935457968, (-43990), (-43990), (-1467684994), (-1467728984), 0, 1467772974, 1467684994, (-1467684994), 1467684994, 43990, (-1467684994), 43990, 0, 0, 2935457968, 1467728984, 1467772974, 1467728984, (-1467728984), (-43990), 0, 43990] : List Int),
    ([0, 0, 35192, (-1174183275), 0, 0, (-1174183275), 35192, 35192, 1174183275, 35192, 2348366550, (-35192), (-35192), (-1174148083), (-1174183275), 0, 1174218467, 1174148083, (-1174148083), 1174148083, 35192, (-1174148083), 35192, 0, 0, 2348366550, 1174183275, 1174218467, 1174183275, (-1174183275), (-35192), 0, 35192] : List Int),
    ([0, 0, 24194, (-807251248), 0, 0, (-807251248), 24194, 24194, 807251248, 24194, 1614502496, (-24194), (-24195), (-807227053), (-807251248), 0, 807275442, 807227053, (-807227053), 807227054, 24194, (-807227053), 24194, 0, 0, 1614502496, 807251248, 807275442, 807251248, (-807251248), (-24194), 0, 24194] : List Int),
    ([0, 0, 17596, (-587091418), 0, 0, (-587091418), 17596, 17596, 587091418, 17596, 1174182836, (-17596), (-17596), (-587073822), (-587091418), 0, 587109014, 587073823, (-587073823), 587073822, 17596, (-587073822), 17596, 0, 0, 1174182836, 587091418, 587109014, 587091418, (-587091418), (-17596), 0, 17596] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m110_len6_tuples : List (List Nat) :=
  [
    [1, 55, 56, 108],
    [2, 55, 57, 106],
    [3, 55, 58, 104],
    [4, 55, 59, 102],
    [5, 55, 60, 100],
    [6, 55, 61, 98],
    [7, 55, 62, 96],
    [8, 55, 63, 94],
    [9, 55, 64, 92],
    [10, 55, 65, 90],
    [11, 55, 66, 88],
    [12, 55, 67, 86],
    [13, 55, 68, 84],
    [14, 55, 69, 82],
    [15, 55, 70, 80],
    [16, 55, 71, 78],
    [17, 55, 72, 76],
    [18, 55, 73, 74],
    [19, 55, 72, 74],
    [20, 55, 70, 75],
    [21, 55, 68, 76],
    [22, 55, 66, 77],
    [23, 55, 64, 78],
    [24, 55, 62, 79],
    [25, 55, 60, 80],
    [26, 55, 58, 81],
    [27, 55, 56, 82],
    [1, 31, 55, 71, 81, 91],
    [3, 23, 53, 55, 93, 103],
    [9, 49, 55, 59, 69, 89],
    [1, 23, 45, 67, 89, 105],
    [2, 24, 46, 68, 90, 100],
    [3, 25, 47, 69, 91, 95],
    [5, 27, 49, 71, 85, 93]
  ]

def cert_m110_len6_C : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([(-1), 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0] : List Int),
    ([1, 0, 0, 0, (-2), 1, 0, 0, 0, (-1), 0, 1, 0, 0, 0, (-1), 1, 0, 0, 0, (-1), 0, 1, 0, 1, 0, (-1), 0, 0, 0, (-1), 1, 0, 1] : List Int),
    ([0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

private theorem cert_m110_len6_p1 :
    certDimOk 110 20 34 cert_m110_len6_Ksat cert_m110_len6_Rsat cert_m110_len6_C = true := by decide

private theorem cert_m110_len6_p2 :
    certMinorOk 110 20 2200 cert_m110_len6_minorRows cert_m110_len6_minorCols cert_m110_len6_scaledInv = true := by decide

private theorem cert_m110_len6_p3 :
    certKerOk 110 cert_m110_len6_Ksat = true := by decide

private theorem cert_m110_len6_p4 :
    certSatOk 34 cert_m110_len6_Ksat cert_m110_len6_Rsat = true := by decide

private theorem cert_m110_len6_p5 :
    certTupsOk 110 6 cert_m110_len6_tuples = true := by decide

private theorem cert_m110_len6_p6 :
    certSpanOk 110 1 cert_m110_len6_Ksat cert_m110_len6_tuples cert_m110_len6_C = true := by decide

theorem hodge_cert_m110_len6_verified :
    checkFullUnimodularCert 110 1 6 20 34 2200
      cert_m110_len6_minorRows cert_m110_len6_minorCols cert_m110_len6_scaledInv
      cert_m110_len6_Ksat cert_m110_len6_Rsat cert_m110_len6_tuples cert_m110_len6_C = true :=
  checkFullUnimodularCert_of_parts _ _ _ _ _ _
    cert_m110_len6_p1 cert_m110_len6_p2 cert_m110_len6_p3 cert_m110_len6_p4 cert_m110_len6_p5 cert_m110_len6_p6

/-! === Complete Unimodular Fermat Certificate: m114_len6 (m=114, k=1, M=114, maxLen=6) === -/

def cert_m114_len6_minorRows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
def cert_m114_len6_minorCols : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18]
def cert_m114_len6_scaledInv : List (List Int) :=
  [
    ([(-4), 16, (-13), (-5), (-1), (-11), (-17), (-1), 1, (-13), 7, (-13), (-11), (-7), 1, 5, (-17), 11] : List Int),
    ([2, (-8), 2, (-2), (-4), (-8), 4, (-4), (-14), 20, 10, 2, 10, 8, 4, 2, 22, (-10)] : List Int),
    ([4, (-16), 4, (-4), (-8), 2, 8, 10, 8, 4, 2, 4, 2, (-2), (-10), (-14), 8, (-2)] : List Int),
    ([(-6), (-12), 3, (-3), 3, 15, 15, 3, 15, (-15), (-21), 3, (-3), 3, (-3), 3, (-3), 3] : List Int),
    ([(-2), (-10), (-2), 2, 4, 8, 14, (-14), (-4), (-2), (-10), 16, 8, 10, (-4), (-2), (-4), (-8)] : List Int),
    ([(-6), 6, (-6), 6, 12, 6, (-12), (-6), 6, (-6), 6, (-6), (-12), (-6), 6, 12, (-12), 12] : List Int),
    ([(-4), (-2), (-4), 4, 8, (-2), (-8), 8, 10, (-4), (-2), (-4), (-2), 2, 10, (-4), (-8), 2] : List Int),
    ([(-2), 8, (-2), 2, 4, (-10), (-4), 4, (-4), (-2), 8, (-2), 8, (-8), (-4), (-2), (-4), 10] : List Int),
    ([(-2), (-10), 7, 11, (-5), (-1), 5, (-5), (-13), 7, (-1), 7, (-1), 1, 5, 7, 5, (-17)] : List Int),
    ([2, (-8), 11, 7, (-13), 1, (-5), 5, (-5), 11, 1, (-7), 1, (-1), (-5), (-7), 13, (-1)] : List Int),
    ([(-4), (-2), 5, (-5), (-1), 7, 1, (-1), 1, 5, (-11), 5, 7, (-7), 1, 5, 1, (-7)] : List Int),
    ([4, 2, 4, (-4), (-8), 2, (-10), 10, (-10), 4, 2, 4, 2, (-2), 8, (-14), 8, (-2)] : List Int),
    ([(-6), 6, 3, (-3), 3, (-3), (-3), 3, (-3), 3, 15, (-15), (-3), 3, (-3), 3, (-3), 3] : List Int),
    ([(-6), 6, 3, (-3), 3, (-3), 15, (-15), (-3), 3, (-3), 3, (-3), 3, (-3), 3, (-3), 3] : List Int),
    ([(-6), 6, 3, (-3), 3, (-3), (-3), 3, 15, (-15), (-3), 3, (-3), 3, (-3), 3, (-3), 3] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-18), 18, 0, 0, 0, 0, 0, 0, 18, (-18)] : List Int),
    ([(-6), 24, (-15), (-3), 3, (-3), (-3), 3, 15, (-15), (-3), 3, (-3), 3, (-3), 3, (-21), 21] : List Int),
    ([(-3), 3, (-3), 3, (-3), 3, 3, (-3), 3, (-3), 3, (-3), 3, (-3), 3, (-3), 3, (-3)] : List Int)
  ]

def cert_m114_len6_Ksat : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m114_len6_Rsat : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, (-1), 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 1, 0, 1, 0, (-2), (-2), 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), 0, 0, 0] : List Int),
    ([(-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, (-1), (-1), 0, 0, 0, 0, 0, 1, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([(-1), 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), (-1), (-1), 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, (-1), 1, (-1), 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 1, 0, 1, 0, (-1), (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 1, 1, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 1, 1, 0, 1, (-1), 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 1, 0, (-1), (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 1, (-1), (-2), 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, 0, (-1), (-1), (-1), 0, (-1), (-1), 1, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 1, 0, (-1), (-1), 1, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 1, 0, (-2), (-2), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, (-1), 0, (-1), 1, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m114_len6_tuples : List (List Nat) :=
  [
    [1, 57, 58, 112],
    [2, 57, 59, 110],
    [3, 57, 60, 108],
    [4, 57, 61, 106],
    [5, 57, 62, 104],
    [6, 57, 63, 102],
    [7, 57, 64, 100],
    [8, 57, 65, 98],
    [9, 57, 66, 96],
    [10, 57, 67, 94],
    [11, 57, 68, 92],
    [12, 57, 69, 90],
    [13, 57, 70, 88],
    [14, 57, 71, 86],
    [15, 57, 72, 84],
    [16, 57, 73, 82],
    [17, 57, 74, 80],
    [18, 57, 75, 78],
    [19, 57, 76, 76],
    [20, 57, 74, 77],
    [21, 57, 72, 78],
    [22, 57, 70, 79],
    [23, 57, 68, 80],
    [24, 57, 66, 81],
    [25, 57, 64, 82],
    [26, 57, 62, 83],
    [27, 57, 60, 84],
    [28, 57, 58, 85],
    [1, 39, 77, 111],
    [2, 40, 78, 108],
    [3, 41, 79, 105],
    [4, 42, 80, 102],
    [5, 43, 81, 99],
    [6, 44, 82, 96],
    [7, 45, 83, 93],
    [8, 46, 84, 90],
    [9, 47, 85, 87],
    [1, 7, 78, 79, 86, 91]
  ]

def cert_m114_len6_C : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 1, 0, (-1), 0, 0, 0, 1, (-1), 0, 0, 0, 1, 1, 0, 0, 1, 0, (-1), 0, 0, 0, (-1), 0, 0, (-1), 1, 1, (-1), 0, 0, 1, 0, 0, 0, (-1), 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), 0, 1, 0, (-1), 0, (-1), 1, 0, 1, 0, (-1), (-1), 0, 0, (-1), 0, 1, 1, 0, 0, 1, 0, (-1), 1, (-1), (-1), 1, 0, 0, (-1), 0, 1, 0, 1, 0] : List Int),
    ([(-1), 0, 1, 0, (-1), 0, 1, 0, 1, (-1), 0, 0, 0, 1, 1, 0, 0, 1, 0, (-1), (-1), 0, 0, (-1), 0, 1, (-1), 1, 1, (-1), 0, 0, 1, 0, (-1), 0, (-1), 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 1, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 1, 1, (-1), 0, 0, 0, 0, 0, 0, (-1), 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)] : List Int),
    ([1, 0, (-1), (-1), 1, 0, 0, 0, (-1), 1, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, (-1), 0, 0, (-1), 1, (-1), (-1), 1, 0, 1, 0, 0, 1, (-1), 1, (-1)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

private theorem cert_m114_len6_p1 :
    certDimOk 114 18 38 cert_m114_len6_Ksat cert_m114_len6_Rsat cert_m114_len6_C = true := by decide

private theorem cert_m114_len6_p2 :
    certMinorOk 114 18 4104 cert_m114_len6_minorRows cert_m114_len6_minorCols cert_m114_len6_scaledInv = true := by decide

private theorem cert_m114_len6_p3 :
    certKerOk 114 cert_m114_len6_Ksat = true := by decide

private theorem cert_m114_len6_p4 :
    certSatOk 38 cert_m114_len6_Ksat cert_m114_len6_Rsat = true := by decide

private theorem cert_m114_len6_p5 :
    certTupsOk 114 6 cert_m114_len6_tuples = true := by decide

private theorem cert_m114_len6_p6 :
    certSpanOk 114 1 cert_m114_len6_Ksat cert_m114_len6_tuples cert_m114_len6_C = true := by decide

theorem hodge_cert_m114_len6_verified :
    checkFullUnimodularCert 114 1 6 18 38 4104
      cert_m114_len6_minorRows cert_m114_len6_minorCols cert_m114_len6_scaledInv
      cert_m114_len6_Ksat cert_m114_len6_Rsat cert_m114_len6_tuples cert_m114_len6_C = true :=
  checkFullUnimodularCert_of_parts _ _ _ _ _ _
    cert_m114_len6_p1 cert_m114_len6_p2 cert_m114_len6_p3 cert_m114_len6_p4 cert_m114_len6_p5 cert_m114_len6_p6

/-! === Complete Unimodular Fermat Certificate: m120_len6 (m=120, k=1, M=120, maxLen=6) === -/

def cert_m120_len6_minorRows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def cert_m120_len6_minorCols : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17]
def cert_m120_len6_scaledInv : List (List Int) :=
  [
    ([(-1), (-1), (-1), 1, (-3), 1, (-3), (-1), (-1), (-3), 1, (-3), 1, (-1), (-1), (-1)] : List Int),
    ([1, (-1), (-1), (-1), 1, (-3), 1, (-1), 1, 3, (-1), 3, 1, 1, 1, 3] : List Int),
    ([(-1), (-1), 1, (-3), 1, (-1), 3, 1, 1, 3, (-1), 1, (-3), 1, (-1), (-1)] : List Int),
    ([0, (-2), 0, 0, 2, 0, 0, 4, (-2), (-2), 2, (-4), 2, (-2), 4, (-2)] : List Int),
    ([(-1), (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), (-1)] : List Int),
    ([0, 0, 2, 0, 4, (-2), (-6), 2, (-2), 2, 2, (-4), 4, (-6), 4, 0] : List Int),
    ([(-1), (-1), 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1)] : List Int),
    ([(-1), 1, 1, 1, (-1), (-1), (-1), 1, (-1), 1, 1, 1, (-1), (-1), (-1), 1] : List Int),
    ([(-3), 1, 3, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1), 3, 1, (-3)] : List Int),
    ([(-1), 1, 3, (-3), (-1), 1, 1, (-1), 1, (-1), (-1), 1, (-1), 1, (-1), 1] : List Int),
    ([(-3), 1, 1, (-1), (-1), 3, (-1), 1, 1, (-1), 3, (-1), (-1), 1, 1, (-3)] : List Int),
    ([0, 2, (-2), 0, (-2), 2, 2, (-2), 0, 0, (-4), 4, (-2), 4, (-4), 2] : List Int),
    ([1, 1, (-1), (-1), 3, (-3), 1, (-1), (-1), 1, (-3), 3, (-1), (-1), 1, 1] : List Int),
    ([(-1), 1, (-1), 1, (-1), 1, 1, (-1), 1, (-1), 3, (-3), (-1), 1, (-1), 1] : List Int),
    ([1, 1, (-3), 3, (-1), (-1), (-1), 1, 1, (-1), (-1), (-1), 3, (-3), 1, 1] : List Int),
    ([1, (-1), (-3), 3, (-3), 3, 3, (-3), 3, (-3), (-3), 3, (-3), 3, (-3), 3] : List Int)
  ]

def cert_m120_len6_Ksat : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m120_len6_Rsat : List (List Int) :=
  [
    ([0, 16286, (-16286), 32572, (-32572), 0, 0, 0, 0, 0, 0, 0, 0, (-16286), (-16286), 0, 0, 0, 16286, 0, 0, 0, 0, 0, 16286, 0, 32572, 0, (-16286), 0, 0, (-32572), 0, 0, (-16286), 0, 0, 32572, 0, (-32572), 0, (-16286), 16286] : List Int),
    ([0, 16286, (-16286), 32572, (-32572), 0, 0, 0, 0, 0, 0, 0, 0, (-16286), (-16286), 0, 0, 0, 16286, 0, 0, 0, 0, 0, 16286, 0, 32572, 0, (-16286), 0, 0, (-32572), 0, 0, (-16286), 0, 0, 32572, 0, (-32572), 0, (-16286), 16286] : List Int),
    ([0, 16286, (-16286), 32572, (-32572), 0, 0, 0, 0, 0, 0, 0, 0, (-16286), (-16286), 0, 0, 0, 16286, 0, 0, 0, 0, 0, 16286, 0, 32572, 0, (-16286), 0, 0, (-32572), 0, 0, (-16286), 0, 0, 32572, 0, (-32572), 0, (-16286), 16286] : List Int),
    ([0, 15807, (-15807), 31614, (-31614), 0, 0, 0, 0, 0, 1, 0, 0, (-15807), (-15807), 0, 0, 0, 15807, 0, 0, 0, 0, 0, 15806, 0, 31614, 0, (-15807), 0, 0, (-31614), 0, 0, (-15807), 0, 0, 31614, 0, (-31614), 0, (-15807), 15807] : List Int),
    ([0, 15807, (-15807), 31614, (-31614), 0, 0, 0, 0, 0, 0, 0, 0, (-15807), (-15807), 0, 0, 0, 15808, 0, 1, 0, 1, 0, 15807, 0, 31614, 0, (-15807), 0, 0, (-31614), 0, 0, (-15807), 0, 0, 31614, 0, (-31614), 0, (-15807), 15807] : List Int),
    ([0, 15328, (-15328), 30656, (-30656), 0, 0, 0, 0, 0, 0, 0, 0, (-15328), (-15328), 0, 0, 0, 15328, 0, 0, 0, 0, 0, 15328, 0, 30656, 0, (-15328), 0, 0, (-30656), 0, 0, (-15328), 0, 0, 30656, 0, (-30656), 0, (-15328), 15328] : List Int),
    ([0, 14849, (-14849), 29698, (-29698), 0, 0, 0, 0, 0, 0, 0, 0, (-14849), (-14849), 0, 0, 0, 14849, 0, 0, 0, 0, 0, 14849, 0, 29698, 0, (-14849), 0, 0, (-29698), 0, 0, (-14849), 0, 0, 29698, 0, (-29698), 0, (-14849), 14849] : List Int),
    ([0, 14849, (-14849), 29698, (-29698), 0, 0, 0, 0, 0, 0, 0, 0, (-14849), (-14849), 0, 0, 0, 14849, 0, 0, 0, 0, 0, 14849, 0, 29698, 0, (-14849), 0, 0, (-29698), 0, 0, (-14849), 0, 0, 29698, 0, (-29698), 0, (-14849), 14849] : List Int),
    ([0, 14370, (-14370), 28740, (-28740), 0, 0, 0, 0, 0, 0, 0, 0, (-14370), (-14370), 0, 0, 0, 14370, 0, 0, 0, 0, 0, 14370, 0, 28740, 0, (-14370), 0, 0, (-28740), 0, 0, (-14370), 0, 0, 28740, 0, (-28740), 0, (-14370), 14370] : List Int),
    ([0, 14370, (-14370), 28740, (-28740), 0, 0, 0, 0, 0, 0, 0, 0, (-14370), (-14370), 0, 0, 0, 14370, 0, 0, 0, 0, 0, 14370, 0, 28740, 0, (-14370), 0, 0, (-28740), 0, 0, (-14370), 0, 0, 28740, 0, (-28740), 0, (-14370), 14370] : List Int),
    ([0, 13891, (-13891), 27782, (-27782), 0, 0, 0, 0, 0, 0, 0, 0, (-13891), (-13891), 0, 0, 0, 13891, 0, 0, 0, 0, 0, 13891, 0, 27782, 0, (-13891), 0, 0, (-27782), 0, 0, (-13891), 0, 0, 27782, 0, (-27782), 0, (-13891), 13891] : List Int),
    ([0, 13412, (-13412), 26824, (-26824), 0, 0, 1, 0, 0, 0, 0, 0, (-13412), (-13412), 0, 0, 0, 13412, 0, 0, 0, 0, 0, 13412, 0, 26824, 0, (-13412), 0, 0, (-26824), 0, 0, (-13412), 0, 0, 26824, 0, (-26824), 0, (-13412), 13412] : List Int),
    ([0, 12933, (-12933), 25866, (-25866), 0, 0, 0, 0, 0, 0, 0, 0, (-12933), (-12933), 0, 0, 0, 12933, 0, 0, 0, 0, 0, 12933, 0, 25866, 0, (-12933), 0, 0, (-25866), 0, 0, (-12933), 0, 0, 25866, 0, (-25866), 0, (-12933), 12933] : List Int),
    ([0, 12933, (-12933), 25866, (-25866), 0, 0, 0, 0, 0, 0, 0, 0, (-12933), (-12933), 0, 0, 0, 12933, 0, 0, 0, 0, 0, 12933, 0, 25866, 0, (-12933), 0, 0, (-25866), 0, 0, (-12933), 0, 0, 25866, 0, (-25866), 0, (-12933), 12933] : List Int),
    ([0, 12933, (-12933), 25866, (-25866), 0, 0, 0, 0, 0, 0, 0, 0, (-12933), (-12933), 0, 0, 0, 12933, 0, 0, 0, 0, 0, 12933, 0, 25866, 0, (-12933), 0, 0, (-25866), 0, 0, (-12933), 0, 0, 25866, 0, (-25866), 0, (-12933), 12933] : List Int),
    ([0, 12455, (-12454), 24908, (-24908), 0, 0, 0, 1, 0, 0, 0, 0, (-12454), (-12454), 0, 0, 0, 12454, 0, 0, 0, 0, 1, 12454, 1, 24908, 0, (-12454), 0, 0, (-24908), 0, 0, (-12454), 0, 0, 24908, 0, (-24908), 0, (-12454), 12454] : List Int),
    ([1, 11975, (-11975), 23949, (-23949), 0, 0, 0, 0, 0, 0, 0, 0, (-11974), (-11974), 0, 0, 0, 11975, 0, 0, 0, 0, 0, 11975, 0, 23949, 0, (-11974), 0, 0, (-23949), 0, (-1), (-11974), 1, 0, 23949, 0, (-23949), 0, (-11975), 11975] : List Int),
    ([1, 11975, (-11975), 23950, (-23950), 0, 0, 0, 0, 0, 0, 0, 0, (-11975), (-11975), 0, 0, 0, 11975, 0, 0, 0, 0, 0, 11975, 0, 23950, 0, (-11975), 0, 0, (-23950), 0, 0, (-11975), 0, 0, 23950, 0, (-23950), 0, (-11975), 11975] : List Int),
    ([0, 11736, (-11736), 23472, (-23472), 0, 0, 0, 0, 0, 0, 0, 0, (-11736), (-11736), 0, 0, 0, 11736, 0, 0, 0, 0, 0, 11736, 0, 23472, 0, (-11736), 0, 0, (-23472), 0, 0, (-11736), 0, 0, 23472, 0, (-23472), 0, (-11736), 11736] : List Int),
    ([(-2), 11494, (-11496), 22992, (-22992), 0, 0, 0, (-1), 0, 1, 0, 0, (-11496), (-11496), 0, 0, 1, 11496, 0, 0, 0, 0, 0, 11494, 0, 22992, 0, (-11496), 0, 0, (-22992), 0, 0, (-11496), 0, 0, 22992, 0, (-22992), 0, (-11496), 11496] : List Int),
    ([0, 10778, (-10778), 21555, (-21555), 0, 0, 0, 0, 0, 0, 0, 0, (-10778), (-10778), 0, 0, 0, 10778, 0, 0, 0, 0, 0, 10778, 0, 21555, 0, (-10778), 0, 0, (-21555), 0, 0, (-10778), 0, 0, 21555, 0, (-21555), 0, (-10778), 10778] : List Int),
    ([1, 10539, (-10538), 21076, (-21076), 0, 0, 0, 0, 0, 0, 0, 1, (-10538), (-10538), 0, 0, 0, 10538, 0, 0, 0, 0, 0, 10539, 0, 21076, 0, (-10538), 0, 0, (-21076), 0, 0, (-10538), 0, 0, 21076, 0, (-21076), 0, (-10538), 10538] : List Int),
    ([2, 10538, (-10538), 21075, (-21075), 0, 0, 0, 0, 0, 0, 0, 0, (-10536), (-10537), 0, 0, 0, 10538, 0, 0, 0, 0, 0, 10538, 0, 21075, (-1), (-10537), 1, 0, (-21075), 0, (-1), (-10537), 1, 0, 21076, 0, (-21075), 0, (-10538), 10538] : List Int),
    ([1, 10060, (-10059), 20118, (-20118), 0, 0, 0, 0, 0, 0, 0, 0, (-10059), (-10059), 0, 0, 0, 10059, 0, 0, 0, 0, 0, 10059, 0, 20118, 0, (-10059), 0, 0, (-20118), 0, 0, (-10059), 0, 0, 20118, 0, (-20118), 0, (-10059), 10059] : List Int),
    ([1, 10060, (-10059), 20118, (-20118), 0, 0, 0, 0, 0, 0, 0, 0, (-10059), (-10059), 0, 0, 0, 10060, 0, 0, 1, 0, 0, 10060, 0, 20118, 0, (-10059), 0, 0, (-20118), 0, 0, (-10059), 0, 0, 20118, 0, (-20118), 0, (-10059), 10059] : List Int),
    ([1, 9580, (-9580), 19160, (-19160), 0, 0, 0, 0, 0, 0, 0, 0, (-9579), (-9579), 1, 0, 0, 9580, 0, 0, 0, 0, 0, 9580, 0, 19160, 0, (-9580), 0, 0, (-19160), 0, 0, (-9580), 0, 0, 19160, 0, (-19160), 0, (-9580), 9580] : List Int),
    ([(-1), 9340, (-9341), 18681, (-18681), 0, 0, 0, 0, 0, 0, 0, 0, (-9341), (-9341), 0, 0, 0, 9340, 0, 0, 0, 0, 0, 9340, 0, 18681, 0, (-9341), 0, 0, (-18681), 0, 0, (-9341), 0, 0, 18681, 0, (-18681), 0, (-9340), 9340] : List Int),
    ([(-2), 9100, (-9101), 18202, (-18202), 0, 0, 0, 0, (-1), 0, 0, 0, (-9101), (-9101), 0, 0, 0, 9101, 0, 0, 0, 0, 0, 9100, 0, 18202, 0, (-9101), 0, 0, (-18202), 0, 0, (-9101), 0, 0, 18202, 0, (-18202), 0, (-9101), 9101] : List Int),
    ([1, 8862, (-8862), 17723, (-17723), 0, 0, 0, 0, 0, 0, 0, 0, (-8861), (-8861), 0, 0, 0, 8862, 0, 0, 0, 0, 0, 8862, 0, 17723, 0, (-8861), 0, 0, (-17723), 0, 0, (-8861), 1, 0, 17723, 0, (-17723), 0, (-8862), 8862] : List Int),
    ([1, 8623, (-8622), 17244, (-17244), 0, 0, 0, 0, 0, 0, 0, 0, (-8622), (-8622), 0, 0, 0, 8623, 0, 0, 0, 0, 0, 8623, 0, 17244, 0, (-8622), 0, 0, (-17244), 0, 0, (-8622), 0, 0, 17244, 0, (-17244), 0, (-8622), 8622] : List Int),
    ([1, 8383, (-8383), 16764, (-16765), 0, 0, 0, 0, 0, 0, 0, 0, (-8382), (-8382), 0, 0, 0, 8383, 0, 0, 0, 0, 0, 8382, 0, 16765, 0, (-8382), 0, 0, (-16765), 1, 0, (-8382), 1, 0, 16765, 0, (-16765), 0, (-8383), 8383] : List Int),
    ([(-2), 8142, (-8143), 16286, (-16286), 0, 0, 0, 0, 0, 0, 0, 0, (-8143), (-8143), 0, 0, 0, 8143, 0, 0, 0, 0, 1, 8142, 0, 16286, 0, (-8143), 0, 0, (-16286), 0, 0, (-8143), 0, 0, 16286, 0, (-16286), 0, (-8143), 8143] : List Int),
    ([(-1), 7424, (-7424), 14849, (-14849), 0, 0, 0, 0, 0, 0, 0, 0, (-7425), (-7425), 0, 0, 0, 7424, 0, 0, 0, 0, 0, 7424, 0, 14849, 0, (-7425), 0, 0, (-14849), 0, 0, (-7425), 0, 0, 14849, 0, (-14849), 0, (-7424), 7424] : List Int),
    ([1, 7186, (-7185), 14370, (-14370), 0, 0, 0, 0, 0, 0, 0, 0, (-7185), (-7184), 0, 0, 0, 7185, 0, 0, 0, 0, 0, 7186, 0, 14370, 0, (-7185), 0, 0, (-14370), 0, 0, (-7185), 0, 0, 14370, 0, (-14370), 0, (-7185), 7185] : List Int),
    ([(-1), 7184, (-7185), 14370, (-14370), 0, 0, 0, 0, 0, 0, 0, 0, (-7185), (-7185), 0, 0, 0, 7185, 0, 1, 0, 0, 0, 7184, 0, 14370, 0, (-7185), 0, 0, (-14370), 0, 0, (-7185), 0, 0, 14370, 0, (-14370), 0, (-7185), 7185] : List Int),
    ([2, 6707, (-6706), 13412, (-13413), 0, 1, 0, 0, 0, 0, 0, 0, (-6706), (-6706), 0, 0, 0, 6706, 0, 0, 0, 0, 0, 6706, 0, 13412, 0, (-6706), 0, 0, (-13412), 0, 0, (-6706), 0, 0, 13412, 0, (-13412), 0, (-6706), 6706] : List Int),
    ([0, 6705, (-6706), 13411, (-13411), 0, 0, 0, 0, 0, 0, 0, 0, (-6705), (-6706), 0, 0, 0, 6706, 0, 0, 0, 0, 0, 6705, 0, 13411, 0, (-6705), 1, 0, (-13411), 0, (-1), (-6705), 1, 0, 13412, 0, (-13411), 0, (-6706), 6706] : List Int),
    ([(-1), 6226, (-6227), 12455, (-12454), 0, 0, 0, 0, 0, 0, 0, 0, (-6227), (-6227), 0, 0, 0, 6227, 0, 0, 0, 0, 0, 6227, 0, 12454, 0, (-6227), 0, 0, (-12454), 0, 0, (-6227), 0, 0, 12454, 0, (-12454), 0, (-6227), 6227] : List Int),
    ([1, 5510, (-5509), 11017, (-11018), 0, 0, 0, 0, 0, 0, 0, 0, (-5509), (-5509), 0, 0, 0, 5509, 0, 0, 0, 0, 0, 5509, 0, 11018, 0, (-5509), 0, 0, (-11017), 0, 0, (-5509), 0, 0, 11017, 0, (-11017), 0, (-5509), 5509] : List Int),
    ([(-1), 5747, (-5748), 11496, (-11496), 0, 0, 0, 0, 0, 0, 0, 0, (-5748), (-5748), 0, 0, 0, 5748, 0, 0, 0, 0, 0, 5747, 0, 11496, 0, (-5748), 0, 0, (-11496), 0, 0, (-5748), 0, 0, 11496, 0, (-11496), 0, (-5748), 5748] : List Int),
    ([1, 5510, (-5509), 11017, (-11018), 0, 0, 0, 0, 0, 0, 0, 0, (-5509), (-5509), 0, 0, 0, 5509, 0, 0, 0, 0, 0, 5509, 0, 11018, 0, (-5509), 0, 0, (-11017), 0, 0, (-5509), 0, 0, 11018, 0, (-11018), 0, (-5509), 5509] : List Int),
    ([(-1), 5268, (-5269), 10538, (-10537), 0, 0, 0, 0, 0, 0, 0, 0, (-5269), (-5269), 0, 0, 0, 5269, 0, 0, 0, 0, 0, 5269, 0, 10538, 0, (-5269), 0, 0, (-10538), 0, 0, (-5269), 0, 0, 10538, 0, (-10538), 0, (-5269), 5269] : List Int),
    ([0, 4789, (-4790), 9579, (-9579), 0, 0, 0, 0, 0, 0, 0, 0, (-4789), (-4790), 0, 0, 0, 4790, 0, 0, 0, 0, 0, 4789, 0, 9579, 0, (-4789), 1, 0, (-9579), 0, (-1), (-4789), 1, 0, 9579, 0, (-9579), 0, (-4790), 4790] : List Int),
    ([2, 4313, (-4311), 8622, (-8622), 0, 0, 0, 1, 0, 0, 0, 0, (-4311), (-4311), 0, 0, 0, 4311, 0, 0, 0, 0, 0, 4312, 0, 8622, 0, (-4311), 0, 0, (-8622), 0, 0, (-4311), 0, 0, 8622, 0, (-8622), 0, (-4311), 4311] : List Int),
    ([(-1), 4310, (-4311), 8622, (-8622), 0, 0, 0, 0, 0, 0, 0, 0, (-4311), (-4311), 0, 0, 0, 4310, 0, 0, 0, 0, 0, 4310, 0, 8622, 0, (-4311), 0, 0, (-8622), 0, 0, (-4311), 0, 0, 8622, 0, (-8622), 0, (-4310), 4311] : List Int),
    ([2, 3833, (-3832), 7664, (-7664), 0, 0, 0, 0, 0, 0, 0, 0, (-3831), (-3831), 0, 0, 0, 3832, 0, 0, 0, 0, 0, 3833, 0, 7664, 0, (-3832), 0, 0, (-7664), 0, 0, (-3832), 0, 0, 7664, 0, (-7664), 0, (-3832), 3832] : List Int),
    ([(-1), 3353, (-3353), 6706, (-6706), 0, 0, 0, 0, 0, 0, 0, 0, (-3354), (-3354), 0, 0, 0, 3353, 0, 0, 0, 0, 0, 3353, 0, 6706, 0, (-3354), 0, 0, (-6706), 0, 0, (-3353), 0, 0, 6706, 0, (-6706), 0, (-3353), 3353] : List Int),
    ([(-1), 3353, (-3353), 6706, (-6706), 1, 0, 0, 0, 0, 0, 0, 0, (-3353), (-3353), 0, 0, 0, 3353, 0, 0, 0, 0, 0, 3353, 0, 6706, 0, (-3353), 0, 0, (-6706), 0, 0, (-3353), 0, 0, 6706, 0, (-6706), 0, (-3353), 3353] : List Int),
    ([0, 3353, (-3354), 6705, (-6706), 0, 0, 0, 0, 0, 0, 0, 0, (-3353), (-3353), 0, 0, 0, 3353, 0, 0, 0, 0, 0, 3352, 0, 6706, 0, (-3353), 0, 0, (-6706), 1, 0, (-3353), 1, 1, 6706, 0, (-6706), 0, (-3353), 3353] : List Int),
    ([2, 2876, (-2874), 5748, (-5748), 0, 0, 0, 0, 0, 0, 0, 0, (-2874), (-2874), 0, 0, 0, 2875, 1, 0, 0, 0, 0, 2876, 0, 5748, 0, (-2874), 0, 0, (-5748), 0, 0, (-2874), 0, 0, 5748, 0, (-5748), 0, (-2874), 2874] : List Int),
    ([0, 2395, (-2395), 4790, (-4790), 0, 0, 0, 0, 0, 0, 0, 0, (-2395), (-2395), 0, 0, 0, 2395, 0, 0, 0, 0, 0, 2395, 0, 4790, 0, (-2395), 0, 0, (-4790), 0, 0, (-2395), 0, 0, 4790, 0, (-4790), 0, (-2395), 2395] : List Int),
    ([0, 2394, (-2395), 4790, (-4790), 0, 0, 0, 0, 0, 0, 1, 0, (-2395), (-2395), 0, 0, 0, 2395, 0, 0, 0, 0, 0, 2394, 0, 4790, 0, (-2395), 0, 0, (-4790), 0, 0, (-2395), 0, 0, 4790, 0, (-4790), 0, (-2395), 2395] : List Int),
    ([0, 1916, (-1916), 3832, (-3832), 0, 0, 0, 0, 0, 0, 0, 0, (-1916), (-1917), 0, 0, 0, 1916, 0, 0, 0, 0, 0, 1916, 0, 3832, 0, (-1916), 0, 1, (-3832), 0, 0, (-1916), 0, 0, 3832, 0, (-3832), 0, (-1916), 1916] : List Int),
    ([0, 1916, (-1916), 3832, (-3832), 0, 0, 0, 0, 0, 0, 0, 0, (-1916), (-1916), 0, 0, 0, 1916, 0, 0, 0, 0, 0, 1916, 0, 3832, 0, (-1916), 0, 0, (-3832), 0, 0, (-1916), 0, 0, 3832, 0, (-3832), 0, (-1916), 1916] : List Int),
    ([0, 1437, (-1437), 2874, (-2874), 0, 0, 0, 0, 0, 0, 0, 0, (-1437), (-1437), 0, 0, 0, 1437, 0, 0, 0, 0, 0, 1437, 0, 2874, 0, (-1437), 0, 0, (-2874), 0, 0, (-1437), 0, 0, 2874, 0, (-2874), 0, (-1437), 1437] : List Int),
    ([0, 958, (-958), 1916, (-1916), 0, 0, 0, 0, 0, 0, 0, 0, (-958), (-958), 0, 0, 0, 958, 0, 0, 0, 0, 0, 958, 0, 1916, 0, (-958), 0, 0, (-1916), 0, 0, (-958), 0, 0, 1916, 0, (-1916), 0, (-958), 958] : List Int),
    ([1, 958, (-958), 1916, (-1916), 0, 0, 0, 0, 0, 0, 0, 0, (-957), (-958), 0, 0, 0, 958, 0, 0, 0, 0, 0, 958, 0, 1916, (-1), (-958), 1, 0, (-1916), 0, 0, (-958), 0, 0, 1917, 1, (-1916), 0, (-958), 958] : List Int),
    ([0, 479, (-479), 959, (-958), 0, 0, 0, 0, 0, 0, 0, 0, (-479), (-479), 0, 1, 0, 479, 0, 0, 0, 0, 0, 480, 0, 958, 0, (-479), 0, 0, (-958), 0, 0, (-479), 0, 0, 958, 0, (-958), 0, (-479), 479] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0] : List Int)
  ]

def cert_m120_len6_tuples : List (List Nat) :=
  [
    [1, 60, 61, 118],
    [2, 60, 62, 116],
    [2, 60, 80, 98],
    [2, 60, 82, 96],
    [3, 60, 63, 114],
    [4, 60, 64, 112],
    [4, 60, 68, 108],
    [4, 60, 76, 100],
    [4, 60, 80, 96],
    [4, 60, 84, 92],
    [5, 60, 65, 110],
    [5, 60, 80, 95],
    [5, 60, 85, 90],
    [6, 60, 66, 108],
    [6, 60, 72, 102],
    [6, 60, 78, 96],
    [7, 60, 67, 106],
    [8, 60, 68, 104],
    [8, 60, 84, 88],
    [9, 60, 69, 102],
    [10, 60, 70, 100],
    [10, 60, 80, 90],
    [11, 60, 71, 98],
    [12, 60, 72, 96],
    [12, 60, 76, 92],
    [13, 60, 73, 94],
    [14, 60, 72, 94],
    [14, 60, 74, 92],
    [14, 60, 80, 86],
    [15, 60, 75, 90],
    [17, 60, 77, 86],
    [18, 60, 78, 84],
    [19, 60, 79, 82],
    [21, 60, 78, 81],
    [23, 60, 74, 83],
    [27, 60, 66, 87],
    [29, 60, 62, 89],
    [1, 41, 81, 117],
    [1, 49, 83, 107],
    [3, 43, 83, 111],
    [7, 29, 101, 103],
    [7, 47, 87, 99],
    [3, 27, 51, 75, 99, 105]
  ]

def cert_m120_len6_C : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, (-2), 1, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, (-1), 1, 0, 1, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 1, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, 0, 0, (-1), 0, 0, (-1), 1, 0, (-1), 0, 1, 0, 1, (-1), 0, 0, 0, 1, (-1), 1, 1, (-1), 0] : List Int),
    ([0, (-1), 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, (-1), 0, 1, 0, (-1), 0, (-1), 1, 0, (-1), 1, (-1), 1, (-1), (-1), 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 1, 1, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0] : List Int),
    ([(-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)] : List Int)
  ]

private theorem cert_m120_len6_p1 :
    certDimOk 120 16 43 cert_m120_len6_Ksat cert_m120_len6_Rsat cert_m120_len6_C = true := by decide

private theorem cert_m120_len6_p2 :
    certMinorOk 120 16 960 cert_m120_len6_minorRows cert_m120_len6_minorCols cert_m120_len6_scaledInv = true := by decide

private theorem cert_m120_len6_p3 :
    certKerOk 120 cert_m120_len6_Ksat = true := by decide

private theorem cert_m120_len6_p4 :
    certSatOk 43 cert_m120_len6_Ksat cert_m120_len6_Rsat = true := by decide

private theorem cert_m120_len6_p5 :
    certTupsOk 120 6 cert_m120_len6_tuples = true := by decide

private theorem cert_m120_len6_p6 :
    certSpanOk 120 1 cert_m120_len6_Ksat cert_m120_len6_tuples cert_m120_len6_C = true := by decide

theorem hodge_cert_m120_len6_verified :
    checkFullUnimodularCert 120 1 6 16 43 960
      cert_m120_len6_minorRows cert_m120_len6_minorCols cert_m120_len6_scaledInv
      cert_m120_len6_Ksat cert_m120_len6_Rsat cert_m120_len6_tuples cert_m120_len6_C = true :=
  checkFullUnimodularCert_of_parts _ _ _ _ _ _
    cert_m120_len6_p1 cert_m120_len6_p2 cert_m120_len6_p3 cert_m120_len6_p4 cert_m120_len6_p5 cert_m120_len6_p6

/-! === Complete Unimodular Fermat Certificate: m135_len6 (m=135, k=1, M=135, maxLen=6) === -/

def cert_m135_len6_minorRows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
def cert_m135_len6_minorCols : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
def cert_m135_len6_scaledInv : List (List Int) :=
  [
    ([(-22893), 20847, (-15470), 4983, (-406), (-18287), (-6361), (-2069), (-16234), (-85), (-12838), (-7148), (-25423), (-16734), (-7891), (-9599), (-27643), 11329, (-29218), (-14456), 5300, (-22567), 3247, (-18267), 4626, (-17600), (-7097), 317, (-14050), (-10931), 17690, (-25574), 6635, (-7806), (-3896), (-18275)] : List Int),
    ([(-12987), 18426, (-18352), (-2220), (-11618), (-4292), (-5032), (-12432), (-4292), 9916, (-24235), (-8843), (-3811), (-12987), 21534, (-14245), 18352, (-8843), 9953, 9916, 16206, 12432, 16206, 11248, 24235, (-2220), 30784, 18426, 21534, 14245, (-3811), 30784, (-9953), 11618, 11248, 5032] : List Int),
    ([(-40817), 67878, (-35821), (-13224), (-9258), (-30083), 35311, (-62147), 29454, (-42351), 13719, 11378, 21233, (-14128), 32603, 19849, 920, 15484, 38347, (-3344), (-8989), 31352, 7435, 11160, (-23984), 15518, (-8788), 4235, 5914, (-7531), (-19827), (-12894), (-9605), (-1007), (-27847), 9855] : List Int),
    ([(-4170), 5390, (-14982), (-7872), (-19435), (-24663), 21985, (-32997), 30768, (-4256), 16714, 33518, 30010, 10201, 21338, 23396, (-9654), 670, 5319, (-12468), (-25065), (-24487), (-4535), (-14725), (-10555), (-9925), (-9505), (-17193), 6967, 29982, (-21315), 23343, (-7372), 25594, (-6513), (-3508)] : List Int),
    ([8168, (-10922), (-9017), (-30048), (-6561), (-11695), 7031, (-21274), 39630, (-25509), 23039, 37158, 21915, 10221, 3635, 2227, (-5354), (-32644), 4555, (-4979), (-22493), 13062, 2143, 7712, (-456), 13065, 22079, 7555, 1582, 16250, (-39675), 15920, (-37403), 29144, (-12818), (-15243)] : List Int),
    ([(-51059), 64722, (-36660), (-12448), (-14367), 4539, 64717, (-43841), 57917, (-11053), 27665, 25829, 4225, (-42847), 17685, (-8704), (-20824), (-25496), 11190, (-4894), (-25740), 10993, (-3157), 11608, (-13294), 8082, (-28308), (-13292), 9473, 6651, (-14252), 23017, 9340, 28738, 5449, (-21604)] : List Int),
    ([(-24235), 16206, (-30784), (-18426), 9916, 9953, 3811, 18352, 9953, 21534, (-11248), (-5032), (-8843), (-24235), 11618, (-4292), 30784, (-5032), 14245, 21534, (-2220), (-18352), (-2220), (-12987), 11248, (-18426), 12432, 16206, 11618, 4292, (-8843), 12432, (-14245), (-9916), (-12987), (-3811)] : List Int),
    ([(-18267), 17600, (-22567), 5300, 14050, 10931, 11329, 25574, (-9599), 7806, (-16734), (-25423), (-18275), (-3896), (-85), 6635, (-2069), 17690, (-18287), (-406), 317, (-7097), 20847, 4626, 22893, 3247, 15470, (-4983), (-14456), (-29218), 6361, (-27643), 16234, (-7891), 12838, 7148] : List Int),
    ([26110, (-50872), 7464, 8850, (-904), 23269, 13901, 12606, (-9579), 15901, (-5011), (-41735), 34696, 3527, (-3725), 330, (-1305), (-33523), (-28386), 17954, (-17386), 1765, 15462, 10591, (-15519), (-9627), (-5699), (-26236), 18858, 24306, 28537, (-13911), 9909, (-19626), 8538, 470] : List Int),
    ([22912, (-42913), 11385, (-21123), 35014, 34302, (-1481), 8176, (-17023), (-34579), 7042, (-1712), 7981, 20859, (-16215), (-7740), 2986, (-7871), 23565, 20852, (-6552), 36, (-31188), (-6713), (-29625), 11725, (-11349), 14571, (-14162), (-10737), (-6390), (-5190), 9283, 18364, 13817, 9693] : List Int),
    ([(-5300), (-25574), 85, (-15470), 29218, 6361, 4626, (-406), (-18275), (-9599), 17600, 16734, 3896, (-3247), (-16234), 7148, (-14456), 22893, 17690, 10931, (-22567), (-7806), 2069, (-317), 4983, 27643, (-7891), (-7097), (-18287), 11329, 18267, (-14050), 25423, (-6635), (-20847), (-12838)] : List Int),
    ([33491, (-63327), 15730, 23658, 18286, 19871, (-42045), 14232, (-39666), 10938, (-13756), 22588, (-56494), 6802, 2917, 9122, 19171, 18482, (-1569), (-28069), 23974, 16563, 7550, (-18449), 24021, (-5084), 833, 316, 29606, (-21440), (-15434), 4939, (-27173), (-8021), 20558, (-3121)] : List Int),
    ([(-11300), (-5796), (-1252), (-19), 30764, 6396, (-21668), 22066, (-34664), 22531, 8860, (-15918), (-33257), 17442, 4085, (-10558), 27941, (-5653), (-28212), 6107, 24980, 14888, (-9921), (-7842), 3458, (-4125), 16140, 24999, (-24657), (-34608), 16015, 5875, 24106, (-18446), 8582, (-17339)] : List Int),
    ([16206, (-30784), 9916, 18352, 9953, (-5032), (-24235), 11618, (-5032), 14245, (-2220), (-12987), 11248, 16206, 4292, (-8843), (-9916), (-12987), 3811, 14245, (-12432), (-11618), (-12432), 18426, 2220, 18352, (-21534), (-30784), 4292, 8843, 11248, (-21534), (-3811), (-9953), 18426, 24235] : List Int),
    ([66541, (-110236), 50314, 34133, 908, 3853, (-57993), 62627, (-31048), 42848, (-28914), (-33033), (-11994), 37799, (-46339), (-11087), (-1042), 32663, (-15855), (-16689), 45024, (-23620), 3964, 7176, 16596, (-37722), 2027, 10891, (-17597), (-19708), 14695, 12292, 19961, (-13226), (-9248), 21039] : List Int),
    ([17600, (-22567), 14050, 25574, (-9599), (-25423), (-3896), (-85), 17690, (-18287), 317, 4626, 22893, (-4983), (-29218), 6361, (-7891), 12838, (-7148), (-16234), 27643, 14456, (-15470), (-3247), (-20847), 7097, 406, 2069, (-6635), 18275, 16734, (-7806), (-11329), (-10931), (-5300), 18267] : List Int),
    ([(-85), (-29218), 18275, 16234, (-22893), 317, 7097, (-11329), 20847, (-12838), (-14050), 27643, 2069, (-14456), 3896, 17600, 6361, (-15470), 5300, (-4626), 9599, (-7148), (-10931), 7806, 7891, 18287, (-25423), (-6635), 18267, 4983, (-22567), 17690, (-3247), 16734, (-406), (-25574)] : List Int),
    ([72235, (-98469), 41480, 46740, (-22284), (-10233), (-21342), 29755, (-30763), 25270, 5207, (-37596), 2223, 10645, (-22248), (-5982), 9845, 5517, (-26834), 17058, 1649, (-11278), 22179, (-2774), 952, (-31274), 23203, 30870, (-36619), (-16601), 26859, (-19910), 24781, (-47518), 5438, 39819] : List Int),
    ([3811, (-24235), 16206, 12987, (-30784), 9916, 14245, (-18426), 9916, (-12432), 8843, 9953, (-4292), 3811, 18352, (-11618), (-16206), 9953, 21534, (-12432), (-11248), 18426, (-11248), (-5032), (-8843), 12987, 2220, (-24235), 18352, 11618, (-4292), 2220, (-21534), 30784, (-5032), (-14245)] : List Int),
    ([12265, (-15489), 21660, 7852, (-12149), 3410, (-816), 8249, (-23279), 15979, 16600, (-34282), (-17042), 8159, (-17038), (-10522), 7082, 29361, (-23022), (-25081), 31370, 8175, (-17902), 26460, 14195, (-2413), (-13485), 23518, (-12932), (-26432), 30177, (-1167), 12757, (-33017), (-8441), 17240] : List Int),
    ([51333, (-75095), 53711, 23567, (-34268), 10525, (-17889), 7974, (-1793), 14903, 8689, (-41657), 48087, 14379, (-53479), 14526, (-22916), (-597), (-32743), 25168, (-4309), (-12080), 8009, 15955, (-35378), 7143, 10170, (-27876), (-16525), 32693, 17292, (-30890), 16319, 7579, 5690, 13783] : List Int),
    ([18275, (-22893), 20847, 3896, (-15470), 7806, (-6635), 4983, (-406), 25574, (-17690), (-18287), 10931, (-6361), (-2069), 14050, (-317), (-16234), (-85), 7097, (-12838), 17600, (-4626), (-7148), (-25423), 18267, (-3247), (-16734), 22567, (-7891), (-9599), (-5300), 14456, (-27643), 11329, 29218] : List Int),
    ([(-21253), (-764), 11735, (-8862), 12338, 24748, (-31584), 33314, (-16312), 6325, (-5385), (-4300), (-11723), 7489, 6305, (-22990), 14954, 5965, 2572, (-10099), 21169, 3640, (-13732), (-3550), 17703, (-12968), (-8095), 30031, (-22437), (-22176), 37549, (-18360), (-6678), (-20), 12874, (-7423)] : List Int),
    ([28427, (-55142), 41036, (-24374), 5614, 9266, (-50868), 41706, (-11264), (-1444), (-24171), 41214, (-41363), 42798, (-899), (-19191), 10289, 8366, 5874, (-9656), 49823, (-23229), (-5608), (-17204), 30330, (-26427), 11696, (-1764), (-15270), (-3392), (-16727), 44544, (-7927), 545, (-8992), (-6616)] : List Int),
    ([1252, (-30764), 34664, (-4085), 5653, 7842, (-24999), 34608, (-8582), (-17339), 5875, (-4125), (-9921), 27941, (-33257), 8860, 6396, (-19), 11300, 21668, (-22531), 10558, (-6107), (-14888), (-16140), 24657, (-24106), (-18446), 16015, 3458, 24980, (-28212), 17442, (-15918), 22066, (-5796)] : List Int),
    ([14050, (-9599), 17690, (-29218), 12838, (-3247), 2069, 18275, (-5300), (-18267), 7806, (-7097), 15470, 7891, (-22893), (-317), 25423, (-25574), 17600, (-3896), (-18287), 6361, (-16234), 14456, 406, (-6635), (-11329), 10931, (-16734), 20847, (-27643), 7148, 4983, (-4626), 85, 22567] : List Int),
    ([(-85422), 97298, (-16832), (-50977), 46166, (-6718), (-25079), 29459, (-27248), (-14283), (-4413), 58049, (-50317), 4910, 21671, 6339, (-7804), 25201, 40321, (-22495), 23738, (-10982), (-31693), 1111, 10572, 22931, 5850, (-1246), 7300, (-28922), (-25681), 38698, (-42374), 35954, 9323, (-32405)] : List Int),
    ([(-30699), 39134, (-8322), (-4616), 17861, (-13304), 9109, 15621, (-33834), 16649, 1618, (-9217), 151, (-16328), 4947, (-6352), (-16314), 33896, (-29535), 8437, 11935, 2856, 32465, (-26158), 4541, (-6669), 11178, 16551, (-9424), (-16231), 24787, (-31935), 27482, (-11702), (-17946), 9368] : List Int),
    ([(-33834), 33896, (-17946), (-151), 4616, 2856, 11702, (-4541), (-15621), 39134, (-29535), 9424, (-8437), (-13304), 32465, (-31935), 26158, (-4947), (-8322), 16551, (-9368), (-1618), 9109, (-6352), 27482, (-24787), 16328, (-9217), 11935, (-11178), (-16649), 30699, (-16314), (-6669), 16231, (-17861)] : List Int),
    ([(-54708), 76725, (-11735), 8862, (-12338), (-24748), 31584, (-33314), 16312, (-6325), 5385, 4300, 11723, (-7489), (-6305), 22990, (-14954), (-5965), (-2572), 10099, (-21169), (-3640), 13732, 3550, (-17703), 12968, 8095, (-30031), 22437, 22176, 38412, (-57601), 6678, 20, (-12874), 7423] : List Int),
    ([(-22596), 23742, (-3364), 4560, (-15143), (-15820), 34972, (-54531), 39611, (-14209), 508, 22270, 5775, (-8225), 7093, 27207, (-21272), (-10578), 10351, (-22421), 5719, (-2953), 26249, (-16945), 5651, 2507, 411, 1159, (-7278), 26171, (-45550), 33259, (-12404), 21302, (-8733), (-16495)] : List Int),
    ([(-11267), 19846, (-8347), (-66), (-13074), (-1770), 16685, (-51284), 47502, (-29679), 18783, 12671, 12410, (-15373), 14190, 27292, (-38872), 353, 9945, 5222, (-17174), (-8253), 9515, 745, 12012, (-10331), 94, (-17108), 18296, 11715, (-16332), 12412, (-20210), 43869, (-34156), (-261)] : List Int),
    ([(-93706), 146988, (-58836), (-2349), (-2644), (-846), 51749, (-50519), 40214, (-17018), 15930, (-28963), 34256, (-46487), 49269, (-29957), 32147, (-39228), (-1684), (-594), (-38078), 13565, (-3177), 29968, (-28248), 1757, (-3560), 40232, 2050, (-838), (-15016), 6705, 5790, (-9674), 13544, (-12742)] : List Int),
    ([(-23918), 43849, (-22978), 4141, (-8371), 21282, (-19082), 4302, 2805, 14899, (-8001), (-8928), 3995, (-3388), 21217, (-29715), 31190, (-23299), 7884, (-7684), 4877, (-10461), 23354, (-17970), 5948, (-20495), 12517, 736, 687, (-13398), (-4217), 26888, (-32520), 6318, 4613, 12923] : List Int),
    ([(-23657), 32582, (-3132), 38297, (-16718), (-22587), 1128, 4236, (-10269), 2487, 8331, (-10698), (-7720), 13297, (-30067), 27950, (-27663), 24203, (-21795), (-7778), 23660, (-130), 11342, (-5299), 18358, (-21240), 3002, (-14637), 8940, 792, 23075, (-31899), 38219, (-32554), 4966, 2978] : List Int),
    ([(-104347), 151452, (-49851), (-42438), 25089, 1305, 17954, (-8538), 7464, (-17386), (-330), 19626, 3725, (-9909), 8850, 1765, (-3527), (-904), 13911, 15462, (-28537), 10591, (-34696), 23269, (-24306), 41735, (-15519), 13901, (-9627), 12606, (-18858), 5011, (-5699), 26236, (-9579), (-15901)] : List Int)
  ]

def cert_m135_len6_Ksat : List (List Int) :=
  [
    ([0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m135_len6_Rsat : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), (-1), 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 1, 1, 0, (-1), 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, 1, 0, 0] : List Int),
    ([0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 1, 1, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, (-1), 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, (-1), (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([(-1), 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), 1, 1, 1, 1, (-1), 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 1, 0, 1, 0, 0, 0, (-1), (-1)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 1, 1, 0, (-1), 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, (-1), (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), (-1), 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), (-1), 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m135_len6_tuples : List (List Nat) :=
  [
    [1, 46, 91, 132],
    [2, 47, 92, 129],
    [3, 48, 93, 126],
    [4, 49, 94, 123],
    [5, 50, 95, 120],
    [6, 51, 96, 117],
    [7, 52, 97, 114],
    [8, 53, 98, 111],
    [9, 54, 90, 117],
    [9, 54, 99, 108],
    [9, 63, 90, 108],
    [10, 55, 100, 105],
    [11, 56, 101, 102],
    [12, 57, 99, 102],
    [13, 58, 96, 103],
    [14, 59, 93, 104],
    [15, 60, 90, 105],
    [16, 61, 87, 106],
    [17, 62, 84, 107],
    [19, 64, 78, 109],
    [20, 65, 75, 110],
    [21, 66, 72, 111],
    [22, 67, 69, 112],
    [1, 28, 55, 82, 109, 130],
    [2, 29, 56, 83, 110, 125],
    [3, 30, 57, 84, 111, 120],
    [4, 31, 58, 85, 112, 115],
    [5, 32, 59, 86, 110, 113],
    [6, 33, 45, 87, 114, 120],
    [7, 34, 61, 88, 100, 115],
    [8, 35, 62, 89, 95, 116]
  ]

def cert_m135_len6_C : List (List Int) :=
  [
    ([0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0] : List Int),
    ([0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, (-1), 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 0] : List Int),
    ([0, 0, 1, 1, (-1), (-1), 0, 0, 1, (-1), 1, 0, 0, 1, 1, (-1), (-1), 0, 0, 0, (-1), 1, 1, 0, 0, (-1), (-1), 1, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int)
  ]

private theorem cert_m135_len6_p1 :
    certDimOk 135 36 31 cert_m135_len6_Ksat cert_m135_len6_Rsat cert_m135_len6_C = true := by decide

private theorem cert_m135_len6_p2 :
    certMinorOk 135 36 20509470 cert_m135_len6_minorRows cert_m135_len6_minorCols cert_m135_len6_scaledInv = true := by decide

private theorem cert_m135_len6_p3 :
    certKerOk 135 cert_m135_len6_Ksat = true := by decide

private theorem cert_m135_len6_p4 :
    certSatOk 31 cert_m135_len6_Ksat cert_m135_len6_Rsat = true := by decide

private theorem cert_m135_len6_p5 :
    certTupsOk 135 6 cert_m135_len6_tuples = true := by decide

private theorem cert_m135_len6_p6 :
    certSpanOk 135 1 cert_m135_len6_Ksat cert_m135_len6_tuples cert_m135_len6_C = true := by decide

theorem hodge_cert_m135_len6_verified :
    checkFullUnimodularCert 135 1 6 36 31 20509470
      cert_m135_len6_minorRows cert_m135_len6_minorCols cert_m135_len6_scaledInv
      cert_m135_len6_Ksat cert_m135_len6_Rsat cert_m135_len6_tuples cert_m135_len6_C = true :=
  checkFullUnimodularCert_of_parts _ _ _ _ _ _
    cert_m135_len6_p1 cert_m135_len6_p2 cert_m135_len6_p3 cert_m135_len6_p4 cert_m135_len6_p5 cert_m135_len6_p6

/-! === Complete Unimodular Fermat Certificate: m144_len4 (m=144, k=1, M=144, maxLen=4) === -/

def cert_m144_len4_minorRows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def cert_m144_len4_minorCols : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def cert_m144_len4_scaledInv : List (List Int) :=
  [
    ([(-18), 12, (-12), 6, (-18), (-6), (-30), (-12), (-30), (-18), (-18), (-12), (-12), (-18), (-18), (-30), (-12), (-30), (-6), (-18), 6, (-12), 12, (-18)] : List Int),
    ([20, (-2), (-26), (-34), 4, (-10), 2, (-32), 14, (-26), 16, (-4), 22, (-10), 26, 40, 20, 28, 16, 56, (-8), 26, (-28), 46] : List Int),
    ([6, (-24), 0, (-18), (-30), (-42), 24, 6, 12, 0, 36, 30, 30, 36, 0, 12, 6, 24, (-42), (-30), (-18), 0, (-24), 6] : List Int),
    ([(-26), 2, (-10), (-14), 14, (-32), 22, 44, (-8), 50, (-16), 52, (-52), 10, (-2), (-34), (-8), (-4), 20, (-38), 38, 16, 28, (-52)] : List Int),
    ([(-18), (-18), (-18), (-18), 6, 6, 30, 30, 12, 12, (-12), (-12), (-12), (-12), 12, 12, 30, 30, 6, 6, (-18), (-18), (-18), (-18)] : List Int),
    ([(-38), 2, (-4), (-32), 50, 40, (-8), 68, (-74), 20, (-16), (-8), (-34), 10, 46, (-22), 16, (-34), 14, (-2), 20, 22, 28, (-64)] : List Int),
    ([(-12), (-12), (-12), (-12), 30, 30, (-6), (-6), (-18), (-18), 18, 18, 18, 18, (-18), (-18), (-6), (-6), 30, 30, (-12), (-12), (-12), (-12)] : List Int),
    ([2, (-32), 16, 32, 4, 32, (-22), (-32), (-4), (-2), 22, (-16), 10, (-4), (-28), 22, 20, 4, (-20), (-22), (-20), (-10), 20, 28] : List Int),
    ([(-6), (-6), (-6), (-6), 54, 54, (-42), (-42), 30, 30, (-30), (-30), (-30), (-30), 30, 30, (-42), (-42), 54, 54, (-6), (-6), (-6), (-6)] : List Int),
    ([20, (-26), 16, 56, (-8), (-16), (-28), (-14), 32, (-2), (-26), (-4), 22, 26, (-28), (-20), (-40), (-2), 10, (-34), 4, (-10), 26, 46] : List Int),
    ([(-12), (-18), 18, 30, (-12), (-30), 6, 18, 6, (-12), (-12), 18, 18, (-12), (-12), 6, 18, 6, (-30), (-12), 30, 18, (-18), (-12)] : List Int),
    ([22, (-22), 8, 70, (-64), (-14), 34, (-34), 40, (-40), 20, (-20), 32, (-32), (-14), 14, (-8), 8, (-40), 40, (-34), (-44), 4, 74] : List Int),
    ([(-18), (-12), 30, 18, (-30), (-12), 18, 6, (-12), 6, 18, (-12), (-12), 18, 6, (-12), 6, 18, (-12), (-30), 18, 30, (-12), (-18)] : List Int),
    ([4, (-16), 26, 40, (-46), (-2), 16, (-22), 34, 26, (-28), (-32), 20, (-2), (-26), 8, 4, (-10), (-28), (-20), 14, (-26), 10, 56] : List Int),
    ([0, 12, 18, (-6), 6, 42, (-24), (-48), 30, (-12), (-18), 0, 0, (-18), (-12), 30, (-48), (-24), 42, 6, (-6), 18, 12, 0] : List Int),
    ([2, (-2), 22, (-22), (-20), 20, (-4), 4, 32, (-32), 16, (-16), 10, (-10), 20, (-20), (-22), 22, (-32), 32, 4, (-4), (-28), 28] : List Int),
    ([(-18), 6, 18, (-30), 18, 12, (-18), 12, (-6), (-12), 30, (-12), (-12), 30, (-12), (-6), 12, (-18), 12, 18, (-30), 18, 6, (-18)] : List Int),
    ([(-10), 16, 16, (-10), (-14), (-40), 8, 34, (-28), (-2), 28, 2, 28, 2, (-28), (-2), 8, 34, (-14), (-40), 16, (-10), (-10), 16] : List Int),
    ([(-30), 12, (-6), (-12), 18, (-12), 18, 12, (-18), 30, (-18), 6, 6, (-18), 30, (-18), 12, 18, (-12), 18, (-12), (-6), 12, (-30)] : List Int),
    ([(-26), 50, (-16), (-38), 38, (-20), 4, 8, (-44), 2, (-10), 52, (-52), 16, 28, 8, 34, (-22), 32, (-14), 14, 10, (-2), (-52)] : List Int),
    ([0, 18, (-12), 30, (-30), (-54), 42, 6, 6, (-18), 12, 0, 0, 12, (-18), 6, 6, 42, (-54), (-30), 30, (-12), 18, 0] : List Int),
    ([4, 26, (-28), (-20), 14, 28, 10, (-34), 22, (-16), 26, (-32), 20, (-26), 10, (-4), (-8), (-16), 2, 40, (-46), (-2), (-26), 56] : List Int),
    ([(-30), 30, (-18), 18, (-12), 12, (-18), 18, (-12), 12, (-6), 6, 6, (-6), 12, (-12), 18, (-18), 12, (-12), 18, (-18), 30, (-30)] : List Int),
    ([(-13), 43, (-20), (-28), 28, 14, (-34), 10, (-16), 22, (-32), 26, (-26), 20, (-4), 10, (-16), (-8), 40, 2, (-2), 32, (-22), (-26)] : List Int)
  ]

def cert_m144_len4_Ksat : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([(-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int)
  ]

def cert_m144_len4_Rsat : List (List Int) :=
  [
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([3, 0, (-2), (-2), 0, 0, 1, (-1), 0, 0, (-1), 0, 0, 2, (-1), 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 1, 0, (-1), 1, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 1, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2] : List Int),
    ([1, 0, 0, (-2), 0, 0, (-1), 1, 0, 0, (-1), 0, 0, 2, 1, (-1), (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([2, 0, (-1), (-3), 0, 0, 0, 0, 0, 0, (-1), 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2] : List Int),
    ([3, 0, (-2), (-3), 0, 0, 0, 0, 0, 0, (-2), 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 1, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([2, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 1] : List Int),
    ([1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 1, (-1), 0, 0, 0, 1, 1, 0, (-1), 1, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([2, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([2, 0, (-2), (-2), 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] : List Int),
    ([0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([2, 0, (-1), (-1), 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0, (-1), 0, (-1), 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] : List Int),
    ([1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([2, 0, (-1), (-1), 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0, (-1), 0, (-1), 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([(-1), 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, (-1), 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, 0, 0, (-1), 0, 0, 0, 1, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([2, 0, (-1), (-2), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([(-1), 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, (-1), 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 1, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int)
  ]

def cert_m144_len4_tuples : List (List Nat) :=
  [
    [1, 72, 73, 142],
    [2, 72, 74, 140],
    [3, 72, 75, 138],
    [4, 72, 76, 136],
    [5, 72, 77, 134],
    [6, 72, 78, 132],
    [6, 72, 96, 114],
    [6, 72, 102, 108],
    [7, 72, 79, 130],
    [8, 72, 80, 128],
    [8, 72, 96, 112],
    [9, 72, 81, 126],
    [10, 72, 82, 124],
    [11, 72, 83, 122],
    [12, 72, 84, 120],
    [12, 72, 96, 108],
    [13, 72, 85, 118],
    [14, 72, 86, 116],
    [15, 72, 87, 114],
    [16, 72, 88, 112],
    [16, 72, 96, 104],
    [17, 72, 89, 110],
    [18, 72, 90, 108],
    [19, 72, 91, 106],
    [20, 72, 92, 104],
    [21, 72, 93, 102],
    [22, 72, 94, 100],
    [23, 72, 95, 98],
    [24, 72, 96, 96],
    [25, 72, 94, 97],
    [26, 72, 92, 98],
    [27, 72, 90, 99],
    [28, 72, 88, 100],
    [29, 72, 86, 101],
    [31, 72, 82, 103],
    [33, 72, 78, 105],
    [34, 72, 76, 106],
    [35, 72, 74, 107],
    [1, 49, 97, 141],
    [2, 50, 98, 138],
    [3, 51, 99, 135],
    [4, 52, 100, 132],
    [5, 53, 101, 129],
    [7, 55, 103, 123],
    [9, 57, 105, 117],
    [10, 58, 106, 114],
    [11, 59, 107, 111]
  ]

def cert_m144_len4_C : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, (-1), 1, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 1, 0, 1, 0, (-1), 0, 0, 0, 0, (-1)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, (-1), 1, 0, 0, 1, 0, (-1), 0, 0, (-1), 0, 1, 0, (-1), 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0] : List Int),
    ([0, 0, 0, (-1), 0, 0, 1, (-1), (-1), 0, (-1), 0, 1, 0, 0, 1, 0, (-1), 0, 1, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0] : List Int),
    ([0, 0, 0, 1, 0, 0, (-1), 1, 1, 0, 1, 0, (-1), 0, 0, (-1), 0, 1, 0, (-1), 1, (-1), 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, (-1), 0, 0, 0, 0, (-1), 0, (-1), 0, 1, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0] : List Int)
  ]

private theorem cert_m144_len4_p1 :
    certDimOk 144 24 47 cert_m144_len4_Ksat cert_m144_len4_Rsat cert_m144_len4_C = true := by decide

private theorem cert_m144_len4_p2 :
    certMinorOk 144 24 22464 cert_m144_len4_minorRows cert_m144_len4_minorCols cert_m144_len4_scaledInv = true := by decide

private theorem cert_m144_len4_p3 :
    certKerOk 144 cert_m144_len4_Ksat = true := by decide

private theorem cert_m144_len4_p4 :
    certSatOk 47 cert_m144_len4_Ksat cert_m144_len4_Rsat = true := by decide

private theorem cert_m144_len4_p5 :
    certTupsOk 144 4 cert_m144_len4_tuples = true := by decide

private theorem cert_m144_len4_p6 :
    certSpanOk 144 1 cert_m144_len4_Ksat cert_m144_len4_tuples cert_m144_len4_C = true := by decide

theorem hodge_cert_m144_len4_verified :
    checkFullUnimodularCert 144 1 4 24 47 22464
      cert_m144_len4_minorRows cert_m144_len4_minorCols cert_m144_len4_scaledInv
      cert_m144_len4_Ksat cert_m144_len4_Rsat cert_m144_len4_tuples cert_m144_len4_C = true :=
  checkFullUnimodularCert_of_parts _ _ _ _ _ _
    cert_m144_len4_p1 cert_m144_len4_p2 cert_m144_len4_p3 cert_m144_len4_p4 cert_m144_len4_p5 cert_m144_len4_p6

/-! === Complete Unimodular Fermat Certificate: m150_len6 (m=150, k=1, M=150, maxLen=6) === -/

def cert_m150_len6_minorRows : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def cert_m150_len6_minorCols : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 30]
def cert_m150_len6_scaledInv : List (List Int) :=
  [
    ([(-1), 10, 3, (-15), (-6), (-27), 3, 31, (-49), (-15), 15, (-45), 42, (-45), (-24), (-40), 19, 6, (-24), 30] : List Int),
    ([(-11), (-22), 0, 0, 0, 33, (-33), (-55), 55, 0, (-33), 66, (-33), 33, 33, 55, (-22), 0, 33, (-33)] : List Int),
    ([4, (-7), (-12), (-6), (-9), (-24), 21, 8, (-2), 27, 39, (-18), (-3), 15, (-3), (-5), (-10), 9, (-3), (-21)] : List Int),
    ([5, (-17), (-15), 9, (-3), 3, 18, 10, 14, 9, (-9), (-6), (-45), 27, (-12), 2, 4, 3, 21, (-18)] : List Int),
    ([2, (-20), (-6), (-3), 12, (-12), 27, 4, (-1), (-3), 3, (-9), (-18), 24, 15, 14, (-5), (-12), 15, (-27)] : List Int),
    ([(-10), 1, (-3), 15, 6, 27, (-3), (-20), 5, (-18), (-15), 12, 24, (-21), (-9), (-4), (-8), (-6), (-9), 36] : List Int),
    ([(-15), (-15), 12, 6, 9, 24, (-21), (-30), 24, 6, (-6), 18, 3, (-15), 3, 27, (-12), (-9), 3, (-12)] : List Int),
    ([(-7), 4, 21, (-6), 24, (-24), (-12), 19, (-13), (-6), 6, (-18), 30, (-18), (-3), (-16), 1, 9, (-3), 12] : List Int),
    ([(-12), (-12), 3, 18, (-6), 39, (-30), (-24), 39, (-15), (-51), 54, (-24), 21, 9, 15, (-3), (-27), 9, (-3)] : List Int),
    ([(-2), 20, 6, 3, (-12), (-21), 6, 29, (-32), 3, 30, (-24), 18, (-24), (-15), (-14), 5, 12, (-15), 27] : List Int),
    ([3, 3, (-9), 12, (-15), (-18), 24, 6, (-18), 12, 21, (-30), 6, 3, 6, (-12), 9, 15, (-27), 9] : List Int),
    ([5, 16, 18, (-24), (-3), (-30), 18, 43, (-52), 9, 24, (-39), 21, (-6), (-12), (-31), 37, 3, (-12), 15] : List Int),
    ([(-16), (-5), 15, (-9), 3, 30, (-18), (-32), 41, (-9), (-24), 39, (-21), 6, 12, 20, (-26), (-3), 12, (-15)] : List Int),
    ([4, 26, (-12), (-6), (-9), (-24), 21, 41, (-35), (-6), 39, (-51), 30, (-18), (-3), (-38), 23, 9, (-36), 45] : List Int),
    ([(-11), 11, 0, 0, 0, 33, (-33), (-22), 22, 0, (-33), 33, 0, 0, 0, 22, (-22), 0, 0, 0] : List Int),
    ([(-6), (-6), (-15), 9, (-3), 36, (-15), (-45), 36, 9, (-42), 60, (-45), 27, 21, 24, (-18), (-30), 21, (-18)] : List Int),
    ([2, 13, (-6), (-3), 12, (-45), 27, 37, (-34), (-3), 36, (-42), 15, (-9), (-18), (-19), 28, 21, (-18), 6] : List Int),
    ([(-11), 11, 0, 0, 0, 0, 0, (-22), 22, 0, 0, 0, 33, (-33), 0, 22, (-22), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-33), 33, 0, 0, 0, 0, 33, (-33)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 33, (-33), 0, 0, 0, 0, 0, 0, (-33), 33, 0, 0, 0] : List Int)
  ]

def cert_m150_len6_Ksat : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1] : List Int),
    ([0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0] : List Int),
    ([(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 1, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 1, (-1), (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m150_len6_Rsat : List (List Int) :=
  [
    ([(-7546), 0, (-7546), 15092, 2867, (-7546), (-3773), 3773, (-7546), 11319, (-12225), 8452, 0, 0, 0, (-12225), 0, 7546, (-15092), (-12225), (-7546), 0, 11319, (-7546), 9358, 7546, (-3773), 4679, 0, (-5585), 0, 19771, (-15092), 15999, 0, (-8452), (-3773), 4679, 7546, (-7546), 0, 3773, 3773, 0, (-15998), 0, 2867, 0, 0, 11319, (-3773), 12225, 0, (-8452)] : List Int),
    ([(-7546), 0, (-7546), 15092, 2867, (-7546), (-3773), 3773, (-7546), 11319, (-12225), 8452, 0, 0, 0, (-12225), 0, 7546, (-15092), (-12225), (-7546), 0, 11319, (-7546), 9358, 7546, (-3773), 4679, 0, (-5585), 0, 19771, (-15092), 15999, 0, (-8452), (-3773), 4679, 7546, (-7546), 0, 3773, 3773, 0, (-15998), 0, 2867, 0, 0, 11319, (-3773), 12225, 0, (-8452)] : List Int),
    ([(-7410), 0, (-7412), 14822, 2816, (-7411), (-3705), 3705, (-7411), 11116, (-12006), 8301, 0, 0, 0, (-12006), 0, 7411, (-14822), (-12006), (-7412), 1, 11117, (-7411), 9191, 7411, (-3705), 4595, 0, (-5486), 0, 19417, (-14822), 15712, 0, (-8301), (-3706), 4596, 7411, (-7411), 0, 3705, 3705, 0, (-15712), 0, 2816, 0, 0, 11117, (-3705), 12006, 0, (-8301)] : List Int),
    ([(-7338), 0, (-7338), 14676, 2788, (-7338), (-3669), 3669, (-7338), 11007, (-11888), 8219, 0, 0, 0, (-11888), 0, 7338, (-14676), (-11888), (-7338), 0, 11007, (-7338), 9100, 7338, (-3669), 4550, 0, (-5431), 0, 19226, (-14676), 15558, 0, (-8219), (-3668), 4549, 7338, (-7338), 0, 3669, 3669, 0, (-15557), 0, 2788, 0, 0, 11007, (-3669), 11888, 0, (-8219)] : List Int),
    ([(-7230), 0, (-7230), 14460, 2747, (-7230), (-3615), 3615, (-7230), 10845, (-11713), 8098, 0, 0, 0, (-11713), 0, 7230, (-14460), (-11713), (-7230), 0, 10845, (-7230), 8966, 7230, (-3615), 4483, 0, (-5351), 0, 18943, (-14460), 15329, 0, (-8098), (-3615), 4483, 7230, (-7230), 0, 3615, 3615, 0, (-15328), 0, 2747, 0, 0, 10845, (-3615), 11713, 0, (-8098)] : List Int),
    ([(-7130), 0, (-7130), 14260, 2709, (-7130), (-3565), 3565, (-7130), 10695, (-11551), 7986, 0, 0, 0, (-11551), 0, 7130, (-14260), (-11551), (-7130), 0, 10695, (-7130), 8842, 7130, (-3565), 4421, 0, (-5277), 0, 18681, (-14260), 15117, 0, (-7986), (-3565), 4421, 7130, (-7130), 0, 3565, 3565, 0, (-15116), 0, 2709, 0, 0, 10695, (-3565), 11551, 0, (-7986)] : List Int),
    ([(-7022), 0, (-7022), 14044, 2668, (-7022), (-3511), 3511, (-7022), 10533, (-11376), 7865, 0, 0, 0, (-11376), 0, 7022, (-14044), (-11376), (-7022), 0, 10533, (-7022), 8708, 7022, (-3511), 4354, 0, (-5197), 0, 18398, (-14044), 14888, 0, (-7865), (-3511), 4354, 7022, (-7022), 0, 3511, 3511, 0, (-14887), 0, 2668, 0, 0, 10533, (-3511), 11376, 0, (-7865)] : List Int),
    ([(-6914), 0, (-6914), 13828, 2627, (-6914), (-3457), 3457, (-6914), 10371, (-11201), 7744, 0, 0, 0, (-11201), 0, 6914, (-13828), (-11201), (-6914), 0, 10371, (-6914), 8574, 6914, (-3457), 4287, 0, (-5117), 0, 18115, (-13828), 14659, 0, (-7744), (-3457), 4287, 6914, (-6914), 0, 3457, 3457, 0, (-14658), 0, 2627, 0, 0, 10371, (-3457), 11201, 0, (-7744)] : List Int),
    ([(-6856), 0, (-6856), 13712, 2605, (-6856), (-3428), 3428, (-6856), 10284, (-11107), 7679, 0, 0, 0, (-11107), 0, 6856, (-13712), (-11107), (-6856), 0, 10284, (-6856), 8502, 6856, (-3428), 4251, 0, (-5074), 0, 17963, (-13712), 14536, 0, (-7679), (-3428), 4251, 6856, (-6856), 0, 3428, 3428, 0, (-14535), 0, 2605, 0, 0, 10284, (-3428), 11107, 0, (-7679)] : List Int),
    ([(-6748), 0, (-6748), 13496, 2564, (-6748), (-3374), 3375, (-6748), 10122, (-10933), 7558, 0, 0, 0, (-10932), 0, 6748, (-13496), (-10932), (-6748), 0, 10122, (-6748), 8368, 6748, (-3374), 4185, 0, (-4994), 0, 17680, (-13496), 14307, 0, (-7558), (-3374), 4184, 6748, (-6748), 0, 3374, 3374, 0, (-14306), 0, 2564, 0, 0, 10122, (-3375), 10933, 1, (-7558)] : List Int),
    ([(-6590), 0, (-6590), 13180, 2504, (-6590), (-3295), 3295, (-6590), 9885, (-10676), 7381, 0, 0, 0, (-10676), 0, 6590, (-13180), (-10676), (-6590), 0, 9885, (-6590), 8172, 6590, (-3295), 4086, 0, (-4877), 0, 17266, (-13180), 13972, 0, (-7381), (-3295), 4086, 6590, (-6590), 0, 3295, 3295, 0, (-13971), 0, 2504, 0, 0, 9885, (-3295), 10676, 0, (-7381)] : List Int),
    ([(-6540), 0, (-6540), 13080, 2485, (-6540), (-3270), 3270, (-6540), 9810, (-10595), 7325, 0, 0, 0, (-10595), 0, 6540, (-13080), (-10595), (-6540), 0, 9810, (-6540), 8111, 6540, (-3270), 4055, 0, (-4840), 0, 17135, (-13080), 13866, 0, (-7325), (-3270), 4055, 6540, (-6540), 0, 3270, 3270, 0, (-13865), 0, 2485, 0, 0, 9810, (-3270), 10595, 0, (-7325)] : List Int),
    ([(-6382), 0, (-6382), 12764, 2425, (-6382), (-3191), 3191, (-6382), 9573, (-10339), 7148, 0, 0, 0, (-10339), 0, 6382, (-12764), (-10339), (-6382), 0, 9573, (-6382), 7914, 6382, (-3191), 3957, 0, (-4723), 0, 16721, (-12764), 13531, 0, (-7148), (-3191), 3957, 6382, (-6382), 0, 3191, 3191, 0, (-13530), 0, 2425, 0, 0, 9573, (-3191), 10339, 0, (-7148)] : List Int),
    ([(-6324), 0, (-6324), 12648, 2403, (-6324), (-3161), 3162, (-6325), 9486, (-10245), 7083, 0, 0, 0, (-10245), 0, 6324, (-12648), (-10245), (-6324), 0, 9486, (-6324), 7842, 6324, (-3161), 3921, 0, (-4680), 0, 16569, (-12648), 13408, 0, (-7083), (-3162), 3921, 6324, (-6324), 0, 3162, 3162, 0, (-13408), 0, 2403, 1, 0, 9487, (-3162), 10245, 0, (-7083)] : List Int),
    ([(-6182), 0, (-6182), 12364, 2349, (-6182), (-3091), 3090, (-6182), 9273, (-10014), 6924, 0, 0, 0, (-10015), 0, 6182, (-12364), (-10015), (-6182), 0, 9273, (-6182), 7666, 6182, (-3091), 3833, (-1), (-4575), 0, 16197, (-12364), 13106, 0, (-6924), (-3091), 3833, 6182, (-6182), 0, 3091, 3091, 0, (-13106), 0, 2349, 0, 0, 9273, (-3090), 10014, 0, (-6924)] : List Int),
    ([(-6058), 0, (-6058), 12116, 2302, (-6058), (-3029), 3029, (-6058), 9087, (-9814), 6785, 0, 0, 0, (-9814), 0, 6058, (-12116), (-9814), (-6058), 0, 9087, (-6058), 7512, 6058, (-3029), 3756, 0, (-4483), 0, 15872, (-12116), 12844, 0, (-6785), (-3029), 3756, 6058, (-6058), 0, 3029, 3029, 0, (-12843), 0, 2302, 0, 0, 9087, (-3029), 9814, 0, (-6785)] : List Int),
    ([(-6008), 0, (-6008), 12016, 2283, (-6008), (-3004), 3004, (-6008), 9012, (-9733), 6729, 0, 0, 0, (-9733), 0, 6008, (-12016), (-9733), (-6008), 0, 9012, (-6008), 7450, 6008, (-3004), 3725, 0, (-4446), 0, 15741, (-12016), 12738, 0, (-6729), (-3004), 3725, 6008, (-6008), 0, 3004, 3004, 0, (-12737), 0, 2283, 0, 0, 9012, (-3004), 9733, 0, (-6729)] : List Int),
    ([(-5900), 0, (-5900), 11800, 2242, (-5900), (-2950), 2950, (-5900), 8850, (-9558), 6608, 0, 0, 0, (-9558), 0, 5900, (-11800), (-9558), (-5900), 0, 8850, (-5900), 7316, 5900, (-2950), 3658, 0, (-4366), 0, 15458, (-11800), 12508, 0, (-6608), (-2950), 3658, 5900, (-5900), 0, 2950, 2950, 0, (-12508), 0, 2242, 0, 0, 8850, (-2950), 9558, 0, (-6608)] : List Int),
    ([(-5850), 0, (-5850), 11700, 2223, (-5850), (-2925), 2925, (-5850), 8775, (-9477), 6552, 0, 0, 0, (-9477), 0, 5850, (-11700), (-9477), (-5850), 0, 8775, (-5850), 7254, 5850, (-2925), 3627, 0, (-4329), 0, 15327, (-11700), 12402, 0, (-6552), (-2925), 3627, 5850, (-5850), 0, 2925, 2925, 0, (-12402), 0, 2223, 0, 0, 8775, (-2925), 9477, 0, (-6552)] : List Int),
    ([(-5700), 0, (-5700), 11400, 2166, (-5700), (-2850), 2850, (-5700), 8550, (-9234), 6384, 0, 0, 0, (-9234), 0, 5700, (-11400), (-9234), (-5700), 0, 8550, (-5700), 7068, 5700, (-2850), 3534, 0, (-4218), 0, 14934, (-11400), 12084, 0, (-6384), (-2850), 3534, 5700, (-5700), 0, 2850, 2850, 0, (-12084), 0, 2166, 0, 0, 8550, (-2850), 9234, 0, (-6384)] : List Int),
    ([(-5600), 0, (-5600), 11200, 2128, (-5600), (-2800), 2800, (-5600), 8400, (-9072), 6272, 0, 0, 0, (-9072), 0, 5600, (-11200), (-9072), (-5600), 0, 8400, (-5600), 6944, 5600, (-2800), 3472, 0, (-4144), 0, 14672, (-11200), 11872, 0, (-6272), (-2800), 3472, 5600, (-5600), 0, 2800, 2800, 0, (-11872), 0, 2128, 0, 0, 8400, (-2800), 9072, 0, (-6272)] : List Int),
    ([(-5468), 0, (-5468), 10936, 2078, (-5468), (-2734), 2734, (-5468), 8202, (-8858), 6124, 0, 0, 0, (-8858), 0, 5468, (-10936), (-8858), (-5468), 0, 8202, (-5468), 6780, 5468, (-2734), 3390, 0, (-4046), 0, 14326, (-10936), 11593, 0, (-6124), (-2734), 3390, 5468, (-5468), 0, 2734, 2734, 0, (-11592), 0, 2077, 0, 0, 8202, (-2734), 8858, 0, (-6124)] : List Int),
    ([(-5364), (-1), (-5364), 10728, 2038, (-5364), (-2681), 2682, (-5364), 8045, (-8690), 6008, 0, 0, 0, (-8690), 0, 5364, (-10728), (-8690), (-5365), 0, 8045, (-5364), 6652, 5364, (-2681), 3326, 0, (-3971), (-1), 14053, (-10728), 11372, 0, (-6008), (-2681), 3326, 5364, (-5364), 0, 2681, 2681, 0, (-11372), 0, 2038, 0, 0, 8046, (-2682), 8690, 0, (-6008)] : List Int),
    ([(-5290), 0, (-5290), 10580, 2010, (-5290), (-2645), 2645, (-5290), 7935, (-8570), 5925, 0, 0, 0, (-8570), 0, 5290, (-10580), (-8570), (-5290), 0, 7935, (-5290), 6561, 5290, (-2645), 3280, 0, (-3916), 0, 13860, (-10580), 11216, 0, (-5925), (-2645), 3280, 5290, (-5290), 0, 2645, 2645, 0, (-11215), 0, 2010, 0, 0, 7935, (-2645), 8570, 0, (-5925)] : List Int),
    ([(-5174), 0, (-5174), 10348, 1966, (-5174), (-2588), 2587, (-5174), 7762, (-8384), 5796, 0, (-1), 0, (-8384), 0, 5174, (-10348), (-8384), (-5174), 0, 7762, (-5174), 6418, 5174, (-2588), 3210, 0, (-3830), 0, 13558, (-10348), 10972, 0, (-5796), (-2588), 3208, 5174, (-5174), 0, 2588, 2588, 0, (-10970), 0, 1966, 0, 0, 7762, (-2588), 8384, 0, (-5796)] : List Int),
    ([(-5009), 0, (-5009), 10018, 1903, (-5009), (-2505), 2505, (-5009), 7514, (-8115), 5610, 0, 0, 0, (-8115), 0, 5009, (-10018), (-8115), (-5009), 0, 7513, (-5009), 6212, 5009, (-2505), 3106, 0, (-3707), 0, 13124, (-10018), 10621, 0, (-5610), (-2504), 3105, 5009, (-5009), 0, 2505, 2505, 0, (-10619), 0, 1903, 0, 0, 7513, (-2505), 8115, 0, (-5610)] : List Int),
    ([(-4982), 0, (-4982), 9963, 1893, (-4982), (-2490), 2491, (-4982), 7472, (-8071), 5580, 0, 0, 0, (-8071), 0, 4982, (-9964), (-8071), (-4982), 0, 7472, (-4981), 6179, 4982, (-2490), 3089, 0, (-3688), (-1), 13052, (-9964), 10562, 0, (-5580), (-2491), 3090, 4982, (-4982), 0, 2490, 2490, 0, (-10562), 0, 1893, 0, 0, 7473, (-2491), 8071, 0, (-5580)] : List Int),
    ([(-4793), 0, (-4793), 9586, 1822, (-4793), (-2396), 2396, (-4793), 7189, (-7764), 5368, 0, 0, 0, (-7765), 0, 4793, (-9586), (-7765), (-4793), 0, 7190, (-4793), 5943, 4793, (-2396), 2971, 0, (-3547), 0, 12558, (-9586), 10161, 0, (-5368), (-2397), 2972, 4793, (-4793), 0, 2396, 2396, 0, (-10161), 0, 1821, 0, 0, 7190, (-2396), 7764, 0, (-5368)] : List Int),
    ([(-4774), 0, (-4774), 9548, 1813, (-4775), (-2387), 2387, (-4774), 7161, (-7734), 5347, 0, 0, 0, (-7734), 0, 4774, (-9548), (-7734), (-4774), 0, 7161, (-4775), 5920, 4774, (-2387), 2960, 0, (-3534), 0, 12508, (-9548), 10121, 0, (-5347), (-2386), 2960, 4774, (-4774), 0, 2387, 2387, 0, (-10121), 0, 1814, 0, 0, 7161, (-2387), 7734, 0, (-5347)] : List Int),
    ([(-4643), 0, (-4643), 9286, 1764, (-4643), (-2321), 2321, (-4643), 6964, (-7521), 5200, 0, 0, 0, (-7521), 0, 4643, (-9286), (-7521), (-4643), 0, 6964, (-4643), 5757, 4643, (-2321), 2879, 0, (-3436), 0, 12164, (-9286), 9843, 0, (-5200), (-2321), 2879, 4643, (-4643), 0, 2321, 2321, 0, (-9843), 0, 1764, 0, 0, 6964, (-2321), 7521, 0, (-5200)] : List Int),
    ([(-4577), 0, (-4576), 9153, 1739, (-4577), (-2288), 2288, (-4576), 6865, (-7414), 5126, 0, 0, 0, (-7415), (-1), 4577, (-9153), (-7415), (-4576), 0, 6865, (-4577), 5675, 4576, (-2289), 2838, 0, (-3388), 0, 11991, (-9153), 9702, 0, (-5126), (-2288), 2838, 4577, (-4577), 0, 2288, 2288, 0, (-9702), 0, 1739, 0, 0, 6865, (-2288), 7414, 0, (-5126)] : List Int),
    ([(-4408), 0, (-4408), 8816, 1675, (-4408), (-2204), 2204, (-4408), 6612, (-7141), 4937, 0, 0, 0, (-7141), 0, 4408, (-8816), (-7141), (-4408), 0, 6612, (-4408), 5466, 4408, (-2204), 2733, 0, (-3262), 0, 11549, (-8816), 9346, 0, (-4937), (-2204), 2733, 4408, (-4408), 0, 2204, 2204, 0, (-9345), (-1), 1675, 0, 0, 6612, (-2204), 7141, 0, (-4937)] : List Int),
    ([(-4366), 0, (-4366), 8732, 1659, (-4366), (-2182), 2183, (-4366), 6548, (-7073), 4890, 0, 0, 0, (-7073), 0, 4366, (-8732), (-7073), (-4367), 0, 6548, (-4365), 5414, 4366, (-2182), 2707, 0, (-3231), (-1), 11438, (-8732), 9257, 1, (-4890), (-2183), 2707, 4366, (-4366), 0, 2183, 2183, 0, (-9257), 0, 1659, 0, 0, 6549, (-2183), 7073, 0, (-4890)] : List Int),
    ([(-4222), 0, (-4222), 8444, 1604, (-4222), (-2112), 2111, (-4222), 6334, (-6840), 4729, 0, 0, 0, (-6840), 0, 4222, (-8444), (-6840), (-4222), 0, 6334, (-4223), 5235, 4222, (-2112), 2618, 0, (-3124), 1, 11063, (-8444), 8951, 0, (-4729), (-2111), 2617, 4222, (-4222), 0, 2112, 2112, (-1), (-8950), 0, 1604, 0, 0, 6333, (-2111), 6840, 0, (-4729)] : List Int),
    ([(-4126), 0, (-4126), 8252, 1568, (-4126), (-2064), 2063, (-4126), 6190, (-6686), 4622, 0, 0, 0, (-6686), 0, 4126, (-8252), (-6686), (-4126), 0, 6190, (-4126), 5118, 4126, (-2064), 2559, 0, (-3054), 0, 10812, (-8252), 8749, 0, (-4622), (-2064), 2558, 4126, (-4126), 0, 2064, 2064, 0, (-8748), 0, 1568, 0, 0, 6190, (-2063), 6685, 0, (-4622)] : List Int),
    ([(-4037), 0, (-4036), 8073, 1534, (-4037), (-2018), 2018, (-4037), 6055, (-6539), 4521, 0, 0, 0, (-6540), 0, 4037, (-8073), (-6540), (-4036), 0, 6055, (-4037), 5006, 4037, (-2018), 2503, 0, (-2988), 0, 10576, (-8073), 8557, 0, (-4521), (-2018), 2503, 4037, (-4037), 0, 2018, 2018, 0, (-8557), 0, 1534, 0, 0, 6055, (-2018), 6539, 0, (-4521)] : List Int),
    ([(-3876), 0, (-3877), 7753, 1473, (-3876), (-1938), 1938, (-3876), 5814, (-6280), 4342, 0, 0, (-1), (-6280), 0, 3876, (-7753), (-6279), (-3877), 0, 5815, (-3876), 4807, 3877, (-1938), 2403, 0, (-2868), 0, 10156, (-7753), 8219, 0, (-4341), (-1939), 2404, 3876, (-3876), 0, 1938, 1938, 0, (-8219), 0, 1473, 0, 0, 5815, (-1938), 6280, 0, (-4342)] : List Int),
    ([(-3876), 0, (-3877), 7753, 1473, (-3876), (-1938), 1938, (-3876), 5814, (-6280), 4342, 0, 0, 0, (-6279), 0, 3876, (-7753), (-6279), (-3877), 0, 5815, (-3876), 4807, 3877, (-1938), 2403, 0, (-2868), 0, 10156, (-7753), 8219, 0, (-4341), (-1939), 2404, 3876, (-3876), 0, 1938, 1938, 0, (-8219), 0, 1473, 0, 0, 5815, (-1938), 6280, 0, (-4342)] : List Int),
    ([(-3756), 0, (-3755), 7511, 1427, (-3756), (-1878), 1878, (-3756), 5634, (-6084), 4206, 0, 0, 0, (-6084), 0, 3756, (-7512), (-6084), (-3755), 0, 5633, (-3756), 4657, 3756, (-1878), 2329, 0, (-2779), 0, 9840, (-7511), 7962, 0, (-4206), (-1877), 2328, 3756, (-3756), 0, 1878, 1878, 0, (-7961), 0, 1427, 0, 0, 5633, (-1878), 6084, 0, (-4206)] : List Int),
    ([(-3644), 0, (-3644), 7288, 1385, (-3644), (-1823), 1822, (-3644), 5467, (-5905), 4082, 0, 0, 0, (-5905), 0, 3644, (-7288), (-5905), (-3644), 0, 5467, (-3644), 4520, 3644, (-1823), 2260, 0, (-2697), 0, 9549, (-7288), 7727, 0, (-4082), (-1823), 2259, 3644, (-3644), 0, 1823, 1823, 0, (-7726), 0, 1385, 0, 0, 5467, (-1822), 5905, 0, (-4082)] : List Int),
    ([(-3524), 0, (-3524), 7049, 1339, (-3524), (-1763), 1762, (-3524), 5287, (-5709), 3947, 0, 0, 0, (-5709), 0, 3525, (-7049), (-5709), (-3524), 0, 5287, (-3525), 4369, 3524, (-1763), 2185, 0, (-2607), 1, 9234, (-7049), 7471, 0, (-3947), (-1762), 2184, 3525, (-3524), 0, 1763, 1763, 0, (-7471), 0, 1339, 0, 0, 5286, (-1762), 5709, 0, (-3947)] : List Int),
    ([(-3410), 0, (-3410), 6820, 1295, (-3410), (-1705), 1705, (-3410), 5115, (-5524), 3819, 0, 0, 0, (-5524), 0, 3410, (-6820), (-5524), (-3410), 0, 5115, (-3410), 4228, 3410, (-1705), 2114, 0, (-2523), 0, 8934, (-6820), 7230, 0, (-3819), (-1705), 2114, 3410, (-3410), 0, 1705, 1705, 0, (-7230), 0, 1296, 0, 0, 5115, (-1705), 5524, 0, (-3819)] : List Int),
    ([(-3284), 0, (-3287), 6571, 1249, (-3285), (-1643), 1643, (-3286), 4928, (-5323), 3680, 0, 0, 0, (-5322), 1, 3285, (-6571), (-5322), (-3287), 0, 4929, (-3286), 4074, 3286, (-1642), 2037, 0, (-2431), 0, 8608, (-6571), 6967, 0, (-3680), (-1643), 2037, 3285, (-3285), 0, 1642, 1643, 0, (-6966), 0, 1248, 0, 1, 4929, (-1643), 5323, 0, (-3680)] : List Int),
    ([(-3204), 0, (-3203), 6407, 1217, (-3204), (-1602), 1602, (-3203), 4806, (-5190), 3588, 0, 0, 0, (-5191), 0, 3204, (-6407), (-5191), (-3203), 0, 4805, (-3204), 3973, 3203, (-1603), 1987, 0, (-2372), 0, 8394, (-6407), 6792, 0, (-3589), (-1601), 1986, 3204, (-3204), 0, 1602, 1602, 0, (-6791), 0, 1217, 0, 0, 4805, (-1602), 5190, 0, (-3588)] : List Int),
    ([(-3104), 0, (-3104), 6208, 1179, (-3104), (-1551), 1552, (-3104), 4655, (-5028), 3477, 0, 0, 0, (-5027), 0, 3104, (-6208), (-5027), (-3104), 0, 4655, (-3104), 3848, 3104, (-1551), 1925, 0, (-2297), 0, 8131, (-6208), 6580, 0, (-3476), (-1551), 1925, 3104, (-3104), 0, 1551, 1551, 0, (-6580), 0, 1179, 0, 0, 4655, (-1552), 5028, 0, (-3476)] : List Int),
    ([(-2988), 0, (-2988), 5976, 1135, (-2988), (-1494), 1494, (-2988), 4482, (-4841), 3347, 0, 0, 0, (-4841), 0, 2988, (-5976), (-4841), (-2988), 0, 4482, (-2989), 3705, 2988, (-1494), 1853, 0, (-2212), 0, 7829, (-5976), 6334, 0, (-3347), (-1493), 1852, 2988, (-2988), 0, 1494, 1494, 0, (-6334), 0, 1135, 0, 0, 4482, (-1494), 4841, 0, (-3347)] : List Int),
    ([(-2819), 0, (-2820), 5639, 1072, (-2819), (-1409), 1409, (-2820), 4229, (-4567), 3158, 0, 0, 0, (-4567), 0, 2819, (-5639), (-4567), (-2820), 0, 4230, (-2819), 3496, 2820, (-1409), 1747, 0, (-2086), 0, 7387, (-5639), 5978, 0, (-3157), (-1411), 1749, 2819, (-2819), 0, 1409, 1409, 0, (-5978), 0, 1071, 0, 0, 4230, (-1409), 4567, 0, (-3158)] : List Int),
    ([(-2792), 0, (-2792), 5584, 1061, (-2792), (-1395), 1396, (-2792), 4187, (-4523), 3127, 0, 0, 0, (-4523), 0, 2792, (-5584), (-4523), (-2792), 0, 4187, (-2791), 3463, 2792, (-1395), 1731, 0, (-2067), (-1), 7314, (-5584), 5920, 0, (-3127), (-1396), 1732, 2792, (-2792), 0, 1395, 1395, 0, (-5920), 0, 1061, 0, 0, 4188, (-1396), 4523, 0, (-3127)] : List Int),
    ([(-2633), 0, (-2632), 5266, 1000, (-2633), (-1318), 1317, (-2633), 3951, (-4266), 2949, 0, 0, 0, (-4266), 0, 2633, (-5266), (-4266), (-2632), 0, 3950, (-2634), 3265, 2633, (-1318), 1633, 0, (-1948), 1, 6900, (-5266), 5583, 0, (-2949), (-1316), 1631, 2633, (-2633), 0, 1318, 1318, 0, (-5581), 0, 1000, 0, 0, 3949, (-1317), 4266, 0, (-2949)] : List Int),
    ([(-2587), 0, (-2587), 5174, 983, (-2587), (-1294), 1294, (-2587), 3881, (-4192), 2898, 0, 0, 0, (-4192), 0, 2587, (-5174), (-4192), (-2587), 0, 3881, (-2587), 3209, 2587, (-1294), 1605, 0, (-1915), 0, 6779, (-5174), 5486, 0, (-2898), (-1294), 1604, 2587, (-2587), 0, 1294, 1294, 0, (-5485), 0, 983, 0, 0, 3881, (-1294), 4192, 0, (-2898)] : List Int),
    ([(-2497), 0, (-2498), 4996, 949, (-2498), (-1250), 1249, (-2498), 3748, (-4047), 2798, 0, 0, 0, (-4047), 0, 2498, (-4996), (-4047), (-2498), 0, 3748, (-2499), 3098, 2498, (-1250), 1549, 0, (-1849), 1, 6546, (-4996), 5296, 0, (-2798), (-1249), 1548, 2498, (-2498), 0, 1250, 1250, 0, (-5295), 0, 949, 0, 0, 3747, (-1249), 4047, 0, (-2798)] : List Int),
    ([(-2376), 0, (-2376), 4752, 903, (-2376), (-1187), 1188, (-2376), 3563, (-3849), 2661, 0, 0, 0, (-3849), 0, 2376, (-4752), (-3849), (-2377), 0, 3563, (-2375), 2947, 2376, (-1187), 1473, 0, (-1759), (-1), 6224, (-4752), 5038, 0, (-2661), (-1188), 1474, 2376, (-2376), 0, 1187, 1187, 0, (-5038), 0, 903, 0, 0, 3564, (-1188), 3849, 0, (-2661)] : List Int),
    ([(-2264), 0, (-2265), 4529, 861, (-2264), (-1131), 1132, (-2265), 3396, (-3668), 2536, 0, 0, 0, (-3667), 0, 2264, (-4529), (-3667), (-2265), 0, 3397, (-2264), 2807, 2265, (-1131), 1403, 0, (-1674), 0, 5932, (-4529), 4801, 0, (-2535), (-1133), 1404, 2264, (-2264), 0, 1132, 1132, 0, (-4801), 0, 860, 0, 0, 3397, (-1132), 3668, 0, (-2536)] : List Int),
    ([(-2190), 0, (-2190), 4380, 832, (-2190), (-1095), 1095, (-2190), 3285, (-3548), 2453, 0, 0, 0, (-3548), 0, 2190, (-4380), (-3548), (-2190), 0, 3285, (-2190), 2716, 2190, (-1095), 1358, 0, (-1621), 0, 5738, (-4380), 4642, 0, (-2453), (-1095), 1358, 2190, (-2190), 0, 1095, 1095, 0, (-4642), 0, 832, 0, 0, 3285, (-1095), 3548, 0, (-2453)] : List Int),
    ([(-2056), 0, (-2056), 4112, 781, (-2056), (-1027), 1028, (-2056), 3083, (-3329), 2302, 0, 0, 0, (-3329), 0, 2056, (-4112), (-3329), (-2056), 0, 3083, (-2056), 2548, 2056, (-1027), 1274, 0, (-1521), 0, 5385, (-4112), 4357, 0, (-2302), (-1027), 1275, 2056, (-2056), 0, 1027, 1027, 0, (-4358), 0, 781, 0, 0, 3083, (-1027), 3329, 0, (-2302)] : List Int),
    ([(-1974), 0, (-1973), 3947, 750, (-1974), (-987), 987, (-1973), 2961, (-3197), 2210, 0, 0, 0, (-3198), 0, 1974, (-3947), (-3198), (-1973), 0, 2960, (-1974), 2447, 1973, (-987), 1224, 0, (-1461), 0, 5171, (-3947), 4183, 0, (-2211), (-986), 1223, 1974, (-1974), 0, 987, 987, 0, (-4183), 0, 750, 0, 0, 2960, (-987), 3197, 0, (-2210)] : List Int),
    ([(-1863), 0, (-1864), 3727, 708, (-1863), (-932), 932, (-1863), 2795, (-3019), 2087, 0, 0, 0, (-3018), 0, 1864, (-3727), (-3018), (-1864), 0, 2795, (-1863), 2310, 1863, (-932), 1155, 0, (-1378), 0, 4882, (-3727), 3951, 0, (-2087), (-932), 1155, 1863, (-1863), 0, 932, 932, 0, (-3951), 0, 708, 0, 0, 2795, (-932), 3019, 0, (-2087)] : List Int),
    ([(-1786), 0, (-1786), 3572, 678, (-1786), (-893), 893, (-1786), 2679, (-2893), 2000, 0, 0, 0, (-2893), 0, 1786, (-3572), (-2893), (-1786), 0, 2679, (-1786), 2215, 1786, (-893), 1107, 0, (-1322), 0, 4679, (-3572), 3787, 0, (-2000), (-893), 1108, 1786, (-1786), 0, 893, 893, 0, (-3787), 0, 679, 0, 0, 2679, (-893), 2893, 0, (-2000)] : List Int),
    ([(-1650), 0, (-1650), 3300, 627, (-1650), (-825), 825, (-1650), 2475, (-2673), 1848, 0, 0, 0, (-2673), 0, 1650, (-3300), (-2673), (-1650), 0, 2475, (-1650), 2046, 1650, (-825), 1023, 0, (-1221), 0, 4323, (-3300), 3498, 0, (-1848), (-825), 1023, 1650, (-1650), 0, 825, 825, 0, (-3498), 0, 627, 0, 0, 2475, (-825), 2673, 0, (-1848)] : List Int),
    ([(-1539), 0, (-1539), 3078, 585, (-1539), (-770), 769, (-1539), 2309, (-2493), 1724, 0, 0, 0, (-2494), 0, 1539, (-3078), (-2494), (-1539), 0, 2309, (-1539), 1909, 1539, (-770), 954, 0, (-1139), 0, 4033, (-3078), 3263, 0, (-1724), (-770), 954, 1539, (-1539), 0, 770, 770, 0, (-3263), 0, 585, 0, 0, 2309, (-769), 2493, 0, (-1724)] : List Int),
    ([(-1531), 0, (-1532), 3063, 581, (-1532), (-766), 766, (-1532), 2297, (-2481), 1715, 0, 0, 0, (-2480), 1, 1531, (-3063), (-2480), (-1532), 0, 2297, (-1532), 1899, 1532, (-765), 950, 0, (-1133), 0, 4012, (-3063), 3247, 0, (-1715), (-765), 949, 1531, (-1531), 1, 766, 766, 0, (-3247), 0, 582, 0, 0, 2297, (-766), 2481, 0, (-1715)] : List Int),
    ([(-1373), 0, (-1373), 2746, 522, (-1373), (-686), 686, (-1373), 2059, (-2224), 1538, 0, 0, 0, (-2224), 0, 1373, (-2746), (-2224), (-1373), 0, 2060, (-1373), 1702, 1373, (-686), 851, 0, (-1016), 0, 3597, (-2746), 2910, 0, (-1537), (-687), 852, 1373, (-1373), 0, 686, 686, 0, (-2911), 0, 522, 0, 0, 2060, (-686), 2224, 0, (-1538)] : List Int),
    ([(-1250), 0, (-1250), 2500, 475, (-1250), (-625), 625, (-1250), 1875, (-2025), 1400, 0, 0, 0, (-2025), 0, 1250, (-2500), (-2025), (-1250), 0, 1875, (-1250), 1550, 1250, (-625), 775, 0, (-925), 0, 3275, (-2500), 2650, 0, (-1400), (-625), 775, 1250, (-1250), 0, 625, 625, 0, (-2650), 0, 475, 0, 0, 1875, (-625), 2025, 0, (-1400)] : List Int),
    ([(-1122), 0, (-1122), 2244, 426, (-1122), (-561), 561, (-1122), 1683, (-1818), 1257, 0, 0, 0, (-1818), 0, 1122, (-2244), (-1818), (-1122), 0, 1683, (-1122), 1392, 1122, (-561), 696, 0, (-831), 0, 2940, (-2244), 2379, 0, (-1257), (-561), 696, 1122, (-1122), 0, 561, 561, 0, (-2379), 0, 426, 0, 0, 1683, (-561), 1818, 0, (-1257)] : List Int),
    ([(-1048), 0, (-1048), 2096, 398, (-1048), (-524), 525, (-1048), 1572, (-1699), 1174, 1, 0, 0, (-1698), 0, 1048, (-2096), (-1698), (-1048), 0, 1572, (-1048), 1300, 1048, (-524), 651, 0, (-776), 0, 2746, (-2096), 2223, 0, (-1174), (-524), 650, 1048, (-1048), 0, 524, 524, 0, (-2222), 0, 398, 0, 0, 1572, (-525), 1699, 0, (-1174)] : List Int),
    ([(-956), 0, (-956), 1912, 363, (-956), (-478), 478, (-956), 1434, (-1549), 1071, 0, 0, 0, (-1549), 0, 956, (-1912), (-1549), (-956), 0, 1434, (-956), 1186, 956, (-478), 593, 0, (-708), 0, 2505, (-1912), 2027, 0, (-1071), (-478), 593, 956, (-956), 0, 478, 478, 0, (-2027), 0, 363, 0, 0, 1434, (-478), 1549, 0, (-1071)] : List Int),
    ([(-856), 0, (-856), 1712, 325, (-856), (-428), 428, (-856), 1284, (-1387), 959, 0, 0, 0, (-1387), 0, 856, (-1712), (-1387), (-856), 0, 1284, (-856), 1062, 856, (-428), 531, 0, (-634), 0, 2243, (-1712), 1815, 0, (-959), (-428), 530, 856, (-856), 0, 429, 428, 0, (-1815), 0, 325, 0, 0, 1284, (-428), 1387, 0, (-959)] : List Int),
    ([(-698), 0, (-698), 1396, 265, (-698), (-349), 349, (-698), 1047, (-1131), 782, 0, 0, 0, (-1131), 0, 698, (-1396), (-1131), (-698), 0, 1047, (-698), 866, 698, (-349), 433, 0, (-517), 0, 1829, (-1396), 1480, 0, (-782), (-349), 433, 698, (-698), 0, 349, 349, 0, (-1480), 0, 265, 0, 0, 1047, (-349), 1131, 0, (-782)] : List Int),
    ([(-590), 0, (-590), 1180, 224, (-590), (-295), 295, (-590), 885, (-956), 661, 0, 0, 0, (-956), 0, 590, (-1180), (-956), (-590), 0, 885, (-590), 732, 590, (-295), 366, 0, (-437), 0, 1546, (-1180), 1251, 0, (-661), (-295), 366, 590, (-590), 0, 295, 295, 0, (-1251), 0, 224, 0, 0, 885, (-295), 956, 0, (-661)] : List Int),
    ([(-482), 0, (-482), 964, 183, (-482), (-241), 241, (-482), 723, (-781), 540, 0, 0, 0, (-781), 0, 482, (-964), (-781), (-482), 0, 723, (-482), 598, 482, (-241), 299, 0, (-357), 0, 1263, (-964), 1022, 0, (-540), (-241), 299, 482, (-482), 0, 241, 241, 0, (-1022), 0, 183, 0, 0, 723, (-241), 781, 0, (-540)] : List Int),
    ([(-424), 0, (-424), 848, 161, (-424), (-212), 212, (-424), 636, (-687), 475, 0, 0, 0, (-687), 0, 424, (-848), (-687), (-424), 0, 636, (-424), 526, 424, (-212), 263, 0, (-314), 0, 1111, (-848), 899, 0, (-475), (-212), 263, 424, (-424), 0, 212, 212, 0, (-899), 0, 161, 0, 0, 636, (-212), 687, 0, (-475)] : List Int),
    ([(-281), 0, (-281), 562, 107, (-281), (-140), 140, (-281), 421, (-455), 315, 0, 0, 0, (-456), 0, 281, (-562), (-456), (-281), 0, 422, (-281), 349, 281, (-140), 174, 0, (-209), 0, 736, (-562), 595, 0, (-315), (-141), 175, 281, (-281), 0, 140, 140, 0, (-596), 0, 107, 0, 0, 422, (-140), 455, 0, (-315)] : List Int),
    ([(-208), 0, (-208), 416, 79, (-208), (-104), 104, (-208), 312, (-337), 233, 0, 0, 0, (-337), 0, 208, (-416), (-337), (-208), 0, 313, (-208), 258, 208, (-104), 129, 0, (-154), 0, 545, (-416), 441, 0, (-233), (-105), 130, 208, (-208), 0, 104, 104, 0, (-441), 0, 79, 0, 0, 312, (-104), 337, 0, (-233)] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int)
  ]

def cert_m150_len6_tuples : List (List Nat) :=
  [
    [1, 75, 76, 148],
    [2, 75, 77, 146],
    [3, 75, 78, 144],
    [4, 75, 79, 142],
    [5, 75, 80, 140],
    [5, 75, 85, 135],
    [5, 75, 95, 125],
    [5, 75, 100, 120],
    [5, 75, 105, 115],
    [6, 75, 81, 138],
    [7, 75, 82, 136],
    [8, 75, 83, 134],
    [9, 75, 84, 132],
    [10, 75, 85, 130],
    [10, 75, 105, 110],
    [11, 75, 86, 128],
    [12, 75, 87, 126],
    [13, 75, 88, 124],
    [14, 75, 89, 122],
    [15, 75, 90, 120],
    [15, 75, 95, 115],
    [16, 75, 91, 118],
    [17, 75, 92, 116],
    [18, 75, 93, 114],
    [19, 75, 94, 112],
    [21, 75, 96, 108],
    [22, 75, 97, 106],
    [23, 75, 98, 104],
    [24, 75, 99, 102],
    [25, 75, 100, 100],
    [26, 75, 98, 101],
    [27, 75, 96, 102],
    [28, 75, 94, 103],
    [29, 75, 92, 104],
    [31, 75, 88, 106],
    [32, 75, 86, 107],
    [33, 75, 84, 108],
    [34, 75, 82, 109],
    [36, 75, 78, 111],
    [37, 75, 76, 112],
    [1, 51, 101, 147],
    [2, 52, 102, 144],
    [3, 53, 103, 141],
    [4, 54, 104, 138],
    [6, 56, 106, 132],
    [7, 57, 107, 129],
    [8, 58, 108, 126],
    [9, 59, 109, 123],
    [11, 61, 111, 117],
    [12, 62, 112, 114],
    [1, 31, 61, 91, 121, 145],
    [1, 39, 66, 101, 120, 123],
    [2, 32, 62, 92, 122, 140],
    [3, 21, 77, 90, 127, 132]
  ]

def cert_m150_len6_C : List (List Int) :=
  [
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, (-1), 2, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([(-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, (-1), 1, 0, (-1), 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, (-1), 0, 0, (-1), 0, 0, 1, 0, 0, 1, (-1), (-1), 0, 0, (-1), (-1), 0, 0, 0, 1, 1, 0, 0, 1, 1, (-1), (-1), 0, 0, (-1), 0, 1, 1, (-1), (-1), 1, 1, 0, 0, 0, 0, (-1)] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-2), 0, 0, (-1), 0, 0, 1, 0, 0, 1, 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, (-1), (-1), 0, 0, 0, (-1), 0, 1, (-1), 0, 1, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, (-1), 0, 0, 1, 0, 0, 1, 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, (-1), 0, 0, 0, (-1), 0, 1, (-1), 0, 0, 1, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, (-1), 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 1, 1, (-1), 0, 0, 0, (-1), 0, 0, 1, (-1), (-1), 1, 0, 0, 0, 0, (-1), 1, (-1), 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 1, (-1), 0, 0] : List Int),
    ([0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, 0, 0, 0, (-1), 1, 0, (-1), 1, 1, 1, 0, 0, 0, 0, (-1), 0, 1, (-1), (-1), 0, 0, 1, 1, (-1), 1, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Int),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0] : List Int)
  ]

private theorem cert_m150_len6_p1 :
    certDimOk 150 20 54 cert_m150_len6_Ksat cert_m150_len6_Rsat cert_m150_len6_C = true := by decide

private theorem cert_m150_len6_p2 :
    certMinorOk 150 20 9900 cert_m150_len6_minorRows cert_m150_len6_minorCols cert_m150_len6_scaledInv = true := by decide

private theorem cert_m150_len6_p3 :
    certKerOk 150 cert_m150_len6_Ksat = true := by decide

private theorem cert_m150_len6_p4 :
    certSatOk 54 cert_m150_len6_Ksat cert_m150_len6_Rsat = true := by decide

private theorem cert_m150_len6_p5 :
    certTupsOk 150 6 cert_m150_len6_tuples = true := by decide

private theorem cert_m150_len6_p6 :
    certSpanOk 150 1 cert_m150_len6_Ksat cert_m150_len6_tuples cert_m150_len6_C = true := by decide

theorem hodge_cert_m150_len6_verified :
    checkFullUnimodularCert 150 1 6 20 54 9900
      cert_m150_len6_minorRows cert_m150_len6_minorCols cert_m150_len6_scaledInv
      cert_m150_len6_Ksat cert_m150_len6_Rsat cert_m150_len6_tuples cert_m150_len6_C = true :=
  checkFullUnimodularCert_of_parts _ _ _ _ _ _
    cert_m150_len6_p1 cert_m150_len6_p2 cert_m150_len6_p3 cert_m150_len6_p4 cert_m150_len6_p5 cert_m150_len6_p6

/-! ==========================================================================
    SECTION 3: SHIODA (1986) SMOOTH ORDINARY P^{n+1} DELSARTE/KLEIN CHAIN
               (ALL 10 CERTIFIED SMOOTH FAMILIES IN m_min in [65..150])
    ========================================================================== -/

def getColInt (M : List (List Int)) (k : Nat) : List Int :=
  M.map (fun row => row.getD k 0)

def matMulInt (A B : List (List Int)) : List (List Int) :=
  let n := match B with | [] => 0 | r :: _ => r.length
  A.map (fun row => (List.range n).map (fun k => dotList row (getColInt B k)))

def allNonNegMat (B : List (List Int)) : Bool :=
  B.all (fun row => row.all (fun x => x ≥ 0))

def checkRowSumsEqual (B : List (List Int)) (s : Int) : Bool :=
  B.all (fun row => row.foldl (· + ·) 0 == s)

def checkDelsarteTarget (P : List (List Int)) (m r_const : Int) : Bool :=
  let N := P.length
  (List.range N).all (fun i =>
    let row := P.getD i []
    (List.range N).all (fun k =>
      row.getD k 0 == (if i == k then m else 0) + r_const))

/-- Exact Jacobian smoothness criterion for an ordinary projective Delsarte/Klein hypersurface
    in P^{N-1} (Kreuzer-Skarke Thom-Sebastiani invertible-polynomial form):
    uniform degree d >= 3, every row is either y_j^d or y_j^{d-1} y_k (k != j),
    every coordinate j appears as a unique degree >= d-1 root variable (out-degree <= 1),
    and no two pointing monomials point to the same variable (in-degree <= 1).
    This rejects branching singular hypersurfaces such as y_0^3 + y_0*y_1^2 + y_0*y_2^2. -/
def checkSmoothOrdinaryDelsarte (A : List (List Int)) : Bool :=
  let N := A.length
  match A with
  | [] => false
  | row0 :: _ =>
    let d := row0.foldl (· + ·) 0
    if d < 3 then false
    else
      let allUniform := A.all (fun row => row.length == N && row.foldl (· + ·) 0 == d)
      let rowsValid := A.all (fun row =>
        let nz := row.filter (fun x => x > 0)
        let nonNeg := row.all (fun x => x ≥ 0)
        nonNeg && ((nz == [d]) || (nz == [d - 1, 1]) || (nz == [1, d - 1])))
      let rootsDistinct := (List.range N).all (fun j =>
        let col := getColInt A j
        (col.filter (fun x => x ≥ d - 1)).length == 1)
      let inDegLeOne := (List.range N).all (fun j =>
        let col := getColInt A j
        (col.filter (fun x => x == 1)).length ≤ 1)
      allUniform && rowsValid && rootsDistinct && inDegLeOne

/-- Complete Shioda (1986) monomial domination certificate:
    B >= 0, uniform row sum s (homogeneity in P^{N-1}), and A * B = m*I + r_const * 11^T.
    Note: m > 0 and r_const >= 0 implies det(A*B) = m^{N-1}*(m + N*r_const) > 0, so det(B) != 0! -/
def verifyDelsarteDomination (A B : List (List Int)) (m s r_const : Int) : Bool :=
  m > 0 && r_const ≥ 0 &&
  allNonNegMat B &&
  checkRowSumsEqual B s &&
  checkDelsarteTarget (matMulInt A B) m r_const

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_PHASE1_FERMAT): m72_chain2_d9 (delsarte_chain, d=9, L=2, m_min=72) -/
def A_m72_chain2_d9 : List (List Int) :=
  [
    ([9, 0, 0, 0, 0, 0] : List Int),
    ([1, 8, 0, 0, 0, 0] : List Int),
    ([0, 0, 9, 0, 0, 0] : List Int),
    ([0, 0, 0, 9, 0, 0] : List Int),
    ([0, 0, 0, 0, 9, 0] : List Int),
    ([0, 0, 0, 0, 0, 9] : List Int)
  ]

def B_m72_chain2_d9 : List (List Int) :=
  [
    ([9, 1, 1, 1, 1, 1] : List Int),
    ([0, 10, 1, 1, 1, 1] : List Int),
    ([1, 1, 9, 1, 1, 1] : List Int),
    ([1, 1, 1, 9, 1, 1] : List Int),
    ([1, 1, 1, 1, 9, 1] : List Int),
    ([1, 1, 1, 1, 1, 9] : List Int)
  ]

theorem cert_smooth_delsarte_m72_chain2_d9 :
    checkSmoothOrdinaryDelsarte A_m72_chain2_d9 = true ∧
    verifyDelsarteDomination A_m72_chain2_d9 B_m72_chain2_d9 72 14 9 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_PHASE1_FERMAT): m80_loop4_d4 (klein_loop, d=4, L=4, m_min=80) -/
def A_m80_loop4_d4 : List (List Int) :=
  [
    ([3, 1, 0, 0, 0, 0] : List Int),
    ([0, 3, 1, 0, 0, 0] : List Int),
    ([0, 0, 3, 1, 0, 0] : List Int),
    ([1, 0, 0, 3, 0, 0] : List Int),
    ([0, 0, 0, 0, 4, 0] : List Int),
    ([0, 0, 0, 0, 0, 4] : List Int)
  ]

def B_m80_loop4_d4 : List (List Int) :=
  [
    ([36, 0, 12, 8, 9, 9] : List Int),
    ([8, 36, 0, 12, 9, 9] : List Int),
    ([12, 8, 36, 0, 9, 9] : List Int),
    ([0, 12, 8, 36, 9, 9] : List Int),
    ([9, 9, 9, 9, 29, 9] : List Int),
    ([9, 9, 9, 9, 9, 29] : List Int)
  ]

theorem cert_smooth_delsarte_m80_loop4_d4 :
    checkSmoothOrdinaryDelsarte A_m80_loop4_d4 = true ∧
    verifyDelsarteDomination A_m80_loop4_d4 B_m80_loop4_d4 80 74 36 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_PHASE1_FERMAT): m80_chain3_d5 (delsarte_chain, d=5, L=3, m_min=80) -/
def A_m80_chain3_d5 : List (List Int) :=
  [
    ([5, 0, 0, 0, 0, 0] : List Int),
    ([1, 4, 0, 0, 0, 0] : List Int),
    ([0, 1, 4, 0, 0, 0] : List Int),
    ([0, 0, 0, 5, 0, 0] : List Int),
    ([0, 0, 0, 0, 5, 0] : List Int),
    ([0, 0, 0, 0, 0, 5] : List Int)
  ]

def B_m80_chain3_d5 : List (List Int) :=
  [
    ([21, 5, 5, 5, 5, 5] : List Int),
    ([1, 25, 5, 5, 5, 5] : List Int),
    ([6, 0, 25, 5, 5, 5] : List Int),
    ([5, 5, 5, 21, 5, 5] : List Int),
    ([5, 5, 5, 5, 21, 5] : List Int),
    ([5, 5, 5, 5, 5, 21] : List Int)
  ]

theorem cert_smooth_delsarte_m80_chain3_d5 :
    checkSmoothOrdinaryDelsarte A_m80_chain3_d5 = true ∧
    verifyDelsarteDomination A_m80_chain3_d5 B_m80_chain3_d5 80 46 25 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_PHASE1_FERMAT): m80_loop2_d10 (klein_loop, d=10, L=2, m_min=80) -/
def A_m80_loop2_d10 : List (List Int) :=
  [
    ([9, 1, 0, 0, 0, 0] : List Int),
    ([1, 9, 0, 0, 0, 0] : List Int),
    ([0, 0, 10, 0, 0, 0] : List Int),
    ([0, 0, 0, 10, 0, 0] : List Int),
    ([0, 0, 0, 0, 10, 0] : List Int),
    ([0, 0, 0, 0, 0, 10] : List Int)
  ]

def B_m80_loop2_d10 : List (List Int) :=
  [
    ([10, 0, 1, 1, 1, 1] : List Int),
    ([0, 10, 1, 1, 1, 1] : List Int),
    ([1, 1, 9, 1, 1, 1] : List Int),
    ([1, 1, 1, 9, 1, 1] : List Int),
    ([1, 1, 1, 1, 9, 1] : List Int),
    ([1, 1, 1, 1, 1, 9] : List Int)
  ]

theorem cert_smooth_delsarte_m80_loop2_d10 :
    checkSmoothOrdinaryDelsarte A_m80_loop2_d10 = true ∧
    verifyDelsarteDomination A_m80_loop2_d10 B_m80_loop2_d10 80 14 10 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_PHASE1_FERMAT): m90_chain2_d10 (delsarte_chain, d=10, L=2, m_min=90) -/
def A_m90_chain2_d10 : List (List Int) :=
  [
    ([10, 0, 0, 0, 0, 0] : List Int),
    ([1, 9, 0, 0, 0, 0] : List Int),
    ([0, 0, 10, 0, 0, 0] : List Int),
    ([0, 0, 0, 10, 0, 0] : List Int),
    ([0, 0, 0, 0, 10, 0] : List Int),
    ([0, 0, 0, 0, 0, 10] : List Int)
  ]

def B_m90_chain2_d10 : List (List Int) :=
  [
    ([10, 1, 1, 1, 1, 1] : List Int),
    ([0, 11, 1, 1, 1, 1] : List Int),
    ([1, 1, 10, 1, 1, 1] : List Int),
    ([1, 1, 1, 10, 1, 1] : List Int),
    ([1, 1, 1, 1, 10, 1] : List Int),
    ([1, 1, 1, 1, 1, 10] : List Int)
  ]

theorem cert_smooth_delsarte_m90_chain2_d10 :
    checkSmoothOrdinaryDelsarte A_m90_chain2_d10 = true ∧
    verifyDelsarteDomination A_m90_chain2_d10 B_m90_chain2_d10 90 15 10 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_PHASE1_FERMAT): m96_chain6_d3 (delsarte_chain, d=3, L=6, m_min=96) -/
def A_m96_chain6_d3 : List (List Int) :=
  [
    ([3, 0, 0, 0, 0, 0] : List Int),
    ([1, 2, 0, 0, 0, 0] : List Int),
    ([0, 1, 2, 0, 0, 0] : List Int),
    ([0, 0, 1, 2, 0, 0] : List Int),
    ([0, 0, 0, 1, 2, 0] : List Int),
    ([0, 0, 0, 0, 1, 2] : List Int)
  ]

def B_m96_chain6_d3 : List (List Int) :=
  [
    ([56, 24, 24, 24, 24, 24] : List Int),
    ([8, 72, 24, 24, 24, 24] : List Int),
    ([32, 0, 72, 24, 24, 24] : List Int),
    ([20, 36, 0, 72, 24, 24] : List Int),
    ([26, 18, 36, 0, 72, 24] : List Int),
    ([23, 27, 18, 36, 0, 72] : List Int)
  ]

theorem cert_smooth_delsarte_m96_chain6_d3 :
    checkSmoothOrdinaryDelsarte A_m96_chain6_d3 = true ∧
    verifyDelsarteDomination A_m96_chain6_d3 B_m96_chain6_d3 96 176 72 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_TURN2B_DIRECT_FERMAT): m108_chain4_d4 (delsarte_chain, d=4, L=4, m_min=108) -/
def A_m108_chain4_d4 : List (List Int) :=
  [
    ([4, 0, 0, 0, 0, 0] : List Int),
    ([1, 3, 0, 0, 0, 0] : List Int),
    ([0, 1, 3, 0, 0, 0] : List Int),
    ([0, 0, 1, 3, 0, 0] : List Int),
    ([0, 0, 0, 0, 4, 0] : List Int),
    ([0, 0, 0, 0, 0, 4] : List Int)
  ]

def B_m108_chain4_d4 : List (List Int) :=
  [
    ([39, 12, 12, 12, 12, 12] : List Int),
    ([3, 48, 12, 12, 12, 12] : List Int),
    ([15, 0, 48, 12, 12, 12] : List Int),
    ([11, 16, 0, 48, 12, 12] : List Int),
    ([12, 12, 12, 12, 39, 12] : List Int),
    ([12, 12, 12, 12, 12, 39] : List Int)
  ]

theorem cert_smooth_delsarte_m108_chain4_d4 :
    checkSmoothOrdinaryDelsarte A_m108_chain4_d4 = true ∧
    verifyDelsarteDomination A_m108_chain4_d4 B_m108_chain4_d4 108 99 48 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_TURN2B_DIRECT_FERMAT): m110_chain2_d11 (delsarte_chain, d=11, L=2, m_min=110) -/
def A_m110_chain2_d11 : List (List Int) :=
  [
    ([11, 0, 0, 0, 0, 0] : List Int),
    ([1, 10, 0, 0, 0, 0] : List Int),
    ([0, 0, 11, 0, 0, 0] : List Int),
    ([0, 0, 0, 11, 0, 0] : List Int),
    ([0, 0, 0, 0, 11, 0] : List Int),
    ([0, 0, 0, 0, 0, 11] : List Int)
  ]

def B_m110_chain2_d11 : List (List Int) :=
  [
    ([11, 1, 1, 1, 1, 1] : List Int),
    ([0, 12, 1, 1, 1, 1] : List Int),
    ([1, 1, 11, 1, 1, 1] : List Int),
    ([1, 1, 1, 11, 1, 1] : List Int),
    ([1, 1, 1, 1, 11, 1] : List Int),
    ([1, 1, 1, 1, 1, 11] : List Int)
  ]

theorem cert_smooth_delsarte_m110_chain2_d11 :
    checkSmoothOrdinaryDelsarte A_m110_chain2_d11 = true ∧
    verifyDelsarteDomination A_m110_chain2_d11 B_m110_chain2_d11 110 16 11 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_TURN2B_DIRECT_FERMAT): m120_loop2_d12 (klein_loop, d=12, L=2, m_min=120) -/
def A_m120_loop2_d12 : List (List Int) :=
  [
    ([11, 1, 0, 0, 0, 0] : List Int),
    ([1, 11, 0, 0, 0, 0] : List Int),
    ([0, 0, 12, 0, 0, 0] : List Int),
    ([0, 0, 0, 12, 0, 0] : List Int),
    ([0, 0, 0, 0, 12, 0] : List Int),
    ([0, 0, 0, 0, 0, 12] : List Int)
  ]

def B_m120_loop2_d12 : List (List Int) :=
  [
    ([12, 0, 1, 1, 1, 1] : List Int),
    ([0, 12, 1, 1, 1, 1] : List Int),
    ([1, 1, 11, 1, 1, 1] : List Int),
    ([1, 1, 1, 11, 1, 1] : List Int),
    ([1, 1, 1, 1, 11, 1] : List Int),
    ([1, 1, 1, 1, 1, 11] : List Int)
  ]

theorem cert_smooth_delsarte_m120_loop2_d12 :
    checkSmoothOrdinaryDelsarte A_m120_loop2_d12 = true ∧
    verifyDelsarteDomination A_m120_loop2_d12 B_m120_loop2_d12 120 16 12 = true := by
  decide

/-! Smooth P^{n+1} Delsarte/Klein Chain (PROVED_TURN2B_DIRECT_FERMAT): m150_chain3_d6 (delsarte_chain, d=6, L=3, m_min=150) -/
def A_m150_chain3_d6 : List (List Int) :=
  [
    ([6, 0, 0, 0, 0, 0] : List Int),
    ([1, 5, 0, 0, 0, 0] : List Int),
    ([0, 1, 5, 0, 0, 0] : List Int),
    ([0, 0, 0, 6, 0, 0] : List Int),
    ([0, 0, 0, 0, 6, 0] : List Int),
    ([0, 0, 0, 0, 0, 6] : List Int)
  ]

def B_m150_chain3_d6 : List (List Int) :=
  [
    ([31, 6, 6, 6, 6, 6] : List Int),
    ([1, 36, 6, 6, 6, 6] : List Int),
    ([7, 0, 36, 6, 6, 6] : List Int),
    ([6, 6, 6, 31, 6, 6] : List Int),
    ([6, 6, 6, 6, 31, 6] : List Int),
    ([6, 6, 6, 6, 6, 31] : List Int)
  ]

theorem cert_smooth_delsarte_m150_chain3_d6 :
    checkSmoothOrdinaryDelsarte A_m150_chain3_d6 = true ∧
    verifyDelsarteDomination A_m150_chain3_d6 B_m150_chain3_d6 150 61 36 = true := by
  decide

/-! ==========================================================================
    SECTION 4: EXACT {44, 52} k = 4 OBSTRUCTION & LENGTH-8 QUADRANOMIAL WITNESSES
    ========================================================================== -/

def evalPsi4K4Sparse (row : List (Nat × Int)) : Int :=
  row.foldl (fun acc (a, w) => acc + psi4K4Int (Int.ofNat a) * w) 0

def evalDualSupport (supp : List (Nat × Int)) (row : List (Nat × Int)) : Int :=
  row.foldl (fun acc (a, w) =>
    let dVal := match supp.find? (fun p => p.1 == a) with
      | some (_, dv) => dv
      | none => 0
    acc + dVal * w) 0

def hnf44_k4_M176 : List (List (Nat × Int)) :=
  [
    [(1, 1), (56, (-1)), (64, (-1)), (72, (-1)), (80, (-1)), (84, (-1)), (86, (-1)), (87, (-1))],
    [(2, 1), (56, (-1)), (64, (-1)), (72, (-1)), (80, (-1)), (84, (-1)), (86, (-1))],
    [(3, 1), (48, (-1)), (64, (-1)), (76, (-1)), (82, (-1)), (85, (-1))],
    [(4, 1), (56, (-1)), (64, (-1)), (72, (-1)), (80, (-1)), (84, (-1))],
    [(5, 1), (48, (-1)), (68, (-1)), (78, (-1)), (80, (-1)), (83, (-1))],
    [(6, 1), (48, (-1)), (64, (-1)), (76, (-1)), (82, (-1))],
    [(7, 1), (56, (-1)), (60, (-1)), (74, (-1)), (81, (-1))],
    [(8, 1), (56, (-1)), (64, (-1)), (72, (-1)), (80, (-1))],
    [(9, 1), (52, (-1)), (70, (-1)), (72, (-1)), (79, (-1))],
    [(10, 1), (48, (-1)), (68, (-1)), (78, (-1)), (80, (-1))],
    [(11, 1), (44, (-1)), (66, (-1)), (77, (-1))],
    [(12, 1), (48, (-1)), (64, (-1)), (76, (-1))],
    [(13, 1), (52, (-1)), (62, (-1)), (75, (-1))],
    [(14, 1), (56, (-1)), (60, (-1)), (74, (-1))],
    [(15, 1), (58, (-1)), (60, (-1)), (73, (-1))],
    [(16, 1), (56, (-1)), (64, (-1)), (72, (-1))],
    [(17, 1), (54, (-1)), (68, (-1)), (71, (-1))],
    [(18, 1), (52, (-1)), (70, (-1)), (72, (-1))],
    [(19, 1), (50, (-1)), (69, (-1)), (76, (-1))],
    [(20, 1), (48, (-1)), (68, (-1)), (80, (-1))],
    [(21, 1), (46, (-1)), (67, (-1)), (84, (-1))],
    [(22, 1), (44, (-1)), (66, (-1))],
    [(23, 1), (46, (-1)), (65, (-1))],
    [(24, 1), (48, (-1)), (64, (-1))],
    [(25, 1), (50, (-1)), (63, (-1))],
    [(26, 1), (52, (-1)), (62, (-1))],
    [(27, 1), (54, (-1)), (61, (-1))],
    [(28, 1), (56, (-1)), (60, (-1))],
    [(29, 1), (58, (-1)), (59, (-1))],
    [(30, 1), (58, (-1)), (60, (-1))],
    [(31, 1), (57, (-1)), (62, (-1))],
    [(32, 1), (56, (-1)), (64, (-1))],
    [(33, 1), (55, (-1)), (66, (-1))],
    [(34, 1), (54, (-1)), (68, (-1))],
    [(35, 1), (53, (-1)), (70, (-1))],
    [(36, 1), (52, (-1)), (72, (-1))],
    [(37, 1), (51, (-1)), (74, (-1))],
    [(38, 1), (50, (-1)), (76, (-1))],
    [(39, 1), (49, (-1)), (78, (-1))],
    [(40, 1), (48, (-1)), (80, (-1))],
    [(41, 1), (47, (-1)), (82, (-1))],
    [(42, 1), (46, (-1)), (84, (-1))],
    [(43, 1), (45, (-1)), (86, (-1))]
  ]

def hnf52_k4_M208 : List (List (Nat × Int)) :=
  [
    [(1, 1), (64, (-1)), (72, (-1)), (88, (-1)), (96, (-1)), (100, (-1)), (102, (-1)), (103, (-1))],
    [(2, 1), (64, (-1)), (72, (-1)), (88, (-1)), (96, (-1)), (100, (-1)), (102, (-1))],
    [(3, 1), (56, (-1)), (80, (-1)), (92, (-1)), (96, (-1)), (98, (-1)), (101, (-1))],
    [(4, 1), (64, (-1)), (72, (-1)), (88, (-1)), (96, (-1)), (100, (-1))],
    [(5, 1), (64, (-1)), (80, (-1)), (84, (-1)), (94, (-1)), (99, (-1))],
    [(6, 1), (56, (-1)), (80, (-1)), (92, (-1)), (96, (-1)), (98, (-1))],
    [(7, 1), (56, (-1)), (76, (-1)), (90, (-1)), (97, (-1))],
    [(8, 1), (64, (-1)), (72, (-1)), (88, (-1)), (96, (-1))],
    [(9, 1), (68, (-1)), (72, (-1)), (86, (-1)), (95, (-1))],
    [(10, 1), (64, (-1)), (80, (-1)), (84, (-1)), (94, (-1))],
    [(11, 1), (60, (-1)), (82, (-1)), (88, (-1)), (93, (-1))],
    [(12, 1), (56, (-1)), (80, (-1)), (92, (-1)), (96, (-1))],
    [(13, 1), (52, (-1)), (78, (-1)), (91, (-1))],
    [(14, 1), (56, (-1)), (76, (-1)), (90, (-1))],
    [(15, 1), (60, (-1)), (74, (-1)), (89, (-1))],
    [(16, 1), (64, (-1)), (72, (-1)), (88, (-1))],
    [(17, 1), (68, (-1)), (70, (-1)), (87, (-1))],
    [(18, 1), (68, (-1)), (72, (-1)), (86, (-1))],
    [(19, 1), (66, (-1)), (76, (-1)), (85, (-1))],
    [(20, 1), (64, (-1)), (80, (-1)), (84, (-1))],
    [(21, 1), (62, (-1)), (83, (-1)), (84, (-1))],
    [(22, 1), (60, (-1)), (82, (-1)), (88, (-1))],
    [(23, 1), (58, (-1)), (81, (-1)), (92, (-1))],
    [(24, 1), (56, (-1)), (80, (-1)), (96, (-1))],
    [(25, 1), (54, (-1)), (79, (-1)), (100, (-1))],
    [(26, 1), (52, (-1)), (78, (-1))],
    [(27, 1), (54, (-1)), (77, (-1))],
    [(28, 1), (56, (-1)), (76, (-1))],
    [(29, 1), (58, (-1)), (75, (-1))],
    [(30, 1), (60, (-1)), (74, (-1))],
    [(31, 1), (62, (-1)), (73, (-1))],
    [(32, 1), (64, (-1)), (72, (-1))],
    [(33, 1), (66, (-1)), (71, (-1))],
    [(34, 1), (68, (-1)), (70, (-1))],
    [(35, 1), (69, (-1)), (70, (-1))],
    [(36, 1), (68, (-1)), (72, (-1))],
    [(37, 1), (67, (-1)), (74, (-1))],
    [(38, 1), (66, (-1)), (76, (-1))],
    [(39, 1), (65, (-1)), (78, (-1))],
    [(40, 1), (64, (-1)), (80, (-1))],
    [(41, 1), (63, (-1)), (82, (-1))],
    [(42, 1), (62, (-1)), (84, (-1))],
    [(43, 1), (61, (-1)), (86, (-1))],
    [(44, 1), (60, (-1)), (88, (-1))],
    [(45, 1), (59, (-1)), (90, (-1))],
    [(46, 1), (58, (-1)), (92, (-1))],
    [(47, 1), (57, (-1)), (94, (-1))],
    [(48, 1), (56, (-1)), (96, (-1))],
    [(49, 1), (55, (-1)), (98, (-1))],
    [(50, 1), (54, (-1)), (100, (-1))],
    [(51, 1), (53, (-1)), (102, (-1))]
  ]

def dual44_k4_M176 : List (Nat × Int) := [(11, 1), (22, 1), (44, 1)]
def dual52_k4_M208 : List (Nat × Int) := [(11, 1), (15, 1), (22, 1), (30, 1), (44, 1), (60, 1)]

def miss44_k4_sparse : List (Nat × Int) := [(4, (-1)), (28, 1), (44, 1), (52, (-1)), (64, 1), (68, (-1)), (76, 1)]
def miss52_k4_sparse : List (Nat × Int) := [(28, 1), (36, (-1)), (60, 1), (64, (-1)), (84, (-1)), (92, 1), (100, (-1))]

/-- Certified k = 4 obstruction on m = 44 -> M = 176:
    BOTH the 3-term dyadic functional (w_11 + w_22 + w_44) AND 4*Psi_{44,4}
    annihilate 100% of the rank-43 HNF Z-basis of length<=6 Hodge tuples at M = 176,
    while evaluating nonzero (+1 and -24) on L_4([7,11,16,19,22,27,31,43])! -/
theorem cert_k4_obstruction_m44_M176 :
    hnf44_k4_M176.length = 43 ∧
    hnf44_k4_M176.all (fun r => evalDualSupport dual44_k4_M176 r == 0) = true ∧
    hnf44_k4_M176.all (fun r => evalPsi4K4Sparse r == 0) = true ∧
    evalDualSupport dual44_k4_M176 miss44_k4_sparse = 1 ∧
    evalPsi4K4Sparse miss44_k4_sparse = -24 ∧
    isHodgeTuple 44 [7, 11, 16, 19, 22, 27, 31, 43] = true := by
  decide

/-- Certified k = 4 obstruction on m = 52 -> M = 208:
    BOTH the 6-term dyadic dual AND 4*Psi_{52,4} annihilate 100% of the rank-51
    HNF Z-basis of length<=6 Hodge tuples at M = 208, while evaluating nonzero
    (+1 and -24) on L_4([7,15,23,26,27,31,36,43])! -/
theorem cert_k4_obstruction_m52_M208 :
    hnf52_k4_M208.length = 51 ∧
    hnf52_k4_M208.all (fun r => evalDualSupport dual52_k4_M208 r == 0) = true ∧
    hnf52_k4_M208.all (fun r => evalPsi4K4Sparse r == 0) = true ∧
    evalDualSupport dual52_k4_M208 miss52_k4_sparse = 1 ∧
    evalPsi4K4Sparse miss52_k4_sparse = -24 ∧
    isHodgeTuple 52 [7, 15, 23, 26, 27, 31, 36, 43] = true := by
  decide

/-- Exact Pohlmann-Shioda sign s(t*a, t*b, t*c) in {+1, -1} for Fermat curve C_m. -/
def cmSign (m a b c t : Nat) : Int :=
  let s := (t * a) % m + (t * b) % m + (t * c) % m
  if s == m then 1 else if s == 2 * m then -1 else 0

def checkCodim2FourTriples (m : Nat) (tr1 tr2 tr3 tr4 : Nat × Nat × Nat) : Bool :=
  let ts := unitsHalfList m
  let sumZero := ts.all (fun t =>
    cmSign m tr1.1 tr1.2.1 tr1.2.2 t +
    cmSign m tr2.1 tr2.2.1 tr2.2.2 t +
    cmSign m tr3.1 tr3.2.1 tr3.2.2 t +
    cmSign m tr4.1 tr4.2.1 tr4.2.2 t == 0)
  let noDivPair :=
    !(ts.all (fun t => cmSign m tr1.1 tr1.2.1 tr1.2.2 t + cmSign m tr2.1 tr2.2.1 tr2.2.2 t == 0)) &&
    !(ts.all (fun t => cmSign m tr1.1 tr1.2.1 tr1.2.2 t + cmSign m tr3.1 tr3.2.1 tr3.2.2 t == 0)) &&
    !(ts.all (fun t => cmSign m tr1.1 tr1.2.1 tr1.2.2 t + cmSign m tr4.1 tr4.2.1 tr4.2.2 t == 0))
  sumZero && noDivPair

/-- Certified length-8 quadranomial 4+4 & C_m^4 codimension-2 reduction witnesses on X_44^6 and X_52^6:
    - X_44^6: [1, 5, 8, 9, 33, 37, 41, 42] splits 4+4 as [1, 8, 37, 42] + [5, 9, 33, 41] (both sum==0 mod 44),
      and reduces to the non-divisorial codim-2 Hodge class [[1,6,37],[8,38,42],[5,9,30],[14,33,41]] on
      E_{-11} x B_1 x B_2 x B_3 in J(C_44)^4 (total dim 31)!
    - X_52^6: [1, 5, 9, 12, 37, 45, 49, 50] splits 4+4 as [1, 9, 45, 49] + [5, 12, 37, 50] (both sum==0 mod 52),
      and reduces to the non-divisorial codim-2 Hodge class [[1,6,45],[14,44,46],[5,49,50],[2,9,41]] on
      S_26 x B_1 x B_2 x B_3 in J(C_52)^4 (total dim 38)! -/
theorem cert_length8_quadranomial_and_cm4_reductions :
    isHodgeTuple 44 [1, 5, 8, 9, 33, 37, 41, 42] = true ∧
    (1 + 8 + 37 + 42) % 44 = 0 ∧ (5 + 9 + 33 + 41) % 44 = 0 ∧
    checkCodim2FourTriples 44 (1, 6, 37) (8, 38, 42) (5, 9, 30) (14, 33, 41) = true ∧
    isHodgeTuple 52 [1, 5, 9, 12, 37, 45, 49, 50] = true ∧
    (1 + 9 + 45 + 49) % 52 = 0 ∧ (5 + 12 + 37 + 50) % 52 = 0 ∧
    checkCodim2FourTriples 52 (1, 6, 45) (14, 44, 46) (5, 49, 50) (2, 9, 41) = true := by
  decide

end HodgeTurn2BDelsarte
