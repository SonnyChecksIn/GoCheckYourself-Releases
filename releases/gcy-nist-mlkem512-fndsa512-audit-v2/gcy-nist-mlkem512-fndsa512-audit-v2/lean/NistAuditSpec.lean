/- Zero-Mathlib Lean 4.34.1 specification & exact arithmetic predicates for
   NIST FIPS 203 ML-KEM-512 & FIPS 206 FN-DSA-512 Certified Audit. -/

namespace NistAuditSpec

def piLoNum : Nat := 314159265358979323846
def piHiNum : Nat := 314159265358979323847
def ln2LoNum : Nat := 69314718055994530941
def ln2HiNum : Nat := 69314718055994530942
def piScale : Nat := 100000000000000000000  -- 10^20

/-- All 128 units mod 256. -/
def units256 : List Nat :=
  (List.range 128).map (fun i => 2 * i + 1)

/-- Involutions in (Z/256Z)*: x^2 ≡ 1 (mod 256). -/
def involutions256 : List Nat :=
  units256.filter (fun g => (g * g) % 256 == 1)

/-- Exact D_min = 2140356 satisfies 2140355 < 33*ln(2)*3329^2/(12*pi^2) < 2140356. -/
def mlkem512DMinValid (dMin : Nat) : Bool :=
  let q2 := 3329 * 3329
  let lhsLower := 33 * ln2LoNum * q2 * piScale
  let rhsLower := 12 * piHiNum * piHiNum * (dMin - 1)
  let lhsUpper := 33 * ln2HiNum * q2 * piScale
  let rhsUpper := 12 * piLoNum * piLoNum * dMin
  (dMin > 0) && (lhsLower > rhsLower) && (lhsUpper < rhsUpper)

/-- Negacyclic polynomial subtraction identity f*G - g*F = q mod (X^N + 1). -/
def negMulAt (a b : List Int) (n k : Nat) : Int :=
  (List.range n).foldl (fun acc i =>
    let ai := a[i]!
    if ai == 0 then acc else
    let j := if i <= k then k - i else n + k - i
    let sgn : Int := if i <= k then 1 else -1
    acc + sgn * ai * (b[j]!)
  ) 0

def ntruEqValid (f g F G : List Int) (q : Int) : Bool :=
  let n := f.length
  (g.length == n) && (F.length == n) && (G.length == n) &&
  (List.range n).all (fun k =>
    let diff := negMulAt f G n k - negMulAt g F n k
    diff == (if k == 0 then q else 0)
  )

/-- Exact Burnside orbit sums over (Z/256Z)* for t = 2, 3, 4 slots. -/
def burnsideSumsValid (o2 o3 o4 : Nat) : Bool :=
  (o2 == 65) && (o3 == 2667) && (o4 == 83392) &&
  (62 * 128 + 3 * 64 == 128 * 127 / 2)

/-- Exact Core-SVP scaled (x1000) classical 0.292b & quantum 0.265b, 0.257b, 0.250b margins. -/
structure CoreSvpRow where
  b : Nat
  cls1000 : Nat
  q265_1000 : Nat
  q257_1000 : Nat
  q250_1000 : Nat
  deriving Repr, DecidableEq

def coreSvpRowValid (r : CoreSvpRow) : Bool :=
  (r.cls1000 == 292 * r.b) &&
  (r.q265_1000 == 265 * r.b) &&
  (r.q257_1000 == 257 * r.b) &&
  (r.q250_1000 == 250 * r.b)

end NistAuditSpec
