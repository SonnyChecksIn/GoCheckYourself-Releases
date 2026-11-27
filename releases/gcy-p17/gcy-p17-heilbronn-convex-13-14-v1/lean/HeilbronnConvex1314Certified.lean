/-
  HeilbronnConvex1314Certified.lean
  Standalone zero-Mathlib Lean 4.34.1 certification (trustLevel = 0, zero warnings,
  kernel-replayed with propext and Quot.sound only; no classical choice or compiler-trust
  tactics) for Heilbronn's Problem in Convex Regions at n = 13 and n = 14.

  Certifies:
    1. General affine convex-hull half-plane containment lemma (any nonnegative integer-weighted
       combination of points in a closed left half-plane lies in that closed left half-plane).
    2. General algebraic fan-triangulation = cyclic shoelace area identity for every polygon.
    3. Quantified soundness bridges for pairwise distinctness, strict CCW hull convexity,
       positive fan triangulation, all-point half-plane containment, and triangle-area bounds.
    4. Concrete n = 13 integer-lattice configuration (10-vertex strictly convex hull H_13 subset pts13,
       all-point containment of all 13 points, exact doubled hull area 23289789216265858322978277,
       exact minimum doubled triangle area 720521051430937727064259 attained at (2, 5, 12),
       certifying all 286 triples strictly exceed 30937207921 / 10^12 > 0.030936889034895654).
    5. Concrete n = 14 integer-lattice configuration (10-vertex strictly convex hull H_14 subset pts14,
       all-point containment of all 14 points, exact doubled hull area 35925243210535889438868474,
       exact minimum doubled triangle area 999999999993235048715668 attained at (2, 5, 10),
       certifying all 364 triples strictly exceed 27835580517 / 10^12 > 0.0278355805 > 0.0278355715).
-/

namespace HeilbronnConvex1314

structure Pt where
  x : Int
  y : Int
deriving DecidableEq, Repr

/-- Signed doubled area of oriented triangle (a, b, c). -/
def cross (a b c : Pt) : Int :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

/-- Unsigned doubled area of triangle (a, b, c). -/
def triArea2 (a b c : Pt) : Int :=
  Int.ofNat (cross a b c).natAbs

/-- Cyclic shoelace term a.x * b.y - a.y * b.x. -/
def det2 (a b : Pt) : Int :=
  a.x * b.y - a.y * b.x

/-- Exact doubled polygon area by the shoelace formula on a cyclic vertex list. -/
def shoelace2 (h : List Pt) : Int :=
  let rec go (start : Pt) : List Pt → Int
    | [] => 0
    | [last] => det2 last start
    | a :: b :: rest => det2 a b + go start (b :: rest)
  match h with
  | [] => 0
  | p0 :: _ => go p0 h

/-- Exact doubled polygon area by fan triangulation from vertex H₀. -/
def fanArea2 (h : List Pt) : Int :=
  let rec go (p0 : Pt) : List Pt → Int
    | a :: b :: rest => cross p0 a b + go p0 (b :: rest)
    | _ => 0
  match h with
  | p0 :: rest => go p0 rest
  | [] => 0

/-! ### Part 1: General Algebraic Convexity & Area Lemmas -/

/-- Weighted coordinate sums ∑ wᵢ, ∑ wᵢ Pᵢ.x, ∑ wᵢ Pᵢ.y, and ∑ wᵢ cross(a, b, Pᵢ). -/
def sumW : List (Int × Pt) → Int
  | [] => 0
  | (w, _) :: rs => w + sumW rs

def sumWX : List (Int × Pt) → Int
  | [] => 0
  | (w, p) :: rs => w * p.x + sumWX rs

def sumWY : List (Int × Pt) → Int
  | [] => 0
  | (w, p) :: rs => w * p.y + sumWY rs

def sumWCross (a b : Pt) : List (Int × Pt) → Int
  | [] => 0
  | (w, p) :: rs => w * cross a b p + sumWCross a b rs

/-- Exact affine linearity of the signed half-plane functional `cross a b ·`:
    for any weighted list of points with total weight `W = sumW ws`, the scaled
    barycenter `(sumWX ws, sumWY ws)` satisfies
      `(b.x - a.x) * (sumWY ws - W * a.y) - (b.y - a.y) * (sumWX ws - W * a.x) = sumWCross a b ws`. -/
theorem cross_weighted_linear (a b : Pt) :
    ∀ ws : List (Int × Pt),
      (b.x - a.x) * (sumWY ws - sumW ws * a.y) -
      (b.y - a.y) * (sumWX ws - sumW ws * a.x) = sumWCross a b ws
  | [] => by
    simp [sumW, sumWX, sumWY, sumWCross]
  | (w, p) :: rs => by
    have ih := cross_weighted_linear a b rs
    simp only [sumW, sumWX, sumWY, sumWCross, cross] at ih ⊢
    have h1 : w * p.y + sumWY rs - (w + sumW rs) * a.y =
              w * (p.y - a.y) + (sumWY rs - sumW rs * a.y) := by
      rw [Int.add_mul, Int.mul_sub]; omega
    have h2 : w * p.x + sumWX rs - (w + sumW rs) * a.x =
              w * (p.x - a.x) + (sumWX rs - sumW rs * a.x) := by
      rw [Int.add_mul, Int.mul_sub]; omega
    rw [h1, h2, Int.mul_add, Int.mul_add]
    have hdist : w * ((b.x - a.x) * (p.y - a.y) - (b.y - a.y) * (p.x - a.x)) =
                 w * ((b.x - a.x) * (p.y - a.y)) - w * ((b.y - a.y) * (p.x - a.x)) :=
      Int.mul_sub _ _ _
    have hc1 : (b.x - a.x) * (w * (p.y - a.y)) = w * ((b.x - a.x) * (p.y - a.y)) :=
      Int.mul_left_comm (b.x - a.x) w (p.y - a.y)
    have hc2 : (b.y - a.y) * (w * (p.x - a.x)) = w * ((b.y - a.y) * (p.x - a.x)) :=
      Int.mul_left_comm (b.y - a.y) w (p.x - a.x)
    omega

/-- Any nonnegative weighted sum of nonnegative half-plane evaluations is nonnegative. -/
theorem sumWCross_nonneg (a b : Pt) :
    ∀ ws : List (Int × Pt),
      (∀ wp ∈ ws, 0 ≤ wp.1 ∧ 0 ≤ cross a b wp.2) →
      0 ≤ sumWCross a b ws
  | [], _ => by simp [sumWCross]
  | (w, p) :: rs, h => by
    have hhead := h (w, p) (by simp)
    have htail : ∀ wp ∈ rs, 0 ≤ wp.1 ∧ 0 ≤ cross a b wp.2 :=
      fun wp hmem => h wp (by simp [hmem])
    have ih := sumWCross_nonneg a b rs htail
    have hprod : 0 ≤ w * cross a b p := Int.mul_nonneg hhead.1 hhead.2
    simp only [sumWCross]
    omega

/-- **Convex Hull Half-Plane Containment Theorem**:
    If every vertex `p` in a weighted combination lies in the closed left half-plane
    of directed edge `(a, b)` (`cross a b p ≥ 0`) with nonnegative integer weights `w ≥ 0`,
    then the weighted combination lies in the same closed left half-plane. -/
theorem convex_comb_in_halfplane (a b : Pt) (ws : List (Int × Pt))
    (h : ∀ wp ∈ ws, 0 ≤ wp.1 ∧ 0 ≤ cross a b wp.2) :
    0 ≤ (b.x - a.x) * (sumWY ws - sumW ws * a.y) -
        (b.y - a.y) * (sumWX ws - sumW ws * a.x) := by
  rw [cross_weighted_linear]
  exact sumWCross_nonneg a b ws h

/-- Algebraic identity for a single fan triangle vs cyclic det2 terms. -/
theorem cross_eq_det2 (p0 a b : Pt) :
    cross p0 a b = det2 p0 a + det2 a b + det2 b p0 := by
  simp only [cross, det2]
  have h1 : (a.x - p0.x) * (b.y - p0.y) = a.x * b.y - a.x * p0.y - p0.x * b.y + p0.x * p0.y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (a.y - p0.y) * (b.x - p0.x) = a.y * b.x - a.y * p0.x - p0.y * b.x + p0.y * p0.x := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hc1 : p0.x * p0.y = p0.y * p0.x := Int.mul_comm p0.x p0.y
  have hc2 : a.x * p0.y = p0.y * a.x := Int.mul_comm a.x p0.y
  have hc3 : p0.x * b.y = b.y * p0.x := Int.mul_comm p0.x b.y
  have hc4 : a.y * p0.x = p0.x * a.y := Int.mul_comm a.y p0.x
  have hc5 : p0.y * b.x = b.x * p0.y := Int.mul_comm p0.y b.x
  omega

/-- Direct telescoping identity: for any polygon `p0 :: v1 :: rest`,
    `fanArea2.go p0 (v1 :: rest) = det2 p0 v1 + shoelace2.go p0 (v1 :: rest)`. -/
theorem fan_eq_shoelace_tail (p0 : Pt) :
    ∀ (v1 : Pt) (rest : List Pt),
      fanArea2.go p0 (v1 :: rest) = det2 p0 v1 + shoelace2.go p0 (v1 :: rest)
  | v1, [] => by
    simp only [fanArea2.go, shoelace2.go, det2]
    have h1 : p0.x * v1.y = v1.y * p0.x := Int.mul_comm p0.x v1.y
    have h2 : p0.y * v1.x = v1.x * p0.y := Int.mul_comm p0.y v1.x
    omega
  | v1, v2 :: rest => by
    have ih := fan_eq_shoelace_tail p0 v2 rest
    simp only [fanArea2.go, shoelace2.go] at ih ⊢
    have hc := cross_eq_det2 p0 v1 v2
    have hrev : det2 v2 p0 + det2 p0 v2 = 0 := by
      simp only [det2]
      have h1 : v2.x * p0.y = p0.y * v2.x := Int.mul_comm v2.x p0.y
      have h2 : v2.y * p0.x = p0.x * v2.y := Int.mul_comm v2.y p0.x
      omega
    omega

/-- **Exact Fan-Triangulation = Shoelace Identity**:
    For every polygon `h`, the signed fan area from `H₀` equals the cyclic shoelace area. -/
theorem fanArea2_eq_shoelace2 : ∀ h : List Pt, fanArea2 h = shoelace2 h
  | [] => by simp [fanArea2, shoelace2]
  | [p] => by
    simp only [fanArea2, shoelace2, shoelace2.go, fanArea2.go, det2]
    have h := Int.mul_comm p.x p.y
    omega
  | p0 :: v1 :: rest => by
    simp only [fanArea2, shoelace2, shoelace2.go]
    exact fan_eq_shoelace_tail p0 v1 rest

/-! ### Part 2: Boolean Checkers + Soundness Bridges to Quantified Propositions -/

def allPairsDistinctAux : List Pt → Bool
  | [] => true
  | p :: ps => ps.all (fun q => decide (p ≠ q)) && allPairsDistinctAux ps

def isStrictConvexEdges (h : List Pt) : Bool :=
  let n := h.length
  if n < 3 then false
  else
    (List.range n).all (fun r =>
      let a := h.getD r ⟨0, 0⟩
      let b := h.getD ((r + 1) % n) ⟨0, 0⟩
      let c := h.getD ((r + 2) % n) ⟨0, 0⟩
      decide (0 < cross a b c))

def isPositiveFan (h : List Pt) : Bool :=
  match h with
  | p0 :: rest =>
    let rec go : List Pt → Bool
      | a :: b :: rs => decide (0 < cross p0 a b) && go (b :: rs)
      | _ => true
    go rest
  | [] => false

def allPointsInHull (pts hull : List Pt) : Bool :=
  let m := hull.length
  (List.range m).all (fun r =>
    let a := hull.getD r ⟨0, 0⟩
    let b := hull.getD ((r + 1) % m) ⟨0, 0⟩
    pts.all (fun p => decide (0 ≤ cross a b p)))

def allTriplesGeAux (minT2 : Int) : List Pt → Bool
  | [] => true
  | p :: ps =>
    let rec pairs (p : Pt) : List Pt → Bool
      | [] => true
      | q :: qs =>
        qs.all (fun r => decide (minT2 ≤ triArea2 p q r)) && pairs p qs
    pairs p ps && allTriplesGeAux minT2 ps

def allTriplesAboveAux (num den h2 : Int) : List Pt → Bool
  | [] => true
  | p :: ps =>
    let rec pairs (p : Pt) : List Pt → Bool
      | [] => true
      | q :: qs =>
        qs.all (fun r => decide (triArea2 p q r * den > num * h2)) && pairs p qs
    pairs p ps && allTriplesAboveAux num den h2 ps

/-- Soundness of `isStrictConvexEdges`: gives quantified strict CCW turning at every hull vertex. -/
theorem isStrictConvexEdges_sound (h : List Pt) (hok : isStrictConvexEdges h = true) :
    3 ≤ h.length ∧
    ∀ r < h.length,
      0 < cross (h.getD r ⟨0, 0⟩) (h.getD ((r + 1) % h.length) ⟨0, 0⟩)
                (h.getD ((r + 2) % h.length) ⟨0, 0⟩) := by
  unfold isStrictConvexEdges at hok
  by_cases hlt : h.length < 3
  · simp [hlt] at hok
  · simp only [hlt, ↓reduceIte, List.all_eq_true] at hok
    refine ⟨by omega, ?_⟩
    intro r hr
    have hmem : r ∈ List.range h.length := List.mem_range.mpr hr
    exact of_decide_eq_true (hok r hmem)

/-- Soundness helper for `isPositiveFan.go`. -/
theorem isPositiveFan_go_sound (p0 : Pt) :
    ∀ (rest : List Pt), isPositiveFan.go p0 rest = true →
      ∀ (r : Nat) (hr : r + 1 < rest.length),
        0 < cross p0 rest[r] rest[r + 1]
  | [], _, _, hr => absurd hr (Nat.not_lt_zero _)
  | [_], _, _, hr => by
    simp only [List.length_singleton] at hr
    omega
  | a :: b :: rs, hok, r, hr => by
    simp only [isPositiveFan.go, Bool.and_eq_true] at hok
    match r with
    | 0 => exact of_decide_eq_true hok.1
    | r' + 1 =>
      have hr' : r' + 1 < (b :: rs).length := by
        simp only [List.length_cons] at hr ⊢
        omega
      exact isPositiveFan_go_sound p0 (b :: rs) hok.2 r' hr'

/-- Soundness of `isPositiveFan`: every fan triangle `(H₀, Hᵣ, Hᵣ₊₁)` (`1 ≤ r < h - 1`)
    has strictly positive signed area. -/
theorem isPositiveFan_sound (p0 : Pt) (rest : List Pt)
    (hok : isPositiveFan (p0 :: rest) = true) :
    ∀ (r : Nat) (hr : r + 1 < rest.length),
      0 < cross p0 rest[r] rest[r + 1] := by
  simp only [isPositiveFan] at hok
  exact isPositiveFan_go_sound p0 rest hok

/-- Soundness of `allPointsInHull`: gives quantified all-point half-plane containment. -/
theorem allPointsInHull_sound (pts hull : List Pt)
    (hok : allPointsInHull pts hull = true) :
    ∀ r < hull.length, ∀ p ∈ pts,
      0 ≤ cross (hull.getD r ⟨0, 0⟩) (hull.getD ((r + 1) % hull.length) ⟨0, 0⟩) p := by
  intro r hr p hp
  unfold allPointsInHull at hok
  rw [List.all_eq_true] at hok
  have hr_mem : r ∈ List.range hull.length := List.mem_range.mpr hr
  have hedge := hok r hr_mem
  rw [List.all_eq_true] at hedge
  exact of_decide_eq_true (hedge p hp)

/-- Soundness of `allPairsDistinctAux` on ordered index pairs `i < j`. -/
theorem allPairsDistinct_sound :
    ∀ (pts : List Pt), allPairsDistinctAux pts = true →
      ∀ (i j : Nat) (hi : i < pts.length) (hj : j < pts.length),
        i < j → pts[i] ≠ pts[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | p :: ps, hok, i, j, hi, hj, hij => by
    simp only [allPairsDistinctAux, Bool.and_eq_true, List.all_eq_true] at hok
    match i, j with
    | 0, 0 => exact absurd hij (Nat.lt_irrefl 0)
    | 0, j' + 1 =>
      have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
      have hmem : ps[j'] ∈ ps := List.getElem_mem hj'
      exact of_decide_eq_true (hok.1 ps[j'] hmem)
    | i' + 1, 0 => exact absurd hij (Nat.not_lt_zero _)
    | i' + 1, j' + 1 =>
      have hi' : i' < ps.length := Nat.lt_of_succ_lt_succ hi
      have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
      have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
      exact allPairsDistinct_sound ps hok.2 i' j' hi' hj' hij'

/-- Soundness of `allTriplesGeAux`: gives quantified minimum doubled area over ALL `i < j < k`. -/
theorem pairsGe_sound (minT2 : Int) (p : Pt) :
    ∀ (ps : List Pt), allTriplesGeAux.pairs minT2 p ps = true →
      ∀ (j k : Nat) (hj : j < ps.length) (hk : k < ps.length),
        j < k → minT2 ≤ triArea2 p ps[j] ps[k]
  | [], _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | q :: qs, hok, j, k, hj, hk, hjk => by
    simp only [allTriplesGeAux.pairs, Bool.and_eq_true, List.all_eq_true] at hok
    match j, k with
    | 0, 0 => exact absurd hjk (Nat.lt_irrefl 0)
    | 0, k' + 1 =>
      have hk' : k' < qs.length := Nat.lt_of_succ_lt_succ hk
      have hmem : qs[k'] ∈ qs := List.getElem_mem hk'
      exact of_decide_eq_true (hok.1 qs[k'] hmem)
    | j' + 1, 0 => exact absurd hjk (Nat.not_lt_zero _)
    | j' + 1, k' + 1 =>
      have hj' : j' < qs.length := Nat.lt_of_succ_lt_succ hj
      have hk' : k' < qs.length := Nat.lt_of_succ_lt_succ hk
      have hjk' : j' < k' := Nat.lt_of_succ_lt_succ hjk
      exact pairsGe_sound minT2 p qs hok.2 j' k' hj' hk' hjk'

theorem allTriplesGe_sound (minT2 : Int) :
    ∀ (pts : List Pt), allTriplesGeAux minT2 pts = true →
      ∀ (i j k : Nat) (hi : i < pts.length) (hj : j < pts.length) (hk : k < pts.length),
        i < j → j < k → minT2 ≤ triArea2 pts[i] pts[j] pts[k]
  | [], _, _, _, _, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | p :: ps, hok, i, j, k, hi, hj, hk, hij, hjk => by
    simp only [allTriplesGeAux, Bool.and_eq_true] at hok
    match i, j, k with
    | 0, 0, _ => exact absurd hij (Nat.lt_irrefl 0)
    | 0, j' + 1, 0 => exact absurd hjk (Nat.not_lt_zero _)
    | 0, j' + 1, k' + 1 =>
      have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
      have hk' : k' < ps.length := Nat.lt_of_succ_lt_succ hk
      have hjk' : j' < k' := Nat.lt_of_succ_lt_succ hjk
      exact pairsGe_sound minT2 p ps hok.1 j' k' hj' hk' hjk'
    | i' + 1, 0, _ => exact absurd hij (Nat.not_lt_zero _)
    | i' + 1, j' + 1, 0 => exact absurd hjk (Nat.not_lt_zero _)
    | i' + 1, j' + 1, k' + 1 =>
      have hi' : i' < ps.length := Nat.lt_of_succ_lt_succ hi
      have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
      have hk' : k' < ps.length := Nat.lt_of_succ_lt_succ hk
      have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
      have hjk' : j' < k' := Nat.lt_of_succ_lt_succ hjk
      exact allTriplesGe_sound minT2 ps hok.2 i' j' k' hi' hj' hk' hij' hjk'

/-- Soundness of `allTriplesAboveAux`: gives quantified strict rational bound over ALL `i < j < k`. -/
theorem pairs_sound (num den h2 : Int) (p : Pt) :
    ∀ (ps : List Pt), allTriplesAboveAux.pairs num den h2 p ps = true →
      ∀ (j k : Nat) (hj : j < ps.length) (hk : k < ps.length),
        j < k → triArea2 p ps[j] ps[k] * den > num * h2
  | [], _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | q :: qs, hok, j, k, hj, hk, hjk => by
    simp only [allTriplesAboveAux.pairs, Bool.and_eq_true, List.all_eq_true] at hok
    match j, k with
    | 0, 0 => exact absurd hjk (Nat.lt_irrefl 0)
    | 0, k' + 1 =>
      have hk' : k' < qs.length := Nat.lt_of_succ_lt_succ hk
      have hmem : qs[k'] ∈ qs := List.getElem_mem hk'
      exact of_decide_eq_true (hok.1 qs[k'] hmem)
    | j' + 1, 0 => exact absurd hjk (Nat.not_lt_zero _)
    | j' + 1, k' + 1 =>
      have hj' : j' < qs.length := Nat.lt_of_succ_lt_succ hj
      have hk' : k' < qs.length := Nat.lt_of_succ_lt_succ hk
      have hjk' : j' < k' := Nat.lt_of_succ_lt_succ hjk
      exact pairs_sound num den h2 p qs hok.2 j' k' hj' hk' hjk'

theorem allTriplesAbove_sound (num den h2 : Int) :
    ∀ (pts : List Pt), allTriplesAboveAux num den h2 pts = true →
      ∀ (i j k : Nat) (hi : i < pts.length) (hj : j < pts.length) (hk : k < pts.length),
        i < j → j < k → triArea2 pts[i] pts[j] pts[k] * den > num * h2
  | [], _, _, _, _, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | p :: ps, hok, i, j, k, hi, hj, hk, hij, hjk => by
    simp only [allTriplesAboveAux, Bool.and_eq_true] at hok
    match i, j, k with
    | 0, 0, _ => exact absurd hij (Nat.lt_irrefl 0)
    | 0, j' + 1, 0 => exact absurd hjk (Nat.not_lt_zero _)
    | 0, j' + 1, k' + 1 =>
      have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
      have hk' : k' < ps.length := Nat.lt_of_succ_lt_succ hk
      have hjk' : j' < k' := Nat.lt_of_succ_lt_succ hjk
      exact pairs_sound num den h2 p ps hok.1 j' k' hj' hk' hjk'
    | i' + 1, 0, _ => exact absurd hij (Nat.not_lt_zero _)
    | i' + 1, j' + 1, 0 => exact absurd hjk (Nat.not_lt_zero _)
    | i' + 1, j' + 1, k' + 1 =>
      have hi' : i' < ps.length := Nat.lt_of_succ_lt_succ hi
      have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
      have hk' : k' < ps.length := Nat.lt_of_succ_lt_succ hk
      have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
      have hjk' : j' < k' := Nat.lt_of_succ_lt_succ hjk
      exact allTriplesAbove_sound num den h2 ps hok.2 i' j' k' hi' hj' hk' hij' hjk'

/-! ### Part 3: Concrete Certified Integer-Lattice Witness for n = 13 -/

def pts13 : List Pt := [
  ⟨0, 0⟩,
  ⟨1000000000000, 0⟩,
  ⟨2461634917219, 1028404307076⟩,
  ⟨3789877411674, 2455909444640⟩,
  ⟨4621750179275, 4080055789006⟩,
  ⟨4837321024790, 5437851754779⟩,
  ⟨3867476182255, 5266062722942⟩,
  ⟨2490549700010, 4154296066487⟩,
  ⟨720521051434, 2201846230887⟩,
  ⟨0, 1000000000000⟩,
  ⟨3197615971522, 3784604232356⟩,
  ⟨1295741683521, 1307651508681⟩,
  ⟨3165981961143, 2639013686137⟩
]

def hull13 : List Pt := pts13.take 10
def hullArea2_13 : Int := 23289789216265858322978277
def minTriArea2_13 : Int := 720521051430937727064259

theorem pts13_len : pts13.length = 13 := rfl
theorem hull13_len : hull13.length = 10 := rfl

theorem hull13_subset_pts13 : ∀ p ∈ hull13, p ∈ pts13 :=
  fun _ hp => List.mem_of_mem_take hp

theorem hull13_area_exact :
    shoelace2 hull13 = hullArea2_13 ∧ fanArea2 hull13 = hullArea2_13 := by
  refine ⟨by decide, ?_⟩
  rw [fanArea2_eq_shoelace2]
  decide

theorem pts13_distinct :
    ∀ (i j : Nat) (hi : i < pts13.length) (hj : j < pts13.length),
      i < j → pts13[i] ≠ pts13[j] :=
  allPairsDistinct_sound pts13 (by decide)

theorem hull13_strict_convex :
    3 ≤ hull13.length ∧
    ∀ r < hull13.length,
      0 < cross (hull13.getD r ⟨0, 0⟩) (hull13.getD ((r + 1) % hull13.length) ⟨0, 0⟩)
                (hull13.getD ((r + 2) % hull13.length) ⟨0, 0⟩) :=
  isStrictConvexEdges_sound hull13 (by decide)

theorem hull13_positive_fan :
    ∀ (r : Nat) (hr : r + 1 < hull13.tail.length),
      0 < cross (hull13[0]'(by decide)) (hull13.tail[r]) (hull13.tail[r + 1]) :=
  isPositiveFan_sound ⟨0, 0⟩ hull13.tail (by decide)

theorem pts13_in_hull13 :
    ∀ r < hull13.length, ∀ p ∈ pts13,
      0 ≤ cross (hull13.getD r ⟨0, 0⟩) (hull13.getD ((r + 1) % hull13.length) ⟨0, 0⟩) p :=
  allPointsInHull_sound pts13 hull13 (by decide)

/-- **Exact Minimum Doubled Triangle Area Theorem (n = 13)**:
    Every one of the 286 triples of `pts13` has doubled area `≥ minTriArea2_13`,
    and equality is attained at triple `(2, 5, 12)`. -/
theorem heilbronn_convex_13_exact_min :
    (∀ (i j k : Nat) (hi : i < pts13.length) (hj : j < pts13.length) (hk : k < pts13.length),
      i < j → j < k → minTriArea2_13 ≤ triArea2 pts13[i] pts13[j] pts13[k]) ∧
    triArea2 (pts13[2]'(by decide)) (pts13[5]'(by decide)) (pts13[12]'(by decide)) = minTriArea2_13 :=
  ⟨allTriplesGe_sound minTriArea2_13 pts13 (by decide), by decide⟩

/-- **Certified Lower Bound Theorem (n = 13)**:
    All 286 triangles of `pts13` strictly exceed `30937207921 / 10^12 = 0.030937207921`
    times `Area(conv(pts13))`. -/
theorem heilbronn_convex_13_certified_lb :
    ∀ (i j k : Nat) (hi : i < pts13.length) (hj : j < pts13.length) (hk : k < pts13.length),
      i < j → j < k →
      triArea2 pts13[i] pts13[j] pts13[k] * 1000000000000 >
      30937207921 * shoelace2 hull13 :=
  allTriplesAbove_sound 30937207921 1000000000000 (shoelace2 hull13) pts13 (by decide)

/-- **Strict Comparison Against Novikov et al. (2025) Construction 1 (n = 13)**:
    Every triangle of `pts13` strictly exceeds `0.030936889034895654 * Area(conv(pts13))`. -/
theorem heilbronn_convex_13_gt_0_030936889034895654 :
    ∀ (i j k : Nat) (hi : i < pts13.length) (hj : j < pts13.length) (hk : k < pts13.length),
      i < j → j < k →
      triArea2 pts13[i] pts13[j] pts13[k] * 1000000000000000000 >
      30936889034895654 * shoelace2 hull13 := by
  intro i j k hi hj hk hij hjk
  have hge := heilbronn_convex_13_exact_min.1 i j k hi hj hk hij hjk
  have harea := hull13_area_exact.1
  rw [harea]
  simp only [minTriArea2_13, hullArea2_13] at hge ⊢
  omega

/-! ### Part 4: Concrete Certified Integer-Lattice Witness for n = 14 -/

def pts14 : List Pt := [
  ⟨0, 0⟩,
  ⟨1000000000000, 0⟩,
  ⟨2452162631168, 1000000000000⟩,
  ⟨4971399873376, 4222652075935⟩,
  ⟨6185530325606, 6172734402454⟩,
  ⟨6592286985762, 7827500446952⟩,
  ⟨5774516658756, 7827500446952⟩,
  ⟨3778283905766, 6172734402454⟩,
  ⟨2134335190682, 4186724282110⟩,
  ⟨0, 1000000000000⟩,
  ⟨4906879891892, 5289625545914⟩,
  ⟨3774516658759, 5289625545914⟩,
  ⟨1946562133843, 2462986821985⟩,
  ⟨2630095290104, 2462986821985⟩
]

def hull14 : List Pt := pts14.take 10
def hullArea2_14 : Int := 35925243210535889438868474
def minTriArea2_14 : Int := 999999999993235048715668

theorem pts14_len : pts14.length = 14 := rfl
theorem hull14_len : hull14.length = 10 := rfl

theorem hull14_subset_pts14 : ∀ p ∈ hull14, p ∈ pts14 :=
  fun _ hp => List.mem_of_mem_take hp

theorem hull14_area_exact :
    shoelace2 hull14 = hullArea2_14 ∧ fanArea2 hull14 = hullArea2_14 := by
  refine ⟨by decide, ?_⟩
  rw [fanArea2_eq_shoelace2]
  decide

theorem pts14_distinct :
    ∀ (i j : Nat) (hi : i < pts14.length) (hj : j < pts14.length),
      i < j → pts14[i] ≠ pts14[j] :=
  allPairsDistinct_sound pts14 (by decide)

theorem hull14_strict_convex :
    3 ≤ hull14.length ∧
    ∀ r < hull14.length,
      0 < cross (hull14.getD r ⟨0, 0⟩) (hull14.getD ((r + 1) % hull14.length) ⟨0, 0⟩)
                (hull14.getD ((r + 2) % hull14.length) ⟨0, 0⟩) :=
  isStrictConvexEdges_sound hull14 (by decide)

theorem hull14_positive_fan :
    ∀ (r : Nat) (hr : r + 1 < hull14.tail.length),
      0 < cross (hull14[0]'(by decide)) (hull14.tail[r]) (hull14.tail[r + 1]) :=
  isPositiveFan_sound ⟨0, 0⟩ hull14.tail (by decide)

theorem pts14_in_hull14 :
    ∀ r < hull14.length, ∀ p ∈ pts14,
      0 ≤ cross (hull14.getD r ⟨0, 0⟩) (hull14.getD ((r + 1) % hull14.length) ⟨0, 0⟩) p :=
  allPointsInHull_sound pts14 hull14 (by decide)

/-- **Exact Minimum Doubled Triangle Area Theorem (n = 14)**:
    Every one of the 364 triples of `pts14` has doubled area `≥ minTriArea2_14`,
    and equality is attained at triple `(2, 5, 10)`. -/
theorem heilbronn_convex_14_exact_min :
    (∀ (i j k : Nat) (hi : i < pts14.length) (hj : j < pts14.length) (hk : k < pts14.length),
      i < j → j < k → minTriArea2_14 ≤ triArea2 pts14[i] pts14[j] pts14[k]) ∧
    triArea2 (pts14[2]'(by decide)) (pts14[5]'(by decide)) (pts14[10]'(by decide)) = minTriArea2_14 :=
  ⟨allTriplesGe_sound minTriArea2_14 pts14 (by decide), by decide⟩

/-- **Certified Lower Bound Theorem (n = 14)**:
    All 364 triangles of `pts14` strictly exceed `27835580517 / 10^12 = 0.027835580517`
    times `Area(conv(pts14))`. -/
theorem heilbronn_convex_14_certified_lb :
    ∀ (i j k : Nat) (hi : i < pts14.length) (hj : j < pts14.length) (hk : k < pts14.length),
      i < j → j < k →
      triArea2 pts14[i] pts14[j] pts14[k] * 1000000000000 >
      27835580517 * shoelace2 hull14 :=
  allTriplesAbove_sound 27835580517 1000000000000 (shoelace2 hull14) pts14 (by decide)

/-- **Strict Comparison Against Novikov et al. (2025) Construction 2 (n = 14)**:
    Every triangle of `pts14` strictly exceeds `0.0278355715 * Area(conv(pts14))`
    (which itself exceeds the exact Construction 2 value `0.027835571458482138`). -/
theorem heilbronn_convex_14_gt_0_0278355715 :
    ∀ (i j k : Nat) (hi : i < pts14.length) (hj : j < pts14.length) (hk : k < pts14.length),
      i < j → j < k →
      triArea2 pts14[i] pts14[j] pts14[k] * 10000000000 >
      278355715 * shoelace2 hull14 := by
  intro i j k hi hj hk hij hjk
  have hge := heilbronn_convex_14_exact_min.1 i j k hi hj hk hij hjk
  have harea := hull14_area_exact.1
  rw [harea]
  simp only [minTriArea2_14, hullArea2_14] at hge ⊢
  omega

/-- **Strict Comparison Against the 10-Decimal Display Threshold `0.0278355805` (n = 14)**:
    Every triangle of `pts14` strictly exceeds `0.0278355805 * Area(conv(pts14))`. -/
theorem heilbronn_convex_14_gt_0_0278355805 :
    ∀ (i j k : Nat) (hi : i < pts14.length) (hj : j < pts14.length) (hk : k < pts14.length),
      i < j → j < k →
      triArea2 pts14[i] pts14[j] pts14[k] * 10000000000 >
      278355805 * shoelace2 hull14 := by
  intro i j k hi hj hk hij hjk
  have hge := heilbronn_convex_14_exact_min.1 i j k hi hj hk hij hjk
  have harea := hull14_area_exact.1
  rw [harea]
  simp only [minTriArea2_14, hullArea2_14] at hge ⊢
  omega

end HeilbronnConvex1314
