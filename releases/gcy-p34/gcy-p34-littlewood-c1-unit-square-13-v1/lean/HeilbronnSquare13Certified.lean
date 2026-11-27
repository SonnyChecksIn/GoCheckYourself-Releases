/-
  HeilbronnSquare13Certified.lean
  Standalone zero-Mathlib Lean 4.34.1 formalization (trustLevel = 0, complete kernel proof, zero warnings).

  Theorem 3 (Heilbronn's Problem in the Unit Square [0, 1]^2, n = 13):
    Exhibits 13 exact integer-lattice points in [0, S]^2 with S = 1000000000000
    whose 286 = C(13, 3) triangle doubled-areas all satisfy:
      |(x_j - x_i)(y_k - y_i) - (y_j - y_i)(x_k - x_i)| >= T = 54039833337531255185330.
    Scaling by 1/S and dividing by 2*S^2 on paper yields, with ZERO floating-point arithmetic:
      H_square(13) >= 54039833337531255185330 / (2 * 1000000000000^2) > 27019916668 / 1000000000000 = 0.027019916668,
    agreeing to within 3.46e-13 of the best-known Karpov-Friedman-Stead value 0.02701991666911110
    (and exceeding the historical Aug 2011 initial coordinate bound 0.02701927224).
-/

namespace HeilbronnSquare13

abbrev Pt := Int × Int

def inSquare (S : Int) (p : Pt) : Bool :=
  decide (0 ≤ p.1) && decide (p.1 ≤ S) && decide (0 ≤ p.2) && decide (p.2 ≤ S)

def doubledArea (p q r : Pt) : Nat :=
  ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)).natAbs

def allInSquare (S : Int) : List Pt → Bool
  | [] => true
  | p :: ps => inSquare S p && allInSquare S ps

def allPairsWith (T : Nat) (p q : Pt) : List Pt → Bool
  | [] => true
  | r :: rs => decide (T ≤ doubledArea p q r) && allPairsWith T p q rs

def allWithHead (T : Nat) (p : Pt) : List Pt → Bool
  | [] => true
  | q :: qs => allPairsWith T p q qs && allWithHead T p qs

def allTriAreaGe (T : Nat) : List Pt → Bool
  | [] => true
  | p :: ps => allWithHead T p ps && allTriAreaGe T ps

theorem inSquare_spec (S : Int) (p : Pt) (h : inSquare S p = true) :
    0 ≤ p.1 ∧ p.1 ≤ S ∧ 0 ≤ p.2 ∧ p.2 ≤ S := by
  unfold inSquare at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- General bridge: `allInSquare S pts = true` implies every indexed point lies in [0, S]^2. -/
theorem allInSquare_implies_get (S : Int) : ∀ (pts : List Pt) (i : Nat) (hi : i < pts.length),
    allInSquare S pts = true →
    0 ≤ pts[i].1 ∧ pts[i].1 ≤ S ∧ 0 ≤ pts[i].2 ∧ pts[i].2 ≤ S
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | p :: ps, 0, _, h => by
    simp only [allInSquare, Bool.and_eq_true] at h
    exact inSquare_spec S p h.1
  | p :: ps, i + 1, hi, h => by
    simp only [allInSquare, Bool.and_eq_true] at h
    exact allInSquare_implies_get S ps i (Nat.lt_of_succ_lt_succ hi) h.2

theorem allPairsWith_implies_get (T : Nat) (p q : Pt) :
    ∀ (rs : List Pt) (k : Nat) (hk : k < rs.length),
      allPairsWith T p q rs = true → T ≤ doubledArea p q rs[k]
  | [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | r :: rs, 0, _, h => by
    simp only [allPairsWith, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | r :: rs, k + 1, hk, h => by
    simp only [allPairsWith, Bool.and_eq_true] at h
    exact allPairsWith_implies_get T p q rs k (Nat.lt_of_succ_lt_succ hk) h.2

theorem allWithHead_implies_get (T : Nat) (p : Pt) :
    ∀ (qs : List Pt) (j k : Nat) (hjk : j < k) (hk : k < qs.length),
      allWithHead T p qs = true → T ≤ doubledArea p qs[j] qs[k]
  | [], _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | q :: qs, 0, 0, hjk, _, _ => absurd hjk (Nat.lt_irrefl 0)
  | q :: qs, 0, k + 1, _, hk, h => by
    simp only [allWithHead, Bool.and_eq_true] at h
    exact allPairsWith_implies_get T p q qs k (Nat.lt_of_succ_lt_succ hk) h.1
  | q :: qs, j + 1, 0, hjk, _, _ => absurd hjk (Nat.not_lt_zero _)
  | q :: qs, j + 1, k + 1, hjk, hk, h => by
    simp only [allWithHead, Bool.and_eq_true] at h
    exact allWithHead_implies_get T p qs j k (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk) h.2

/-- General bridge: `allTriAreaGe T pts = true` implies EVERY ordered triple i < j < k
    has doubled triangle area >= T. -/
theorem allTriAreaGe_implies_forall_triple (T : Nat) :
    ∀ (pts : List Pt) (i j k : Nat) (hij : i < j) (hjk : j < k) (hk : k < pts.length),
      allTriAreaGe T pts = true → T ≤ doubledArea pts[i] pts[j] pts[k]
  | [], _, _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | p :: ps, 0, 0, _, hij, _, _, _ => absurd hij (Nat.lt_irrefl 0)
  | p :: ps, 0, j + 1, 0, _, hjk, _, _ => absurd hjk (Nat.not_lt_zero _)
  | p :: ps, 0, j + 1, k + 1, _, hjk, hk, h => by
    simp only [allTriAreaGe, Bool.and_eq_true] at h
    exact allWithHead_implies_get T p ps j k (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk) h.1
  | p :: ps, i + 1, 0, _, hij, _, _, _ => absurd hij (Nat.not_lt_zero _)
  | p :: ps, i + 1, j + 1, 0, _, hjk, _, _ => absurd hjk (Nat.not_lt_zero _)
  | p :: ps, i + 1, j + 1, k + 1, hij, hjk, hk, h => by
    simp only [allTriAreaGe, Bool.and_eq_true] at h
    exact allTriAreaGe_implies_forall_triple T ps i j k
      (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk) h.2

/-! ### Theorem 3: Exact n = 13 Unit-Square Witness -/

def S13 : Int := 1000000000000
def T13 : Nat := 54039833337531255185330

def pts13 : List Pt := [
  (900738298846, 1000000000000),
  (97468809814, 103007735944),
  (98483871460, 654922635153),
  (385565479071, 912049483716),
  (366693407267, 671477013811),
  (1000000000000, 251464173037),
  (0, 1000000000000),
  (912368868725, 35232236014),
  (558015868084, 238638515305),
  (850754205410, 499870484411),
  (1000000000000, 912049483716),
  (0, 344712261895),
  (538648539686, 0)
]

theorem pts13_length : pts13.length = 13 := by decide

theorem pts13_in_square_check : allInSquare S13 pts13 = true := by decide

theorem pts13_triangles_check : allTriAreaGe T13 pts13 = true := by decide

/-- Every point of `pts13` lies inside the lattice square [0, S13]^2. -/
theorem heilbronn_sq13_in_unit_square (i : Nat) (hi : i < pts13.length) :
    0 ≤ pts13[i].1 ∧ pts13[i].1 ≤ S13 ∧ 0 ≤ pts13[i].2 ∧ pts13[i].2 ≤ S13 :=
  allInSquare_implies_get S13 pts13 i hi pts13_in_square_check

/-- Every one of the C(13, 3) = 286 triangles has doubled area >= T13. -/
theorem heilbronn_sq13_all_286_triangles_ge (i j k : Nat)
    (hij : i < j) (hjk : j < k) (hk : k < pts13.length) :
    T13 ≤ doubledArea pts13[i] pts13[j] pts13[k] :=
  allTriAreaGe_implies_forall_triple T13 pts13 i j k hij hjk hk pts13_triangles_check

/-- Certified exact rational lower bound > 27019916668 / 1000000000000. -/
theorem heilbronn_sq13_certified_lb :
    T13 * 1000000000000 > 27019916668 * (2 * S13.toNat * S13.toNat) := by
  decide

/-- Certified lower bound strictly exceeds 0.027. -/
theorem heilbronn_sq13_exceeds_0_027 :
    T13 * 1000 > 27 * (2 * S13.toNat * S13.toNat) := by
  decide

/-- Certified lower bound strictly exceeds P. Karpov's August 2011 initial coordinate bound 0.02701927224. -/
theorem heilbronn_sq13_exceeds_karpov_2011_initial :
    T13 * 100000000000 > 2701927224 * (2 * S13.toNat * S13.toNat) := by
  decide

/-- Certified lower bound strictly exceeds 0.0270199 (agreeing to within 3.46e-13 of the refined
    Karpov-Friedman-Stead value 0.02701991666911110). -/
theorem heilbronn_sq13_exceeds_0_0270199 :
    T13 * 10000000 > 270199 * (2 * S13.toNat * S13.toNat) := by
  decide

end HeilbronnSquare13
