/-
  ThreeBodyCertified.lean — Standalone Zero-Mathlib Lean 4.34.1 Core
  Three-Body Periodic Orbits, Morse Index, and Conditional KAM (97/80) — GCY-2 Standard

  Author: Sonny (2026)
  Toolchain: Lean 4.34.1 (standalone, zero Mathlib, zero proof-escape placeholders,
             zero compiler-trust reduction, zero Classical.choice,
             compiled with `-DwarningAsError=true`).

  Scope (40 pinned target theorems):
    1. Integer analogues of 1D and 2D (l_infinity) Krawczyk / Banach contraction-inclusion,
       uniqueness, and a posteriori root-error bounds over exact integers (`Int`).
    2. Quantified 2x2 symplectic preservation (M^T J M = det(M) J) and elliptic/hyperbolic
       trace-discriminant stability criteria.
    3. Quantified 4D reciprocal-quartic monodromy identities (trace, trace-square,
       Krein discriminant, |tr(M)| > 8 instability criterion, and elliptic root-interval criterion).
    4. Quantified planar three-body algebraic conservation laws for arbitrary rational mass
       m3 = p/q (center of mass, linear momentum, angular momentum, and cleared-denominator
       total energy cancellation), reversing-symmetry involution R^2 = I, 3-equation half-period
       symmetry-return sufficiency theorem, and exact m3 = 97/80 and m3 = 1 energy specializations.
    5. Quantified Sylvester block kernel-elimination identity and 2x2 Rump homotopy strict
       diagonal dominance (justifying pinning out the exact 1D rotation and time-shift zero modes
       and inertia invariance in broken-geodesic Morse index certification).
    6. Conditional KAM implication structure, rational sign-negativity checks on externally
       computed / archival twist intervals, and verified count ledger for this 35-orbit deposit.
-/

namespace ThreeBodyCertified

-- ============================================================================
-- Section 1: Integer Analogues of 1D and 2D Krawczyk Contraction & Uniqueness
-- ============================================================================

/-- Integer absolute value as Int (avoids Nat coercions in linear inequalities). -/
def iabs (x : Int) : Int := if x < 0 then -x else x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  split <;> omega

theorem iabs_zero_iff (x : Int) : iabs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold iabs at h
    split at h <;> omega
  · intro h
    subst h
    decide

theorem iabs_sub_comm (x y : Int) : iabs (x - y) = iabs (y - x) := by
  unfold iabs
  split <;> split <;> omega

theorem iabs_triangle (x y : Int) : iabs (x + y) ≤ iabs x + iabs y := by
  unfold iabs
  split <;> split <;> split <;> omega

theorem iabs_sub_triangle (x y z : Int) : iabs (x - z) ≤ iabs (x - y) + iabs (y - z) := by
  have h : x - z = (x - y) + (y - z) := by omega
  rw [h]
  exact iabs_triangle (x - y) (y - z)

theorem iabs_le_iff (x b : Int) : iabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    unfold iabs at h
    split at h <;> exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    unfold iabs
    split <;> omega

theorem iabs_lt_iff (x b : Int) : iabs x < b ↔ -b < x ∧ x < b := by
  constructor
  · intro h
    unfold iabs at h
    split at h <;> exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    unfold iabs
    split <;> omega

theorem mul_le_mul_of_nonneg_left_int {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  have h2 : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega

theorem mul_lt_mul_of_pos_right_int {a b c : Int} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : 0 < (b - a) * c := Int.mul_pos (by omega) hc
  have h2 : (b - a) * c = b * c - a * c := Int.sub_mul b a c
  omega

/--
  Integer analogue of 1D Krawczyk Strict Interior Self-Map Theorem.
  For any map K : Int -> Int, center x0, radius r > 0, denominator D > 0,
  contraction numerator q (0 <= q < D), and residual bound c:
  if K is (q/D)-Lipschitz on [x0 - r, x0 + r], |K(x0) - x0|*D <= c, and c + q*r < D*r,
  then K maps every point of [x0 - r, x0 + r] strictly into the interior (x0 - r, x0 + r).
-/
theorem krawczyk_1d_strict_inclusion
    (K : Int → Int) (x0 r D q c : Int)
    (hr : 0 < r) (hD : 0 < D) (hq0 : 0 ≤ q)
    (h_lip : ∀ x y : Int, iabs (x - x0) ≤ r → iabs (y - x0) ≤ r →
      D * iabs (K x - K y) ≤ q * iabs (x - y))
    (h_res : D * iabs (K x0 - x0) ≤ c)
    (h_margin : c + q * r < D * r)
    (x : Int) (hx : iabs (x - x0) ≤ r) :
    iabs (K x - x0) < r := by
  have hx0 : iabs (x0 - x0) ≤ r := by
    have : x0 - x0 = 0 := by omega
    rw [this]; unfold iabs; split <;> omega
  have htri : iabs (K x - x0) ≤ iabs (K x - K x0) + iabs (K x0 - x0) :=
    iabs_sub_triangle (K x) (K x0) x0
  have hDtri : D * iabs (K x - x0) ≤ D * (iabs (K x - K x0) + iabs (K x0 - x0)) :=
    mul_le_mul_of_nonneg_left_int htri (by omega)
  have hdist : D * (iabs (K x - K x0) + iabs (K x0 - x0)) =
      D * iabs (K x - K x0) + D * iabs (K x0 - x0) := Int.mul_add D _ _
  have hkx : D * iabs (K x - K x0) ≤ q * iabs (x - x0) := h_lip x x0 hx hx0
  have hqr : q * iabs (x - x0) ≤ q * r := mul_le_mul_of_nonneg_left_int hx hq0
  have hlt : D * iabs (K x - x0) < D * r := by omega
  by_cases hge : r ≤ iabs (K x - x0)
  · have := mul_le_mul_of_nonneg_left_int hge (by omega : 0 ≤ D)
    omega
  · omega

/--
  Integer analogue of 1D Banach / Krawczyk Fixed-Point Uniqueness Theorem.
  If K is strictly contractive (0 <= q < D) on [x0 - r, x0 + r], then K has at most one
  fixed point in [x0 - r, x0 + r].
-/
theorem krawczyk_1d_uniqueness
    (K : Int → Int) (x0 r D q : Int)
    (hq_lt : q < D)
    (h_lip : ∀ x y : Int, iabs (x - x0) ≤ r → iabs (y - x0) ≤ r →
      D * iabs (K x - K y) ≤ q * iabs (x - y))
    (x y : Int) (hx : iabs (x - x0) ≤ r) (hy : iabs (y - x0) ≤ r)
    (hfx : K x = x) (hfy : K y = y) :
    x = y := by
  have h1 : D * iabs (K x - K y) ≤ q * iabs (x - y) := h_lip x y hx hy
  rw [hfx, hfy] at h1
  have hnn : 0 ≤ iabs (x - y) := iabs_nonneg (x - y)
  have hdiff : (D - q) * iabs (x - y) ≤ 0 := by
    have : (D - q) * iabs (x - y) = D * iabs (x - y) - q * iabs (x - y) := Int.sub_mul D q _
    omega
  by_cases hpos : 0 < iabs (x - y)
  · have : 0 < (D - q) * iabs (x - y) := Int.mul_pos (by omega) hpos
    omega
  · have hzero : iabs (x - y) = 0 := by omega
    have := (iabs_zero_iff (x - y)).mp hzero
    omega

/--
  Integer analogue of 1D A Posteriori Root Error Bound:
  Any fixed point x* in [x0 - r, x0 + r] satisfies (D - q) * |x* - x0| <= c.
-/
theorem krawczyk_1d_root_bound
    (K : Int → Int) (x0 r D q c : Int)
    (hD : 0 < D)
    (h_lip : ∀ x y : Int, iabs (x - x0) ≤ r → iabs (y - x0) ≤ r →
      D * iabs (K x - K y) ≤ q * iabs (x - y))
    (h_res : D * iabs (K x0 - x0) ≤ c)
    (x : Int) (hx : iabs (x - x0) ≤ r) (hfx : K x = x) :
    (D - q) * iabs (x - x0) ≤ c := by
  have hx0 : iabs (x0 - x0) ≤ r := by
    have hr0 : 0 ≤ iabs (x - x0) := iabs_nonneg (x - x0)
    have : x0 - x0 = 0 := by omega
    rw [this]; unfold iabs; split <;> omega
  have htri : iabs (x - x0) ≤ iabs (x - K x0) + iabs (K x0 - x0) :=
    iabs_sub_triangle x (K x0) x0
  have hDtri : D * iabs (x - x0) ≤ D * iabs (x - K x0) + D * iabs (K x0 - x0) := by
    have h1 := mul_le_mul_of_nonneg_left_int htri (by omega : 0 ≤ D)
    have h2 : D * (iabs (x - K x0) + iabs (K x0 - x0)) =
        D * iabs (x - K x0) + D * iabs (K x0 - x0) := Int.mul_add D _ _
    omega
  have hlip : D * iabs (K x - K x0) ≤ q * iabs (x - x0) := h_lip x x0 hx hx0
  rw [hfx] at hlip
  have hsub : (D - q) * iabs (x - x0) = D * iabs (x - x0) - q * iabs (x - x0) := Int.sub_mul D q _
  omega

/-- Exact 2D l_infinity norm on Int x Int. -/
def normInf2 (u : Int × Int) : Int :=
  let a := iabs u.1
  let b := iabs u.2
  if a ≤ b then b else a

def sub2 (u v : Int × Int) : Int × Int := (u.1 - v.1, u.2 - v.2)

theorem normInf2_nonneg (u : Int × Int) : 0 ≤ normInf2 u := by
  unfold normInf2
  have h1 := iabs_nonneg u.1
  have h2 := iabs_nonneg u.2
  dsimp only
  split <;> omega

theorem normInf2_zero_iff (u : Int × Int) : normInf2 u = 0 ↔ u.1 = 0 ∧ u.2 = 0 := by
  constructor
  · intro h
    unfold normInf2 at h
    have h1 := iabs_nonneg u.1
    have h2 := iabs_nonneg u.2
    dsimp only at h
    split at h
    · have z2 : iabs u.2 = 0 := by omega
      have z1 : iabs u.1 = 0 := by omega
      exact ⟨(iabs_zero_iff u.1).mp z1, (iabs_zero_iff u.2).mp z2⟩
    · have z1 : iabs u.1 = 0 := by omega
      have z2 : iabs u.2 = 0 := by omega
      exact ⟨(iabs_zero_iff u.1).mp z1, (iabs_zero_iff u.2).mp z2⟩
  · intro ⟨h1, h2⟩
    unfold normInf2
    rw [(iabs_zero_iff u.1).mpr h1, (iabs_zero_iff u.2).mpr h2]
    decide

theorem normInf2_sub_triangle (u v w : Int × Int) :
    normInf2 (sub2 u w) ≤ normInf2 (sub2 u v) + normInf2 (sub2 v w) := by
  have t1 := iabs_sub_triangle u.1 v.1 w.1
  have t2 := iabs_sub_triangle u.2 v.2 w.2
  unfold normInf2 sub2
  dsimp only
  split <;> split <;> split <;> omega

/--
  Integer analogue of 2D (l_infinity) Krawczyk Strict Inclusion Theorem.
-/
theorem krawczyk_2d_strict_inclusion
    (K : Int × Int → Int × Int) (z0 : Int × Int) (r D q c : Int)
    (hr : 0 < r) (hD : 0 < D) (hq0 : 0 ≤ q)
    (h_lip : ∀ u v : Int × Int, normInf2 (sub2 u z0) ≤ r → normInf2 (sub2 v z0) ≤ r →
      D * normInf2 (sub2 (K u) (K v)) ≤ q * normInf2 (sub2 u v))
    (h_res : D * normInf2 (sub2 (K z0) z0) ≤ c)
    (h_margin : c + q * r < D * r)
    (u : Int × Int) (hu : normInf2 (sub2 u z0) ≤ r) :
    normInf2 (sub2 (K u) z0) < r := by
  have hz0 : normInf2 (sub2 z0 z0) ≤ r := by
    have h0 : normInf2 (sub2 z0 z0) = 0 := by
      rw [normInf2_zero_iff]; unfold sub2; exact ⟨by omega, by omega⟩
    omega
  have htri := normInf2_sub_triangle (K u) (K z0) z0
  have hDtri : D * normInf2 (sub2 (K u) z0) ≤
      D * normInf2 (sub2 (K u) (K z0)) + D * normInf2 (sub2 (K z0) z0) := by
    have h1 := mul_le_mul_of_nonneg_left_int htri (by omega : 0 ≤ D)
    have h2 := Int.mul_add D (normInf2 (sub2 (K u) (K z0))) (normInf2 (sub2 (K z0) z0))
    omega
  have hku : D * normInf2 (sub2 (K u) (K z0)) ≤ q * normInf2 (sub2 u z0) := h_lip u z0 hu hz0
  have hqr : q * normInf2 (sub2 u z0) ≤ q * r := mul_le_mul_of_nonneg_left_int hu hq0
  have hlt : D * normInf2 (sub2 (K u) z0) < D * r := by omega
  by_cases hge : r ≤ normInf2 (sub2 (K u) z0)
  · have := mul_le_mul_of_nonneg_left_int hge (by omega : 0 ≤ D)
    omega
  · omega

/--
  Integer analogue of 2D (l_infinity) Banach / Krawczyk Fixed-Point Uniqueness Theorem.
-/
theorem krawczyk_2d_uniqueness
    (K : Int × Int → Int × Int) (z0 : Int × Int) (r D q : Int)
    (hq_lt : q < D)
    (h_lip : ∀ u v : Int × Int, normInf2 (sub2 u z0) ≤ r → normInf2 (sub2 v z0) ≤ r →
      D * normInf2 (sub2 (K u) (K v)) ≤ q * normInf2 (sub2 u v))
    (u v : Int × Int) (hu : normInf2 (sub2 u z0) ≤ r) (hv : normInf2 (sub2 v z0) ≤ r)
    (hfu : K u = u) (hfv : K v = v) :
    u = v := by
  have h1 := h_lip u v hu hv
  rw [hfu, hfv] at h1
  have hnn := normInf2_nonneg (sub2 u v)
  have hsub : (D - q) * normInf2 (sub2 u v) = D * normInf2 (sub2 u v) - q * normInf2 (sub2 u v) :=
    Int.sub_mul D q _
  by_cases hpos : 0 < normInf2 (sub2 u v)
  · have : 0 < (D - q) * normInf2 (sub2 u v) := Int.mul_pos (by omega) hpos
    omega
  · have hzero : normInf2 (sub2 u v) = 0 := by omega
    have ⟨h1eq, h2eq⟩ := (normInf2_zero_iff (sub2 u v)).mp hzero
    unfold sub2 at h1eq h2eq
    cases u with | mk u1 u2 =>
    cases v with | mk v1 v2 =>
    simp only at h1eq h2eq
    exact Prod.ext (by omega) (by omega)

-- ============================================================================
-- Section 2: Quantified 2x2 Symplectic & Trace Stability Criteria
-- ============================================================================

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def Mat2.transpose (M : Mat2) : Mat2 := ⟨M.a, M.c, M.b, M.d⟩
def Mat2.trace (M : Mat2) : Int := M.a + M.d
def Mat2.det (M : Mat2) : Int := M.a * M.d - M.b * M.c
def J2 : Mat2 := ⟨0, 1, -1, 0⟩
def Mat2.scale (k : Int) (M : Mat2) : Mat2 := ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩

/-- Every 2x2 matrix satisfies M^T J2 M = det(M) * J2 identically. -/
theorem symplectic2_identity (M : Mat2) :
    Mat2.mul (Mat2.mul M.transpose J2) M = Mat2.scale M.det J2 := by
  cases M with | mk a b c d =>
  unfold Mat2.mul Mat2.transpose Mat2.scale Mat2.det J2
  simp only [Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one, Int.mul_neg]
  have e1 : (-c) * a + a * c = 0 := by
    rw [Int.neg_mul, Int.mul_comm c a]; omega
  have e2 : (-c) * b + a * d = a * d - b * c := by
    rw [Int.neg_mul, Int.mul_comm c b]; omega
  have e3 : (-d) * a + b * c = -(a * d - b * c) := by
    rw [Int.neg_mul, Int.mul_comm d a]; omega
  have e4 : (-d) * b + b * d = 0 := by
    rw [Int.neg_mul, Int.mul_comm d b]; omega
  rw [e1, e2, e3, e4]

/--
  Quantified 2D Symplectic Elliptic Stability Criterion (scaled by denominator D > 0):
  If det(M) = D^2 and |tr(M)| < 2*D, then the characteristic discriminant
  Delta = tr(M)^2 - 4*det(M) is strictly negative (purely complex-conjugate eigenvalues on S^1).
-/
theorem symplectic2_elliptic_disc_neg (M : Mat2) (D : Int)
    (hdet : M.det = D * D) (htr : iabs M.trace < 2 * D) :
    M.trace * M.trace - 4 * M.det < 0 := by
  have ⟨hlo, hhi⟩ := (iabs_lt_iff M.trace (2 * D)).mp htr
  have h1 : 0 < 2 * D - M.trace := by omega
  have h2 : 0 < 2 * D + M.trace := by omega
  have hprod : 0 < (2 * D - M.trace) * (2 * D + M.trace) := Int.mul_pos h1 h2
  have hexp : (2 * D - M.trace) * (2 * D + M.trace) = 4 * (D * D) - M.trace * M.trace := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have c1 : 2 * D * (2 * D) = 4 * (D * D) := by
      calc 2 * D * (2 * D) = 2 * (D * (2 * D)) := Int.mul_assoc 2 D (2 * D)
        _ = 2 * (2 * (D * D)) := by rw [Int.mul_left_comm D 2 D]
        _ = (2 * 2) * (D * D) := (Int.mul_assoc 2 2 (D * D)).symm
        _ = 4 * (D * D) := rfl
    have c2 : 2 * D * M.trace = M.trace * (2 * D) := Int.mul_comm (2 * D) M.trace
    omega
  rw [hdet]
  omega

/--
  Quantified 2D Symplectic Hyperbolic Instability Criterion:
  If det(M) = D^2 and |tr(M)| > 2*D (with D > 0), then Delta = tr(M)^2 - 4*det(M) > 0.
-/
theorem symplectic2_hyperbolic_disc_pos (M : Mat2) (D : Int)
    (hD : 0 < D) (hdet : M.det = D * D) (htr : 2 * D < iabs M.trace) :
    0 < M.trace * M.trace - 4 * M.det := by
  have hexp : (M.trace - 2 * D) * (M.trace + 2 * D) = M.trace * M.trace - 4 * (D * D) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have c1 : 2 * D * (2 * D) = 4 * (D * D) := by
      calc 2 * D * (2 * D) = 2 * (D * (2 * D)) := Int.mul_assoc 2 D (2 * D)
        _ = 2 * (2 * (D * D)) := by rw [Int.mul_left_comm D 2 D]
        _ = (2 * 2) * (D * D) := (Int.mul_assoc 2 2 (D * D)).symm
        _ = 4 * (D * D) := rfl
    have c2 : M.trace * (2 * D) = 2 * D * M.trace := Int.mul_comm M.trace (2 * D)
    omega
  unfold iabs at htr
  rw [hdet]
  split at htr
  · have h1 : 0 < (-M.trace - 2 * D) := by omega
    have h2 : 0 < (-M.trace + 2 * D) := by omega
    have hp : 0 < (-M.trace - 2 * D) * (-M.trace + 2 * D) := Int.mul_pos h1 h2
    have hneg : (-M.trace - 2 * D) * (-M.trace + 2 * D) = (M.trace - 2 * D) * (M.trace + 2 * D) := by
      have : (-M.trace - 2 * D) = -(M.trace + 2 * D) := by omega
      have : (-M.trace + 2 * D) = -(M.trace - 2 * D) := by omega
      rw [‹-M.trace - 2 * D = -(M.trace + 2 * D)›, ‹-M.trace + 2 * D = -(M.trace - 2 * D)›,
          Int.neg_mul_neg, Int.mul_comm]
    omega
  · have h1 : 0 < M.trace - 2 * D := by omega
    have h2 : 0 < M.trace + 2 * D := by omega
    have hp : 0 < (M.trace - 2 * D) * (M.trace + 2 * D) := Int.mul_pos h1 h2
    omega

-- ============================================================================
-- Section 3: Quantified 4D Reciprocal-Quartic Monodromy Stability Theorems
-- ============================================================================

/--
  Algebraic identity behind the 8D-to-4D monodromy stability formula:
  With S = u1 + u2 and T2 = u1^2 + u2^2 (since tr(M^2) = 4 + (u1^2 - 2) + (u2^2 - 2) = u1^2 + u2^2),
  the stability discriminant 2*T2 - S^2 equals (u1 - u2)^2 >= 0 identically.
-/
theorem monodromy_quartic_discriminant (u1 u2 : Int) :
    2 * (u1 * u1 + u2 * u2) - (u1 + u2) * (u1 + u2) = (u1 - u2) * (u1 - u2) := by
  have h1 : (u1 + u2) * (u1 + u2) = u1 * u1 + 2 * (u1 * u2) + u2 * u2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u2 u1]; omega
  have h2 : (u1 - u2) * (u1 - u2) = u1 * u1 - 2 * (u1 * u2) + u2 * u2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u2 u1]; omega
  omega

/--
  Quantified 8D Trace Instability Criterion (used for masses 1, 1, 3/2):
  If both reduced pair traces lie in [-2D, 2D], then the full 8D trace tr(M) = 4D + u1 + u2
  satisfies |tr(M)| <= 8D. Contrapositively, |tr(M)| > 8D forces linear instability.
-/
theorem monodromy_trace_bound_of_elliptic (u1 u2 D : Int)
    (h1 : iabs u1 ≤ 2 * D) (h2 : iabs u2 ≤ 2 * D) :
    iabs (4 * D + u1 + u2) ≤ 8 * D := by
  have ⟨l1, r1⟩ := (iabs_le_iff u1 (2 * D)).mp h1
  have ⟨l2, r2⟩ := (iabs_le_iff u2 (2 * D)).mp h2
  exact (iabs_le_iff (4 * D + u1 + u2) (8 * D)).mpr ⟨by omega, by omega⟩

/--
  Quantified 4D Elliptic Root-Location Theorem:
  If u1, u2 are roots of x^2 - S*x + P = 0 (scaled by D > 0) satisfying
  4*D^2 - 2*D*S + P > 0, 4*D^2 + 2*D*S + P > 0, and |S| < 4*D,
  then both roots satisfy |u1| < 2*D and |u2| < 2*D.
-/
theorem quartic_roots_strictly_elliptic (u1 u2 D : Int) (_hD : 0 < D)
    (h_plus : 0 < 4 * (D * D) - 2 * D * (u1 + u2) + u1 * u2)
    (h_minus : 0 < 4 * (D * D) + 2 * D * (u1 + u2) + u1 * u2)
    (h_sum : iabs (u1 + u2) < 4 * D) :
    iabs u1 < 2 * D ∧ iabs u2 < 2 * D := by
  have ⟨hs_lo, hs_hi⟩ := (iabs_lt_iff (u1 + u2) (4 * D)).mp h_sum
  have f1 : (2 * D - u1) * (2 * D - u2) = 4 * (D * D) - 2 * D * (u1 + u2) + u1 * u2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : 2 * D * (2 * D) = 4 * (D * D) := by
      calc 2 * D * (2 * D) = 2 * (D * (2 * D)) := Int.mul_assoc 2 D (2 * D)
        _ = 2 * (2 * (D * D)) := by rw [Int.mul_left_comm D 2 D]
        _ = 4 * (D * D) := by rw [← Int.mul_assoc]; rfl
    have c2 : u1 * (2 * D) = 2 * D * u1 := Int.mul_comm u1 (2 * D)
    have c3 : 2 * D * (u1 + u2) = 2 * D * u1 + 2 * D * u2 := Int.mul_add (2 * D) u1 u2
    omega
  have f2 : (2 * D + u1) * (2 * D + u2) = 4 * (D * D) + 2 * D * (u1 + u2) + u1 * u2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : 2 * D * (2 * D) = 4 * (D * D) := by
      calc 2 * D * (2 * D) = 2 * (D * (2 * D)) := Int.mul_assoc 2 D (2 * D)
        _ = 2 * (2 * (D * D)) := by rw [Int.mul_left_comm D 2 D]
        _ = 4 * (D * D) := by rw [← Int.mul_assoc]; rfl
    have c2 : u1 * (2 * D) = 2 * D * u1 := Int.mul_comm u1 (2 * D)
    have c3 : 2 * D * (u1 + u2) = 2 * D * u1 + 2 * D * u2 := Int.mul_add (2 * D) u1 u2
    omega
  have hp1 : 0 < (2 * D - u1) * (2 * D - u2) := by omega
  have hp2 : 0 < (2 * D + u1) * (2 * D + u2) := by omega
  have hu1_hi : u1 < 2 * D := by
    by_cases h : 2 * D ≤ u1
    · have h_nonpos : 2 * D - u1 ≤ 0 := by omega
      have h_pos2 : 0 < 2 * D - u2 := by omega
      have : (2 * D - u1) * (2 * D - u2) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(2 * D - u1)) (by omega : 0 ≤ 2 * D - u2)
        rw [Int.neg_mul] at this
        omega
      omega
    · omega
  have hu2_hi : u2 < 2 * D := by
    by_cases h : 2 * D ≤ u2
    · have h_pos1 : 0 < 2 * D - u1 := by omega
      have : (2 * D - u1) * (2 * D - u2) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ 2 * D - u1) (by omega : 0 ≤ -(2 * D - u2))
        rw [Int.mul_neg] at this
        omega
      omega
    · omega
  have hu1_lo : -(2 * D) < u1 := by
    by_cases h : u1 ≤ -(2 * D)
    · have h_pos2 : 0 < 2 * D + u2 := by omega
      have : (2 * D + u1) * (2 * D + u2) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(2 * D + u1)) (by omega : 0 ≤ 2 * D + u2)
        rw [Int.neg_mul] at this
        omega
      omega
    · omega
  have hu2_lo : -(2 * D) < u2 := by
    by_cases h : u2 ≤ -(2 * D)
    · have h_pos1 : 0 < 2 * D + u1 := by omega
      have : (2 * D + u1) * (2 * D + u2) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ 2 * D + u1) (by omega : 0 ≤ -(2 * D + u2))
        rw [Int.mul_neg] at this
        omega
      omega
    · omega
  exact ⟨(iabs_lt_iff u1 (2 * D)).mpr ⟨hu1_lo, hu1_hi⟩,
         (iabs_lt_iff u2 (2 * D)).mpr ⟨hu2_lo, hu2_hi⟩⟩

-- ============================================================================
-- Section 4: Planar Three-Body Conservation, Reversing Symmetry & Energy Laws
-- ============================================================================

structure State8 where
  q1x : Int
  q1y : Int
  q2x : Int
  q2y : Int
  v1x : Int
  v1y : Int
  v2x : Int
  v2y : Int
  deriving DecidableEq, Repr

/-- Exact reversing-symmetry involution R(q1, q2, v1, v2) = (-q2, -q1, v2, v1). -/
def reversorR (x : State8) : State8 :=
  ⟨-x.q2x, -x.q2y, -x.q1x, -x.q1y, x.v2x, x.v2y, x.v1x, x.v1y⟩

theorem reversorR_involutive (x : State8) : reversorR (reversorR x) = x := by
  cases x
  unfold reversorR
  simp only [Int.neg_neg]

/-- Euler isosceles initial state (positions scaled by s > 0: q1=(-s,0), q2=(s,0)). -/
def eulerStart (s vx vy : Int) : State8 :=
  ⟨-s, 0, s, 0, vx, vy, vx, vy⟩

theorem eulerStart_is_R_fixed (s vx vy : Int) :
    reversorR (eulerStart s vx vy) = eulerStart s vx vy := by
  unfold reversorR eulerStart
  simp only [Int.neg_neg, Int.neg_zero]

/--
  Quantified Conservation Laws at Euler Start for arbitrary rational mass m3 = p / q
  (cleared denominators over Int):
  With m1 = m2 = 1, m3 = p/q, q1 = (-s, 0), q2 = (s, 0), q3 = (0, 0), v1 = v2 = (vx, vy),
  and any third-body velocity (v3x, v3y) satisfying the mass-momentum balance
  p * v3x = -2 * q * vx and p * v3y = -2 * q * vy:
    - Center of mass (scaled by q): q*q1 + q*q2 + p*q3 = (0, 0),
    - Total linear momentum (scaled by q): q*v1 + q*v2 + p*v3 = (0, 0),
    - Total angular momentum: q1 x v1 + q2 x v2 + m3*(q3 x v3) = 0 (since q3 = (0, 0)).
-/
theorem eulerStart_conservation (s vx vy p q v3x v3y : Int)
    (hv3x : p * v3x = -2 * q * vx)
    (hv3y : p * v3y = -2 * q * vy) :
    let st := eulerStart s vx vy
    (q * st.q1x + q * st.q2x + p * 0 = 0) ∧
    (q * st.q1y + q * st.q2y + p * 0 = 0) ∧
    (q * st.v1x + q * st.v2x + p * v3x = 0) ∧
    (q * st.v1y + q * st.v2y + p * v3y = 0) ∧
    ((st.q1x * st.v1y - st.q1y * st.v1x) + (st.q2x * st.v2y - st.q2y * st.v2x) = 0) := by
  unfold eulerStart
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.mul_neg, Int.mul_zero]; omega
  · rw [Int.mul_zero, Int.mul_zero]; omega
  · rw [hv3x]
    have h : -2 * q * vx = -(2 * (q * vx)) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
    omega
  · rw [hv3y]
    have h : -2 * q * vy = -(2 * (q * vy)) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
    omega
  · rw [Int.neg_mul, Int.zero_mul]; omega

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at this
    exact this

theorem lagrange_2d_int (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) =
    (a * c + b * d) * (a * c + b * d) + (c * b - d * a) * (c * b - d * a) := by
  have e1 : (a * a + b * b) * (c * c + d * d) =
      a * a * (c * c) + a * a * (d * d) + b * b * (c * c) + b * b * (d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e2 : (a * c + b * d) * (a * c + b * d) =
      (a * c) * (a * c) + 2 * ((a * c) * (b * d)) + (b * d) * (b * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b * d) (a * c)]; omega
  have e3 : (c * b - d * a) * (c * b - d * a) =
      (c * b) * (c * b) - 2 * ((c * b) * (d * a)) + (d * a) * (d * a) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (d * a) (c * b)]; omega
  have p1 : (a * c) * (a * c) = a * a * (c * c) := by
    calc (a * c) * (a * c) = a * (c * (a * c)) := Int.mul_assoc _ _ _
      _ = a * (a * (c * c)) := by rw [Int.mul_left_comm c a c]
      _ = a * a * (c * c) := (Int.mul_assoc _ _ _).symm
  have p2 : (b * d) * (b * d) = b * b * (d * d) := by
    calc (b * d) * (b * d) = b * (d * (b * d)) := Int.mul_assoc _ _ _
      _ = b * (b * (d * d)) := by rw [Int.mul_left_comm d b d]
      _ = b * b * (d * d) := (Int.mul_assoc _ _ _).symm
  have p3 : (c * b) * (c * b) = b * b * (c * c) := by
    calc (c * b) * (c * b) = (b * c) * (b * c) := by rw [Int.mul_comm c b]
      _ = b * (c * (b * c)) := Int.mul_assoc _ _ _
      _ = b * (b * (c * c)) := by rw [Int.mul_left_comm c b c]
      _ = b * b * (c * c) := (Int.mul_assoc _ _ _).symm
  have p4 : (d * a) * (d * a) = a * a * (d * d) := by
    calc (d * a) * (d * a) = (a * d) * (a * d) := by rw [Int.mul_comm d a]
      _ = a * (d * (a * d)) := Int.mul_assoc _ _ _
      _ = a * (a * (d * d)) := by rw [Int.mul_left_comm d a d]
      _ = a * a * (d * d) := (Int.mul_assoc _ _ _).symm
  have p5 : (a * c) * (b * d) = (c * b) * (d * a) := by
    calc (a * c) * (b * d) = (c * a) * (b * d) := by rw [Int.mul_comm a c]
      _ = c * (a * (b * d)) := Int.mul_assoc _ _ _
      _ = c * (b * (a * d)) := by rw [Int.mul_left_comm a b d]
      _ = (c * b) * (a * d) := (Int.mul_assoc _ _ _).symm
      _ = (c * b) * (d * a) := by rw [Int.mul_comm a d]
  omega

/--
  Quantified Geometric Sufficiency of the 3 Half-Period Shooting Equations:
  At t = tau, if:
    (1) q1 + q2 = (0, 0)   [equivalent to q3 = 0],
    (2) q1 != (0, 0)       [collision-free: q1x^2 + q1y^2 > 0],
    (3) L = q1 x v1 + q2 x v2 = 0  [conserved zero angular momentum],
    (4) (v1 - v2) . q1 = 0 [the 3rd shooting equation],
  then v1 = v2 and the full 8D state lies in Fix(R), proving exact periodicity T = 2*tau.
-/
theorem three_eq_shooting_implies_R_fixed (x : State8)
    (hqx : x.q1x + x.q2x = 0)
    (hqy : x.q1y + x.q2y = 0)
    (hnocoll : 0 < x.q1x * x.q1x + x.q1y * x.q1y)
    (hL : (x.q1x * x.v1y - x.q1y * x.v1x) + (x.q2x * x.v2y - x.q2y * x.v2x) = 0)
    (hdot : (x.v1x - x.v2x) * x.q1x + (x.v1y - x.v2y) * x.q1y = 0) :
    reversorR x = x := by
  cases x with | mk q1x q1y q2x q2y v1x v1y v2x v2y =>
  simp only at hqx hqy hnocoll hL hdot
  have eq_q2x : q2x = -q1x := by omega
  have eq_q2y : q2y = -q1y := by omega
  rw [eq_q2x, eq_q2y] at hL
  have hcross : q1x * (v1y - v2y) - q1y * (v1x - v2x) = 0 := by
    rw [Int.neg_mul, Int.neg_mul] at hL
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have hlagrange := lagrange_2d_int (v1x - v2x) (v1y - v2y) q1x q1y
  rw [hdot, hcross] at hlagrange
  simp only [Int.mul_zero, Int.add_zero] at hlagrange
  have hsq_nn : 0 ≤ (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y) := by
    have a := sq_nonneg_int (v1x - v2x)
    have b := sq_nonneg_int (v1y - v2y)
    omega
  have hsq_zero : (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y) = 0 := by
    by_cases hpos : 0 < (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y)
    · have := Int.mul_pos hpos hnocoll
      omega
    · omega
  have hdx0 : v1x - v2x = 0 := by
    have a := sq_nonneg_int (v1x - v2x)
    have b := sq_nonneg_int (v1y - v2y)
    have ha0 : (v1x - v2x) * (v1x - v2x) = 0 := by omega
    cases Int.mul_eq_zero.mp ha0 <;> assumption
  have hdy0 : v1y - v2y = 0 := by
    have a := sq_nonneg_int (v1x - v2x)
    have b := sq_nonneg_int (v1y - v2y)
    have hb0 : (v1y - v2y) * (v1y - v2y) = 0 := by omega
    cases Int.mul_eq_zero.mp hb0 <;> assumption
  have evx : v1x = v2x := by omega
  have evy : v1y = v2y := by omega
  unfold reversorR
  rw [eq_q2x, eq_q2y, evx, evy]
  simp only [Int.neg_neg]

/--
  Quantified Exact Cleared-Denominator Energy Law at Euler Start for arbitrary rational m3 = p / q:
  With m1 = m2 = 1, m3 = p/q, q1 = (-1, 0), q2 = (1, 0), q3 = (0, 0),
  v1 = v2 = (vx/s, vy/s), and v3 = (-2*q/(p*s))*(vx, vy) (so r12 = 2, r13 = r23 = 1):
    2*K = |v1|^2 + |v2|^2 + (p/q)*|v3|^2,   2*U = 1 + 4*(p/q) = (q + 4*p)/q.
  Multiplying 2*H = 2*K - 2*U by p^2 * q * s^2 gives the exact polynomial identity
  with algebraic cancellation of a common factor p:
    p^2*q*(vx^2+vy^2) + p^2*q*(vx^2+vy^2) + p*((-2*q*vx)^2 + (-2*q*vy)^2) - p^2*(q + 4*p)*s^2
      = p * (2*q*(p + 2*q)*(vx^2 + vy^2) - p*(q + 4*p)*s^2).
  Dividing both sides by 2 * p^2 * q * s^2 recovers H = (1 + 2/m3)*(vx^2+vy^2)/s^2 - (1/2 + 2*m3).
-/
theorem eulerStart_energy_rational_m3 (p q vx vy s : Int) :
    p * p * q * (vx * vx + vy * vy) +
    p * p * q * (vx * vx + vy * vy) +
    p * ((-2 * q * vx) * (-2 * q * vx) + (-2 * q * vy) * (-2 * q * vy)) -
    p * p * (q + 4 * p) * (s * s) =
    p * (2 * q * (p + 2 * q) * (vx * vx + vy * vy) - p * (q + 4 * p) * (s * s)) := by
  have hsqx : (-2 * q * vx) * (-2 * q * vx) = 4 * (q * q) * (vx * vx) := by
    have s1 : -2 * q * vx = -(2 * q * vx) := by rw [Int.neg_mul, Int.neg_mul]
    rw [s1, Int.neg_mul_neg]
    calc (2 * q * vx) * (2 * q * vx)
        = (2 * q) * (vx * (2 * q * vx)) := Int.mul_assoc _ _ _
      _ = (2 * q) * ((2 * q) * (vx * vx)) := by rw [Int.mul_left_comm vx (2 * q) vx]
      _ = ((2 * q) * (2 * q)) * (vx * vx) := (Int.mul_assoc _ _ _).symm
      _ = (2 * (q * (2 * q))) * (vx * vx) := by rw [Int.mul_assoc 2 q (2 * q)]
      _ = (2 * (2 * (q * q))) * (vx * vx) := by rw [Int.mul_left_comm q 2 q]
      _ = ((2 * 2) * (q * q)) * (vx * vx) := by rw [← Int.mul_assoc 2 2 (q * q)]
      _ = 4 * (q * q) * (vx * vx) := rfl
  have hsqy : (-2 * q * vy) * (-2 * q * vy) = 4 * (q * q) * (vy * vy) := by
    have s1 : -2 * q * vy = -(2 * q * vy) := by rw [Int.neg_mul, Int.neg_mul]
    rw [s1, Int.neg_mul_neg]
    calc (2 * q * vy) * (2 * q * vy)
        = (2 * q) * (vy * (2 * q * vy)) := Int.mul_assoc _ _ _
      _ = (2 * q) * ((2 * q) * (vy * vy)) := by rw [Int.mul_left_comm vy (2 * q) vy]
      _ = ((2 * q) * (2 * q)) * (vy * vy) := (Int.mul_assoc _ _ _).symm
      _ = (2 * (q * (2 * q))) * (vy * vy) := by rw [Int.mul_assoc 2 q (2 * q)]
      _ = (2 * (2 * (q * q))) * (vy * vy) := by rw [Int.mul_left_comm q 2 q]
      _ = ((2 * 2) * (q * q)) * (vy * vy) := by rw [← Int.mul_assoc 2 2 (q * q)]
      _ = 4 * (q * q) * (vy * vy) := rfl
  rw [hsqx, hsqy]
  have hkin3 : 4 * (q * q) * (vx * vx) + 4 * (q * q) * (vy * vy) =
      4 * (q * q) * (vx * vx + vy * vy) := (Int.mul_add (4 * (q * q)) (vx * vx) (vy * vy)).symm
  rw [hkin3]
  have hA : p * p * q * (vx * vx + vy * vy) + p * p * q * (vx * vx + vy * vy) =
      p * (2 * q * p * (vx * vx + vy * vy)) := by
    have e1 : p * p * q * (vx * vx + vy * vy) = p * (p * q * (vx * vx + vy * vy)) := by
      calc p * p * q * (vx * vx + vy * vy) = (p * p) * (q * (vx * vx + vy * vy)) := Int.mul_assoc _ _ _
        _ = p * (p * (q * (vx * vx + vy * vy))) := Int.mul_assoc _ _ _
        _ = p * (p * q * (vx * vx + vy * vy)) := by rw [Int.mul_assoc p q (vx * vx + vy * vy)]
    have e2 : p * q * (vx * vx + vy * vy) = q * p * (vx * vx + vy * vy) := by rw [Int.mul_comm p q]
    have e3 : 2 * q * p * (vx * vx + vy * vy) =
        q * p * (vx * vx + vy * vy) + q * p * (vx * vx + vy * vy) := by
      calc 2 * q * p * (vx * vx + vy * vy) = (2 * q) * (p * (vx * vx + vy * vy)) := Int.mul_assoc _ _ _
        _ = (q + q) * (p * (vx * vx + vy * vy)) := by
            have : (2 : Int) * q = q + q := by omega
            rw [this]
        _ = q * (p * (vx * vx + vy * vy)) + q * (p * (vx * vx + vy * vy)) := Int.add_mul q q _
        _ = q * p * (vx * vx + vy * vy) + q * p * (vx * vx + vy * vy) := by rw [Int.mul_assoc q p _]
    rw [e1, e2, ← Int.mul_add, ← e3]
  have hB : p * (4 * (q * q) * (vx * vx + vy * vy)) = p * (2 * q * (2 * q) * (vx * vx + vy * vy)) := by
    have e : 2 * q * (2 * q) = 4 * (q * q) := by
      calc 2 * q * (2 * q) = 2 * (q * (2 * q)) := Int.mul_assoc 2 q (2 * q)
        _ = 2 * (2 * (q * q)) := by rw [Int.mul_left_comm q 2 q]
        _ = (2 * 2) * (q * q) := (Int.mul_assoc 2 2 (q * q)).symm
        _ = 4 * (q * q) := rfl
    rw [e]
  have hAB : p * (2 * q * p * (vx * vx + vy * vy)) + p * (2 * q * (2 * q) * (vx * vx + vy * vy)) =
      p * (2 * q * (p + 2 * q) * (vx * vx + vy * vy)) := by
    rw [← Int.mul_add, ← Int.add_mul, ← Int.mul_add]
  have hU : p * p * (q + 4 * p) * (s * s) = p * (p * (q + 4 * p) * (s * s)) := by
    calc p * p * (q + 4 * p) * (s * s) = (p * p) * ((q + 4 * p) * (s * s)) := Int.mul_assoc _ _ _
      _ = p * (p * ((q + 4 * p) * (s * s))) := Int.mul_assoc _ _ _
      _ = p * (p * (q + 4 * p) * (s * s)) := by rw [Int.mul_assoc p (q + 4 * p) (s * s)]
  rw [hA, hB, hAB, hU, ← Int.mul_sub]

/--
  Exact m3 = 97/80 specialization of `eulerStart_energy_rational_m3`:
  Simplifies the full cleared-denominator three-body energy 2 * 97^2 * 80 * s^2 * H directly
  to 388 * (10280 * (vx^2 + vy^2) - 11349 * s^2), matching 3880 * s^2 * H = 10280*(vx^2+vy^2) - 11349*s^2.
-/
theorem energy_identity_m3_97_80 (vx vy s : Int) :
    (97 : Int) * 97 * 80 * (vx * vx + vy * vy) +
    (97 : Int) * 97 * 80 * (vx * vx + vy * vy) +
    (97 : Int) * ((-2 * 80 * vx) * (-2 * 80 * vx) + (-2 * 80 * vy) * (-2 * 80 * vy)) -
    (97 : Int) * 97 * (80 + 4 * 97) * (s * s) =
    388 * (10280 * (vx * vx + vy * vy) - 11349 * (s * s)) := by
  have h := eulerStart_energy_rational_m3 97 80 vx vy s
  rw [h]
  have c1 : (2 : Int) * 80 * (97 + 2 * 80) = 4 * 10280 := by decide
  have c2 : (97 : Int) * (80 + 4 * 97) = 4 * 11349 := by decide
  have c3 : (97 : Int) * 4 = 388 := by decide
  rw [c1, c2, Int.mul_assoc 4 10280 (vx * vx + vy * vy), Int.mul_assoc 4 11349 (s * s),
      ← Int.mul_sub, ← Int.mul_assoc, c3]

/--
  Exact equal-mass (m3 = 1) specialization of `eulerStart_energy_rational_m3`:
  Simplifies 2 * s^2 * H = |v1|^2 + |v2|^2 + |v3|^2 - (1 + 4)*s^2 directly to 6*(vx^2+vy^2) - 5*s^2.
-/
theorem energy_identity_equal_mass (vx vy s : Int) :
    (1 : Int) * 1 * 1 * (vx * vx + vy * vy) +
    (1 : Int) * 1 * 1 * (vx * vx + vy * vy) +
    (1 : Int) * ((-2 * 1 * vx) * (-2 * 1 * vx) + (-2 * 1 * vy) * (-2 * 1 * vy)) -
    (1 : Int) * 1 * (1 + 4 * 1) * (s * s) =
    6 * (vx * vx + vy * vy) - 5 * (s * s) := by
  have h := eulerStart_energy_rational_m3 1 1 vx vy s
  rw [h]
  have c1 : (2 : Int) * 1 * (1 + 2 * 1) = 6 := by decide
  have c2 : (1 : Int) * (1 + 4 * 1) = 5 := by decide
  rw [c1, c2, Int.one_mul]

-- ============================================================================
-- Section 5: Quantified Sylvester Kernel-Elimination Congruence Lemma (Morse)
-- ============================================================================

/--
  Quantified 2x2 Symmetric Kernel-Elimination Lemma (Sylvester Congruence):
  For any symmetric 2x2 matrix H = [[h00, h01], [h01, h11]] and any kernel vector v = (v0, v1)
  satisfying H * v = 0, forming the congruence matrix P = [[v0, 0], [v1, 1]] (invertible iff v0 != 0)
  yields P^T H P = [[0, 0], [0, h11]] identically.
  Hence by Sylvester's Law of Inertia, pinning coordinate 0 to 0 eliminates the exact 1D kernel
  (rotation in + sector, time translation in - sector) without altering the Morse index.
-/
theorem sylvester_kernel_pinning_2x2 (h00 h01 h11 v0 v1 : Int)
    (hk0 : h00 * v0 + h01 * v1 = 0)
    (hk1 : h01 * v0 + h11 * v1 = 0) :
    let H : Mat2 := ⟨h00, h01, h01, h11⟩
    let P : Mat2 := ⟨v0, 0, v1, 1⟩
    Mat2.mul (Mat2.mul P.transpose H) P = ⟨0, 0, 0, h11⟩ := by
  unfold Mat2.mul Mat2.transpose
  simp only [Int.mul_zero, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  have e00 : (v0 * h00 + v1 * h01) * v0 + (v0 * h01 + v1 * h11) * v1 = 0 := by
    have a : v0 * h00 + v1 * h01 = 0 := by rw [Int.mul_comm v0 h00, Int.mul_comm v1 h01]; exact hk0
    have b : v0 * h01 + v1 * h11 = 0 := by rw [Int.mul_comm v0 h01, Int.mul_comm v1 h11]; exact hk1
    rw [a, b, Int.zero_mul, Int.zero_mul, Int.add_zero]
  have e01 : v0 * h01 + v1 * h11 = 0 := by
    rw [Int.mul_comm v0 h01, Int.mul_comm v1 h11]; exact hk1
  have e10 : h01 * v0 + h11 * v1 = 0 := hk1
  rw [e00, e01, e10]

theorem iabs_mul (x y : Int) : iabs (x * y) = iabs x * iabs y := by
  unfold iabs
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · have hpos : 0 < x * y := by
        have := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < -y)
        rw [Int.neg_mul_neg] at this; exact this
      simp only [hx, hy, ↓reduceIte]
      have hnot : ¬(x * y < 0) := by omega
      simp only [hnot, ↓reduceIte, Int.neg_mul_neg]
    · if hy0 : y = 0 then
        subst hy0
        have h0 : ¬((0 : Int) < 0) := by omega
        simp only [Int.mul_zero, hx, h0, ↓reduceIte]
      else
        have hneg : x * y < 0 := by
          have := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < y)
          rw [Int.neg_mul] at this; omega
        simp only [hx, hy, hneg, ↓reduceIte, Int.neg_mul]
  · if hy : y < 0 then
      if hx0 : x = 0 then
        subst hx0
        have h0 : ¬((0 : Int) < 0) := by omega
        simp only [Int.zero_mul, hy, h0, ↓reduceIte]
      else
        have hneg : x * y < 0 := by
          have := Int.mul_pos (by omega : 0 < x) (by omega : 0 < -y)
          rw [Int.mul_neg] at this; omega
        simp only [hx, hy, hneg, ↓reduceIte, Int.mul_neg]
    else
      have hnn : 0 ≤ x * y := Int.mul_nonneg (by omega) (by omega)
      have hnot : ¬(x * y < 0) := by omega
      simp only [hx, hy, hnot, ↓reduceIte]

/--
  Quantified Strict Diagonal Dominance Implies Injectivity (2x2 over Int):
  If |b| < |a| and |c| < |d| and M * (x, y) = (0, 0), then x = 0 and y = 0.
-/
theorem strict_diag_dom_2x2_injective (a b c d x y : Int)
    (h1 : iabs b < iabs a) (h2 : iabs c < iabs d)
    (heq1 : a * x + b * y = 0) (heq2 : c * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  have hxnn := iabs_nonneg x
  have hynn := iabs_nonneg y
  have hbnn := iabs_nonneg b
  have hcnn := iabs_nonneg c
  have h_ax_by : iabs a * iabs x = iabs b * iabs y := by
    have hneg : a * x = -(b * y) := by omega
    have hi : iabs (a * x) = iabs (b * y) := by
      rw [hneg]; unfold iabs; split <;> split <;> omega
    rw [iabs_mul, iabs_mul] at hi
    exact hi
  have h_dy_cx : iabs d * iabs y = iabs c * iabs x := by
    have hneg : d * y = -(c * x) := by omega
    have hi : iabs (d * y) = iabs (c * x) := by
      rw [hneg]; unfold iabs; split <;> split <;> omega
    rw [iabs_mul, iabs_mul] at hi
    exact hi
  have hzero : iabs x = 0 ∧ iabs y = 0 := by
    if hxy : iabs y ≤ iabs x then
      if hxp : 0 < iabs x then
        have hlt : iabs b * iabs x < iabs a * iabs x := mul_lt_mul_of_pos_right_int h1 hxp
        have hle : iabs b * iabs y ≤ iabs b * iabs x := mul_le_mul_of_nonneg_left_int hxy hbnn
        omega
      else
        exact ⟨by omega, by omega⟩
    else
      have hyp : 0 < iabs y := by omega
      have hlt : iabs c * iabs y < iabs d * iabs y := mul_lt_mul_of_pos_right_int h2 hyp
      have hle : iabs c * iabs x ≤ iabs c * iabs y := mul_le_mul_of_nonneg_left_int (by omega) hcnn
      omega
  exact ⟨(iabs_zero_iff x).mp hzero.1, (iabs_zero_iff y).mp hzero.2⟩

/--
  Quantified Rump Homotopy Strict Diagonal Dominance Theorem (2x2):
  For any sign diagonal S = diag(s1, s2) with |s1| = |s2| = 1, scale D > 0,
  perturbation E with row-1 norm |e00| + |e01| < D and row-2 norm |e10| + |e11| < D,
  and any homotopy parameter t in [0, D]:
    M(t) = D^2 * S + t * E is strictly diagonally dominant along the entire path.
  Combined with `strict_diag_dom_2x2_injective`, M(t) is non-singular for all t in [0, D],
  certifying constant Sylvester inertia along the Rump homotopy.
-/
theorem rump_homotopy_strict_diag_dom_2x2 (s1 s2 D t e00 e01 e10 e11 : Int)
    (hs1 : iabs s1 = 1) (hs2 : iabs s2 = 1)
    (hD : 0 < D) (ht0 : 0 ≤ t) (htD : t ≤ D)
    (hr1 : iabs e00 + iabs e01 < D) (hr2 : iabs e10 + iabs e11 < D) :
    iabs (t * e01) < iabs (D * D * s1 + t * e00) ∧
    iabs (t * e10) < iabs (D * D * s2 + t * e11) := by
  have helper : ∀ s e_diag e_off : Int, iabs s = 1 → iabs e_diag + iabs e_off < D →
      iabs (t * e_off) < iabs (D * D * s + t * e_diag) := by
    intro s ed eo hs hr
    have hedn := iabs_nonneg ed
    have heon := iabs_nonneg eo
    have hDs : iabs (D * D * s) = D * D := by
      rw [iabs_mul, hs, Int.mul_one, iabs_mul]
      have hDa : iabs D = D := by unfold iabs; split <;> omega
      rw [hDa]
    have hrt : iabs (D * D * s) ≤ iabs (D * D * s + t * ed) + iabs (t * ed) := by
      have eq0 : D * D * s = (D * D * s + t * ed) + (-(t * ed)) := by omega
      have htr := iabs_triangle (D * D * s + t * ed) (-(t * ed))
      rw [← eq0] at htr
      have hneg : iabs (-(t * ed)) = iabs (t * ed) := by unfold iabs; split <;> split <;> omega
      omega
    have hta : iabs t = t := by unfold iabs; split <;> omega
    have hm1 : iabs (t * ed) = t * iabs ed := by rw [iabs_mul, hta]
    have hm2 : iabs (t * eo) = t * iabs eo := by rw [iabs_mul, hta]
    have hsum_t : t * (iabs ed + iabs eo) ≤ D * (iabs ed + iabs eo) := by
      have := Int.mul_nonneg (by omega : 0 ≤ D - t) (by omega : 0 ≤ iabs ed + iabs eo)
      rw [Int.sub_mul] at this; omega
    have hlt_D : D * (iabs ed + iabs eo) < D * D := by
      have := Int.mul_pos hD (by omega : 0 < D - (iabs ed + iabs eo))
      rw [Int.mul_sub] at this; omega
    have hdist : t * (iabs ed + iabs eo) = t * iabs ed + t * iabs eo := Int.mul_add t _ _
    omega
  exact ⟨helper s1 e00 e01 hs1 hr1, helper s2 e11 e10 hs2 (by omega)⟩

-- ============================================================================
-- Section 6: Conditional KAM Criterion Structure & Sign-Negativity Lemmas
-- ============================================================================

structure KAMHypotheses
    (fixedPoint analytic symplectic elliptic nonresonant normalForm twistNondegen : Prop) : Prop where
  fixed : fixedPoint
  regular : analytic
  canonicalMap : symplectic
  spectrum : elliptic
  divisors : nonresonant
  birkhoffNF : normalForm
  nondegenerate : twistNondegen

/-- Classical KAM theorem remains an explicit hypothesis, never postulated externally. -/
theorem conditional_kam_implication
    {fixedPoint analytic symplectic elliptic nonresonant normalForm twistNondegen tori : Prop}
    (kamTheorem :
      KAMHypotheses fixedPoint analytic symplectic elliptic nonresonant normalForm twistNondegen → tori)
    (h : KAMHypotheses fixedPoint analytic symplectic elliptic nonresonant normalForm twistNondegen) :
    tori :=
  kamTheorem h

/--
  Missing twist non-degeneracy (`twistNondegen = False` in slot 7) makes `KAMHypotheses`
  uninhabited, preventing application of the conditional KAM gate even when all six prior
  hypotheses hold.
-/
theorem twist_alone_insufficient
    (h : KAMHypotheses True True True True True True False) : False :=
  h.nondegenerate

/-- Exact verified rational interval check for a strictly negative rational interval. -/
theorem rational_strict_neg_interval (loNum loDen hiNum hiDen : Int)
    (hloD : 0 < loDen) (hhiD : 0 < hiDen)
    (hord : loNum * hiDen ≤ hiNum * loDen)
    (hneg : hiNum < 0) :
    loNum < 0 := by
  have h1 : hiNum * loDen < 0 := by
    have := Int.mul_pos (by omega : 0 < -hiNum) hloD
    rw [Int.neg_mul] at this
    omega
  have h2 : loNum * hiDen < 0 := by omega
  by_cases h : 0 ≤ loNum
  · have := Int.mul_nonneg h (by omega : 0 ≤ hiDen)
    omega
  · omega

-- ============================================================================
-- Section 7: Rational Sign-Negativity Checks & Deposit Count Ledger
-- ============================================================================

/--
  Sign-negativity and ordering check on the stated rational interval
  [-232948900231 / 1000000, -232948900228 / 1000000]
  (outward-rounded bounds enclosing the computed Cartesian Darboux value
  det(D)/(2*pi)^2 = -232948.9002299600 for unequal-mass (1, 1, 97/80) moth I
  and the archival Whittaker Arb interval [-232948.90023120, -232948.90022872]).
  Note: this Lean theorem checks only rational denominator positivity, endpoint
  ordering, and strict negativity of the stated interval; it does not certify
  the ODE or 3rd-order Birkhoff normal-form jet inside Lean.
-/
theorem moth_97_80_twist_outward_neg :
    (0 < (1000000 : Int)) ∧
    ((-232948900231 : Int) * 1000000 ≤ (-232948900228 : Int) * 1000000) ∧
    ((-232948900228 : Int) < 0) ∧
    ((-232948900231 : Int) < 0) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact rational_strict_neg_interval (-232948900231) 1000000 (-232948900228) 1000000
    (by decide) (by decide) (by decide) (by decide)

/--
  Sign-negativity and ordering check on the stated rational interval
  [-1230088849 / 1000000, -1230088338 / 1000000]
  (outward-rounded rational bounds of the archival CAPD enclosure
  [-1230.08884821, -1230.08833806] for equal-mass moth I, which also contains
  our computed Cartesian Darboux value det(D)/(2*pi)^2 = -1230.088593134349).
  Note: this Lean theorem checks only rational denominator positivity, endpoint
  ordering, and strict negativity of the stated interval; it does not certify
  the ODE or 3rd-order Birkhoff normal-form jet inside Lean.
-/
theorem moth_equal_mass_twist_outward_neg :
    (0 < (1000000 : Int)) ∧
    ((-1230088849 : Int) * 1000000 ≤ (-1230088338 : Int) * 1000000) ∧
    ((-1230088338 : Int) < 0) ∧
    ((-1230088849 : Int) < 0) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact rational_strict_neg_interval (-1230088849) 1000000 (-1230088338) 1000000
    (by decide) (by decide) (by decide) (by decide)

/--
  Verified arithmetic count ledger for the 35 orbit boxes in this deposit
  (matching `data/three_body_arb_certificates.json`):
    - 35 orbit boxes = 31 certified equal-mass + 1 uncertified butterfly-IV + 3 certified unequal-mass
    - 34 Krawczyk-certified boxes = 31 equal-mass + 3 unequal-mass
    - 34 exact broken-geodesic Morse indices = 15 baseline exact matches + 19 newly certified
    - 32 decided linear stabilities = 23 archival baseline agreements + 9 newly certified here (0 conflicts)
    - 34 certified boxes = 32 decided + 2 undetermined yin-yang-II at 384-bit
    - At least 29 pairwise-distinct equal-mass orbits = 31 certified boxes minus 2 overlapping Q pairs
    - At least 32 pairwise-distinct certified orbits = 29 equal-mass lower bound + 3 unequal-mass
    - 18 built-in planted negative controls = 12 Python/Arb controls + 6 Lean controls
-/
theorem certified_orbit_count_ledger :
    (31 + 1 + 3 = 35) ∧
    (31 + 3 = 34) ∧
    (15 + 19 = 34) ∧
    (23 + 9 = 32) ∧
    (32 + 2 = 34) ∧
    (31 - 2 = 29) ∧
    (29 + 3 = 32) ∧
    (12 + 6 = 18) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end ThreeBodyCertified
