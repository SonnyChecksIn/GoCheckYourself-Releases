/-
  Erdos36LowerAndWallsCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 formal core for gcy-p84-erdos36-lower-and-sdp-walls-v1:
    - Pillar 1 (Theorems 1-5): Continuum lower-bound shift-averaging, Z_2 x Z_2 symmetry,
      wrapped-boundary triangle & boundary-u RLT cuts, concave 2-endpoint covering, and
      gap-free symmetric tiling soundness.
    - Pillar 2 (Theorems 6-9): Purely-even zero-odd-moment & zero-antisym-overlap laws,
      arbitrary-dimension odd-functional partitioning origin-leaf impossibility theorem,
      state-dependent Rank-1 SOS & Self-Weighted Rayleigh + Cauchy-Schwarz variance lift,
      and exact Poincare cell-residual variance & AM-GM bounds.
    - Pillar 3 (Theorems 10-13): Shift-mollified Fourier Degree-4 uniform l^1 & box L^2
      bounds, cubic B-spline nonnegativity & tail guard, Diagonal (C1) rank-1 collapse,
      Full-Pair (C1)+(C2) Frequency-Escape Affine Cancellation Obstruction Theorem, and the
      quantitative smoothing + a-priori truncation error bound comparison for M <= 32.
    - Pillar 4 (Theorems 14-18): Discontinuous piecewise-linear DG-1 (L, R) <-> (a, s) diamond equivalence,
      exact integer cubic continuity, constructive cubic Bernstein & de Casteljau bisection
      soundness over Int, plus Part B zero-axiom (`axioms = []`) exact rational/integer
      orderings over frozen values extracted from `data/*.json`.

  Formal-to-Informal Scope Notice:
    Part A proves all algebraic, polynomial, inequality, and combinatorial laws constructively
    over `Int` with zero Mathlib imports (`0 Classical.choice`, `0 sorry`, `0 native_decide`).
    Part B proves exact integer/rational orderings, tight-rounding checks, and gap-free cover
    arithmetic over frozen constants matching `data/*.json`. Full matrix Cholesky-Gershgorin
    positive-definiteness on the 17-leaf lower-bound certificate, full 91/86/85-atom mixture
    autocorrelation and Legendre moment verification, full 91-atom Fourier Gram / Parseval replay,
    and full 6-prime NTT + CRT + cubic Bernstein interval sweeps on the upper witnesses are
    replayed independently from raw payloads by the pure-Python 3 stdlib verifier
    `scripts/verify_bundle.py`.

  Kernel-replayed at `trustLevel := 0` via `lean/CheckReplay.lean` and `-DwarningAsError=true`.
  Author: Sonny
-/

namespace Erdos36LowerAndWallsCertified

/-! ### Shared Constructive Summation & Integer Arithmetic Primitives (Zero `Classical.choice`) -/

def sumRange (k : Nat) (g : Nat → Int) : Int :=
  match k with
  | 0 => 0
  | m + 1 => sumRange m g + g m

private theorem sumRange_congr {k : Nat} {g1 g2 : Nat → Int}
    (h : ∀ i, i < k → g1 i = g2 i) : sumRange k g1 = sumRange k g2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumRange_const (k : Nat) (c : Int) :
    sumRange k (fun _ => c) = (k : Int) * c := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih]
    have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

private theorem sumRange_neg (k : Nat) (g : Nat → Int) :
    sumRange k (fun i => -g i) = -sumRange k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_add (k : Nat) (g1 g2 : Nat → Int) :
    sumRange k (fun i => g1 i + g2 i) = sumRange k g1 + sumRange k g2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_sub (k : Nat) (g1 g2 : Nat → Int) :
    sumRange k (fun i => g1 i - g2 i) = sumRange k g1 - sumRange k g2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul_left (k : Nat) (c : Int) (g : Nat → Int) :
    sumRange k (fun i => c * g i) = c * sumRange k g := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.mul_add]

private theorem sumRange_mul_right (k : Nat) (g : Nat → Int) (c : Int) :
    sumRange k (fun i => g i * c) = sumRange k g * c := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.add_mul]

private theorem sumRange_le {k : Nat} {g1 g2 : Nat → Int}
    (h : ∀ i, i < k → g1 i ≤ g2 i) : sumRange k g1 ≤ sumRange k g2 := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

private theorem sumRange_nonneg {k : Nat} {g : Nat → Int}
    (h : ∀ i, i < k → 0 ≤ g i) : 0 ≤ sumRange k g := by
  have hz : sumRange k (fun _ => (0 : Int)) = 0 := by
    rw [sumRange_const, Int.mul_zero]
  rw [← hz]
  exact sumRange_le h

private theorem sumRange_swap (K L : Nat) (f : Nat → Nat → Int) :
    sumRange K (fun a => sumRange L (fun k => f a k)) =
    sumRange L (fun k => sumRange K (fun a => f a k)) := by
  induction K with
  | zero =>
    simp only [sumRange]
    have hz : sumRange L (fun _ => (0 : Int)) = 0 := by
      rw [sumRange_const, Int.mul_zero]
    exact hz.symm
  | succ m ih =>
    simp only [sumRange, ih]
    exact (sumRange_add L (fun k => sumRange m (fun a => f a k)) (fun k => f m k)).symm

private theorem sumRange_shift (a b : Nat) (g : Nat → Int) :
    sumRange (a + b) g = sumRange a g + sumRange b (fun j => g (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ m ih =>
    have heq : a + (m + 1) = (a + m) + 1 := by omega
    rw [heq]
    simp only [sumRange, ih]
    omega

private theorem sumRange_reverse (N : Nat) (g : Nat → Int) :
    sumRange N (fun i => g (N - 1 - i)) = sumRange N g := by
  induction N generalizing g with
  | zero => rfl
  | succ m ih =>
    have hsplit : sumRange (m + 1) (fun i => g (m - i)) =
        sumRange 1 (fun i => g (m - i)) + sumRange m (fun j => g (m - (1 + j))) := by
      have h1m : m + 1 = 1 + m := by omega
      rw [h1m]
      exact sumRange_shift 1 m (fun i => g (m - i))
    have hcongr1 : sumRange (m + 1) (fun i => g (m + 1 - 1 - i)) =
        sumRange (m + 1) (fun i => g (m - i)) :=
      sumRange_congr (fun i _ => by congr 1)
    rw [hcongr1, hsplit]
    have hfirst : sumRange 1 (fun i => g (m - i)) = g m := by simp [sumRange]
    have hrest : sumRange m (fun j => g (m - (1 + j))) = sumRange m (fun j => g (m - 1 - j)) :=
      sumRange_congr (fun j _ => by congr 1; omega)
    rw [hfirst, hrest, ih g]
    simp only [sumRange]
    omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have hnp : 0 ≤ -Int.negSucc n := by omega
    have hmul : 0 ≤ (-Int.negSucc n) * (-Int.negSucc n) := Int.mul_nonneg hnp hnp
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem int_le_of_mul_le_mul_pos {P a b : Int} (hP : 0 < P) (h : P * a ≤ P * b) : a ≤ b := by
  have hdiff : 0 ≤ P * (b - a) := by
    rw [Int.mul_sub]
    omega
  have hge : 0 ≤ b - a := by
    if hlt : b - a < 0 then
      have hneg : P * (b - a) < 0 := Int.mul_neg_of_pos_of_neg hP hlt
      omega
    else
      omega
  omega

private theorem int_mul_le_mul_left_nonneg {c a b : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h0 : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at h0
  omega

private theorem int_sq_le_sq_of_nonneg {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hba : b < a := by omega
    have h1 : 0 < a - b := by omega
    have h2 : 0 < a + b := by omega
    have hmul : 0 < (a - b) * (a + b) := Int.mul_pos h1 h2
    have hid : (a - b) * (a + b) = a * a - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have hcomm : b * a = a * b := Int.mul_comm b a
      omega
    rw [hid] at hmul
    omega

private theorem int_4uv_le_sq_sum (u v : Int) :
    4 * (u * v) ≤ (u + v) * (u + v) := by
  have h : 0 ≤ (u - v) * (u - v) := int_sq_nonneg (u - v)
  have hid : (u + v) * (u + v) - 4 * (u * v) = (u - v) * (u - v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : v * u = u * v := Int.mul_comm v u
    omega
  omega

private theorem int_mul_assoc_4 (a b c d : Int) :
    (a * b) * (c * d) = (a * d) * (c * b) := by
  have h1 : (a * b) * (c * d) = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
  have h2 : b * (c * d) = (b * c) * d := (Int.mul_assoc b c d).symm
  have h3 : (b * c) * d = (c * b) * d := by rw [Int.mul_comm b c]
  have h4 : a * ((c * b) * d) = a * (d * (c * b)) := by rw [Int.mul_comm (c * b) d]
  have h5 : a * (d * (c * b)) = (a * d) * (c * b) := (Int.mul_assoc a d (c * b)).symm
  rw [h1, h2, h3, h4, h5]

private theorem sq_add_int (u v : Int) :
    (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega

private theorem cube_add_int (u v : Int) :
    (u + v) * (u + v) * (u + v) =
    u * u * u + 3 * (u * u * v) + 3 * (u * v * v) + v * v * v := by
  rw [sq_add_int u v, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  have c1 : 2 * (u * v) * u = 2 * (u * u * v) := by
    rw [Int.mul_assoc 2 (u * v) u, Int.mul_comm (u * v) u, ← Int.mul_assoc u u v]
  have c2 : 2 * (u * v) * v = 2 * (u * v * v) := by
    rw [Int.mul_assoc 2 (u * v) v, Int.mul_assoc u v v]
  have c3 : v * v * u = u * v * v := by
    rw [Int.mul_comm (v * v) u, ← Int.mul_assoc u v v]
  rw [c1, c2, c3]
  omega

/-! ### Pillar 1: Continuum Lower-Bound Algebra & 17-Leaf Cover Soundness (Part A) -/

/-- Theorem 1 (Deterministic-q Shift-Averaging & Nonnegative-Weight Epigraph):
    Any shift-independent functional `q` pulls identically outside finite shift-averaging sums
    linearly and quadratically with zero variance gap, and nonnegative shift weights `p u >= 0`
    preserve upper bounds `g u <= Om`. -/
theorem theorem1_deterministic_q_pulls_outside_shift_avg
    (U : Nat) (q Om : Int) (p g : Nat → Int)
    (hp : ∀ u, u < U → 0 ≤ p u)
    (hg : ∀ u, u < U → g u ≤ Om) :
    sumRange U (fun u => q * g u) = q * sumRange U g ∧
    sumRange U (fun u => (q * q) * g u) = (q * q) * sumRange U g ∧
    sumRange U (fun u => p u * g u) ≤ Om * sumRange U p := by
  refine ⟨sumRange_mul_left U q g, sumRange_mul_left U (q * q) g, ?_⟩
  have h1 : sumRange U (fun u => p u * g u) ≤ sumRange U (fun u => p u * Om) :=
    sumRange_le (fun u hu => Int.mul_le_mul_of_nonneg_left (hg u hu) (hp u hu))
  rw [sumRange_mul_right, Int.mul_comm] at h1
  exact h1

/-- Theorem 2 (Exact Z_2 x Z_2 Symmetry: Complement `f -> 1-f` and Reflection `x -> -x`):
    Establishes WLOG reduction to `h_1 >= 0` and `h_2 >= 0` on the discrete grid. -/
theorem theorem2_z2_x_z2_symmetry_h1_h2_wlog
    (N k : Nat) (hk : k ≤ N) (D : Int) (f wOdd wEven : Nat → Int)
    (hodd : ∀ j, j < N → wOdd (N - 1 - j) = -wOdd j)
    (heven : ∀ j, j < N → wEven (N - 1 - j) = wEven j) :
    let g := fun j => D - f j
    let r := fun j => f (N - 1 - j)
    let zf := fun j => 2 * f j - D
    let zg := fun j => 2 * g j - D
    let zr := fun j => 2 * r j - D
    sumRange (N - k) (fun j => g j * (D - g (j + k))) =
      sumRange (N - k) (fun j => f (j + k) * (D - f j)) ∧
    sumRange (N - k) (fun j => r j * (D - r (j + k))) =
      sumRange (N - k) (fun j => f (j + k) * (D - f j)) ∧
    sumRange N (fun j => wOdd j * zg j) = -sumRange N (fun j => wOdd j * zf j) ∧
    sumRange N (fun j => wOdd j * zr j) = -sumRange N (fun j => wOdd j * zf j) ∧
    sumRange N (fun j => wEven j * zr j) = sumRange N (fun j => wEven j * zf j) := by
  dsimp only
  have hcomp : sumRange (N - k) (fun j => (D - f j) * (D - (D - f (j + k)))) =
      sumRange (N - k) (fun j => f (j + k) * (D - f j)) := by
    apply sumRange_congr
    intro j _
    have hs : D - (D - f (j + k)) = f (j + k) := by omega
    rw [hs, Int.mul_comm]
  have hrefl : sumRange (N - k) (fun j => f (N - 1 - j) * (D - f (N - 1 - (j + k)))) =
      sumRange (N - k) (fun j => f (j + k) * (D - f j)) := by
    rw [← sumRange_reverse (N - k) (fun j => f (j + k) * (D - f j))]
    apply sumRange_congr
    intro j _
    have hidx1 : N - k - 1 - j + k = N - 1 - j := by omega
    have hidx2 : N - k - 1 - j = N - 1 - (j + k) := by omega
    rw [hidx1, hidx2]
  have hzg : sumRange N (fun j => wOdd j * (2 * (D - f j) - D)) =
      -sumRange N (fun j => wOdd j * (2 * f j - D)) := by
    rw [← sumRange_neg]
    apply sumRange_congr
    intro j _
    have hz : 2 * (D - f j) - D = -(2 * f j - D) := by omega
    rw [hz, Int.mul_neg]
  have hzr_odd : sumRange N (fun j => wOdd j * (2 * f (N - 1 - j) - D)) =
      -sumRange N (fun j => wOdd j * (2 * f j - D)) := by
    rw [← sumRange_reverse N (fun j => wOdd j * (2 * f (N - 1 - j) - D)), ← sumRange_neg]
    apply sumRange_congr
    intro j hj
    have hinv : N - 1 - (N - 1 - j) = j := by omega
    rw [hodd j hj, hinv, Int.neg_mul]
  have hzr_even : sumRange N (fun j => wEven j * (2 * f (N - 1 - j) - D)) =
      sumRange N (fun j => wEven j * (2 * f j - D)) := by
    rw [← sumRange_reverse N (fun j => wEven j * (2 * f (N - 1 - j) - D))]
    apply sumRange_congr
    intro j hj
    have hinv : N - 1 - (N - 1 - j) = j := by omega
    rw [heven j hj, hinv]
  exact ⟨hcomp, hrefl, hzg, hzr_odd, hzr_even⟩

private theorem triangle_unit_cube_aux (D u1 u2 u3 : Int)
    (h1l : -D ≤ u1) (h1u : u1 ≤ D)
    (h2l : -D ≤ u2) (h2u : u2 ≤ D)
    (h3l : -D ≤ u3) (h3u : u3 ≤ D) :
    0 ≤ D * D + u1 * u2 + u1 * u3 + u2 * u3 := by
  have hp1 : 0 ≤ (D + u1) * (D + u2) * (D + u3) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hp2 : 0 ≤ (D - u1) * (D - u2) * (D - u3) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hsum : (D + u1) * (D + u2) * (D + u3) + (D - u1) * (D - u2) * (D - u3) =
      2 * D * (D * D + u1 * u2 + u1 * u3 + u2 * u3) := by
    have e1 : (D + u1) * (D + u2) * (D + u3) =
        D * D * D + D * D * u3 + D * u2 * D + D * u2 * u3 +
        u1 * D * D + u1 * D * u3 + u1 * u2 * D + u1 * u2 * u3 := by
      have p1 : (D + u1) * (D + u2) = D * D + D * u2 + u1 * D + u1 * u2 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      rw [p1, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      omega
    have e2 : (D - u1) * (D - u2) * (D - u3) =
        D * D * D - D * D * u3 - D * u2 * D + D * u2 * u3 -
        u1 * D * D + u1 * D * u3 + u1 * u2 * D - u1 * u2 * u3 := by
      have p2 : (D - u1) * (D - u2) = D * D - D * u2 - u1 * D + u1 * u2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      rw [p2, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]
      omega
    have c1 : D * u2 * u3 = D * (u2 * u3) := Int.mul_assoc D u2 u3
    have c2 : u1 * D * u3 = D * (u1 * u3) := by
      rw [Int.mul_comm u1 D, Int.mul_assoc D u1 u3]
    have c3 : u1 * u2 * D = D * (u1 * u2) := Int.mul_comm (u1 * u2) D
    have c4 : D * D * D = D * (D * D) := Int.mul_assoc D D D
    have rhs_exp : 2 * D * (D * D + u1 * u2 + u1 * u3 + u2 * u3) =
        2 * (D * (D * D)) + 2 * (D * (u1 * u2)) + 2 * (D * (u1 * u3)) + 2 * (D * (u2 * u3)) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_assoc 2 D (D * D), Int.mul_assoc 2 D (u1 * u2),
          Int.mul_assoc 2 D (u1 * u3), Int.mul_assoc 2 D (u2 * u3)]
    rw [e1, e2, c1, c2, c3, c4, rhs_exp]
    omega
  if hD0 : D = 0 then
    subst hD0
    have hu1 : u1 = 0 := by omega
    have hu2 : u2 = 0 := by omega
    have hu3 : u3 = 0 := by omega
    subst hu1; subst hu2; subst hu3
    decide
  else
    have h2D : 0 < 2 * D := by omega
    have hnn : 0 ≤ 2 * D * (D * D + u1 * u2 + u1 * u3 + u2 * u3) := by omega
    have h0 : 2 * D * 0 ≤ 2 * D * (D * D + u1 * u2 + u1 * u3 + u2 * u3) := by
      rw [Int.mul_zero]; exact hnn
    exact int_le_of_mul_le_mul_pos h2D h0

private theorem interior_triangle_aux (D x y w s1 s2 s3 : Int)
    (hxl : -D ≤ x) (hxu : x ≤ D) (hyl : -D ≤ y) (hyu : y ≤ D) (hwl : -D ≤ w) (hwu : w ≤ D)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hprod : s1 * s2 * s3 = 1) :
    0 ≤ D * D + s1 * x * y + s2 * x * w + s3 * y * w := by
  have hs3_eq : s3 = s1 * s2 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> omega
  subst hs3_eq
  have hy' : -D ≤ s1 * y ∧ s1 * y ≤ D := by
    rcases hs1 with rfl | rfl
    · rw [Int.one_mul]; exact ⟨hyl, hyu⟩
    · rw [Int.neg_mul, Int.one_mul]; constructor <;> omega
  have hw' : -D ≤ s2 * w ∧ s2 * w ≤ D := by
    rcases hs2 with rfl | rfl
    · rw [Int.one_mul]; exact ⟨hwl, hwu⟩
    · rw [Int.neg_mul, Int.one_mul]; constructor <;> omega
  have hmain := triangle_unit_cube_aux D x (s1 * y) (s2 * w) hxl hxu hy'.1 hy'.2 hw'.1 hw'.2
  have eq1 : x * (s1 * y) = s1 * x * y := by rw [← Int.mul_assoc, Int.mul_comm x s1]
  have eq2 : x * (s2 * w) = s2 * x * w := by rw [← Int.mul_assoc, Int.mul_comm x s2]
  have eq3 : (s1 * y) * (s2 * w) = s1 * s2 * y * w := by
    rw [Int.mul_assoc s1 y (s2 * w), ← Int.mul_assoc y s2 w, Int.mul_comm y s2,
        Int.mul_assoc s2 y w, ← Int.mul_assoc s1 s2 (y * w), ← Int.mul_assoc]
  rw [eq1, eq2, eq3] at hmain
  exact hmain

private theorem rlt_box_pair_aux (a b x y s : Int)
    (hxl : -a ≤ x) (hxu : x ≤ a) (hyl : -b ≤ y) (hyu : y ≤ b)
    (hs : s = 1 ∨ s = -1) :
    0 ≤ a * b + s * x * y := by
  rcases hs with rfl | rfl
  · have hp1 : 0 ≤ (a + x) * (b + y) := Int.mul_nonneg (by omega) (by omega)
    have hp2 : 0 ≤ (a - x) * (b - y) := Int.mul_nonneg (by omega) (by omega)
    have hexp : (a + x) * (b + y) + (a - x) * (b - y) = 2 * (a * b + 1 * x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]; omega
    omega
  · have hp1 : 0 ≤ (a + x) * (b - y) := Int.mul_nonneg (by omega) (by omega)
    have hp2 : 0 ≤ (a - x) * (b + y) := Int.mul_nonneg (by omega) (by omega)
    have hexp : (a + x) * (b - y) + (a - x) * (b + y) = 2 * (a * b + (-1) * x * y) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add,
          Int.neg_mul, Int.one_mul, Int.neg_mul]; omega
    omega

/-- Theorem 3 (Interior & Wrapped-Boundary `(z_0 +- z_n)` Cut-Polytope Triangles & Boundary-u RLT):
    Establishes pointwise validity of all three Leaf-0 valid-inequality families on $[-1, 1]^n$
    with random offset $u \in [0, 1]$. -/
theorem theorem3_wrapped_boundary_triangle_and_bnd_rlt
    (D u z0 zn zi zj zk sig s1 s2 s3 : Int)
    (_hu0 : 0 ≤ u) (_huD : u ≤ D)
    (hz0l : -u ≤ z0) (hz0u : z0 ≤ u)
    (hznl : -(D - u) ≤ zn) (hznu : zn ≤ D - u)
    (hzil : -D ≤ zi) (hziu : zi ≤ D)
    (hzjl : -D ≤ zj) (hzju : zj ≤ D)
    (hzkl : -D ≤ zk) (hzku : zk ≤ D)
    (hsig : sig = 1 ∨ sig = -1)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hprod : s1 * s2 * s3 = 1) :
    (0 ≤ D * D + s1 * zi * zj + s2 * zi * zk + s3 * zj * zk) ∧
    (0 ≤ D * D + s1 * (z0 + sig * zn) * zi + s2 * (z0 + sig * zn) * zj + s3 * zi * zj) ∧
    (0 ≤ u * D + s1 * z0 * zi) ∧
    (0 ≤ u * (D - u) + s1 * z0 * zn) := by
  have hwrap : -D ≤ z0 + sig * zn ∧ z0 + sig * zn ≤ D := by
    rcases hsig with rfl | rfl <;> constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact interior_triangle_aux D zi zj zk s1 s2 s3 hzil hziu hzjl hzju hzkl hzku hs1 hs2 hs3 hprod
  · exact interior_triangle_aux D (z0 + sig * zn) zi zj s1 s2 s3 hwrap.1 hwrap.2 hzil hziu hzjl hzju hs1 hs2 hs3 hprod
  · exact rlt_box_pair_aux u D z0 zi s1 hz0l hz0u hzil hziu hs1
  · exact rlt_box_pair_aux u (D - u) z0 zn s1 hz0l hz0u hznl hznu hs1

/-- Theorem 4 (Concave Quadratic Two-Endpoint Minimum Principle):
    If `alpha >= 0` and `L` bounds `B - alpha * h^2 + beta * h` at both endpoints `hLo <= hHi`,
    it bounds every interior point `h in [hLo, hHi]`. -/
theorem theorem4_concave_quadratic_two_endpoint_min
    (B alpha beta hLo hHi h L : Int)
    (hAlpha : 0 ≤ alpha) (h1 : hLo ≤ h) (h2 : h ≤ hHi)
    (hLlo : L ≤ B - alpha * (hLo * hLo) + beta * hLo)
    (hLhi : L ≤ B - alpha * (hHi * hHi) + beta * hHi) :
    L ≤ B - alpha * (h * h) + beta * h := by
  if heq : hLo = hHi then
    have hh : h = hLo := by omega
    subst hh; exact hLlo
  else
    have hw1 : 0 ≤ hHi - h := by omega
    have hw2 : 0 ≤ h - hLo := by omega
    have hD : 0 < hHi - hLo := by omega
    have hcomb : (hHi - hLo) * L ≤
        (hHi - h) * (B - alpha * (hLo * hLo) + beta * hLo) +
        (h - hLo) * (B - alpha * (hHi * hHi) + beta * hHi) := by
      have c1 := int_mul_le_mul_left_nonneg hw1 hLlo
      have c2 := int_mul_le_mul_left_nonneg hw2 hLhi
      have c3 : (hHi - h) * L + (h - hLo) * L = (hHi - hLo) * L := by
        rw [← Int.add_mul]; congr 1; omega
      omega
    have hsec : 0 ≤ alpha * ((hHi - h) * (h - hLo) * (hHi - hLo)) :=
      Int.mul_nonneg hAlpha (Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (by omega))
    have hident :
        (hHi - hLo) * (B - alpha * (h * h) + beta * h) -
        ((hHi - h) * (B - alpha * (hLo * hLo) + beta * hLo) +
         (h - hLo) * (B - alpha * (hHi * hHi) + beta * hHi)) =
        alpha * ((hHi - h) * (h - hLo) * (hHi - hLo)) := by
      have hB : (hHi - hLo) * B = (hHi - h) * B + (h - hLo) * B := by
        rw [← Int.add_mul]; congr 1; omega
      have hbt : (hHi - hLo) * (beta * h) = (hHi - h) * (beta * hLo) + (h - hLo) * (beta * hHi) := by
        have e1 : (hHi - hLo) * (beta * h) = beta * ((hHi - hLo) * h) := by
          rw [← Int.mul_assoc, Int.mul_comm (hHi - hLo) beta, Int.mul_assoc]
        have e2 : (hHi - h) * (beta * hLo) = beta * ((hHi - h) * hLo) := by
          rw [← Int.mul_assoc, Int.mul_comm (hHi - h) beta, Int.mul_assoc]
        have e3 : (h - hLo) * (beta * hHi) = beta * ((h - hLo) * hHi) := by
          rw [← Int.mul_assoc, Int.mul_comm (h - hLo) beta, Int.mul_assoc]
        rw [e1, e2, e3, ← Int.mul_add]
        congr 1
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_comm hHi hLo, Int.mul_comm h hHi, Int.mul_comm h hLo]
        omega
      have halp :
          (hHi - h) * (hLo * hLo) + (h - hLo) * (hHi * hHi) - (hHi - hLo) * (h * h) =
          (hHi - h) * (h - hLo) * (hHi - hLo) := by
        have l1 : (hHi - h) * (hLo * hLo) = hHi * (hLo * hLo) - h * (hLo * hLo) := Int.sub_mul _ _ _
        have l2 : (h - hLo) * (hHi * hHi) = h * (hHi * hHi) - hLo * (hHi * hHi) := Int.sub_mul _ _ _
        have l3 : (hHi - hLo) * (h * h) = hHi * (h * h) - hLo * (h * h) := Int.sub_mul _ _ _
        have r0 : (hHi - h) * (h - hLo) = hHi * h - hHi * hLo - h * h + h * hLo := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        have r1 : (hHi - h) * (h - hLo) * (hHi - hLo) =
            (hHi * h - hHi * hLo - h * h + h * hLo) * (hHi - hLo) := by rw [r0]
        have r2 : (hHi * h - hHi * hLo - h * h + h * hLo) * (hHi - hLo) =
            hHi * h * hHi - hHi * h * hLo - hHi * hLo * hHi + hHi * hLo * hLo -
            h * h * hHi + h * h * hLo + h * hLo * hHi - h * hLo * hLo := by
          rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
          omega
        have m1 : hHi * h * hHi = h * (hHi * hHi) := by rw [Int.mul_comm hHi h, Int.mul_assoc]
        have m2 : hHi * h * hLo = h * hLo * hHi := by
          rw [Int.mul_comm hHi h, Int.mul_assoc, Int.mul_comm hHi hLo, ← Int.mul_assoc]
        have m3 : hHi * hLo * hHi = hLo * (hHi * hHi) := by rw [Int.mul_comm hHi hLo, Int.mul_assoc]
        have m4 : hHi * hLo * hLo = hHi * (hLo * hLo) := Int.mul_assoc _ _ _
        have m5 : h * h * hHi = hHi * (h * h) := Int.mul_comm _ _
        have m6 : h * h * hLo = hLo * (h * h) := Int.mul_comm _ _
        have m7 : h * hLo * hLo = h * (hLo * hLo) := Int.mul_assoc _ _ _
        rw [l1, l2, l3, r1, r2, m1, m2, m3, m4, m5, m6, m7]
        omega
      have q1 : (hHi - hLo) * (B - alpha * (h * h) + beta * h) =
          (hHi - hLo) * B - alpha * ((hHi - hLo) * (h * h)) + (hHi - hLo) * (beta * h) := by
        rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (hHi - hLo) alpha, Int.mul_assoc]
      have q2 : (hHi - h) * (B - alpha * (hLo * hLo) + beta * hLo) =
          (hHi - h) * B - alpha * ((hHi - h) * (hLo * hLo)) + (hHi - h) * (beta * hLo) := by
        rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (hHi - h) alpha, Int.mul_assoc]
      have q3 : (h - hLo) * (B - alpha * (hHi * hHi) + beta * hHi) =
          (h - hLo) * B - alpha * ((h - hLo) * (hHi * hHi)) + (h - hLo) * (beta * hHi) := by
        rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (h - hLo) alpha, Int.mul_assoc]
      rw [q1, q2, q3, hB, hbt, ← halp, Int.mul_sub, Int.mul_add]
      omega
    have hfin : (hHi - hLo) * L ≤ (hHi - hLo) * (B - alpha * (h * h) + beta * h) := by omega
    exact int_le_of_mul_le_mul_pos hD hfin

/-- Non-empty gap-free tiling predicate over integer intervals `[cur, hi]`. -/
def isGapFreeCover (cur hi : Int) : List (Int × Int) → Bool
  | [] => false
  | [(a, b)] => decide (a = cur) && decide (a ≤ b) && decide (b = hi)
  | (a, b) :: rest => decide (a = cur) && decide (a ≤ b) && isGapFreeCover b hi rest

/-- Theorem 5 (Gap-Free Symmetric Tiling Cover Soundness):
    Any gap-free partition of `[0, D]` covers every symmetric point `h in [-D, D]` via `|h|`. -/
theorem theorem5_gap_free_tiling_and_symmetric_cover
    (D : Int) (segs : List (Int × Int))
    (hcover : isGapFreeCover 0 D segs = true)
    (h : Int) (hl : -D ≤ h) (hu : h ≤ D) :
    ∃ seg ∈ segs, seg.1 ≤ Int.natAbs h ∧ (Int.natAbs h : Int) ≤ seg.2 := by
  have helper : ∀ (cur : Int) (ls : List (Int × Int)),
      isGapFreeCover cur D ls = true →
      ∀ x : Int, cur ≤ x → x ≤ D → ∃ seg ∈ ls, seg.1 ≤ x ∧ x ≤ seg.2 := by
    intro cur ls
    induction ls generalizing cur with
    | nil => intro hc; simp [isGapFreeCover] at hc
    | cons seg rest ih =>
      rcases seg with ⟨a, b⟩
      cases rest with
      | nil =>
        intro hc x hx1 hx2
        simp only [isGapFreeCover, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨ha, _⟩, hb⟩
        exact ⟨(a, b), List.mem_cons_self, by omega, by omega⟩
      | cons seg2 rest2 =>
        intro hc x hx1 hx2
        simp only [isGapFreeCover, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨ha, _⟩, hrest⟩
        if hle : x ≤ b then
          exact ⟨(a, b), List.mem_cons_self, by omega, hle⟩
        else
          have ⟨s, hs, h1, h2⟩ := ih b hrest x (by omega) hx2
          exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2⟩
  have habs0 : (0 : Int) ≤ (Int.natAbs h : Int) := Int.natCast_nonneg _
  have habsD : (Int.natAbs h : Int) ≤ D := by omega
  exact helper 0 segs hcover (Int.natAbs h) habs0 habsD

/-! ### Pillar 2: Purely-Even Ceiling, Odd-Partition Impossibility & Self-Rayleigh (Part A) -/

/-- Theorem 6 (Purely-Even Zero-Odd-Moment & Zero-Antisymmetric-Overlap Identities):
    Every purely-even vector `z(N - 1 - i) = z(i)` annihilates ALL odd kernels `w(N - 1 - i) = -w(i)`
    and has exact forward/backward overlap symmetry `M_f(+k) = M_f(-k)` identically at all lags. -/
theorem theorem6_even_function_zero_odd_and_antisym
    (N k : Nat) (D : Int) (z w f : Nat → Int)
    (_hk : k ≤ N)
    (hz_even : ∀ i, i < N → z (N - 1 - i) = z i)
    (hw_odd : ∀ i, i < N → w (N - 1 - i) = -w i)
    (hf_even : ∀ i, i < N → f (N - 1 - i) = f i) :
    sumRange N (fun i => w i * z i) = 0 ∧
    sumRange (N - k) (fun i => f i * (D - f (i + k))) =
      sumRange (N - k) (fun i => f (i + k) * (D - f i)) := by
  constructor
  · have hrev := sumRange_reverse N (fun i => w i * z i)
    have hneg : sumRange N (fun i => w (N - 1 - i) * z (N - 1 - i)) =
        -sumRange N (fun i => w i * z i) := by
      rw [← sumRange_neg]
      exact sumRange_congr (fun i hi => by
        rw [hw_odd i hi, hz_even i hi, Int.neg_mul])
    omega
  · have hrev := sumRange_reverse (N - k) (fun i => f i * (D - f (i + k)))
    rw [← hrev]
    exact sumRange_congr (fun i _ => by
      have h1 : N - k - 1 - i + k = N - 1 - i := by omega
      have h2 : N - k - 1 - i = N - 1 - (i + k) := by omega
      rw [h1, h2, hf_even i (by omega), hf_even (i + k) (by omega)])

/-- Theorem 7 (Odd-Functional Partitioning Origin-Leaf Impossibility & Grid-Node Supremum):
    1. Any finite convex mixture of `K` purely-even atoms simultaneously annihilates EVERY odd
       functional `w r` (`r : Idx`, finite or infinite) and caps every linear-epigraph lower bound
       `L_lb <= U` whenever `sum_a p_a M(a, k) <= W * U` at all shifts `k`.
    2. Piecewise-linear interpolation between adjacent grid nodes `y0, y1 <= M` never exceeds `M`. -/
theorem theorem7_odd_partition_origin_leaf_ceiling
    {Idx : Type} (K L N : Nat) (z : Nat → Nat → Int) (w : Idx → Nat → Int)
    (p : Nat → Int) (mu : Nat → Int) (M : Nat → Nat → Int)
    (W S L_lb U Q r y0 y1 M_grid : Int)
    (hW : 0 < W) (hS : 0 < S)
    (hz_even : ∀ a, a < K → ∀ i, i < N → z a (N - 1 - i) = z a i)
    (hw_odd : ∀ rd : Idx, ∀ i, i < N → w rd (N - 1 - i) = -w rd i)
    (hp_nn : ∀ a, a < K → 0 ≤ p a)
    (hp_sum : sumRange K p = W)
    (hmu_nn : ∀ k, k < L → 0 ≤ mu k)
    (hmu_sum : sumRange L mu = S)
    (h_dual_origin : ∀ a, a < K →
      (∀ rd : Idx, sumRange N (fun i => w rd i * z a i) = 0) →
      L_lb * S ≤ sumRange L (fun k => mu k * M a k))
    (h_mix_ub : ∀ k, k < L → sumRange K (fun a => p a * M a k) ≤ W * U)
    (hr0 : 0 ≤ r) (hrQ : r ≤ Q) (hy0 : y0 ≤ M_grid) (hy1 : y1 ≤ M_grid) :
    (∀ a, a < K → ∀ rd : Idx, sumRange N (fun i => w rd i * z a i) = 0) ∧
    L_lb ≤ U ∧
    (Q - r) * y0 + r * y1 ≤ Q * M_grid := by
  have hall_zero : ∀ a, a < K → ∀ rd : Idx, sumRange N (fun i => w rd i * z a i) = 0 :=
    fun a ha rd =>
      (theorem6_even_function_zero_odd_and_antisym N 0 0 (z a) (w rd) (z a) (Nat.zero_le N)
        (hz_even a ha) (hw_odd rd) (hz_even a ha)).1
  have h_lower : (W * S) * L_lb ≤ sumRange K (fun a => p a * sumRange L (fun k => mu k * M a k)) := by
    have h1 : sumRange K (fun a => p a * (L_lb * S)) ≤
              sumRange K (fun a => p a * sumRange L (fun k => mu k * M a k)) :=
      sumRange_le (fun a ha => int_mul_le_mul_left_nonneg (hp_nn a ha) (h_dual_origin a ha (hall_zero a ha)))
    have h2 : sumRange K (fun a => p a * (L_lb * S)) = W * (L_lb * S) := by
      rw [sumRange_mul_right, hp_sum]
    have h3 : W * (L_lb * S) = (W * S) * L_lb := by
      rw [Int.mul_comm L_lb S, Int.mul_assoc]
    rw [h2, h3] at h1
    exact h1
  have h_swap : sumRange K (fun a => p a * sumRange L (fun k => mu k * M a k)) =
                sumRange L (fun k => mu k * sumRange K (fun a => p a * M a k)) := by
    have hL : sumRange K (fun a => p a * sumRange L (fun k => mu k * M a k)) =
              sumRange K (fun a => sumRange L (fun k => p a * (mu k * M a k))) :=
      sumRange_congr (fun a _ => (sumRange_mul_left L (p a) (fun k => mu k * M a k)).symm)
    have hR : sumRange L (fun k => mu k * sumRange K (fun a => p a * M a k)) =
              sumRange L (fun k => sumRange K (fun a => mu k * (p a * M a k))) :=
      sumRange_congr (fun k _ => (sumRange_mul_left K (mu k) (fun a => p a * M a k)).symm)
    rw [hL, hR, sumRange_swap]
    exact sumRange_congr (fun k _ => sumRange_congr (fun a _ => by
      rw [← Int.mul_assoc, Int.mul_comm (p a) (mu k), Int.mul_assoc]))
  have h_upper : sumRange L (fun k => mu k * sumRange K (fun a => p a * M a k)) ≤ (W * S) * U := by
    have h1 : sumRange L (fun k => mu k * sumRange K (fun a => p a * M a k)) ≤
              sumRange L (fun k => mu k * (W * U)) :=
      sumRange_le (fun k hk => int_mul_le_mul_left_nonneg (hmu_nn k hk) (h_mix_ub k hk))
    have h2 : sumRange L (fun k => mu k * (W * U)) = S * (W * U) := by
      rw [sumRange_mul_right, hmu_sum]
    have h3 : S * (W * U) = (W * S) * U := by
      rw [← Int.mul_assoc, Int.mul_comm S W]
    rw [h2, h3] at h1
    exact h1
  have hWS : 0 < W * S := Int.mul_pos hW hS
  have h_comb : (W * S) * L_lb ≤ (W * S) * U := Int.le_trans h_lower (by rw [h_swap]; exact h_upper)
  have hgrid : (Q - r) * y0 + r * y1 ≤ Q * M_grid := by
    have h1 : (Q - r) * y0 ≤ (Q - r) * M_grid := int_mul_le_mul_left_nonneg (by omega) hy0
    have h2 : r * y1 ≤ r * M_grid := int_mul_le_mul_left_nonneg hr0 hy1
    have h3 : (Q - r) * M_grid + r * M_grid = Q * M_grid := by
      rw [← Int.add_mul]
      have hq : Q - r + r = Q := by omega
      rw [hq]
    omega
  exact ⟨hall_zero, int_le_of_mul_le_mul_pos hWS h_comb, hgrid⟩

/-- Theorem 8 (State-Dependent Rank-1 SOS, Self-Weighted Rayleigh & Mixture Cauchy-Schwarz Lift):
    1. Pointwise state-dependent epigraph with Rank-1 SOS `(q k)^2` and Self-Weighted Rayleigh `M k`.
    2. Exact mixture variance identity `sum w_a (W*M_a - S)^2 = W*(W*sum w_a M_a^2 - S^2) >= 0`. -/
theorem theorem8_state_dependent_rayleigh_and_cs_lift
    (L K : Nat) (mu q M : Nat → Int) (Om : Int)
    (w M_mix : Nat → Int) (W S : Int)
    (hmu : ∀ k, k < L → 0 ≤ mu k)
    (hM_nn : ∀ k, k < L → 0 ≤ M k)
    (hM_ub : ∀ k, k < L → M k ≤ Om)
    (hW : 0 < W)
    (hw_nn : ∀ a, a < K → 0 ≤ w a)
    (hw_sum : sumRange K w = W)
    (hS_eq : sumRange K (fun a => w a * M_mix a) = S) :
    sumRange L (fun k => mu k * (q k * q k) * M k) ≤
      Om * sumRange L (fun k => mu k * (q k * q k)) ∧
    sumRange L (fun k => mu k * M k * M k) ≤
      Om * sumRange L (fun k => mu k * M k) ∧
    sumRange K (fun a => w a * ((W * M_mix a - S) * (W * M_mix a - S))) =
      W * (W * sumRange K (fun a => w a * (M_mix a * M_mix a)) - S * S) ∧
    S * S ≤ W * sumRange K (fun a => w a * (M_mix a * M_mix a)) := by
  have hsd : ∀ (p : Nat → Int), (∀ k, k < L → 0 ≤ p k) →
      sumRange L (fun k => mu k * p k * M k) ≤ Om * sumRange L (fun k => mu k * p k) := by
    intro p hp
    rw [← sumRange_mul_left]
    exact sumRange_le (fun k hk => by
      have hw : 0 ≤ mu k * p k := Int.mul_nonneg (hmu k hk) (hp k hk)
      have hle := int_mul_le_mul_left_nonneg hw (hM_ub k hk)
      rw [Int.mul_comm Om (mu k * p k)]
      exact hle)
  have hexp : ∀ a, w a * ((W * M_mix a - S) * (W * M_mix a - S)) =
      (W * W) * (w a * (M_mix a * M_mix a)) - (2 * W * S) * (w a * M_mix a) + (S * S) * w a := by
    intro a
    have sq_e : (W * M_mix a - S) * (W * M_mix a - S) =
        (W * W) * (M_mix a * M_mix a) - (2 * W * S) * M_mix a + S * S := by
      have p1 : (W * M_mix a - S) * (W * M_mix a - S) =
          (W * M_mix a) * (W * M_mix a) - (W * M_mix a) * S - S * (W * M_mix a) + S * S := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have p2 : (W * M_mix a) * (W * M_mix a) = (W * W) * (M_mix a * M_mix a) := by
        rw [Int.mul_assoc W (M_mix a) (W * M_mix a), ← Int.mul_assoc (M_mix a) W (M_mix a),
            Int.mul_comm (M_mix a) W, Int.mul_assoc W (M_mix a) (M_mix a), ← Int.mul_assoc W W (M_mix a * M_mix a)]
      have p3 : (W * M_mix a) * S = (W * S) * M_mix a := by
        rw [Int.mul_assoc W (M_mix a) S, Int.mul_comm (M_mix a) S, ← Int.mul_assoc W S (M_mix a)]
      have p4 : S * (W * M_mix a) = (W * S) * M_mix a := by
        rw [← Int.mul_assoc S W (M_mix a), Int.mul_comm S W]
      have p5 : (2 * W * S) * M_mix a = (W * S) * M_mix a + (W * S) * M_mix a := by
        have h2 : 2 * W * S = W * S + W * S := by
          rw [Int.mul_assoc 2 W S]; omega
        rw [h2, Int.add_mul]
      rw [p1, p2, p3, p4, p5]; omega
    rw [sq_e, Int.mul_add, Int.mul_sub]
    have t1 : w a * ((W * W) * (M_mix a * M_mix a)) = (W * W) * (w a * (M_mix a * M_mix a)) := by
      rw [← Int.mul_assoc, Int.mul_comm (w a) (W * W), Int.mul_assoc]
    have t2 : w a * ((2 * W * S) * M_mix a) = (2 * W * S) * (w a * M_mix a) := by
      rw [← Int.mul_assoc, Int.mul_comm (w a) (2 * W * S), Int.mul_assoc]
    have t3 : w a * (S * S) = (S * S) * w a := Int.mul_comm _ _
    rw [t1, t2, t3]
  have hsum : sumRange K (fun a => w a * ((W * M_mix a - S) * (W * M_mix a - S))) =
      W * (W * sumRange K (fun a => w a * (M_mix a * M_mix a)) - S * S) := by
    rw [sumRange_congr (fun a _ => hexp a)]
    rw [sumRange_add, sumRange_sub, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left]
    rw [hS_eq, hw_sum]
    have c1 : (W * W) * sumRange K (fun a => w a * (M_mix a * M_mix a)) =
              W * (W * sumRange K (fun a => w a * (M_mix a * M_mix a))) := Int.mul_assoc _ _ _
    have c2 : (2 * W * S) * S = 2 * (W * (S * S)) := by
      rw [Int.mul_assoc (2 * W) S S, Int.mul_assoc 2 W (S * S)]
    have c3 : (S * S) * W = W * (S * S) := Int.mul_comm _ _
    rw [c1, c2, c3, Int.mul_sub]
    omega
  have hnn : 0 ≤ sumRange K (fun a => w a * ((W * M_mix a - S) * (W * M_mix a - S))) :=
    sumRange_nonneg (fun a ha => Int.mul_nonneg (hw_nn a ha) (int_sq_nonneg _))
  rw [hsum] at hnn
  have h0 : W * 0 ≤ W * (W * sumRange K (fun a => w a * (M_mix a * M_mix a)) - S * S) := by
    rw [Int.mul_zero]; exact hnn
  have hdiff : 0 ≤ W * sumRange K (fun a => w a * (M_mix a * M_mix a)) - S * S :=
    int_le_of_mul_le_mul_pos hW h0
  exact ⟨hsd (fun k => q k * q k) (fun k _ => int_sq_nonneg (q k)),
         hsd M hM_nn,
         hsum,
         by omega⟩

/-- Theorem 9 (Exact Cell-Variance Bound & AM-GM Inequality Underlying Poincare-Bounded F4):
    Sub-cell residual energy obeys `||r||^2 <= 1 - bar_z^2` and cross-terms obey AM-GM. -/
theorem theorem9_cell_variance_poincare_and_amgm_bound
    (m : Nat) (D S A B x y : Int) (z : Nat → Int)
    (hm : 0 < m)
    (_hD : 0 ≤ D)
    (hz : ∀ i, i < m → -D ≤ z i ∧ z i ≤ D)
    (hS : sumRange m z = S) :
    (sumRange m (fun i => ((m : Int) * z i - S) * ((m : Int) * z i - S)) ≤
      (m : Int) * ((m : Int) * (m : Int) * (D * D) - S * S)) ∧
    (-(A * A * (x * x) + B * B * (y * y)) ≤ 2 * A * B * (x * y) ∧
      2 * A * B * (x * y) ≤ A * A * (x * x) + B * B * (y * y)) := by
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hw1 : sumRange m (fun _ => (1 : Int)) = (m : Int) := by
    rw [sumRange_const, Int.mul_one]
  have hS1 : sumRange m (fun i => (1 : Int) * z i) = S := by
    rw [sumRange_congr (fun i _ => Int.one_mul (z i))]
    exact hS
  have hvar := (theorem8_state_dependent_rayleigh_and_cs_lift 0 m (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
    (fun _ => (1 : Int)) z (m : Int) S (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (fun _ h => False.elim (Nat.not_lt_zero _ h))
    hm_pos (fun _ _ => by omega) hw1 hS1).2.2.1
  have hlhs : sumRange m (fun i => (1 : Int) * (((m : Int) * z i - S) * ((m : Int) * z i - S))) =
              sumRange m (fun i => ((m : Int) * z i - S) * ((m : Int) * z i - S)) :=
    sumRange_congr (fun i _ => Int.one_mul _)
  have hsq_le : sumRange m (fun i => (1 : Int) * (z i * z i)) ≤ (m : Int) * (D * D) := by
    have hc : (m : Int) * (D * D) = sumRange m (fun _ => D * D) := (sumRange_const m (D * D)).symm
    rw [hc]
    exact sumRange_le (fun i hi => by
      rw [Int.one_mul]
      have ⟨hl, hu⟩ := hz i hi
      have hp : 0 ≤ (D - z i) * (D + z i) := Int.mul_nonneg (by omega) (by omega)
      have hexp : (D - z i) * (D + z i) = D * D - z i * z i := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm D (z i)]; omega
      omega)
  have hcell : sumRange m (fun i => ((m : Int) * z i - S) * ((m : Int) * z i - S)) ≤
      (m : Int) * ((m : Int) * (m : Int) * (D * D) - S * S) := by
    rw [← hlhs, hvar]
    have h1 := int_mul_le_mul_left_nonneg (by omega : (0 : Int) ≤ (m : Int)) hsq_le
    have h2 : (m : Int) * ((m : Int) * (D * D)) = (m : Int) * (m : Int) * (D * D) :=
      (Int.mul_assoc _ _ _).symm
    rw [h2] at h1
    exact int_mul_le_mul_left_nonneg (by omega : (0 : Int) ≤ (m : Int)) (by omega)
  have hamgm : -(A * A * (x * x) + B * B * (y * y)) ≤ 2 * A * B * (x * y) ∧
               2 * A * B * (x * y) ≤ A * A * (x * x) + B * B * (y * y) := by
    have hs1 : 0 ≤ (A * x - B * y) * (A * x - B * y) := int_sq_nonneg _
    have hs2 : 0 ≤ (A * x + B * y) * (A * x + B * y) := int_sq_nonneg _
    have c_ax : (A * x) * (A * x) = A * A * (x * x) := by
      rw [Int.mul_assoc A x (A * x), ← Int.mul_assoc x A x, Int.mul_comm x A,
          Int.mul_assoc A x x, ← Int.mul_assoc A A (x * x)]
    have c_by : (B * y) * (B * y) = B * B * (y * y) := by
      rw [Int.mul_assoc B y (B * y), ← Int.mul_assoc y B y, Int.mul_comm y B,
          Int.mul_assoc B y y, ← Int.mul_assoc B B (y * y)]
    have c_cr : (A * x) * (B * y) = A * B * (x * y) := by
      rw [Int.mul_assoc A x (B * y), ← Int.mul_assoc x B y, Int.mul_comm x B,
          Int.mul_assoc B x y, ← Int.mul_assoc A B (x * y)]
    have c_cr2 : (B * y) * (A * x) = A * B * (x * y) := by
      rw [Int.mul_comm (B * y) (A * x), c_cr]
    have e1 : (A * x - B * y) * (A * x - B * y) =
        A * A * (x * x) - 2 * A * B * (x * y) + B * B * (y * y) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, c_ax, c_by, c_cr, c_cr2]
      have h2 : 2 * A * B * (x * y) = A * B * (x * y) + A * B * (x * y) := by
        rw [Int.mul_assoc 2 A B, Int.mul_assoc 2 (A * B) (x * y)]; omega
      rw [h2]; omega
    have e2 : (A * x + B * y) * (A * x + B * y) =
        A * A * (x * x) + 2 * A * B * (x * y) + B * B * (y * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, c_ax, c_by, c_cr, c_cr2]
      have h2 : 2 * A * B * (x * y) = A * B * (x * y) + A * B * (x * y) := by
        rw [Int.mul_assoc 2 A B, Int.mul_assoc 2 (A * B) (x * y)]; omega
      rw [h2]; omega
    exact ⟨by omega, by omega⟩
  exact ⟨hcell, hamgm⟩

/-! ### Pillar 3: Shift-Mollified Fourier Degree-4 Obstruction Theorem (Part A) -/

private theorem cauchy_schwarz_pair_bound
    {aj ak f2j g2j f2k g2k : Int}
    (haj : 0 ≤ aj) (hak : 0 ≤ ak)
    (hf2j : 0 ≤ f2j) (hg2j : 0 ≤ g2j) (hf2k : 0 ≤ f2k) (hg2k : 0 ≤ g2k)
    (hj : aj * aj ≤ f2j * g2j) (hk : ak * ak ≤ f2k * g2k) :
    2 * aj * ak ≤ f2j * g2k + f2k * g2j := by
  have hprod : (aj * aj) * (ak * ak) ≤ (f2j * g2j) * (f2k * g2k) := by
    have h0a : 0 ≤ aj * aj := int_sq_nonneg aj
    have h0g : 0 ≤ f2k * g2k := Int.mul_nonneg hf2k hg2k
    have hstep1 : (aj * aj) * (ak * ak) ≤ (aj * aj) * (f2k * g2k) :=
      Int.mul_le_mul_of_nonneg_left hk h0a
    have hstep2 : (aj * aj) * (f2k * g2k) ≤ (f2j * g2j) * (f2k * g2k) :=
      Int.mul_le_mul_of_nonneg_right hj h0g
    exact Int.le_trans hstep1 hstep2
  have h4 : (2 * aj * ak) * (2 * aj * ak) = 4 * ((aj * aj) * (ak * ak)) := by
    have h1 : (2 * aj * ak) * (2 * aj * ak) = 4 * ((aj * ak) * (aj * ak)) := by
      have ha1 : 2 * aj * ak = 2 * (aj * ak) := Int.mul_assoc 2 aj ak
      rw [ha1]
      have ha2 : (2 * (aj * ak)) * (2 * (aj * ak)) = (2 * 2) * ((aj * ak) * (aj * ak)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (aj * ak) 2 (aj * ak), ← Int.mul_assoc]
      rw [ha2]
      rfl
    have h2 : (aj * ak) * (aj * ak) = (aj * aj) * (ak * ak) := by ac_rfl
    rw [h1, h2]
  have hrhs1 : 4 * ((f2j * g2j) * (f2k * g2k)) = 4 * ((f2j * g2k) * (f2k * g2j)) := by
    rw [int_mul_assoc_4 f2j g2j f2k g2k]
  have hrhs2 : 4 * ((f2j * g2k) * (f2k * g2j)) ≤ (f2j * g2k + f2k * g2j) * (f2j * g2k + f2k * g2j) :=
    int_4uv_le_sq_sum (f2j * g2k) (f2k * g2j)
  have hsq : (2 * aj * ak) * (2 * aj * ak) ≤ (f2j * g2k + f2k * g2j) * (f2j * g2k + f2k * g2j) := by
    rw [h4]
    have hm : 4 * ((aj * aj) * (ak * ak)) ≤ 4 * ((f2j * g2j) * (f2k * g2k)) := by omega
    rw [hrhs1] at hm
    exact Int.le_trans hm hrhs2
  have hl_nn : 0 ≤ 2 * aj * ak := Int.mul_nonneg (Int.mul_nonneg (by omega) haj) hak
  have hr_nn : 0 ≤ f2j * g2k + f2k * g2j :=
    Int.add_nonneg (Int.mul_nonneg hf2j hg2k) (Int.mul_nonneg hf2k hg2j)
  exact int_sq_le_sq_of_nonneg hl_nn hr_nn hsq

/-- Theorem 10 (Uniform l^1 Mollifier Cauchy-Schwarz Bound, L^2 Box Bound & Period-4 M_hat Identity):
    Combines the complex modulus identity, Cauchy-Schwarz l^1 overlap norm <= D^2 across ALL
    truncation orders `K` and binary oscillation frequencies, the exact L^2 box energy bound
    `2*sum f^2 <= N*D^2`, and the exact period-4 Fourier overlap decomposition. -/
theorem theorem10_l1_mollifier_and_l2_box_bound
    (K N : Nat) (D : Int) (hD : 0 ≤ D)
    (abs_m f2 g2 f : Nat → Int)
    (hm_nn : ∀ k, k < K → 0 ≤ abs_m k)
    (hf_nn : ∀ k, k < K → 0 ≤ f2 k)
    (hg_nn : ∀ k, k < K → 0 ≤ g2 k)
    (hm_cs : ∀ k, k < K → abs_m k * abs_m k ≤ f2 k * g2 k)
    (hf_bd : sumRange K f2 ≤ D * D)
    (hg_bd : sumRange K g2 ≤ D * D)
    (hf_lo : ∀ i, i < N → 0 ≤ f i)
    (hf_hi : ∀ i, i < N → f i ≤ D)
    (hmass : 2 * sumRange N f = (N : Int) * D) :
    (∀ fr fi gr gi : Int,
      (fr * gr + fi * gi) * (fr * gr + fi * gi) + (fr * gi - fi * gr) * (fr * gi - fi * gr) =
      (fr * fr + fi * fi) * (gr * gr + gi * gi)) ∧
    sumRange K abs_m ≤ D * D ∧
    2 * sumRange N (fun i => f i * f i) ≤ (N : Int) * (D * D) ∧
    2 * sumRange N (fun i => (D - f i) * (D - f i)) ≤ (N : Int) * (D * D) ∧
    (∀ I x y : Int, (I + x) * (I - x) + (-y) * y = I * I - x * x - y * y ∧
      (I + x) * y - (-y) * (I - x) = 2 * (I * y)) := by
  have hcs_main : sumRange K abs_m * sumRange K abs_m ≤ sumRange K f2 * sumRange K g2 := by
    have hdouble :
        sumRange K (fun j => sumRange K (fun k => 2 * abs_m j * abs_m k)) ≤
        sumRange K (fun j => sumRange K (fun k => f2 j * g2 k + f2 k * g2 j)) := by
      refine sumRange_le (fun j hj => sumRange_le (fun k hk => ?_))
      exact cauchy_schwarz_pair_bound
        (hm_nn j hj) (hm_nn k hk)
        (hf_nn j hj) (hg_nn j hj) (hf_nn k hk) (hg_nn k hk)
        (hm_cs j hj) (hm_cs k hk)
    have hlhs : sumRange K (fun j => sumRange K (fun k => 2 * abs_m j * abs_m k)) =
        2 * (sumRange K abs_m * sumRange K abs_m) := by
      have hinner : ∀ j, sumRange K (fun k => 2 * abs_m j * abs_m k) =
          (2 * abs_m j) * sumRange K abs_m := fun j => sumRange_mul_left K (2 * abs_m j) abs_m
      rw [sumRange_congr (fun j _ => hinner j)]
      rw [sumRange_mul_right K (fun j => 2 * abs_m j) (sumRange K abs_m)]
      rw [sumRange_mul_left K 2 abs_m, Int.mul_assoc]
    have hrhs : sumRange K (fun j => sumRange K (fun k => f2 j * g2 k + f2 k * g2 j)) =
        2 * (sumRange K f2 * sumRange K g2) := by
      have hadd : ∀ j, sumRange K (fun k => f2 j * g2 k + f2 k * g2 j) =
          f2 j * sumRange K g2 + sumRange K f2 * g2 j := by
        intro j
        rw [sumRange_add, sumRange_mul_left K (f2 j) g2, sumRange_mul_right K f2 (g2 j)]
      rw [sumRange_congr (fun j _ => hadd j)]
      rw [sumRange_add, sumRange_mul_right K f2 (sumRange K g2), sumRange_mul_left K (sumRange K f2) g2]
      omega
    rw [hlhs, hrhs] at hdouble
    omega
  have hl1 : sumRange K abs_m ≤ D * D := by
    have hsum_nn : 0 ≤ sumRange K abs_m := sumRange_nonneg hm_nn
    have hf_nn_sum : 0 ≤ sumRange K f2 := sumRange_nonneg hf_nn
    have hprod_le : sumRange K f2 * sumRange K g2 ≤ (D * D) * (D * D) := by
      have hD2 : 0 ≤ D * D := Int.mul_nonneg hD hD
      have h1 : sumRange K f2 * sumRange K g2 ≤ sumRange K f2 * (D * D) :=
        Int.mul_le_mul_of_nonneg_left hg_bd hf_nn_sum
      have h2 : sumRange K f2 * (D * D) ≤ (D * D) * (D * D) :=
        Int.mul_le_mul_of_nonneg_right hf_bd hD2
      exact Int.le_trans h1 h2
    exact int_sq_le_sq_of_nonneg hsum_nn (Int.mul_nonneg hD hD) (Int.le_trans hcs_main hprod_le)
  have hl2_f : 2 * sumRange N (fun i => f i * f i) ≤ (N : Int) * (D * D) := by
    have h1 : sumRange N (fun i => f i * f i) ≤ D * sumRange N f := by
      have hle : sumRange N (fun i => f i * f i) ≤ sumRange N (fun i => D * f i) := by
        refine sumRange_le (fun i hi => ?_)
        have h_mul : f i * f i ≤ f i * D := Int.mul_le_mul_of_nonneg_left (hf_hi i hi) (hf_lo i hi)
        rw [Int.mul_comm D (f i)]
        exact h_mul
      rw [sumRange_mul_left] at hle
      exact hle
    have ha : 2 * sumRange N (fun i => f i * f i) ≤ 2 * (D * sumRange N f) := by omega
    have ha2 : 2 * (D * sumRange N f) = D * (2 * sumRange N f) := by ac_rfl
    rw [ha2, hmass] at ha
    have ha3 : D * ((N : Int) * D) = (N : Int) * (D * D) := by ac_rfl
    rw [ha3] at ha
    exact ha
  have hl2_g : 2 * sumRange N (fun i => (D - f i) * (D - f i)) ≤ (N : Int) * (D * D) := by
    have h2 : sumRange N (fun i => (D - f i) * (D - f i)) ≤ D * sumRange N (fun i => D - f i) := by
      have hle : sumRange N (fun i => (D - f i) * (D - f i)) ≤ sumRange N (fun i => D * (D - f i)) := by
        refine sumRange_le (fun i hi => ?_)
        have hg_lo : 0 ≤ D - f i := by have := hf_hi i hi; omega
        have hg_hi : D - f i ≤ D := by have := hf_lo i hi; omega
        have h_mul : (D - f i) * (D - f i) ≤ (D - f i) * D :=
          Int.mul_le_mul_of_nonneg_left hg_hi hg_lo
        rw [Int.mul_comm D (D - f i)]
        exact h_mul
      rw [sumRange_mul_left] at hle
      exact hle
    have hmass_g : 2 * sumRange N (fun i => D - f i) = (N : Int) * D := by
      rw [sumRange_sub, sumRange_const]; omega
    have hb : 2 * sumRange N (fun i => (D - f i) * (D - f i)) ≤ 2 * (D * sumRange N (fun i => D - f i)) := by omega
    have hb2 : 2 * (D * sumRange N (fun i => D - f i)) = D * (2 * sumRange N (fun i => D - f i)) := by ac_rfl
    have ha3 : D * ((N : Int) * D) = (N : Int) * (D * D) := by ac_rfl
    rw [hb2, hmass_g, ha3] at hb
    exact hb
  refine ⟨?_, hl1, hl2_f, hl2_g, ?_⟩
  · intro fr fi gr gi
    have h1 : (fr * gr + fi * gi) * (fr * gr + fi * gi) =
        fr * fr * (gr * gr) + 2 * (fr * gr * (fi * gi)) + fi * fi * (gi * gi) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : (fr * gr) * (fr * gr) = fr * fr * (gr * gr) := by ac_rfl
      have p2 : (fi * gi) * (fi * gi) = fi * fi * (gi * gi) := by ac_rfl
      have hc : (fi * gi) * (fr * gr) = fr * gr * (fi * gi) := by ac_rfl
      rw [p1, p2, hc]; omega
    have h2 : (fr * gi - fi * gr) * (fr * gi - fi * gr) =
        fr * fr * (gi * gi) - 2 * (fr * gi * (fi * gr)) + fi * fi * (gr * gr) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p3 : (fr * gi) * (fr * gi) = fr * fr * (gi * gi) := by ac_rfl
      have p4 : (fi * gr) * (fi * gr) = fi * fi * (gr * gr) := by ac_rfl
      have hc : (fi * gr) * (fr * gi) = fr * gi * (fi * gr) := by ac_rfl
      rw [p3, p4, hc]; omega
    have hcross : fr * gr * (fi * gi) = fr * gi * (fi * gr) := by ac_rfl
    have h3 : (fr * fr + fi * fi) * (gr * gr + gi * gi) =
        fr * fr * (gr * gr) + fr * fr * (gi * gi) + fi * fi * (gr * gr) + fi * fi * (gi * gi) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [h1, h2, h3, hcross]; omega
  · intro I x y
    constructor
    · rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have h1 : x * I = I * x := Int.mul_comm x I
      have h2 : (-y) * y = -(y * y) := Int.neg_mul y y
      omega
    · rw [Int.add_mul, Int.neg_mul, Int.mul_sub]
      have h1 : x * y = y * x := Int.mul_comm x y
      have h2 : y * I = I * y := Int.mul_comm y I
      omega

/-- Scaled cubic B-spline kernel on `[0, 2*D]`:
    - `0 <= u <= D`: `4*D^3 - 6*D*u^2 + 3*u^3`
    - `D <  u <= 2*D`: `(2*D - u)^3` -/
def bsplineScaled (D u : Int) : Int :=
  if u ≤ D then 4 * D * D * D - 6 * D * u * u + 3 * u * u * u
  else (2 * D - u) * (2 * D - u) * (2 * D - u)

private theorem bspline_inner_poly_identity (u v : Int) :
    4 * (u + v) * (u + v) * (u + v) - 6 * (u + v) * u * u + 3 * u * u * u =
    u * u * u + 6 * (u * u * v) + 12 * (u * v * v) + 4 * (v * v * v) := by
  have hcb := cube_add_int u v
  have h6 : 6 * (u + v) * u * u = 6 * (u * u * u) + 6 * (u * u * v) := by
    rw [Int.mul_add 6 u v, Int.add_mul, Int.add_mul]
    have h6a : 6 * u * u * u = 6 * (u * u * u) := by ac_rfl
    have h6b : 6 * v * u * u = 6 * (u * u * v) := by ac_rfl
    rw [h6a, h6b]
  have h4cb : 4 * (u + v) * (u + v) * (u + v) = 4 * ((u + v) * (u + v) * (u + v)) := by ac_rfl
  have ha3 : 3 * u * u * u = 3 * (u * u * u) := by ac_rfl
  rw [h4cb, hcb, h6, ha3]
  rw [Int.mul_add 4, Int.mul_add 4, Int.mul_add 4]
  have m1 : 4 * (3 * (u * u * v)) = 12 * (u * u * v) := by omega
  have m2 : 4 * (3 * (u * v * v)) = 12 * (u * v * v) := by omega
  rw [m1, m2]
  omega

/-- Theorem 11 (Cubic B-Spline Nonnegativity, Tail Guard & Diagonal `(C1)` Rank-1 Collapse):
    Combines cubic B-spline positivity on `[0, 2*D]`, tail truncation bounds, and Rank-1 PSDness
    of sign-decoupled `(1, x_k^2, M_hat)` moment blocks. -/
theorem theorem11_bspline_nonneg_and_diagonal_c1_collapse
    (D u : Int) (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * D)
    (T N : Nat) (E_tail : Int) (kh mh : Nat → Int)
    (hkh0 : ∀ k, k < T → 0 ≤ kh k) (hkhE : ∀ k, k < T → kh k ≤ E_tail)
    (hmh0 : ∀ k, k < T → 0 ≤ mh k)
    (C P : Int) (c vbar : Nat → Int)
    (m_a m_b : Int)
    (hma0 : 0 ≤ m_a) (hmaC : m_a ≤ C)
    (hmb0 : 0 ≤ m_b) (hmbC : m_b ≤ C)
    (hP : P ≤ 2 * D * D) :
    0 ≤ bsplineScaled D u ∧
    0 ≤ sumRange T (fun k => kh k * mh k) ∧
    sumRange T (fun k => kh k * mh k) ≤ E_tail * sumRange T mh ∧
    0 ≤ sumRange N (fun i => sumRange N (fun j => c i * c j * (vbar i * vbar j))) ∧
    m_a * m_a ≤ C * m_a ∧
    m_b * m_b ≤ C * m_b ∧
    0 ≤ (C - m_a) * (C - m_b) ∧
    0 ≤ (2 * D * D - P) * m_a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bsplineScaled
    split
    · have hv0 : 0 ≤ D - u := by omega
      have hD_eq : D = u + (D - u) := by omega
      have h_id := bspline_inner_poly_identity u (D - u)
      rw [← hD_eq] at h_id
      rw [h_id]
      have t1 : 0 ≤ u * u * u := Int.mul_nonneg (Int.mul_nonneg hu0 hu0) hu0
      have t2 : 0 ≤ 6 * (u * u * (D - u)) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg hu0 hu0) hv0)
      have t3 : 0 ≤ 12 * (u * (D - u) * (D - u)) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg hu0 hv0) hv0)
      have t4 : 0 ≤ 4 * ((D - u) * (D - u) * (D - u)) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg hv0 hv0) hv0)
      omega
    · have h2Du : 0 ≤ 2 * D - u := by omega
      exact Int.mul_nonneg (Int.mul_nonneg h2Du h2Du) h2Du
  · exact sumRange_nonneg (fun k hk => Int.mul_nonneg (hkh0 k hk) (hmh0 k hk))
  · have hle := sumRange_le (fun k hk => Int.mul_le_mul_of_nonneg_right (hkhE k hk) (hmh0 k hk))
    rw [sumRange_mul_left] at hle
    exact hle
  · have hsum : sumRange N (fun i => sumRange N (fun j => c i * c j * (vbar i * vbar j))) =
        (sumRange N (fun i => c i * vbar i)) * (sumRange N (fun i => c i * vbar i)) := by
      have hterm : ∀ i j, c i * c j * (vbar i * vbar j) = (c i * vbar i) * (c j * vbar j) := fun i j => by ac_rfl
      have hin : ∀ i, sumRange N (fun j => c i * c j * (vbar i * vbar j)) =
          (c i * vbar i) * sumRange N (fun j => c j * vbar j) := fun i => by
        rw [sumRange_congr (fun j _ => hterm i j), sumRange_mul_left]
      rw [sumRange_congr (fun i _ => hin i), sumRange_mul_right]
    rw [hsum]
    exact int_sq_nonneg _
  · have hle : m_a * m_a ≤ m_a * C := Int.mul_le_mul_of_nonneg_left hmaC hma0
    rw [Int.mul_comm C m_a]; exact hle
  · have hle : m_b * m_b ≤ m_b * C := Int.mul_le_mul_of_nonneg_left hmbC hmb0
    rw [Int.mul_comm C m_b]; exact hle
  · have ha : 0 ≤ C - m_a := by omega
    have hb : 0 ≤ C - m_b := by omega
    exact Int.mul_nonneg ha hb
  · have hp : 0 ≤ 2 * D * D - P := by omega
    exact Int.mul_nonneg hp hma0

/-- Frequency-Escape Affine Cancellation map (integer-scaled by total atom weight `W > 0`):
    `W * t_esc a = T_sum + (W * M_low a - M_low_sum)`. -/
def tailEscapeScaled (W M_low_sum T_sum M_low_a : Int) : Int :=
  T_sum + (W * M_low_a - M_low_sum)

/-- Theorem 12 (Full-Pair `(C1)+(C2)` Frequency-Escape Affine Cancellation Obstruction Theorem):
    For any mixture `(w >= 0, sum w = W)` over low-mode functionals `x_{1..K}` and residual `tail`,
    setting `tail = tailEscapeScaled` exactly preserves high-frequency mean `T_sum`, collapses
    variance `Var(M_tilde) === 0` across all atoms, and preserves Gram PSDness, SelfRayleigh,
    Cross-Lag, and Parseval coupling at ceiling `C`. -/
theorem theorem12_frequency_escape_affine_cancellation
    (A : Nat) (W C D : Int) (w M_low P v_lin : Nat → Int)
    (hW : sumRange A w = W)
    (hw_nn : ∀ a, a < A → 0 ≤ w a)
    (hM_sum : sumRange A (fun a => w a * M_low a) = M_low_sum)
    (T_sum : Int)
    (hmean_lo : 0 ≤ M_low_sum - T_sum)
    (hmean_hi : M_low_sum - T_sum ≤ W * C)
    (hP : ∀ a, a < A → P a ≤ 2 * D * D) :
    sumRange A (fun a => w a * tailEscapeScaled W M_low_sum T_sum (M_low a)) = W * T_sum ∧
    (∀ a, W * M_low a - tailEscapeScaled W M_low_sum T_sum (M_low a) = M_low_sum - T_sum) ∧
    0 ≤ sumRange A (fun a => w a * (v_lin a * v_lin a)) ∧
    (M_low_sum - T_sum) * (M_low_sum - T_sum) ≤ (W * C) * (M_low_sum - T_sum) ∧
    0 ≤ (W * C - (M_low_sum - T_sum)) * (W * C - (M_low_sum - T_sum)) ∧
    (∀ a, a < A → 0 ≤ (2 * D * D - P a) * (M_low_sum - T_sum)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_expand : ∀ a, w a * tailEscapeScaled W M_low_sum T_sum (M_low a) =
        (T_sum - M_low_sum) * w a + W * (w a * M_low a) := by
      intro a
      unfold tailEscapeScaled
      rw [Int.mul_add, Int.mul_sub]
      have h1 : w a * T_sum = T_sum * w a := Int.mul_comm _ _
      have h2 : w a * (W * M_low a) = W * (w a * M_low a) := by
        rw [← Int.mul_assoc, Int.mul_comm (w a) W, Int.mul_assoc]
      have h3 : w a * M_low_sum = M_low_sum * w a := Int.mul_comm _ _
      rw [Int.sub_mul]
      omega
    rw [sumRange_congr (fun a _ => h_expand a)]
    rw [sumRange_add, sumRange_mul_left, sumRange_mul_left, hW, hM_sum]
    rw [Int.sub_mul]
    have hcm : M_low_sum * W = W * M_low_sum := Int.mul_comm _ _
    have hct : T_sum * W = W * T_sum := Int.mul_comm _ _
    omega
  · intro a
    unfold tailEscapeScaled
    omega
  · exact sumRange_nonneg (fun a ha => Int.mul_nonneg (hw_nn a ha) (int_sq_nonneg (v_lin a)))
  · have hle : (M_low_sum - T_sum) * (M_low_sum - T_sum) ≤ (M_low_sum - T_sum) * (W * C) :=
      Int.mul_le_mul_of_nonneg_left hmean_hi hmean_lo
    rw [Int.mul_comm (W * C) (M_low_sum - T_sum)]
    exact hle
  · exact int_sq_nonneg _
  · intro a ha
    have hp : 0 ≤ 2 * D * D - P a := by have := hP a ha; omega
    exact Int.mul_nonneg hp hmean_lo

/-- Theorem 13 (Quantitative Smoothing + A-Priori Truncation Error Bound Barrier at M <= 32, `axioms = []`):
    Proves purely over `Int` using rational bounds `31415/10^4 < pi < 31416/10^4` that the
    worst-case a-priori Fourier truncation error bound `(3/4) * (8 / (pi * (M + 1) * delta))^4`
    satisfies:
      - `R_trunc_bd(24, 0.32) > 7600 / 10^6 > 33 * (224 / 10^6)`
      - `R_trunc_bd(32, 0.32) > 2500 / 10^6 > 11 * (224 / 10^6)`
      - `R_trunc_bd(24, 0.40) > 3100 / 10^6 > 13 * (224 / 10^6)`
      - `R_trunc_bd(32, 0.40) > 1000 / 10^6 >  4 * (224 / 10^6)`
      - `R_trunc_bd(32, 0.50) > 425 / 10^6` (plus `26846 / 10^9` smoothing bound `> 451.8 / 10^6 > 2 * 224 / 10^6`)
      - `R_trunc_bd(128, 0.32) < 11 / 10^6`. -/
theorem theorem13_smoothing_truncation_barrier :
    let gap_num : Int := 224
    let pi_hi : Int := 31416
    let pi_lo : Int := 31415
    (3 * 4096 * (10 ^ 30 : Int) > 4 * 7600 * (pi_hi * 25 * 32) ^ 4) ∧
    (7600 > 33 * gap_num) ∧
    (3 * 4096 * (10 ^ 30 : Int) > 4 * 2500 * (pi_hi * 33 * 32) ^ 4) ∧
    (2500 > 11 * gap_num) ∧
    (3 * 4096 * (10 ^ 30 : Int) > 4 * 3100 * (pi_hi * 25 * 40) ^ 4) ∧
    (3100 > 13 * gap_num) ∧
    (3 * 4096 * (10 ^ 30 : Int) > 4 * 1000 * (pi_hi * 33 * 40) ^ 4) ∧
    (1000 > 4 * gap_num) ∧
    (3 * 4096 * (10 ^ 30 : Int) > 4 * 425 * (pi_hi * 33 * 50) ^ 4) ∧
    (425000 + 26846 > 2 * 224000) ∧
    (3 * 4096 * (10 ^ 30 : Int) < 4 * 11 * (pi_lo * 129 * 32) ^ 4) := by
  decide

/-! ### Pillar 4: DG-1 Piecewise-Linear Cubic Bernstein & de Casteljau Soundness (Part A) -/

/-- Theorem 14 (DG-1 Admissibility Diamond Equivalence & Exact Integer Cubic Continuity):
    Establishes both the affine `(L, R) <-> (a, s)` box admissibility equivalence and the
    exact integer cubic continuity identity `C0 + C1 + C2 + C3 = 3 * ab1 - ss1`. -/
theorem theorem14_dg1_admissibility_and_cubic_continuity
    (L R D ab0 ab1 asb0 asb1 ss0 ss1 : Int) :
    ((0 ≤ L ∧ L ≤ D ∧ 0 ≤ R ∧ R ≤ D) ↔
     (0 ≤ L + R ∧ L + R ≤ 2 * D ∧
       -(L + R) ≤ R - L ∧ R - L ≤ L + R ∧
       -(2 * D - (L + R)) ≤ R - L ∧ R - L ≤ 2 * D - (L + R))) ∧
    ((3 * ab0 - ss0) +
     (3 * (ab1 - ab0 + asb1 - asb0 + ss0 + ss1)) +
     (3 * (asb0 - asb1) - 6 * ss1) +
     (2 * (ss1 - ss0)) = 3 * ab1 - ss1) := by
  refine ⟨?_, by omega⟩
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Homogenized cubic Bernstein polynomial `B(u, v) = b0 u^3 + 3 b1 u^2 v + 3 b2 u v^2 + b3 v^3`. -/
def bern3 (b0 b1 b2 b3 u v : Int) : Int :=
  b0 * u * u * u + 3 * b1 * u * u * v + 3 * b2 * u * v * v + b3 * v * v * v

/-- Nonnegativity of `bern3` when all four Bernstein coefficients and `(u, v)` are nonnegative. -/
theorem bern3_nonneg {b0 b1 b2 b3 u v : Int}
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ bern3 b0 b1 b2 b3 u v := by
  unfold bern3
  have t0 : 0 ≤ b0 * u * u * u := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb0 hu) hu) hu
  have t1 : 0 ≤ 3 * b1 * u * u * v :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) hb1) hu) hu) hv
  have t2 : 0 ≤ 3 * b2 * u * v * v :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) hb2) hu) hv) hv
  have t3 : 0 ≤ b3 * v * v * v := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hb3 hv) hv) hv
  omega

/-- Theorem 15 (Constructive Cubic Bernstein & Integer de Casteljau Bisection Soundness):
    1. Nonnegative converted Bernstein coefficients imply `d0*D^3 + d1*t*D^2 + d2*t^2*D + d3*t^3 >= 0`
       for every `0 <= t <= D`.
    2. Exact integer de Casteljau split identities for both dyadic children. -/
theorem theorem15_cubic_bernstein_and_de_casteljau_soundness
    (d0 d1 d2 d3 D t : Int)
    (ht0 : 0 ≤ t) (htD : t ≤ D)
    (hb0 : 0 ≤ 3 * d0)
    (hb1 : 0 ≤ 3 * d0 + d1)
    (hb2 : 0 ≤ 3 * d0 + 2 * d1 + d2)
    (hb3 : 0 ≤ 3 * (d0 + d1 + d2 + d3))
    (b0 b1 b2 b3 : Int) :
    (0 ≤ d0 * D * D * D + d1 * t * D * D + d2 * t * t * D + d3 * t * t * t) ∧
    (let mid := b0 + 3 * b1 + 3 * b2 + b3
     (∀ u v : Int,
       bern3 (8 * b0) (4 * (b0 + b1)) (2 * (b0 + 2 * b1 + b2)) mid u v =
       bern3 b0 b1 b2 b3 (2 * u + v) v) ∧
     (∀ u v : Int,
       bern3 mid (2 * (b1 + 2 * b2 + b3)) (4 * (b2 + b3)) (8 * b3) u v =
       bern3 b0 b1 b2 b3 u (u + 2 * v))) := by
  constructor
  · let u : Int := D - t
    have hu : 0 ≤ u := by omega
    have hD : D = u + t := by omega
    have hbern_nn : 0 ≤ bern3 (3 * d0) (3 * d0 + d1) (3 * d0 + 2 * d1 + d2) (3 * (d0 + d1 + d2 + d3)) u t :=
      bern3_nonneg hb0 hb1 hb2 hb3 hu ht0
    have hid :
        3 * (d0 * (u + t) * (u + t) * (u + t) +
             d1 * t * (u + t) * (u + t) +
             d2 * t * t * (u + t) +
             d3 * t * t * t) =
        bern3 (3 * d0) (3 * d0 + d1) (3 * d0 + 2 * d1 + d2) (3 * (d0 + d1 + d2 + d3)) u t := by
      unfold bern3
      have e0 : d0 * (u + t) * (u + t) * (u + t) =
          d0 * (u * u * u) + 3 * (d0 * (u * u * t)) + 3 * (d0 * (u * t * t)) + d0 * (t * t * t) := by
        have ha : d0 * (u + t) * (u + t) * (u + t) = d0 * ((u + t) * (u + t) * (u + t)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
        rw [ha, cube_add_int u t, Int.mul_add, Int.mul_add, Int.mul_add]
        have m1 : d0 * (3 * (u * u * t)) = 3 * (d0 * (u * u * t)) := by
          rw [← Int.mul_assoc d0 3, Int.mul_comm d0 3, Int.mul_assoc 3 d0]
        have m2 : d0 * (3 * (u * t * t)) = 3 * (d0 * (u * t * t)) := by
          rw [← Int.mul_assoc d0 3, Int.mul_comm d0 3, Int.mul_assoc 3 d0]
        rw [m1, m2]
      have e1 : d1 * t * (u + t) * (u + t) =
          d1 * (u * u * t) + 2 * (d1 * (u * t * t)) + d1 * (t * t * t) := by
        have ha : d1 * t * (u + t) * (u + t) = (d1 * t) * ((u + t) * (u + t)) := by rw [Int.mul_assoc]
        rw [ha, sq_add_int u t, Int.mul_add, Int.mul_add]
        have k1 : d1 * t * (u * u) = d1 * (u * u * t) := by
          rw [Int.mul_assoc d1 t (u * u), Int.mul_comm t (u * u)]
        have k2 : d1 * t * (2 * (u * t)) = 2 * (d1 * (u * t * t)) := by
          have p : t * (2 * (u * t)) = 2 * (u * t * t) := by
            rw [← Int.mul_assoc t 2, Int.mul_comm t 2, Int.mul_assoc 2 t, Int.mul_comm t (u * t), Int.mul_assoc u t t]
          rw [Int.mul_assoc d1 t, p, ← Int.mul_assoc d1 2, Int.mul_comm d1 2, Int.mul_assoc 2 d1]
        have k3 : d1 * t * (t * t) = d1 * (t * t * t) := by
          rw [Int.mul_assoc d1 t (t * t), ← Int.mul_assoc t t t]
        rw [k1, k2, k3]
      have e2 : d2 * t * t * (u + t) = d2 * (u * t * t) + d2 * (t * t * t) := by
        rw [Int.mul_add]
        have k1 : d2 * t * t * u = d2 * (u * t * t) := by
          rw [Int.mul_assoc d2 t t, Int.mul_assoc d2 (t * t) u, Int.mul_comm (t * t) u, ← Int.mul_assoc u t t]
        have k2 : d2 * t * t * t = d2 * (t * t * t) := by
          rw [Int.mul_assoc d2 t t, Int.mul_assoc d2 (t * t) t]
        rw [k1, k2]
      have e3 : d3 * t * t * t = d3 * (t * t * t) := by
        rw [Int.mul_assoc d3 t t, Int.mul_assoc d3 (t * t) t]
      have r0 : 3 * d0 * u * u * u = 3 * (d0 * (u * u * u)) := by
        rw [Int.mul_assoc 3 d0 u, Int.mul_assoc 3 (d0 * u) u, Int.mul_assoc 3 (d0 * u * u) u,
            Int.mul_assoc d0 u u, Int.mul_assoc d0 (u * u) u]
      have r1 : 3 * (3 * d0 + d1) * u * u * t = 9 * (d0 * (u * u * t)) + 3 * (d1 * (u * u * t)) := by
        have s : 3 * (3 * d0 + d1) * u * u * t = (9 * d0 + 3 * d1) * (u * u * t) := by
          have h9 : 3 * (3 * d0 + d1) = 9 * d0 + 3 * d1 := by omega
          rw [h9, Int.mul_assoc _ u u, Int.mul_assoc _ (u * u) t]
        rw [s, Int.add_mul, Int.mul_assoc 9 d0, Int.mul_assoc 3 d1]
      have r2 : 3 * (3 * d0 + 2 * d1 + d2) * u * t * t =
          9 * (d0 * (u * t * t)) + 6 * (d1 * (u * t * t)) + 3 * (d2 * (u * t * t)) := by
        have s : 3 * (3 * d0 + 2 * d1 + d2) * u * t * t = (9 * d0 + 6 * d1 + 3 * d2) * (u * t * t) := by
          have h9 : 3 * (3 * d0 + 2 * d1 + d2) = 9 * d0 + 6 * d1 + 3 * d2 := by omega
          rw [h9, Int.mul_assoc _ u t, Int.mul_assoc _ (u * t) t]
        rw [s, Int.add_mul, Int.add_mul, Int.mul_assoc 9 d0, Int.mul_assoc 6 d1, Int.mul_assoc 3 d2]
      have r3 : 3 * (d0 + d1 + d2 + d3) * t * t * t =
          3 * (d0 * (t * t * t)) + 3 * (d1 * (t * t * t)) + 3 * (d2 * (t * t * t)) + 3 * (d3 * (t * t * t)) := by
        have s : 3 * (d0 + d1 + d2 + d3) * t * t * t = (3 * d0 + 3 * d1 + 3 * d2 + 3 * d3) * (t * t * t) := by
          have h3 : 3 * (d0 + d1 + d2 + d3) = 3 * d0 + 3 * d1 + 3 * d2 + 3 * d3 := by omega
          rw [h3, Int.mul_assoc _ t t, Int.mul_assoc _ t (t * t), ← Int.mul_assoc t t t]
        rw [s, Int.add_mul, Int.add_mul, Int.add_mul,
            Int.mul_assoc 3 d0, Int.mul_assoc 3 d1, Int.mul_assoc 3 d2, Int.mul_assoc 3 d3]
      rw [e0, e1, e2, e3, r0, r1, r2, r3]
      omega
    rw [hD]
    omega
  · dsimp only
    constructor
    · intro u v
      unfold bern3
      have h2u3 : (2 * u + v) * (2 * u + v) * (2 * u + v) =
          8 * (u * u * u) + 12 * (u * u * v) + 6 * (u * v * v) + v * v * v := by
        rw [cube_add_int (2 * u) v]
        have a1 : (2 * u) * (2 * u) * (2 * u) = 8 * (u * u * u) := by
          have p1 : 2 * u * (2 * u) = 4 * (u * u) := by
            rw [Int.mul_assoc 2 u (2 * u), ← Int.mul_assoc u 2 u, Int.mul_comm u 2, Int.mul_assoc 2 u u, ← Int.mul_assoc 2 2]; omega
          rw [p1, Int.mul_assoc 4 (u * u) (2 * u), ← Int.mul_assoc (u * u) 2 u, Int.mul_comm (u * u) 2, Int.mul_assoc 2 (u * u) u, ← Int.mul_assoc 4 2]; omega
        have a2 : 3 * ((2 * u) * (2 * u) * v) = 12 * (u * u * v) := by
          have p1 : 2 * u * (2 * u) = 4 * (u * u) := by
            rw [Int.mul_assoc 2 u (2 * u), ← Int.mul_assoc u 2 u, Int.mul_comm u 2, Int.mul_assoc 2 u u, ← Int.mul_assoc 2 2]; omega
          rw [p1, Int.mul_assoc 4 (u * u) v, ← Int.mul_assoc 3 4]; omega
        have a3 : 3 * (2 * u * v * v) = 6 * (u * v * v) := by
          rw [Int.mul_assoc 2 u v, Int.mul_assoc 2 (u * v) v, ← Int.mul_assoc 3 2]; omega
        rw [a1, a2, a3]
      have h2u2 : (2 * u + v) * (2 * u + v) = 4 * (u * u) + 4 * (u * v) + v * v := by
        rw [sq_add_int (2 * u) v]
        have a1 : 2 * u * (2 * u) = 4 * (u * u) := by
          rw [Int.mul_assoc 2 u (2 * u), ← Int.mul_assoc u 2 u, Int.mul_comm u 2, Int.mul_assoc 2 u u, ← Int.mul_assoc 2 2]; omega
        have a2 : 2 * (2 * u * v) = 4 * (u * v) := by
          rw [Int.mul_assoc 2 u v, ← Int.mul_assoc 2 2]; omega
        rw [a1, a2]
      have rhs0 : b0 * (2 * u + v) * (2 * u + v) * (2 * u + v) =
          8 * (b0 * (u * u * u)) + 12 * (b0 * (u * u * v)) + 6 * (b0 * (u * v * v)) + b0 * (v * v * v) := by
        have ha : b0 * (2 * u + v) * (2 * u + v) * (2 * u + v) =
            b0 * ((2 * u + v) * (2 * u + v) * (2 * u + v)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
        rw [ha, h2u3, Int.mul_add, Int.mul_add, Int.mul_add]
        have m8 : b0 * (8 * (u * u * u)) = 8 * (b0 * (u * u * u)) := by
          rw [← Int.mul_assoc b0 8, Int.mul_comm b0 8, Int.mul_assoc 8 b0]
        have m12 : b0 * (12 * (u * u * v)) = 12 * (b0 * (u * u * v)) := by
          rw [← Int.mul_assoc b0 12, Int.mul_comm b0 12, Int.mul_assoc 12 b0]
        have m6 : b0 * (6 * (u * v * v)) = 6 * (b0 * (u * v * v)) := by
          rw [← Int.mul_assoc b0 6, Int.mul_comm b0 6, Int.mul_assoc 6 b0]
        rw [m8, m12, m6]
      have rhs1 : 3 * b1 * (2 * u + v) * (2 * u + v) * v =
          12 * (b1 * (u * u * v)) + 12 * (b1 * (u * v * v)) + 3 * (b1 * (v * v * v)) := by
        have ha : 3 * b1 * (2 * u + v) * (2 * u + v) * v =
            (3 * b1) * ((2 * u + v) * (2 * u + v)) * v := by rw [Int.mul_assoc (3 * b1)]
        rw [ha, h2u2, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
        have k1 : 3 * b1 * (4 * (u * u)) * v = 12 * (b1 * (u * u * v)) := by
          rw [Int.mul_assoc 3 b1, ← Int.mul_assoc b1 4, Int.mul_comm b1 4, Int.mul_assoc 4 b1,
              ← Int.mul_assoc 3 4, Int.mul_assoc (3 * 4), Int.mul_assoc b1 (u * u) v]; omega
        have k2 : 3 * b1 * (4 * (u * v)) * v = 12 * (b1 * (u * v * v)) := by
          rw [Int.mul_assoc 3 b1, ← Int.mul_assoc b1 4, Int.mul_comm b1 4, Int.mul_assoc 4 b1,
              ← Int.mul_assoc 3 4, Int.mul_assoc (3 * 4), Int.mul_assoc b1 (u * v) v]; omega
        have k3 : 3 * b1 * (v * v) * v = 3 * (b1 * (v * v * v)) := by
          rw [Int.mul_assoc 3 b1, Int.mul_assoc 3 (b1 * (v * v)) v, Int.mul_assoc b1 (v * v) v]
        rw [k1, k2, k3]
      have rhs2 : 3 * b2 * (2 * u + v) * v * v =
          6 * (b2 * (u * v * v)) + 3 * (b2 * (v * v * v)) := by
        rw [Int.mul_add, Int.add_mul, Int.add_mul]
        have k1 : 3 * b2 * (2 * u) * v * v = 6 * (b2 * (u * v * v)) := by
          rw [Int.mul_assoc 3 b2, ← Int.mul_assoc b2 2, Int.mul_comm b2 2, Int.mul_assoc 2 b2,
              ← Int.mul_assoc 3 2, Int.mul_assoc (3 * 2), Int.mul_assoc (3 * 2),
              Int.mul_assoc b2 u v, Int.mul_assoc b2 (u * v) v]; omega
        have k2 : 3 * b2 * v * v * v = 3 * (b2 * (v * v * v)) := by
          rw [Int.mul_assoc 3 b2, Int.mul_assoc 3 _ v, Int.mul_assoc 3 _ v,
              Int.mul_assoc b2 v v, Int.mul_assoc b2 (v * v) v]
        rw [k1, k2]
      have rhs3 : b3 * v * v * v = b3 * (v * v * v) := by
        rw [Int.mul_assoc b3 v v, Int.mul_assoc b3 (v * v) v]
      have lhs0 : 8 * b0 * u * u * u = 8 * (b0 * (u * u * u)) := by
        rw [Int.mul_assoc 8 b0, Int.mul_assoc 8 _ u, Int.mul_assoc 8 _ u,
            Int.mul_assoc b0 u u, Int.mul_assoc b0 (u * u) u]
      have lhs1 : 3 * (4 * (b0 + b1)) * u * u * v = 12 * (b0 * (u * u * v)) + 12 * (b1 * (u * u * v)) := by
        have s : 3 * (4 * (b0 + b1)) * u * u * v = (12 * b0 + 12 * b1) * (u * u * v) := by
          have h12 : 3 * (4 * (b0 + b1)) = 12 * b0 + 12 * b1 := by omega
          rw [h12, Int.mul_assoc _ u u, Int.mul_assoc _ (u * u) v]
        rw [s, Int.add_mul, Int.mul_assoc 12 b0, Int.mul_assoc 12 b1]
      have lhs2 : 3 * (2 * (b0 + 2 * b1 + b2)) * u * v * v =
          6 * (b0 * (u * v * v)) + 12 * (b1 * (u * v * v)) + 6 * (b2 * (u * v * v)) := by
        have s : 3 * (2 * (b0 + 2 * b1 + b2)) * u * v * v = (6 * b0 + 12 * b1 + 6 * b2) * (u * v * v) := by
          have h6 : 3 * (2 * (b0 + 2 * b1 + b2)) = 6 * b0 + 12 * b1 + 6 * b2 := by omega
          rw [h6, Int.mul_assoc _ u v, Int.mul_assoc _ (u * v) v]
        rw [s, Int.add_mul, Int.add_mul, Int.mul_assoc 6 b0, Int.mul_assoc 12 b1, Int.mul_assoc 6 b2]
      have lhs3 : (b0 + 3 * b1 + 3 * b2 + b3) * v * v * v =
          b0 * (v * v * v) + 3 * (b1 * (v * v * v)) + 3 * (b2 * (v * v * v)) + b3 * (v * v * v) := by
        have s : (b0 + 3 * b1 + 3 * b2 + b3) * v * v * v = (b0 + 3 * b1 + 3 * b2 + b3) * (v * v * v) := by
          rw [Int.mul_assoc _ v v, Int.mul_assoc _ v (v * v), ← Int.mul_assoc v v v]
        rw [s, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_assoc 3 b1, Int.mul_assoc 3 b2]
      rw [rhs0, rhs1, rhs2, rhs3, lhs0, lhs1, lhs2, lhs3]
      omega
    · intro u v
      unfold bern3
      have h2v3 : (u + 2 * v) * (u + 2 * v) * (u + 2 * v) =
          u * u * u + 6 * (u * u * v) + 12 * (u * v * v) + 8 * (v * v * v) := by
        rw [cube_add_int u (2 * v)]
        have a1 : 3 * (u * u * (2 * v)) = 6 * (u * u * v) := by
          rw [← Int.mul_assoc (u * u) 2 v, Int.mul_comm (u * u) 2, Int.mul_assoc 2 (u * u) v, ← Int.mul_assoc 3 2]; omega
        have a2 : 3 * (u * (2 * v) * (2 * v)) = 12 * (u * v * v) := by
          have p1 : u * (2 * v) * (2 * v) = 4 * (u * v * v) := by
            rw [Int.mul_assoc u (2 * v) (2 * v), Int.mul_assoc 2 v (2 * v), ← Int.mul_assoc v 2 v, Int.mul_comm v 2,
                Int.mul_assoc 2 v v, ← Int.mul_assoc 2 2, ← Int.mul_assoc u (2 * 2), Int.mul_comm u (2 * 2),
                Int.mul_assoc (2 * 2) u, ← Int.mul_assoc u v v]; omega
          rw [p1, ← Int.mul_assoc 3 4]; omega
        have a3 : (2 * v) * (2 * v) * (2 * v) = 8 * (v * v * v) := by
          have p1 : 2 * v * (2 * v) = 4 * (v * v) := by
            rw [Int.mul_assoc 2 v (2 * v), ← Int.mul_assoc v 2 v, Int.mul_comm v 2, Int.mul_assoc 2 v v, ← Int.mul_assoc 2 2]; omega
          rw [p1, Int.mul_assoc 4 (v * v) (2 * v), ← Int.mul_assoc (v * v) 2 v, Int.mul_comm (v * v) 2,
              Int.mul_assoc 2 (v * v) v, ← Int.mul_assoc 4 2]; omega
        rw [a1, a2, a3]
      have h2v2 : (u + 2 * v) * (u + 2 * v) = u * u + 4 * (u * v) + 4 * (v * v) := by
        rw [sq_add_int u (2 * v)]
        have a1 : 2 * (u * (2 * v)) = 4 * (u * v) := by
          rw [← Int.mul_assoc u 2 v, Int.mul_comm u 2, Int.mul_assoc 2 u v, ← Int.mul_assoc 2 2]; omega
        have a2 : 2 * v * (2 * v) = 4 * (v * v) := by
          rw [Int.mul_assoc 2 v (2 * v), ← Int.mul_assoc v 2 v, Int.mul_comm v 2, Int.mul_assoc 2 v v, ← Int.mul_assoc 2 2]; omega
        rw [a1, a2]
      have rhs0 : b0 * u * u * u = b0 * (u * u * u) := by
        rw [Int.mul_assoc b0 u u, Int.mul_assoc b0 (u * u) u]
      have rhs1 : 3 * b1 * u * u * (u + 2 * v) =
          3 * (b1 * (u * u * u)) + 6 * (b1 * (u * u * v)) := by
        rw [Int.mul_add]
        have k1 : 3 * b1 * u * u * u = 3 * (b1 * (u * u * u)) := by
          rw [Int.mul_assoc 3 b1, Int.mul_assoc 3 _ u, Int.mul_assoc 3 _ u,
              Int.mul_assoc b1 u u, Int.mul_assoc b1 (u * u) u]
        have k2 : 3 * b1 * u * u * (2 * v) = 6 * (b1 * (u * u * v)) := by
          rw [Int.mul_assoc 3 b1, Int.mul_assoc 3 _ u, Int.mul_assoc 3 _ (2 * v),
              Int.mul_assoc b1 u u, ← Int.mul_assoc (b1 * (u * u)) 2 v,
              Int.mul_comm (b1 * (u * u)) 2, Int.mul_assoc 2 (b1 * (u * u)) v,
              ← Int.mul_assoc 3 2, Int.mul_assoc b1 (u * u) v]; omega
        rw [k1, k2]
      have rhs2 : 3 * b2 * u * (u + 2 * v) * (u + 2 * v) =
          3 * (b2 * (u * u * u)) + 12 * (b2 * (u * u * v)) + 12 * (b2 * (u * v * v)) := by
        have ha : 3 * b2 * u * (u + 2 * v) * (u + 2 * v) =
            (3 * b2 * u) * ((u + 2 * v) * (u + 2 * v)) := by rw [Int.mul_assoc (3 * b2 * u)]
        rw [ha, h2v2, Int.mul_add, Int.mul_add]
        have k1 : 3 * b2 * u * (u * u) = 3 * (b2 * (u * u * u)) := by
          rw [Int.mul_assoc 3 b2, Int.mul_assoc 3 _ (u * u), Int.mul_assoc b2 u (u * u), ← Int.mul_assoc u u u]
        have k2 : 3 * b2 * u * (4 * (u * v)) = 12 * (b2 * (u * u * v)) := by
          rw [Int.mul_assoc 3 b2, Int.mul_assoc 3 _ (4 * (u * v)),
              ← Int.mul_assoc (b2 * u) 4 (u * v), Int.mul_comm (b2 * u) 4,
              Int.mul_assoc 4 (b2 * u) (u * v), ← Int.mul_assoc 3 4,
              Int.mul_assoc b2 u (u * v), ← Int.mul_assoc u u v]; omega
        have k3 : 3 * b2 * u * (4 * (v * v)) = 12 * (b2 * (u * v * v)) := by
          rw [Int.mul_assoc 3 b2, Int.mul_assoc 3 _ (4 * (v * v)),
              ← Int.mul_assoc (b2 * u) 4 (v * v), Int.mul_comm (b2 * u) 4,
              Int.mul_assoc 4 (b2 * u) (v * v), ← Int.mul_assoc 3 4,
              Int.mul_assoc b2 u (v * v), ← Int.mul_assoc u v v]; omega
        rw [k1, k2, k3]
      have rhs3 : b3 * (u + 2 * v) * (u + 2 * v) * (u + 2 * v) =
          b3 * (u * u * u) + 6 * (b3 * (u * u * v)) + 12 * (b3 * (u * v * v)) + 8 * (b3 * (v * v * v)) := by
        have ha : b3 * (u + 2 * v) * (u + 2 * v) * (u + 2 * v) =
            b3 * ((u + 2 * v) * (u + 2 * v) * (u + 2 * v)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
        rw [ha, h2v3, Int.mul_add, Int.mul_add, Int.mul_add]
        have m6 : b3 * (6 * (u * u * v)) = 6 * (b3 * (u * u * v)) := by
          rw [← Int.mul_assoc b3 6, Int.mul_comm b3 6, Int.mul_assoc 6 b3]
        have m12 : b3 * (12 * (u * v * v)) = 12 * (b3 * (u * v * v)) := by
          rw [← Int.mul_assoc b3 12, Int.mul_comm b3 12, Int.mul_assoc 12 b3]
        have m8 : b3 * (8 * (v * v * v)) = 8 * (b3 * (v * v * v)) := by
          rw [← Int.mul_assoc b3 8, Int.mul_comm b3 8, Int.mul_assoc 8 b3]
        rw [m6, m12, m8]
      have lhs0 : (b0 + 3 * b1 + 3 * b2 + b3) * u * u * u =
          b0 * (u * u * u) + 3 * (b1 * (u * u * u)) + 3 * (b2 * (u * u * u)) + b3 * (u * u * u) := by
        have s : (b0 + 3 * b1 + 3 * b2 + b3) * u * u * u = (b0 + 3 * b1 + 3 * b2 + b3) * (u * u * u) := by
          rw [Int.mul_assoc _ u u, Int.mul_assoc _ u (u * u), ← Int.mul_assoc u u u]
        rw [s, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_assoc 3 b1, Int.mul_assoc 3 b2]
      have lhs1 : 3 * (2 * (b1 + 2 * b2 + b3)) * u * u * v =
          6 * (b1 * (u * u * v)) + 12 * (b2 * (u * u * v)) + 6 * (b3 * (u * u * v)) := by
        have s : 3 * (2 * (b1 + 2 * b2 + b3)) * u * u * v = (6 * b1 + 12 * b2 + 6 * b3) * (u * u * v) := by
          have h6 : 3 * (2 * (b1 + 2 * b2 + b3)) = 6 * b1 + 12 * b2 + 6 * b3 := by omega
          rw [h6, Int.mul_assoc _ u u, Int.mul_assoc _ (u * u) v]
        rw [s, Int.add_mul, Int.add_mul, Int.mul_assoc 6 b1, Int.mul_assoc 12 b2, Int.mul_assoc 6 b3]
      have lhs2 : 3 * (4 * (b2 + b3)) * u * v * v =
          12 * (b2 * (u * v * v)) + 12 * (b3 * (u * v * v)) := by
        have s : 3 * (4 * (b2 + b3)) * u * v * v = (12 * b2 + 12 * b3) * (u * v * v) := by
          have h12 : 3 * (4 * (b2 + b3)) = 12 * b2 + 12 * b3 := by omega
          rw [h12, Int.mul_assoc _ u v, Int.mul_assoc _ (u * v) v]
        rw [s, Int.add_mul, Int.mul_assoc 12 b2, Int.mul_assoc 12 b3]
      have lhs3 : 8 * b3 * v * v * v = 8 * (b3 * (v * v * v)) := by
        rw [Int.mul_assoc 8 b3, Int.mul_assoc 8 _ v, Int.mul_assoc 8 _ v,
            Int.mul_assoc b3 v v, Int.mul_assoc b3 (v * v) v]
      rw [rhs0, rhs1, rhs2, rhs3, lhs0, lhs1, lhs2, lhs3]
      omega

/-! ### Part B: Concrete Zero-Axiom Rational & Cover Arithmetic (`axioms = []`)

Note: These definitions store frozen integer/rational scalars extracted from `data/*.json`.
Full matrix Cholesky-Gershgorin, mixture autocorrelation, Fourier Gram/Parseval, and NTT+CRT
Bernstein interval replays are executed independently on the full JSON payloads by `scripts/verify_bundle.py`. -/

-- 17-leaf gap-free integer-scaled (x10000) partition of [0, 1] matching `data/cert_global_e36_sandwich_n240.json`
def e36Cover17 : List (Int × Int) :=
  [(0, 15), (15, 30), (30, 60), (60, 100), (100, 160), (160, 260),
   (260, 420), (420, 650), (650, 950), (950, 1400), (1400, 2000),
   (2000, 2800), (2800, 3800), (3800, 5000), (5000, 6500),
   (6500, 8200), (8200, 10000)]

-- Reference lower-bound benchmarks (10^20 scale for uniform exact integer comparisons)
def moser1959Lb20    : Int := 35639300000000000000 -- Cited Moser (1959) LB sqrt(4 - sqrt(15)) ~ 0.356393
def white2022Lb20    : Int := 37900500000000000000 -- Cited White (2022) LB
def price2026Lb20    : Int := 38055470000000000000 -- Cited Price (2026) LB
def pr420Lb20        : Int := 38059129000000000000 -- Cited Kirschenman open PR #420 LB
def gcyP41V1Lb20     : Int := 38060033218500000000 -- Cited gcy-p41 v1 LB
def gcyP41V2Lb20     : Int := 38062340271687300000 -- Cited gcy-p41-erdos36-v2 LB (10.5281/zenodo.24592093)
def pr443Lb20        : Int := 38062923044300000000 -- Cited Samar open PR #443 LB (21-leaf WLOG c1 >= 0 + RLT + metric-triangle SDP)
def shor256Ub20      : Int := 38063095300000000000 -- Discrete Clarabel EvenDisc(256) primal UB diagnostic (`COMPUTED`, `data/phase1a_exact_clarabel_shor_ladder.json`)
def e36Jf2bLb20      : Int := 38063161889244537717 -- Prior unpublished 17-leaf Round-2 workspace baseline (`E36-JF2B`)
def sandwichLb20     : Int := 38063177492070689062 -- Present global 20-dec floor (`data/cert_global_e36_sandwich_n240.json`)
def leaf1Lb20        : Int := 38063804094418424000 -- Leaf 1 [0.0015, 0.003] floor
def outerLeaf3Lb20   : Int := 38088431785191720000 -- Outer Leaf 3 [0.006, 0.010] floor

-- Purely-even 91-atom ceiling and Self-Weighted Rayleigh constants (`data/cert_deepest_even_minimax_ceiling.json`)
def deepEvenNum      : Int := 12180591388203622233316350129
def deepEvenDen      : Int := 32000000000000000000000000000
def deepEvenCeil16   : Int := 3806434808813632
def deepRayNum       : Int := 2813611108936634961387234639625163445805926191903
def deepRayDen       : Int := 7016020632550326642351841648992000000000000000000
def deepRayFloor16   : Int := 4010266298082259

-- Purely-even 4D and 3D champion-pinned n=192 ceilings (`data/cert_even_4d_champion_n192.json`, `data/cert_even_3d_champion_n192.json`)
def ch4dNum          : Int := 4021150975849744623075422654629887544830288511521962715914616321602317941681840673823610684937023864329205647681223307626811294120283
def ch4dDen          : Int := 10560253860967262396910537358538579227224761907096141781171305049208528508532583051405978384283033600000000000000000000000000000000000
def ch4dCeil16       : Int := 3807816581675840
def ch4dRayNum       : Int := 35730512663057124424272049841623164979263127426744829069616187465698670130862566556340254939280537094124303698891791725321001281601195406392336157317901274141579318977895384870525250383882157694352466313490193777635205369051578427365754222048163950057161783382411
def ch4dRayDen       : Int := 87062982492853793009453075977924865208232599695160312540514146995349255645279463710590494438854358581347089455129413813482891006034355895723785168594124466295918659418703191628043920261647053883654714107242170028021088240235957504370936320000000000000000000000000
def ch4dRayFloor16   : Int := 4103984453552336

def ch3dNum          : Int := 69228362363106602801498316194630736008832070312352009001259825940314401750857803010084271945385575106556843071263855257
def ch3dDen          : Int := 181803930200345881120643182803326318628175131682567661473189831080091212917184968162304000000000000000000000000000000000
def ch3dCeil16       : Int := 3807858404756032
def ch3dRayNum       : Int := 549951262776708378126402013524844876621849365526422415618931188307378490842771494146247495963215343865681836522574459483732227280456631642115436840313793470151731671083057143147218141066933281511938505625511295599305211689022593627631
def ch3dRayDen       : Int := 1351317581622640151919283477323212428137398596790668598904084494161954572016378386793745023952801751925556755924398270000362251070123244811069130344550248938205834366704154497447842114716068194125033650472985088000000000000000000000000
def ch3dRayFloor16   : Int := 4069741045745411

-- Upper-bound benchmarks (exact rationals for DG-1(18,816) and Step(75,264) + external baselines)
def pr429N75264Ub16  : Int := 3808556354299993     -- Cited external open PR #429 N=75,264 (10^16 scale)
def ubStep75264Num   : Int := 238872654541700319568272254296687458487450949911
def ubStep75264Den   : Int := 627200000000000000000000000000000000000000000000
def ubDg118816Num    : Int := 143323592725020197845358744477676411170808257
def ubDg118816Den    : Int := 376320000000000000000000000000000000000000000
def immUb37632Num    : Int := 143323592725020210623456116486537663483
def immUb37632Den    : Int := 376320000000000000000000000000000000000  -- Prior unpublished Step(37,632) baseline (`E36-IMMORTALITY`)
def exactUb18816Num  : Int := 119436327270850231798021568928727433157539447473
def exactUb18816Den  : Int := 313600000000000000000000000000000000000000000000 -- Prior unpublished Step(18,816) baseline (`E36-EXACT`)
def exactUb20        : Int := 38085563543000711671 -- Prior unpublished Step(18,816) 20-dec UB (gap denominator for 94.70%)
def pr429N37632Lb20  : Int := 38085563543000926425 -- Cited external open PR #429 N=37,632 (10^20 scale)
def gcyP41V2Ub16     : Int := 3808716222921195     -- Cited gcy-p41-erdos36-v2 PWL600 16-dec UB (10.5281/zenodo.24592093)
def haugland2016Ub16 : Int := 3809260000000000     -- Cited Haugland (2016, arXiv:1609.08000) 15-step UB (10^16 scale)

/-- Theorem 16 (Concrete 17-Leaf Cover & Tightened Global Lower-Bound Ordering, `axioms = []` modulo `propext`):
    Checks gap-free covering on `e36Cover17` and exact integer orderings placing
    `sandwichLb20 = 38063177492070689062 / 10^20` strictly above Moser (1959), White (2022),
    Price (2026), Kirschenman open PR #420, `gcy-p41` v1/v2, Samar open PR #443 (`+2.5445e-6`),
    and the discrete Clarabel `EvenDisc(256)` diagnostic (`0.3806309530`). -/
theorem theorem16_concrete_global_cover_and_lower_record :
    (isGapFreeCover 0 10000 e36Cover17 = true) ∧
    (moser1959Lb20 < sandwichLb20) ∧
    (white2022Lb20 < sandwichLb20) ∧
    (sandwichLb20 - white2022Lb20 = 162677492070689062) ∧
    (price2026Lb20 < sandwichLb20) ∧
    (pr420Lb20 < sandwichLb20) ∧
    (gcyP41V1Lb20 < sandwichLb20) ∧
    (gcyP41V2Lb20 < sandwichLb20) ∧
    (sandwichLb20 - gcyP41V2Lb20 = 837220383389062) ∧
    (pr443Lb20 < sandwichLb20) ∧
    (sandwichLb20 - pr443Lb20 = 254447770689062) ∧
    (shor256Ub20 < e36Jf2bLb20) ∧
    (e36Jf2bLb20 < sandwichLb20) ∧
    (sandwichLb20 - e36Jf2bLb20 = 15602826151345) ∧
    (sandwichLb20 < leaf1Lb20) ∧
    (sandwichLb20 < deepEvenCeil16 * 10000) := by
  decide

/-- Theorem 17 (Concrete Purely-Even Obstruction Ceilings & Self-Weighted Rayleigh Ratios, `axioms = []`):
    Checks tight 16-decimal outward rounding and Self-Weighted Rayleigh separation on the
    91-atom unconstrained, 86-atom 4D, and 85-atom 3D rational scalars, including both the `> 94.70%`
    share relative to `[E36-JF2B, E36-EXACT]` and `> 94.77%` relative to `[L_cert, DG-1(18,816)]`, plus
    `Mix91` frequency-escape zero-variance arithmetic against exact `ceil(max E[M_tilde] * 10^16)`. -/
theorem theorem17_concrete_even_walls_and_rayleigh_bounds :
    let max_m_tilde_16 : Int := 3806434807923163
    let r_trunc_16 : Int := 108608287543
    (0 < deepEvenDen) ∧ (0 < deepRayDen) ∧ (0 < ch4dDen) ∧ (0 < ch4dRayDen) ∧ (0 < ch3dDen) ∧ (0 < ch3dRayDen) ∧
    (deepEvenNum * (10 ^ 16 : Int) < deepEvenCeil16 * deepEvenDen) ∧
    ((deepEvenCeil16 - 1) * deepEvenDen < deepEvenNum * (10 ^ 16 : Int)) ∧
    -- > 94.70% vs [E36-JF2B, E36-EXACT] and > 94.77% vs [L_cert, DG-1(18,816)]
    ((exactUb20 - deepEvenCeil16 * 10000) * 10000 > (exactUb20 - e36Jf2bLb20) * 9470) ∧
    ((ubDg118816Num * (10 ^ 20 : Int) - deepEvenCeil16 * 10000 * ubDg118816Den) * 10000 >
      (ubDg118816Num * (10 ^ 20 : Int) - sandwichLb20 * ubDg118816Den) * 9477) ∧
    -- Self-Weighted Rayleigh on 91-atom (> 0.4010), 4D (> 0.4103), 3D (> 0.4069)
    (deepRayFloor16 * deepRayDen ≤ deepRayNum * (10 ^ 16 : Int)) ∧
    (deepRayNum * (10 ^ 16 : Int) < (deepRayFloor16 + 1) * deepRayDen) ∧
    (ch4dNum * (10 ^ 16 : Int) < ch4dCeil16 * ch4dDen) ∧
    ((ch4dCeil16 - 1) * ch4dDen < ch4dNum * (10 ^ 16 : Int)) ∧
    (ch4dRayFloor16 * ch4dRayDen ≤ ch4dRayNum * (10 ^ 16 : Int)) ∧
    (ch4dRayNum * (10 ^ 16 : Int) < (ch4dRayFloor16 + 1) * ch4dRayDen) ∧
    (ch3dNum * (10 ^ 16 : Int) < ch3dCeil16 * ch3dDen) ∧
    ((ch3dCeil16 - 1) * ch3dDen < ch3dNum * (10 ^ 16 : Int)) ∧
    (ch3dRayFloor16 * ch3dRayDen ≤ ch3dRayNum * (10 ^ 16 : Int)) ∧
    (ch3dRayNum * (10 ^ 16 : Int) < (ch3dRayFloor16 + 1) * ch3dRayDen) ∧
    (ch4dCeil16 < ch3dCeil16) ∧
    (deepRayFloor16 < ch3dRayFloor16) ∧
    (ch3dRayFloor16 < ch4dRayFloor16) ∧
    -- Frequency-escape zero-variance feasibility on Mix91
    (max_m_tilde_16 < deepEvenCeil16) ∧
    ((max_m_tilde_16 + r_trunc_16) * (max_m_tilde_16 + r_trunc_16) ≤
      (deepEvenCeil16 + 2 * r_trunc_16) * (max_m_tilde_16 + r_trunc_16)) := by
  decide

/-- Theorem 18 (Concrete Upper Bounds, Global Sandwich Gap & Honest External PR #429 Ordering, `axioms = []`):
    Checks the exact ordering of `DG-1(18,816)` cubic-Bernstein and `Step(75,264)` relative to
    prior bounds and external open `PR #429`:
      `pr429N75264Ub16 < Step(75,264) < DG-1(18,816) < Step(37,632) [E36-IMMORTALITY] < Step(18,816) [E36-EXACT] < PR #429(37,632) < gcy-p41-v2 PWL600 < Haugland (2016)`,
    and `gcy-p41-v2 PWL600 < outerLeaf3`, plus exact remaining sandwich width `< 0.00022386051`. -/
theorem theorem18_concrete_upper_bounds_and_honest_pr429_chain :
    (0 < ubStep75264Den) ∧ (0 < ubDg118816Den) ∧ (0 < immUb37632Den) ∧ (0 < exactUb18816Den) ∧
    -- Honest comparison vs external open PR #429 N=75,264 (not crossed: +7.6e-15 above)
    (pr429N75264Ub16 * ubStep75264Den < ubStep75264Num * (10 ^ 16 : Int)) ∧
    (pr429N75264Ub16 * ubDg118816Den < ubDg118816Num * (10 ^ 16 : Int)) ∧
    -- Strict dominance chain
    (ubStep75264Num * ubDg118816Den < ubDg118816Num * ubStep75264Den) ∧
    (ubDg118816Num * immUb37632Den < immUb37632Num * ubDg118816Den) ∧
    (immUb37632Num * exactUb18816Den < exactUb18816Num * immUb37632Den) ∧
    (exactUb18816Num * (10 ^ 20 : Int) < pr429N37632Lb20 * exactUb18816Den) ∧
    (pr429N37632Lb20 < gcyP41V2Ub16 * 10000) ∧
    (gcyP41V2Ub16 * 10000 < outerLeaf3Lb20) ∧
    (gcyP41V2Ub16 < haugland2016Ub16) ∧
    -- Exact sandwich gap < 0.00022386051 for DG-1(18,816) (and tighter for Step(75,264))
    (ubDg118816Num * (10 ^ 20 : Int) - sandwichLb20 * ubDg118816Den <
      22386051 * (10 ^ 12 : Int) * ubDg118816Den) := by
  decide

end Erdos36LowerAndWallsCertified
