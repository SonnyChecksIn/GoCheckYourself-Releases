/-
  Autocorrelation1cCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 algebraic and certificate verification module
  for the Barnard-Steinerberger autocorrelation constant C_1c upper bound
  C_1c <= 1,643,069 / 4,000,000 = 0.41076725.

  Verification boundary (stated explicitly):
    - Part A (8 theorems) proves exact Int/Nat algebraic lemmas with zero Mathlib,
      zero Classical.choice, zero sorry, and zero custom axioms:
        (1) bs2020_int_deficit_iff: cross-multiplied integer deficit equivalence,
        (2) scaled_quadratic_duality_int: completing-the-square inequality in Int,
        (3) int_square_decomp_and_double_sum: (a+b)^2 expansion, double-sum factorization,
            and non-negativity of 2ab,
        (4) int_monotone_convex_combination_bounds: Pass-1 and Pass-2 monotone replacement
            inequalities in Int,
        (5) convex_quadratic_interval_negativity_int: root-free endpoint negativity of a
            convex quadratic on [J, xlb] in Int,
        (6) finite_com_cancellation_and_pairwise_variance_int: exact finite weighted
            center-of-mass linear cancellation and 2*Var = A*PairwiseSq identity,
        (7) affine_endpoint_nonnegativity_int: endpoint minimum principle for affine
            functions in Int,
        (8) contiguous_interval_cover_soundness: gap-free list-cover induction soundness.
    - Part B (1 theorem, `decide`, empty axiom set `[]`) proves exact rational invariants
      of all 7 frozen leaves from `data/cert_1c_upper_nonlinear.json` (all 7 x 25 PD modes
      w_n and all 7 x 25 dual modes q_n embedded verbatim):
        (9) c1c_frozen_cover_and_pd_cert: 7 leaves contiguously cover [4059/10000, 4489/10000],
            all 175 PD modes are strictly positive with exact normalization w_0 + 2 sum w_n = 1,
            every leaf has 25 dual modes q_n and positive u1Den, exact concentration geometry
            holds, and [Sag2026]_ub < 1643069/4000000 < D_0_lb with D_0_lb - U > 238/10^9.
    - Transcendental enclosures (x*, theta_0, L_0, D_0, C_tau, Pass-1/Pass-2 subinterval
      exclusion, adaptive trigonometric inequalities on [0, pi], and all 7 contradiction
      gaps) are verified independently in both 256-bit outward-rounded FLINT/Arb and
      pure-Python stdlib outward-rounded integer interval arithmetic by `scripts/verify_bundle.py`.
-/

namespace Autocorrelation1cCertified

/-! ### Helper Arithmetic Lemmas (Zero Mathlib) -/

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : z ≤ 0 := by omega
    have hpos : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hpos hpos
    have heq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hmul
    exact hmul

theorem mul_le_mul_of_nonneg_left_int {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have hd : 0 ≤ b - a := by omega
  have hp : 0 ≤ c * (b - a) := Int.mul_nonneg hc hd
  have hsub : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  omega

theorem mul_le_mul_of_nonneg_right_int {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 := mul_le_mul_of_nonneg_left_int h hc
  rw [Int.mul_comm c a, Int.mul_comm c b] at h1
  exact h1

/-! ### Part A: Exact Finite Algebraic Lemmas -/

/-- Cross-multiplied integer deficit equivalence for 2*p*(b+a) < q*b. -/
theorem bs2020_int_deficit_iff (p q a b : Int) :
    (2 * p * (b + a) < q * b ↔ 0 < q * b - 2 * p * (b + a)) ∧
    ((q * b - 2 * p * (b + a)) + 2 * p * (b + a) = q * b) := by
  constructor
  · constructor <;> intro h <;> omega
  · omega

/-- Scaled completing-the-square inequality in Int: w*(2*u*g) - g^2 <= w*(w*u^2). -/
theorem scaled_quadratic_duality_int (w u g : Int) :
    w * (2 * u * g) - g * g ≤ w * (w * (u * u)) := by
  have hsq : 0 ≤ (w * u - g) * (w * u - g) := sq_nonneg_int (w * u - g)
  have hexp :
      (w * u - g) * (w * u - g) = w * (w * (u * u)) - (w * (2 * u * g) - g * g) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : w * u * (w * u) = w * (w * (u * u)) := by
      rw [Int.mul_assoc w u (w * u)]
      have hcomm : u * (w * u) = w * (u * u) := by
        rw [← Int.mul_assoc u w u, Int.mul_comm u w, Int.mul_assoc w u u]
      rw [hcomm]
    have h2 : w * u * g = g * (w * u) := Int.mul_comm (w * u) g
    have h3 : w * (2 * u * g) = w * u * g + w * u * g := by
      have ht : 2 * u = u + u := by omega
      rw [ht, Int.add_mul, Int.mul_add]
      rw [Int.mul_assoc w u g]
    omega
  omega

/-- Discrete list sums for finite square-decomposition and double-sum identities. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumDoubleProd : List Int → List Int → Int
  | [], _ => 0
  | x :: xs, ys => x * sumInt ys + sumDoubleProd xs ys

theorem sumDoubleProd_eq_mul (xs ys : List Int) :
    sumDoubleProd xs ys = sumInt xs * sumInt ys := by
  induction xs with
  | nil => simp [sumDoubleProd, sumInt]
  | cons x xs ih =>
    simp [sumDoubleProd, sumInt, ih, Int.add_mul]

/-- Exact integer square expansion (a+b)^2 = a^2 + 2ab + b^2, discrete double-sum
    factorization, and non-negativity of 2ab for a, b >= 0. -/
theorem int_square_decomp_and_double_sum (a b : Int) (fs : List Int) :
    ((a + b) * (a + b) = a * a + 2 * a * b + b * b) ∧
    (sumDoubleProd fs fs = sumInt fs * sumInt fs) ∧
    (0 ≤ a → 0 ≤ b → 0 ≤ 2 * a * b) := by
  refine ⟨?_, sumDoubleProd_eq_mul fs fs, ?_⟩
  · rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hba : b * a = a * b := Int.mul_comm b a
    have h2 : 2 * a * b = a * b + a * b := by
      have ht : 2 * a = a + a := by omega
      rw [ht, Int.add_mul]
    omega
  · intro ha hb
    have h2a : 0 ≤ 2 * a := by omega
    exact Int.mul_nonneg h2a hb

/-- Integer monotone replacement inequalities used in Pass-1 and Pass-2 concentration bounds. -/
theorem int_monotone_convex_combination_bounds
    (S mu a a1 ahi E M : Int) :
    (mu ≤ a → a1 ≤ a → 0 ≤ E → E ≤ a1 * a1 →
      mu * (a1 * a1) + (S - mu) * E ≤ a * (a1 * a1) + (S - a) * E ∧
      a * (a1 * a1) + (S - a) * E ≤ a * (a1 * a1) + (S - a1) * E) ∧
    (0 ≤ mu → mu ≤ a → a1 ≤ a → M ≤ a →
      mu * a1 + (S - mu) * M ≤ a * a + (S - a) * M) ∧
    (0 ≤ a → M ≤ a → a ≤ ahi →
      a * a + (S - a) * M ≤ ahi * ahi + (S - ahi) * M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hmu ha1 hE hEa
    constructor
    · have h1 : 0 ≤ (a - mu) * (a1 * a1 - E) :=
        Int.mul_nonneg (by omega) (by omega)
      have hexp : (a - mu) * (a1 * a1 - E) =
          (a * (a1 * a1) + (S - a) * E) - (mu * (a1 * a1) + (S - mu) * E) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul S a E, Int.sub_mul S mu E]
        omega
      omega
    · have h2 : 0 ≤ (a - a1) * E := Int.mul_nonneg (by omega) hE
      have hexp : (a - a1) * E = (S - a1) * E - (S - a) * E := by
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
        omega
      omega
  · intro hmu0 hmua ha1a hMa
    have h1 : mu * a1 ≤ mu * a := mul_le_mul_of_nonneg_left_int ha1a hmu0
    have h2 : 0 ≤ (a - mu) * (a - M) := Int.mul_nonneg (by omega) (by omega)
    have hexp : (a - mu) * (a - M) = (a * a + (S - a) * M) - (mu * a + (S - mu) * M) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul S a M, Int.sub_mul S mu M]
      omega
    omega
  · intro ha0 hMa haahi
    have h1 : 0 ≤ (ahi - a) * (ahi + a - M) := Int.mul_nonneg (by omega) (by omega)
    have hexp : (ahi - a) * (ahi + a - M) =
        (ahi * ahi + (S - ahi) * M) - (a * a + (S - a) * M) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add,
          Int.sub_mul S ahi M, Int.sub_mul S a M]
      have hca : a * ahi = ahi * a := Int.mul_comm a ahi
      omega
    omega

/-- Convex quadratic endpoint negativity in Int: for a > 0, J <= x <= xlb, if q(J) < 0
    and q(xlb) < 0 for q(t) = a*t^2 - B*t + E, then q(x) < 0. -/
theorem convex_quadratic_interval_negativity_int
    (a B E J x xlb : Int)
    (ha : 0 < a) (hJx : J ≤ x) (hxxlb : x ≤ xlb)
    (hqJ : a * (J * J) - B * J + E < 0)
    (hqR : a * (xlb * xlb) - B * xlb + E < 0) :
    a * (x * x) - B * x + E < 0 := by
  by_cases hEqJ : x = J
  · subst hEqJ; exact hqJ
  · by_cases hEqR : x = xlb
    · subst hEqR; exact hqR
    · have hJx_lt : J < x := by omega
      have hR_pos : 0 < xlb - J := by omega
      have h_l1 : 0 < xlb - x := by omega
      have h_l2 : 0 < x - J := by omega
      have hconvex :
          (xlb - J) * (a * (x * x) - B * x + E) =
          (xlb - x) * (a * (J * J) - B * J + E) +
          (x - J) * (a * (xlb * xlb) - B * xlb + E) -
          a * (xlb - J) * (xlb - x) * (x - J) := by
        have hE : (xlb - J) * E = (xlb - x) * E + (x - J) * E := by
          rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]; omega
        have hB : (xlb - J) * (B * x) = (xlb - x) * (B * J) + (x - J) * (B * xlb) := by
          have l1 : (xlb - J) * (B * x) = B * ((xlb - J) * x) := by
            rw [← Int.mul_assoc, Int.mul_comm (xlb - J) B, Int.mul_assoc]
          have l2 : (xlb - x) * (B * J) = B * ((xlb - x) * J) := by
            rw [← Int.mul_assoc, Int.mul_comm (xlb - x) B, Int.mul_assoc]
          have l3 : (x - J) * (B * xlb) = B * ((x - J) * xlb) := by
            rw [← Int.mul_assoc, Int.mul_comm (x - J) B, Int.mul_assoc]
          rw [l1, l2, l3, ← Int.mul_add]
          congr 1
          rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
          have c1 : xlb * x = x * xlb := Int.mul_comm xlb x
          have c2 : J * x = x * J := Int.mul_comm J x
          have c3 : xlb * J = J * xlb := Int.mul_comm xlb J
          omega
        have hA : (xlb - J) * (a * (x * x)) =
            (xlb - x) * (a * (J * J)) + (x - J) * (a * (xlb * xlb)) -
            a * (xlb - J) * (xlb - x) * (x - J) := by
          have p1 : (xlb - J) * (a * (x * x)) = a * ((xlb - J) * (x * x)) := by
            rw [← Int.mul_assoc, Int.mul_comm (xlb - J) a, Int.mul_assoc]
          have p2 : (xlb - x) * (a * (J * J)) = a * ((xlb - x) * (J * J)) := by
            rw [← Int.mul_assoc, Int.mul_comm (xlb - x) a, Int.mul_assoc]
          have p3 : (x - J) * (a * (xlb * xlb)) = a * ((x - J) * (xlb * xlb)) := by
            rw [← Int.mul_assoc, Int.mul_comm (x - J) a, Int.mul_assoc]
          have p4 : a * (xlb - J) * (xlb - x) * (x - J) = a * ((xlb - J) * (xlb - x) * (x - J)) := by
            rw [Int.mul_assoc a (xlb - J), Int.mul_assoc a ((xlb - J) * (xlb - x))]
          rw [p1, p2, p3, p4, ← Int.mul_add, ← Int.mul_sub]
          congr 1
          have hdiff1 : (xlb - x) * (J * J - x * x) + (x - J) * (xlb * xlb - x * x) =
              (xlb - x) * (J * J) + (x - J) * (xlb * xlb) - (xlb - J) * (x * x) := by
            rw [Int.mul_sub, Int.mul_sub, Int.sub_mul xlb x (x * x), Int.sub_mul x J (x * x),
                Int.sub_mul xlb J (x * x)]
            omega
          have hsq1 : J * J - x * x = -(x - J) * (x + J) := by
            rw [Int.neg_mul, Int.sub_mul, Int.mul_add, Int.mul_add]
            have hc : J * x = x * J := Int.mul_comm J x
            omega
          have hsq2 : xlb * xlb - x * x = (xlb - x) * (xlb + x) := by
            rw [Int.sub_mul, Int.mul_add, Int.mul_add]
            have hc : x * xlb = xlb * x := Int.mul_comm x xlb
            omega
          have hfac :
              (xlb - x) * (-(x - J) * (x + J)) + (x - J) * ((xlb - x) * (xlb + x)) =
              (xlb - J) * (xlb - x) * (x - J) := by
            have t1 : (xlb - x) * (-(x - J) * (x + J)) = -((xlb - x) * (x - J) * (x + J)) := by
              rw [Int.neg_mul, Int.mul_neg, Int.mul_assoc]
            have t2 : (x - J) * ((xlb - x) * (xlb + x)) = (xlb - x) * (x - J) * (xlb + x) := by
              rw [← Int.mul_assoc, Int.mul_comm (x - J) (xlb - x)]
            rw [t1, t2]
            have t3 : -((xlb - x) * (x - J) * (x + J)) + (xlb - x) * (x - J) * (xlb + x) =
                (xlb - x) * (x - J) * ((xlb + x) - (x + J)) := by
              rw [Int.mul_sub ((xlb - x) * (x - J)) (xlb + x) (x + J)]
              omega
            rw [t3]
            have t4 : (xlb + x) - (x + J) = xlb - J := by omega
            rw [t4]
            rw [Int.mul_comm ((xlb - x) * (x - J)) (xlb - J), Int.mul_assoc]
          rw [hsq1, hsq2] at hdiff1
          rw [hfac] at hdiff1
          omega
        rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
        omega
      have hterm1 : (xlb - x) * (a * (J * J) - B * J + E) < 0 := by
        have hneg : 0 < -(a * (J * J) - B * J + E) := by omega
        have hp := Int.mul_pos h_l1 hneg
        rw [Int.mul_neg] at hp
        omega
      have hterm2 : (x - J) * (a * (xlb * xlb) - B * xlb + E) < 0 := by
        have hneg : 0 < -(a * (xlb * xlb) - B * xlb + E) := by omega
        have hp := Int.mul_pos h_l2 hneg
        rw [Int.mul_neg] at hp
        omega
      have hterm3 : 0 < a * (xlb - J) * (xlb - x) * (x - J) := by
        have p1 : 0 < a * (xlb - J) := Int.mul_pos ha hR_pos
        have p2 : 0 < a * (xlb - J) * (xlb - x) := Int.mul_pos p1 h_l1
        exact Int.mul_pos p2 h_l2
      have hstrict : (xlb - J) * (a * (x * x) - B * x + E) < 0 := by omega
      by_cases hqnonneg : 0 ≤ a * (x * x) - B * x + E
      · have hp : 0 ≤ (xlb - J) * (a * (x * x) - B * x + E) :=
          Int.mul_nonneg (by omega) hqnonneg
        omega
      · omega

/-- Exact finite weighted sums for center-of-mass linear cancellation and variance identities. -/
def sumW : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: xs => w + sumW xs

def sumWY : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: xs => w * y + sumWY xs

def sumWY2 : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: xs => w * (y * y) + sumWY2 xs

def sumComLin (A M : Int) : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: xs => w * (A * y - M) + sumComLin A M xs

def sumComVar (A M : Int) : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: xs => w * ((A * y - M) * (A * y - M)) + sumComVar A M xs

def sumPairwiseRow (w1 y1 : Int) : List (Int × Int) → Int
  | [] => 0
  | (w2, y2) :: ys => w1 * w2 * ((y1 - y2) * (y1 - y2)) + sumPairwiseRow w1 y1 ys

def sumPairwiseSq : List (Int × Int) → List (Int × Int) → Int
  | [], _ => 0
  | (w1, y1) :: xs, ys => sumPairwiseRow w1 y1 ys + sumPairwiseSq xs ys

theorem sumComLin_expand (A M : Int) (xs : List (Int × Int)) :
    sumComLin A M xs = A * sumWY xs - M * sumW xs := by
  induction xs with
  | nil => simp [sumComLin, sumWY, sumW]
  | cons p xs ih =>
    rcases p with ⟨w, y⟩
    simp only [sumComLin, sumWY, sumW, ih]
    rw [Int.mul_sub, Int.mul_add, Int.mul_add]
    have h1 : w * (A * y) = A * (w * y) := by
      rw [← Int.mul_assoc, Int.mul_comm w A, Int.mul_assoc]
    have h2 : w * M = M * w := Int.mul_comm w M
    omega

theorem sumComVar_expand (A M : Int) (xs : List (Int × Int)) :
    sumComVar A M xs = A * A * sumWY2 xs - 2 * A * M * sumWY xs + M * M * sumW xs := by
  induction xs with
  | nil => simp [sumComVar, sumWY2, sumWY, sumW]
  | cons p xs ih =>
    rcases p with ⟨w, y⟩
    simp only [sumComVar, sumWY2, sumWY, sumW, ih]
    have hsq : w * ((A * y - M) * (A * y - M)) =
        A * A * (w * (y * y)) - 2 * A * M * (w * y) + M * M * w := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have t1 : w * (A * y * (A * y)) = A * A * (w * (y * y)) := by
        have s1 : A * y * (A * y) = A * A * (y * y) := by
          rw [Int.mul_assoc A y (A * y), ← Int.mul_assoc y A y, Int.mul_comm y A,
              Int.mul_assoc A y y, ← Int.mul_assoc A A (y * y)]
        rw [s1, ← Int.mul_assoc, Int.mul_comm w (A * A), Int.mul_assoc]
      have t2 : w * (A * y * M) = A * M * (w * y) := by
        have s1 : A * y * M = A * M * y := by
          rw [Int.mul_assoc A y M, Int.mul_comm y M, ← Int.mul_assoc A M y]
        rw [s1, ← Int.mul_assoc, Int.mul_comm w (A * M), Int.mul_assoc]
      have t3 : w * (M * (A * y)) = A * M * (w * y) := by
        rw [Int.mul_comm M (A * y)]
        exact t2
      have t4 : w * (M * M) = M * M * w := Int.mul_comm w (M * M)
      have t5 : 2 * A * M * (w * y) = A * M * (w * y) + A * M * (w * y) := by
        have h2a : 2 * A = A + A := by omega
        rw [h2a, Int.add_mul, Int.add_mul]
      omega
    rw [Int.mul_add (A * A), Int.mul_add (2 * A * M), Int.mul_add (M * M)]
    omega

theorem sumPairwiseRow_expand (w1 y1 : Int) (ys : List (Int × Int)) :
    sumPairwiseRow w1 y1 ys =
    w1 * (y1 * y1) * sumW ys - 2 * (w1 * y1) * sumWY ys + w1 * sumWY2 ys := by
  induction ys with
  | nil => simp [sumPairwiseRow, sumW, sumWY, sumWY2]
  | cons p ys ih =>
    rcases p with ⟨w2, y2⟩
    simp only [sumPairwiseRow, sumW, sumWY, sumWY2, ih]
    have hterm : w1 * w2 * ((y1 - y2) * (y1 - y2)) =
        w1 * (y1 * y1) * w2 - 2 * (w1 * y1) * (w2 * y2) + w1 * (w2 * (y2 * y2)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have t1 : w1 * w2 * (y1 * y1) = w1 * (y1 * y1) * w2 := by
        rw [Int.mul_assoc w1 w2 (y1 * y1), Int.mul_comm w2 (y1 * y1), ← Int.mul_assoc]
      have t2 : w1 * w2 * (y1 * y2) = (w1 * y1) * (w2 * y2) := by
        rw [Int.mul_assoc w1 w2 (y1 * y2), ← Int.mul_assoc w2 y1 y2, Int.mul_comm w2 y1,
            Int.mul_assoc y1 w2 y2, ← Int.mul_assoc w1 y1 (w2 * y2)]
      have t3 : w1 * w2 * (y2 * y1) = (w1 * y1) * (w2 * y2) := by
        rw [Int.mul_comm y2 y1]; exact t2
      have t4 : w1 * w2 * (y2 * y2) = w1 * (w2 * (y2 * y2)) := Int.mul_assoc w1 w2 (y2 * y2)
      have t5 : 2 * (w1 * y1) * (w2 * y2) = (w1 * y1) * (w2 * y2) + (w1 * y1) * (w2 * y2) := by
        have h2 : 2 * (w1 * y1) = (w1 * y1) + (w1 * y1) := by omega
        rw [h2, Int.add_mul]
      omega
    rw [Int.mul_add (w1 * (y1 * y1)), Int.mul_add (2 * (w1 * y1)), Int.mul_add w1]
    omega

theorem sumPairwiseSq_expand (xs ys : List (Int × Int)) :
    sumPairwiseSq xs ys =
    sumWY2 xs * sumW ys - 2 * sumWY xs * sumWY ys + sumW xs * sumWY2 ys := by
  induction xs with
  | nil => simp [sumPairwiseSq, sumWY2, sumWY, sumW]
  | cons p xs ih =>
    rcases p with ⟨w1, y1⟩
    simp only [sumPairwiseSq, sumWY2, sumWY, sumW, ih, sumPairwiseRow_expand]
    rw [Int.add_mul (w1 * (y1 * y1)), Int.mul_add 2 (w1 * y1), Int.add_mul (2 * (w1 * y1)),
        Int.add_mul w1]
    have h2 : 2 * sumWY xs * sumWY ys = 2 * sumWY xs * sumWY ys := rfl
    omega

/-- Exact finite weighted center-of-mass linear cancellation and 2*Var = A*PairwiseSq identity. -/
theorem finite_com_cancellation_and_pairwise_variance_int (xs : List (Int × Int)) :
    sumComLin (sumW xs) (sumWY xs) xs = 0 ∧
    2 * sumComVar (sumW xs) (sumWY xs) xs = sumW xs * sumPairwiseSq xs xs := by
  constructor
  · rw [sumComLin_expand]
    have hc : sumW xs * sumWY xs = sumWY xs * sumW xs := Int.mul_comm (sumW xs) (sumWY xs)
    omega
  · rw [sumComVar_expand, sumPairwiseSq_expand]
    generalize sumW xs = A
    generalize sumWY xs = M
    generalize sumWY2 xs = Q
    have c1 : M * M * A = A * (M * M) := Int.mul_comm (M * M) A
    have c3 : Q * A = A * Q := Int.mul_comm Q A
    have c4 : A * A * Q = A * (A * Q) := Int.mul_assoc A A Q
    have c5 : 2 * A * M * M = 2 * (A * (M * M)) := by
      rw [Int.mul_assoc 2 A M, Int.mul_assoc 2 (A * M) M, Int.mul_assoc A M M]
    have hr : A * (A * Q - 2 * M * M + A * Q) =
        A * (A * Q) - A * (2 * M * M) + A * (A * Q) := by
      rw [Int.mul_add, Int.mul_sub]
    have hm2 : A * (2 * M * M) = 2 * (A * (M * M)) := by
      rw [Int.mul_assoc 2 M M, ← Int.mul_assoc A 2 (M * M), Int.mul_comm A 2,
          Int.mul_assoc 2 A (M * M)]
    rw [c1, c3, c4, c5, hr, hm2]
    omega

/-- Endpoint minimum principle for affine functions in Int. -/
theorem affine_endpoint_nonnegativity_int (alo a ahi p h : Int)
    (h1 : alo ≤ a) (h2 : a ≤ ahi)
    (hlo : 0 ≤ alo * p + h) (hhi : 0 ≤ ahi * p + h) :
    0 ≤ a * p + h := by
  by_cases hp : 0 ≤ p
  · have hm : alo * p ≤ a * p := mul_le_mul_of_nonneg_right_int h1 hp
    omega
  · have hnp : 0 ≤ -p := by omega
    have hm : a * (-p) ≤ ahi * (-p) := mul_le_mul_of_nonneg_right_int h2 hnp
    rw [Int.mul_neg, Int.mul_neg] at hm
    omega

/-- Exact rational interval structure at common positive denominator 10000 (scaled Nat). -/
structure ScaledInterval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def validInterval (iv : ScaledInterval) : Bool :=
  decide (iv.lo < iv.hi)

def coversRangeAux (cur hiTarget : Nat) : List ScaledInterval → Bool
  | [] => decide (cur = hiTarget)
  | iv :: rest =>
      decide (iv.lo = cur) && decide (iv.lo < iv.hi) && coversRangeAux iv.hi hiTarget rest

def coversRange (loTarget hiTarget : Nat) (ivs : List ScaledInterval) : Bool :=
  coversRangeAux loTarget hiTarget ivs

def inInterval (x : Nat) (iv : ScaledInterval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Gap-free contiguous interval-cover induction soundness on Nat. -/
theorem contiguous_interval_cover_soundness
    (loTarget hiTarget : Nat) (ivs : List ScaledInterval) (P : Nat → Prop)
    (hlt : loTarget < hiTarget)
    (hcov : coversRange loTarget hiTarget ivs = true)
    (hleaf : ∀ iv, iv ∈ ivs → ∀ x, inInterval x iv → P x) :
    ∀ x, loTarget ≤ x → x ≤ hiTarget → P x := by
  intro x hlo hhi
  cases ivs with
  | nil =>
    simp [coversRange, coversRangeAux] at hcov
    exact False.elim (by omega)
  | cons iv rest =>
    have hmem : ∃ jv, jv ∈ (iv :: rest) ∧ inInterval x jv := by
      let rec go (c : Nat) (ls : List ScaledInterval)
          (hc : coversRangeAux c hiTarget ls = true) (hcx : c ≤ x) (hclt : c < hiTarget ∨ ls ≠ []) :
          ∃ jv, jv ∈ ls ∧ inInterval x jv := by
        cases ls with
        | nil =>
          simp [coversRangeAux] at hc
          rcases hclt with h1 | h2
          · exact False.elim (by omega)
          · exact absurd rfl h2
        | cons a rs =>
          simp only [coversRangeAux, Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨heq, halt⟩, hrs⟩
          by_cases hxa : x ≤ a.hi
          · exact ⟨a, List.mem_cons_self, ⟨by omega, hxa⟩⟩
          · cases rs with
            | nil =>
              simp [coversRangeAux] at hrs
              exact False.elim (by omega)
            | cons b rs2 =>
              have sub := go a.hi (b :: rs2) hrs (by omega) (Or.inr (List.cons_ne_nil b rs2))
              rcases sub with ⟨jv, hjmem, hjin⟩
              exact ⟨jv, List.mem_cons_of_mem a hjmem, hjin⟩
      exact go loTarget (iv :: rest) hcov hlo (Or.inl hlt)
    rcases hmem with ⟨jv, hjmem, hjin⟩
    exact hleaf jv hjmem x hjin

/-! ### Part B: Frozen C_1c Certificate Definitions and Kernel `decide` Theorem (`axioms=[]`) -/

def wDen : Nat := 10000000000
def u0Den : Nat := 10000000

structure LeafCert where
  iv : ScaledInterval
  u0Scaled : Int
  u1Num : Nat
  u1Den : Nat
  wScaled : List Nat
  qScaled : List Int
  deriving DecidableEq, Repr

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def allPosNat : List Nat → Bool
  | [] => true
  | x :: xs => decide (0 < x) && allPosNat xs

def checkLeafCert (lf : LeafCert) : Bool :=
  match lf.wScaled with
  | [] => false
  | w0 :: wRest =>
      decide (lf.wScaled.length = 25) &&
      decide (lf.qScaled.length = 25) &&
      decide (0 < lf.u1Den) &&
      allPosNat lf.wScaled &&
      decide (w0 + 2 * sumNat wRest = wDen)

def checkAllLeavesCert : List LeafCert → Bool
  | [] => true
  | lf :: rest => checkLeafCert lf && checkAllLeavesCert rest

/-- All 7 frozen leaf certificates from `data/cert_1c_upper_nonlinear.json`
    (w_n, q_n scaled by 10^10; u_0 scaled by 10^7; intervals scaled by 10^4). -/
def frozenLeaves1c : List LeafCert := [
  { iv := { lo := 4059, hi := 4064 },
    u0Scaled := -2594656, u1Num := 9, u1Den := 20,
    wScaled := [100, 77, 3084455974, 1381992438, 438199310, 73, 72,
                43094759, 28206300, 73, 72, 8730398, 6337358, 73,
                72, 2949734, 2267705, 74, 72, 1480589, 1609317,
                632538, 71, 262, 42539],
    qScaled := [47, -32, 207219827, 106563289, -8191771, -2, -1,
                1095054, -76601, 1, -2, 84268, 98012, 1,
                -4, 29501, 65627, 1, -5, 27179, 55020,
                16072, -7, 7, 1352] },
  { iv := { lo := 4064, hi := 4071 },
    u0Scaled := -2582913, u1Num := 9, u1Den := 20,
    wScaled := [104, 72, 3092628767, 1382092919, 435956337, 74, 73,
                42089002, 27277318, 74, 73, 8110060, 5776835, 74,
                73, 2460532, 1802886, 75, 73, 829187, 605213,
                74, 72, 224909, 145176],
    qScaled := [50, -30, 210045316, 107553349, -7709849, -2, -1,
                1105502, -48174, 0, -2, 85633, 94469, 1,
                -3, 26836, 53697, 1, -4, 15949, 21193,
                1, -6, 6307, 4734] },
  { iv := { lo := 4071, hi := 4084 },
    u0Scaled := -2591265, u1Num := 9, u1Den := 20,
    wScaled := [100, 74, 3098261179, 1381917790, 433734755, 72, 72,
                41262858, 26520026, 72, 72, 7652390, 5383797, 72,
                72, 2197778, 1585336, 72, 72, 694639, 498023,
                72, 72, 178109, 112476],
    qScaled := [43, -30, 213630346, 108919313, -7057458, -3, 0,
                1133311, -11543, -1, -1, 90528, 94740, 0,
                -2, 26760, 49096, -1, -3, 14216, 18018,
                -1, -4, 5207, 3800] },
  { iv := { lo := 4084, hi := 4109 },
    u0Scaled := -2790364, u1Num := 19, u1Den := 40,
    wScaled := [116, 84, 3118069481, 1379874681, 426595110, 74, 74,
                38364558, 23942577, 73, 74, 6142457, 4097327, 73,
                77, 1331795, 855964, 73, 91, 158391, 88,
                73, 224272, 251776, 90699],
    qScaled := [57, -34, 221021319, 111334696, -5819013, -4, 1,
                1139587, 48936, -2, 0, 87219, 81608, -3,
                0, 19368, 28400, -4, 1, 3605, 2,
                -5, 4263, 7920, 3262] },
  { iv := { lo := 4109, hi := 4159 },
    u0Scaled := -2931285, u1Num := 1, u1Den := 2,
    wScaled := [100, 75, 3243749764, 1347904520, 374664307, 72, 75,
                13698453, 75, 72, 8080363, 6475180, 73, 73,
                2379311, 1702488, 73, 75, 314136, 75, 72,
                411332, 465461, 153753, 72],
    qScaled := [43, -31, 242572432, 113838008, -3146220, -6, 3,
                468404, -1, -4, 400334, 122649, -3, -1,
                81356, 32822, -4, 1, 7789, 1, -5,
                14064, 11018, 5521, -12] },
  { iv := { lo := 4159, hi := 4259 },
    u0Scaled := -4449517, u1Num := 29, u1Den := 40,
    wScaled := [100, 77, 3798125919, 1030232984, 78, 73, 105930429,
                58388610, 73, 75, 4663124, 73, 72, 1313714,
                75, 72, 854793, 449541, 72, 22019, 152,
                72, 17708, 73, 72],
    qScaled := [47, -32, 320058746, 98028881, -2, -8, 8969498,
                3475940, -9, 2, 417211, -4, -6, 142404,
                4, -15, 106284, 62029, -21, 3192, 25,
                -23, 3090, 6, -14] },
  { iv := { lo := 4259, hi := 4489 },
    u0Scaled := -5305747, u1Num := 17, u1Den := 20,
    wScaled := [102, 75, 3952058392, 982616326, 73, 75, 40350528,
                74, 74, 9412975, 75, 73, 4431370, 78,
                73, 5518375, 4163139, 73, 78, 762773, 73,
                74, 453322, 231709, 72],
    qScaled := [44, -32, 432192606, 116098155, -9, -2, 4059373,
                -3, -5, 750336, 1, -8, 284704, 5,
                -10, 328660, 315885, -9, 3, 50904, -5,
                -2, 28765, 17235, -22] }
]

def c1cUpperNum : Nat := 1643069
def c1cUpperDen : Nat := 4000000

-- Lower enclosure of BS2020 D_0 = 1/(2(1 + theta_0)) = 0.41076748818940533767...
def bs2020D0LbNum : Nat := 4107674881894053
def bs2020D0LbDen : Nat := 10000000000000000

-- Upper enclosure of [Sag2026] lower bound = 0.41037819572251545662...
def sag2026UbNum : Nat := 4103781957225155
def sag2026UbDen : Nat := 10000000000000000

-- Concentration parameters scaled at denominator 10000:
-- r = 40/10000, alpha = 3/10, r1 = 26/10000, r2 = 14/10000, S = 140/10000, rho = 16/10000
def checkConcGeom (r alpNum alpDen r1 r2 S rho : Nat) : Bool :=
  decide (r1 + r2 = r) &&
  decide (r2 < r1) &&
  decide ((r1 - r2) * alpDen = r * alpNum) &&
  decide (0 < rho) &&
  decide (rho ≤ r1) &&
  decide (3 * r1 + rho < S)

/-- Part B kernel `decide` theorem (`axioms=[]`):
    verifies exact finite rational invariants of the 7 frozen leaves, concentration
    parameter identities, and the rational bracket `[Sag2026]_ub < 1643069/4000000 < D_0_lb`
    with margin `D_0_lb - U > 238 / 10^9`. -/
theorem c1c_frozen_cover_and_pd_cert :
    frozenLeaves1c.length = 7 ∧
    coversRange 4059 4489 (frozenLeaves1c.map (fun lf => lf.iv)) = true ∧
    checkAllLeavesCert frozenLeaves1c = true ∧
    checkConcGeom 40 3 10 26 14 140 16 = true ∧
    sag2026UbNum * c1cUpperDen < c1cUpperNum * sag2026UbDen ∧
    c1cUpperNum * bs2020D0LbDen < bs2020D0LbNum * c1cUpperDen ∧
    238 * (c1cUpperDen * bs2020D0LbDen) <
      1000000000 * (bs2020D0LbNum * c1cUpperDen - c1cUpperNum * bs2020D0LbDen) := by
  decide

end Autocorrelation1cCertified
