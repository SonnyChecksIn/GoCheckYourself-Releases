/-
  Erdos36Paper41Foundations.lean
  Standalone zero-Mathlib Lean 4.34.1 structural soundness lemmas for Erdős Problem #36
  (Minimum Overlap Problem).
  Constructive over Int with ZERO Classical.choice, ZERO sorry, ZERO warnings.

  Target theorems (all 8 kernel-replayed at trustLevel := 0 via CheckReplay.lean):
    1. theorem1_piecewise_linear_max_principle
    2. theorem2_lorentz_cone_self_duality
    3. theorem3_lp_weak_duality_soundness
    4. theorem4_concave_8vertex_minimum_principle
    5. theorem5_fourier_cones_and_symmetry_reduction
    6. theorem6_separable_concave_5d_minimum
    7. theorem7_r2_harmonic_cover_tautology
    8. theorem8_parseval_overlap_sum_soundness
-/

namespace Erdos36Paper41Foundations

/-! ### Constructive helper algebraic lemmas over `Int` (no `grind`, zero `Classical.choice`) -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have eq1 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← eq1]
    exact Int.mul_nonneg h' h'

private theorem int_diff_sq (a b : Int) : (b - a) * (b + a) = b * b - a * a := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a b]
  omega

private theorem int_abs_le_of_sq_le {a b : Int} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    -b ≤ a ∧ a ≤ b := by
  have hdiff : 0 ≤ (b - a) * (b + a) := by
    rw [int_diff_sq]
    omega
  constructor
  · by_cases h1 : 0 ≤ b + a
    · omega
    · have hba : 0 < b - a := by omega
      have h2 : 0 < -(b + a) := by omega
      have h3 : 0 < (b - a) * (-(b + a)) := Int.mul_pos hba h2
      have eq2 : (b - a) * (-(b + a)) = -((b - a) * (b + a)) := Int.mul_neg (b - a) (b + a)
      omega
  · by_cases h1 : 0 ≤ b - a
    · omega
    · have hba : 0 < b + a := by omega
      have h2 : 0 < -(b - a) := by omega
      have h3 : 0 < (-(b - a)) * (b + a) := Int.mul_pos h2 hba
      have eq2 : (-(b - a)) * (b + a) = -((b - a) * (b + a)) := Int.neg_mul (b - a) (b + a)
      omega

/-! ### Theorem 1: Continuous-to-Grid Piecewise-Linear Maximum Principle -/

theorem theorem1_piecewise_linear_max_principle
    (a b M num den : Int)
    (h_num_lo : 0 ≤ num) (h_num_hi : num ≤ den)
    (ha : a ≤ M) (hb : b ≤ M) :
    (den - num) * a + num * b ≤ den * M := by
  have h1 : 0 ≤ (den - num) * (M - a) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ num * (M - b) := Int.mul_nonneg h_num_lo (by omega)
  have e1 : (den - num) * (M - a) = (den - num) * M - (den - num) * a := Int.mul_sub (den - num) M a
  have e2 : num * (M - b) = num * M - num * b := Int.mul_sub num M b
  have e3 : (den - num) * M + num * M = den * M := by
    rw [← Int.add_mul]
    have : den - num + num = den := by omega
    rw [this]
  omega

/-! ### Theorem 2: Exact Finite-Dimensional Lorentz Cone Self-Duality -/

def vecDot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + vecDot xs ys
  | _, _ => 0

def vecSqNorm : List Int → Int
  | [] => 0
  | x :: xs => x * x + vecSqNorm xs

private def crossSqSum (x y : Int) : List Int → List Int → Int
  | u :: us, v :: vs => (x * v - y * u) * (x * v - y * u) + crossSqSum x y us vs
  | _, _ => 0

private theorem crossSqSum_nonneg (x y : Int) : ∀ us vs, 0 ≤ crossSqSum x y us vs
  | [], _ => by simp [crossSqSum]
  | _ :: _, [] => by simp [crossSqSum]
  | u :: us, v :: vs => by
    unfold crossSqSum
    exact Int.add_nonneg (int_sq_nonneg _) (crossSqSum_nonneg x y us vs)

private theorem int_sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem int_add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

private theorem crossSqSum_identity (x y : Int) :
    ∀ us vs, us.length = vs.length →
      x * x * vecSqNorm vs + y * y * vecSqNorm us - 2 * x * y * vecDot us vs =
      crossSqSum x y us vs
  | [], [], _ => by
    simp [vecSqNorm, vecDot, crossSqSum]
  | u :: us, v :: vs, hlen => by
    have hsub : us.length = vs.length := by
      simp [List.length] at hlen
      exact hlen
    have ih := crossSqSum_identity x y us vs hsub
    simp only [vecSqNorm, vecDot, crossSqSum]
    rw [Int.mul_add (x * x), Int.mul_add (y * y), Int.mul_add (2 * x * y)]
    have hstep : (x * v - y * u) * (x * v - y * u) =
        x * x * (v * v) + y * y * (u * u) - 2 * x * y * (u * v) := by
      rw [int_sub_sq (x * v) (y * u)]
      have p1 : (x * v) * (x * v) = x * x * (v * v) := by
        rw [Int.mul_assoc, Int.mul_left_comm v x v, ← Int.mul_assoc]
      have p2 : (y * u) * (y * u) = y * y * (u * u) := by
        rw [Int.mul_assoc, Int.mul_left_comm u y u, ← Int.mul_assoc]
      have p3 : 2 * (x * v * (y * u)) = 2 * x * y * (u * v) := by
        have m1 : x * v * (y * u) = x * y * (u * v) := by
          rw [Int.mul_assoc x v (y * u), Int.mul_left_comm v y u, Int.mul_comm v u, ← Int.mul_assoc x y (u * v)]
        rw [m1, ← Int.mul_assoc 2 (x * y), ← Int.mul_assoc 2 x y]
      rw [p1, p2, p3]
      omega
    omega

theorem cauchy_schwarz_int :
    ∀ (us vs : List Int), us.length = vs.length →
      vecDot us vs * vecDot us vs ≤ vecSqNorm us * vecSqNorm vs
  | [], [], _ => by simp [vecDot, vecSqNorm]
  | u :: us, v :: vs, hlen => by
    have hsub : us.length = vs.length := by
      simp [List.length] at hlen
      exact hlen
    have ih := cauchy_schwarz_int us vs hsub
    have hcross := crossSqSum_nonneg u v us vs
    have hid := crossSqSum_identity u v us vs hsub
    simp only [vecDot, vecSqNorm]
    have eL : (u * u + vecSqNorm us) * (v * v + vecSqNorm vs) =
        (u * u) * (v * v) + u * u * vecSqNorm vs + v * v * vecSqNorm us + vecSqNorm us * vecSqNorm vs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (vecSqNorm us) (v * v)]
      omega
    have eR : (u * v + vecDot us vs) * (u * v + vecDot us vs) =
        (u * u) * (v * v) + 2 * u * v * vecDot us vs + vecDot us vs * vecDot us vs := by
      rw [int_add_sq (u * v) (vecDot us vs)]
      have eUV : (u * v) * (u * v) = (u * u) * (v * v) := by
        rw [Int.mul_assoc, Int.mul_left_comm v u v, ← Int.mul_assoc]
      have e2 : 2 * (u * v * vecDot us vs) = 2 * u * v * vecDot us vs := by
        rw [← Int.mul_assoc 2 (u * v), ← Int.mul_assoc 2 u v]
      rw [eUV, e2]
    rw [eL, eR]
    omega

theorem theorem2_lorentz_cone_self_duality
    (y t : Int) (z u : List Int) (hlen : z.length = u.length)
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hcone_z : vecSqNorm z ≤ y * y) (hcone_u : vecSqNorm u ≤ t * t) :
    0 ≤ y * t + vecDot z u := by
  have hcs := cauchy_schwarz_int z u hlen
  have hnorm_z : 0 ≤ vecSqNorm z := by
    clear hlen hcone_z hcone_u hcs
    induction z with
    | nil => simp [vecSqNorm]
    | cons a as ih =>
      unfold vecSqNorm
      exact Int.add_nonneg (int_sq_nonneg a) ih
  have hnorm_u : 0 ≤ vecSqNorm u := by
    clear hlen hcone_z hcone_u hcs
    induction u with
    | nil => simp [vecSqNorm]
    | cons a as ih =>
      unfold vecSqNorm
      exact Int.add_nonneg (int_sq_nonneg a) ih
  have hprod1 : vecSqNorm z * vecSqNorm u ≤ (y * y) * (t * t) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hcone_z hnorm_u)
                 (Int.mul_le_mul_of_nonneg_left hcone_u (int_sq_nonneg y))
  have hsq : vecDot z u * vecDot z u ≤ (y * t) * (y * t) := by
    have eYT : (y * t) * (y * t) = (y * y) * (t * t) := by
      rw [Int.mul_assoc, Int.mul_left_comm t y t, ← Int.mul_assoc]
    rw [eYT]
    exact Int.le_trans hcs hprod1
  have habs := int_abs_le_of_sq_le (Int.mul_nonneg hy ht) hsq
  omega

/-! ### Theorem 3: General Exact Integer/Rational LP Weak Duality Soundness -/

def listNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ listNonneg xs

def listLe : List Int → List Int → Prop
  | [], [] => True
  | a :: as, b :: bs => a ≤ b ∧ listLe as bs
  | _, _ => False

def vecAdd : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | [], bs => bs
  | as, [] => as

def vecScale (s : Int) : List Int → List Int
  | [] => []
  | a :: as => (s * a) :: vecScale s as

def vecZero : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: vecZero n

def dualLinComb : List Int → List (List Int) → Nat → List Int
  | y :: ys, row :: rows, n => vecAdd (vecScale y row) (dualLinComb ys rows n)
  | _, _, n => vecZero n

private theorem vecZero_length : ∀ n, (vecZero n).length = n
  | 0 => rfl
  | k + 1 => by simp [vecZero, vecZero_length k]

private theorem vecScale_length (s : Int) : ∀ r, (vecScale s r).length = r.length
  | [] => rfl
  | _ :: tl => by simp [vecScale, vecScale_length s tl]

def allLen (n : Nat) : List (List Int) → Prop
  | [] => True
  | r :: rows => r.length = n ∧ allLen n rows

private theorem vecAdd_length : ∀ u v, u.length = v.length → (vecAdd u v).length = u.length
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: us, _ :: vs, h => by
    have h' : us.length = vs.length := Nat.succ.inj h
    simp only [vecAdd, List.length_cons, vecAdd_length us vs h']

private theorem vecDot_zero_left : ∀ (n : Nat) (x : List Int), vecDot (vecZero n) x = 0
  | 0, _ => by simp [vecZero, vecDot]
  | _ + 1, [] => by simp [vecZero, vecDot]
  | n + 1, _ :: xs => by
    simp only [vecZero, vecDot, Int.zero_mul, Int.zero_add]
    exact vecDot_zero_left n xs

private theorem vecDot_scale_left (s : Int) : ∀ a x, vecDot (vecScale s a) x = s * vecDot a x
  | [], _ => by simp [vecScale, vecDot]
  | _ :: _, [] => by simp [vecScale, vecDot]
  | a :: as, x :: xs => by
    simp only [vecScale, vecDot]
    rw [vecDot_scale_left s as xs, Int.mul_add, Int.mul_assoc]

private theorem vecDot_add_left :
    ∀ a b x, a.length = b.length → vecDot (vecAdd a b) x = vecDot a x + vecDot b x
  | [], [], _, _ => by simp [vecAdd, vecDot]
  | _ :: _, _ :: _, [], _ => by simp [vecAdd, vecDot]
  | a :: as, b :: bs, x :: xs, hlen => by
    have hsub : as.length = bs.length := Nat.succ.inj hlen
    simp only [vecAdd, vecDot]
    rw [vecDot_add_left as bs xs hsub, Int.add_mul]
    omega

private theorem dualLinComb_length (n : Nat) :
    ∀ ys rows, allLen n rows → (dualLinComb ys rows n).length = n
  | [], _, _ => vecZero_length n
  | _ :: _, [], _ => vecZero_length n
  | y :: ys, r :: rows, hlen => by
    simp only [allLen] at hlen
    have ih := dualLinComb_length n ys rows hlen.2
    have hsc : (vecScale y r).length = n := by rw [vecScale_length, hlen.1]
    unfold dualLinComb
    rw [vecAdd_length _ _ (hsc.trans ih.symm), hsc]

private theorem vecDot_mono_left :
    ∀ a c x, listLe a c → listNonneg x → vecDot a x ≤ vecDot c x
  | [], [], _, _, _ => Int.le_refl 0
  | _ :: _, _ :: _, [], _, _ => Int.le_refl 0
  | a :: as, c :: cs, x :: xs, hle, hx => by
    simp only [listLe] at hle
    simp only [listNonneg] at hx
    simp only [vecDot]
    have h1 : a * x ≤ c * x := Int.mul_le_mul_of_nonneg_right hle.1 hx.1
    have h2 := vecDot_mono_left as cs xs hle.2 hx.2
    omega

def primalFeas (x : List Int) : List (List Int) → List Int → Prop
  | [], [] => True
  | r :: rows, b :: bs => b ≤ vecDot r x ∧ primalFeas x rows bs
  | _, _ => False

private theorem dual_sum_ge_rhs (n : Nat) (x : List Int) :
    ∀ ys rows bs,
      ys.length = rows.length → rows.length = bs.length →
      allLen n rows →
      listNonneg ys →
      primalFeas x rows bs →
      vecDot ys bs ≤ vecDot (dualLinComb ys rows n) x
  | [], [], [], _, _, _, _, _ => by
    simp [vecDot, dualLinComb, vecDot_zero_left]
  | y :: ys, r :: rows, b :: bs, h1, h2, hrlen, hyn, hfeas => by
    have h1' : ys.length = rows.length := Nat.succ.inj h1
    have h2' : rows.length = bs.length := Nat.succ.inj h2
    simp only [allLen] at hrlen
    simp only [listNonneg] at hyn
    simp only [primalFeas] at hfeas
    have ih := dual_sum_ge_rhs n x ys rows bs h1' h2' hrlen.2 hyn.2 hfeas.2
    have hsc_len : (vecScale y r).length = n := by rw [vecScale_length, hrlen.1]
    have hdl_len : (dualLinComb ys rows n).length = n := dualLinComb_length n ys rows hrlen.2
    simp only [vecDot, dualLinComb]
    rw [vecDot_add_left (vecScale y r) (dualLinComb ys rows n) x (hsc_len.trans hdl_len.symm)]
    rw [vecDot_scale_left y r x]
    have hm : y * b ≤ y * vecDot r x := Int.mul_le_mul_of_nonneg_left hfeas.1 hyn.1
    omega

theorem theorem3_lp_weak_duality_soundness
    (n : Nat) (x c ys bs : List Int) (rows : List (List Int))
    (h1 : ys.length = rows.length) (h2 : rows.length = bs.length)
    (hrlen : allLen n rows)
    (hx : listNonneg x) (hy : listNonneg ys)
    (hprimal : primalFeas x rows bs)
    (hdual : listLe (dualLinComb ys rows n) c) :
    vecDot ys bs ≤ vecDot c x :=
  Int.le_trans (dual_sum_ge_rhs n x ys rows bs h1 h2 hrlen hy hprimal)
               (vecDot_mono_left (dualLinComb ys rows n) c x hdual hx)

/-! ### Theorem 4: Concave 8-Vertex Box Minimum Principle (Constructive) -/

private theorem quad1d_convex_ident (u0 u1 u : Int) :
    (u1 - u) * (u0 * u0) + (u - u0) * (u1 * u1) - (u1 - u0) * (u * u) =
    (u1 - u0) * (u - u0) * (u1 - u) := by
  have h1 : (u1 - u0) * (u - u0) = u1 * u - u1 * u0 - u0 * u + u0 * u0 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1]
  rw [Int.sub_mul u1 u (u0 * u0), Int.sub_mul u u0 (u1 * u1), Int.sub_mul u1 u0 (u * u)]
  rw [Int.mul_sub (u1 * u - u1 * u0 - u0 * u + u0 * u0) u1 u]
  rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]
  have e1 : u1 * u * u1 = u * (u1 * u1) := by rw [Int.mul_comm u1 u, Int.mul_assoc]
  have e2 : u1 * u0 * u1 = u0 * (u1 * u1) := by rw [Int.mul_comm u1 u0, Int.mul_assoc]
  have e3 : u0 * u * u1 = u1 * u0 * u := by rw [Int.mul_comm (u0 * u) u1, ← Int.mul_assoc]
  have e4 : u0 * u0 * u1 = u1 * (u0 * u0) := Int.mul_comm _ _
  have e5 : u1 * u * u = u1 * (u * u) := Int.mul_assoc _ _ _
  have e6 : u0 * u * u = u0 * (u * u) := Int.mul_assoc _ _ _
  have e7 : u0 * u0 * u = u * (u0 * u0) := Int.mul_comm _ _
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

theorem quad1d_min_at_endpoints
    (K a c u0 u1 u L : Int)
    (hc : 0 ≤ c) (hlo : u0 ≤ u) (hhi : u ≤ u1)
    (h0 : L ≤ K + a * u0 - c * (u0 * u0))
    (h1 : L ≤ K + a * u1 - c * (u1 * u1)) :
    L ≤ K + a * u - c * (u * u) := by
  by_cases heq : u0 = u1
  · have hu : u = u0 := by omega
    rw [hu]; exact h0
  · have hpos : 0 < u1 - u0 := by omega
    have hw0 : 0 ≤ u1 - u := by omega
    have hw1 : 0 ≤ u - u0 := by omega
    have m0 : (u1 - u) * L ≤ (u1 - u) * (K + a * u0 - c * (u0 * u0)) :=
      Int.mul_le_mul_of_nonneg_left h0 hw0
    have m1 : (u - u0) * L ≤ (u - u0) * (K + a * u1 - c * (u1 * u1)) :=
      Int.mul_le_mul_of_nonneg_left h1 hw1
    have hdef : 0 ≤ c * ((u1 - u0) * (u - u0) * (u1 - u)) :=
      Int.mul_nonneg hc (Int.mul_nonneg (Int.mul_nonneg (by omega) hw1) hw0)
    have hL : (u1 - u) * L + (u - u0) * L = (u1 - u0) * L := by
      rw [← Int.add_mul]
      have : (u1 - u) + (u - u0) = u1 - u0 := by omega
      rw [this]
    have hK : (u1 - u) * K + (u - u0) * K = (u1 - u0) * K := by
      rw [← Int.add_mul]
      have : (u1 - u) + (u - u0) = u1 - u0 := by omega
      rw [this]
    have ha : (u1 - u) * (a * u0) + (u - u0) * (a * u1) = (u1 - u0) * (a * u) := by
      have s1 : (u1 - u) * (a * u0) = a * ((u1 - u) * u0) := by rw [Int.mul_left_comm]
      have s2 : (u - u0) * (a * u1) = a * ((u - u0) * u1) := by rw [Int.mul_left_comm]
      have s3 : (u1 - u0) * (a * u) = a * ((u1 - u0) * u) := by rw [Int.mul_left_comm]
      rw [s1, s2, s3, ← Int.mul_add]
      have mid : (u1 - u) * u0 + (u - u0) * u1 = (u1 - u0) * u := by
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_comm u0 u1, Int.mul_comm u u0, Int.mul_comm u u1]
        omega
      rw [mid]
    have hc_eq : (u1 - u) * (c * (u0 * u0)) + (u - u0) * (c * (u1 * u1)) - (u1 - u0) * (c * (u * u)) =
        c * ((u1 - u0) * (u - u0) * (u1 - u)) := by
      have s1 : (u1 - u) * (c * (u0 * u0)) = c * ((u1 - u) * (u0 * u0)) := by rw [Int.mul_left_comm]
      have s2 : (u - u0) * (c * (u1 * u1)) = c * ((u - u0) * (u1 * u1)) := by rw [Int.mul_left_comm]
      have s3 : (u1 - u0) * (c * (u * u)) = c * ((u1 - u0) * (u * u)) := by rw [Int.mul_left_comm]
      rw [s1, s2, s3, ← Int.mul_add, ← Int.mul_sub, quad1d_convex_ident]
    have e0 : (u1 - u) * (K + a * u0 - c * (u0 * u0)) =
        (u1 - u) * K + (u1 - u) * (a * u0) - (u1 - u) * (c * (u0 * u0)) := by
      rw [Int.mul_sub, Int.mul_add]
    have e1 : (u - u0) * (K + a * u1 - c * (u1 * u1)) =
        (u - u0) * K + (u - u0) * (a * u1) - (u - u0) * (c * (u1 * u1)) := by
      rw [Int.mul_sub, Int.mul_add]
    have eU : (u1 - u0) * (K + a * u - c * (u * u)) =
        (u1 - u0) * K + (u1 - u0) * (a * u) - (u1 - u0) * (c * (u * u)) := by
      rw [Int.mul_sub, Int.mul_add]
    have hmul_sum : (u1 - u0) * L ≤ (u1 - u0) * (K + a * u - c * (u * u)) := by omega
    by_cases hgoal : L ≤ K + a * u - c * (u * u)
    · exact hgoal
    · have hpos_prod : 0 < (u1 - u0) * (L - (K + a * u - c * (u * u))) :=
        Int.mul_pos hpos (by omega)
      rw [Int.mul_sub] at hpos_prod
      omega

def pointDualObj (K ah ap aq ch cpq h p q : Int) : Int :=
  K + ah * h + ap * p + aq * q - ch * (h * h) - cpq * (p * p + q * q)

theorem theorem4_concave_8vertex_minimum_principle
    (K ah ap aq ch cpq h0 h1 p0 p1 q0 q1 h p q L : Int)
    (hch : 0 ≤ ch) (hcpq : 0 ≤ cpq)
    (hh0 : h0 ≤ h) (hh1 : h ≤ h1)
    (hp0 : p0 ≤ p) (hp1 : p ≤ p1)
    (hq0 : q0 ≤ q) (hq1 : q ≤ q1)
    (v000 : L ≤ pointDualObj K ah ap aq ch cpq h0 p0 q0)
    (v001 : L ≤ pointDualObj K ah ap aq ch cpq h0 p0 q1)
    (v010 : L ≤ pointDualObj K ah ap aq ch cpq h0 p1 q0)
    (v011 : L ≤ pointDualObj K ah ap aq ch cpq h0 p1 q1)
    (v100 : L ≤ pointDualObj K ah ap aq ch cpq h1 p0 q0)
    (v101 : L ≤ pointDualObj K ah ap aq ch cpq h1 p0 q1)
    (v110 : L ≤ pointDualObj K ah ap aq ch cpq h1 p1 q0)
    (v111 : L ≤ pointDualObj K ah ap aq ch cpq h1 p1 q1) :
    L ≤ pointDualObj K ah ap aq ch cpq h p q := by
  have interp_q : ∀ H P,
      L ≤ pointDualObj K ah ap aq ch cpq H P q0 →
      L ≤ pointDualObj K ah ap aq ch cpq H P q1 →
      L ≤ pointDualObj K ah ap aq ch cpq H P q := by
    intro H P hqA hqB
    have key : ∀ Q, pointDualObj K ah ap aq ch cpq H P Q =
        (K + ah * H + ap * P - ch * (H * H) - cpq * (P * P)) + aq * Q - cpq * (Q * Q) := by
      intro Q; unfold pointDualObj; rw [Int.mul_add cpq]; omega
    rw [key q]; rw [key q0] at hqA; rw [key q1] at hqB
    exact quad1d_min_at_endpoints _ aq cpq q0 q1 q L hcpq hq0 hq1 hqA hqB
  have e00 := interp_q h0 p0 v000 v001
  have e01 := interp_q h0 p1 v010 v011
  have e10 := interp_q h1 p0 v100 v101
  have e11 := interp_q h1 p1 v110 v111
  have interp_p : ∀ H,
      L ≤ pointDualObj K ah ap aq ch cpq H p0 q →
      L ≤ pointDualObj K ah ap aq ch cpq H p1 q →
      L ≤ pointDualObj K ah ap aq ch cpq H p q := by
    intro H hpA hpB
    have key : ∀ P, pointDualObj K ah ap aq ch cpq H P q =
        (K + ah * H + aq * q - ch * (H * H) - cpq * (q * q)) + ap * P - cpq * (P * P) := by
      intro P; unfold pointDualObj; rw [Int.mul_add cpq]; omega
    rw [key p]; rw [key p0] at hpA; rw [key p1] at hpB
    exact quad1d_min_at_endpoints _ ap cpq p0 p1 p L hcpq hp0 hp1 hpA hpB
  have f0 := interp_p h0 e00 e01
  have f1 := interp_p h1 e10 e11
  have keyH : ∀ H, pointDualObj K ah ap aq ch cpq H p q =
      (K + ap * p + aq * q - cpq * (p * p + q * q)) + ah * H - ch * (H * H) := by
    intro H; unfold pointDualObj; omega
  rw [keyH h]; rw [keyH h0] at f0; rw [keyH h1] at f1
  exact quad1d_min_at_endpoints _ ah ch h0 h1 h L hch hh0 hh1 f0 f1

/-! ### Theorem 5: Fourier Cosine Lorentz Cone Equivalences & Symmetry Orbit Reduction -/

theorem theorem5_fourier_cones_and_symmetry_reduction
    (S F c d u b g : Int) :
    ((S - 2 * F) * (S - 2 * F) - ((S + 2 * F) * (S + 2 * F) + (2 * c) * (2 * c) + (2 * d) * (2 * d)) =
      -(8 * S * F) - 4 * (c * c + d * d))
    ∧
    (2 * (g * g) - 2 * (u * u + b * b) =
      4 * g * (u + g) - 2 * ((u + g) * (u + g) + b * b))
    ∧
    (∀ H p q : Int, 0 ≤ S → -2 * S ≤ H → H ≤ 2 * S → -S ≤ p → p ≤ S → -S ≤ q → q ≤ S →
      ∃ H' p' q' : Int,
        ((H' = H ∧ p' = p ∧ q' = q) ∨
         (H' = -H ∧ p' = p ∧ q' = -q) ∨
         (H' = -H ∧ p' = -p ∧ q' = -q) ∨
         (H' = H ∧ p' = -p ∧ q' = q)) ∧
        0 ≤ H' ∧ H' ≤ 2 * S ∧ 0 ≤ p' ∧ p' ≤ S ∧ -S ≤ q' ∧ q' ≤ S) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (S - 2 * F) * (S - 2 * F) = S * S - 4 * (S * F) + 4 * (F * F) := by
      rw [int_sub_sq S (2 * F)]
      have a1 : 2 * (S * (2 * F)) = 4 * (S * F) := by
        rw [Int.mul_left_comm S 2 F, ← Int.mul_assoc]; omega
      have a2 : (2 * F) * (2 * F) = 4 * (F * F) := by
        rw [Int.mul_assoc 2 F, Int.mul_left_comm F 2 F, ← Int.mul_assoc]; omega
      rw [a1, a2]
    have h2 : (S + 2 * F) * (S + 2 * F) = S * S + 4 * (S * F) + 4 * (F * F) := by
      rw [int_add_sq S (2 * F)]
      have a1 : 2 * (S * (2 * F)) = 4 * (S * F) := by
        rw [Int.mul_left_comm S 2 F, ← Int.mul_assoc]; omega
      have a2 : (2 * F) * (2 * F) = 4 * (F * F) := by
        rw [Int.mul_assoc 2 F, Int.mul_left_comm F 2 F, ← Int.mul_assoc]; omega
      rw [a1, a2]
    have h3 : (2 * c) * (2 * c) = 4 * (c * c) := by
      rw [Int.mul_assoc 2 c, Int.mul_left_comm c 2 c, ← Int.mul_assoc]; omega
    have h4 : (2 * d) * (2 * d) = 4 * (d * d) := by
      rw [Int.mul_assoc 2 d, Int.mul_left_comm d 2 d, ← Int.mul_assoc]; omega
    have h8 : 8 * S * F = 8 * (S * F) := Int.mul_assoc 8 S F
    rw [h1, h2, h3, h4, h8, Int.mul_add 4]
    omega
  · have h1 : (u + g) * (u + g) = u * u + 2 * (g * u) + g * g := by
      rw [int_add_sq u g, Int.mul_comm u g]
    have h2 : 4 * g * (u + g) = 4 * (g * u) + 4 * (g * g) := by
      rw [Int.mul_add, Int.mul_assoc 4 g u, Int.mul_assoc 4 g g]
    rw [h1, h2, Int.mul_add 2, Int.mul_add 2, Int.mul_add 2, Int.mul_add 2]
    have h3 : 2 * (2 * (g * u)) = 4 * (g * u) := by
      rw [← Int.mul_assoc]; omega
    rw [h3]
    omega
  · intro H p q hS hHlo hHhi hplo hphi hqlo hqhi
    rcases Int.le_total 0 p with hp | hp
    · rcases Int.le_total 0 H with hH | hH
      · exact ⟨H, p, q, Or.inl ⟨rfl, rfl, rfl⟩, hH, hHhi, hp, hphi, hqlo, hqhi⟩
      · exact ⟨-H, p, -q, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by omega, by omega, hp, hphi, by omega, by omega⟩
    · rcases Int.le_total 0 H with hH | hH
      · exact ⟨H, -p, q, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), hH, hHhi, by omega, by omega, hqlo, hqhi⟩
      · exact ⟨-H, -p, -q, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### Theorem 6: Separable Concave 5D Harmonic-Box Minimum Principle -/

def quad1d (a c u : Int) : Int := a * u - c * (u * u)

theorem theorem6_separable_concave_5d_minimum
    (K ah ap aq ack adk ch cpq ck : Int)
    (h0 h1 p0 p1 q0 q1 c0 c1 d0 d1 h p q u v : Int)
    (Lh Lp Lq Lc Ld : Int)
    (hch : 0 ≤ ch) (hcpq : 0 ≤ cpq) (hck : 0 ≤ ck)
    (hh : h0 ≤ h ∧ h ≤ h1) (hp : p0 ≤ p ∧ p ≤ p1) (hq : q0 ≤ q ∧ q ≤ q1)
    (hc : c0 ≤ u ∧ u ≤ c1) (hd : d0 ≤ v ∧ v ≤ d1)
    (bh0 : Lh ≤ quad1d ah ch h0) (bh1 : Lh ≤ quad1d ah ch h1)
    (bp0 : Lp ≤ quad1d ap cpq p0) (bp1 : Lp ≤ quad1d ap cpq p1)
    (bq0 : Lq ≤ quad1d aq cpq q0) (bq1 : Lq ≤ quad1d aq cpq q1)
    (bc0 : Lc ≤ quad1d ack ck c0) (bc1 : Lc ≤ quad1d ack ck c1)
    (bd0 : Ld ≤ quad1d adk ck d0) (bd1 : Ld ≤ quad1d adk ck d1) :
    K + Lh + Lp + Lq + Lc + Ld ≤
      K + quad1d ah ch h + quad1d ap cpq p + quad1d aq cpq q + quad1d ack ck u + quad1d adk ck v := by
  have gh : Lh ≤ quad1d ah ch h := by
    have := quad1d_min_at_endpoints 0 ah ch h0 h1 h Lh hch hh.1 hh.2 (by simpa [quad1d] using bh0) (by simpa [quad1d] using bh1)
    simpa [quad1d] using this
  have gp : Lp ≤ quad1d ap cpq p := by
    have := quad1d_min_at_endpoints 0 ap cpq p0 p1 p Lp hcpq hp.1 hp.2 (by simpa [quad1d] using bp0) (by simpa [quad1d] using bp1)
    simpa [quad1d] using this
  have gq : Lq ≤ quad1d aq cpq q := by
    have := quad1d_min_at_endpoints 0 aq cpq q0 q1 q Lq hcpq hq.1 hq.2 (by simpa [quad1d] using bq0) (by simpa [quad1d] using bq1)
    simpa [quad1d] using this
  have gc : Lc ≤ quad1d ack ck u := by
    have := quad1d_min_at_endpoints 0 ack ck c0 c1 u Lc hck hc.1 hc.2 (by simpa [quad1d] using bc0) (by simpa [quad1d] using bc1)
    simpa [quad1d] using this
  have gd : Ld ≤ quad1d adk ck v := by
    have := quad1d_min_at_endpoints 0 adk ck d0 d1 v Ld hck hd.1 hd.2 (by simpa [quad1d] using bd0) (by simpa [quad1d] using bd1)
    simpa [quad1d] using this
  omega

/-! ### Theorem 7: Exhaustive R^2 Harmonic Cover Tautology -/

def coversInterval (cursor target : Int) : List (Int × Int) → Prop
  | [] => target ≤ cursor
  | (lo, hi) :: rest => lo ≤ cursor ∧ coversInterval (if cursor ≤ hi then hi else cursor) target rest

def coversIntervalBool (cursor target : Int) : List (Int × Int) → Bool
  | [] => decide (target ≤ cursor)
  | (lo, hi) :: rest => decide (lo ≤ cursor) && coversIntervalBool (if cursor ≤ hi then hi else cursor) target rest

private theorem coversInterval_mem (cursor target x : Int) :
    ∀ ivs, coversInterval cursor target ivs → cursor < x → x < target →
      ∃ iv ∈ ivs, iv.1 ≤ x ∧ x ≤ iv.2
  | [], hcov, hcx, hxt => by
    simp only [coversInterval] at hcov
    omega
  | (lo, hi) :: rest, hcov, hcx, hxt => by
    simp only [coversInterval] at hcov
    by_cases hle : x ≤ hi
    · exact ⟨(lo, hi), List.Mem.head rest, by omega, hle⟩
    · have hnext : (if cursor ≤ hi then hi else cursor) < x := by
        split <;> omega
      rcases coversInterval_mem (if cursor ≤ hi then hi else cursor) target x rest hcov.2 hnext hxt with ⟨iv, hmem, h1, h2⟩
      exact ⟨iv, List.Mem.tail _ hmem, h1, h2⟩

theorem theorem7_r2_harmonic_cover_tautology
    (dBot dTop cLeft cRight : Int) (ivs : List (Int × Int))
    (hcov : coversInterval cLeft cRight ivs)
    (c d : Int) :
    (d ≤ dBot) ∨ (dTop ≤ d) ∨
    (dBot ≤ d ∧ d ≤ dTop ∧ (c ≤ cLeft ∨ cRight ≤ c ∨ ∃ iv ∈ ivs, iv.1 ≤ c ∧ c ≤ iv.2)) := by
  by_cases hdb : d ≤ dBot
  · exact Or.inl hdb
  · by_cases hdt : dTop ≤ d
    · exact Or.inr (Or.inl hdt)
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      by_cases hcl : c ≤ cLeft
      · exact Or.inl hcl
      · by_cases hcr : cRight ≤ c
        · exact Or.inr (Or.inl hcr)
        · exact Or.inr (Or.inr (coversInterval_mem cLeft cRight c ivs hcov (by omega) (by omega)))

/-! ### Theorem 8: Parseval-Overlap Subset & Ge2 Energy Sum Soundness Lemma -/

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

private theorem listSumInt_nonneg : ∀ xs, listNonneg xs → 0 ≤ listSumInt xs
  | [], _ => Int.le_refl 0
  | x :: xs, hx => by
    simp only [listNonneg] at hx
    simp only [listSumInt]
    exact Int.add_nonneg hx.1 (listSumInt_nonneg xs hx.2)

theorem theorem8_parseval_overlap_sum_soundness
    (u1 tail B p0sq : Int) (rest : List Int)
    (htail : 0 ≤ tail) (hrest : listNonneg rest)
    (hpar : u1 + listSumInt rest + tail ≤ B)
    (hp0 : p0sq ≤ u1) :
    (u1 + listSumInt rest ≤ B) ∧ (listSumInt rest ≤ B - p0sq) ∧ (0 ≤ listSumInt rest) := by
  have hr : 0 ≤ listSumInt rest := listSumInt_nonneg rest hrest
  exact ⟨by omega, by omega, hr⟩

end Erdos36Paper41Foundations
