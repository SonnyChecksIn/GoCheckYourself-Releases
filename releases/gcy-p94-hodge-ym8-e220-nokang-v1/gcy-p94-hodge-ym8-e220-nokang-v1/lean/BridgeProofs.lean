/-
  BridgeProofs.lean
  Standalone Zero-Mathlib Lean 4.34.1 Certification of the Y_m^8 (e = 220) <-> X_220^4 <-> X_110^4 <-> Z'' Bridge:
  - All-quantified parity, divisibility & conic-bundle theorems (for ALL m >= 2 / all Int):
      1. `odd_m_klein_num_odd`: for every odd m >= 2, ((m-1)^10 - 1) is odd (so 220 never divides d(m)).
      2. `s220_divides_klein_num`: for every m >= 2 with m % 220 in {30, 130, 150, 190}, (220 * m) divides ((m-1)^10 - 1).
      3. `conic_bundle_parametrization_identity`: exact all-quantified conic-bundle parametrization Psi on Z''_mod.
  - Concrete kernel-decided certificates (`by decide`):
      4. `cert_Y2_8_smooth_quadric`: 10x10 Hessian 2M of Y_2^8 has exact right-inverse B with (2M) * B = -2 * I_10.
      5. `cert_e220_orbit_and_lefschetz_bridge`:
           [38, 58, 78, 158, 218] ++ [110] = 2 * [19, 29, 39, 55, 79, 109],
           109 * [19, 29, 39, 55, 79, 109] mod 110 = W_110_2 = [1, 31, 55, 71, 81, 91],
           219 * [38, 58, 78, 110, 158, 218] mod 220 = 2 * W_110_2 = [2, 62, 110, 142, 162, 182],
           W_110_m220 = [1, 62, 111, 142, 162, 182] links to 2 * W_110_2 via grade-2 Hodge [1, 110, 111, 218].
      6. `cert_Zpp_descent_and_conic_bundle`:
           8 S_5-blocks in M_ord(W_110_2) with 0 leak into H_{alpha_2}^perp \ M_ord(W_110_2),
           37-term Newton p_11 evaluations, smooth conic fiber (1, -3, -3, -1), h^{4,0}(Z'') = 0 degree bound.
      7. `cert_w110_d220_f2_parity_obstruction`:
           phi_220 orthogonal mod 2 to all 1,449 D_220 + S_tilde_220 generators,
           parity 1 on rem_tup, 2*W_110_2, and all 4 alpha0(8, 220, m) for m in {30, 130, 150, 190}.
-/

import HodgeChecker

namespace BridgeProofs

open HodgeCheck

/-! ### Section 1: Pure List/Tuple/Polynomial Primitives -/

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthNat xs n

def nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthInt xs n

def scaleTuple (m c : Nat) (tup : List Nat) : List Nat :=
  tup.map (fun a => (c * a) % m)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertSorted x ys

def sortNat (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSorted x acc) []

def isPrimitiveTuple (m : Nat) (tup : List Nat) : Bool :=
  tup.foldl Nat.gcd m == 1

def applyPerm6 (p tup : List Nat) : List Nat :=
  (List.range 6).map (fun j => nthNat tup (nthNat p j))

def lexLtNat : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x < y then true else if x > y then false else lexLtNat xs ys
  | _, _ => false

def unitsList (m : Nat) : List Nat :=
  (List.range m).filter (fun t => t ≥ 1 && Nat.gcd t m == 1)

def powModN (base exp m : Nat) : Nat :=
  let rec go (e acc : Nat) : Nat :=
    match e with
    | 0 => acc
    | k + 1 => go k ((acc * base) % m)
  go exp (1 % m)

def evalPoly5 (terms : List (Int × List Nat)) (vals : List Int) : Int :=
  terms.foldl (fun acc (c, exps) =>
    let mon := (List.range 5).foldl (fun prod i =>
      let e := nthNat exps i
      let v := match vals[i]? with | some x => x | none => 0
      prod * (v ^ e)) (1 : Int)
    acc + c * mon) 0

/-! ### Section 2: All-Quantified Parity, Divisibility & Conic-Bundle Theorems -/

/-- Exact quotient polynomial D(x) = (x - 2) * (a^4 + a^3 + a^2 + a + 1), a = (x - 1)^2,
    such that (x - 1)^10 - 1 = x * D(x) identically over Int. -/
def kleinDivPoly10 (x : Int) : Int :=
  let a := (x - 1) * (x - 1)
  (x - 2) * (a * a * a * a + a * a * a + a * a + a + 1)

theorem klein_div_poly10_factor (x : Int) :
    (x - 1) ^ 10 - 1 = x * kleinDivPoly10 x := by
  let a : Int := (x - 1) * (x - 1)
  have ha : (x - 1) ^ 2 = a := by rw [Int.pow_succ, Int.pow_one]
  have h10 : (x - 1) ^ 10 = a * a * a * a * a := by
    have hpow : (10 : Nat) = 2 * 5 := rfl
    rw [hpow, Int.pow_mul, ha]
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]
  have htele : a * a * a * a * a - 1 = (a - 1) * (a * a * a * a + a * a * a + a * a + a + 1) := by
    simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
    omega
  have ha1 : a - 1 = x * (x - 2) := by
    dsimp [a]
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  dsimp [kleinDivPoly10]
  rw [h10, htele, ha1, Int.mul_assoc]

theorem int_mod_220_eq_of_sub {a b : Int} (h : (220 : Int) ∣ (a - b)) :
    a % 220 = b % 220 := by
  rcases h with ⟨k, hk⟩
  have ha : a = b + 220 * k := by omega
  rw [ha, Int.add_mul_emod_self_left]

theorem klein_div_poly10_mod220 (x r : Int) (hx : x % 220 = r % 220) :
    kleinDivPoly10 x % 220 = kleinDivPoly10 r % 220 := by
  have hdvd : (220 : Int) ∣ (x - r) := by
    have hsub : (x - r) % 220 = 0 := by
      rw [Int.sub_emod, hx, Int.sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hsub
  rcases hdvd with ⟨k, hk⟩
  have hxr : x = r + 220 * k := by omega
  have hdiff_mul : ∀ u v du dv : Int, (220 : Int) ∣ (u - v) → (220 : Int) ∣ (du - dv) →
      (220 : Int) ∣ (u * du - v * dv) := by
    intro u v du dv ⟨k1, hk1⟩ ⟨k2, hk2⟩
    refine ⟨k1 * du + v * k2, ?_⟩
    have : u * du - v * dv = (u - v) * du + v * (du - dv) := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    rw [this, hk1, hk2]
    rw [Int.mul_assoc, Int.mul_comm v (220 * k2), Int.mul_assoc, Int.mul_comm k2 v]
    rw [← Int.mul_add]
  have h1 : (220 : Int) ∣ ((x - 1) - (r - 1)) := ⟨k, by omega⟩
  have h2 : (220 : Int) ∣ ((x - 2) - (r - 2)) := ⟨k, by omega⟩
  let ax := (x - 1) * (x - 1)
  let ar := (r - 1) * (r - 1)
  have ha : (220 : Int) ∣ (ax - ar) := hdiff_mul (x - 1) (r - 1) (x - 1) (r - 1) h1 h1
  have ha2 : (220 : Int) ∣ (ax * ax - ar * ar) := hdiff_mul ax ar ax ar ha ha
  have ha3 : (220 : Int) ∣ (ax * ax * ax - ar * ar * ar) := hdiff_mul (ax * ax) (ar * ar) ax ar ha2 ha
  have ha4 : (220 : Int) ∣ (ax * ax * ax * ax - ar * ar * ar * ar) :=
    hdiff_mul (ax * ax * ax) (ar * ar * ar) ax ar ha3 ha
  have hsum : (220 : Int) ∣ ((ax * ax * ax * ax + ax * ax * ax + ax * ax + ax + 1) -
      (ar * ar * ar * ar + ar * ar * ar + ar * ar + ar + 1)) := by
    rcases ha with ⟨ka, hka⟩
    rcases ha2 with ⟨ka2, hka2⟩
    rcases ha3 with ⟨ka3, hka3⟩
    rcases ha4 with ⟨ka4, hka4⟩
    refine ⟨ka4 + ka3 + ka2 + ka, ?_⟩
    omega
  have hfull : (220 : Int) ∣ (kleinDivPoly10 x - kleinDivPoly10 r) :=
    hdiff_mul (x - 2) (r - 2)
      (ax * ax * ax * ax + ax * ax * ax + ax * ax + ax + 1)
      (ar * ar * ar * ar + ar * ar * ar + ar * ar + ar + 1)
      h2 hsum
  exact int_mod_220_eq_of_sub hfull

theorem klein_div_poly10_s220_zero :
    kleinDivPoly10 30 % 220 = 0 ∧
    kleinDivPoly10 130 % 220 = 0 ∧
    kleinDivPoly10 150 % 220 = 0 ∧
    kleinDivPoly10 190 % 220 = 0 := by
  decide

/-- All-quantified Law 1: For EVERY m >= 2 with [m]_220 in S_220 = {30, 130, 150, 190},
    (220 * m) divides ((m - 1)^10 - 1), i.e., 220 divides d(m) = ((m-1)^10 - 1) / m. -/
theorem s220_divides_klein_num (m : Nat) (_hm : m ≥ 2)
    (hs : m % 220 = 30 ∨ m % 220 = 130 ∨ m % 220 = 150 ∨ m % 220 = 190) :
    (220 * m) ∣ ((m - 1) ^ 10 - 1) := by
  have hge1 : m ≥ 1 := by omega
  have hcast_num : (((m - 1) ^ 10 - 1 : Nat) : Int) = ((m : Int) - 1) ^ 10 - 1 := by
    have hpow_ge : (m - 1) ^ 10 ≥ 1 := Nat.pow_le_pow_left (by omega : m - 1 ≥ 1) 10
    rw [Int.ofNat_sub hpow_ge, Int.natCast_pow, Int.ofNat_sub hge1]
    rfl
  have hfac : ((m : Int) - 1) ^ 10 - 1 = (m : Int) * kleinDivPoly10 (m : Int) :=
    klein_div_poly10_factor (m : Int)
  have hmod : kleinDivPoly10 (m : Int) % 220 = 0 := by
    have hz := klein_div_poly10_s220_zero
    rcases hs with h | h | h | h
    · have hmx : (m : Int) % 220 = (30 : Int) % 220 := by omega
      rw [klein_div_poly10_mod220 (m : Int) 30 hmx]; exact hz.1
    · have hmx : (m : Int) % 220 = (130 : Int) % 220 := by omega
      rw [klein_div_poly10_mod220 (m : Int) 130 hmx]; exact hz.2.1
    · have hmx : (m : Int) % 220 = (150 : Int) % 220 := by omega
      rw [klein_div_poly10_mod220 (m : Int) 150 hmx]; exact hz.2.2.1
    · have hmx : (m : Int) % 220 = (190 : Int) % 220 := by omega
      rw [klein_div_poly10_mod220 (m : Int) 190 hmx]; exact hz.2.2.2
  have hdvd_int : (220 : Int) ∣ kleinDivPoly10 (m : Int) := Int.dvd_of_emod_eq_zero hmod
  rcases hdvd_int with ⟨q, hq⟩
  have hdvd_num_int : ((220 * m : Nat) : Int) ∣ (((m - 1) ^ 10 - 1 : Nat) : Int) := by
    refine ⟨q, ?_⟩
    rw [hcast_num, hfac, hq]
    simp only [Int.natCast_mul]
    rw [Int.mul_comm (m : Int) ((220 : Int) * q), Int.mul_assoc, Int.mul_comm q (m : Int), ← Int.mul_assoc]
    rfl
  exact Int.ofNat_dvd.mp hdvd_num_int

/-- All-quantified Law 2: For EVERY odd m >= 2, ((m - 1)^10 - 1) is odd (so 220 never divides d(m)). -/
theorem odd_m_klein_num_odd (m : Nat) (hm2 : m ≥ 2) (hodd : m % 2 = 1) :
    ((m - 1) ^ 10 - 1) % 2 = 1 := by
  have heven : (m - 1) % 2 = 0 := by omega
  have hm3 : m ≥ 3 := by omega
  have hge2 : (m - 1) ^ 10 ≥ 2 := by
    have h1 : (m - 1) ^ 10 ≥ 2 ^ 10 := Nat.pow_le_pow_left (by omega) 10
    omega
  have hpow_even : (m - 1) ^ 10 % 2 = 0 := by
    rw [Nat.pow_succ, Nat.mul_mod, heven]
    simp
  omega

/-- All-quantified Law 3: Exact conic-bundle rational parametrization identity Psi on Z''_mod. -/
theorem conic_bundle_parametrization_identity (c2 c1 c0 u y t : Int) (hy : y * y = u * c0) :
    let d := t * t - u * c2
    let n4 := u * c1 - 2 * y * t
    let nq := -y * (t * t) + u * c1 * t - u * c2 * y
    nq * nq = u * (c2 * (n4 * n4) + c1 * (n4 * d) + c0 * (d * d)) := by
  intro d n4 nq
  have hNq : nq = y * d + t * n4 := by
    dsimp [nq, d, n4]
    have hy1 : y * (t * t - u * c2) = y * (t * t) - u * c2 * y := by
      rw [Int.mul_sub, Int.mul_comm y (u * c2)]
    have ht1 : t * (u * c1 - 2 * y * t) = u * c1 * t - 2 * y * t * t := by
      rw [Int.mul_sub, Int.mul_comm t (u * c1), Int.mul_comm t (2 * y * t)]
    have h2 : 2 * y * t * t = y * (t * t) + y * (t * t) := by
      have htwo : (2 : Int) = 1 + 1 := rfl
      rw [htwo, Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_assoc]
    have hneg : -y * (t * t) = -(y * (t * t)) := Int.neg_mul y (t * t)
    rw [hy1, ht1, h2, hneg]
    omega
  rw [hNq]
  have hL : (y * d + t * n4) * (y * d + t * n4) = (y * y) * (d * d) + (n4 * d) * (2 * y * t) + (t * t) * (n4 * n4) := by
    simp only [Int.add_mul, Int.mul_add]
    have ha : y * d * (y * d) = y * y * (d * d) := by
      calc y * d * (y * d) = y * (d * y) * d := by simp only [Int.mul_assoc]
        _ = y * (y * d) * d := by rw [Int.mul_comm d y]
        _ = y * y * (d * d) := by simp only [Int.mul_assoc]
    have hb : y * d * (t * n4) + t * n4 * (y * d) = n4 * d * (2 * y * t) := by
      have h1 : y * d * (t * n4) = n4 * d * (y * t) := by
        calc y * d * (t * n4) = n4 * (t * (y * d)) := by
              rw [Int.mul_comm (y * d) (t * n4), Int.mul_comm t n4, Int.mul_assoc]
          _ = n4 * (d * (y * t)) := by
              rw [Int.mul_comm y d, Int.mul_comm t (d * y), Int.mul_assoc]
          _ = n4 * d * (y * t) := by rw [Int.mul_assoc]
      have h2 : t * n4 * (y * d) = n4 * d * (y * t) := by
        rw [Int.mul_comm (t * n4) (y * d), h1]
      rw [h1, h2]
      have htwo : 2 * y * t = y * t + y * t := by
        have : (2 : Int) = 1 + 1 := rfl
        rw [this, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [htwo, Int.mul_add]
    have hc : t * n4 * (t * n4) = t * t * (n4 * n4) := by
      calc t * n4 * (t * n4) = t * (n4 * t) * n4 := by simp only [Int.mul_assoc]
        _ = t * (t * n4) * n4 := by rw [Int.mul_comm n4 t]
        _ = t * t * (n4 * n4) := by simp only [Int.mul_assoc]
    rw [ha, hc]
    omega
  rw [hL, hy]
  have hd1 : n4 * d * (2 * y * t) - u * (c1 * (n4 * d)) = n4 * d * (-n4) := by
    have hcomm : u * (c1 * (n4 * d)) = n4 * d * (u * c1) := by
      rw [Int.mul_comm c1 (n4 * d), ← Int.mul_assoc, Int.mul_comm u (n4 * d), Int.mul_assoc]
    rw [hcomm, ← Int.mul_sub]
    congr 1
    dsimp [n4]
    omega
  have hd2 : t * t * (n4 * n4) - u * (c2 * (n4 * n4)) = (n4 * n4) * d := by
    have hcomm1 : t * t * (n4 * n4) = (n4 * n4) * (t * t) := Int.mul_comm (t * t) (n4 * n4)
    have hcomm2 : u * (c2 * (n4 * n4)) = (n4 * n4) * (u * c2) := by
      rw [Int.mul_comm c2 (n4 * n4), ← Int.mul_assoc, Int.mul_comm u (n4 * n4), Int.mul_assoc]
    rw [hcomm1, hcomm2, ← Int.mul_sub]
  have hzero : n4 * d * (-n4) + (n4 * n4) * d = 0 := by
    have h1 : n4 * d * (-n4) = -(n4 * n4 * d) := by
      rw [Int.mul_neg, Int.mul_assoc, Int.mul_comm d n4, ← Int.mul_assoc]
    rw [h1]
    omega
  have huc0 : u * (c0 * (d * d)) = u * c0 * (d * d) := (Int.mul_assoc u c0 (d * d)).symm
  rw [Int.mul_add, Int.mul_add, huc0]
  omega

/-! ### Section 3: Data Anchors & Kernel-Decided Bridge Certificates -/

def orbW110b : List Nat := [1, 31, 55, 71, 81, 91]
def orbW110m220 : List Nat := [1, 62, 111, 142, 162, 182]
def rem5E220 : List Nat := [38, 58, 78, 158, 218]
def rem6E220 : List Nat := [38, 58, 78, 110, 158, 218]
def red110FromE220 : List Nat := [19, 29, 39, 55, 79, 109]
def twoW110b : List Nat := [2, 62, 110, 142, 162, 182]

def p11Terms : List (Int × List Nat) :=
  [((11 : Int), [0, 0, 1, 2, 0]), ((11 : Int), [0, 0, 2, 0, 1]), ((22 : Int), [0, 1, 0, 1, 1]),
   ((-11 : Int), [0, 1, 3, 0, 0]), ((-33 : Int), [0, 2, 1, 1, 0]), ((-11 : Int), [0, 3, 0, 0, 1]),
   ((11 : Int), [0, 4, 1, 0, 0]), ((11 : Int), [1, 0, 0, 0, 2]), ((-33 : Int), [1, 0, 2, 1, 0]),
   ((-33 : Int), [1, 1, 0, 2, 0]), ((-66 : Int), [1, 1, 1, 0, 1]), ((66 : Int), [1, 2, 2, 0, 0]),
   ((44 : Int), [1, 3, 0, 1, 0]), ((-11 : Int), [1, 5, 0, 0, 0]), ((-33 : Int), [2, 0, 0, 1, 1]),
   ((22 : Int), [2, 0, 3, 0, 0]), ((132 : Int), [2, 1, 1, 1, 0]), ((66 : Int), [2, 2, 0, 0, 1]),
   ((-110 : Int), [2, 3, 1, 0, 0]), ((22 : Int), [3, 0, 0, 2, 0]), ((44 : Int), [3, 0, 1, 0, 1]),
   ((-110 : Int), [3, 1, 2, 0, 0]), ((-110 : Int), [3, 2, 0, 1, 0]), ((55 : Int), [3, 4, 0, 0, 0]),
   ((-55 : Int), [4, 0, 1, 1, 0]), ((-55 : Int), [4, 1, 0, 0, 1]), ((165 : Int), [4, 2, 1, 0, 0]),
   ((33 : Int), [5, 0, 2, 0, 0]), ((66 : Int), [5, 1, 0, 1, 0]), ((-77 : Int), [5, 3, 0, 0, 0]),
   ((11 : Int), [6, 0, 0, 0, 1]), ((-77 : Int), [6, 1, 1, 0, 0]), ((-11 : Int), [7, 0, 0, 1, 0]),
   ((44 : Int), [7, 2, 0, 0, 0]), ((11 : Int), [8, 0, 1, 0, 0]), ((-11 : Int), [9, 1, 0, 0, 0]),
   ((1 : Int), [11, 0, 0, 0, 0])]

def phi220Ones : List Nat :=
  [38, 40, 41, 45, 46, 49, 51, 52, 53, 54, 56, 57, 58, 59, 61, 64, 68, 70, 71, 75,
   76, 78, 81, 82, 83, 84, 87, 90, 91, 129, 130, 133, 136, 137, 138, 139, 142, 144,
   145, 149, 150, 152, 156, 159, 161, 162, 163, 164, 166, 167, 168, 169, 171, 174,
   175, 179, 180, 182]

def y2Hessian2M : List (List Int) :=
  (List.range 10).map (fun i =>
    (List.range 10).map (fun j =>
      if (j + 10 - i) % 10 == 1 || (j + 10 - i) % 10 == 9 then (1 : Int) else 0))

def y2HalfAdjB : List (List Int) :=
  [[0, -1, 0, 1, 0, -1, 0, 1, 0, -1],
   [-1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
   [0, -1, 0, -1, 0, 1, 0, -1, 0, 1],
   [1, 0, -1, 0, -1, 0, 1, 0, -1, 0],
   [0, 1, 0, -1, 0, -1, 0, 1, 0, -1],
   [-1, 0, 1, 0, -1, 0, -1, 0, 1, 0],
   [0, -1, 0, 1, 0, -1, 0, -1, 0, 1],
   [1, 0, -1, 0, 1, 0, -1, 0, -1, 0],
   [0, 1, 0, -1, 0, 1, 0, -1, 0, -1],
   [-1, 0, 1, 0, -1, 0, 1, 0, -1, 0]]

def matMulInt (a b : List (List Int)) : List (List Int) :=
  let n := a.length
  (List.range n).map (fun i =>
    let rowA := match a[i]? with | some r => r | none => []
    (List.range n).map (fun j =>
      (List.range n).foldl (fun acc k =>
        let colB := match b[k]? with | some r => nthInt r j | none => 0
        acc + nthInt rowA k * colB) 0))

def negTwoId10 : List (List Int) :=
  (List.range 10).map (fun i =>
    (List.range 10).map (fun j => if i == j then (-2 : Int) else 0))

/-- Certificate 1: Y_2^8 is a smooth 8-dimensional quadric: (2M) * B = -2 * I_10. -/
theorem cert_Y2_8_smooth_quadric :
    matMulInt y2Hessian2M y2HalfAdjB = negTwoId10 := by
  decide

/-- Certificate 2: Exact bridge between rem_tup = [38, 58, 78, 158, 218] (e=220),
    2*W_110_2 = [2, 62, 110, 142, 162, 182], W_110_2 = [1, 31, 55, 71, 81, 91],
    and W_110_m220 = [1, 62, 111, 142, 162, 182] via [1, 110, 111, 218]. -/
theorem cert_e220_orbit_and_lefschetz_bridge :
    sortNat (rem5E220 ++ [110]) = rem6E220 ∧
    checkHodge rem6E220 220 = true ∧
    rem6E220 = red110FromE220.map (· * 2) ∧
    checkHodge red110FromE220 110 = true ∧
    isPrimitiveTuple 110 red110FromE220 = true ∧
    sortNat (scaleTuple 110 109 red110FromE220) = orbW110b ∧
    twoW110b = orbW110b.map (· * 2) ∧
    sortNat (scaleTuple 220 219 rem6E220) = twoW110b ∧
    checkHodge orbW110m220 220 = true ∧
    checkHodge [1, 110, 111, 218] 220 = true ∧
    sortNat (orbW110m220 ++ [2, 110]) = sortNat (twoW110b ++ [1, 111]) := by
  decide

def checkMordW110bS5Descent : Bool :=
  let m := 110
  let alpha := orbW110b
  let us := unitsList m
  let mord := us.map (fun t => scaleTuple m t alpha)
  let nonMordHperp := ((List.range m).filter (fun k =>
    k >= 1 && Nat.gcd k m > 1 && !((scaleTuple m k alpha).any (· == 0)))).map (fun k => scaleTuple m k alpha)
  let mordCoprime := mord.all (fun b =>
    [0, 1, 3, 4, 5].all (fun j => Nat.gcd (nthNat b j) m == 1))
  let nonMordNotCoprime := nonMordHperp.all (fun x =>
    Nat.gcd (nthNat x 0) m > 1)
  let perm5 := [1, 4, 2, 0, 5, 3]
  let perm5PreservesMord := mord.all (fun b => mord.contains (applyPerm6 perm5 b))
  let blocksCount := mord.countP (fun b =>
    let cyc := (List.range 5).map (fun e => scaleTuple m (powModN 31 e m) b)
    let minInCyc := cyc.foldl (fun best x => if lexLtNat x best then x else best) b
    b == minInCyc)
  mordCoprime && nonMordNotCoprime && perm5PreservesMord && blocksCount == 8 && us.length == 40

/-- Certificate 3: S_5 conic bundle Z'' (p_11 evaluations, smooth fiber, zero-leak 8-block descent). -/
theorem cert_Zpp_descent_and_conic_bundle :
    evalPoly5 p11Terms [5, 10, 10, 5, 1] = 5 ∧
    evalPoly5 p11Terms [3, 2, 0, 0, 0] = 2049 ∧
    evalPoly5 p11Terms [1, (-3 : Int), (-3 : Int), 0, (-1 : Int)] = -428 ∧
    evalPoly5 p11Terms [1, (-3 : Int), (-3 : Int), 1, (-1 : Int)] = -681 ∧
    evalPoly5 p11Terms [1, (-3 : Int), (-3 : Int), (-1 : Int), (-1 : Int)] = 1 ∧
    ((-88 : Int) ≠ 0 ∧ (341 : Int) * 341 - 4 * (-88) * 428 = 266937) ∧
    ((1 : Int) * 1 = (-1 : Int) * ((-88 : Int) * (-1) * (-1) + 341 * (-1) + 428)) ∧
    ([1, 3, 5, 7, 9].all (fun j => 6 * j - 5 - 11 * (j / 2) < 10) = true) ∧
    checkMordW110bS5Descent = true := by
  decide

def phi220Mask : Nat :=
  phi220Ones.foldl (fun acc x => acc + (1 <<< x)) 0

def phi220DotMod2 (tup : List Nat) : Nat :=
  (tup.foldl (fun acc x => if phi220Mask.testBit x then acc + 1 else acc) 0) % 2

def d220AndSTildeGens : List (List Nat) :=
  let divs := (List.range 221).filter (fun s => s ≥ 2 && 220 % s == 0)
  divs.flatMap fun sub_d =>
    let scale := 220 / sub_d
    let dPairs := (List.range (sub_d / 2)).filter (· ≥ 1) |>.map fun i =>
      [(i * scale) % 220, ((sub_d - i) * scale) % 220]
    let dHalf := if sub_d % 2 == 0 then [[((sub_d / 2) * scale) % 220]] else []
    let primes := [2, 5, 11].filter (fun p => sub_d % p == 0)
    let sGens := primes.flatMap fun p =>
      let step := sub_d / p
      ((List.range sub_d).filter (fun i => i ≥ 1 && i % step != 0)).map fun i =>
        let front := (List.range p).map (fun r => (((i + r * step) % sub_d) * scale) % 220)
        let tail := [((p * sub_d - p * i) % sub_d * scale) % 220]
        if p == 2 then front ++ tail ++ [((sub_d / 2) * scale) % 220] else front ++ tail
    dPairs ++ dHalf ++ sGens

def checkPhi220Obstruction : Bool :=
  let gens := d220AndSTildeGens
  let gensZero := gens.all (fun g => phi220DotMod2 g == 0)
  let targets := [rem5E220, rem6E220, twoW110b] ++
    ([30, 130, 150, 190].map (fun m => (List.range 10).map (fun j => powModN ((221 - m) % 220) j 220)))
  let targetsOne := targets.all (fun t => phi220DotMod2 t == 1)
  gens.length == 1449 && gensZero && targetsOne

/-- Certificate 4: Job 075 F_2 parity wall at d = 220 across all 1,449 D_220 + S_tilde_220 gens. -/
theorem cert_w110_d220_f2_parity_obstruction :
    checkPhi220Obstruction = true := by
  decide

end BridgeProofs
