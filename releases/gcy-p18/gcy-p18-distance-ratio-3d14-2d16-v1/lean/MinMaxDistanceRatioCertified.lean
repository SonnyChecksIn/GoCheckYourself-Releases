/-
  MinMaxDistanceRatioCertified.lean
  Standalone zero-Mathlib Lean 4.34.1 certification (trustLevel = 0, complete kernel proofs, zero warnings)
  for exact integer-lattice upper bounds on the Min-to-Max Squared Distance Ratio Problem:
    - 3D, n = 14 points (91 pairwise distances):
        R_3(pts3d14) = 1000000000001944382221889 / 240050882648986211987529
                     < 41657834746 / 10^10 = 4.1657834746
        rho_3(pts3d14)^2 < (20410251039 / 10^10)^2 = 2.0410251039^2
        secondary comparisons: strictly below 4.165783989 (Berthold / FICO Xpress, June 2025)
        and 4.165849767 (Novikov et al. / Georgiev et al., 2025);
        certified ceiling 4.1657834746 matches the uncertified float64 AdaEvolve value in Wu et al. (2026) Table A11
    - 2D, n = 16 points (120 pairwise distances):
        R_2(pts2d16) = 1000000000001114328323061 / 77584154146925121269417
                     < 12889229908 / 10^9 = 12.889229908
        rho_2(pts2d16)^2 < (35901573654 / 10^10)^2 = 3.5901573654^2
        secondary comparisons: strictly below 12.88924 (Berthold et al., Jan 2026 Table 1),
        12.889246743 (Berthold / FICO Xpress, June 2025), and 12.889266112 (Novikov et al. / Georgiev et al., 2025);
        auxiliary rational check below 12.889230 (Together AI GitHub README 6-decimal rounded display;
        note the live EinsteinArena leaderboard shows 12.8892299 and full-precision float64 is 12.889229907717521,
        7.22e-11 tighter than this D = 10^12 integer-quantized witness)

  Every pairwise squared Euclidean distance is certified in exact Int arithmetic with
  pure kernel `decide` only (zero floating-point arithmetic, zero compiler trust).
-/

namespace MinMaxDistCertified

structure Pt2 where
  x : Int
  y : Int
deriving DecidableEq, Repr

structure Pt3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def dist2_2d (a b : Pt2) : Int :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y)

def dist2_3d (a b : Pt3) : Int :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y) + (a.z - b.z) * (a.z - b.z)

/-! ### Part 1: General Ratio Sandwich Lemma + Pairwise Checker Soundness -/

/-- Exact ratio sandwich: if every pair satisfies `lo <= d2 <= hi` with `0 < lo`,
    `0 < den`, `0 < num`, and `hi * den < num * lo`, then every pair `(dmax, dmin)`
    satisfies `dmax * den < num * dmin`. -/
theorem ratio_sandwich (lo hi num den : Int)
    (_hlo : 0 < lo) (hden : 0 < den) (hnum : 0 < num)
    (hbound : hi * den < num * lo)
    (dmax dmin : Int) (h1 : dmax ≤ hi) (h2 : lo ≤ dmin) :
    dmax * den < num * dmin := by
  have hm1 : dmax * den ≤ hi * den := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hden)
  have hm2 : num * lo ≤ num * dmin := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hnum)
  exact Int.lt_of_le_of_lt hm1 (Int.lt_of_lt_of_le hbound hm2)

/-- Generic boolean list-all checker avoiding quotient-dependent simp lemmas. -/
def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAll p xs

theorem listAll_sound {α : Type} (p : α → Bool) :
    ∀ (ls : List α), listAll p ls = true →
      ∀ (i : Nat) (hi : i < ls.length), p ls[i] = true
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hok, 0, _ => by
    cases hx : p x
    · simp [listAll, hx] at hok
    · exact hx
  | x :: xs, hok, i' + 1, hi => by
    have htail : listAll p xs = true := by
      cases hx : p x <;> simp [listAll, hx] at hok <;> exact hok
    exact listAll_sound p xs htail i' (Nat.lt_of_succ_lt_succ hi)

/-- Generic pairwise boolean checker over all ordered pairs `i < j`. -/
def allPairsCheck {α : Type} (pred : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => listAll (fun y => pred x y) xs && allPairsCheck pred xs

theorem allPairsCheck_sound {α : Type} (pred : α → α → Bool) :
    ∀ (ls : List α), allPairsCheck pred ls = true →
      ∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length),
        i < j → pred ls[i] ls[j] = true
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hok, i, j, hi, hj, hij => by
    have hsplit : listAll (fun y => pred x y) xs = true ∧ allPairsCheck pred xs = true := by
      cases h1 : listAll (fun y => pred x y) xs
      · simp [allPairsCheck, h1] at hok
      · simp [allPairsCheck, h1] at hok
        exact ⟨rfl, hok⟩
    match i, j with
    | 0, 0 => exact absurd hij (Nat.lt_irrefl 0)
    | 0, j' + 1 =>
      have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
      exact listAll_sound (fun y => pred x y) xs hsplit.1 j' hj'
    | i' + 1, 0 => exact absurd hij (Nat.not_lt_zero _)
    | i' + 1, j' + 1 =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
      have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
      exact allPairsCheck_sound pred xs hsplit.2 i' j' hi' hj' hij'

/-! ### Part 2: Certified 3D Integer-Lattice Witness for n = 14 (scale D = 10^12) -/

def pts3d14 : List Pt3 := [
  ⟨0, 0, 0⟩,
  ⟨-331722030807, 370997564685, 143347213318⟩,
  ⟨-133510007162, 273787698359, -383752859096⟩,
  ⟨-144359492058, -211519228286, -450163387460⟩,
  ⟨16016005874, 203766541102, 445279201101⟩,
  ⟨502818556773, 233992824813, -70926093832⟩,
  ⟨-360134211292, -84633729936, 321234126867⟩,
  ⟨323673685204, -72789462987, -408331822195⟩,
  ⟨-252447724618, -419434844835, -19885671297⟩,
  ⟨103615493327, 514979769748, -29283164529⟩,
  ⟨234032061740, -423321813875, -77964855062⟩,
  ⟨415597390644, -49942632801, 318719907993⟩,
  ⟨41063857627, -361919179048, 368178475369⟩,
  ⟨-466706150422, 1808535427, -149107280196⟩
]

def lo3d14 : Int := 240050882648986211987529
def hi3d14 : Int := 1000000000001944382221889

theorem pts3d14_len : pts3d14.length = 14 := rfl

theorem lo3d14_pos : 0 < lo3d14 := by decide

theorem pts3d14_bounds :
    ∀ (i j : Nat) (hi : i < pts3d14.length) (hj : j < pts3d14.length),
      i < j → lo3d14 ≤ dist2_3d pts3d14[i] pts3d14[j] ∧ dist2_3d pts3d14[i] pts3d14[j] ≤ hi3d14 := by
  have h := allPairsCheck_sound (fun a b => decide (lo3d14 ≤ dist2_3d a b ∧ dist2_3d a b ≤ hi3d14)) pts3d14 (by decide)
  intro i j hi hj hij
  exact of_decide_eq_true (h i j hi hj hij)

theorem pts3d14_distinct :
    ∀ (i j : Nat) (hi : i < pts3d14.length) (hj : j < pts3d14.length),
      i < j → pts3d14[i] ≠ pts3d14[j] := by
  have h := allPairsCheck_sound (fun a b => decide (a ≠ b)) pts3d14 (by decide)
  intro i j hi hj hij
  exact of_decide_eq_true (h i j hi hj hij)

theorem pts3d14_lo_attained :
    dist2_3d pts3d14[7] pts3d14[10] = lo3d14 := by decide

theorem pts3d14_hi_attained :
    dist2_3d pts3d14[3] pts3d14[4] = hi3d14 := by decide

/-- Certified 3D n = 14 squared distance ratio upper bound:
    for every two pairs `(i, j)` and `(u, v)` among `pts3d14`,
    `dist2(P_i, P_j) / dist2(P_u, P_v) < 41657834746 / 10^10 = 4.1657834746`. -/
theorem dist_3d_14_certified_ub :
    ∀ (i j u v : Nat)
      (hi : i < pts3d14.length) (hj : j < pts3d14.length)
      (hu : u < pts3d14.length) (hv : v < pts3d14.length),
      i < j → u < v →
      dist2_3d pts3d14[i] pts3d14[j] * 10000000000 <
      41657834746 * dist2_3d pts3d14[u] pts3d14[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts3d14_bounds i j hi hj hij).2
  have h2 := (pts3d14_bounds u v hu hv huv).1
  exact ratio_sandwich lo3d14 hi3d14 41657834746 10000000000
    lo3d14_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-- Certified 3D n = 14 unsquared distance ratio bound (in squared cross-multiplied form):
    `dist2(P_i, P_j) / dist2(P_u, P_v) < (20410251039 / 10^10)^2`,
    which over `Real` yields `d_max / d_min < 2.0410251039`. -/
theorem dist_3d_14_sqrt_ub_sq :
    ∀ (i j u v : Nat)
      (hi : i < pts3d14.length) (hj : j < pts3d14.length)
      (hu : u < pts3d14.length) (hv : v < pts3d14.length),
      i < j → u < v →
      dist2_3d pts3d14[i] pts3d14[j] * (10000000000 * 10000000000) <
      (20410251039 * 20410251039) * dist2_3d pts3d14[u] pts3d14[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts3d14_bounds i j hi hj hij).2
  have h2 := (pts3d14_bounds u v hu hv huv).1
  exact ratio_sandwich lo3d14 hi3d14 (20410251039 * 20410251039) (10000000000 * 10000000000)
    lo3d14_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-- Secondary comparison: strictly below `4.165783989` (Berthold / FICO Xpress, June 2025). -/
theorem dist_3d_14_lt_4_165783989 :
    ∀ (i j u v : Nat)
      (hi : i < pts3d14.length) (hj : j < pts3d14.length)
      (hu : u < pts3d14.length) (hv : v < pts3d14.length),
      i < j → u < v →
      dist2_3d pts3d14[i] pts3d14[j] * 1000000000 <
      4165783989 * dist2_3d pts3d14[u] pts3d14[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts3d14_bounds i j hi hj hij).2
  have h2 := (pts3d14_bounds u v hu hv huv).1
  exact ratio_sandwich lo3d14 hi3d14 4165783989 1000000000
    lo3d14_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-- Secondary comparison: strictly below `4.165849767` (Novikov et al., arXiv:2506.13131; Georgiev et al., arXiv:2511.02864). -/
theorem dist_3d_14_lt_4_165849767 :
    ∀ (i j u v : Nat)
      (hi : i < pts3d14.length) (hj : j < pts3d14.length)
      (hu : u < pts3d14.length) (hv : v < pts3d14.length),
      i < j → u < v →
      dist2_3d pts3d14[i] pts3d14[j] * 1000000000 <
      4165849767 * dist2_3d pts3d14[u] pts3d14[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts3d14_bounds i j hi hj hij).2
  have h2 := (pts3d14_bounds u v hu hv huv).1
  exact ratio_sandwich lo3d14 hi3d14 4165849767 1000000000
    lo3d14_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-! ### Part 3: Certified 2D Integer-Lattice Witness for n = 16 (scale D = 10^12) -/

def pts2d16 : List Pt2 := [
  ⟨0, 0⟩,
  ⟨298836496808, 954304326814⟩,
  ⟨313137363669, 676132366770⟩,
  ⟨274813303391, -45407074631⟩,
  ⟨-192696202516, 732880387435⟩,
  ⟨697211116801, 276739002526⟩,
  ⟨484443037493, 456499672794⟩,
  ⟨24243401677, 907584028725⟩,
  ⟨47601187193, 592021171739⟩,
  ⟨536874650099, 48975152029⟩,
  ⟨324106570792, 228735822298⟩,
  ⟨58844938137, 313708879139⟩,
  ⟨-273261095527, 466246833355⟩,
  ⟨550464823366, 834858358188⟩,
  ⟨-194951732948, 198942142262⟩,
  ⟨716207060739, 610997542282⟩
]

def lo2d16 : Int := 77584154146925121269417
def hi2d16 : Int := 1000000000001114328323061

theorem pts2d16_len : pts2d16.length = 16 := rfl

theorem lo2d16_pos : 0 < lo2d16 := by decide

theorem pts2d16_bounds :
    ∀ (i j : Nat) (hi : i < pts2d16.length) (hj : j < pts2d16.length),
      i < j → lo2d16 ≤ dist2_2d pts2d16[i] pts2d16[j] ∧ dist2_2d pts2d16[i] pts2d16[j] ≤ hi2d16 := by
  have h := allPairsCheck_sound (fun a b => decide (lo2d16 ≤ dist2_2d a b ∧ dist2_2d a b ≤ hi2d16)) pts2d16 (by decide)
  intro i j hi hj hij
  exact of_decide_eq_true (h i j hi hj hij)

theorem pts2d16_distinct :
    ∀ (i j : Nat) (hi : i < pts2d16.length) (hj : j < pts2d16.length),
      i < j → pts2d16[i] ≠ pts2d16[j] := by
  have h := allPairsCheck_sound (fun a b => decide (a ≠ b)) pts2d16 (by decide)
  intro i j hi hj hij
  exact of_decide_eq_true (h i j hi hj hij)

theorem pts2d16_lo_attained :
    dist2_2d pts2d16[6] pts2d16[10] = lo2d16 := by decide

theorem pts2d16_hi_attained :
    dist2_2d pts2d16[4] pts2d16[9] = hi2d16 := by decide

/-- Certified 2D n = 16 squared distance ratio upper bound:
    for every two pairs `(i, j)` and `(u, v)` among `pts2d16`,
    `dist2(P_i, P_j) / dist2(P_u, P_v) < 12889229908 / 10^9 = 12.889229908`. -/
theorem dist_2d_16_certified_ub :
    ∀ (i j u v : Nat)
      (hi : i < pts2d16.length) (hj : j < pts2d16.length)
      (hu : u < pts2d16.length) (hv : v < pts2d16.length),
      i < j → u < v →
      dist2_2d pts2d16[i] pts2d16[j] * 1000000000 <
      12889229908 * dist2_2d pts2d16[u] pts2d16[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts2d16_bounds i j hi hj hij).2
  have h2 := (pts2d16_bounds u v hu hv huv).1
  exact ratio_sandwich lo2d16 hi2d16 12889229908 1000000000
    lo2d16_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-- Certified 2D n = 16 unsquared distance ratio bound (in squared cross-multiplied form):
    `dist2(P_i, P_j) / dist2(P_u, P_v) < (35901573654 / 10^10)^2`,
    which over `Real` yields `d_max / d_min < 3.5901573654`. -/
theorem dist_2d_16_sqrt_ub_sq :
    ∀ (i j u v : Nat)
      (hi : i < pts2d16.length) (hj : j < pts2d16.length)
      (hu : u < pts2d16.length) (hv : v < pts2d16.length),
      i < j → u < v →
      dist2_2d pts2d16[i] pts2d16[j] * (10000000000 * 10000000000) <
      (35901573654 * 35901573654) * dist2_2d pts2d16[u] pts2d16[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts2d16_bounds i j hi hj hij).2
  have h2 := (pts2d16_bounds u v hu hv huv).1
  exact ratio_sandwich lo2d16 hi2d16 (35901573654 * 35901573654) (10000000000 * 10000000000)
    lo2d16_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-- Auxiliary rational inequality strictly below `12.889230` (the 6-decimal rounded display
    value in the Together AI GitHub README table; NOT an improvement over the underlying live
    EinsteinArena leaderboard display `12.8892299` or full-precision float64 score
    `12.889229907717521`, which is `7.22e-11` tighter). -/
theorem dist_2d_16_lt_12_889230 :
    ∀ (i j u v : Nat)
      (hi : i < pts2d16.length) (hj : j < pts2d16.length)
      (hu : u < pts2d16.length) (hv : v < pts2d16.length),
      i < j → u < v →
      dist2_2d pts2d16[i] pts2d16[j] * 1000000 <
      12889230 * dist2_2d pts2d16[u] pts2d16[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts2d16_bounds i j hi hj hij).2
  have h2 := (pts2d16_bounds u v hu hv huv).1
  exact ratio_sandwich lo2d16 hi2d16 12889230 1000000
    lo2d16_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-- Secondary comparison: strictly below `12.88924` (Berthold et al., arXiv:2601.05943 Table 1). -/
theorem dist_2d_16_lt_12_88924 :
    ∀ (i j u v : Nat)
      (hi : i < pts2d16.length) (hj : j < pts2d16.length)
      (hu : u < pts2d16.length) (hv : v < pts2d16.length),
      i < j → u < v →
      dist2_2d pts2d16[i] pts2d16[j] * 100000 <
      1288924 * dist2_2d pts2d16[u] pts2d16[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts2d16_bounds i j hi hj hij).2
  have h2 := (pts2d16_bounds u v hu hv huv).1
  exact ratio_sandwich lo2d16 hi2d16 1288924 100000
    lo2d16_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-- Secondary comparison: strictly below `12.889246743` (Berthold / FICO Xpress, June 2025). -/
theorem dist_2d_16_lt_12_889246743 :
    ∀ (i j u v : Nat)
      (hi : i < pts2d16.length) (hj : j < pts2d16.length)
      (hu : u < pts2d16.length) (hv : v < pts2d16.length),
      i < j → u < v →
      dist2_2d pts2d16[i] pts2d16[j] * 1000000000 <
      12889246743 * dist2_2d pts2d16[u] pts2d16[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts2d16_bounds i j hi hj hij).2
  have h2 := (pts2d16_bounds u v hu hv huv).1
  exact ratio_sandwich lo2d16 hi2d16 12889246743 1000000000
    lo2d16_pos (by decide) (by decide) (by decide) _ _ h1 h2

/-- Secondary comparison: strictly below `12.889266112` (Novikov et al., arXiv:2506.13131; Georgiev et al., arXiv:2511.02864). -/
theorem dist_2d_16_lt_12_889266112 :
    ∀ (i j u v : Nat)
      (hi : i < pts2d16.length) (hj : j < pts2d16.length)
      (hu : u < pts2d16.length) (hv : v < pts2d16.length),
      i < j → u < v →
      dist2_2d pts2d16[i] pts2d16[j] * 1000000000 <
      12889266112 * dist2_2d pts2d16[u] pts2d16[v] := by
  intro i j u v hi hj hu hv hij huv
  have h1 := (pts2d16_bounds i j hi hj hij).2
  have h2 := (pts2d16_bounds u v hu hv huv).1
  exact ratio_sandwich lo2d16 hi2d16 12889266112 1000000000
    lo2d16_pos (by decide) (by decide) (by decide) _ _ h1 h2

end MinMaxDistCertified
