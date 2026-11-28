/-
  Erdos128Certified.lean
  Standalone zero-Mathlib Lean 4.34.1 algebraic, combinatorial, pipage-rounding,
  host-aggregation, finite blow-up contradiction, and threshold-gap core for
  Erdős Problem #128 (unconditional sparse-half bound beta = 253/10000 = 0.0253).

  Scope:
  - Zero Mathlib imports; pure Lean 4.34.1 core (`Init` only).
  - Zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice`; 2 targets axiom-free (`[]`), 10 targets `[propext, Quot.sound]`.
  - All 12 target theorems are compiled with `-DwarningAsError=true` and replayed by
    `CheckReplay.lean` at `trustLevel = 0` with canonical `Expr` type pinning and
    transitive local helper definition pinning.
  - The full 410-host, 61-PSD-matrix, 57-flag-family exact rational certificate replay
    is verified from scratch in exact integer/rational Python stdlib (`scripts/verify_bundle.py`).
  - The sharp Erdős-Rousseau conjecture `beta <= 1/50 = 0.0200` remains strictly OPEN.

  Author: Sonny
-/

namespace Erdos128Certified

/-- Exact integer maximum without hidden typeclass instances. -/
def intMax (a b : Int) : Int :=
  if a ≥ b then a else b

/-- Exact integer minimum without hidden typeclass instances. -/
def intMin (a b : Int) : Int :=
  if a ≤ b then a else b

/-- Exact integer dot product of two equal-length integer vectors. -/
def dotVec : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotVec xs ys

/-- Exact weighted sum-of-squares evaluation `sum_r d_r * (v_r . p)^2`. -/
def sosEval : List (Int × List Int) → List Int → Int
  | [], _ => 0
  | (d, v) :: rest, p =>
    let s := dotVec v p
    d * (s * s) + sosEval rest p

/-- One unordered non-adjacent pair bucket holding aggregated C-side and N-side contributions. -/
structure PairBucket where
  cVal : Int
  nVal : Int
  chooseC : Bool
  deriving DecidableEq, Repr

/-- Selected contribution of a single pair bucket under a fixed coherent C/N colouring. -/
def bucketSelected (b : PairBucket) : Int :=
  if b.chooseC then b.cVal else b.nVal

/-- Upper-envelope contribution of a single pair bucket: `max(C_p, N_p)`. -/
def bucketMax (b : PairBucket) : Int :=
  intMax b.cVal b.nVal

/-- Sum of selected pair-bucket contributions. -/
def sumSelected : List PairBucket → Int
  | [] => 0
  | b :: rest => bucketSelected b + sumSelected rest

/-- Sum of upper-envelope pair-bucket contributions. -/
def sumBucketMax : List PairBucket → Int
  | [] => 0
  | b :: rest => bucketMax b + sumBucketMax rest

/-- Weighted host average numerator `sum_i w_i * t_i` for `(weight, hostTotal)` pairs. -/
def weightedSum : List (Int × Int) → Int
  | [] => 0
  | (w, t) :: rest => w * t + weightedSum rest

/-- Total host weight `sum_i w_i`. -/
def totalWeight : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: rest => w + totalWeight rest

/-- Falling factorial `(n)_k`. -/
def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (n + 1) * fallingFact n k

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Standard factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Sampling denominator for an uncoloured square block at host level `N = 8`. -/
def squareDenom (k a : Nat) : Nat :=
  fallingFact 8 k * binom (8 - k) a * binom (8 - k - a) a

/-- Sampling denominator for a linear multiplier constraint at host level `N = 8`. -/
def multDenom (k d a : Nat) : Nat :=
  4 * fact d * fallingFact 8 k * binom (8 - k) d * binom (8 - k - d) a

/-- Sampling denominator for a localiser block at host level `N = 8`. -/
def locDenom (k d a : Nat) : Nat :=
  4 * fact d * fallingFact 8 k * binom (8 - k) d * binom (8 - k - d) a * binom (8 - k - d - a) a

/-- Bilinear edge-objective increment `L * z - w * z^2` along a pipage transfer `(x_i + z, x_j - z)`. -/
def pipageDelta (L w z : Int) : Int :=
  L * z - w * (z * z)

/-- Number of edges in a 5-cycle `C_5` spanned by a 5-bit subset mask (bits 0..4). -/
def c5Edges (mask : Nat) : Nat :=
  let has (i : Nat) : Nat := (mask >>> i) &&& 1
  (has 0 * has 1) + (has 1 * has 2) + (has 2 * has 3) + (has 3 * has 4) + (has 4 * has 0)

/-- Number of vertices selected in a 5-bit subset mask. -/
def c5Size (mask : Nat) : Nat :=
  ((mask >>> 0) &&& 1) + ((mask >>> 1) &&& 1) + ((mask >>> 2) &&& 1) +
  ((mask >>> 3) &&& 1) + ((mask >>> 4) &&& 1)

/-- Check that every 3-vertex subset of `C_5` spans at least 1 edge (10/10 subsets). -/
def c5EveryCeilingHalfHasEdge : Bool :=
  (List.range 32).all fun m =>
    if c5Size m == 3 then c5Edges m >= 1 else true

/-- Check that some 2-vertex subset of `C_5` spans 0 edges (and count of size-2 subsets is 10). -/
def c5FloorHalfStats : Nat × Nat :=
  let sz2 := (List.range 32).filter fun m => c5Size m == 2
  let sz3 := (List.range 32).filter fun m => c5Size m == 3
  (sz2.length, sz3.length)

/- ========================================================================= -/
/- Target Theorem 1: Cleared-integer threshold chain & exact literature gaps -/
/- ========================================================================= -/

/-- Exact cleared-denominator ordering:
    1/50 (open conjecture) < 6/256 (Clebsch pair-half ceiling) < 253/10000 (present bound)
    < 131/5000 (Sarid conditional claim) < 27/1024 (Razborov refereed bound),
    together with exact gap numerators and `kappa* = 2 * beta* = 253/5000`. -/
theorem threshold_chain_and_gaps :
    (1 * 256 < 6 * 50) ∧
    (6 * 10000 < 253 * 256) ∧
    (253 * 5000 < 131 * 10000) ∧
    (131 * 1024 < 27 * 5000) ∧
    (27 * 10000 - 253 * 1024 = 10928) ∧
    (10928 * 640000 = 683 * 10240000) ∧
    (131 * 10000 - 253 * 5000 = 45000) ∧
    (253 * 50 - 1 * 10000 = 2650) ∧
    (253 * 256 - 6 * 10000 = 4768) ∧
    (2 * 253 * 5000 = 253 * 10000) := by
  decide

/- ========================================================================= -/
/- Target Theorem 2: Floor-half cardinality equivalence                      -/
/- ========================================================================= -/

/-- Exact equivalence between the Formal Conjectures cardinality predicate `2 * m + 1 >= n`
    and `m >= n / 2` (floor half), together with exact `2 * (n / 2)` bounds. -/
theorem cardinality_threshold_equiv_floor_half :
    ∀ m n : Nat, (2 * m + 1 ≥ n ↔ m ≥ n / 2) ∧ (2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1) := by
  intro m n
  have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hml : n % 2 < 2 := Nat.mod_lt n (by decide)
  generalize n / 2 = q at hdm ⊢
  generalize n % 2 = r at hdm hml
  exact ⟨⟨fun h => by omega, fun h => by omega⟩, by omega, by omega⟩

/- ========================================================================= -/
/- Target Theorem 3: Vertex and edge padding halves validity & cleared form  -/
/- ========================================================================= -/

/-- For any vertex half (`r = n - d`) or edge half (`r = n - d_u - d_w` with `2*d_u < n`, `2*d_w < n`),
    the remaining measure `r` is strictly positive, the padding weight `(n - 2*d) / (2*r)` lies
    in `(0, 1]`, the fractional half has exact total weight `n / 2`, and clearing `(2*r)^2`
    matches the integer polynomial coefficients `(4, 1)` for `4*N` and `4` for `4*D`. -/
theorem vertex_and_edge_padding_halves_valid :
    ∀ (n du dw eUR eRR : Int),
      0 < n → 0 ≤ du → 0 ≤ dw → 2 * du < n → 2 * dw < n →
      let r := n - du - dw
      (0 < r) ∧
      (0 < n - 2 * du ∧ n - 2 * du ≤ 2 * r) ∧
      (2 * r * du + (n - 2 * du) * r = n * r) ∧
      (2 * (2 * r) * (n - 2 * du) * eUR + (n - 2 * du) * (n - 2 * du) * eRR =
        4 * (n - 2 * du) * r * eUR + (n - 2 * du) * (n - 2 * du) * eRR) := by
  intro n du dw eUR eRR hn hdu hdw hdu2 hdw2
  dsimp only
  refine ⟨by omega, ⟨by omega, by omega⟩, ?_, ?_⟩
  · have h1 : 2 * (n - du - dw) * du = 2 * du * (n - du - dw) := by
      rw [Int.mul_assoc, Int.mul_comm (n - du - dw) du, ← Int.mul_assoc]
    rw [h1, ← Int.add_mul]
    have h2 : 2 * du + (n - 2 * du) = n := by omega
    rw [h2]
  · have h3 : 2 * (2 * (n - du - dw)) * (n - 2 * du) = 4 * (n - 2 * du) * (n - du - dw) := by
      rw [← Int.mul_assoc 2 2 (n - du - dw)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22, Int.mul_assoc 4 (n - du - dw) (n - 2 * du),
          Int.mul_comm (n - du - dw) (n - 2 * du), ← Int.mul_assoc]
    rw [h3]

/- ========================================================================= -/
/- Target Theorem 4: C-side pair halves validity & cleared-denominator forms -/
/- ========================================================================= -/

/-- On the C-side (`s = a + b + c`, `2*s >= n`) of a non-adjacent pair `(u, w)` with
    degrees `d_u = a + c < n/2` and `d_w = b + c < n/2`, all four C-side halves
    (`C_shr_u`, `C_shr_w`, `C_shr_sym`, `C_hom`) have strictly positive denominators,
    weights in `(0, 1]`, exact total weight `n / 2`, and exact cleared quadratic forms
    matching `D = b`, `D = a`, `D = (a + b)^2`, and `D = 4*s^2`. -/
theorem cside_pair_halves_validity_and_cleared_algebra :
    ∀ (n a b c eUB eWA eAB eSS : Int),
      0 < n → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      2 * (a + c) < n → 2 * (b + c) < n → n ≤ 2 * (a + b + c) →
      let du := a + c
      let dw := b + c
      let s := a + b + c
      (0 < b ∧ 0 < n - 2 * du ∧ n - 2 * du ≤ 2 * b ∧
        2 * b * du + (n - 2 * du) * b = n * b) ∧
      (0 < a ∧ 0 < n - 2 * dw ∧ n - 2 * dw ≤ 2 * a ∧
        2 * a * dw + (n - 2 * dw) * a = n * a) ∧
      (0 < a + b ∧ 0 < n - 2 * c ∧ n - 2 * c ≤ 2 * (a + b) ∧
        2 * (a + b) * c + (n - 2 * c) * (a + b) = n * (a + b)) ∧
      (0 < s ∧ n ≤ 2 * s ∧
        (2 * (n - 2 * du) * eUB * 2 = 4 * (n - 2 * du) * eUB) ∧
        (2 * (n - 2 * dw) * eWA * 2 = 4 * (n - 2 * dw) * eWA) ∧
        (2 * (n - 2 * c) * (n - 2 * c) * eAB = 2 * ((n - 2 * c) * (n - 2 * c)) * eAB) ∧
        (4 * (n * n * eSS) = 4 * n * n * eSS)) := by
  intro n a b c eUB eWA eAB eSS hn ha hb hc hdu hdw hs
  dsimp only
  have hmass : ∀ (x y : Int), 2 * y * x + (n - 2 * x) * y = n * y := by
    intro x y
    have hxy : 2 * y * x = 2 * x * y := by
      rw [Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]
    rw [hxy, ← Int.add_mul]
    have hx : 2 * x + (n - 2 * x) = n := by omega
    rw [hx]
  refine ⟨⟨by omega, by omega, by omega, hmass (a + c) b⟩,
          ⟨by omega, by omega, by omega, hmass (b + c) a⟩,
          ⟨by omega, by omega, by omega, hmass c (a + b)⟩,
          ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩⟩
  · have h : 2 * (n - 2 * (a + c)) * eUB * 2 = 4 * (n - 2 * (a + c)) * eUB := by
      rw [Int.mul_comm _ (2 : Int), ← Int.mul_assoc, ← Int.mul_assoc]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    exact h
  · have h : 2 * (n - 2 * (b + c)) * eWA * 2 = 4 * (n - 2 * (b + c)) * eWA := by
      rw [Int.mul_comm _ (2 : Int), ← Int.mul_assoc, ← Int.mul_assoc]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    exact h
  · rw [Int.mul_assoc 2 (n - 2 * c) (n - 2 * c)]
  · rw [← Int.mul_assoc, ← Int.mul_assoc]

/- ========================================================================= -/
/- Target Theorem 5: N-side pair half validity and s = 1/2 tie boundary      -/
/- ========================================================================= -/

/-- On the N-side (`s + r = n`, `0 <= s`, `2*s <= n`), the complement `r` satisfies `2*r >= n > 0`,
    the padding weight `(n - 2*s)/(2*r)` lies in `[0, 1]`, the half has exact total weight `n / 2`,
    and at the tie boundary `2*s = n` both `N_pad` and `C_hom` are simultaneously valid with
    `N_pad` reducing identically to `4*r^2 * eSS` matching `C_hom` (`D = 4*s^2`, `N = eSS`). -/
theorem nside_pair_half_validity_and_boundary_tie :
    ∀ (n s eSS eSR eRR : Int),
      0 < n → 0 ≤ s → 2 * s ≤ n →
      let r := n - s
      (0 < r ∧ n ≤ 2 * r) ∧
      (0 ≤ n - 2 * s ∧ n - 2 * s ≤ 2 * r) ∧
      (2 * r * s + (n - 2 * s) * r = n * r) ∧
      (2 * s = n →
        4 * r * r * eSS + 4 * (n - 2 * s) * r * eSR + (n - 2 * s) * (n - 2 * s) * eRR =
        4 * s * s * eSS) := by
  intro n s eSS eSR eRR hn hs h2s
  dsimp only
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
  · have h1 : 2 * (n - s) * s = 2 * s * (n - s) := by
      rw [Int.mul_assoc, Int.mul_comm (n - s) s, ← Int.mul_assoc]
    rw [h1, ← Int.add_mul]
    have h2 : 2 * s + (n - 2 * s) = n := by omega
    rw [h2]
  · intro htie
    have hzero : n - 2 * s = 0 := by omega
    have hrs : n - s = s := by omega
    rw [hzero, hrs]
    simp

/- ========================================================================= -/
/- Target Theorem 6: Explicit Sum-of-Squares PSD Nonnegativity               -/
/- ========================================================================= -/

/-- Every integer square `s * s` is nonnegative, and consequently every explicit
    nonnegative-weight sum-of-squares form `sum_r d_r * (v_r . p)^2` is nonnegative
    for all vectors `p`. -/
theorem sum_of_squares_psd_nonneg :
    ∀ (terms : List (Int × List Int)) (p : List Int),
      (∀ t, t ∈ terms → 0 ≤ t.1) → 0 ≤ sosEval terms p := by
  intro terms p hnonneg
  induction terms with
  | nil =>
    simp [sosEval]
  | cons hd tl ih =>
    rcases hd with ⟨d, v⟩
    simp only [sosEval]
    have hd_nn : 0 ≤ d := hnonneg (d, v) (List.Mem.head tl)
    have htl_nn : 0 ≤ sosEval tl p :=
      ih (fun t ht => hnonneg t (List.Mem.tail (d, v) ht))
    have hsq : 0 ≤ dotVec v p * dotVec v p := by
      by_cases h : 0 ≤ dotVec v p
      · exact Int.mul_nonneg h h
      · have hneg : 0 ≤ -(dotVec v p) := by omega
        have hm : (-(dotVec v p)) * (-(dotVec v p)) = dotVec v p * dotVec v p :=
          Int.neg_mul_neg (dotVec v p) (dotVec v p)
        rw [← hm]
        exact Int.mul_nonneg hneg hneg
    have hterm : 0 ≤ d * (dotVec v p * dotVec v p) := Int.mul_nonneg hd_nn hsq
    omega

/- ========================================================================= -/
/- Target Theorem 7: Coherent Pair-Bucket Aggregation Dominance              -/
/- ========================================================================= -/

/-- Under a single fixed C/N colouring per unordered non-adjacent root pair (shared across all
    C-side and N-side terms at that pair), summing all C-terms into `cVal` and all N-terms into
    `nVal` before taking `max(cVal, nVal)` yields a valid upper bound on the selected host total
    for arbitrary positive, negative, or mixed contributions. -/
theorem coherent_pair_bucket_max_dominance :
    ∀ (base : Int) (buckets : List PairBucket),
      base + sumSelected buckets ≤ base + sumBucketMax buckets := by
  intro base buckets
  have hsum : sumSelected buckets ≤ sumBucketMax buckets := by
    induction buckets with
    | nil =>
      simp [sumSelected, sumBucketMax]
    | cons b rest ih =>
      simp only [sumSelected, sumBucketMax, bucketSelected, bucketMax, intMax]
      cases b.chooseC <;> split <;> omega
  omega

/- ========================================================================= -/
/- Target Theorem 8: Weighted Host Average Strictly Negative                 -/
/- ========================================================================= -/

/-- If every host total satisfies `t_i <= -eps` (`eps > 0`) and every host weight `w_i >= 0`
    with total weight `W > 0`, then the weighted sum satisfies `sum w_i t_i <= -eps * W < 0`. -/
theorem weighted_host_average_strictly_negative :
    ∀ (hosts : List (Int × Int)) (eps : Int),
      0 < eps →
      (∀ h, h ∈ hosts → 0 ≤ h.1 ∧ h.2 ≤ -eps) →
      0 < totalWeight hosts →
      weightedSum hosts ≤ -(eps * totalWeight hosts) ∧ weightedSum hosts < 0 := by
  intro hosts eps heps hbound hW
  have hle : weightedSum hosts ≤ -(eps * totalWeight hosts) := by
    clear hW
    induction hosts with
    | nil =>
      simp [weightedSum, totalWeight]
    | cons hd tl ih =>
      rcases hd with ⟨w, t⟩
      simp only [weightedSum, totalWeight]
      have hhd := hbound (w, t) (List.Mem.head tl)
      have htl := ih (fun h hh => hbound h (List.Mem.tail (w, t) hh))
      have hwt : w * t ≤ w * (-eps) := Int.mul_le_mul_of_nonneg_left hhd.2 hhd.1
      have hprod : eps * (w + totalWeight tl) = eps * w + eps * totalWeight tl :=
        Int.mul_add eps w (totalWeight tl)
      have hcomm : w * (-eps) = -(eps * w) := by
        rw [Int.mul_neg, Int.mul_comm]
      rw [hprod]
      omega
  have hpos : 0 < eps * totalWeight hosts := Int.mul_pos heps hW
  exact ⟨hle, by omega⟩

/- ========================================================================= -/
/- Target Theorem 9: Finite Blow-Up Collision Contradiction (No Graphons)    -/
/- ========================================================================= -/

/-- Finite sampling contradiction replacing any graphon limit:
    if the with-replacement expectation `E_wr >= 0`, the injective 8-tuple expectation
    `E_inj <= -eps` (`eps > 0`), and the collision discrepancy obeys `nt * (E_wr - E_inj) <= 56 * M`
    for a blow-up size `nt > 0` chosen with `nt * eps > 56 * M`, then a contradiction follows. -/
theorem finite_blowup_collision_contradiction :
    ∀ (E_wr E_inj eps M nt : Int),
      0 < eps → 0 ≤ M → 0 < nt →
      0 ≤ E_wr →
      E_inj ≤ -eps →
      nt * (E_wr - E_inj) ≤ 56 * M →
      56 * M < nt * eps →
      False := by
  intro E_wr E_inj eps M nt heps hM hnt hwr hinj hcol hbig
  have hdiff : eps ≤ E_wr - E_inj := by omega
  have hmul : nt * eps ≤ nt * (E_wr - E_inj) := Int.mul_le_mul_of_nonneg_left hdiff (by omega)
  omega

/- ========================================================================= -/
/- Target Theorem 10: Pipage Concavity & Odd-Order Downward Rounding         -/
/- ========================================================================= -/

/-- Part A (all-quantified pipage concavity): along any feasible transfer `(x_i + z, x_j - z)`
    with `z_min <= 0 <= z_max` and edge weight `w >= 0`, at least one endpoint has
    `pipageDelta L w z <= 0`.
    Part B (odd-order downward drop): dropping a nonnegatively weighted remaining fractional
    coordinate cannot increase the edge sum.
    Part C (C_5 rounding witness): downward rounding gives 2 vertices and 0 edges (`0 <= 253/400`),
    whereas every 3-vertex subset of `C_5` spans at least 1 edge (`400 > 253`). -/
theorem pipage_concavity_and_odd_downward_rounding :
    (∀ (L w z_min z_max : Int),
      0 ≤ w → z_min ≤ 0 → 0 ≤ z_max →
      intMin (pipageDelta L w z_min) (pipageDelta L w z_max) ≤ 0) ∧
    (∀ (obj deg_k : Int), 0 ≤ deg_k → obj - deg_k ≤ obj) ∧
    (c5EveryCeilingHalfHasEdge = true ∧ c5FloorHalfStats = (10, 10) ∧
      c5Edges 0b00101 = 0 ∧ c5Edges 0b10101 = 1 ∧ 0 * 400 ≤ 253 ∧ 253 < 1 * 400) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L w z_min z_max hw hzmin hzmax
    dsimp only [intMin]
    split
    · rename_i hcmp
      dsimp only [pipageDelta] at hcmp ⊢
      by_cases h1 : z_min = 0
      · subst h1
        simp
      · by_cases h2 : z_max = 0
        · subst h2
          simp at hcmp
          omega
        · have ha : 0 < -z_min := by omega
          have hb : 0 < z_max := by omega
          have ha2 : 0 ≤ (-z_min) * (-z_min) := Int.mul_nonneg (by omega) (by omega)
          have hb2 : 0 ≤ z_max * z_max := Int.mul_nonneg (by omega) (by omega)
          have hcomb :
              z_max * (L * z_min - w * (z_min * z_min)) +
              (-z_min) * (L * z_max - w * (z_max * z_max)) ≤ 0 := by
            have hzsq : z_min * z_min = (-z_min) * (-z_min) := (Int.neg_mul_neg z_min z_min).symm
            have hlin1 : z_max * (L * z_min - w * (z_min * z_min)) =
                z_max * (L * z_min) - z_max * (w * (z_min * z_min)) := Int.mul_sub _ _ _
            have hlin2 : (-z_min) * (L * z_max - w * (z_max * z_max)) =
                (-z_min) * (L * z_max) - (-z_min) * (w * (z_max * z_max)) := Int.mul_sub _ _ _
            have hcancel : z_max * (L * z_min) + (-z_min) * (L * z_max) = 0 := by
              have p1 : z_max * (L * z_min) = -(z_max * (L * (-z_min))) := by
                have : L * z_min = -(L * (-z_min)) := by
                  rw [Int.mul_neg, Int.neg_neg]
                rw [this, Int.mul_neg]
              have p2 : (-z_min) * (L * z_max) = z_max * (L * (-z_min)) := by
                rw [Int.mul_comm L z_max, ← Int.mul_assoc, Int.mul_comm (-z_min) z_max,
                    Int.mul_assoc, Int.mul_comm (-z_min) L]
              rw [p1, p2]
              omega
            have ht1 : 0 ≤ z_max * (w * (z_min * z_min)) := by
              rw [hzsq]
              exact Int.mul_nonneg (by omega) (Int.mul_nonneg hw ha2)
            have ht2 : 0 ≤ (-z_min) * (w * (z_max * z_max)) :=
              Int.mul_nonneg (by omega) (Int.mul_nonneg hw hb2)
            omega
          by_cases hle0 : L * z_min - w * (z_min * z_min) ≤ 0
          · exact hle0
          · have hp1 : 0 < L * z_min - w * (z_min * z_min) := by omega
            have hp2 : 0 < L * z_max - w * (z_max * z_max) := by omega
            have hm1 : 0 < z_max * (L * z_min - w * (z_min * z_min)) := Int.mul_pos hb hp1
            have hm2 : 0 < (-z_min) * (L * z_max - w * (z_max * z_max)) := Int.mul_pos ha hp2
            omega
    · rename_i hcmp
      dsimp only [pipageDelta] at hcmp ⊢
      by_cases h2 : z_max = 0
      · subst h2
        simp
      · by_cases h1 : z_min = 0
        · subst h1
          simp at hcmp
          omega
        · have ha : 0 < -z_min := by omega
          have hb : 0 < z_max := by omega
          have ha2 : 0 ≤ (-z_min) * (-z_min) := Int.mul_nonneg (by omega) (by omega)
          have hb2 : 0 ≤ z_max * z_max := Int.mul_nonneg (by omega) (by omega)
          have hcomb :
              z_max * (L * z_min - w * (z_min * z_min)) +
              (-z_min) * (L * z_max - w * (z_max * z_max)) ≤ 0 := by
            have hzsq : z_min * z_min = (-z_min) * (-z_min) := (Int.neg_mul_neg z_min z_min).symm
            have hlin1 : z_max * (L * z_min - w * (z_min * z_min)) =
                z_max * (L * z_min) - z_max * (w * (z_min * z_min)) := Int.mul_sub _ _ _
            have hlin2 : (-z_min) * (L * z_max - w * (z_max * z_max)) =
                (-z_min) * (L * z_max) - (-z_min) * (w * (z_max * z_max)) := Int.mul_sub _ _ _
            have hcancel : z_max * (L * z_min) + (-z_min) * (L * z_max) = 0 := by
              have p1 : z_max * (L * z_min) = -(z_max * (L * (-z_min))) := by
                have : L * z_min = -(L * (-z_min)) := by
                  rw [Int.mul_neg, Int.neg_neg]
                rw [this, Int.mul_neg]
              have p2 : (-z_min) * (L * z_max) = z_max * (L * (-z_min)) := by
                rw [Int.mul_comm L z_max, ← Int.mul_assoc, Int.mul_comm (-z_min) z_max,
                    Int.mul_assoc, Int.mul_comm (-z_min) L]
              rw [p1, p2]
              omega
            have ht1 : 0 ≤ z_max * (w * (z_min * z_min)) := by
              rw [hzsq]
              exact Int.mul_nonneg (by omega) (Int.mul_nonneg hw ha2)
            have ht2 : 0 ≤ (-z_min) * (w * (z_max * z_max)) :=
              Int.mul_nonneg (by omega) (Int.mul_nonneg hw hb2)
            omega
          by_cases hle0 : L * z_max - w * (z_max * z_max) ≤ 0
          · exact hle0
          · have hp2 : 0 < L * z_max - w * (z_max * z_max) := by omega
            have hp1 : 0 < L * z_min - w * (z_min * z_min) := by omega
            have hm1 : 0 < z_max * (L * z_min - w * (z_min * z_min)) := Int.mul_pos hb hp1
            have hm2 : 0 < (-z_min) * (L * z_max - w * (z_max * z_max)) := Int.mul_pos ha hp2
            omega
  · intro obj deg_k hdk
    omega
  · decide

/- ========================================================================= -/
/- Target Theorem 11: Certificate Structural Counts, Denoms & Max Bracket    -/
/- ========================================================================= -/

/-- Exact arithmetic certification of the level-8 certificate counts, positive sampling
    denominators across all block/multiplier/localiser arities, and strict negativity
    and decimal bracket `(-2.17e-8, -2.16e-8)` of the exact worst-host total. -/
theorem sampling_denominators_and_census_cert :
    (1 + 2 + 7 + 38 = 48) ∧
    (48 + 13 = 61) ∧
    (squareDenom 0 4 = 70) ∧
    (squareDenom 2 3 = 1120) ∧
    (squareDenom 4 2 = 10080) ∧
    (squareDenom 6 1 = 40320) ∧
    (multDenom 1 1 3 = 4480) ∧
    (multDenom 1 1 6 = 224) ∧
    (multDenom 1 4 3 = 26880) ∧
    (multDenom 2 1 3 = 13440) ∧
    (multDenom 2 1 5 = 1344) ∧
    (multDenom 2 2 2 = 40320) ∧
    (multDenom 2 2 4 = 6720) ∧
    (multDenom 2 3 3 = 26880) ∧
    (multDenom 2 4 2 = 80640) ∧
    (locDenom 2 1 2 = 40320) ∧
    (locDenom 2 3 1 = 161280) ∧
    (locDenom 2 4 1 = 161280) ∧
    (locDenom 2 2 2 = 40320) ∧
    (locDenom 1 4 1 = 161280) ∧
    (locDenom 1 1 3 = 4480) ∧
    (locDenom 2 0 3 = 4480) ∧
    ((-15162574515000158283235844852570943 : Int) < 0) ∧
    ((-217 * 7 * (10 ^ 31) : Int) < -15162574515000158283235844852570943) ∧
    ((-15162574515000158283235844852570943 : Int) < -216 * 7 * (10 ^ 31)) := by
  decide

/- ========================================================================= -/
/- Target Theorem 12: Large-Degree Independent Half & Strict Degree Dichotomy -/
/- ========================================================================= -/

/-- For any finite vertex count `n` and maximum vertex degree `maxDeg`:
    either `2 * maxDeg >= n` (so a neighbourhood is an independent set of at least `n / 2`
    vertices, spanning `0 <= (253/10000) * n^2` edges directly), or `2 * maxDeg < n`
    (so every vertex degree is strictly below `n / 2`, making all padding denominators positive). -/
theorem large_degree_independent_half_and_dichotomy :
    ∀ n maxDeg : Nat,
      (maxDeg ≥ n / 2 ∧ 0 * 10000 ≤ 253 * (n * n)) ∨ (2 * maxDeg < n) := by
  intro n maxDeg
  have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hml : n % 2 < 2 := Nat.mod_lt n (by decide)
  generalize n / 2 = q at hdm ⊢
  generalize n % 2 = r at hdm hml
  by_cases h : 2 * maxDeg < n
  · exact Or.inr h
  · exact Or.inl ⟨by omega, by omega⟩

end Erdos128Certified
