/-
  CoveringArrayCAN4Cert.lean
  Standalone zero-Mathlib Lean 4.34.1 (`trustLevel = 0`, zero `Classical.choice`)
  certification of binary strength-4 covering arrays `CA(N; 4, k, 2)`:
    - Theorem B.1 (`checkQuad_sound`, `checkCA4_sound`, `col_delete_monotone`, `PROVED (Lean 4.34.1 kernel)`):
      Constructive end-to-end soundness of the `Nat`-bitmask strength-4 covering-array
      verifier (`checkCA4 N cols = true -> IsCA4 N cols`) and exact column-deletion
      monotonicity (`IsCA4 N cols -> IsCA4 N (cols.take k')`).
    - Theorem B.2 (`benchmark_arrays_ca16_5_and_ca24_12`, `PROVED (Lean 4.34.1 kernel)` for `IsCA4`;
      exact optimality `CAN(4,5,2) = 16` and `CAN(4,12,2) = 24` is `CITED`):
      Direct pure-kernel semantic `IsCA4` certification of `CA(16; 4, 5, 2)` (`5` four-tuples)
      and Paley-11 / Hadamard-24 `CA(24; 4, 12, 2)` (`495` four-tuples).
    - Theorem B.3 (`public_showcase_projections_certified`, `PROVED (Lean 4.34.1 kernel)` for 12-col slices;
      full-width `N x k` coverage is `COMPUTED`):
      Direct pure-kernel semantic `IsCA4` certification of byte-exact 12-column showcase
      projections (`3 x 495 = 1,485` four-tuples) from three maximal-width archived arrays
      (`k206-N145`, `k348-N170`, `k382-N174`).
    - Theorem B.4 (`public_frontier_ledger_arithmetic`, integer arithmetic checked in Lean 4.34.1 kernel;
      pinned table bounds `CITED` from `ca-tools` commit `808945f6dc33cda2d0e42cfcc5024a0a679f7a58`;
      full-width arrays `COMPUTED` exhaustively across all `15 / 15` archived files):
      Checks arithmetic consistency of the `15`-array frontier ledger covering `77` distinct widths
      (`48` strictly below live `ca-tools` + `29` matching the author's merged PR-46 rows;
      all `77` strictly below all third-party entries) and exact `15`-array four-subset volume
      `5599451567`.

  Author: Sonny
  Prior human foundations credited:
    - R. E. A. C. Paley (1933); G. O. H. Katona (1973); D. J. Kleitman & J. Spencer (1973);
      C. J. Colbourn (2004, tables preserved by U. Groemping); A. Hartman & L. Raskin (2004);
      P. Nayeri, C. J. Colbourn & G. Konjevod (2009, 2013);
      J. Lawrence, R. N. Kacker, Y. Lei, D. R. Kuhn & M. Forbes (2011);
      J. Torres-Jimenez & E. Rodriguez-Tello (2012);
      C. P. B. Smolen (2026 `ca-tools` table and CC BY 4.0 S8 arrays `CA(141;4,199,2)` and `CA(165;4,324,2)`).
-/

namespace CoveringArrayCAN4Cert

/-! ## Section 1: Mathematical Strength-4 Covering Definition and Bitmask Verifier -/

/-- Extract the 4-bit binary tuple `(a_r, b_r, c_r, d_r) ∈ {0..15}` at row `r`. -/
def tuple4 (a b c d r : Nat) : Nat :=
  (if a.testBit r then 8 else 0) +
  (if b.testBit r then 4 else 0) +
  (if c.testBit r then 2 else 0) +
  (if d.testBit r then 1 else 0)

/-- Mathematical predicate: columns `(a, b, c, d)` cover all 16 binary quadruples in rows `0..N-1`. -/
def CoversAll16 (N a b c d : Nat) : Prop :=
  ∀ p : Nat, p < 16 → ∃ r : Nat, r < N ∧ tuple4 a b c d r = p

def colAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => colAt xs k

/-- Mathematical predicate: `cols` is a strength-4 binary covering array on `N` rows (`CA(N; 4, cols.length, 2)`). -/
def IsCA4 (N : Nat) (cols : List Nat) : Prop :=
  ∀ i j k l : Nat, i < j → j < k → k < l → l < cols.length →
    CoversAll16 N (colAt cols i) (colAt cols j) (colAt cols k) (colAt cols l)

/-- Exact `N`-row bitmask `(1 <<< N) - 1`. -/
def rowMask (N : Nat) : Nat := (1 <<< N) - 1

/-- Constructive single-bit search over rows `0..N-1`. -/
def findSetBit : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, m => if m.testBit n then some n else findSetBit n m

theorem findSetBit_sound (N m r : Nat) (h : findSetBit N m = some r) :
    r < N ∧ m.testBit r = true := by
  induction N with
  | zero =>
    simp only [findSetBit] at h
    cases h
  | succ n ih =>
    simp only [findSetBit] at h
    cases ht : m.testBit n with
    | true =>
      rw [ht] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.lt_succ_self n, ht⟩
    | false =>
      rw [ht] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2⟩ := ih h
      exact ⟨Nat.lt_trans h1 (Nat.lt_succ_self n), h2⟩

theorem shiftLeft_one_eq_two_pow (N : Nat) : (1 <<< N) = 2 ^ N := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem testBit_zero_eq_mod2 (x : Nat) : x.testBit 0 = (x % 2 == 1) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  cases h : x % 2 with
  | zero => rfl
  | succ k =>
    have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
    cases k with
    | zero => rfl
    | succ k' =>
      rw [h] at hlt
      exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

theorem testBit_succ_eq_div2 (x r : Nat) : x.testBit (r + 1) = (x / 2).testBit r := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.div_div_eq_div_mul]

theorem two_pow_succ_sub_one (n : Nat) : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
  have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
  have h1 : 2 * (2 ^ n - 1) + 2 = 2 * 2 ^ n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hpos)
  have h2 : 2 * (2 ^ n - 1) + 1 + 1 = 2 * 2 ^ n := by
    rw [Nat.add_assoc]
    exact h1
  rw [← h2, Nat.add_sub_cancel]

theorem testBit_sub_one_lt (N r : Nat) (hr : r < N) :
    (2 ^ N - 1).testBit r = true := by
  induction N generalizing r with
  | zero => exact False.elim (Nat.not_lt_zero r hr)
  | succ n ih =>
    rw [two_pow_succ_sub_one n]
    cases r with
    | zero =>
      rw [testBit_zero_eq_mod2]
      rw [Nat.mul_add_mod]
      rfl
    | succ r' =>
      rw [testBit_succ_eq_div2]
      have hdiv : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by
        rw [Nat.mul_add_div (by decide)]
        rfl
      rw [hdiv]
      exact ih r' (Nat.lt_of_succ_lt_succ hr)

theorem testBit_rowMask_lt (N r : Nat) (hr : r < N) :
    (rowMask N).testBit r = true := by
  simp only [rowMask, shiftLeft_one_eq_two_pow]
  exact testBit_sub_one_lt N r hr

theorem exists_bit_of_ne_zero (N m : Nat) (hm : m < 2 ^ N) (hne : m ≠ 0) :
    ∃ r : Nat, r < N ∧ m.testBit r = true := by
  induction N generalizing m with
  | zero =>
    have : m = 0 := Nat.lt_one_iff.mp hm
    exact False.elim (hne this)
  | succ n ih =>
    have hmodlt : m % 2 < 2 := Nat.mod_lt m (by decide)
    cases hmod : m % 2 with
    | zero =>
      have hdiv_ne : m / 2 ≠ 0 := by
        intro hz
        have hdm := Nat.div_add_mod m 2
        rw [hz, hmod] at hdm
        exact hne hdm.symm
      have hdiv_lt : m / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
        exact hm
      have ⟨r, hr, htr⟩ := ih (m / 2) hdiv_lt hdiv_ne
      refine ⟨r + 1, Nat.succ_lt_succ hr, ?_⟩
      rw [testBit_succ_eq_div2]
      exact htr
    | succ k =>
      cases k with
      | zero =>
        refine ⟨0, Nat.zero_lt_succ n, ?_⟩
        rw [testBit_zero_eq_mod2, hmod]
        rfl
      | succ k' =>
        rw [hmod] at hmodlt
        exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hmodlt)))

/-- Fast GMP-native 4-tuple bitmask checker on `N` rows:
    checks that all 16 intersections `(a | ~a) &&& (b | ~b) &&& (c | ~c) &&& (d | ~d)` are nonzero. -/
def checkQuad (mask a b c d : Nat) : Bool :=
  let na := mask ^^^ a
  let nb := mask ^^^ b
  let nc := mask ^^^ c
  let nd := mask ^^^ d
  let p0 := a &&& b
  let p1 := a &&& nb
  let p2 := na &&& b
  let p3 := na &&& nb
  let t0 := p0 &&& c
  let t1 := p0 &&& nc
  let t2 := p1 &&& c
  let t3 := p1 &&& nc
  let t4 := p2 &&& c
  let t5 := p2 &&& nc
  let t6 := p3 &&& c
  let t7 := p3 &&& nc
  (t0 &&& d != 0) && (t0 &&& nd != 0) &&
  (t1 &&& d != 0) && (t1 &&& nd != 0) &&
  (t2 &&& d != 0) && (t2 &&& nd != 0) &&
  (t3 &&& d != 0) && (t3 &&& nd != 0) &&
  (t4 &&& d != 0) && (t4 &&& nd != 0) &&
  (t5 &&& d != 0) && (t5 &&& nd != 0) &&
  (t6 &&& d != 0) && (t6 &&& nd != 0) &&
  (t7 &&& d != 0) && (t7 &&& nd != 0)

def checkD (mask m0 m1 m2 m3 m4 m5 m6 m7 : Nat) : List Nat → Bool
  | [] => true
  | cd :: rest =>
    let ncd := mask ^^^ cd
    (m0 &&& cd != 0) && (m0 &&& ncd != 0) &&
    (m1 &&& cd != 0) && (m1 &&& ncd != 0) &&
    (m2 &&& cd != 0) && (m2 &&& ncd != 0) &&
    (m3 &&& cd != 0) && (m3 &&& ncd != 0) &&
    (m4 &&& cd != 0) && (m4 &&& ncd != 0) &&
    (m5 &&& cd != 0) && (m5 &&& ncd != 0) &&
    (m6 &&& cd != 0) && (m6 &&& ncd != 0) &&
    (m7 &&& cd != 0) && (m7 &&& ncd != 0) &&
    checkD mask m0 m1 m2 m3 m4 m5 m6 m7 rest

def checkC (mask p0 p1 p2 p3 : Nat) : List Nat → Bool
  | [] => true
  | cc :: rest =>
    let ncc := mask ^^^ cc
    checkD mask (p0 &&& cc) (p0 &&& ncc) (p1 &&& cc) (p1 &&& ncc)
                (p2 &&& cc) (p2 &&& ncc) (p3 &&& cc) (p3 &&& ncc) rest &&
    checkC mask p0 p1 p2 p3 rest

def checkB (mask ca nca : Nat) : List Nat → Bool
  | [] => true
  | cb :: rest =>
    let ncb := mask ^^^ cb
    checkC mask (ca &&& cb) (ca &&& ncb) (nca &&& cb) (nca &&& ncb) rest &&
    checkB mask ca nca rest

def checkA (mask : Nat) : List Nat → Bool
  | [] => true
  | ca :: rest =>
    let nca := mask ^^^ ca
    checkB mask ca nca rest && checkA mask rest

/-- Full strength-4 binary covering-array verifier (`all columns < 2^N` and all `C(k,4)` four-tuples cover `0000..1111`). -/
def checkCA4 (N : Nat) (cols : List Nat) : Bool :=
  let bound := 1 <<< N
  let mask := bound - 1
  cols.all (fun c => decide (c < bound)) && checkA mask cols

/-! ## Section 2: Constructive End-to-End Soundness and Monotonicity Theorems -/

theorem land_lt_of_left_lt (a b B : Nat) (ha : a < B) : (a &&& b) < B :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem xor_rowMask_lt (N c : Nat) (hc : c < 2 ^ N) :
    ((2 ^ N - 1) ^^^ c) < 2 ^ N := by
  apply Nat.xor_lt_two_pow
  · exact Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  · exact hc

theorem testBit_neg_col (N c r : Nat) (hr : r < N) :
    (((2 ^ N - 1) ^^^ c).testBit r) = !(c.testBit r) := by
  rw [Nat.testBit_xor, testBit_sub_one_lt N r hr]
  cases c.testBit r <;> rfl

theorem testBit_sel_eq (N x r : Nat) (hr : r < N) (bx : Bool)
    (h : (match bx with | true => x | false => (2 ^ N - 1) ^^^ x).testBit r = true) :
    x.testBit r = bx := by
  cases bx with
  | true => exact h
  | false =>
    rw [testBit_neg_col N x r hr] at h
    cases hx : x.testBit r with
    | false => rfl
    | true =>
      rw [hx] at h
      exact False.elim (Bool.false_ne_true h)

def bitVal (w : Nat) : Bool → Nat
  | true => w
  | false => 0

theorem tuple4_eval (a b c d r : Nat) (ba bb bc bd : Bool)
    (ha : a.testBit r = ba) (hb : b.testBit r = bb)
    (hc : c.testBit r = bc) (hd : d.testBit r = bd) :
    tuple4 a b c d r = bitVal 8 ba + bitVal 4 bb + bitVal 2 bc + bitVal 1 bd := by
  unfold tuple4
  simp only [ha, hb, hc, hd]
  cases ba <;> cases bb <;> cases bc <;> cases bd <;> rfl

/-- Constructive witness extraction from any 4-way bitmask intersection (`0 Classical.choice`). -/
theorem witness_pattern
    (N a b c d : Nat) (ha : a < 2 ^ N)
    (ba bb bc bd : Bool)
    (hne : (((match ba with | true => a | false => (2 ^ N - 1) ^^^ a) &&&
             (match bb with | true => b | false => (2 ^ N - 1) ^^^ b)) &&&
            (match bc with | true => c | false => (2 ^ N - 1) ^^^ c)) &&&
           (match bd with | true => d | false => (2 ^ N - 1) ^^^ d) ≠ 0) :
    ∃ r : Nat, r < N ∧
      a.testBit r = ba ∧ b.testBit r = bb ∧ c.testBit r = bc ∧ d.testBit r = bd := by
  have hx : (match ba with | true => a | false => (2 ^ N - 1) ^^^ a) < 2 ^ N := by
    cases ba with
    | true => exact ha
    | false => exact xor_rowMask_lt N a ha
  have hlt :
      ((((match ba with | true => a | false => (2 ^ N - 1) ^^^ a) &&&
         (match bb with | true => b | false => (2 ^ N - 1) ^^^ b)) &&&
        (match bc with | true => c | false => (2 ^ N - 1) ^^^ c)) &&&
       (match bd with | true => d | false => (2 ^ N - 1) ^^^ d)) < 2 ^ N :=
    land_lt_of_left_lt _ _ _ (land_lt_of_left_lt _ _ _ (land_lt_of_left_lt _ _ _ hx))
  have ⟨r, hr, hbit⟩ := exists_bit_of_ne_zero N _ hlt hne
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and] at hbit
  have h123_4 := Bool.and_eq_true _ _ |>.mp hbit
  have h12_3 := Bool.and_eq_true _ _ |>.mp h123_4.1
  have h1_2 := Bool.and_eq_true _ _ |>.mp h12_3.1
  exact ⟨r, hr,
    testBit_sel_eq N a r hr ba h1_2.1,
    testBit_sel_eq N b r hr bb h1_2.2,
    testBit_sel_eq N c r hr bc h12_3.2,
    testBit_sel_eq N d r hr bd h123_4.2⟩

theorem ne_zero_of_bne_zero {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by
  intro heq
  rw [heq] at h
  exact Bool.false_ne_true h

theorem and_true_left {p q : Bool} (h : (p && q) = true) : p = true :=
  (Bool.and_eq_true p q).mp h |>.1

theorem and_true_right {p q : Bool} (h : (p && q) = true) : q = true :=
  (Bool.and_eq_true p q).mp h |>.2

/-- Constructive soundness of `checkQuad`: passing the 16 bitmask checks implies `CoversAll16 N a b c d`
    (`0 Classical.choice`). -/
theorem checkQuad_sound (N a b c d : Nat)
    (ha : a < 2 ^ N)
    (hok : checkQuad (2 ^ N - 1) a b c d = true) :
    CoversAll16 N a b c d := by
  intro p hp
  unfold checkQuad at hok
  dsimp only at hok
  have h0  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h1  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h2  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h3  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h4  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h5  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h6  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h7  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h8  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h9  := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h10 := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h11 := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h12 := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h13 := ne_zero_of_bne_zero (and_true_right hok);  have hok := and_true_left hok
  have h14 := ne_zero_of_bne_zero (and_true_right hok)
  have h15 := ne_zero_of_bne_zero (and_true_left hok)
  have hcase : ∀ (ba bb bc bd : Bool),
      ((((match ba with | true => a | false => (2 ^ N - 1) ^^^ a) &&&
         (match bb with | true => b | false => (2 ^ N - 1) ^^^ b)) &&&
        (match bc with | true => c | false => (2 ^ N - 1) ^^^ c)) &&&
       (match bd with | true => d | false => (2 ^ N - 1) ^^^ d) ≠ 0) →
      ∃ r : Nat, r < N ∧
        tuple4 a b c d r = bitVal 8 ba + bitVal 4 bb + bitVal 2 bc + bitVal 1 bd := by
    intro ba bb bc bd hne
    have ⟨r, hr, hta, htb, htc, htd⟩ := witness_pattern N a b c d ha ba bb bc bd hne
    exact ⟨r, hr, tuple4_eval a b c d r ba bb bc bd hta htb htc htd⟩
  match p with
  | 0  => exact hcase false false false false h0
  | 1  => exact hcase false false false true  h1
  | 2  => exact hcase false false true  false h2
  | 3  => exact hcase false false true  true  h3
  | 4  => exact hcase false true  false false h4
  | 5  => exact hcase false true  false true  h5
  | 6  => exact hcase false true  true  false h6
  | 7  => exact hcase false true  true  true  h7
  | 8  => exact hcase true  false false false h8
  | 9  => exact hcase true  false false true  h9
  | 10 => exact hcase true  false true  false h10
  | 11 => exact hcase true  false true  true  h11
  | 12 => exact hcase true  true  false false h12
  | 13 => exact hcase true  true  false true  h13
  | 14 => exact hcase true  true  true  false h14
  | 15 => exact hcase true  true  true  true  h15
  | k + 16 =>
    exact False.elim (Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right hp))

theorem checkD_sound (N a b c : Nat) (ha : a < 2 ^ N) :
    ∀ (rest : List Nat),
      let mask := 2 ^ N - 1
      let na := mask ^^^ a
      let nb := mask ^^^ b
      let nc := mask ^^^ c
      let p0 := a &&& b
      let p1 := a &&& nb
      let p2 := na &&& b
      let p3 := na &&& nb
      checkD mask (p0 &&& c) (p0 &&& nc) (p1 &&& c) (p1 &&& nc)
                  (p2 &&& c) (p2 &&& nc) (p3 &&& c) (p3 &&& nc) rest = true →
      ∀ l : Nat, l < rest.length → CoversAll16 N a b c (colAt rest l)
  | [], _, l, hl => False.elim (Nat.not_lt_zero l hl)
  | cd :: rest, hok, 0, _ => by
      have hq : checkQuad (2 ^ N - 1) a b c cd = true := and_true_left hok
      exact checkQuad_sound N a b c cd ha hq
  | cd :: rest, hok, l + 1, hl =>
      checkD_sound N a b c ha rest (and_true_right hok) l (Nat.lt_of_succ_lt_succ hl)

theorem checkC_sound (N a b : Nat) (ha : a < 2 ^ N) :
    ∀ (rest : List Nat),
      let mask := 2 ^ N - 1
      let na := mask ^^^ a
      let nb := mask ^^^ b
      checkC mask (a &&& b) (a &&& nb) (na &&& b) (na &&& nb) rest = true →
      ∀ k l : Nat, k < l → l < rest.length →
        CoversAll16 N a b (colAt rest k) (colAt rest l)
  | [], _, _, l, _, hl => False.elim (Nat.not_lt_zero l hl)
  | cc :: rest, hok, 0, l + 1, _, hl =>
      checkD_sound N a b cc ha rest (and_true_left hok) l (Nat.lt_of_succ_lt_succ hl)
  | _ :: _, _, 0, 0, hkl, _ => False.elim (Nat.lt_irrefl 0 hkl)
  | _ :: _, _, k + 1, 0, hkl, _ => False.elim (Nat.not_lt_zero (k + 1) hkl)
  | _ :: rest, hok, k + 1, l + 1, hkl, hl =>
      checkC_sound N a b ha rest (and_true_right hok) k l
        (Nat.lt_of_succ_lt_succ hkl) (Nat.lt_of_succ_lt_succ hl)

theorem checkB_sound (N a : Nat) (ha : a < 2 ^ N) :
    ∀ (rest : List Nat),
      let mask := 2 ^ N - 1
      checkB mask a (mask ^^^ a) rest = true →
      ∀ j k l : Nat, j < k → k < l → l < rest.length →
        CoversAll16 N a (colAt rest j) (colAt rest k) (colAt rest l)
  | [], _, _, _, l, _, _, hl => False.elim (Nat.not_lt_zero l hl)
  | cb :: rest, hok, 0, k + 1, l + 1, _, hkl, hl =>
      checkC_sound N a cb ha rest (and_true_left hok) k l
        (Nat.lt_of_succ_lt_succ hkl) (Nat.lt_of_succ_lt_succ hl)
  | _ :: _, _, 0, 0, _, hjk, _, _ => False.elim (Nat.lt_irrefl 0 hjk)
  | _ :: _, _, 0, _ + 1, 0, _, hkl, _ => False.elim (Nat.not_lt_zero _ hkl)
  | _ :: _, _, _ + 1, 0, _, hjk, _, _ => False.elim (Nat.not_lt_zero _ hjk)
  | _ :: _, _, _ + 1, _ + 1, 0, _, hkl, _ => False.elim (Nat.not_lt_zero _ hkl)
  | _ :: rest, hok, j + 1, k + 1, l + 1, hjk, hkl, hl =>
      checkB_sound N a ha rest (and_true_right hok) j k l
        (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hkl) (Nat.lt_of_succ_lt_succ hl)

theorem checkA_sound (N : Nat) :
    ∀ (cols : List Nat),
      cols.all (fun c => decide (c < 2 ^ N)) = true →
      checkA (2 ^ N - 1) cols = true →
      IsCA4 N cols
  | [], _, _, _, _, _, l, _, _, _, hl => False.elim (Nat.not_lt_zero l hl)
  | ca :: rest, hall, hok, i, j, k, l, hij, hjk, hkl, hl => by
      have hallSplit : decide (ca < 2 ^ N) = true ∧ rest.all (fun c => decide (c < 2 ^ N)) = true :=
        (Bool.and_eq_true _ _).mp hall
      have hca : ca < 2 ^ N := of_decide_eq_true hallSplit.1
      have hokB : checkB (2 ^ N - 1) ca ((2 ^ N - 1) ^^^ ca) rest = true := and_true_left hok
      have hokA : checkA (2 ^ N - 1) rest = true := and_true_right hok
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (Nat.lt_irrefl 0 hij)
        | succ j' =>
          cases k with
          | zero => exact False.elim (Nat.not_lt_zero _ hjk)
          | succ k' =>
            cases l with
            | zero => exact False.elim (Nat.not_lt_zero _ hkl)
            | succ l' =>
              exact checkB_sound N ca hca rest hokB j' k' l'
                (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hkl) (Nat.lt_of_succ_lt_succ hl)
      | succ i' =>
        cases j with
        | zero => exact False.elim (Nat.not_lt_zero _ hij)
        | succ j' =>
          cases k with
          | zero => exact False.elim (Nat.not_lt_zero _ hjk)
          | succ k' =>
            cases l with
            | zero => exact False.elim (Nat.not_lt_zero _ hkl)
            | succ l' =>
              exact checkA_sound N rest hallSplit.2 hokA i' j' k' l'
                (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjk)
                (Nat.lt_of_succ_lt_succ hkl) (Nat.lt_of_succ_lt_succ hl)

/-- **End-to-End Soundness (`PROVED`, `0 Classical.choice`):**
    If the executable bitmask checker `checkCA4 N cols` returns `true`,
    then `cols` satisfies the mathematical strength-4 covering-array definition `IsCA4 N cols`. -/
theorem checkCA4_sound (N : Nat) (cols : List Nat) (h : checkCA4 N cols = true) :
    IsCA4 N cols := by
  unfold checkCA4 at h
  dsimp only at h
  rw [shiftLeft_one_eq_two_pow] at h
  exact checkA_sound N cols (and_true_left h) (and_true_right h)

theorem colAt_take (cols : List Nat) (k i : Nat) (hi : i < k) :
    colAt (cols.take k) i = colAt cols i := by
  induction cols generalizing k i with
  | nil => simp only [List.take_nil, colAt]
  | cons x xs ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero i hi)
    | succ k' =>
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [List.take_succ_cons, colAt]
        exact ih k' i' (Nat.lt_of_succ_lt_succ hi)

/-- **Column-Deletion Monotonicity (`PROVED`, `0 Classical.choice`):**
    Any prefix `cols.take k'` of a strength-4 binary covering array `CA(N; 4, k, 2)`
    is a valid strength-4 binary covering array `CA(N; 4, k', 2)`, formalizing the
    inherited-width lookup law of the Colbourn/Smolen tables. -/
theorem col_delete_monotone (N k' : Nat) (cols : List Nat)
    (hca : IsCA4 N cols) :
    IsCA4 N (cols.take k') := by
  intro i j k l hij hjk hkl hl
  have hlen : (cols.take k').length ≤ k' ∧ (cols.take k').length ≤ cols.length := by
    rw [List.length_take]
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  have hl_k : l < k' := Nat.lt_of_lt_of_le hl hlen.1
  have hk_k : k < k' := Nat.lt_trans hkl hl_k
  have hj_k : j < k' := Nat.lt_trans hjk hk_k
  have hi_k : i < k' := Nat.lt_trans hij hj_k
  have hl_c : l < cols.length := Nat.lt_of_lt_of_le hl hlen.2
  rw [colAt_take cols k' i hi_k, colAt_take cols k' j hj_k,
      colAt_take cols k' k hk_k, colAt_take cols k' l hl_k]
  exact hca i j k l hij hjk hkl hl_c

/-! ## Section 3: Concrete Showcase Binary Strength-4 Covering Arrays (`5` Arrays) -/

/-- 1. Canonical `CA(16; 4, 5, 2)` (parity-check orthogonal array; optimality `CAN(4,5,2) = 16` is CITED). -/
def ca16_5_cols : List Nat := [
  43690,
  52428,
  61680,
  65280,
  27030
]

/-- 2. Paley-11 / Hadamard-24 `CA(24; 4, 12, 2)` (`495` four-tuples; optimality `CAN(4,12,2) = 24` is CITED). -/
def ca24_12_cols : List Nat := [
  4095,
  4680585,
  9357075,
  1945125,
  3886155,
  7768215,
  15532335,
  14295645,
  11822265,
  6875505,
  13746915,
  10724805
]

/-- 3. Byte-exact 12-column showcase projection (`columns 0..11`, `495` four-tuples) from archived `k206-N145` (`CA(145; 4, 206, 2)`, SHA-256 `861986282f2faf50c907e95b18bf68aa5ffcd823fbf6b2959fb3c387b2228124`, derived from C. P. B. Smolen's `CA(141; 4, 199, 2)`, CC BY 4.0). -/
def public_k206_N145_slice12 : List Nat := [
  28953035838324443197376198369837159217218385,
  24451679319175856400981307275256518463952549,
  40543322379294000243075859626146447153897802,
  25335441679796516608801171386760944793039259,
  491622378899442777085941574255544176016700,
  3746997672578803649723703223207433768346212,
  26886995210686691753581946295101093364028647,
  37546318435633517260039267520830816578298826,
  29967697019070381723217734978574213424158611,
  18555930984559154640480339739841292348597795,
  31369269690714432338304391760409094295324237,
  23703688917771602341008090272656546581879963
]

/-- 4. Byte-exact 12-column showcase projection (`columns 0..11`, `495` four-tuples) from archived `k348-N170` (`CA(170; 4, 348, 2)`, SHA-256 `d1555fb3a7ea929e66d53f5da689f68c20fadff79fca11efeb9e22751827ef34`, own half-Paley 359 ancestry). -/
def public_k348_N170_slice12 : List Nat := [
  570475732717715507812243120535310953751391379889647,
  49702073692122293421138324151134948244253828574455,
  9696486971926176959377278045609592384804866676347,
  14530775422973726503113885387210818464738623171381,
  119944363660113230131459705469017330276100981716894,
  469146996964581115009059448043008061392204652755935,
  271293722062284994586518393503999423508591887875567,
  801360488184085336762219572230838561772667361484519,
  762220019400106125577081645020008490184726124374387,
  758222897908963390678183694275717996270803133388473,
  748678015735605823034222812943239696451136360386396,
  868954193439502484713404494939244702506318585587134
]

/-- 5. Byte-exact 12-column showcase projection (`columns 0..11`, `495` four-tuples) from archived `k382-N174` (`CA(174; 4, 382, 2)`, SHA-256 `e34ce20ff87a6b3c2c632db0837580b2d058d0ad0d7fa08eedb09c3928e67516`, own half-Paley 359 ancestry). -/
def public_k382_N174_slice12 : List Nat := [
  12728751624275912712453602744688324401993962525965277,
  12605536568861597470617762085457695403617660788529583,
  11999152881387413882750562041653445926960051887910135,
  17981150800250684265160040015820193961940084452415091,
  6104873343136043636030792151290258154355510547672893,
  1929261703600516156648997958570543555885894917715902,
  22042392398631000104523692125347391492003546143718399,
  3187549196389046583686585678145767774134010553122255,
  14981141003763843166541351385254169980643765028280551,
  16586226211940386044698096901347399913648776462445939,
  14998299263497866720281549534416567342124755613062713,
  3485683429203118125987555900468950355909629562445692
]

/-! ## Section 4: Pinned Live `ca-tools` Frontier Ledger (`15` Maximal-Width Arrays, `77` Widths) -/

/-- Structured ledger row `(kMin, kMax, N, liveAllUB, liveAllInhK, extUB, extInhK, strictLiveW, pr46MatchW)`
    pinned to `ca-tools` commit `808945f6dc33cda2d0e42cfcc5024a0a679f7a58` (`2026-11-26T21:24:47Z`).
    External upper bounds are `CITED`; full-width `N x kMax` array validity is `COMPUTED`. -/
structure FrontierEntry where
  kMin : Nat
  kMax : Nat
  suppliedRuns : Nat
  liveAllUB : Nat
  liveAllInhK : Nat
  extUB : Nat
  extInhK : Nat
  strictLiveWidths : Nat
  pr46MatchWidths : Nat

def mkEntry (t : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : FrontierEntry :=
  match t with
  | (a, b, c, d, e, f, g, h, i) => ⟨a, b, c, d, e, f, g, h, i⟩

def publicCAN4FrontierLedger : List FrontierEntry := [
  (200, 200, 143, 143, 200, 148, 200, 0, 1),
  (201, 206, 145, 145, 206, 149, 222, 0, 6),
  (207, 207, 147, 149, 222, 149, 222, 1, 0),
  (208, 208, 148, 149, 222, 149, 222, 1, 0),
  (223, 226, 153, 156, 257, 156, 257, 3, 1),
  (227, 230, 154, 156, 257, 156, 257, 4, 0),
  (231, 232, 155, 156, 257, 156, 257, 2, 0),
  (325, 325, 166, 166, 325, 173, 338, 0, 1),
  (326, 326, 167, 167, 326, 173, 338, 0, 1),
  (327, 328, 169, 169, 328, 173, 338, 0, 2),
  (329, 348, 170, 174, 354, 174, 354, 3, 17),
  (349, 354, 171, 174, 354, 174, 354, 6, 0),
  (355, 359, 172, 176, 405, 176, 405, 5, 0),
  (360, 372, 173, 176, 405, 176, 405, 13, 0),
  (373, 382, 174, 176, 405, 176, 405, 10, 0)
].map mkEntry

def comb4 (k : Nat) : Nat :=
  k * (k - 1) * (k - 2) * (k - 3) / 24

def totalPublicFourSubsets : Nat :=
  publicCAN4FrontierLedger.foldl (fun acc e => acc + comb4 e.kMax) 0

def totalCoveredWidths : Nat :=
  publicCAN4FrontierLedger.foldl (fun acc e => acc + (e.kMax - e.kMin + 1)) 0

def totalStrictLiveWidths : Nat :=
  publicCAN4FrontierLedger.foldl (fun acc e => acc + e.strictLiveWidths) 0

def totalPR46MatchWidths : Nat :=
  publicCAN4FrontierLedger.foldl (fun acc e => acc + e.pr46MatchWidths) 0

def allFrontierEntriesConsistent : Bool :=
  publicCAN4FrontierLedger.all (fun e =>
    decide (e.kMin ≤ e.kMax) &&
    decide (e.strictLiveWidths + e.pr46MatchWidths = e.kMax - e.kMin + 1) &&
    decide (e.suppliedRuns ≤ e.liveAllUB) &&
    decide (e.kMax ≤ e.liveAllInhK) &&
    decide (e.suppliedRuns < e.extUB) &&
    decide (e.kMax ≤ e.extInhK))

/-! ## Section 5: Certified Pure-Kernel Theorems (`0 Classical.choice`) -/

/-- **Benchmark Arrays (`PROVED (Lean 4.34.1 kernel)` for `IsCA4`; exact optimality is `CITED`):**
    Direct pure-kernel semantic `IsCA4` upper-bound certification of:
      - `CA(16; 4, 5, 2)` (`5` columns, `5` four-tuples; optimality `CAN(4,5,2) = 16` is `CITED`),
      - `CA(24; 4, 12, 2)` (`12` columns, `495` four-tuples; optimality `CAN(4,12,2) = 24` is `CITED`). -/
theorem benchmark_arrays_ca16_5_and_ca24_12 :
    ca16_5_cols.length = 5 ∧
    IsCA4 16 ca16_5_cols ∧
    ca24_12_cols.length = 12 ∧
    IsCA4 24 ca24_12_cols :=
  ⟨rfl, checkCA4_sound 16 ca16_5_cols (by decide),
   rfl, checkCA4_sound 24 ca24_12_cols (by decide)⟩

/-- **Public Showcase Projections (`PROVED (Lean 4.34.1 kernel)` for 12-col projections; full arrays `COMPUTED`):**
    Direct pure-kernel semantic `IsCA4` certification of three byte-exact 12-column showcase
    projections (`3 x 495 = 1,485` four-tuples) extracted from archived full-width arrays
    `k206-N145`, `k348-N170`, and `k382-N174`. -/
theorem public_showcase_projections_certified :
    public_k206_N145_slice12.length = 12 ∧
    IsCA4 145 public_k206_N145_slice12 ∧
    public_k348_N170_slice12.length = 12 ∧
    IsCA4 170 public_k348_N170_slice12 ∧
    public_k382_N174_slice12.length = 12 ∧
    IsCA4 174 public_k382_N174_slice12 :=
  ⟨rfl, checkCA4_sound 145 public_k206_N145_slice12 (by decide),
   rfl, checkCA4_sound 170 public_k348_N170_slice12 (by decide),
   rfl, checkCA4_sound 174 public_k382_N174_slice12 (by decide)⟩

/-- **Frontier Ledger Arithmetic (`integer arithmetic checked in Lean 4.34.1 kernel`;
    pinned bounds `CITED`, full-width arrays `COMPUTED`):**
    Checks exact arithmetic consistency derived directly from `publicCAN4FrontierLedger`:
      - `15` maximal-width arrays covering `77` distinct widths (`48` strictly below live `ca-tools`
        + `29` matching the author's merged PR-46 rows; all `77` strictly below third-party bounds),
      - exact `15`-array four-subset volume `5599451567`. -/
theorem public_frontier_ledger_arithmetic :
    publicCAN4FrontierLedger.length = 15 ∧
    allFrontierEntriesConsistent = true ∧
    totalCoveredWidths = 77 ∧
    totalStrictLiveWidths = 48 ∧
    totalPR46MatchWidths = 29 ∧
    totalStrictLiveWidths + totalPR46MatchWidths = totalCoveredWidths ∧
    totalPublicFourSubsets = 5599451567 := by
  decide

end CoveringArrayCAN4Cert
