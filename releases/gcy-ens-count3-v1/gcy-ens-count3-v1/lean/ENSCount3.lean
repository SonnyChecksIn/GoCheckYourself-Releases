/-!
# Higher-Arity Base-Dual Density Bounds, Matching-Complex Loose-Triangle Euler Laws,
# All-Rank Symplectic Non-Factorable Annihilators, and Reed-Muller Seam-1B Boundaries

Standalone zero-Mathlib Lean 4.34.1 formalization (`lean -DwarningAsError=true`,
`trustLevel = 0`, zero placeholders, zero compiler-trusted evaluation, zero warnings,
zero `Classical.choice` across every local declaration).

Four quantified algebraic and combinatorial theorem groups:
1. **Theorem 1 (`theorem1_all_arity_step_r_mixed_degree_and_decay_nogo`):**
   Exact falling-factorial step-`r` binomial absorption identity, all-arity cumulative step-`r`
   inequality `fallFact (s - d + r) r * monDim s (d - r) <= fallFact d r * monDim s d` for all
   `r <= d <= s`, degree-`r` dual-density and relative-decay arithmetic no-go inequalities, and
   arbitrary mixed-degree stratum extension.
2. **Theorem 2 (`theorem2_matching_complex_koszul_and_triangle_euler_law`):**
   Exact matching-complex star annihilation `x_M * L_u = 0` modulo overlap axioms for `u in V(M)`,
   exact order-2 Koszul syzygy cancellation identity, exact integer alternating binomial sum
   `altBinomSum (N + 1) r = (-1)^r * C(N, r)`, exact degree-2 Euler characteristic identity
   recovering `R_2 = n * C(3c - 1, 2)`, and exact degree-3 loose-triangle Euler characteristic
   polynomial `6 * chi_3 + 6 * T_3 = (c - 1)^3 n^3 + ... + 6` for linear vertex-degree-`3c`-regular
   3-uniform hypergraphs (given the matching equations `hM2` and `hM3`).
3. **Theorem 3 (`theorem3_symplectic_nonfactorable_annihilators_ai_and_composite_additivity`):**
   Complete all-rank (`forall t`), all-degree (`forall d`) classification of general
   (non-factorable) annihilators of Arf-0 `Q_t` and Arf-1 `1 + Q_t` on canonical multilinear
   `BoolPoly`: exact splitting characterization, principal-ideal annihilator theorem
   `Ann_{<= d}(1 + Q_t) = <Q_t>_{<= d}` (zero extra annihilators at every degree and rank),
   zero-extra theorem for `Q_t` below degree `t`, exact ordinary algebraic immunity `AI(Q_t) = 2`
   for all `t >= 2`, explicit affine involution `flipLeadPair (arf1Poly t) = oddSympPoly (t + 1)`,
   explicit constructive `F_2`-vector-space isomorphisms `HasF2Dim` linking `monDim s d`,
   `dummyLift (annEvenDim t) m d`, and `dummyLift (annOddDim t) m d` directly to `BoolPoly`
   subspaces `B_{s, <= d}`, `Ann_{<= d}(liftDummy m Q_t)`, and `Ann_{<= d}(liftDummy m (1 + Q_t))`
   for ALL `t, m, d`, exact dummy-variable difference law
   `dummyLift (annEvenDim t) m d = dummyLift (annOddDim t) m d + (if d < t then 0 else 2^t * monDim m (d - t))`,
   and variable-disjoint composite annihilator additivity `annDeg(1 + p_1 * p_2) >= a_1 + a_2`.
4. **Theorem 4 (`theorem4_constructive_reed_muller_seam1b_and_recursion` [`axioms = [propext]`],
   `theorem4_zero_axiom_seam1b_arithmetic_and_recursion` [`axioms = []`],
   `theorem4_zero_axiom_finite_witness_ledger` [`axioms = []`]):**
   Constructive Reed-Muller minimum-weight theorem `2^{s - d} <= wt(p)` for all nonzero
   `p : BoolPoly s` of degree `<= d`, constructive tight witness achieving exact weight `2^{s - d}`,
   conditional narrow-regime Seam-1B weight lower bound `2^Delta <= M` (conditional on nonzero
   residual `h` of degree `<= d'`, arity gap `d' + Delta <= r' <= s'`, and `polyWt h <= M * 2^{s' - r'}`),
   strictly pure-kernel quantified arithmetic cancellation and elementary `substSmall` recursion
   inequality `r_min <= d + (r_min - 1) * e_s`, and strictly pure-kernel finite witness ledger.

Foundational scholarship cited:
- Cook & Reckhow (1979), Razborov (1987), Smolensky (1987), Razborov & Rudich (1997),
- Clegg, Edmonds & Impagliazzo (1996), Beame, Impagliazzo, Krajicek, Pitassi & Pudlak (BIKPP, 1996),
- Buss, Impagliazzo, Krajicek, Pudlak, Razborov & Sgall (BIKPRS, 1996/97),
- Grigoriev (1998, 2001), Impagliazzo, Pudlak & Sgall (1999), Ben-Sasson & Impagliazzo (1999),
- Buss, Grigoriev, Impagliazzo & Pitassi (BGIP, 2001), Ben-Sasson & Wigderson (2001),
- Grochow & Pitassi (2014), Krajicek (1994, 1995, 2019),
- Dickson (1901), Reed (1954), Muller (1954), Goodman (1959), Dillon (1974), Rothaus (1976),
- Courtois & Meier (2003), Carlet & Feng (2008).
-/

namespace ENSCount3

/-! ===========================================================================
    SECTION 1: PURE KERNEL ARITHMETIC, FALLING FACTORIALS, & BINOMIALS
=========================================================================== -/

def maxNat : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => maxNat a b + 1

theorem le_maxNat_left : ∀ a b : Nat, a ≤ maxNat a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (le_maxNat_left a b)

theorem le_maxNat_right : ∀ a b : Nat, b ≤ maxNat a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (le_maxNat_right a b)

theorem maxNat_le : ∀ {a b c : Nat}, a ≤ c → b ≤ c → maxNat a b ≤ c
  | 0, _, _, _, hb => hb
  | _ + 1, 0, _, ha, _ => ha
  | _ + 1, _ + 1, 0, ha, _ => False.elim (Nat.not_succ_le_zero _ ha)
  | _ + 1, _ + 1, _ + 1, ha, hb =>
    Nat.succ_le_succ (maxNat_le (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def monDim : Nat → Nat → Nat
  | _, 0 => 1
  | s, d + 1 => monDim s d + choose s (d + 1)

def powNat : Nat → Nat → Nat
  | _, 0 => 1
  | a, n + 1 => a * powNat a n

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, r + 1 => n * fallFact (n - 1) r

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change choose m 0 + choose m 1 = m + 1
    rw [choose_zero, ih]; omega

theorem choose_gt_zero : ∀ n k : Nat, n < k → choose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    change choose n k + choose n (k + 1) = 0
    rw [choose_gt_zero n k (by omega), choose_gt_zero n (k + 1) (by omega)]

theorem choose_le_monDim (s : Nat) : ∀ k : Nat, choose s k ≤ monDim s k
  | 0 => by rw [choose_zero]; exact Nat.le_refl 1
  | k + 1 => by change choose s (k + 1) ≤ monDim s k + choose s (k + 1); omega

theorem monDim_pos (s k : Nat) : 0 < monDim s k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ j ih => change 0 < monDim s j + choose s (j + 1); omega

theorem monDim_succ_succ (m : Nat) :
    ∀ d : Nat, monDim (m + 1) (d + 1) = monDim m (d + 1) + monDim m d
  | 0 => by
    change (1 + choose (m + 1) 1) = (1 + choose m 1) + 1
    rw [choose_one, choose_one]; omega
  | d + 1 => by
    have ih := monDim_succ_succ m d
    change monDim (m + 1) (d + 1) + choose (m + 1) (d + 2) =
           (monDim m (d + 1) + choose m (d + 2)) + (monDim m d + choose m (d + 1))
    have hpas : choose (m + 1) (d + 2) = choose m (d + 1) + choose m (d + 2) := rfl
    rw [ih, hpas]; omega

theorem mul_choose_succ : ∀ (n k : Nat), k ≤ n →
    (k + 1) * choose n (k + 1) = (n - k) * choose n k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by
    change 1 * choose (n + 1) 1 = (n + 1) * choose (n + 1) 0
    rw [choose_one, choose_zero, Nat.one_mul, Nat.mul_one]
  | n + 1, k + 1, h => by
    have hsub0 : n + 1 - (k + 1) = n - k := by omega
    rw [hsub0]
    change (k + 2) * (choose n (k + 1) + choose n (k + 2)) =
           (n - k) * (choose n k + choose n (k + 1))
    rw [Nat.mul_add, Nat.mul_add]
    have h1 := mul_choose_succ n k (by omega)
    by_cases hkn : k + 1 ≤ n
    · have h2 := mul_choose_succ n (k + 1) hkn
      have hsub : n - (k + 1) + 1 = n - k := by omega
      have ha : (k + 2) * choose n (k + 1) = (k + 1) * choose n (k + 1) + choose n (k + 1) := by
        have : k + 2 = (k + 1) + 1 := rfl
        rw [this, Nat.add_mul, Nat.one_mul]
      have hb : (n - k) * choose n (k + 1) = (n - (k + 1)) * choose n (k + 1) + choose n (k + 1) := by
        rw [← hsub, Nat.add_mul, Nat.one_mul]
      rw [ha, h1, h2, hb]; omega
    · have heq : n = k := by omega
      subst heq
      rw [choose_gt_zero n (n + 1) (by omega), choose_gt_zero n (n + 2) (by omega)]
      simp

theorem fallFact_mono {a b : Nat} (h : a ≤ b) : ∀ r : Nat, fallFact a r ≤ fallFact b r
  | 0 => Nat.le_refl 1
  | r + 1 => Nat.mul_le_mul h (fallFact_mono (Nat.sub_le_sub_right h 1) r)

theorem fallFact_pos : ∀ (r n : Nat), r ≤ n → 0 < fallFact n r
  | 0, _, _ => Nat.zero_lt_one
  | r + 1, n, h => Nat.mul_pos (by omega) (fallFact_pos r (n - 1) (by omega))

theorem fallFact_succ_right : ∀ (r n : Nat), fallFact n (r + 1) = (n - r) * fallFact n r
  | 0, n => by simp [fallFact]
  | r + 1, n => by
    change n * fallFact (n - 1) (r + 1) = (n - (r + 1)) * (n * fallFact (n - 1) r)
    rw [fallFact_succ_right r (n - 1)]
    have hsub : n - 1 - r = n - (r + 1) := by omega
    rw [hsub, ← Nat.mul_assoc, Nat.mul_comm n (n - (r + 1)), Nat.mul_assoc]

/-! ===========================================================================
    SECTION 2 (THEOREM 1): ALL-ARITY STEP-r BINOMIAL LAW, MIXED-DEGREE
    DUAL-DENSITY, AND HIGHER-DEGREE SPARSE IDEAL DECAY NO-GO CEILING
=========================================================================== -/

theorem fallFact_step_choose :
    ∀ (r s j : Nat), j + r ≤ s →
      fallFact (j + r) r * choose s (j + r) = fallFact (s - j) r * choose s j
  | 0, s, j, _ => by simp [fallFact]
  | r + 1, s, j, h => by
    have ih := fallFact_step_choose r s j (by omega)
    have habs := mul_choose_succ s (j + r) (by omega)
    have hsub1 : j + (r + 1) - 1 = j + r := by omega
    have hsub2 : s - (j + r) = (s - j) - r := by omega
    change ((j + (r + 1)) * fallFact (j + (r + 1) - 1) r) * choose s (j + (r + 1)) =
           fallFact (s - j) (r + 1) * choose s j
    rw [hsub1, fallFact_succ_right r (s - j)]
    have hL : (j + (r + 1)) * fallFact (j + r) r * choose s (j + (r + 1)) =
              fallFact (j + r) r * ((j + r + 1) * choose s (j + r + 1)) := by
      have heq : j + (r + 1) = j + r + 1 := by omega
      rw [heq, Nat.mul_comm (j + r + 1) (fallFact (j + r) r), Nat.mul_assoc]
    rw [hL, habs, hsub2]
    have hM : fallFact (j + r) r * ((s - j - r) * choose s (j + r)) =
              (s - j - r) * (fallFact (j + r) r * choose s (j + r)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (fallFact (j + r) r) (s - j - r), Nat.mul_assoc]
    rw [hM, ih, Nat.mul_assoc]

theorem all_arity_monDim_step_r (s d r : Nat) (hrd : r ≤ d) (hds : d ≤ s) :
    fallFact (s - d + r) r * monDim s (d - r) ≤ fallFact d r * monDim s d := by
  have haux : ∀ k : Nat, k ≤ d - r →
      fallFact (s - d + r) r * monDim s k ≤ fallFact d r * monDim s (k + r) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : monDim s 0 = 1 := rfl
      have hstep := fallFact_step_choose r s 0 (by omega)
      simp only [Nat.zero_add, Nat.sub_zero, choose_zero, Nat.mul_one] at hstep
      have hA : fallFact (s - d + r) r ≤ fallFact s r := fallFact_mono (by omega) r
      have hB : fallFact r r * choose s r ≤ fallFact d r * choose s r :=
        Nat.mul_le_mul_right _ (fallFact_mono hrd r)
      have hC : fallFact d r * choose s r ≤ fallFact d r * monDim s r :=
        Nat.mul_le_mul_left _ (choose_le_monDim s r)
      rw [h0, Nat.mul_one, Nat.zero_add]
      exact Nat.le_trans hA (hstep ▸ Nat.le_trans hB hC)
    | succ j ih =>
      intro hle
      have ihj := ih (by omega)
      have hstep := fallFact_step_choose r s (j + 1) (by omega)
      have hL : fallFact (s - d + r) r * choose s (j + 1) ≤
                fallFact (s - (j + 1)) r * choose s (j + 1) :=
        Nat.mul_le_mul_right _ (fallFact_mono (by omega) r)
      have hR : fallFact (j + 1 + r) r * choose s (j + 1 + r) ≤
                fallFact d r * choose s (j + 1 + r) :=
        Nat.mul_le_mul_right _ (fallFact_mono (by omega) r)
      have hterm : fallFact (s - d + r) r * choose s (j + 1) ≤
                   fallFact d r * choose s (j + 1 + r) :=
        Nat.le_trans hL (hstep ▸ hR)
      have hidx : j + 1 + r = (j + r) + 1 := by omega
      change fallFact (s - d + r) r * (monDim s j + choose s (j + 1)) ≤
             fallFact d r * monDim s (j + 1 + r)
      rw [hidx]
      change fallFact (s - d + r) r * (monDim s j + choose s (j + 1)) ≤
             fallFact d r * (monDim s (j + r) + choose s (j + r + 1))
      rw [Nat.mul_add (fallFact (s - d + r) r), Nat.mul_add (fallFact d r)]
      rw [hidx] at hterm
      exact Nat.add_le_add ihj hterm
  have hres := haux (d - r) (Nat.le_refl _)
  have hsub : d - r + r = d := by omega
  rw [hsub] at hres
  exact hres

theorem all_arity_dual_density (s d r q Rr : Nat)
    (hrd : r ≤ d) (hds : d ≤ s) (hq : 1 ≤ q)
    (hthresh : q * Rr * fallFact d r ≤ fallFact (s - d + r) r) :
    q * (Rr * monDim s (d - r)) ≤ monDim s d ∧
    (q - 1) * monDim s d ≤ q * (monDim s d - Rr * monDim s (d - r)) := by
  have hstep := all_arity_monDim_step_r s d r hrd hds
  have hdPos : 0 < fallFact d r := fallFact_pos r d hrd
  have m1 := Nat.mul_le_mul_right (monDim s (d - r)) hthresh
  have hL : (q * (Rr * monDim s (d - r))) * fallFact d r =
            q * Rr * fallFact d r * monDim s (d - r) := by
    rw [← Nat.mul_assoc q Rr (monDim s (d - r)),
        Nat.mul_assoc (q * Rr) (monDim s (d - r)) (fallFact d r),
        Nat.mul_comm (monDim s (d - r)) (fallFact d r), ← Nat.mul_assoc]
  have hR : monDim s d * fallFact d r = fallFact d r * monDim s d := Nat.mul_comm _ _
  have hFull : (q * (Rr * monDim s (d - r))) * fallFact d r ≤ monDim s d * fallFact d r := by
    rw [hL, hR]
    exact Nat.le_trans m1 hstep
  have hqBound : q * (Rr * monDim s (d - r)) ≤ monDim s d := Nat.le_of_mul_le_mul_right hFull hdPos
  have hLe : Rr * monDim s (d - r) ≤ monDim s d := by
    have : 1 * (Rr * monDim s (d - r)) ≤ q * (Rr * monDim s (d - r)) := Nat.mul_le_mul_right _ hq
    omega
  refine ⟨hqBound, ?_⟩
  have hdist : q * (monDim s d - Rr * monDim s (d - r)) + q * (Rr * monDim s (d - r)) = q * monDim s d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hLe]
  have hqsplit : q * monDim s d = (q - 1) * monDim s d + monDim s d := by
    have hq1 : q = (q - 1) + 1 := by omega
    calc q * monDim s d
        = ((q - 1) + 1) * monDim s d := congrArg (· * monDim s d) hq1
      _ = (q - 1) * monDim s d + 1 * monDim s d := Nat.add_mul (q - 1) 1 (monDim s d)
      _ = (q - 1) * monDim s d + monDim s d := by rw [Nat.one_mul]
  omega

theorem all_arity_decay_nogo_barrier
    (s k d r q Rr dualK dualKD a b : Nat)
    (hrle : r ≤ k + d) (hleS : k + d ≤ s) (hq : 1 ≤ q)
    (hthresh : q * Rr * fallFact (k + d) r ≤ fallFact (s - (k + d) + r) r)
    (hDualKLe : dualK ≤ monDim s k)
    (hCodim : monDim s (k + d) ≤ dualKD + Rr * monDim s (k + d - r))
    (hDecay : dualKD * powNat b d * monDim s k ≤ dualK * powNat a d * monDim s (k + d)) :
    (q - 1) * powNat b d ≤ q * powNat a d := by
  have hd := (all_arity_dual_density s (k + d) r q Rr hrle hleS hq hthresh).2
  have hSubLe : monDim s (k + d) - Rr * monDim s (k + d - r) ≤ dualKD := by omega
  have hDualLo : (q - 1) * monDim s (k + d) ≤ q * dualKD :=
    Nat.le_trans hd (Nat.mul_le_mul_left q hSubLe)
  have hPosM : 0 < monDim s k * monDim s (k + d) :=
    Nat.mul_pos (monDim_pos s k) (monDim_pos s (k + d))
  have m1 := Nat.mul_le_mul_right (powNat b d * monDim s k) hDualLo
  have eL : (q - 1) * monDim s (k + d) * (powNat b d * monDim s k) =
            ((q - 1) * powNat b d) * (monDim s k * monDim s (k + d)) := by
    rw [Nat.mul_assoc (q - 1), Nat.mul_comm (monDim s (k + d)) (powNat b d * monDim s k),
        Nat.mul_assoc (powNat b d) (monDim s k) (monDim s (k + d)), ← Nat.mul_assoc (q - 1)]
  have eM : q * dualKD * (powNat b d * monDim s k) = q * (dualKD * powNat b d * monDim s k) := by
    rw [Nat.mul_assoc q dualKD, Nat.mul_assoc dualKD (powNat b d) (monDim s k)]
  have m2 := Nat.mul_le_mul_left q hDecay
  have m3 : q * (dualK * powNat a d * monDim s (k + d)) ≤
            q * (monDim s k * powNat a d * monDim s (k + d)) :=
    Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDualKLe))
  have eR : q * (monDim s k * powNat a d * monDim s (k + d)) =
            (q * powNat a d) * (monDim s k * monDim s (k + d)) := by
    rw [Nat.mul_comm (monDim s k) (powNat a d), Nat.mul_assoc (powNat a d), ← Nat.mul_assoc]
  have hFull : ((q - 1) * powNat b d) * (monDim s k * monDim s (k + d)) ≤
               (q * powNat a d) * (monDim s k * monDim s (k + d)) :=
    Nat.le_trans (eL ▸ m1) (Nat.le_trans (eM ▸ m2) (eR ▸ m3))
  exact Nat.le_of_mul_le_mul_right hFull hPosM

/-- Mixed-degree ideal generator strata `(degree r, count R_r, integer weight w)`. -/
def sumStrataCodim (s D : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (r, Rr, _) :: rest => Rr * monDim s (D - r) + sumStrataCodim s D rest

def sumStrataWeights : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, w) :: rest => w + sumStrataWeights rest

theorem mixed_degree_strata_codim_bound (s D Q : Nat) (hDs : D ≤ s) :
    ∀ strata : List (Nat × Nat × Nat),
      (∀ st, st ∈ strata → st.1 ≤ D ∧ Q * st.2.1 * fallFact D st.1 ≤ st.2.2 * fallFact (s - D + st.1) st.1) →
      Q * sumStrataCodim s D strata ≤ sumStrataWeights strata * monDim s D
  | [], _ => by simp [sumStrataCodim, sumStrataWeights]
  | (r, Rr, w) :: rest, h => by
    have hhead := h (r, Rr, w) (List.Mem.head rest)
    have htail := mixed_degree_strata_codim_bound s D Q hDs rest (fun u hu => h u (List.Mem.tail _ hu))
    have hstep := all_arity_monDim_step_r s D r hhead.1 hDs
    have hdPos : 0 < fallFact D r := fallFact_pos r D hhead.1
    have m1 := Nat.mul_le_mul_right (monDim s (D - r)) hhead.2
    have hL : (Q * (Rr * monDim s (D - r))) * fallFact D r =
              Q * Rr * fallFact D r * monDim s (D - r) := by
      rw [← Nat.mul_assoc Q Rr (monDim s (D - r)),
          Nat.mul_assoc (Q * Rr) (monDim s (D - r)) (fallFact D r),
          Nat.mul_comm (monDim s (D - r)) (fallFact D r), ← Nat.mul_assoc]
    have hM : w * fallFact (s - D + r) r * monDim s (D - r) =
              w * (fallFact (s - D + r) r * monDim s (D - r)) := Nat.mul_assoc _ _ _
    have hR : (w * monDim s D) * fallFact D r = w * (fallFact D r * monDim s D) := by
      rw [Nat.mul_assoc w, Nat.mul_comm (monDim s D) (fallFact D r)]
    have hFull : (Q * (Rr * monDim s (D - r))) * fallFact D r ≤ (w * monDim s D) * fallFact D r := by
      rw [hL, hR]
      exact Nat.le_trans m1 (hM ▸ Nat.mul_le_mul_left w hstep)
    have hOne : Q * (Rr * monDim s (D - r)) ≤ w * monDim s D :=
      Nat.le_of_mul_le_mul_right hFull hdPos
    simp only [sumStrataCodim, sumStrataWeights, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add hOne htail

theorem mixed_degree_decay_nogo_barrier
    (s k d Q dualK dualKD a b : Nat) (strata : List (Nat × Nat × Nat))
    (hleS : k + d ≤ s)
    (hStrata : ∀ st, st ∈ strata →
      st.1 ≤ k + d ∧ Q * st.2.1 * fallFact (k + d) st.1 ≤ st.2.2 * fallFact (s - (k + d) + st.1) st.1)
    (hWle : sumStrataWeights strata ≤ Q)
    (hDualKLe : dualK ≤ monDim s k)
    (hCodim : monDim s (k + d) ≤ dualKD + sumStrataCodim s (k + d) strata)
    (hDecay : dualKD * powNat b d * monDim s k ≤ dualK * powNat a d * monDim s (k + d)) :
    (Q - sumStrataWeights strata) * powNat b d ≤ Q * powNat a d := by
  have hBound := mixed_degree_strata_codim_bound s (k + d) Q hleS strata hStrata
  have hDualLo : (Q - sumStrataWeights strata) * monDim s (k + d) ≤ Q * dualKD := by
    have h1 : Q * monDim s (k + d) ≤ Q * dualKD + Q * sumStrataCodim s (k + d) strata := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Q hCodim
    have h2 : Q * monDim s (k + d) = (Q - sumStrataWeights strata) * monDim s (k + d) +
                                     sumStrataWeights strata * monDim s (k + d) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hWle]
    omega
  have hPosM : 0 < monDim s k * monDim s (k + d) :=
    Nat.mul_pos (monDim_pos s k) (monDim_pos s (k + d))
  have m1 := Nat.mul_le_mul_right (powNat b d * monDim s k) hDualLo
  have eL : (Q - sumStrataWeights strata) * monDim s (k + d) * (powNat b d * monDim s k) =
            ((Q - sumStrataWeights strata) * powNat b d) * (monDim s k * monDim s (k + d)) := by
    rw [Nat.mul_assoc (Q - sumStrataWeights strata),
        Nat.mul_comm (monDim s (k + d)) (powNat b d * monDim s k),
        Nat.mul_assoc (powNat b d) (monDim s k) (monDim s (k + d)),
        ← Nat.mul_assoc (Q - sumStrataWeights strata)]
  have eM : Q * dualKD * (powNat b d * monDim s k) = Q * (dualKD * powNat b d * monDim s k) := by
    rw [Nat.mul_assoc Q dualKD, Nat.mul_assoc dualKD (powNat b d) (monDim s k)]
  have m2 := Nat.mul_le_mul_left Q hDecay
  have m3 : Q * (dualK * powNat a d * monDim s (k + d)) ≤
            Q * (monDim s k * powNat a d * monDim s (k + d)) :=
    Nat.mul_le_mul_left Q (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDualKLe))
  have eR : Q * (monDim s k * powNat a d * monDim s (k + d)) =
            (Q * powNat a d) * (monDim s k * monDim s (k + d)) := by
    rw [Nat.mul_comm (monDim s k) (powNat a d), Nat.mul_assoc (powNat a d), ← Nat.mul_assoc]
  have hFull : ((Q - sumStrataWeights strata) * powNat b d) * (monDim s k * monDim s (k + d)) ≤
               (Q * powNat a d) * (monDim s k * monDim s (k + d)) :=
    Nat.le_trans (eL ▸ m1) (Nat.le_trans (eM ▸ m2) (eR ▸ m3))
  exact Nat.le_of_mul_le_mul_right hFull hPosM

/-- **Headline Target Theorem 1 (`PROVED`, `trustLevel = 0`, zero `Classical.choice`):**
    All-arity step-`r` binomial ratio, degree-`r` dual-density and relative-decay arithmetic
    no-go inequalities, and arbitrary mixed-degree stratum extension. -/
theorem theorem1_all_arity_step_r_mixed_degree_and_decay_nogo :
    (∀ s d r : Nat, r ≤ d → d ≤ s →
      fallFact (s - d + r) r * monDim s (d - r) ≤ fallFact d r * monDim s d) ∧
    (∀ s d r q Rr : Nat, r ≤ d → d ≤ s → 1 ≤ q →
      q * Rr * fallFact d r ≤ fallFact (s - d + r) r →
      (q - 1) * monDim s d ≤ q * (monDim s d - Rr * monDim s (d - r))) ∧
    (∀ s k d r q Rr dualK dualKD a b : Nat,
      r ≤ k + d → k + d ≤ s → 1 ≤ q →
      q * Rr * fallFact (k + d) r ≤ fallFact (s - (k + d) + r) r →
      dualK ≤ monDim s k →
      monDim s (k + d) ≤ dualKD + Rr * monDim s (k + d - r) →
      dualKD * powNat b d * monDim s k ≤ dualK * powNat a d * monDim s (k + d) →
      (q - 1) * powNat b d ≤ q * powNat a d) ∧
    (∀ (s k d Q dualK dualKD a b : Nat) (strata : List (Nat × Nat × Nat)),
      k + d ≤ s →
      (∀ st, st ∈ strata →
        st.1 ≤ k + d ∧ Q * st.2.1 * fallFact (k + d) st.1 ≤ st.2.2 * fallFact (s - (k + d) + st.1) st.1) →
      sumStrataWeights strata ≤ Q →
      dualK ≤ monDim s k →
      monDim s (k + d) ≤ dualKD + sumStrataCodim s (k + d) strata →
      dualKD * powNat b d * monDim s k ≤ dualK * powNat a d * monDim s (k + d) →
      (Q - sumStrataWeights strata) * powNat b d ≤ Q * powNat a d) := by
  refine ⟨all_arity_monDim_step_r, ?_, all_arity_decay_nogo_barrier, mixed_degree_decay_nogo_barrier⟩
  intro s d r q Rr hrd hds hq hth
  exact (all_arity_dual_density s d r q Rr hrd hds hq hth).2

/-! ===========================================================================
    SECTION 3 (THEOREM 2): MATCHING-COMPLEX KOSZUL COMPLEX & DEGREE-3
    LOOSE-TRIANGLE EULER CHARACTERISTIC LAW ON LINEAR `Count_3(H)`
=========================================================================== -/

def xorBoolList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorBoolList bs)

def andEdgeList (x : Nat → Bool) : List Nat → Bool
  | [] => true
  | e :: es => x e && andEdgeList x es

def starSumEval (x : Nat → Bool) (star : List Nat) : Bool :=
  xorBoolList (star.map x)

def vertexAxiomEval (x : Nat → Bool) (star : List Nat) : Bool :=
  xor true (starSumEval x star)

theorem andEdgeList_of_mem_false (x : Nat → Bool) (e0 : Nat) (he0 : x e0 = false) :
    ∀ M : List Nat, e0 ∈ M → andEdgeList x M = false
  | [], h => by cases h
  | e :: es, h => by
    cases h with
    | head => simp only [andEdgeList, he0, Bool.false_and]
    | tail _ hmem =>
      simp only [andEdgeList, andEdgeList_of_mem_false x e0 he0 es hmem, Bool.and_false]

theorem beq_nat_eq_true_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  Nat.beq_eq_true_eq a b ▸ Iff.rfl

theorem starSum_single_hit (x : Nat → Bool) (e0 : Nat) (he0 : x e0 = true) :
    ∀ star : List Nat,
      e0 ∈ star →
      (∀ e, e ∈ star → e ≠ e0 → x e = false) →
      (star.filter (fun e => e == e0)).length = 1 →
      starSumEval x star = true := by
  intro star
  induction star with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hmem hoth hcnt
    cases ha : (a == e0)
    · have hne : a ≠ e0 := by
        intro hEq; have ht := (beq_nat_eq_true_iff a e0).mpr hEq; rw [ha] at ht; cases ht
      have hmem' : e0 ∈ rest := by
        cases hmem with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte] at hcnt
      have hxa : x a = false := hoth a (List.Mem.head rest) hne
      have ihval := ih hmem' (fun e he => hoth e (List.Mem.tail a he)) hcnt
      simp only [starSumEval, List.map_cons, xorBoolList, hxa, Bool.false_xor]
      exact ihval
    · have haEq : a = e0 := (beq_nat_eq_true_iff a e0).mp ha
      subst haEq
      simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons] at hcnt
      have hnone : ∀ e, e ∈ rest → e ≠ a := by
        intro e he hEq
        subst hEq
        have hpos : 0 < (rest.filter (fun z => z == e)).length := by
          clear hcnt ih hmem hoth ha
          induction rest with
          | nil => cases he
          | cons b bs ihr =>
            simp only [List.filter_cons]
            cases he with
            | head =>
              have hself : (e == e) = true := (beq_nat_eq_true_iff e e).mpr rfl
              simp only [hself, ↓reduceIte, List.length_cons]; omega
            | tail _ hm =>
              have := ihr hm
              cases hbe : (b == e)
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact this
              · simp only [↓reduceIte, List.length_cons]; omega
        omega
      have hrestZero : starSumEval x rest = false := by
        have hfalse : ∀ e, e ∈ rest → x e = false := fun e he => hoth e (List.Mem.tail a he) (hnone e he)
        clear hcnt ih hmem hoth hnone ha
        induction rest with
        | nil => rfl
        | cons b bs ihr =>
          have hb := hfalse b (List.Mem.head bs)
          have hbs : starSumEval x bs = false := ihr (fun e he' => hfalse e (List.Mem.tail b he'))
          simp only [starSumEval, List.map_cons, xorBoolList, hb, Bool.false_xor]
          exact hbs
      simp only [starSumEval, List.map_cons, xorBoolList, he0]
      change xor true (starSumEval x rest) = true
      rw [hrestZero]; rfl

/-- **Matching-Complex Annihilation Lemma (`PROVED`):**
    If `e0 in M` belongs uniquely to `star(u)` and `x` obeys the quadratic overlap axioms
    `(x e0 && x e) = false` for all `e in star(u) \ {e0}`, then `x_M * L_u(x) = false`! -/
theorem matching_complex_star_annihilation
    (x : Nat → Bool) (M star : List Nat) (e0 : Nat)
    (he0M : e0 ∈ M) (he0Star : e0 ∈ star)
    (hUnique : (star.filter (fun e => e == e0)).length = 1)
    (hOv : ∀ e, e ∈ star → e ≠ e0 → (x e0 && x e) = false) :
    (andEdgeList x M && vertexAxiomEval x star) = false := by
  cases hxe0 : x e0
  · rw [andEdgeList_of_mem_false x e0 hxe0 M he0M]; rfl
  · have hoth : ∀ e, e ∈ star → e ≠ e0 → x e = false := by
      intro e he hne
      have h0 := hOv e he hne
      rw [hxe0, Bool.true_and] at h0
      exact h0
    have hs := starSum_single_hit x e0 hxe0 star he0Star hoth hUnique
    unfold vertexAxiomEval
    rw [hs]; simp

theorem xorBoolList_and_right (c : Bool) :
    ∀ bs : List Bool, xorBoolList (bs.map (fun b => b && c)) = (xorBoolList bs && c)
  | [] => by simp [xorBoolList]
  | b :: bs => by
    simp only [List.map_cons, xorBoolList, xorBoolList_and_right c bs]
    cases b <;> cases c <;> cases xorBoolList bs <;> rfl

/-- **Exact Order-2 Matching-Complex Koszul Syzygy Identity (`PROVED`):**
    For ALL stars `starU, starV` and ALL Boolean assignments `x`:
    `L_u + L_v + sum_{e in starU} (x_e * L_v) + sum_{e' in starV} (x_{e'} * L_u) = 0`! -/
theorem koszul_order2_syzygy_identity (x : Nat → Bool) (starU starV : List Nat) :
    xor (xor (vertexAxiomEval x starU) (vertexAxiomEval x starV))
        (xor (xorBoolList (starU.map (fun e => x e && vertexAxiomEval x starV)))
             (xorBoolList (starV.map (fun e => x e && vertexAxiomEval x starU)))) = false := by
  have hU : xorBoolList (starU.map (fun e => x e && vertexAxiomEval x starV)) =
            (starSumEval x starU && vertexAxiomEval x starV) := by
    have hmap : starU.map (fun e => x e && vertexAxiomEval x starV) =
                (starU.map x).map (fun b => b && vertexAxiomEval x starV) := by
      rw [List.map_map]; rfl
    rw [hmap, xorBoolList_and_right]; rfl
  have hV : xorBoolList (starV.map (fun e => x e && vertexAxiomEval x starU)) =
            (starSumEval x starV && vertexAxiomEval x starU) := by
    have hmap : starV.map (fun e => x e && vertexAxiomEval x starU) =
                (starV.map x).map (fun b => b && vertexAxiomEval x starU) := by
      rw [List.map_map]; rfl
    rw [hmap, xorBoolList_and_right]; rfl
  rw [hU, hV]
  unfold vertexAxiomEval
  cases starSumEval x starU <;> cases starSumEval x starV <;> rfl

/-- Alternating integer sign `(-1)^r` defined structurally without modular arithmetic. -/
def altSign : Nat → Int
  | 0 => 1
  | r + 1 => -altSign r

/-- Alternating binomial sum `sum_{j=0}^r (-1)^j C(N, j)`. -/
def altBinomSum (N : Nat) : Nat → Int
  | 0 => 1
  | r + 1 => altBinomSum N r + altSign (r + 1) * (choose N (r + 1) : Int)

theorem altBinomSum_succ (N : Nat) :
    ∀ r : Nat, altBinomSum (N + 1) r = altSign r * (choose N r : Int)
  | 0 => by simp [altBinomSum, altSign, choose_zero]
  | r + 1 => by
    have ih := altBinomSum_succ N r
    simp only [altBinomSum, ih, altSign]
    have hpas : (choose (N + 1) (r + 1) : Int) = (choose N r : Int) + (choose N (r + 1) : Int) := by
      change ((choose N r + choose N (r + 1) : Nat) : Int) = _
      exact Int.natCast_add (choose N r) (choose N (r + 1))
    rw [hpas, Int.neg_mul, Int.neg_mul, Int.mul_add]
    omega

theorem two_mul_choose_two_int (n : Int) (hn : 1 ≤ n) :
    2 * (choose n.toNat 2 : Int) = n * (n - 1) := by
  have hnat : ∀ k : Nat, 2 * choose k 2 = k * (k - 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      change 2 * (choose j 1 + choose j 2) = (j + 1) * j
      rw [choose_one, Nat.mul_add, ih]
      cases j with
      | zero => rfl
      | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
          rw [Nat.add_mul, Nat.mul_add]; omega
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]; omega
  have h1 := hnat n.toNat
  have hcast : (n.toNat : Int) = n := Int.toNat_of_nonneg (by omega)
  have hsub : ((n.toNat - 1 : Nat) : Int) = n - 1 := by omega
  have hInt : (2 : Int) * (choose n.toNat 2 : Int) = (n.toNat : Int) * ((n.toNat - 1 : Nat) : Int) := by
    have := congrArg (Int.ofNat) h1
    simpa [Int.natCast_mul] using this
  rw [hcast, hsub] at hInt
  exact hInt

/-- Small integer-ring helpers for clean zero-choice polynomial normalization. -/
theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

theorem degree2_euler_exact_r2 (n c M2 : Int)
    (hM2 : 2 * M2 = (c * n) * (c * n - 9 * c + 2)) :
    (n - 1) * (n - 2) - 2 * (n - 4) * (c * n) + 2 * M2 =
      2 + 2 * ((c - 1) * n) + ((c - 1) * n) * ((c - 1) * n - 1) -
        n * (3 * c - 1) * (3 * c - 2) := by
  rw [hM2]
  -- Normalize every monomial cleanly to `k * atom` where atoms are:
  -- `c2n2 = (c*c)*(n*n)`, `cn2 = c*(n*n)`, `n2 = n*n`, `c2n = (c*c)*n`, `cn = c*n`, `n`.
  have e1 : (n - 1) * (n - 2) = n * n - 3 * n + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]; omega
  have e2 : 2 * (n - 4) * (c * n) = 2 * (c * (n * n)) - 8 * (c * n) := by
    rw [Int.mul_sub, Int.sub_mul]
    have a1 : 2 * n * (c * n) = 2 * (c * (n * n)) := by
      rw [Int.mul_assoc 2 n (c * n), int_mul_left_comm n c n]
    have a2 : 2 * 4 * (c * n) = 8 * (c * n) := rfl
    rw [a1, a2]
  have e3 : (c * n) * (c * n - 9 * c + 2) = (c * c) * (n * n) - 9 * ((c * c) * n) + 2 * (c * n) := by
    rw [Int.mul_add, Int.mul_sub]
    have a1 : (c * n) * (c * n) = (c * c) * (n * n) := by
      rw [Int.mul_assoc c n (c * n), int_mul_left_comm n c n, ← Int.mul_assoc c c (n * n)]
    have a2 : (c * n) * (9 * c) = 9 * ((c * c) * n) := by
      rw [Int.mul_comm (c * n) (9 * c), Int.mul_assoc 9 c (c * n), ← Int.mul_assoc c c n]
    have a3 : (c * n) * 2 = 2 * (c * n) := Int.mul_comm _ _
    rw [a1, a2, a3]
  have r1 : 2 * ((c - 1) * n) = 2 * (c * n) - 2 * n := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
  have r2 : ((c - 1) * n) * ((c - 1) * n - 1) =
            (c * c) * (n * n) - 2 * (c * (n * n)) + n * n - c * n + n := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.one_mul]
    have a1 : (c * n - n) * (c * n - n) = (c * c) * (n * n) - 2 * (c * (n * n)) + n * n := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p1 : (c * n) * (c * n) = (c * c) * (n * n) := by
        rw [Int.mul_assoc c n (c * n), int_mul_left_comm n c n, ← Int.mul_assoc c c (n * n)]
      have p2 : (c * n) * n = c * (n * n) := Int.mul_assoc c n n
      have p3 : n * (c * n) = c * (n * n) := int_mul_left_comm n c n
      rw [p1, p2, p3]; omega
    rw [a1]; omega
  have r3 : n * (3 * c - 1) * (3 * c - 2) = 9 * ((c * c) * n) - 9 * (c * n) + 2 * n := by
    rw [Int.mul_assoc n (3 * c - 1) (3 * c - 2), Int.mul_comm n]
    have p1 : (3 * c - 1) * (3 * c - 2) = 9 * (c * c) - 9 * c + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have a1 : 3 * c * (3 * c) = 9 * (c * c) := by
        rw [Int.mul_assoc 3 c (3 * c), int_mul_left_comm c 3 c, ← Int.mul_assoc 3 3 (c * c)]; rfl
      have a2 : 3 * c * 2 = 6 * c := by rw [Int.mul_comm (3 * c) 2, ← Int.mul_assoc 2 3 c]; rfl
      rw [a1, a2]; omega
    rw [p1, Int.add_mul, Int.sub_mul, Int.mul_assoc 9 (c * c) n, Int.mul_assoc 9 c n]
  rw [e1, e2, e3, r1, r2, r3]
  omega

/-- **Exact Degree-3 Loose-Triangle Euler Characteristic Polynomial Identity (`PROVED`, `∀ n c`):**
    Given the linear vertex-degree-`3c`-regular 3-uniform matching relations (`m = c * n`, `Delta = 3 * c`),
    `6 * chi_3 + 6 * T_3 = (c - 1)^3 n^3 + (-27 c^3 + 54 c^2 - 33 c + 6) n^2 + (216 c^3 - 297 c^2 + 116 c - 11) n + 6`. -/
theorem degree3_loose_triangle_euler_polynomial (n c M2 M3 T3 : Int)
    (hM2 : 2 * M2 = (c * n) * (c * n - 9 * c + 2))
    (hM3 : 6 * M3 + 6 * T3 = 2 * M2 * (c * n - 18 * c + 4) + 6 * (c * n) * (3 * c - 1) * (3 * c - 1)) :
    (-(n - 1) * (n - 2) * (n - 3) + 3 * (n - 4) * (n - 5) * (c * n) - 6 * (n - 7) * M2 + 6 * M3) + 6 * T3 =
      ((c - 1) * (c - 1) * (c - 1)) * (n * n * n) +
      (-27 * (c * c * c) + 54 * (c * c) - 33 * c + 6) * (n * n) +
      (216 * (c * c * c) - 297 * (c * c) + 116 * c - 11) * n + 6 := by
  let c2 := c * c
  let c3 := c2 * c
  let n2 := n * n
  let n3 := n2 * n
  have hM3' : 6 * M3 + 6 * T3 =
      (c * n) * (c * n - 9 * c + 2) * (c * n - 18 * c + 4) + 6 * (c * n) * (3 * c - 1) * (3 * c - 1) := by
    rw [hM3, hM2]
  have h6M2 : 6 * (n - 7) * M2 = 3 * (n - 7) * ((c * n) * (c * n - 9 * c + 2)) := by
    have : 6 * (n - 7) * M2 = 3 * (n - 7) * (2 * M2) := by
      rw [Int.mul_assoc 3 (n - 7) (2 * M2), int_mul_left_comm (n - 7) 2 M2, ← Int.mul_assoc 3 2,
          ← Int.mul_assoc (3 * 2) (n - 7) M2]; rfl
    rw [this, hM2]
  have hLHS :
      (-(n - 1) * (n - 2) * (n - 3) + 3 * (n - 4) * (n - 5) * (c * n) - 6 * (n - 7) * M2 + 6 * M3) + 6 * T3 =
      -(n - 1) * (n - 2) * (n - 3) + 3 * (n - 4) * (n - 5) * (c * n) -
        3 * (n - 7) * ((c * n) * (c * n - 9 * c + 2)) +
        ((c * n) * (c * n - 9 * c + 2) * (c * n - 18 * c + 4) + 6 * (c * n) * (3 * c - 1) * (3 * c - 1)) := by
    rw [← hM3', ← h6M2]; omega
  rw [hLHS]
  -- Normalize all 5 LHS terms and all 3 RHS terms strictly to `k * atom` where
  -- atoms are `c3*n3, c2*n3, c*n3, n3, c3*n2, c2*n2, c*n2, n2, c3*n, c2*n, c*n, n`!
  have t0 : -(n - 1) * (n - 2) * (n - 3) = -n3 + 6 * n2 - 11 * n + 6 := by
    have a1 : (n - 1) * (n - 2) = n2 - 3 * n + 2 := by
      dsimp only [n2]; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]; omega
    have a2 : (n2 - 3 * n + 2) * (n - 3) = n3 - 6 * n2 + 11 * n - 6 := by
      dsimp only [n3, n2]
      rw [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have p1 : n * n * 3 = 3 * (n * n) := Int.mul_comm _ _
      have p2 : 3 * n * n = 3 * (n * n) := Int.mul_assoc 3 n n
      have p3 : 3 * n * 3 = 9 * n := by rw [Int.mul_comm (3 * n) 3, ← Int.mul_assoc 3 3 n]; rfl
      rw [p1, p2, p3]; omega
    have a3 : -(n - 1) * (n - 2) * (n - 3) = -((n - 1) * (n - 2) * (n - 3)) := by
      rw [Int.neg_mul, Int.neg_mul]
    rw [a3, a1, a2]; omega
  have t1 : 3 * (n - 4) * (n - 5) * (c * n) = 3 * (c * n3) - 27 * (c * n2) + 60 * (c * n) := by
    have a1 : (n - 4) * (n - 5) = n2 - 9 * n + 20 := by
      dsimp only [n2]; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [Int.mul_assoc 3 (n - 4) (n - 5), a1, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have p1 : 3 * n2 * (c * n) = 3 * (c * n3) := by
      dsimp only [n3]; rw [Int.mul_assoc 3 n2 (c * n), int_mul_left_comm n2 c n]
    have p2 : 3 * (9 * n) * (c * n) = 27 * (c * n2) := by
      dsimp only [n2]
      rw [← Int.mul_assoc 3 9 n, Int.mul_assoc (3 * 9) n (c * n), int_mul_left_comm n c n]; rfl
    have p3 : 3 * 20 * (c * n) = 60 * (c * n) := rfl
    rw [p1, p2, p3]
  have hQuad : (c * n) * (c * n - 9 * c + 2) = c2 * n2 - 9 * (c2 * n) + 2 * (c * n) := by
    dsimp only [c2, n2]
    rw [Int.mul_add, Int.mul_sub]
    have p1 : (c * n) * (c * n) = (c * c) * (n * n) := by
      rw [Int.mul_assoc c n (c * n), int_mul_left_comm n c n, ← Int.mul_assoc c c (n * n)]
    have p2 : (c * n) * (9 * c) = 9 * ((c * c) * n) := by
      rw [Int.mul_comm (c * n) (9 * c), Int.mul_assoc 9 c (c * n), ← Int.mul_assoc c c n]
    have p3 : (c * n) * 2 = 2 * (c * n) := Int.mul_comm _ _
    rw [p1, p2, p3]
  have t2 : 3 * (n - 7) * ((c * n) * (c * n - 9 * c + 2)) =
            3 * (c2 * n3) - 48 * (c2 * n2) + 6 * (c * n2) + 189 * (c2 * n) - 42 * (c * n) := by
    rw [hQuad, Int.mul_sub, Int.sub_mul]
    have q1 : 3 * n * (c2 * n2 - 9 * (c2 * n) + 2 * (c * n)) =
              3 * (c2 * n3) - 27 * (c2 * n2) + 6 * (c * n2) := by
      rw [Int.mul_add, Int.mul_sub]
      have p1 : 3 * n * (c2 * n2) = 3 * (c2 * n3) := by
        dsimp only [n3]; rw [Int.mul_assoc 3 n (c2 * n2), int_mul_left_comm n c2 n2, Int.mul_comm n n2]
      have p2 : 3 * n * (9 * (c2 * n)) = 27 * (c2 * n2) := by
        dsimp only [n2]
        rw [Int.mul_assoc 3 n, int_mul_left_comm n 9 (c2 * n), ← Int.mul_assoc 3 9,
            int_mul_left_comm n c2 n]; rfl
      have p3 : 3 * n * (2 * (c * n)) = 6 * (c * n2) := by
        dsimp only [n2]
        rw [Int.mul_assoc 3 n, int_mul_left_comm n 2 (c * n), ← Int.mul_assoc 3 2,
            int_mul_left_comm n c n]; rfl
      rw [p1, p2, p3]
    have q2 : 3 * 7 * (c2 * n2 - 9 * (c2 * n) + 2 * (c * n)) =
              21 * (c2 * n2) - 189 * (c2 * n) + 42 * (c * n) := by
      rw [Int.mul_add, Int.mul_sub]
      have p1 : 3 * 7 * (c2 * n2) = 21 * (c2 * n2) := rfl
      have p2 : 3 * 7 * (9 * (c2 * n)) = 189 * (c2 * n) := by rw [← Int.mul_assoc (3 * 7) 9 (c2 * n)]; rfl
      have p3 : 3 * 7 * (2 * (c * n)) = 42 * (c * n) := by rw [← Int.mul_assoc (3 * 7) 2 (c * n)]; rfl
      rw [p1, p2, p3]
    rw [q1, q2]; omega
  have t3 : (c * n) * (c * n - 9 * c + 2) * (c * n - 18 * c + 4) =
            c3 * n3 - 27 * (c3 * n2) + 6 * (c2 * n2) + 162 * (c3 * n) - 72 * (c2 * n) + 8 * (c * n) := by
    rw [hQuad, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub,
        Int.mul_add, Int.mul_sub]
    have p1 : c2 * n2 * (c * n) = c3 * n3 := by
      dsimp only [c3, n3]
      rw [Int.mul_assoc c2 n2 (c * n), int_mul_left_comm n2 c n, ← Int.mul_assoc c2 c (n2 * n)]
    have p2 : c2 * n2 * (18 * c) = 18 * (c3 * n2) := by
      dsimp only [c3]
      rw [Int.mul_comm (c2 * n2) (18 * c), Int.mul_assoc 18 c (c2 * n2), ← Int.mul_assoc c c2 n2,
          Int.mul_comm c c2]
    have p3 : c2 * n2 * 4 = 4 * (c2 * n2) := Int.mul_comm _ _
    have p4 : 9 * (c2 * n) * (c * n) = 9 * (c3 * n2) := by
      dsimp only [c3, n2]
      rw [Int.mul_assoc 9 (c2 * n) (c * n), Int.mul_assoc c2 n (c * n), int_mul_left_comm n c n,
          ← Int.mul_assoc c2 c (n * n)]
    have p5 : 9 * (c2 * n) * (18 * c) = 162 * (c3 * n) := by
      dsimp only [c3]
      rw [Int.mul_assoc 9 (c2 * n) (18 * c), Int.mul_comm (c2 * n) (18 * c),
          Int.mul_assoc 18 c (c2 * n), ← Int.mul_assoc 9 18,
          ← Int.mul_assoc c c2 n, Int.mul_comm c c2]; rfl
    have p6 : 9 * (c2 * n) * 4 = 36 * (c2 * n) := by
      rw [Int.mul_comm (9 * (c2 * n)) 4, ← Int.mul_assoc 4 9 (c2 * n)]; rfl
    have p7 : 2 * (c * n) * (c * n) = 2 * (c2 * n2) := by
      dsimp only [c2, n2]
      rw [Int.mul_assoc 2 (c * n) (c * n), Int.mul_assoc c n (c * n), int_mul_left_comm n c n,
          ← Int.mul_assoc c c (n * n)]
    have p8 : 2 * (c * n) * (18 * c) = 36 * (c2 * n) := by
      dsimp only [c2]
      rw [Int.mul_assoc 2 (c * n) (18 * c), Int.mul_comm (c * n) (18 * c),
          Int.mul_assoc 18 c (c * n), ← Int.mul_assoc 2 18, ← Int.mul_assoc c c n]; rfl
    have p9 : 2 * (c * n) * 4 = 8 * (c * n) := by
      rw [Int.mul_comm (2 * (c * n)) 4, ← Int.mul_assoc 4 2 (c * n)]; rfl
    rw [p1, p2, p3, p4, p5, p6, p7, p8, p9]; omega
  have t4 : 6 * (c * n) * (3 * c - 1) * (3 * c - 1) =
            54 * (c3 * n) - 36 * (c2 * n) + 6 * (c * n) := by
    have a1 : (3 * c - 1) * (3 * c - 1) = 9 * c2 - 6 * c + 1 := by
      dsimp only [c2]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
      have p1 : 3 * c * (3 * c) = 9 * (c * c) := by
        rw [Int.mul_assoc 3 c (3 * c), int_mul_left_comm c 3 c, ← Int.mul_assoc 3 3 (c * c)]; rfl
      rw [p1]; omega
    rw [Int.mul_assoc (6 * (c * n)), a1, Int.mul_add, Int.mul_sub, Int.mul_one]
    have p1 : 6 * (c * n) * (9 * c2) = 54 * (c3 * n) := by
      dsimp only [c3]
      rw [Int.mul_assoc 6 (c * n) (9 * c2), Int.mul_comm (c * n) (9 * c2),
          Int.mul_assoc 9 c2 (c * n), ← Int.mul_assoc 6 9, ← Int.mul_assoc c2 c n]; rfl
    have p2 : 6 * (c * n) * (6 * c) = 36 * (c2 * n) := by
      dsimp only [c2]
      rw [Int.mul_assoc 6 (c * n) (6 * c), Int.mul_comm (c * n) (6 * c),
          Int.mul_assoc 6 c (c * n), ← Int.mul_assoc 6 6, ← Int.mul_assoc c c n]; rfl
    rw [p1, p2]
  have r1 : ((c - 1) * (c - 1) * (c - 1)) * n3 =
            c3 * n3 - 3 * (c2 * n3) + 3 * (c * n3) - n3 := by
    have hc3 : (c - 1) * (c - 1) * (c - 1) = c3 - 3 * c2 + 3 * c - 1 := by
      dsimp only [c3, c2]
      have a1 : (c - 1) * (c - 1) = c * c - 2 * c + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
      rw [a1, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
      have p1 : 2 * c * c = 2 * (c * c) := Int.mul_assoc 2 c c
      rw [p1]; omega
    rw [hc3, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.one_mul,
        Int.mul_assoc 3 c2 n3, Int.mul_assoc 3 c n3]
  have r2 : (-27 * c3 + 54 * c2 - 33 * c + 6) * n2 =
            -27 * (c3 * n2) + 54 * (c2 * n2) - 33 * (c * n2) + 6 * n2 := by
    rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.mul_assoc (-27) c3 n2,
        Int.mul_assoc 54 c2 n2, Int.mul_assoc 33 c n2]
  have r3 : (216 * c3 - 297 * c2 + 116 * c - 11) * n =
            216 * (c3 * n) - 297 * (c2 * n) + 116 * (c * n) - 11 * n := by
    rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.mul_assoc 216 c3 n,
        Int.mul_assoc 297 c2 n, Int.mul_assoc 116 c n]
  change -(n - 1) * (n - 2) * (n - 3) + 3 * (n - 4) * (n - 5) * (c * n) -
           3 * (n - 7) * ((c * n) * (c * n - 9 * c + 2)) +
           ((c * n) * (c * n - 9 * c + 2) * (c * n - 18 * c + 4) + 6 * (c * n) * (3 * c - 1) * (3 * c - 1)) =
         ((c - 1) * (c - 1) * (c - 1)) * n3 + (-27 * c3 + 54 * c2 - 33 * c + 6) * n2 +
           (216 * c3 - 297 * c2 + 116 * c - 11) * n + 6
  rw [t0, t1, t2, t3, t4, r1, r2, r3]
  omega

/-- **Headline Target Theorem 2 (`PROVED`, `trustLevel = 0`, zero `Classical.choice`):**
    Matching-complex star annihilation, order-2 Koszul syzygy cancellation, exact alternating
    binomial sum, exact degree-2 `R_2 = n * C(3c - 1, 2)` Euler identity, and exact degree-3
    loose-triangle Euler characteristic polynomial. -/
theorem theorem2_matching_complex_koszul_and_triangle_euler_law :
    (∀ (x : Nat → Bool) (M star : List Nat) (e0 : Nat),
      e0 ∈ M → e0 ∈ star → (star.filter (fun e => e == e0)).length = 1 →
      (∀ e, e ∈ star → e ≠ e0 → (x e0 && x e) = false) →
      (andEdgeList x M && vertexAxiomEval x star) = false) ∧
    (∀ (x : Nat → Bool) (starU starV : List Nat),
      xor (xor (vertexAxiomEval x starU) (vertexAxiomEval x starV))
          (xor (xorBoolList (starU.map (fun e => x e && vertexAxiomEval x starV)))
               (xorBoolList (starV.map (fun e => x e && vertexAxiomEval x starU)))) = false) ∧
    (∀ N r : Nat, altBinomSum (N + 1) r = altSign r * (choose N r : Int)) ∧
    (∀ n c M2 : Int,
      2 * M2 = (c * n) * (c * n - 9 * c + 2) →
      (n - 1) * (n - 2) - 2 * (n - 4) * (c * n) + 2 * M2 =
        2 + 2 * ((c - 1) * n) + ((c - 1) * n) * ((c - 1) * n - 1) -
          n * (3 * c - 1) * (3 * c - 2)) ∧
    (∀ n c M2 M3 T3 : Int,
      2 * M2 = (c * n) * (c * n - 9 * c + 2) →
      6 * M3 + 6 * T3 = 2 * M2 * (c * n - 18 * c + 4) + 6 * (c * n) * (3 * c - 1) * (3 * c - 1) →
      (-(n - 1) * (n - 2) * (n - 3) + 3 * (n - 4) * (n - 5) * (c * n) - 6 * (n - 7) * M2 + 6 * M3) + 6 * T3 =
        ((c - 1) * (c - 1) * (c - 1)) * (n * n * n) +
        (-27 * (c * c * c) + 54 * (c * c) - 33 * c + 6) * (n * n) +
        (216 * (c * c * c) - 297 * (c * c) + 116 * c - 11) * n + 6) :=
  ⟨matching_complex_star_annihilation, koszul_order2_syzygy_identity, altBinomSum_succ,
   degree2_euler_exact_r2, degree3_loose_triangle_euler_polynomial⟩

/-! ===========================================================================
    SECTION 4 (THEOREM 3): CANONICAL MULTILINEAR `BoolPoly`, ALL-RANK GENERAL
    NON-FACTORABLE ANNIHILATORS OF `Q_t` AND `1 + Q_t`, ALGEBRAIC IMMUNITY,
    ARF-1 EQUIVALENCE, AND COMPOSITE DISJOINT-PRODUCT ADDITIVITY
=========================================================================== -/

/-- Canonical multilinear Boolean polynomial over `F_2[x_0, ..., x_{s-1}]`:
    `split p0 p1` represents `p0(x_tail) ⊕ (x_head && p1(x_tail))`. -/
inductive BoolPoly : Nat → Type where
  | const : Bool → BoolPoly 0
  | split : {s : Nat} → BoolPoly s → BoolPoly s → BoolPoly (Nat.succ s)

def zeroPoly : (s : Nat) → BoolPoly s
  | 0 => .const false
  | Nat.succ s => .split (zeroPoly s) (zeroPoly s)

def onePoly : (s : Nat) → BoolPoly s
  | 0 => .const true
  | Nat.succ s => .split (onePoly s) (zeroPoly s)

def addPoly : {s : Nat} → BoolPoly s → BoolPoly s → BoolPoly s
  | _, .const a, .const b => .const (xor a b)
  | _, .split a0 a1, .split b0 b1 => .split (addPoly a0 b0) (addPoly a1 b1)

def mulPoly : {s : Nat} → BoolPoly s → BoolPoly s → BoolPoly s
  | _, .const a, .const b => .const (a && b)
  | _, .split a0 a1, .split b0 b1 =>
    .split (mulPoly a0 b0)
           (addPoly (mulPoly a0 b1) (addPoly (mulPoly a1 b0) (mulPoly a1 b1)))

def isZero : {s : Nat} → BoolPoly s → Bool
  | _, .const b => !b
  | _, .split p0 p1 => isZero p0 && isZero p1

def polyDeg : {s : Nat} → BoolPoly s → Nat
  | _, .const _ => 0
  | _, .split p0 p1 => if isZero p1 then polyDeg p0 else maxNat (polyDeg p0) (polyDeg p1 + 1)

def polyWt : {s : Nat} → BoolPoly s → Nat
  | _, .const false => 0
  | _, .const true => 1
  | _, .split p0 p1 => polyWt p0 + polyWt (addPoly p0 p1)

theorem isZero_zeroPoly : ∀ s : Nat, isZero (zeroPoly s) = true
  | 0 => rfl
  | s + 1 => by
    change (isZero (zeroPoly s) && isZero (zeroPoly s)) = true
    rw [isZero_zeroPoly s]; rfl

theorem isZero_eq_true_iff : ∀ {s : Nat} (p : BoolPoly s), isZero p = true ↔ p = zeroPoly s
  | 0, .const false => ⟨(fun _ => rfl), (fun _ => rfl)⟩
  | 0, .const true => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | s + 1, .split p0 p1 => by
    constructor
    · intro h
      simp only [isZero, Bool.and_eq_true] at h
      rw [(isZero_eq_true_iff p0).mp h.1, (isZero_eq_true_iff p1).mp h.2]; rfl
    · intro h
      rw [h]; exact isZero_zeroPoly (s + 1)

theorem polyDeg_zeroPoly : ∀ s : Nat, polyDeg (zeroPoly s) = 0
  | 0 => rfl
  | s + 1 => by simp only [zeroPoly, polyDeg, isZero_zeroPoly s, ↓reduceIte, polyDeg_zeroPoly s]

theorem polyDeg_onePoly : ∀ s : Nat, polyDeg (onePoly s) = 0
  | 0 => rfl
  | s + 1 => by simp only [onePoly, polyDeg, isZero_zeroPoly s, ↓reduceIte, polyDeg_onePoly s]

theorem addPoly_zero_left : ∀ {s : Nat} (p : BoolPoly s), addPoly (zeroPoly s) p = p
  | _, .const b => by cases b <;> rfl
  | _, .split p0 p1 => by
    change BoolPoly.split (addPoly (zeroPoly _) p0) (addPoly (zeroPoly _) p1) = BoolPoly.split p0 p1
    rw [addPoly_zero_left p0, addPoly_zero_left p1]

theorem addPoly_zero_right : ∀ {s : Nat} (p : BoolPoly s), addPoly p (zeroPoly s) = p
  | _, .const b => by cases b <;> rfl
  | _, .split p0 p1 => by
    change BoolPoly.split (addPoly p0 (zeroPoly _)) (addPoly p1 (zeroPoly _)) = BoolPoly.split p0 p1
    rw [addPoly_zero_right p0, addPoly_zero_right p1]

theorem addPoly_comm : ∀ {s : Nat} (p q : BoolPoly s), addPoly p q = addPoly q p
  | _, .const a, .const b => by cases a <;> cases b <;> rfl
  | _, .split a0 a1, .split b0 b1 => by
    change BoolPoly.split (addPoly a0 b0) (addPoly a1 b1) = BoolPoly.split (addPoly b0 a0) (addPoly b1 a1)
    rw [addPoly_comm a0 b0, addPoly_comm a1 b1]

theorem addPoly_assoc : ∀ {s : Nat} (p q r : BoolPoly s),
    addPoly (addPoly p q) r = addPoly p (addPoly q r)
  | _, .const a, .const b, .const c => by cases a <;> cases b <;> cases c <;> rfl
  | _, .split a0 a1, .split b0 b1, .split c0 c1 => by
    change BoolPoly.split (addPoly (addPoly a0 b0) c0) (addPoly (addPoly a1 b1) c1) =
           BoolPoly.split (addPoly a0 (addPoly b0 c0)) (addPoly a1 (addPoly b1 c1))
    rw [addPoly_assoc a0 b0 c0, addPoly_assoc a1 b1 c1]

theorem addPoly_self : ∀ {s : Nat} (p : BoolPoly s), addPoly p p = zeroPoly s
  | _, .const a => by cases a <;> rfl
  | _, .split p0 p1 => by
    change BoolPoly.split (addPoly p0 p0) (addPoly p1 p1) = BoolPoly.split (zeroPoly _) (zeroPoly _)
    rw [addPoly_self p0, addPoly_self p1]

theorem mulPoly_zero_left : ∀ {s : Nat} (p : BoolPoly s), mulPoly (zeroPoly s) p = zeroPoly s
  | 0, .const b => by cases b <;> rfl
  | _ + 1, .split p0 p1 => by
    simp only [zeroPoly, mulPoly, mulPoly_zero_left p0, mulPoly_zero_left p1, addPoly_zero_left]

theorem mulPoly_zero_right : ∀ {s : Nat} (p : BoolPoly s), mulPoly p (zeroPoly s) = zeroPoly s
  | 0, .const b => by cases b <;> rfl
  | _ + 1, .split p0 p1 => by
    simp only [zeroPoly, mulPoly, mulPoly_zero_right p0, mulPoly_zero_right p1, addPoly_zero_left]

theorem mulPoly_one_left : ∀ {s : Nat} (p : BoolPoly s), mulPoly (onePoly s) p = p
  | 0, .const b => by cases b <;> rfl
  | _ + 1, .split p0 p1 => by
    simp only [onePoly, mulPoly, mulPoly_one_left p0, mulPoly_one_left p1,
               mulPoly_zero_left, addPoly_zero_right]

theorem mulPoly_one_right : ∀ {s : Nat} (p : BoolPoly s), mulPoly p (onePoly s) = p
  | 0, .const b => by cases b <;> rfl
  | _ + 1, .split p0 p1 => by
    simp only [onePoly, mulPoly, mulPoly_one_right p0, mulPoly_one_right p1,
               mulPoly_zero_right, addPoly_zero_left, addPoly_zero_right]

theorem addPoly_rearrange6 {s : Nat} (u1 u2 v1 v2 w1 w2 : BoolPoly s) :
    addPoly (addPoly u1 u2) (addPoly (addPoly v1 v2) (addPoly w1 w2)) =
    addPoly (addPoly u1 (addPoly v1 w1)) (addPoly u2 (addPoly v2 w2)) := by
  have hswap4 : ∀ a b c d : BoolPoly s,
      addPoly (addPoly a b) (addPoly c d) = addPoly (addPoly a c) (addPoly b d) := by
    intro a b c d
    rw [addPoly_assoc a b (addPoly c d), ← addPoly_assoc b c d, addPoly_comm b c,
        addPoly_assoc c b d, ← addPoly_assoc a c (addPoly b d)]
  rw [hswap4 v1 v2 w1 w2, hswap4 u1 u2 (addPoly v1 w1) (addPoly v2 w2)]

theorem mulPoly_add_left : ∀ {s : Nat} (a b c : BoolPoly s),
    mulPoly (addPoly a b) c = addPoly (mulPoly a c) (mulPoly b c)
  | 0, .const a, .const b, .const c => by cases a <;> cases b <;> cases c <;> rfl
  | _ + 1, .split a0 a1, .split b0 b1, .split c0 c1 => by
    simp only [addPoly, mulPoly, mulPoly_add_left]
    congr 1
    exact addPoly_rearrange6 _ _ _ _ _ _

theorem mulPoly_add_right : ∀ {s : Nat} (a b c : BoolPoly s),
    mulPoly a (addPoly b c) = addPoly (mulPoly a b) (mulPoly a c)
  | 0, .const a, .const b, .const c => by cases a <;> cases b <;> cases c <;> rfl
  | _ + 1, .split a0 a1, .split b0 b1, .split c0 c1 => by
    simp only [addPoly, mulPoly, mulPoly_add_right]
    congr 1
    exact addPoly_rearrange6 _ _ _ _ _ _

theorem mulPoly_self : ∀ {s : Nat} (p : BoolPoly s), mulPoly p p = p
  | 0, .const a => by cases a <;> rfl
  | _ + 1, .split p0 p1 => by
    simp only [mulPoly, mulPoly_self p0, mulPoly_self p1]
    congr 1
    -- `p0*p1 + (p1*p0 + p1) = p1`: establish `mulPoly_comm` inline
    have hcomm : ∀ {k : Nat} (u v : BoolPoly k), mulPoly u v = mulPoly v u := by
      intro k u v
      induction k with
      | zero => cases u with | const a => cases v with | const b => cases a <;> cases b <;> rfl
      | succ m ih =>
        cases u with | split u0 u1 =>
        cases v with | split v0 v1 =>
        simp only [mulPoly, ih u0 v0, ih u0 v1, ih u1 v0, ih u1 v1]
        congr 1
        rw [← addPoly_assoc, addPoly_comm (mulPoly v1 u0) (mulPoly v0 u1), addPoly_assoc]
    rw [hcomm p1 p0, ← addPoly_assoc, addPoly_self, addPoly_zero_left]

theorem polyDeg_add_le : ∀ {s : Nat} (p q : BoolPoly s),
    polyDeg (addPoly p q) ≤ maxNat (polyDeg p) (polyDeg q)
  | 0, .const _, .const _ => Nat.le_refl 0
  | s + 1, .split a0 a1, .split b0 b1 => by
    simp only [addPoly, polyDeg]
    have h0 := polyDeg_add_le a0 b0
    have h1 := polyDeg_add_le a1 b1
    cases ha1 : isZero a1 <;> cases hb1 : isZero b1
    · -- both a1, b1 nonzero
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hab : isZero (addPoly a1 b1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply maxNat_le
        · exact Nat.le_trans h0 (maxNat_le (Nat.le_trans (le_maxNat_left _ _) (le_maxNat_left _ _))
                                           (Nat.le_trans (le_maxNat_left _ _) (le_maxNat_right _ _)))
        · have h1' : polyDeg (addPoly a1 b1) + 1 ≤ maxNat (polyDeg a1 + 1) (polyDeg b1 + 1) := by
            exact Nat.succ_le_succ h1
          exact Nat.le_trans h1' (maxNat_le (Nat.le_trans (le_maxNat_right _ _) (le_maxNat_left _ _))
                                            (Nat.le_trans (le_maxNat_right _ _) (le_maxNat_right _ _)))
      · simp only [↓reduceIte]
        exact Nat.le_trans h0 (maxNat_le (Nat.le_trans (le_maxNat_left _ _) (le_maxNat_left _ _))
                                         (Nat.le_trans (le_maxNat_left _ _) (le_maxNat_right _ _)))
    · -- a1 nonzero, b1 zero
      have hb1z : b1 = zeroPoly s := (isZero_eq_true_iff b1).mp hb1
      subst hb1z
      rw [addPoly_zero_right a1, ha1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply maxNat_le
      · exact Nat.le_trans h0 (maxNat_le (Nat.le_trans (le_maxNat_left _ _) (le_maxNat_left _ _))
                                         (le_maxNat_right _ _))
      · exact Nat.le_trans (le_maxNat_right _ _) (le_maxNat_left _ _)
    · -- a1 zero, b1 nonzero
      have ha1z : a1 = zeroPoly s := (isZero_eq_true_iff a1).mp ha1
      subst ha1z
      rw [addPoly_zero_left b1, hb1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply maxNat_le
      · exact Nat.le_trans h0 (maxNat_le (le_maxNat_left _ _)
                                         (Nat.le_trans (le_maxNat_left _ _) (le_maxNat_right _ _)))
      · exact Nat.le_trans (le_maxNat_right _ _) (le_maxNat_right _ _)
    · -- both a1, b1 zero
      have ha1z : a1 = zeroPoly s := (isZero_eq_true_iff a1).mp ha1
      have hb1z : b1 = zeroPoly s := (isZero_eq_true_iff b1).mp hb1
      subst ha1z; subst hb1z
      rw [addPoly_zero_left, isZero_zeroPoly s]
      simp only [↓reduceIte]
      exact h0

theorem polyDeg_mul_le : ∀ {s : Nat} (p q : BoolPoly s),
    polyDeg (mulPoly p q) ≤ polyDeg p + polyDeg q
  | 0, .const _, .const _ => Nat.le_refl 0
  | s + 1, .split a0 a1, .split b0 b1 => by
    have h00 := polyDeg_mul_le a0 b0
    have h01 := polyDeg_mul_le a0 b1
    have h10 := polyDeg_mul_le a1 b0
    have h11 := polyDeg_mul_le a1 b1
    have hmaxL := fun x y => le_maxNat_left x y
    have hmaxR := fun x y => le_maxNat_right x y
    cases ha1 : isZero a1 <;> cases hb1 : isZero b1
    · -- both nonzero
      have hdA0 : polyDeg a0 ≤ polyDeg (.split a0 a1) := by
        simp only [polyDeg, ha1, Bool.false_eq_true, ↓reduceIte]; exact hmaxL _ _
      have hdA1 : polyDeg a1 + 1 ≤ polyDeg (.split a0 a1) := by
        simp only [polyDeg, ha1, Bool.false_eq_true, ↓reduceIte]; exact hmaxR _ _
      have hdB0 : polyDeg b0 ≤ polyDeg (.split b0 b1) := by
        simp only [polyDeg, hb1, Bool.false_eq_true, ↓reduceIte]; exact hmaxL _ _
      have hdB1 : polyDeg b1 + 1 ≤ polyDeg (.split b0 b1) := by
        simp only [polyDeg, hb1, Bool.false_eq_true, ↓reduceIte]; exact hmaxR _ _
      change (if isZero (addPoly (mulPoly a0 b1) (addPoly (mulPoly a1 b0) (mulPoly a1 b1)))
              then polyDeg (mulPoly a0 b0)
              else maxNat (polyDeg (mulPoly a0 b0))
                          (polyDeg (addPoly (mulPoly a0 b1) (addPoly (mulPoly a1 b0) (mulPoly a1 b1))) + 1)) ≤
             polyDeg (.split a0 a1) + polyDeg (.split b0 b1)
      cases htop : isZero (addPoly (mulPoly a0 b1) (addPoly (mulPoly a1 b0) (mulPoly a1 b1)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply maxNat_le
        · omega
        · have hsum1 := polyDeg_add_le (mulPoly a0 b1) (addPoly (mulPoly a1 b0) (mulPoly a1 b1))
          have hsum2 := polyDeg_add_le (mulPoly a1 b0) (mulPoly a1 b1)
          have hb2 : polyDeg (addPoly (mulPoly a1 b0) (mulPoly a1 b1)) ≤
                     maxNat (polyDeg a1 + polyDeg b0) (polyDeg a1 + polyDeg b1) :=
            Nat.le_trans hsum2 (maxNat_le (Nat.le_trans h10 (le_maxNat_left _ _))
                                          (Nat.le_trans h11 (le_maxNat_right _ _)))
          have hb1' : polyDeg (addPoly (mulPoly a0 b1) (addPoly (mulPoly a1 b0) (mulPoly a1 b1))) ≤
                      polyDeg (.split a0 a1) + polyDeg (.split b0 b1) - 1 := by
            apply Nat.le_trans hsum1
            apply maxNat_le
            · omega
            · exact Nat.le_trans hb2 (maxNat_le (by omega) (by omega))
          omega
      · simp only [↓reduceIte]; omega
    · -- a1 nonzero, b1 zero
      have hb1z : b1 = zeroPoly s := (isZero_eq_true_iff b1).mp hb1
      subst hb1z
      simp only [mulPoly, mulPoly_zero_right, addPoly_zero_left, addPoly_zero_right, polyDeg, ha1,
                 isZero_zeroPoly s, Bool.false_eq_true, ↓reduceIte]
      cases h10z : isZero (mulPoly a1 b0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply maxNat_le
        · exact Nat.le_trans h00 (Nat.add_le_add_right (hmaxL _ _) _)
        · have : polyDeg (mulPoly a1 b0) + 1 ≤ (polyDeg a1 + 1) + polyDeg b0 := by omega
          exact Nat.le_trans this (Nat.add_le_add_right (hmaxR _ _) _)
      · simp only [↓reduceIte]
        exact Nat.le_trans h00 (Nat.add_le_add_right (hmaxL _ _) _)
    · -- a1 zero, b1 nonzero
      have ha1z : a1 = zeroPoly s := (isZero_eq_true_iff a1).mp ha1
      subst ha1z
      simp only [mulPoly, mulPoly_zero_left, addPoly_zero_right, polyDeg, hb1,
                 isZero_zeroPoly s, Bool.false_eq_true, ↓reduceIte]
      cases h01z : isZero (mulPoly a0 b1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply maxNat_le
        · exact Nat.le_trans h00 (Nat.add_le_add_left (hmaxL _ _) _)
        · have : polyDeg (mulPoly a0 b1) + 1 ≤ polyDeg a0 + (polyDeg b1 + 1) := by omega
          exact Nat.le_trans this (Nat.add_le_add_left (hmaxR _ _) _)
      · simp only [↓reduceIte]
        exact Nat.le_trans h00 (Nat.add_le_add_left (hmaxL _ _) _)
    · -- both zero
      have ha1z : a1 = zeroPoly s := (isZero_eq_true_iff a1).mp ha1
      have hb1z : b1 = zeroPoly s := (isZero_eq_true_iff b1).mp hb1
      subst ha1z; subst hb1z
      simp only [mulPoly, mulPoly_zero_left, mulPoly_zero_right, addPoly_zero_left, polyDeg,
                 isZero_zeroPoly s, ↓reduceIte]
      exact h00

/-- Definitionally paired dimension `twoT t = 2 * t` (reducible so `twoT (t + 1) = twoT t + 1 + 1`). -/
@[reducible] def twoT : Nat → Nat
  | 0 => 0
  | t + 1 => twoT t + 1 + 1

/-- Arf-0 symplectic quadratic form `Q_t = XOR_{i<t} (y_i && z_i)` on `BoolPoly (twoT t)`. -/
def sympPoly : (t : Nat) → BoolPoly (twoT t)
  | 0 => .const false
  | t + 1 => .split (.split (sympPoly t) (zeroPoly (twoT t)))
                    (.split (zeroPoly (twoT t)) (onePoly (twoT t)))

/-- Arf-1 shifted symplectic form `1 + Q_t` on `BoolPoly (twoT t)`. -/
def oddSympPoly (t : Nat) : BoolPoly (twoT t) :=
  addPoly (onePoly (twoT t)) (sympPoly t)

/-- Standard Dickson Arf-1 quadratic form `y_0 + z_0 + y_0 z_0 + Q_{t-1}` for rank `t + 1`. -/
def arf1Poly (t : Nat) : BoolPoly (twoT (t + 1)) :=
  .split (.split (sympPoly t) (onePoly (twoT t)))
         (.split (onePoly (twoT t)) (onePoly (twoT t)))

/-- Affine involution `(y_0, z_0) -> (1 + y_0, 1 + z_0)` on the leading pair of variables. -/
def flipLeadPair {s : Nat} : BoolPoly (s + 1 + 1) → BoolPoly (s + 1 + 1)
  | .split (.split g0 g2) (.split g1 g3) =>
    .split (.split (addPoly g0 (addPoly g1 (addPoly g2 g3))) (addPoly g2 g3))
           (.split (addPoly g1 g3) g3)

theorem oddSympPoly_succ (t : Nat) :
    oddSympPoly (t + 1) =
      .split (.split (oddSympPoly t) (zeroPoly (twoT t)))
             (.split (zeroPoly (twoT t)) (onePoly (twoT t))) := by
  change addPoly (.split (.split (onePoly (twoT t)) (zeroPoly (twoT t)))
                         (.split (zeroPoly (twoT t)) (zeroPoly (twoT t))))
                 (.split (.split (sympPoly t) (zeroPoly (twoT t)))
                         (.split (zeroPoly (twoT t)) (onePoly (twoT t)))) = _
  simp only [addPoly, addPoly_zero_left]
  rfl

theorem arf1_affine_equiv_oddSymp (t : Nat) :
    flipLeadPair (arf1Poly t) = oddSympPoly (t + 1) := by
  rw [oddSympPoly_succ]
  change BoolPoly.split
           (BoolPoly.split
             (addPoly (sympPoly t) (addPoly (onePoly (twoT t)) (addPoly (onePoly (twoT t)) (onePoly (twoT t)))))
             (addPoly (onePoly (twoT t)) (onePoly (twoT t))))
           (BoolPoly.split
             (addPoly (onePoly (twoT t)) (onePoly (twoT t)))
             (onePoly (twoT t))) = _
  rw [addPoly_self, addPoly_zero_right, addPoly_comm (sympPoly t) (onePoly (twoT t))]
  rfl

theorem sympPoly_deg_le : ∀ t : Nat, polyDeg (sympPoly t) ≤ 2
  | 0 => Nat.le_trans (Nat.le_refl 0) (by omega)
  | t + 1 => by
    have ih := sympPoly_deg_le t
    have honeNZ : isZero (onePoly (twoT t)) = false := by
      clear ih
      induction t with
      | zero => rfl
      | succ k ihk =>
        change (isZero (onePoly (twoT k + 1)) && isZero (zeroPoly (twoT k + 1))) = false
        have h1 : isZero (onePoly (twoT k + 1)) = false := by
          change (isZero (onePoly (twoT k)) && isZero (zeroPoly (twoT k))) = false
          rw [ihk]; rfl
        rw [h1]; rfl
    simp only [sympPoly, polyDeg, isZero, isZero_zeroPoly, honeNZ, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte, polyDeg_zeroPoly, polyDeg_onePoly]
    apply maxNat_le ih
    change maxNat 0 1 + 1 ≤ 2
    exact Nat.le_refl 2

theorem oddSympPoly_deg_le (t : Nat) : polyDeg (oddSympPoly t) ≤ 2 := by
  have h1 := polyDeg_add_le (onePoly (twoT t)) (sympPoly t)
  rw [polyDeg_onePoly] at h1
  exact Nat.le_trans h1 (maxNat_le (Nat.zero_le 2) (sympPoly_deg_le t))

theorem sympPoly_nonzero (t : Nat) : isZero (sympPoly (t + 1)) = false := by
  have honeNZ : ∀ s : Nat, isZero (onePoly s) = false := by
    intro s; induction s with | zero => rfl | succ k ih => simp [onePoly, isZero, ih]
  simp only [sympPoly, isZero, honeNZ, Bool.and_false]

theorem sympPoly_deg_eq_two (t : Nat) : polyDeg (sympPoly (t + 1)) = 2 := by
  have hle := sympPoly_deg_le (t + 1)
  have honeNZ : ∀ s : Nat, isZero (onePoly s) = false := by
    intro s; induction s with | zero => rfl | succ k ih => simp [onePoly, isZero, ih]
  have hge : 2 ≤ polyDeg (sympPoly (t + 1)) := by
    simp only [sympPoly, polyDeg, isZero, isZero_zeroPoly, honeNZ, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte, polyDeg_zeroPoly, polyDeg_onePoly]
    exact le_maxNat_right _ _
  omega

theorem symp_mul_odd_eq_zero (t : Nat) :
    mulPoly (sympPoly t) (oddSympPoly t) = zeroPoly (twoT t) := by
  unfold oddSympPoly
  rw [mulPoly_add_right, mulPoly_one_right, mulPoly_self, addPoly_self]

theorem mulPoly_comm : ∀ {k : Nat} (u v : BoolPoly k), mulPoly u v = mulPoly v u
  | 0, .const a, .const b => by cases a <;> cases b <;> rfl
  | _ + 1, .split u0 u1, .split v0 v1 => by
    simp only [mulPoly, mulPoly_comm u0 v0, mulPoly_comm u0 v1, mulPoly_comm u1 v0, mulPoly_comm u1 v1]
    congr 1
    rw [← addPoly_assoc, addPoly_comm (mulPoly v1 u0) (mulPoly v0 u1), addPoly_assoc]

theorem mulPoly_assoc : ∀ {k : Nat} (a b c : BoolPoly k),
    mulPoly (mulPoly a b) c = mulPoly a (mulPoly b c)
  | 0, .const x, .const y, .const z => by cases x <;> cases y <;> cases z <;> rfl
  | m + 1, .split a0 a1, .split b0 b1, .split c0 c1 => by
    simp only [mulPoly, mulPoly_add_left, mulPoly_add_right, mulPoly_assoc]
    congr 1
    let t001 := mulPoly a0 (mulPoly b0 c1)
    let t010 := mulPoly a0 (mulPoly b1 c0)
    let t011 := mulPoly a0 (mulPoly b1 c1)
    let t100 := mulPoly a1 (mulPoly b0 c0)
    let t101 := mulPoly a1 (mulPoly b0 c1)
    let t110 := mulPoly a1 (mulPoly b1 c0)
    let t111 := mulPoly a1 (mulPoly b1 c1)
    change addPoly t001
             (addPoly (addPoly t010 (addPoly t100 t110))
                      (addPoly t011 (addPoly t101 t111))) =
           addPoly (addPoly t001 (addPoly t010 t011))
             (addPoly t100 (addPoly t101 (addPoly t110 t111)))
    have hswap4 : ∀ p q r u : BoolPoly m,
        addPoly (addPoly p q) (addPoly r u) = addPoly (addPoly p r) (addPoly q u) := by
      intro p q r u
      rw [addPoly_assoc p q (addPoly r u), ← addPoly_assoc q r u, addPoly_comm q r,
          addPoly_assoc r q u, ← addPoly_assoc p r (addPoly q u)]
    rw [hswap4 t010 (addPoly t100 t110) t011 (addPoly t101 t111),
        ← addPoly_assoc t001 (addPoly t010 t011),
        addPoly_assoc t100 t110 (addPoly t101 t111),
        ← addPoly_assoc t110 t101 t111, addPoly_comm t110 t101, addPoly_assoc t101 t110 t111]

theorem addPoly_cancel3 {s : Nat} (a b c : BoolPoly s) :
    addPoly (addPoly (addPoly a b) c) (addPoly b (addPoly a c)) = zeroPoly s := by
  have h1 : addPoly b (addPoly a c) = addPoly (addPoly a b) c := by
    rw [← addPoly_assoc b a c, addPoly_comm b a]
  rw [h1, addPoly_self]

theorem addPoly_cancel_h {s : Nat} (h1 h2 g3 : BoolPoly s) :
    g3 = addPoly (addPoly (addPoly (addPoly h1 h2) g3) h2) h1 := by
  rw [addPoly_assoc (addPoly h1 h2) g3 h2,
      addPoly_comm (addPoly h1 h2) (addPoly g3 h2),
      addPoly_assoc g3 h2 (addPoly h1 h2),
      addPoly_comm h1 h2, ← addPoly_assoc h2 h2 h1, addPoly_self, addPoly_zero_left,
      addPoly_assoc g3 h1 h1, addPoly_self, addPoly_zero_right]

/-- **Exact Splitting Theorem for `g * (1 + Q_{t+1}) = 0` (`PROVED`, `∀ t, g`):** -/
theorem oddSymp_ann_split (t : Nat) (g0 g1 g2 g3 : BoolPoly (twoT t)) :
    mulPoly (.split (.split g0 g2) (.split g1 g3)) (oddSympPoly (t + 1)) = zeroPoly (twoT (t + 1)) ↔
      g0 = addPoly (addPoly g1 g2) (mulPoly g3 (sympPoly t)) ∧
      mulPoly g1 (oddSympPoly t) = zeroPoly (twoT t) ∧
      mulPoly g2 (oddSympPoly t) = zeroPoly (twoT t) := by
  rw [oddSympPoly_succ t]
  have hmul :
      mulPoly (.split (.split g0 g2) (.split g1 g3))
              (.split (.split (oddSympPoly t) (zeroPoly (twoT t)))
                      (.split (zeroPoly (twoT t)) (onePoly (twoT t)))) =
      .split
        (.split (mulPoly g0 (oddSympPoly t)) (mulPoly g2 (oddSympPoly t)))
        (.split (mulPoly g1 (oddSympPoly t))
                (addPoly g0 (addPoly g2 (addPoly g1 (addPoly g3 (mulPoly g3 (oddSympPoly t))))))) := by
    simp only [mulPoly, mulPoly_zero_right, mulPoly_one_right,
               addPoly_zero_left, addPoly_zero_right, addPoly]
    congr 1; congr 1
    rw [addPoly_assoc g0 g2, addPoly_comm (mulPoly g3 (oddSympPoly t)) (addPoly g1 g3),
        addPoly_assoc g1 g3]
  rw [hmul]
  have hzero : zeroPoly (twoT (t + 1)) =
      .split (.split (zeroPoly (twoT t)) (zeroPoly (twoT t)))
             (.split (zeroPoly (twoT t)) (zeroPoly (twoT t))) := rfl
  rw [hzero]
  have hQ3 : addPoly g3 (mulPoly g3 (oddSympPoly t)) = mulPoly g3 (sympPoly t) := by
    unfold oddSympPoly
    rw [mulPoly_add_right, mulPoly_one_right, ← addPoly_assoc, addPoly_self, addPoly_zero_left]
  rw [hQ3]
  constructor
  · intro h
    injection h with _ hL hR
    injection hL with _ h0 h2
    injection hR with _ h1 h3
    refine ⟨?_, h1, h2⟩
    have hsum : addPoly g0 (addPoly (addPoly g1 g2) (mulPoly g3 (sympPoly t))) = zeroPoly (twoT t) := by
      rw [← h3]
      congr 1
      rw [addPoly_comm g1 g2, addPoly_assoc g2 g1]
    have hadd := congrArg (fun z => addPoly z (addPoly (addPoly g1 g2) (mulPoly g3 (sympPoly t)))) hsum
    rw [addPoly_assoc, addPoly_self, addPoly_zero_right, addPoly_zero_left] at hadd
    exact hadd
  · rintro ⟨hg0, h1, h2⟩
    have h0 : mulPoly g0 (oddSympPoly t) = zeroPoly (twoT t) := by
      rw [hg0, mulPoly_add_left, mulPoly_add_left, h1, h2, addPoly_zero_left, addPoly_zero_left,
          mulPoly_assoc, symp_mul_odd_eq_zero t, mulPoly_zero_right]
    have h3 : addPoly g0 (addPoly g2 (addPoly g1 (mulPoly g3 (sympPoly t)))) = zeroPoly (twoT t) := by
      rw [hg0]; exact addPoly_cancel3 g1 g2 (mulPoly g3 (sympPoly t))
    rw [h0, h1, h2, h3]

/-- **Exact Splitting Theorem for `g * Q_{t+1} = 0` (`PROVED`, `∀ t, g`):** -/
theorem symp_ann_split (t : Nat) (g0 g1 g2 g3 : BoolPoly (twoT t)) :
    mulPoly (.split (.split g0 g2) (.split g1 g3)) (sympPoly (t + 1)) = zeroPoly (twoT (t + 1)) ↔
      g0 = addPoly (addPoly g1 g2) (mulPoly g3 (oddSympPoly t)) ∧
      mulPoly g1 (sympPoly t) = zeroPoly (twoT t) ∧
      mulPoly g2 (sympPoly t) = zeroPoly (twoT t) := by
  have hmul :
      mulPoly (.split (.split g0 g2) (.split g1 g3)) (sympPoly (t + 1)) =
      .split
        (.split (mulPoly g0 (sympPoly t)) (mulPoly g2 (sympPoly t)))
        (.split (mulPoly g1 (sympPoly t))
                (addPoly g0 (addPoly g2 (addPoly g1 (addPoly g3 (mulPoly g3 (sympPoly t))))))) := by
    simp only [sympPoly, mulPoly, mulPoly_zero_right, mulPoly_one_right,
               addPoly_zero_left, addPoly_zero_right, addPoly]
    congr 1; congr 1
    rw [addPoly_assoc g0 g2, addPoly_comm (mulPoly g3 (sympPoly t)) (addPoly g1 g3),
        addPoly_assoc g1 g3]
  rw [hmul]
  have hzero : zeroPoly (twoT (t + 1)) =
      .split (.split (zeroPoly (twoT t)) (zeroPoly (twoT t)))
             (.split (zeroPoly (twoT t)) (zeroPoly (twoT t))) := rfl
  rw [hzero]
  have hQ3 : addPoly g3 (mulPoly g3 (sympPoly t)) = mulPoly g3 (oddSympPoly t) := by
    unfold oddSympPoly
    rw [mulPoly_add_right, mulPoly_one_right]
  rw [hQ3]
  constructor
  · intro h
    injection h with _ hL hR
    injection hL with _ h0 h2
    injection hR with _ h1 h3
    refine ⟨?_, h1, h2⟩
    have hsum : addPoly g0 (addPoly (addPoly g1 g2) (mulPoly g3 (oddSympPoly t))) = zeroPoly (twoT t) := by
      rw [← h3]; congr 1; rw [addPoly_comm g1 g2, addPoly_assoc g2 g1]
    have hadd := congrArg (fun z => addPoly z (addPoly (addPoly g1 g2) (mulPoly g3 (oddSympPoly t)))) hsum
    rw [addPoly_assoc, addPoly_self, addPoly_zero_right, addPoly_zero_left] at hadd
    exact hadd
  · rintro ⟨hg0, h1, h2⟩
    have h0 : mulPoly g0 (sympPoly t) = zeroPoly (twoT t) := by
      rw [hg0, mulPoly_add_left, mulPoly_add_left, h1, h2, addPoly_zero_left, addPoly_zero_left,
          mulPoly_assoc, mulPoly_comm (oddSympPoly t) (sympPoly t),
          symp_mul_odd_eq_zero t, mulPoly_zero_right]
    have h3 : addPoly g0 (addPoly g2 (addPoly g1 (mulPoly g3 (oddSympPoly t)))) = zeroPoly (twoT t) := by
      rw [hg0]; exact addPoly_cancel3 g1 g2 (mulPoly g3 (oddSympPoly t))
    rw [h0, h1, h2, h3]

theorem polyDeg_split_left {s : Nat} (a b : BoolPoly s) :
    polyDeg a ≤ polyDeg (.split a b) := by
  simp only [polyDeg]
  cases h : isZero b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact le_maxNat_left _ _
  · simp only [↓reduceIte]
    exact Nat.le_refl _

theorem polyDeg_split_right {s : Nat} (a b : BoolPoly s) :
    b = zeroPoly s ∨ polyDeg b + 1 ≤ polyDeg (.split a b) := by
  simp only [polyDeg]
  cases h : isZero b
  · right
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact le_maxNat_right _ _
  · left
    exact (isZero_eq_true_iff b).mp h

theorem split_deg_components {s d : Nat} (g0 g1 g2 g3 : BoolPoly s)
    (hdeg : polyDeg (.split (.split g0 g2) (.split g1 g3)) ≤ d) :
    polyDeg g0 ≤ d ∧
    (g1 = zeroPoly s ∨ polyDeg g1 + 1 ≤ d) ∧
    (g2 = zeroPoly s ∨ polyDeg g2 + 1 ≤ d) ∧
    (g3 = zeroPoly s ∨ polyDeg g3 + 2 ≤ d) := by
  have hleft : polyDeg (.split g0 g2) ≤ d :=
    Nat.le_trans (polyDeg_split_left _ _) hdeg
  have hg0 : polyDeg g0 ≤ d :=
    Nat.le_trans (polyDeg_split_left g0 g2) hleft
  have hg2 : g2 = zeroPoly s ∨ polyDeg g2 + 1 ≤ d := by
    rcases polyDeg_split_right g0 g2 with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (Nat.le_trans hle hleft)
  have hright : (.split g1 g3 : BoolPoly (s + 1)) = zeroPoly (s + 1) ∨
      polyDeg (.split g1 g3) + 1 ≤ d := by
    rcases polyDeg_split_right (.split g0 g2) (.split g1 g3) with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (Nat.le_trans hle hdeg)
  rcases hright with hzero | hrle
  · have hz1 : g1 = zeroPoly s := by cases hzero; rfl
    have hz3 : g3 = zeroPoly s := by cases hzero; rfl
    exact ⟨hg0, Or.inl hz1, hg2, Or.inl hz3⟩
  · have hg1 : g1 = zeroPoly s ∨ polyDeg g1 + 1 ≤ d :=
      Or.inr (Nat.le_trans (Nat.succ_le_succ (polyDeg_split_left g1 g3)) hrle)
    have hg3 : g3 = zeroPoly s ∨ polyDeg g3 + 2 ≤ d := by
      rcases polyDeg_split_right g1 g3 with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (Nat.le_trans (Nat.succ_le_succ hle) hrle)
    exact ⟨hg0, hg1, hg2, hg3⟩

/-- **All-Rank Principal-Ideal Annihilator Theorem for Arf-1 (`1 + Q_t`) (`PROVED`, `∀ t, d, g`):**
    EVERY degree-`≤ d` general (non-factorable) annihilator of `1 + Q_t` vanishes identically
    for `d ≤ 1`, and factors constructively as `g = h * Q_t` with `polyDeg h ≤ d - 2` for `d ≥ 2`! -/
theorem oddSymp_principal_ideal_annihilator :
    ∀ (t d : Nat) (g : BoolPoly (twoT t)),
      polyDeg g ≤ d →
      mulPoly g (oddSympPoly t) = zeroPoly (twoT t) →
      (d ≤ 1 → g = zeroPoly (twoT t)) ∧
      (2 ≤ d → ∃ h : BoolPoly (twoT t), polyDeg h ≤ d - 2 ∧ g = mulPoly h (sympPoly t))
  | 0, d, .const b, _, hann => by
    cases b
    · exact ⟨fun _ => rfl, fun _ => ⟨.const false, Nat.zero_le _, rfl⟩⟩
    · cases hann
  | t + 1, d, .split (.split g0 g2) (.split g1 g3), hdeg, hann => by
    have ⟨hg0, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
    have ⟨hEq0, hAnn1, hAnn2⟩ := (oddSymp_ann_split t g0 g1 g2 g3).mp hann
    -- Apply IH to `g1` and `g2` (at degree `d - 1`)
    have ih1 : (d ≤ 2 → g1 = zeroPoly (twoT t)) ∧
               (3 ≤ d → ∃ h1, polyDeg h1 ≤ d - 3 ∧ g1 = mulPoly h1 (sympPoly t)) := by
      rcases hg1 with rfl | hd1
      · exact ⟨fun _ => rfl, fun _ => ⟨zeroPoly (twoT t), by rw [polyDeg_zeroPoly]; omega,
                                       (mulPoly_zero_left _).symm⟩⟩
      · have r1 := oddSymp_principal_ideal_annihilator t (d - 1) g1 (by omega) hAnn1
        refine ⟨fun hd2 => r1.1 (by omega), fun hd3 => ?_⟩
        rcases r1.2 (by omega) with ⟨h1, hh1d, hh1eq⟩
        exact ⟨h1, by omega, hh1eq⟩
    have ih2 : (d ≤ 2 → g2 = zeroPoly (twoT t)) ∧
               (3 ≤ d → ∃ h2, polyDeg h2 ≤ d - 3 ∧ g2 = mulPoly h2 (sympPoly t)) := by
      rcases hg2 with rfl | hd2
      · exact ⟨fun _ => rfl, fun _ => ⟨zeroPoly (twoT t), by rw [polyDeg_zeroPoly]; omega,
                                       (mulPoly_zero_left _).symm⟩⟩
      · have r2 := oddSymp_principal_ideal_annihilator t (d - 1) g2 (by omega) hAnn2
        refine ⟨fun hd2' => r2.1 (by omega), fun hd3 => ?_⟩
        rcases r2.2 (by omega) with ⟨h2, hh2d, hh2eq⟩
        exact ⟨h2, by omega, hh2eq⟩
    constructor
    · intro hd1
      have h1z : g1 = zeroPoly (twoT t) := ih1.1 (by omega)
      have h2z : g2 = zeroPoly (twoT t) := ih2.1 (by omega)
      have h3z : g3 = zeroPoly (twoT t) := by
        rcases hg3 with rfl | h
        · rfl
        · exact False.elim (by omega)
      subst h1z; subst h2z; subst h3z
      rw [addPoly_zero_left, mulPoly_zero_left, addPoly_zero_left] at hEq0
      subst hEq0; rfl
    · intro hd2
      -- Construct `h = (1 + y_0) h1 + (1 + z_0) h2 + g3 = split (split (h1 + h2 + g3) h2) (split h1 0)`!
      have hEx12 : ∃ h1 h2 : BoolPoly (twoT t),
          (h1 = zeroPoly (twoT t) ∨ polyDeg h1 + 1 ≤ d - 2) ∧
          (h2 = zeroPoly (twoT t) ∨ polyDeg h2 + 1 ≤ d - 2) ∧
          g1 = mulPoly h1 (sympPoly t) ∧ g2 = mulPoly h2 (sympPoly t) := by
        cases d with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hd2)
        | succ d1 =>
          cases d1 with
          | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hd2))
          | succ d2 =>
            cases d2 with
            | zero =>
              exact ⟨zeroPoly (twoT t), zeroPoly (twoT t), Or.inl rfl, Or.inl rfl,
                     by rw [ih1.1 (Nat.le_refl 2), mulPoly_zero_left],
                     by rw [ih2.1 (Nat.le_refl 2), mulPoly_zero_left]⟩
            | succ d3 =>
              rcases ih1.2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d3)))) with ⟨h1, hh1d, hh1e⟩
              rcases ih2.2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d3)))) with ⟨h2, hh2d, hh2e⟩
              exact ⟨h1, h2, Or.inr (by omega), Or.inr (by omega), hh1e, hh2e⟩
      rcases hEx12 with ⟨h1, h2, hh1b, hh2b, hg1e, hg2e⟩
      let h : BoolPoly (twoT (t + 1)) :=
        .split (.split (addPoly (addPoly h1 h2) g3) h2) (.split h1 (zeroPoly (twoT t)))
      refine ⟨h, ?_, ?_⟩
      · -- Check `polyDeg h ≤ d - 2`
        have h3le : polyDeg g3 ≤ d - 2 := by
          rcases hg3 with rfl | h'
          · rw [polyDeg_zeroPoly]; exact Nat.zero_le _
          · omega
        have h1le : polyDeg h1 ≤ d - 2 := by
          rcases hh1b with rfl | h'
          · rw [polyDeg_zeroPoly]; exact Nat.zero_le _
          · omega
        have h2le : polyDeg h2 ≤ d - 2 := by
          rcases hh2b with rfl | h'
          · rw [polyDeg_zeroPoly]; exact Nat.zero_le _
          · omega
        have hsumLe : polyDeg (addPoly (addPoly h1 h2) g3) ≤ d - 2 :=
          Nat.le_trans (polyDeg_add_le _ _)
            (maxNat_le (Nat.le_trans (polyDeg_add_le _ _) (maxNat_le h1le h2le)) h3le)
        have hLle : polyDeg (.split (addPoly (addPoly h1 h2) g3) h2) ≤ d - 2 := by
          simp only [polyDeg]
          cases hz2 : isZero h2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply maxNat_le hsumLe
            rcases hh2b with rfl | h'
            · rw [isZero_zeroPoly] at hz2; cases hz2
            · exact h'
          · simp only [↓reduceIte]; exact hsumLe
        simp only [h, polyDeg, isZero, isZero_zeroPoly, Bool.and_true]
        cases hz1 : isZero h1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply maxNat_le hLle
          rcases hh1b with rfl | h'
          · rw [isZero_zeroPoly] at hz1; cases hz1
          · exact h'
        · simp only [↓reduceIte]; exact hLle
      · -- Check `g = mulPoly h (sympPoly (t + 1))`
        simp only [h, sympPoly, mulPoly, mulPoly_zero_left, mulPoly_zero_right, mulPoly_one_right,
                   addPoly_zero_left, addPoly_zero_right, addPoly, mulPoly_add_left]
        rw [hEq0, hg1e, hg2e]
        congr 1; congr 1
        exact addPoly_cancel_h h1 h2 g3

/-- **All-Rank Zero-Extra Below-`t` Annihilator Theorem for Arf-0 (`Q_t`) (`PROVED`, `∀ t, d < t, g`):**
    Below degree `t`, EVERY degree-`≤ d` general annihilator of `Q_t` also lies strictly in the
    principal ideal `<1 + Q_t>_{<= d}` (and vanishes for `d ≤ 1`)! -/
theorem symp_principal_ideal_below_t :
    ∀ (t d : Nat), d < t → ∀ (g : BoolPoly (twoT t)),
      polyDeg g ≤ d →
      mulPoly g (sympPoly t) = zeroPoly (twoT t) →
      (d ≤ 1 → g = zeroPoly (twoT t)) ∧
      (2 ≤ d → ∃ h : BoolPoly (twoT t), polyDeg h ≤ d - 2 ∧ g = mulPoly h (oddSympPoly t))
  | 0, _, hlt, _, _, _ => False.elim (Nat.not_succ_le_zero _ hlt)
  | t + 1, 0, _, .split (.split g0 g2) (.split g1 g3), hdeg, hann => by
    have ⟨hg0, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
    have h1z : g1 = zeroPoly (twoT t) := by rcases hg1 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
    have h2z : g2 = zeroPoly (twoT t) := by rcases hg2 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
    have h3z : g3 = zeroPoly (twoT t) := by rcases hg3 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
    have ⟨hEq0, _, _⟩ := (symp_ann_split t g0 g1 g2 g3).mp hann
    subst h1z; subst h2z; subst h3z
    rw [addPoly_zero_left, mulPoly_zero_left, addPoly_zero_left] at hEq0
    subst hEq0
    exact ⟨fun _ => rfl, fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  | t + 1, d + 1, hlt, .split (.split g0 g2) (.split g1 g3), hdeg, hann => by
    have ⟨hg0, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
    have ⟨hEq0, hAnn1, hAnn2⟩ := (symp_ann_split t g0 g1 g2 g3).mp hann
    have ih1 : (d ≤ 1 → g1 = zeroPoly (twoT t)) ∧
               (2 ≤ d → ∃ h1, polyDeg h1 ≤ d - 2 ∧ g1 = mulPoly h1 (oddSympPoly t)) := by
      rcases hg1 with rfl | hd1
      · exact ⟨fun _ => rfl, fun _ => ⟨zeroPoly (twoT t), by rw [polyDeg_zeroPoly]; omega,
                                       (mulPoly_zero_left _).symm⟩⟩
      · exact symp_principal_ideal_below_t t d (by omega) g1 (by omega) hAnn1
    have ih2 : (d ≤ 1 → g2 = zeroPoly (twoT t)) ∧
               (2 ≤ d → ∃ h2, polyDeg h2 ≤ d - 2 ∧ g2 = mulPoly h2 (oddSympPoly t)) := by
      rcases hg2 with rfl | hd2
      · exact ⟨fun _ => rfl, fun _ => ⟨zeroPoly (twoT t), by rw [polyDeg_zeroPoly]; omega,
                                       (mulPoly_zero_left _).symm⟩⟩
      · exact symp_principal_ideal_below_t t d (by omega) g2 (by omega) hAnn2
    constructor
    · intro hd1
      have h1z : g1 = zeroPoly (twoT t) := ih1.1 (by omega)
      have h2z : g2 = zeroPoly (twoT t) := ih2.1 (by omega)
      have h3z : g3 = zeroPoly (twoT t) := by rcases hg3 with rfl | h; rfl; exact False.elim (by omega)
      subst h1z; subst h2z; subst h3z
      rw [addPoly_zero_left, mulPoly_zero_left, addPoly_zero_left] at hEq0
      subst hEq0; rfl
    · intro hd2
      have hEx12 : ∃ h1 h2 : BoolPoly (twoT t),
          (h1 = zeroPoly (twoT t) ∨ polyDeg h1 + 1 ≤ d - 1) ∧
          (h2 = zeroPoly (twoT t) ∨ polyDeg h2 + 1 ≤ d - 1) ∧
          g1 = mulPoly h1 (oddSympPoly t) ∧ g2 = mulPoly h2 (oddSympPoly t) := by
        cases d with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hd2))
        | succ d1 =>
          cases d1 with
          | zero =>
            exact ⟨zeroPoly (twoT t), zeroPoly (twoT t), Or.inl rfl, Or.inl rfl,
                   by rw [ih1.1 (Nat.le_refl 1), mulPoly_zero_left],
                   by rw [ih2.1 (Nat.le_refl 1), mulPoly_zero_left]⟩
          | succ d2 =>
            rcases ih1.2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d2))) with ⟨h1, hh1d, hh1e⟩
            rcases ih2.2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d2))) with ⟨h2, hh2d, hh2e⟩
            exact ⟨h1, h2, Or.inr (by omega), Or.inr (by omega), hh1e, hh2e⟩
      rcases hEx12 with ⟨h1, h2, hh1b, hh2b, hg1e, hg2e⟩
      let h : BoolPoly (twoT (t + 1)) :=
        .split (.split (addPoly (addPoly h1 h2) g3) h2) (.split h1 (zeroPoly (twoT t)))
      refine ⟨h, ?_, ?_⟩
      · have h3le : polyDeg g3 ≤ d - 1 := by
          rcases hg3 with rfl | h'
          · rw [polyDeg_zeroPoly]; exact Nat.zero_le _
          · omega
        have h1le : polyDeg h1 ≤ d - 1 := by
          rcases hh1b with rfl | h'
          · rw [polyDeg_zeroPoly]; exact Nat.zero_le _
          · omega
        have h2le : polyDeg h2 ≤ d - 1 := by
          rcases hh2b with rfl | h'
          · rw [polyDeg_zeroPoly]; exact Nat.zero_le _
          · omega
        have hsumLe : polyDeg (addPoly (addPoly h1 h2) g3) ≤ d - 1 :=
          Nat.le_trans (polyDeg_add_le _ _)
            (maxNat_le (Nat.le_trans (polyDeg_add_le _ _) (maxNat_le h1le h2le)) h3le)
        have hLle : polyDeg (.split (addPoly (addPoly h1 h2) g3) h2) ≤ d - 1 := by
          simp only [polyDeg]
          cases hz2 : isZero h2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply maxNat_le hsumLe
            rcases hh2b with rfl | h'
            · rw [isZero_zeroPoly] at hz2; cases hz2
            · exact h'
          · simp only [↓reduceIte]; exact hsumLe
        have hsub : d + 1 - 2 = d - 1 := by omega
        rw [hsub]
        simp only [h, polyDeg, isZero, isZero_zeroPoly, Bool.and_true]
        cases hz1 : isZero h1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply maxNat_le hLle
          rcases hh1b with rfl | h'
          · rw [isZero_zeroPoly] at hz1; cases hz1
          · exact h'
        · simp only [↓reduceIte]; exact hLle
      · rw [oddSympPoly_succ t]
        simp only [h, mulPoly, mulPoly_zero_left, mulPoly_zero_right, mulPoly_one_right,
                   addPoly_zero_left, addPoly_zero_right, addPoly, mulPoly_add_left]
        rw [hEq0, hg1e, hg2e]
        congr 1; congr 1
        exact addPoly_cancel_h h1 h2 g3

/-- Exact annihilator dimension recurrence for Arf-0 `Q_t` and Arf-1 `1 + Q_t` on `2t` variables. -/
def annEvenDim : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 0
  | t + 1, 1 => 2 * annEvenDim t 0
  | t + 1, d + 2 => 2 * annEvenDim t (d + 1) + monDim (2 * t) d

def annOddDim : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | t + 1, 1 => 2 * annOddDim t 0
  | t + 1, d + 2 => 2 * annOddDim t (d + 1) + monDim (2 * t) d

/-- Exact dummy-variable lift adding `m` dummy variables to any degree-indexed dimension sequence. -/
def dummyLift (f : Nat → Nat) : Nat → Nat → Nat
  | 0, d => f d
  | m + 1, 0 => dummyLift f m 0
  | m + 1, d + 1 => dummyLift f m (d + 1) + dummyLift f m d

theorem annEven_sub_annOdd : ∀ (t d : Nat),
    annEvenDim t d = annOddDim t d + (if d < t then 0 else pow2 t)
  | 0, _ => by simp [annEvenDim, annOddDim, pow2]
  | t + 1, 0 => by simp [annEvenDim, annOddDim]
  | t + 1, 1 => by
    have ih := annEven_sub_annOdd t 0
    simp only [annEvenDim, annOddDim, ih, pow2]
    cases t <;> simp [pow2] <;> omega
  | t + 1, d + 2 => by
    have ih := annEven_sub_annOdd t (d + 1)
    simp only [annEvenDim, annOddDim, ih, pow2]
    by_cases h : d + 1 < t
    · have h2 : d + 2 < t + 1 := by omega
      simp only [h, h2, ↓reduceIte]; omega
    · have h2 : ¬ (d + 2 < t + 1) := by omega
      simp only [h, h2, ↓reduceIte]; omega

theorem dummyLift_add (f g : Nat → Nat) :
    ∀ (m d : Nat), dummyLift (fun k => f k + g k) m d = dummyLift f m d + dummyLift g m d
  | 0, _ => rfl
  | m + 1, 0 => dummyLift_add f g m 0
  | m + 1, d + 1 => by
    simp only [dummyLift, dummyLift_add f g m (d + 1), dummyLift_add f g m d]; omega

theorem dummyLift_step_indicator (t c : Nat) :
    ∀ (m d : Nat),
      dummyLift (fun k => if k < t then 0 else c) m d =
        if d < t then 0 else c * monDim m (d - t)
  | 0, d => by
    simp only [dummyLift]
    split
    · rfl
    · have h0 : monDim 0 (d - t) = 1 := by
        cases h : d - t with
        | zero => rfl
        | succ k =>
          clear h
          induction k with
          | zero => rfl
          | succ j ih => change monDim 0 (j + 1) + choose 0 (j + 2) = 1; rw [ih]; rfl
      rw [h0, Nat.mul_one]
  | m + 1, 0 => by
    simp only [dummyLift, dummyLift_step_indicator t c m 0]
    split
    · rfl
    · have ht0 : t = 0 := by omega
      subst ht0; simp [monDim]
  | m + 1, d + 1 => by
    simp only [dummyLift, dummyLift_step_indicator t c m (d + 1), dummyLift_step_indicator t c m d]
    by_cases h1 : d + 1 < t
    · have h2 : d < t := by omega
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : d < t
      · have hteq : d + 1 = t := by omega
        subst hteq
        simp only [h1, h2, ↓reduceIte, Nat.sub_self, monDim, Nat.add_zero]
      · simp only [h1, h2, ↓reduceIte]
        have hsub : d + 1 - t = (d - t) + 1 := by omega
        rw [hsub, monDim_succ_succ m (d - t), Nat.mul_add]

theorem annEven_sub_annOdd_dummy (t m d : Nat) :
    dummyLift (annEvenDim t) m d =
      dummyLift (annOddDim t) m d + (if d < t then 0 else pow2 t * monDim m (d - t)) := by
  have hfn : annEvenDim t = fun k => annOddDim t k + (if k < t then 0 else pow2 t) := by
    funext k; exact annEven_sub_annOdd t k
  rw [hfn, dummyLift_add, dummyLift_step_indicator]

/-! ### Constructive `F_2`-Vector-Space Isomorphism (`HasF2Dim`) Linking
    `monDim`, `annEvenDim`, `annOddDim`, and `dummyLift` Directly to `BoolPoly` Subspaces -/

/-- Length-indexed binary vectors `F_2^n` with componentwise XOR addition. -/
inductive VecBool : Nat → Type where
  | nil : VecBool 0
  | cons : {n : Nat} → Bool → VecBool n → VecBool (n + 1)

def vecAdd : {n : Nat} → VecBool n → VecBool n → VecBool n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a u, .cons b v => .cons (xor a b) (vecAdd u v)

def vecAppend : {a b : Nat} → VecBool a → VecBool b → VecBool (a + b)
  | _, 0, u, .nil => u
  | _, _ + 1, u, .cons x v => .cons x (vecAppend u v)

def vecSplit {a : Nat} : {b : Nat} → VecBool (a + b) → VecBool a × VecBool b
  | 0, w => (w, .nil)
  | b + 1, w =>
    match w with
    | .cons x w' =>
      let p := vecSplit (a := a) (b := b) w'
      (p.1, .cons x p.2)

theorem vecSplit_vecAppend {a : Nat} : ∀ {b : Nat} (u : VecBool a) (v : VecBool b),
    vecSplit (a := a) (b := b) (vecAppend u v) = (u, v)
  | 0, _, .nil => rfl
  | b + 1, u, .cons x v => by
    change (let p := vecSplit (a := a) (b := b) (vecAppend u v); (p.1, VecBool.cons x p.2)) = (u, VecBool.cons x v)
    rw [vecSplit_vecAppend (a := a) (b := b) u v]

theorem vecAppend_vecSplit {a : Nat} : ∀ {b : Nat} (w : VecBool (a + b)),
    vecAppend (vecSplit (a := a) (b := b) w).1 (vecSplit (a := a) (b := b) w).2 = w
  | 0, _ => rfl
  | b + 1, .cons x w' => by
    change VecBool.cons x (vecAppend (vecSplit (a := a) (b := b) w').1 (vecSplit (a := a) (b := b) w').2) = VecBool.cons x w'
    rw [vecAppend_vecSplit (a := a) (b := b) w']

theorem vecSplit_vecAdd {a : Nat} : ∀ {b : Nat} (w1 w2 : VecBool (a + b)),
    vecSplit (a := a) (b := b) (vecAdd w1 w2) =
      (vecAdd (vecSplit (a := a) (b := b) w1).1 (vecSplit (a := a) (b := b) w2).1,
       vecAdd (vecSplit (a := a) (b := b) w1).2 (vecSplit (a := a) (b := b) w2).2)
  | 0, _, _ => rfl
  | b + 1, .cons x w1, .cons y w2 => by
    change (let p := vecSplit (a := a) (b := b) (vecAdd w1 w2); (p.1, VecBool.cons (xor x y) p.2)) =
           (vecAdd (vecSplit (a := a) (b := b) w1).1 (vecSplit (a := a) (b := b) w2).1,
            VecBool.cons (xor x y) (vecAdd (vecSplit (a := a) (b := b) w1).2 (vecSplit (a := a) (b := b) w2).2))
    rw [vecSplit_vecAdd (a := a) (b := b) w1 w2]

/-- Explicit `F_2`-vector-space isomorphism `F_2^N ≅ P` for a subspace `P ⊆ BoolPoly s`. -/
def HasF2Dim (N : Nat) {s : Nat} (P : BoolPoly s → Prop) : Prop :=
  ∃ (toPoly : VecBool N → BoolPoly s) (ofPoly : BoolPoly s → VecBool N),
    (∀ v, P (toPoly v)) ∧
    (∀ u v, toPoly (vecAdd u v) = addPoly (toPoly u) (toPoly v)) ∧
    (∀ v, ofPoly (toPoly v) = v) ∧
    (∀ p, P p → toPoly (ofPoly p) = p)

theorem hasF2Dim_cast {m n s : Nat} {P : BoolPoly s → Prop} (h : m = n) (hd : HasF2Dim m P) :
    HasF2Dim n P :=
  h ▸ hd

theorem twoT_eq_two_mul : ∀ t : Nat, twoT t = 2 * t
  | 0 => rfl
  | t + 1 => by
    change twoT t + 1 + 1 = 2 * (t + 1)
    rw [twoT_eq_two_mul t]; omega

theorem monDim_zero_vars : ∀ d : Nat, monDim 0 d = 1
  | 0 => rfl
  | d + 1 => by
    change monDim 0 d + choose 0 (d + 1) = 1
    rw [monDim_zero_vars d]; rfl

theorem polyDeg_split_le_zero {s : Nat} (p0 p1 : BoolPoly s) :
    polyDeg (.split p0 p1) ≤ 0 ↔ polyDeg p0 ≤ 0 ∧ p1 = zeroPoly s := by
  simp only [polyDeg]
  cases hp1 : isZero p1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      have h1 : polyDeg p1 + 1 ≤ 0 := Nat.le_trans (le_maxNat_right _ _) h
      exact False.elim (Nat.not_succ_le_zero _ h1)
    · rintro ⟨_, rfl⟩
      rw [isZero_zeroPoly] at hp1; cases hp1
  · simp only [↓reduceIte]
    have h1z : p1 = zeroPoly s := (isZero_eq_true_iff p1).mp hp1
    exact ⟨fun h => ⟨h, h1z⟩, fun h => h.1⟩

theorem polyDeg_split_le_succ {s d : Nat} (p0 p1 : BoolPoly s) :
    polyDeg (.split p0 p1) ≤ d + 1 ↔ polyDeg p0 ≤ d + 1 ∧ polyDeg p1 ≤ d := by
  simp only [polyDeg]
  cases hp1 : isZero p1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      exact ⟨Nat.le_trans (le_maxNat_left _ _) h,
             Nat.le_of_succ_le_succ (Nat.le_trans (le_maxNat_right _ _) h)⟩
    · rintro ⟨h0, h1⟩
      exact maxNat_le h0 (Nat.succ_le_succ h1)
  · simp only [↓reduceIte]
    have h1z : p1 = zeroPoly s := (isZero_eq_true_iff p1).mp hp1
    subst h1z
    rw [polyDeg_zeroPoly]
    exact ⟨fun h => ⟨h, Nat.zero_le d⟩, fun h => h.1⟩

theorem addPoly_swap4 {s : Nat} (a b c d : BoolPoly s) :
    addPoly (addPoly a b) (addPoly c d) = addPoly (addPoly a c) (addPoly b d) := by
  rw [addPoly_assoc a b (addPoly c d), ← addPoly_assoc b c d, addPoly_comm b c,
      addPoly_assoc c b d, ← addPoly_assoc a c (addPoly b d)]

/-- Exact `F_2`-vector-space isomorphism `F_2^{monDim(s, d)} ≅ {p : BoolPoly s | polyDeg p ≤ d}`. -/
theorem hasF2Dim_deg_le :
    ∀ (s d : Nat), HasF2Dim (monDim s d) (fun p : BoolPoly s => polyDeg p ≤ d)
  | 0, d => by
    apply hasF2Dim_cast (monDim_zero_vars d).symm
    refine ⟨fun v => match v with | .cons b .nil => .const b,
            fun p => match p with | .const b => .cons b .nil, ?_, ?_, ?_, ?_⟩
    · intro v; cases v with | cons b tl => cases tl; exact Nat.zero_le d
    · intro u v
      cases u with | cons a t1 => cases t1; cases v with | cons b t2 => cases t2; rfl
    · intro v; cases v with | cons b tl => cases tl; rfl
    · intro p _; cases p with | const b => rfl
  | s + 1, 0 => by
    change HasF2Dim (monDim s 0) _
    rcases hasF2Dim_deg_le s 0 with ⟨t0, o0, hm0, ha0, hl0, hr0⟩
    refine ⟨fun v => .split (t0 v) (zeroPoly s),
            fun p => match p with | .split p0 _ => o0 p0, ?_, ?_, ?_, ?_⟩
    · intro v; exact (polyDeg_split_le_zero _ _).mpr ⟨hm0 v, rfl⟩
    · intro u v
      change BoolPoly.split (t0 (vecAdd u v)) (zeroPoly s) =
             BoolPoly.split (addPoly (t0 u) (t0 v)) (addPoly (zeroPoly s) (zeroPoly s))
      rw [ha0 u v, addPoly_zero_left]
    · intro v; exact hl0 v
    · intro p hp
      cases p with
      | split p0 p1 =>
        have ⟨h0, h1⟩ := (polyDeg_split_le_zero p0 p1).mp hp
        subst h1
        change BoolPoly.split (t0 (o0 p0)) (zeroPoly s) = BoolPoly.split p0 (zeroPoly s)
        rw [hr0 p0 h0]
  | s + 1, d + 1 => by
    apply hasF2Dim_cast (monDim_succ_succ s d).symm
    rcases hasF2Dim_deg_le s (d + 1) with ⟨t0, o0, hm0, ha0, hl0, hr0⟩
    rcases hasF2Dim_deg_le s d with ⟨t1, o1, hm1, ha1, hl1, hr1⟩
    refine ⟨fun w => let uv := vecSplit w; .split (t0 uv.1) (t1 uv.2),
            fun p => match p with | .split p0 p1 => vecAppend (o0 p0) (o1 p1), ?_, ?_, ?_, ?_⟩
    · intro w; exact (polyDeg_split_le_succ _ _).mpr ⟨hm0 _, hm1 _⟩
    · intro w1 w2
      simp only [vecSplit_vecAdd, addPoly, ha0, ha1]
    · intro w
      simp only [hl0, hl1, vecAppend_vecSplit]
    · intro p hp
      cases p with
      | split p0 p1 =>
        have ⟨h0, h1⟩ := (polyDeg_split_le_succ p0 p1).mp hp
        simp only [vecSplit_vecAppend, hr0 p0 h0, hr1 p1 h1]

/-- Exact `F_2`-vector-space isomorphism `F_2^{annEvenDim(t, d)} ≅ Ann_{<= d}(Q_t)` for ALL `t, d`. -/
theorem hasF2Dim_annEven :
    ∀ (t d : Nat),
      HasF2Dim (annEvenDim t d)
        (fun g : BoolPoly (twoT t) => polyDeg g ≤ d ∧ mulPoly g (sympPoly t) = zeroPoly (twoT t))
  | 0, d => by
    refine ⟨fun v => match v with | .cons b .nil => .const b,
            fun p => match p with | .const b => .cons b .nil, ?_, ?_, ?_, ?_⟩
    · intro v; cases v with | cons b tl => cases tl; cases b <;> exact ⟨Nat.zero_le d, rfl⟩
    · intro u v
      cases u with | cons a t1 => cases t1; cases v with | cons b t2 => cases t2; rfl
    · intro v; cases v with | cons b tl => cases tl; rfl
    · intro p _; cases p with | const b => rfl
  | t + 1, 0 => by
    refine ⟨fun _ => zeroPoly (twoT (t + 1)), fun _ => .nil, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨by rw [polyDeg_zeroPoly]; exact Nat.le_refl 0, mulPoly_zero_left _⟩
    · intro _ _; exact (addPoly_zero_left _).symm
    · intro v; cases v; rfl
    · intro g ⟨hdeg, hann⟩
      cases g with
      | split gL gR =>
        cases gL with
        | split g0 g2 =>
          cases gR with
          | split g1 g3 =>
            have ⟨_, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
            have h1z : g1 = zeroPoly (twoT t) := by rcases hg1 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
            have h2z : g2 = zeroPoly (twoT t) := by rcases hg2 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
            have h3z : g3 = zeroPoly (twoT t) := by rcases hg3 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
            have ⟨hEq0, _, _⟩ := (symp_ann_split t g0 g1 g2 g3).mp hann
            subst h1z; subst h2z; subst h3z
            rw [addPoly_zero_left, mulPoly_zero_left, addPoly_zero_left] at hEq0
            subst hEq0; rfl
  | t + 1, 1 => by
    change HasF2Dim (2 * annEvenDim t 0) _
    apply hasF2Dim_cast (Nat.two_mul (annEvenDim t 0)).symm
    rcases hasF2Dim_annEven t 0 with ⟨te, oe, hme, hae, hle, hre⟩
    refine ⟨fun w =>
              let uv := vecSplit w
              let g1 := te uv.1
              let g2 := te uv.2
              .split (.split (addPoly g1 g2) g2) (.split g1 (zeroPoly (twoT t))),
            fun g => match g with | .split (.split _ g2) (.split g1 _) => vecAppend (oe g1) (oe g2),
            ?_, ?_, ?_, ?_⟩
    · intro w
      have h1 := hme (vecSplit w).1
      have h2 := hme (vecSplit w).2
      have hd0 : polyDeg (addPoly (te (vecSplit w).1) (te (vecSplit w).2)) ≤ 1 :=
        Nat.le_trans (polyDeg_add_le _ _) (maxNat_le (Nat.le_trans h1.1 (Nat.zero_le 1))
                                                     (Nat.le_trans h2.1 (Nat.zero_le 1)))
      have hdL : polyDeg (.split (addPoly (te (vecSplit w).1) (te (vecSplit w).2)) (te (vecSplit w).2)) ≤ 1 :=
        (polyDeg_split_le_succ _ _).mpr ⟨hd0, h2.1⟩
      have hdR : polyDeg (.split (te (vecSplit w).1) (zeroPoly (twoT t))) ≤ 0 :=
        (polyDeg_split_le_zero _ _).mpr ⟨h1.1, rfl⟩
      refine ⟨(polyDeg_split_le_succ _ _).mpr ⟨hdL, hdR⟩, ?_⟩
      apply (symp_ann_split t _ _ _ _).mpr
      refine ⟨?_, h1.2, h2.2⟩
      rw [mulPoly_zero_left, addPoly_zero_right]
    · intro w1 w2
      simp only [vecSplit_vecAdd, addPoly, hae, addPoly_zero_left]
      congr 1; congr 1
      exact addPoly_swap4 _ _ _ _
    · intro w
      simp only [hle, vecAppend_vecSplit]
    · intro g ⟨hdeg, hann⟩
      cases g with
      | split gL gR =>
        cases gL with
        | split g0 g2 =>
          cases gR with
          | split g1 g3 =>
            have ⟨_, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
            have h3z : g3 = zeroPoly (twoT t) := by
              rcases hg3 with rfl | h
              · rfl
              · exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
            have hd1 : polyDeg g1 ≤ 0 := by rcases hg1 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.le_refl 0; exact Nat.le_of_succ_le_succ h
            have hd2 : polyDeg g2 ≤ 0 := by rcases hg2 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.le_refl 0; exact Nat.le_of_succ_le_succ h
            have ⟨hEq0, hA1, hA2⟩ := (symp_ann_split t g0 g1 g2 g3).mp hann
            subst h3z
            rw [mulPoly_zero_left, addPoly_zero_right] at hEq0
            simp only [vecSplit_vecAppend, hre g1 ⟨hd1, hA1⟩, hre g2 ⟨hd2, hA2⟩, ← hEq0]
  | t + 1, d + 2 => by
    have hdimEq : (annEvenDim t (d + 1) + annEvenDim t (d + 1)) + monDim (twoT t) d =
                  annEvenDim (t + 1) (d + 2) := by
      change (annEvenDim t (d + 1) + annEvenDim t (d + 1)) + monDim (twoT t) d =
             2 * annEvenDim t (d + 1) + monDim (2 * t) d
      rw [twoT_eq_two_mul t]; omega
    apply hasF2Dim_cast hdimEq
    rcases hasF2Dim_annEven t (d + 1) with ⟨te, oe, hme, hae, hle, hre⟩
    rcases hasF2Dim_deg_le (twoT t) d with ⟨tm, om, hmm, ham, hlm, hrm⟩
    refine ⟨fun w =>
              let p := vecSplit w
              let uv := vecSplit p.1
              let g1 := te uv.1
              let g2 := te uv.2
              let g3 := tm p.2
              .split (.split (addPoly (addPoly g1 g2) (mulPoly g3 (oddSympPoly t))) g2) (.split g1 g3),
            fun g => match g with
              | .split (.split _ g2) (.split g1 g3) => vecAppend (vecAppend (oe g1) (oe g2)) (om g3),
            ?_, ?_, ?_, ?_⟩
    · intro w
      let p := vecSplit w
      let uv := vecSplit p.1
      have h1 := hme uv.1
      have h2 := hme uv.2
      have h3 := hmm p.2
      have hq3 : polyDeg (mulPoly (tm p.2) (oddSympPoly t)) ≤ d + 2 :=
        Nat.le_trans (polyDeg_mul_le _ _) (Nat.add_le_add h3 (oddSympPoly_deg_le t))
      have hd12 : polyDeg (addPoly (te uv.1) (te uv.2)) ≤ d + 2 :=
        Nat.le_trans (polyDeg_add_le _ _)
          (maxNat_le (Nat.le_trans h1.1 (Nat.le_succ _)) (Nat.le_trans h2.1 (Nat.le_succ _)))
      have hd0 : polyDeg (addPoly (addPoly (te uv.1) (te uv.2)) (mulPoly (tm p.2) (oddSympPoly t))) ≤ d + 2 :=
        Nat.le_trans (polyDeg_add_le _ _) (maxNat_le hd12 hq3)
      have hdL : polyDeg (.split (addPoly (addPoly (te uv.1) (te uv.2)) (mulPoly (tm p.2) (oddSympPoly t))) (te uv.2)) ≤ d + 2 :=
        (polyDeg_split_le_succ _ _).mpr ⟨hd0, h2.1⟩
      have hdR : polyDeg (.split (te uv.1) (tm p.2)) ≤ d + 1 :=
        (polyDeg_split_le_succ _ _).mpr ⟨h1.1, h3⟩
      refine ⟨(polyDeg_split_le_succ _ _).mpr ⟨hdL, hdR⟩, ?_⟩
      exact (symp_ann_split t _ _ _ _).mpr ⟨rfl, h1.2, h2.2⟩
    · intro w1 w2
      simp only [vecSplit_vecAdd, addPoly, hae, ham, mulPoly_add_left]
      congr 1; congr 1
      rw [addPoly_swap4 (te (vecSplit (vecSplit w1).1).1) (te (vecSplit (vecSplit w2).1).1)
                        (te (vecSplit (vecSplit w1).1).2) (te (vecSplit (vecSplit w2).1).2),
          addPoly_swap4]
    · intro w
      simp only [hle, hlm, vecAppend_vecSplit]
    · intro g ⟨hdeg, hann⟩
      cases g with
      | split gL gR =>
        cases gL with
        | split g0 g2 =>
          cases gR with
          | split g1 g3 =>
            have ⟨_, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
            have hd1 : polyDeg g1 ≤ d + 1 := by rcases hg1 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.zero_le _; exact Nat.le_of_succ_le_succ h
            have hd2 : polyDeg g2 ≤ d + 1 := by rcases hg2 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.zero_le _; exact Nat.le_of_succ_le_succ h
            have hd3 : polyDeg g3 ≤ d := by rcases hg3 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.zero_le _; exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)
            have ⟨hEq0, hA1, hA2⟩ := (symp_ann_split t g0 g1 g2 g3).mp hann
            simp only [vecSplit_vecAppend, hre g1 ⟨hd1, hA1⟩, hre g2 ⟨hd2, hA2⟩, hrm g3 hd3, ← hEq0]

/-- Exact `F_2`-vector-space isomorphism `F_2^{annOddDim(t, d)} ≅ Ann_{<= d}(1 + Q_t)` for ALL `t, d`. -/
theorem hasF2Dim_annOdd :
    ∀ (t d : Nat),
      HasF2Dim (annOddDim t d)
        (fun g : BoolPoly (twoT t) => polyDeg g ≤ d ∧ mulPoly g (oddSympPoly t) = zeroPoly (twoT t))
  | 0, d => by
    refine ⟨fun _ => .const false, fun _ => .nil, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨Nat.zero_le d, rfl⟩
    · intro _ _; rfl
    · intro v; cases v; rfl
    · intro g ⟨_, hann⟩
      cases g with
      | const b => cases b; rfl; cases hann
  | t + 1, 0 => by
    refine ⟨fun _ => zeroPoly (twoT (t + 1)), fun _ => .nil, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨by rw [polyDeg_zeroPoly]; exact Nat.le_refl 0, mulPoly_zero_left _⟩
    · intro _ _; exact (addPoly_zero_left _).symm
    · intro v; cases v; rfl
    · intro g ⟨hdeg, hann⟩
      cases g with
      | split gL gR =>
        cases gL with
        | split g0 g2 =>
          cases gR with
          | split g1 g3 =>
            have ⟨_, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
            have h1z : g1 = zeroPoly (twoT t) := by rcases hg1 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
            have h2z : g2 = zeroPoly (twoT t) := by rcases hg2 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
            have h3z : g3 = zeroPoly (twoT t) := by rcases hg3 with rfl | h; rfl; exact False.elim (Nat.not_succ_le_zero _ h)
            have ⟨hEq0, _, _⟩ := (oddSymp_ann_split t g0 g1 g2 g3).mp hann
            subst h1z; subst h2z; subst h3z
            rw [addPoly_zero_left, mulPoly_zero_left, addPoly_zero_left] at hEq0
            subst hEq0; rfl
  | t + 1, 1 => by
    change HasF2Dim (2 * annOddDim t 0) _
    apply hasF2Dim_cast (Nat.two_mul (annOddDim t 0)).symm
    rcases hasF2Dim_annOdd t 0 with ⟨to_, oo, hmo, hao, hlo, hro⟩
    refine ⟨fun w =>
              let uv := vecSplit w
              let g1 := to_ uv.1
              let g2 := to_ uv.2
              .split (.split (addPoly g1 g2) g2) (.split g1 (zeroPoly (twoT t))),
            fun g => match g with | .split (.split _ g2) (.split g1 _) => vecAppend (oo g1) (oo g2),
            ?_, ?_, ?_, ?_⟩
    · intro w
      have h1 := hmo (vecSplit w).1
      have h2 := hmo (vecSplit w).2
      have hd0 : polyDeg (addPoly (to_ (vecSplit w).1) (to_ (vecSplit w).2)) ≤ 1 :=
        Nat.le_trans (polyDeg_add_le _ _) (maxNat_le (Nat.le_trans h1.1 (Nat.zero_le 1))
                                                     (Nat.le_trans h2.1 (Nat.zero_le 1)))
      have hdL : polyDeg (.split (addPoly (to_ (vecSplit w).1) (to_ (vecSplit w).2)) (to_ (vecSplit w).2)) ≤ 1 :=
        (polyDeg_split_le_succ _ _).mpr ⟨hd0, h2.1⟩
      have hdR : polyDeg (.split (to_ (vecSplit w).1) (zeroPoly (twoT t))) ≤ 0 :=
        (polyDeg_split_le_zero _ _).mpr ⟨h1.1, rfl⟩
      refine ⟨(polyDeg_split_le_succ _ _).mpr ⟨hdL, hdR⟩, ?_⟩
      apply (oddSymp_ann_split t _ _ _ _).mpr
      refine ⟨?_, h1.2, h2.2⟩
      rw [mulPoly_zero_left, addPoly_zero_right]
    · intro w1 w2
      simp only [vecSplit_vecAdd, addPoly, hao, addPoly_zero_left]
      congr 1; congr 1
      exact addPoly_swap4 _ _ _ _
    · intro w
      simp only [hlo, vecAppend_vecSplit]
    · intro g ⟨hdeg, hann⟩
      cases g with
      | split gL gR =>
        cases gL with
        | split g0 g2 =>
          cases gR with
          | split g1 g3 =>
            have ⟨_, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
            have h3z : g3 = zeroPoly (twoT t) := by
              rcases hg3 with rfl | h
              · rfl
              · exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
            have hd1 : polyDeg g1 ≤ 0 := by rcases hg1 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.le_refl 0; exact Nat.le_of_succ_le_succ h
            have hd2 : polyDeg g2 ≤ 0 := by rcases hg2 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.le_refl 0; exact Nat.le_of_succ_le_succ h
            have ⟨hEq0, hA1, hA2⟩ := (oddSymp_ann_split t g0 g1 g2 g3).mp hann
            subst h3z
            rw [mulPoly_zero_left, addPoly_zero_right] at hEq0
            simp only [vecSplit_vecAppend, hro g1 ⟨hd1, hA1⟩, hro g2 ⟨hd2, hA2⟩, ← hEq0]
  | t + 1, d + 2 => by
    have hdimEq : (annOddDim t (d + 1) + annOddDim t (d + 1)) + monDim (twoT t) d =
                  annOddDim (t + 1) (d + 2) := by
      change (annOddDim t (d + 1) + annOddDim t (d + 1)) + monDim (twoT t) d =
             2 * annOddDim t (d + 1) + monDim (2 * t) d
      rw [twoT_eq_two_mul t]; omega
    apply hasF2Dim_cast hdimEq
    rcases hasF2Dim_annOdd t (d + 1) with ⟨to_, oo, hmo, hao, hlo, hro⟩
    rcases hasF2Dim_deg_le (twoT t) d with ⟨tm, om, hmm, ham, hlm, hrm⟩
    refine ⟨fun w =>
              let p := vecSplit w
              let uv := vecSplit p.1
              let g1 := to_ uv.1
              let g2 := to_ uv.2
              let g3 := tm p.2
              .split (.split (addPoly (addPoly g1 g2) (mulPoly g3 (sympPoly t))) g2) (.split g1 g3),
            fun g => match g with
              | .split (.split _ g2) (.split g1 g3) => vecAppend (vecAppend (oo g1) (oo g2)) (om g3),
            ?_, ?_, ?_, ?_⟩
    · intro w
      let p := vecSplit w
      let uv := vecSplit p.1
      have h1 := hmo uv.1
      have h2 := hmo uv.2
      have h3 := hmm p.2
      have hq3 : polyDeg (mulPoly (tm p.2) (sympPoly t)) ≤ d + 2 :=
        Nat.le_trans (polyDeg_mul_le _ _) (Nat.add_le_add h3 (sympPoly_deg_le t))
      have hd12 : polyDeg (addPoly (to_ uv.1) (to_ uv.2)) ≤ d + 2 :=
        Nat.le_trans (polyDeg_add_le _ _)
          (maxNat_le (Nat.le_trans h1.1 (Nat.le_succ _)) (Nat.le_trans h2.1 (Nat.le_succ _)))
      have hd0 : polyDeg (addPoly (addPoly (to_ uv.1) (to_ uv.2)) (mulPoly (tm p.2) (sympPoly t))) ≤ d + 2 :=
        Nat.le_trans (polyDeg_add_le _ _) (maxNat_le hd12 hq3)
      have hdL : polyDeg (.split (addPoly (addPoly (to_ uv.1) (to_ uv.2)) (mulPoly (tm p.2) (sympPoly t))) (to_ uv.2)) ≤ d + 2 :=
        (polyDeg_split_le_succ _ _).mpr ⟨hd0, h2.1⟩
      have hdR : polyDeg (.split (to_ uv.1) (tm p.2)) ≤ d + 1 :=
        (polyDeg_split_le_succ _ _).mpr ⟨h1.1, h3⟩
      refine ⟨(polyDeg_split_le_succ _ _).mpr ⟨hdL, hdR⟩, ?_⟩
      exact (oddSymp_ann_split t _ _ _ _).mpr ⟨rfl, h1.2, h2.2⟩
    · intro w1 w2
      simp only [vecSplit_vecAdd, addPoly, hao, ham, mulPoly_add_left]
      congr 1; congr 1
      rw [addPoly_swap4 (to_ (vecSplit (vecSplit w1).1).1) (to_ (vecSplit (vecSplit w2).1).1)
                        (to_ (vecSplit (vecSplit w1).1).2) (to_ (vecSplit (vecSplit w2).1).2),
          addPoly_swap4]
    · intro w
      simp only [hlo, hlm, vecAppend_vecSplit]
    · intro g ⟨hdeg, hann⟩
      cases g with
      | split gL gR =>
        cases gL with
        | split g0 g2 =>
          cases gR with
          | split g1 g3 =>
            have ⟨_, hg1, hg2, hg3⟩ := split_deg_components g0 g1 g2 g3 hdeg
            have hd1 : polyDeg g1 ≤ d + 1 := by rcases hg1 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.zero_le _; exact Nat.le_of_succ_le_succ h
            have hd2 : polyDeg g2 ≤ d + 1 := by rcases hg2 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.zero_le _; exact Nat.le_of_succ_le_succ h
            have hd3 : polyDeg g3 ≤ d := by rcases hg3 with rfl | h; rw [polyDeg_zeroPoly]; exact Nat.zero_le _; exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)
            have ⟨hEq0, hA1, hA2⟩ := (oddSymp_ann_split t g0 g1 g2 g3).mp hann
            simp only [vecSplit_vecAppend, hro g1 ⟨hd1, hA1⟩, hro g2 ⟨hd2, hA2⟩, hrm g3 hd3, ← hEq0]

/-- Embed a Boolean polynomial `f : BoolPoly s` into `s + m` variables by adjoining `m` dummy variables. -/
def liftDummy {s : Nat} : (m : Nat) → BoolPoly s → BoolPoly (s + m)
  | 0, f => f
  | m + 1, f => .split (liftDummy m f) (zeroPoly (s + m))

theorem mulPoly_split_liftDummy {k : Nat} (g0 g1 f : BoolPoly k) :
    mulPoly (.split g0 g1) (.split f (zeroPoly k)) = .split (mulPoly g0 f) (mulPoly g1 f) := by
  simp only [mulPoly, mulPoly_zero_right, addPoly_zero_left, addPoly_zero_right]

/-- Exact `F_2`-vector-space isomorphism for adjoining `m` dummy variables to ANY `f : BoolPoly s`. -/
theorem hasF2Dim_dummyLift {s : Nat} (f : BoolPoly s) (dimFn : Nat → Nat)
    (hBase : ∀ d, HasF2Dim (dimFn d) (fun g : BoolPoly s => polyDeg g ≤ d ∧ mulPoly g f = zeroPoly s)) :
    ∀ (m d : Nat),
      HasF2Dim (dummyLift dimFn m d)
        (fun g : BoolPoly (s + m) => polyDeg g ≤ d ∧ mulPoly g (liftDummy m f) = zeroPoly (s + m))
  | 0, d => hBase d
  | m + 1, 0 => by
    change HasF2Dim (dummyLift dimFn m 0) _
    rcases hasF2Dim_dummyLift f dimFn hBase m 0 with ⟨t0, o0, hm0, ha0, hl0, hr0⟩
    refine ⟨fun v => .split (t0 v) (zeroPoly (s + m)),
            fun g => match g with | .split g0 _ => o0 g0, ?_, ?_, ?_, ?_⟩
    · intro v
      have h0 := hm0 v
      refine ⟨(polyDeg_split_le_zero _ _).mpr ⟨h0.1, rfl⟩, ?_⟩
      change mulPoly (.split (t0 v) (zeroPoly (s + m))) (.split (liftDummy m f) (zeroPoly (s + m))) = _
      rw [mulPoly_split_liftDummy, h0.2, mulPoly_zero_left]; rfl
    · intro u v
      change BoolPoly.split (t0 (vecAdd u v)) (zeroPoly (s + m)) =
             BoolPoly.split (addPoly (t0 u) (t0 v)) (addPoly (zeroPoly (s + m)) (zeroPoly (s + m)))
      rw [ha0 u v, addPoly_zero_left]
    · intro v; exact hl0 v
    · intro g ⟨hdeg, hann⟩
      cases g with
      | split g0 g1 =>
        have ⟨hd0, hg1z⟩ := (polyDeg_split_le_zero g0 g1).mp hdeg
        subst hg1z
        have hA0 : mulPoly g0 (liftDummy m f) = zeroPoly (s + m) := by
          change mulPoly (.split g0 (zeroPoly (s + m))) (.split (liftDummy m f) (zeroPoly (s + m))) =
                 .split (zeroPoly (s + m)) (zeroPoly (s + m)) at hann
          simp only [mulPoly] at hann
          injection hann
        change BoolPoly.split (t0 (o0 g0)) (zeroPoly (s + m)) = BoolPoly.split g0 (zeroPoly (s + m))
        rw [hr0 g0 ⟨hd0, hA0⟩]
  | m + 1, d + 1 => by
    change HasF2Dim (dummyLift dimFn m (d + 1) + dummyLift dimFn m d) _
    rcases hasF2Dim_dummyLift f dimFn hBase m (d + 1) with ⟨t0, o0, hm0, ha0, hl0, hr0⟩
    rcases hasF2Dim_dummyLift f dimFn hBase m d with ⟨t1, o1, hm1, ha1, hl1, hr1⟩
    refine ⟨fun w => let uv := vecSplit w; .split (t0 uv.1) (t1 uv.2),
            fun g => match g with | .split g0 g1 => vecAppend (o0 g0) (o1 g1), ?_, ?_, ?_, ?_⟩
    · intro w
      have h0 := hm0 (vecSplit w).1
      have h1 := hm1 (vecSplit w).2
      refine ⟨(polyDeg_split_le_succ _ _).mpr ⟨h0.1, h1.1⟩, ?_⟩
      change mulPoly (.split (t0 (vecSplit w).1) (t1 (vecSplit w).2)) (.split (liftDummy m f) (zeroPoly (s + m))) = _
      rw [mulPoly_split_liftDummy, h0.2, h1.2]; rfl
    · intro w1 w2
      change BoolPoly.split (t0 (vecSplit (vecAdd w1 w2)).1) (t1 (vecSplit (vecAdd w1 w2)).2) =
             BoolPoly.split (addPoly (t0 (vecSplit w1).1) (t0 (vecSplit w2).1))
                            (addPoly (t1 (vecSplit w1).2) (t1 (vecSplit w2).2))
      rw [vecSplit_vecAdd, ha0, ha1]
    · intro w
      change vecAppend (o0 (t0 (vecSplit w).1)) (o1 (t1 (vecSplit w).2)) = w
      rw [hl0, hl1, vecAppend_vecSplit]
    · intro g ⟨hdeg, hann⟩
      cases g with
      | split g0 g1 =>
        have ⟨hd0, hd1⟩ := (polyDeg_split_le_succ g0 g1).mp hdeg
        have hA : mulPoly g0 (liftDummy m f) = zeroPoly (s + m) ∧
                  mulPoly g1 (liftDummy m f) = zeroPoly (s + m) := by
          change mulPoly (.split g0 g1) (.split (liftDummy m f) (zeroPoly (s + m))) =
                 .split (zeroPoly (s + m)) (zeroPoly (s + m)) at hann
          simp only [mulPoly] at hann
          injection hann with _ h0 h1
          have hg0z : mulPoly g0 (zeroPoly (s + m)) = zeroPoly (s + m) := mulPoly_zero_right g0
          have hg1z : mulPoly g1 (zeroPoly (s + m)) = zeroPoly (s + m) := mulPoly_zero_right g1
          rw [hg0z, hg1z] at h1
          have h1' : addPoly (zeroPoly (s + m)) (addPoly (mulPoly g1 (liftDummy m f)) (zeroPoly (s + m))) = zeroPoly (s + m) := h1
          rw [addPoly_zero_left, addPoly_zero_right] at h1'
          exact ⟨h0, h1'⟩
        change BoolPoly.split (t0 (vecSplit (vecAppend (o0 g0) (o1 g1))).1)
                              (t1 (vecSplit (vecAppend (o0 g0) (o1 g1))).2) = BoolPoly.split g0 g1
        rw [vecSplit_vecAppend, hr0 g0 ⟨hd0, hA.1⟩, hr1 g1 ⟨hd1, hA.2⟩]

theorem hasF2Dim_annEven_dummy (t m d : Nat) :
    HasF2Dim (dummyLift (annEvenDim t) m d)
      (fun g : BoolPoly (twoT t + m) => polyDeg g ≤ d ∧ mulPoly g (liftDummy m (sympPoly t)) = zeroPoly (twoT t + m)) :=
  hasF2Dim_dummyLift (sympPoly t) (annEvenDim t) (hasF2Dim_annEven t) m d

theorem hasF2Dim_annOdd_dummy (t m d : Nat) :
    HasF2Dim (dummyLift (annOddDim t) m d)
      (fun g : BoolPoly (twoT t + m) => polyDeg g ≤ d ∧ mulPoly g (liftDummy m (oddSympPoly t)) = zeroPoly (twoT t + m)) :=
  hasF2Dim_dummyLift (oddSympPoly t) (annOddDim t) (hasF2Dim_annOdd t) m d


/-- **Polynomial ring `GenPoly s1 s2 = BoolPoly s1 [x^{(2)}_0, ..., x^{(2)}_{s2-1}]`**
    for variable-disjoint composite `OR_k` / `NAND_k` annihilator additivity! -/
inductive GenPoly (s1 : Nat) : Nat → Type where
  | base : BoolPoly s1 → GenPoly s1 0
  | split : {s2 : Nat} → GenPoly s1 s2 → GenPoly s1 s2 → GenPoly s1 (s2 + 1)

def genAdd {s1 : Nat} : {s2 : Nat} → GenPoly s1 s2 → GenPoly s1 s2 → GenPoly s1 s2
  | 0, .base a, .base b => .base (addPoly a b)
  | _ + 1, .split a0 a1, .split b0 b1 => .split (genAdd a0 b0) (genAdd a1 b1)

def genIsZero {s1 : Nat} : {s2 : Nat} → GenPoly s1 s2 → Bool
  | 0, .base p => isZero p
  | _ + 1, .split g0 g1 => genIsZero g0 && genIsZero g1

def genTotalDeg {s1 : Nat} : {s2 : Nat} → GenPoly s1 s2 → Nat
  | 0, .base p => polyDeg p
  | _ + 1, .split g0 g1 =>
    if genIsZero g1 then genTotalDeg g0 else maxNat (genTotalDeg g0) (genTotalDeg g1 + 1)

def evalBoolPoly : {s : Nat} → BoolPoly s → List Bool → Bool
  | 0, .const b, _ => b
  | _ + 1, .split p0 _, [] => evalBoolPoly p0 []
  | _ + 1, .split p0 p1, b :: rest => xor (evalBoolPoly p0 rest) (b && evalBoolPoly p1 rest)

/-- Evaluate the `x^{(1)}` variables at `x1`, yielding a scalar `BoolPoly s2` in `x^{(2)}`. -/
def slice2 {s1 : Nat} (x1 : List Bool) : {s2 : Nat} → GenPoly s1 s2 → BoolPoly s2
  | 0, .base p => .const (evalBoolPoly p x1)
  | _ + 1, .split g0 g1 => .split (slice2 x1 g0) (slice2 x1 g1)

/-- Evaluate the `x^{(2)}` variables at `x2`, yielding a `BoolPoly s1` in `x^{(1)}`. -/
def slice1 {s1 : Nat} : {s2 : Nat} → GenPoly s1 s2 → List Bool → BoolPoly s1
  | 0, .base p, _ => p
  | _ + 1, .split g0 _, [] => slice1 g0 []
  | _ + 1, .split g0 g1, b :: rest =>
    if b then addPoly (slice1 g0 rest) (slice1 g1 rest) else slice1 g0 rest

theorem evalBoolPoly_add : ∀ {s : Nat} (p q : BoolPoly s) (x : List Bool),
    evalBoolPoly (addPoly p q) x = xor (evalBoolPoly p x) (evalBoolPoly q x)
  | 0, .const a, .const b, _ => rfl
  | _ + 1, .split a0 a1, .split b0 b1, [] => evalBoolPoly_add a0 b0 []
  | _ + 1, .split a0 a1, .split b0 b1, b :: rest => by
    simp only [addPoly, evalBoolPoly, evalBoolPoly_add a0 b0 rest, evalBoolPoly_add a1 b1 rest]
    cases b <;> cases evalBoolPoly a0 rest <;> cases evalBoolPoly b0 rest <;>
      cases evalBoolPoly a1 rest <;> cases evalBoolPoly b1 rest <;> rfl

theorem evalBoolPoly_zero : ∀ (s : Nat) (x : List Bool), evalBoolPoly (zeroPoly s) x = false
  | 0, _ => rfl
  | s + 1, [] => evalBoolPoly_zero s []
  | s + 1, b :: rest => by
    simp only [zeroPoly, evalBoolPoly, evalBoolPoly_zero s rest, Bool.and_false, Bool.xor_false]

theorem evalBoolPoly_of_nonzero :
    ∀ {s : Nat} (p : BoolPoly s), isZero p = false → ∃ x : List Bool, evalBoolPoly p x = true
  | 0, .const false, h => by cases h
  | 0, .const true, _ => ⟨[], rfl⟩
  | _ + 1, .split p0 p1, h => by
    simp only [isZero, Bool.and_eq_false_iff] at h
    cases hp0 : isZero p0
    · rcases evalBoolPoly_of_nonzero p0 hp0 with ⟨x, hx⟩
      exact ⟨false :: x, by simp only [evalBoolPoly, Bool.false_and, Bool.xor_false, hx]⟩
    · have hp1 : isZero p1 = false := by
        cases h with
        | inl h0 => rw [hp0] at h0; cases h0
        | inr h1 => exact h1
      rcases evalBoolPoly_of_nonzero p1 hp1 with ⟨x, hx⟩
      have hp0z : p0 = _ := (isZero_eq_true_iff p0).mp hp0
      subst hp0z
      exact ⟨true :: x, by simp only [evalBoolPoly, evalBoolPoly_zero, Bool.true_and, Bool.false_xor, hx]⟩

theorem gen_nonzero_exists_slice2 :
    ∀ {s1 s2 : Nat} (g : GenPoly s1 s2), genIsZero g = false →
      ∃ x1 : List Bool, isZero (slice2 x1 g) = false
  | _, 0, .base p, h => by
    rcases evalBoolPoly_of_nonzero p h with ⟨x1, hx1⟩
    exact ⟨x1, by simp only [slice2, isZero, hx1]; rfl⟩
  | _, _ + 1, .split g0 g1, h => by
    simp only [genIsZero, Bool.and_eq_false_iff] at h
    cases h with
    | inl h0 =>
      rcases gen_nonzero_exists_slice2 g0 h0 with ⟨x1, hx1⟩
      exact ⟨x1, by simp only [slice2, isZero, hx1, Bool.false_and]⟩
    | inr h1 =>
      rcases gen_nonzero_exists_slice2 g1 h1 with ⟨x1, hx1⟩
      exact ⟨x1, by simp only [slice2, isZero, hx1, Bool.and_false]⟩

theorem add_maxNat (a u v : Nat) : a + maxNat u v = maxNat (a + u) (a + v) := by
  induction a with
  | zero => simp
  | succ k ih =>
    have e1 : k + 1 + maxNat u v = (k + maxNat u v) + 1 := by omega
    have e2 : k + 1 + u = (k + u) + 1 := by omega
    have e3 : k + 1 + v = (k + v) + 1 := by omega
    rw [e1, e2, e3, ih]; rfl

theorem gen_all_coeffs_ann {s1 : Nat} (q1 : BoolPoly s1) :
    ∀ {s2 : Nat} (g : GenPoly s1 s2),
      (∀ x2 : List Bool, mulPoly (slice1 g x2) q1 = zeroPoly s1) →
      ∀ (x1 : List Bool) (a1 : Nat),
        (∀ p : BoolPoly s1, isZero p = false → mulPoly p q1 = zeroPoly s1 → a1 ≤ polyDeg p) →
        isZero (slice2 x1 g) = false →
        a1 + polyDeg (slice2 x1 g) ≤ genTotalDeg g
  | 0, .base p, hAnn, x1, a1, hMin1, hNZ => by
    have hpe : evalBoolPoly p x1 = true := by
      simp only [slice2, isZero, Bool.not_eq_false'] at hNZ; exact hNZ
    have hpNZ : isZero p = false := by
      cases hp : isZero p
      · rfl
      · have hpz := (isZero_eq_true_iff p).mp hp
        subst hpz; rw [evalBoolPoly_zero] at hpe; cases hpe
    have hdeg1 := hMin1 p hpNZ (hAnn [])
    simp only [slice2, polyDeg, genTotalDeg]; omega
  | _ + 1, .split g0 g1, hAnn, x1, a1, hMin1, hNZ => by
    have hAnn0 : ∀ x2, mulPoly (slice1 g0 x2) q1 = zeroPoly s1 := fun x2 => hAnn (false :: x2)
    have hAnn1 : ∀ x2, mulPoly (slice1 g1 x2) q1 = zeroPoly s1 := by
      intro x2
      have hT := hAnn (true :: x2)
      simp only [slice1, ↓reduceIte] at hT
      rw [mulPoly_add_left, hAnn0 x2, addPoly_zero_left] at hT
      exact hT
    simp only [slice2, polyDeg, genTotalDeg]
    cases hs1 : isZero (slice2 x1 g1)
    · -- `slice2 x1 g1` is nonzero -> `g1` is also nonzero!
      have hg1NZ : genIsZero g1 = false := by
        cases hgz : genIsZero g1
        · rfl
        · exfalso
          have hAllZero : ∀ {k : Nat} (u : GenPoly s1 k), genIsZero u = true → isZero (slice2 x1 u) = true := by
            intro k u hu
            induction k with
            | zero =>
              cases u with | base p =>
              have hpz := (isZero_eq_true_iff p).mp hu
              subst hpz; simp [slice2, isZero, evalBoolPoly_zero]
            | succ m ih =>
              cases u with | split u0 u1 =>
              simp only [genIsZero, Bool.and_eq_true] at hu
              simp only [slice2, isZero, ih u0 hu.1, ih u1 hu.2, Bool.and_self]
          rw [hAllZero g1 hgz] at hs1; cases hs1
      simp only [hg1NZ, Bool.false_eq_true, ↓reduceIte]
      have ih1 := gen_all_coeffs_ann q1 g1 hAnn1 x1 a1 hMin1 hs1
      cases hs0 : isZero (slice2 x1 g0)
      · have ih0 := gen_all_coeffs_ann q1 g0 hAnn0 x1 a1 hMin1 hs0
        rw [add_maxNat]
        exact maxNat_le (Nat.le_trans ih0 (le_maxNat_left _ _))
                        (Nat.le_trans (by omega : a1 + (polyDeg (slice2 x1 g1) + 1) ≤ genTotalDeg g1 + 1)
                                      (le_maxNat_right _ _))
      · have h0z : slice2 x1 g0 = zeroPoly _ := (isZero_eq_true_iff _).mp hs0
        rw [h0z, polyDeg_zeroPoly]
        have hzeroMax : maxNat 0 (polyDeg (slice2 x1 g1) + 1) = polyDeg (slice2 x1 g1) + 1 := rfl
        rw [hzeroMax]
        exact Nat.le_trans (by omega : a1 + (polyDeg (slice2 x1 g1) + 1) ≤ genTotalDeg g1 + 1)
                           (le_maxNat_right _ _)
    · -- `slice2 x1 g1` is zero -> `slice2 x1 g0` must be nonzero!
      simp only [↓reduceIte]
      have hs0 : isZero (slice2 x1 g0) = false := by
        simp only [slice2, isZero, hs1, Bool.and_true] at hNZ; exact hNZ
      have ih0 := gen_all_coeffs_ann q1 g0 hAnn0 x1 a1 hMin1 hs0
      cases genIsZero g1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans ih0 (le_maxNat_left _ _)
      · simp only [↓reduceIte]; exact ih0

/-- **Exact Variable-Disjoint Composite Annihilator Additivity Theorem (`PROVED`, `∀ s1, s2, q1, q2, a1, a2`):**
    If every nonzero annihilator of `q1` has degree `≥ a1` and every nonzero annihilator of `q2`
    has degree `≥ a2`, then EVERY nonzero polynomial `g` in `x^{(1)}, x^{(2)}` whose `x^{(2)}`-slices
    annihilate `q1` and whose `x^{(1)}`-slices annihilate `q2` (i.e., `g ∈ Ann(1 + p1 * p2)` where
    `q_i = 1 + p_i`) has total degree `≥ a1 + a2`! -/
theorem disjoint_product_annihilator_additivity
    (s1 s2 a1 a2 : Nat) (q1 : BoolPoly s1) (q2 : BoolPoly s2)
    (hMin1 : ∀ p : BoolPoly s1, isZero p = false → mulPoly p q1 = zeroPoly s1 → a1 ≤ polyDeg p)
    (hMin2 : ∀ p : BoolPoly s2, isZero p = false → mulPoly p q2 = zeroPoly s2 → a2 ≤ polyDeg p)
    (g : GenPoly s1 s2) (hgNZ : genIsZero g = false)
    (hAnn1 : ∀ x2 : List Bool, mulPoly (slice1 g x2) q1 = zeroPoly s1)
    (hAnn2 : ∀ x1 : List Bool, mulPoly (slice2 x1 g) q2 = zeroPoly s2) :
    a1 + a2 ≤ genTotalDeg g := by
  rcases gen_nonzero_exists_slice2 g hgNZ with ⟨x1, hx1NZ⟩
  have hdeg2 : a2 ≤ polyDeg (slice2 x1 g) := hMin2 (slice2 x1 g) hx1NZ (hAnn2 x1)
  have htot := gen_all_coeffs_ann q1 g hAnn1 x1 a1 hMin1 hx1NZ
  omega

/-- **Headline Target Theorem 3 (`PROVED`, `trustLevel = 0`, zero `Classical.choice`):**
    Complete all-rank, all-degree classification of general non-factorable annihilators of Arf-0 `Q_t`
    and Arf-1 `1 + Q_t`, exact ordinary algebraic immunity `AI(Q_t) = 2` (`t >= 2`), Arf-1 involution,
    constructive `F_2`-vector-space isomorphisms `HasF2Dim` linking `monDim`, `annEvenDim`, `annOddDim`,
    and `dummyLift` directly to `BoolPoly` annihilator subspaces for all `t, m, d`, exact dummy-variable
    dimension difference law, and variable-disjoint composite annihilator additivity. -/
theorem theorem3_symplectic_nonfactorable_annihilators_ai_and_composite_additivity :
    (∀ (t d : Nat) (g : BoolPoly (twoT t)),
      polyDeg g ≤ d → mulPoly g (oddSympPoly t) = zeroPoly (twoT t) →
      (d ≤ 1 → g = zeroPoly (twoT t)) ∧
      (2 ≤ d → ∃ h : BoolPoly (twoT t), polyDeg h ≤ d - 2 ∧ g = mulPoly h (sympPoly t))) ∧
    (∀ (t d : Nat), d < t → ∀ (g : BoolPoly (twoT t)),
      polyDeg g ≤ d → mulPoly g (sympPoly t) = zeroPoly (twoT t) →
      (d ≤ 1 → g = zeroPoly (twoT t)) ∧
      (2 ≤ d → ∃ h : BoolPoly (twoT t), polyDeg h ≤ d - 2 ∧ g = mulPoly h (oddSympPoly t))) ∧
    (∀ t : Nat, 2 ≤ t →
      (∀ g : BoolPoly (twoT t), polyDeg g ≤ 1 →
        (mulPoly g (sympPoly t) = zeroPoly (twoT t) ∨ mulPoly g (oddSympPoly t) = zeroPoly (twoT t)) →
        g = zeroPoly (twoT t)) ∧
      isZero (sympPoly t) = false ∧ polyDeg (sympPoly t) = 2 ∧
      mulPoly (sympPoly t) (oddSympPoly t) = zeroPoly (twoT t)) ∧
    (∀ t : Nat, flipLeadPair (arf1Poly t) = oddSympPoly (t + 1)) ∧
    (∀ s d : Nat, HasF2Dim (monDim s d) (fun p : BoolPoly s => polyDeg p ≤ d)) ∧
    (∀ t m d : Nat,
      HasF2Dim (dummyLift (annEvenDim t) m d)
        (fun g : BoolPoly (twoT t + m) =>
          polyDeg g ≤ d ∧ mulPoly g (liftDummy m (sympPoly t)) = zeroPoly (twoT t + m))) ∧
    (∀ t m d : Nat,
      HasF2Dim (dummyLift (annOddDim t) m d)
        (fun g : BoolPoly (twoT t + m) =>
          polyDeg g ≤ d ∧ mulPoly g (liftDummy m (oddSympPoly t)) = zeroPoly (twoT t + m))) ∧
    (∀ t m d : Nat,
      dummyLift (annEvenDim t) m d =
        dummyLift (annOddDim t) m d + (if d < t then 0 else pow2 t * monDim m (d - t))) ∧
    (∀ (s1 s2 a1 a2 : Nat) (q1 : BoolPoly s1) (q2 : BoolPoly s2),
      (∀ p : BoolPoly s1, isZero p = false → mulPoly p q1 = zeroPoly s1 → a1 ≤ polyDeg p) →
      (∀ p : BoolPoly s2, isZero p = false → mulPoly p q2 = zeroPoly s2 → a2 ≤ polyDeg p) →
      ∀ g : GenPoly s1 s2, genIsZero g = false →
        (∀ x2 : List Bool, mulPoly (slice1 g x2) q1 = zeroPoly s1) →
        (∀ x1 : List Bool, mulPoly (slice2 x1 g) q2 = zeroPoly s2) →
        a1 + a2 ≤ genTotalDeg g) := by
  refine ⟨oddSymp_principal_ideal_annihilator, symp_principal_ideal_below_t, ?_,
          arf1_affine_equiv_oddSymp, hasF2Dim_deg_le, hasF2Dim_annEven_dummy, hasF2Dim_annOdd_dummy,
          annEven_sub_annOdd_dummy, disjoint_product_annihilator_additivity⟩
  intro t ht
  cases t with
  | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
  | succ k =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ ht))
    | succ m =>
      refine ⟨?_, sympPoly_nonzero (m + 1), sympPoly_deg_eq_two (m + 1), symp_mul_odd_eq_zero (m + 2)⟩
      intro g hdeg hOr
      cases hOr with
      | inl hE => exact (symp_principal_ideal_below_t (m + 2) 1 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) g hdeg hE).1 (Nat.le_refl 1)
      | inr hO => exact (oddSymp_principal_ideal_annihilator (m + 2) 1 g hdeg hO).1 (Nat.le_refl 1)

/-! ===========================================================================
    SECTION 5 (THEOREM 4, CONSTRUCTIVE + PURE KERNEL CORE):
    REED-MULLER MINIMUM-WEIGHT THEOREM, CONDITIONAL SEAM-1B BOUND, & RECURSION INEQUALITY
=========================================================================== -/

theorem le_trans_z {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem le_add_right_z (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (le_add_right_z a b)

theorem succ_add_z (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add_z a b)

theorem add_comm_z (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => by
    induction a with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih
  | b + 1 =>
    Eq.trans (congrArg Nat.succ (add_comm_z a b)) (Eq.symm (succ_add_z b a))

theorem add_le_add_z {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  induction h2 with
  | refl =>
    induction h1 with
    | refl => exact Nat.le.refl
    | step _ ih => exact succ_add_z _ _ ▸ Nat.le.step ih
  | step _ ih => exact Nat.le.step ih

theorem le_of_add_le_add_left_z : ∀ {a b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, b, c, h => by
    have hz : ∀ n : Nat, 0 + n = n := by
      intro n; induction n with | zero => rfl | succ k ih => exact congrArg Nat.succ ih
    rw [hz b, hz c] at h
    exact h
  | a + 1, b, c, h =>
    le_of_add_le_add_left_z (Nat.le_of_succ_le_succ (succ_add_z a b ▸ succ_add_z a c ▸ h))

theorem zero_add_z : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add_z n)

theorem add_assoc_z (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (add_assoc_z a b c)

theorem mul_le_mul_z {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  have hmulR : ∀ {x y : Nat} (z : Nat), x ≤ y → x * z ≤ y * z := by
    intro x y z hxy
    induction z with
    | zero => exact Nat.le.refl
    | succ k ih => exact add_le_add_z ih hxy
  have hmulL : ∀ (x : Nat) {y z : Nat}, y ≤ z → x * y ≤ x * z := by
    intro x y z hyz
    induction hyz with
    | refl => exact Nat.le.refl
    | step _ ih => exact le_trans_z ih (le_add_right_z _ x)
  exact le_trans_z (hmulR c h1) (hmulL b h2)

theorem pow2_add_z : ∀ a b : Nat, pow2 (a + b) = pow2 a * pow2 b
  | 0, b => by
    change pow2 (0 + b) = 1 * pow2 b
    rw [zero_add_z b]
    have h1m : ∀ n : Nat, 1 * n = n := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        change 1 * k + 1 = k + 1
        exact congrArg Nat.succ ih
    exact Eq.symm (h1m (pow2 b))
  | a + 1, b => by
    rw [succ_add_z a b]
    change 2 * pow2 (a + b) = (2 * pow2 a) * pow2 b
    rw [pow2_add_z a b]
    have h2m : ∀ x y : Nat, 2 * (x * y) = (2 * x) * y := by
      intro x y
      induction y with
      | zero => rfl
      | succ k ih =>
        change 2 * (x * k + x) = (2 * x) * k + 2 * x
        have hdist : ∀ u v : Nat, 2 * (u + v) = 2 * u + 2 * v := by
          intro u v
          have h2a : ∀ z : Nat, 2 * z = z + z := by
            intro z; induction z with
            | zero => rfl
            | succ r ihr =>
              change 2 * r + 2 = (r + 1) + (r + 1)
              rw [ihr, succ_add_z r (r + 1)]
              rfl
          rw [h2a (u + v), h2a u, h2a v, add_assoc_z u v (u + v),
              ← add_assoc_z v u v, add_comm_z v u, add_assoc_z u v v,
              ← add_assoc_z u u (v + v)]
        rw [hdist (x * k) x, ih]
    exact h2m (pow2 a) (pow2 b)

theorem pow2_double_z (n : Nat) : pow2 n + pow2 n = pow2 (n + 1) := by
  change pow2 n + pow2 n = 2 * pow2 n
  have h2a : ∀ z : Nat, z + z = 2 * z := by
    intro z; induction z with
    | zero => rfl
    | succ r ihr =>
      rw [succ_add_z r (r + 1)]
      exact congrArg (· + 2) ihr
  exact h2a (pow2 n)

theorem pow2_mono_z {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih =>
    rw [← pow2_double_z]
    exact le_trans_z ih (le_add_right_z _ _)

theorem zero_sub_z : ∀ d : Nat, 0 - d = 0
  | 0 => rfl
  | d + 1 => by
    change Nat.pred (0 - d) = 0
    rw [zero_sub_z d]; rfl

theorem sub_succ_eq_z (s : Nat) : ∀ d : Nat, (s + 1) - (d + 1) = s - d
  | 0 => rfl
  | d + 1 => by
    change Nat.pred ((s + 1) - (d + 1)) = Nat.pred (s - d)
    rw [sub_succ_eq_z s d]

theorem sub_le_succ_z : ∀ (s d : Nat), (s + 1) - d ≤ (s - d) + 1
  | s, 0 => Nat.le.refl
  | 0, d + 1 => by
    rw [sub_succ_eq_z 0 d, zero_sub_z d, zero_sub_z (d + 1)]
    exact Nat.zero_le _
  | s + 1, d + 1 => by
    rw [sub_succ_eq_z (s + 1) d, sub_succ_eq_z s d]
    exact sub_le_succ_z s d

theorem addPoly_eq_zero_iff_eq_z : ∀ {s : Nat} (p q : BoolPoly s),
    isZero (addPoly p q) = true → p = q
  | _, .const false, .const false, _ => rfl
  | _, .const true, .const true, _ => rfl
  | _, .const false, .const true, h => by cases h
  | _, .const true, .const false, h => by cases h
  | _, .split a0 a1, .split b0 b1, h => by
    cases h0 : isZero (addPoly a0 b0)
    · change (isZero (addPoly a0 b0) && isZero (addPoly a1 b1)) = true at h
      rw [h0] at h; cases h
    · change (isZero (addPoly a0 b0) && isZero (addPoly a1 b1)) = true at h
      rw [h0] at h
      have h1 : isZero (addPoly a1 b1) = true := h
      rw [addPoly_eq_zero_iff_eq_z a0 b0 h0, addPoly_eq_zero_iff_eq_z a1 b1 h1]

theorem isZero_zero_imp_eq_z : ∀ {s : Nat} (p : BoolPoly s), isZero p = true → p = zeroPoly s
  | _, .const false, _ => rfl
  | _, .const true, h => by cases h
  | _, .split p0 p1, h => by
    cases h0 : isZero p0
    · change (isZero p0 && isZero p1) = true at h
      rw [h0] at h; cases h
    · change (isZero p0 && isZero p1) = true at h
      rw [h0] at h
      have h1 : isZero p1 = true := h
      rw [isZero_zero_imp_eq_z p0 h0, isZero_zero_imp_eq_z p1 h1]; rfl

theorem ite_true_z {α : Type} (a b : α) : (if true = true then a else b) = a := rfl
theorem ite_false_z {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

theorem polyDeg_add_le_z : ∀ {s : Nat} (p q : BoolPoly s),
    polyDeg (addPoly p q) ≤ maxNat (polyDeg p) (polyDeg q)
  | _, .const _, .const _ => Nat.le.refl
  | _, .split a0 a1, .split b0 b1 => by
    have h0 := polyDeg_add_le_z a0 b0
    have h1 := polyDeg_add_le_z a1 b1
    cases ha1 : isZero a1 <;> cases hb1 : isZero b1
    · change (if isZero (addPoly a1 b1) then polyDeg (addPoly a0 b0)
              else maxNat (polyDeg (addPoly a0 b0)) (polyDeg (addPoly a1 b1) + 1)) ≤
             maxNat (if isZero a1 then polyDeg a0 else maxNat (polyDeg a0) (polyDeg a1 + 1))
                    (if isZero b1 then polyDeg b0 else maxNat (polyDeg b0) (polyDeg b1 + 1))
      rw [ha1, hb1, ite_false_z, ite_false_z]
      cases hab : isZero (addPoly a1 b1)
      · rw [ite_false_z]
        have h1succ : polyDeg (addPoly a1 b1) + 1 ≤ maxNat (polyDeg a1 + 1) (polyDeg b1 + 1) :=
          Nat.succ_le_succ h1
        exact maxNat_le
          (le_trans_z h0 (maxNat_le (le_trans_z (le_maxNat_left _ _) (le_maxNat_left _ _))
                                    (le_trans_z (le_maxNat_left _ _) (le_maxNat_right _ _))))
          (le_trans_z h1succ
            (maxNat_le (le_trans_z (le_maxNat_right _ _) (le_maxNat_left _ _))
                       (le_trans_z (le_maxNat_right _ _) (le_maxNat_right _ _))))
      · rw [ite_true_z]
        exact le_trans_z h0 (maxNat_le (le_trans_z (le_maxNat_left _ _) (le_maxNat_left _ _))
                                       (le_trans_z (le_maxNat_left _ _) (le_maxNat_right _ _)))
    · have hb1z := isZero_zero_imp_eq_z b1 hb1
      subst hb1z
      change (if isZero (addPoly a1 (zeroPoly _)) then polyDeg (addPoly a0 b0)
              else maxNat (polyDeg (addPoly a0 b0)) (polyDeg (addPoly a1 (zeroPoly _)) + 1)) ≤
             maxNat (if isZero a1 then polyDeg a0 else maxNat (polyDeg a0) (polyDeg a1 + 1))
                    (if isZero (zeroPoly _) then polyDeg b0 else maxNat (polyDeg b0) (polyDeg (zeroPoly _) + 1))
      rw [addPoly_zero_right a1, ha1, isZero_zeroPoly _, ite_false_z, ite_true_z]
      exact maxNat_le
        (le_trans_z h0 (maxNat_le (le_trans_z (le_maxNat_left _ _) (le_maxNat_left _ _))
                                  (le_maxNat_right _ _)))
        (le_trans_z (le_maxNat_right _ _) (le_maxNat_left _ _))
    · have ha1z := isZero_zero_imp_eq_z a1 ha1
      subst ha1z
      change (if isZero (addPoly (zeroPoly _) b1) then polyDeg (addPoly a0 b0)
              else maxNat (polyDeg (addPoly a0 b0)) (polyDeg (addPoly (zeroPoly _) b1) + 1)) ≤
             maxNat (if isZero (zeroPoly _) then polyDeg a0 else maxNat (polyDeg a0) (polyDeg (zeroPoly _) + 1))
                    (if isZero b1 then polyDeg b0 else maxNat (polyDeg b0) (polyDeg b1 + 1))
      rw [addPoly_zero_left b1, hb1, isZero_zeroPoly _, ite_false_z, ite_true_z]
      exact maxNat_le
        (le_trans_z h0 (maxNat_le (le_maxNat_left _ _)
                                  (le_trans_z (le_maxNat_left _ _) (le_maxNat_right _ _))))
        (le_trans_z (le_maxNat_right _ _) (le_maxNat_right _ _))
    · have ha1z := isZero_zero_imp_eq_z a1 ha1
      have hb1z := isZero_zero_imp_eq_z b1 hb1
      subst ha1z; subst hb1z
      change (if isZero (addPoly (zeroPoly _) (zeroPoly _)) then polyDeg (addPoly a0 b0)
              else maxNat (polyDeg (addPoly a0 b0)) (polyDeg (addPoly (zeroPoly _) (zeroPoly _)) + 1)) ≤
             maxNat (if isZero (zeroPoly _) then polyDeg a0 else maxNat (polyDeg a0) (polyDeg (zeroPoly _) + 1))
                    (if isZero (zeroPoly _) then polyDeg b0 else maxNat (polyDeg b0) (polyDeg (zeroPoly _) + 1))
      rw [addPoly_zero_left, isZero_zeroPoly _, ite_true_z]
      exact h0

/-- **Constructive (`axioms = [propext]`, zero `Quot.sound`, zero `Classical.choice`)
    All-`s`, All-`d` Reed-Muller Minimum-Weight Theorem:**
    For EVERY `s, d : Nat` and EVERY nonzero `p : BoolPoly s` with `polyDeg p ≤ d`:
    `pow2 (s - d) ≤ polyWt p`! -/
theorem reed_muller_min_weight_z :
    ∀ {s : Nat} (d : Nat) (p : BoolPoly s),
      isZero p = false → polyDeg p ≤ d → pow2 (s - d) ≤ polyWt p
  | _, _, .const false, hnz, _ => by cases hnz
  | _, d, .const true, _, _ => by
    rw [zero_sub_z d]; exact Nat.le.refl
  | _, d, @BoolPoly.split s p0 p1, hnz, hdeg => by
    change pow2 ((s + 1) - d) ≤ polyWt p0 + polyWt (addPoly p0 p1)
    cases hp1 : isZero p1
    · -- `p1` is nonzero: `polyDeg p1 + 1 ≤ d`, so `d = d' + 1`!
      have hd1 : polyDeg p1 + 1 ≤ d := by
        change (if isZero p1 then polyDeg p0 else maxNat (polyDeg p0) (polyDeg p1 + 1)) ≤ d at hdeg
        rw [hp1, ite_false_z] at hdeg
        exact le_trans_z (le_maxNat_right _ _) hdeg
      have hd0 : polyDeg p0 ≤ d := by
        change (if isZero p1 then polyDeg p0 else maxNat (polyDeg p0) (polyDeg p1 + 1)) ≤ d at hdeg
        rw [hp1, ite_false_z] at hdeg
        exact le_trans_z (le_maxNat_left _ _) hdeg
      cases d with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hd1)
      | succ d' =>
        have hd1' : polyDeg p1 ≤ d' := Nat.le_of_succ_le_succ hd1
        cases hp0 : isZero p0
        · cases hq : isZero (addPoly p0 p1)
          · -- Both `p0` and `p0 + p1` are nonzero, and both have degree `≤ d' + 1`!
            have hqdeg : polyDeg (addPoly p0 p1) ≤ d' + 1 :=
              le_trans_z (polyDeg_add_le_z p0 p1) (maxNat_le hd0 (Nat.le.step hd1'))
            have ih0 := reed_muller_min_weight_z (d' + 1) p0 hp0 hd0
            have ihq := reed_muller_min_weight_z (d' + 1) (addPoly p0 p1) hq hqdeg
            have hsum := add_le_add_z ih0 ihq
            rw [pow2_double_z] at hsum
            have hsubLe : (s + 1) - (d' + 1) ≤ (s - (d' + 1)) + 1 := sub_le_succ_z s (d' + 1)
            exact le_trans_z (pow2_mono_z hsubLe) hsum
          · -- `p0 + p1 = 0`, so `p0 = p1` has degree `≤ d'`!
            have heq : p0 = p1 := addPoly_eq_zero_iff_eq_z p0 p1 hq
            rw [heq, sub_succ_eq_z s d']
            have ih1 := reed_muller_min_weight_z d' p1 hp1 hd1'
            exact le_trans_z ih1 (le_add_right_z _ _)
        · -- `p0 = 0`, so `addPoly p0 p1 = p1` has degree `≤ d'`!
          have hp0z := isZero_zero_imp_eq_z p0 hp0
          subst hp0z
          rw [addPoly_zero_left p1, sub_succ_eq_z s d']
          have ih1 := reed_muller_min_weight_z d' p1 hp1 hd1'
          exact le_trans_z ih1 (add_comm_z (polyWt p1) (polyWt (zeroPoly s)) ▸ le_add_right_z _ _)
    · -- `p1 = 0`: `p0` is nonzero, `addPoly p0 0 = p0`, weight doubles!
      have hp1z := isZero_zero_imp_eq_z p1 hp1
      subst hp1z
      have hp0 : isZero p0 = false := by
        change (isZero p0 && isZero (zeroPoly s)) = false at hnz
        rw [isZero_zeroPoly s] at hnz
        cases h0 : isZero p0
        · rfl
        · rw [h0] at hnz; cases hnz
      have hd0 : polyDeg p0 ≤ d := by
        change (if isZero (zeroPoly s) then polyDeg p0 else maxNat (polyDeg p0) (polyDeg (zeroPoly s) + 1)) ≤ d at hdeg
        rw [isZero_zeroPoly s, ite_true_z] at hdeg
        exact hdeg
      rw [addPoly_zero_right p0]
      have ih0 := reed_muller_min_weight_z d p0 hp0 hd0
      have hsum := add_le_add_z ih0 ih0
      rw [pow2_double_z] at hsum
      exact le_trans_z (pow2_mono_z (sub_le_succ_z s d)) hsum

/-- Constructive tight witness `prod_{i < d} (1 + x_i)` achieving exact `deg = d` and `wt = 2^{s - d}`. -/
def minWeightWitnessPoly : (s : Nat) → Nat → BoolPoly s
  | 0, _ => .const true
  | s + 1, 0 => onePoly (s + 1)
  | s + 1, d + 1 => .split (minWeightWitnessPoly s d) (minWeightWitnessPoly s d)

theorem polyWt_zeroPoly_z : ∀ s : Nat, polyWt (zeroPoly s) = 0
  | 0 => rfl
  | s + 1 => by
    change polyWt (zeroPoly s) + polyWt (addPoly (zeroPoly s) (zeroPoly s)) = 0
    rw [addPoly_zero_left, polyWt_zeroPoly_z s]

theorem polyWt_onePoly_z : ∀ s : Nat, polyWt (onePoly s) = pow2 s
  | 0 => rfl
  | s + 1 => by
    change polyWt (onePoly s) + polyWt (addPoly (onePoly s) (zeroPoly s)) = pow2 (s + 1)
    rw [addPoly_zero_right, polyWt_onePoly_z s, pow2_double_z]

theorem isZero_onePoly_z : ∀ s : Nat, isZero (onePoly s) = false
  | 0 => rfl
  | s + 1 => by
    change (isZero (onePoly s) && isZero (zeroPoly s)) = false
    rw [isZero_onePoly_z s]; rfl

theorem polyDeg_onePoly_z : ∀ s : Nat, polyDeg (onePoly s) = 0
  | 0 => rfl
  | s + 1 => by
    change (if isZero (zeroPoly s) then polyDeg (onePoly s) else _) = 0
    rw [isZero_zeroPoly s, ite_true_z, polyDeg_onePoly_z s]

theorem minWeightWitnessPoly_spec :
    ∀ (s d : Nat), d ≤ s →
      isZero (minWeightWitnessPoly s d) = false ∧
      polyDeg (minWeightWitnessPoly s d) = d ∧
      polyWt (minWeightWitnessPoly s d) = pow2 (s - d)
  | 0, 0, _ => ⟨rfl, rfl, rfl⟩
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | s + 1, 0, _ => ⟨isZero_onePoly_z (s + 1), polyDeg_onePoly_z (s + 1), polyWt_onePoly_z (s + 1)⟩
  | s + 1, d + 1, h => by
    have ⟨hnz, hdeg, hwt⟩ := minWeightWitnessPoly_spec s d (Nat.le_of_succ_le_succ h)
    refine ⟨?_, ?_, ?_⟩
    · change (isZero (minWeightWitnessPoly s d) && isZero (minWeightWitnessPoly s d)) = false
      rw [hnz]; rfl
    · change (if isZero (minWeightWitnessPoly s d) then polyDeg (minWeightWitnessPoly s d)
              else maxNat (polyDeg (minWeightWitnessPoly s d)) (polyDeg (minWeightWitnessPoly s d) + 1)) = d + 1
      rw [hnz, ite_false_z, hdeg]
      have hmax : ∀ k : Nat, maxNat k (k + 1) = k + 1 := by
        intro k; induction k with | zero => rfl | succ j ih => exact congrArg Nat.succ ih
      exact hmax d
    · rw [sub_succ_eq_z s d]
      change polyWt (minWeightWitnessPoly s d) +
             polyWt (addPoly (minWeightWitnessPoly s d) (minWeightWitnessPoly s d)) = pow2 (s - d)
      rw [addPoly_self, polyWt_zeroPoly_z s, hwt]
      rfl

theorem mul_le_cancel_pos_z (a b c : Nat) (h : a * pow2 c ≤ b * pow2 c) : a ≤ b := by
  induction c generalizing a b with
  | zero =>
    have hm1 : ∀ n : Nat, n * 1 = n := by
      intro n; induction n with | zero => rfl | succ k ih => exact congrArg Nat.succ ih
    change a * 1 ≤ b * 1 at h
    rw [hm1 a, hm1 b] at h
    exact h
  | succ k ih =>
    apply ih a b
    have h2 : ∀ n : Nat, n * pow2 (k + 1) = (n * pow2 k) + (n * pow2 k) := by
      intro n
      have hdist : ∀ u v : Nat, n * (u + v) = n * u + n * v := by
        intro u v
        induction v with
        | zero => rfl
        | succ r ihr =>
          change n * (u + r) + n = n * u + (n * r + n)
          rw [ihr, add_assoc_z]
      rw [← pow2_double_z k, hdist]
    rw [h2 a, h2 b] at h
    have hhalf : ∀ x y : Nat, x + x ≤ y + y → x ≤ y := by
      intro x
      induction x with
      | zero => intro _ _; exact Nat.zero_le _
      | succ x' ihx =>
        intro y hxy
        cases y with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (succ_add_z x' (x' + 1) ▸ hxy))
        | succ y' =>
          have h1 : (x' + x') + 2 ≤ (y' + y') + 2 := by
            have e1 : (x' + 1) + (x' + 1) = (x' + x') + 2 := by rw [succ_add_z x' (x' + 1)]; rfl
            have e2 : (y' + 1) + (y' + 1) = (y' + y') + 2 := by rw [succ_add_z y' (y' + 1)]; rfl
            rw [← e1, ← e2]; exact hxy
          exact Nat.succ_le_succ (ihx y' (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h1)))
    exact hhalf (a * pow2 k) (b * pow2 k) h

theorem sub_add_split_z : ∀ {s d r : Nat}, d ≤ r → r ≤ s → (s - d) = (r - d) + (s - r) := by
  intro s d r hdr hrs
  induction d generalizing s r with
  | zero =>
    have hsub0 : ∀ n : Nat, n - 0 = n := fun _ => rfl
    rw [hsub0, hsub0]
    have haddsub : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b := by
      intro a b hab
      induction hab with
      | refl =>
        have hss : ∀ n : Nat, n - n = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ k ih => rw [sub_succ_eq_z k k]; exact ih
        rw [hss a]; rfl
      | step hle ih =>
        rename_i m
        have hstep : (m + 1) - a = (m - a) + 1 := by
          clear ih
          induction a generalizing m with
          | zero => rfl
          | succ j ihj =>
            cases m with
            | zero => exact False.elim (Nat.not_succ_le_zero _ hle)
            | succ m' =>
              rw [sub_succ_eq_z (m' + 1) j, sub_succ_eq_z m' j]
              exact ihj (Nat.le_of_succ_le_succ hle)
        rw [hstep]
        exact congrArg Nat.succ ih
    exact Eq.symm (haddsub hrs)
  | succ d' ih =>
    cases r with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hdr)
    | succ r' =>
      cases s with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hrs)
      | succ s' =>
        rw [sub_succ_eq_z s' d', sub_succ_eq_z r' d', sub_succ_eq_z s' r']
        exact ih (Nat.le_of_succ_le_succ hdr) (Nat.le_of_succ_le_succ hrs)

/-- **Constructive (`axioms = [propext]`, zero `Quot.sound`, zero `Classical.choice`)
    Reed-Muller Minimum-Weight, Conditional Narrow-Regime Seam-1B Bound, & `substSmall` Inequality:**
    1. Constructive all-`s`, all-`d` Reed-Muller minimum-weight theorem `2^{s - d} <= wt(p)`.
    2. Constructive tight witness `minWeightWitnessPoly s d` achieving exact `wt = 2^{s - d}`.
    3. Conditional Narrow-Regime Seam-1B Weight Bound: conditional on nonzero `h : BoolPoly s'`
       of degree `<= d'`, arity gap `d' + Delta <= r' <= s'`, and `polyWt h <= M * 2^{s' - r'}`,
       we have `2^Delta <= M`.
    4. Elementary `substSmall` Arithmetic Recursion Inequality: for all `d >= 1, e_s >= 1, r_min >= 1`,
       `r_min <= d + (r_min - 1) * e_s`. -/
theorem theorem4_constructive_reed_muller_seam1b_and_recursion :
    (∀ (s d : Nat) (p : BoolPoly s), isZero p = false → polyDeg p ≤ d → pow2 (s - d) ≤ polyWt p) ∧
    (∀ s d : Nat, d ≤ s →
      isZero (minWeightWitnessPoly s d) = false ∧
      polyDeg (minWeightWitnessPoly s d) = d ∧
      polyWt (minWeightWitnessPoly s d) = pow2 (s - d)) ∧
    (∀ (s' d' r' Δ M : Nat) (h : BoolPoly s'),
      isZero h = false → polyDeg h ≤ d' →
      d' + Δ ≤ r' → r' ≤ s' →
      polyWt h ≤ M * pow2 (s' - r') →
      pow2 Δ ≤ M) ∧
    (∀ d e_s r_min : Nat, 1 ≤ d → 1 ≤ e_s → 1 ≤ r_min →
      r_min ≤ d + (r_min - 1) * e_s) := by
  refine ⟨fun _ d p hnz hdeg => reed_muller_min_weight_z d p hnz hdeg,
          minWeightWitnessPoly_spec, ?_, ?_⟩
  · intro s' d' r' Δ M h hnz hdeg hdr hrs hwt
    have hrm := reed_muller_min_weight_z d' h hnz hdeg
    have hcomb := le_trans_z hrm hwt
    have hd_le_r : d' ≤ r' := le_trans_z (le_add_right_z d' Δ) hdr
    have hsplit : s' - d' = (r' - d') + (s' - r') := sub_add_split_z hd_le_r hrs
    rw [hsplit, pow2_add_z] at hcomb
    have hMge : pow2 (r' - d') ≤ M := mul_le_cancel_pos_z (pow2 (r' - d')) M (s' - r') hcomb
    have hΔle : Δ ≤ r' - d' := by
      have h1 : d' + Δ ≤ d' + (r' - d') := by
        have hsub : d' + (r' - d') = r' := Eq.symm (sub_add_split_z (Nat.zero_le d') hd_le_r)
        rw [hsub]; exact hdr
      exact le_of_add_le_add_left_z h1
    exact le_trans_z (pow2_mono_z hΔle) hMge
  · intro d e_s r_min hd he hr
    cases r_min with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hr)
    | succ k =>
      change k + 1 ≤ d + k * e_s
      have hk1 : k * 1 ≤ k * e_s := mul_le_mul_z Nat.le.refl he
      have hm1 : ∀ n : Nat, n * 1 = n := by
        intro n; induction n with | zero => rfl | succ j ih => exact congrArg Nat.succ ih
      rw [hm1 k] at hk1
      have hsum := add_le_add_z hd hk1
      exact add_comm_z 1 k ▸ hsum

/-- **Strictly Pure-Kernel (`axioms = []`) Quantified Seam-1B Weight Cancellation & `substSmall` Inequality:**
    Pure kernel-constructive quantified arithmetic core with ZERO axioms (no `propext`, no `Quot.sound`,
    no `Classical.choice`). -/
theorem theorem4_zero_axiom_seam1b_arithmetic_and_recursion :
    (∀ s' d' r' Δ M : Nat,
      d' + Δ ≤ r' → r' ≤ s' →
      pow2 (s' - d') ≤ M * pow2 (s' - r') →
      pow2 Δ ≤ M) ∧
    (∀ d e_s r_min : Nat, 1 ≤ d → 1 ≤ e_s → 1 ≤ r_min →
      r_min ≤ d + (r_min - 1) * e_s) := by
  refine ⟨?_, ?_⟩
  · intro s' d' r' Δ M hdr hrs hcomb
    have hd_le_r : d' ≤ r' := le_trans_z (le_add_right_z d' Δ) hdr
    have hsplit : s' - d' = (r' - d') + (s' - r') := sub_add_split_z hd_le_r hrs
    rw [hsplit, pow2_add_z] at hcomb
    have hMge : pow2 (r' - d') ≤ M := mul_le_cancel_pos_z (pow2 (r' - d')) M (s' - r') hcomb
    have hΔle : Δ ≤ r' - d' := by
      have h1 : d' + Δ ≤ d' + (r' - d') := by
        have hsub : d' + (r' - d') = r' := Eq.symm (sub_add_split_z (Nat.zero_le d') hd_le_r)
        rw [hsub]; exact hdr
      exact le_of_add_le_add_left_z h1
    exact le_trans_z (pow2_mono_z hΔle) hMge
  · intro d e_s r_min hd he hr
    cases r_min with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hr)
    | succ k =>
      change k + 1 ≤ d + k * e_s
      have hk1 : k * 1 ≤ k * e_s := mul_le_mul_z Nat.le.refl he
      have hm1 : ∀ n : Nat, n * 1 = n := by
        intro n; induction n with | zero => rfl | succ j ih => exact congrArg Nat.succ ih
      rw [hm1 k] at hk1
      have hsum := add_le_add_z hd hk1
      exact add_comm_z 1 k ▸ hsum

/-- **Strictly Pure-Kernel (`axioms = []`) Finite Witness Ledger:**
    Pure kernel reflexivity (`rfl`) certifying concrete finite boundary witnesses
    (explicitly finite arithmetic checks, never presented as asymptotic proofs). -/
def finiteWitnessLedger : Bool :=
  (4 * 2000 * fallFact 6 3 <= fallFact (1000 - 6 + 3) 3) &&
  (annEvenDim 1 1 == 2) && (annOddDim 1 1 == 0) &&
  (annEvenDim 2 2 == 5) && (annOddDim 2 2 == 1) &&
  (annEvenDim 3 3 == 15) && (annOddDim 3 3 == 7) &&
  (annEvenDim 3 4 == 29) && (annOddDim 3 4 == 21) &&
  (annEvenDim 4 3 == 9) && (annOddDim 4 3 == 9) &&
  (annEvenDim 4 4 == 52) && (annOddDim 4 4 == 36) &&
  (dummyLift (annEvenDim 2) 2 3 == 19) && (dummyLift (annOddDim 2) 2 3 == 7) &&
  (dummyLift (annEvenDim 3) 2 4 == 60) && (dummyLift (annOddDim 3) 2 4 == 36) &&
  (pow2 (10 - 2) == 256)

theorem theorem4_zero_axiom_finite_witness_ledger :
    finiteWitnessLedger = true ∧
    annEvenDim 4 3 = 9 ∧
    annOddDim 4 3 = 9 ∧
    annEvenDim 4 4 = 52 ∧
    annOddDim 4 4 = 36 ∧
    dummyLift (annEvenDim 2) 2 3 = 19 ∧
    dummyLift (annOddDim 2) 2 3 = 7 ∧
    dummyLift (annEvenDim 3) 2 4 = 60 ∧
    dummyLift (annOddDim 3) 2 4 = 36 ∧
    pow2 8 = 256 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ENSCount3
