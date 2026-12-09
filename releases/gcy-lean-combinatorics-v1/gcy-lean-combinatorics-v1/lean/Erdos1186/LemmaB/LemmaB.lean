/-
Erdős #1186, k = 4: Lemma B (window minima → δ₄ lower bound), Sonny's route.
Definitions `monoCount`, `minMonoCount`, `δ` copied verbatim from formal-conjectures (veljjanoski, commit c83a94d),
attributes dropped; see DEFS-DIFF.txt. Upstream formalizers: Carlos Toledo (idea), Snively (formalization).
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter Finset

namespace Erdos1186

def monoCount (k n : ℕ) (c : ℕ → Bool) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1).card

noncomputable def minMonoCount (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ c : ℕ → Bool, monoCount k n c = m}

noncomputable def δ (k : ℕ) : ℝ :=
  atTop.liminf (fun n : ℕ ↦ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2)

theorem minMonoCount_le (k n : ℕ) (c : ℕ → Bool) : minMonoCount k n ≤ monoCount k n c :=
  Nat.sInf_le ⟨c, rfl⟩

namespace LemmaB

/-- Certificate data. Weights `ρ_k = R k / D` in the paper are scaled to integers, so `A / B` here is
`1 / (Kcov · D)`. Steps are `s = s' + 1` for `s' < S`. -/
structure Data where
  m : ℕ
  K : ℕ
  W : ℕ → ℕ → ℕ
  R : ℕ → ℕ
  t : ℕ → ℕ
  A : ℕ
  B : ℕ

variable (D : Data)

def Data.S : ℕ := (D.m - 1) / 3
def Data.Q : ℕ := D.K * (D.m - 1)

/-- Monochromatic step-`s` 4-APs in the window `x 0, …, x (m-1)`. -/
def stepMono (m s : ℕ) (x : ℕ → Bool) : ℕ :=
  ((range (m - 3 * s)).filter fun i => ∀ j : ℕ, j < 4 → x (i + j * s) = x i).card

/-- `lo n k = ⌊k n / Q⌋`; bin `k` holds the differences `d` in `(lo n k, lo n (k+1)]`. -/
def Data.lo (n k : ℕ) : ℕ := k * n / D.Q

/-- Windows `(d, a)` of bin `k`: `a ≥ 1`, `a + (m-1) d ≤ n`. -/
def Data.win (n k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc (D.lo n k) (D.lo n (k + 1))).sigma fun d => Icc 1 (n - (D.m - 1) * d)

/-- Half-open polygon `(s,i,k)`: `(b/n, e/n)` with `s e_k < e/n ≤ s e_{k+1}`,
`i (e/n) / s ≤ b/n`, `b/n ≤ 1 - (m-1-i) (e/n) / s`; written without division (homogeneous in `(b,e,n)`). -/
def Data.InPoly (b e n k s i : ℕ) : Prop :=
  s * k * n < e * D.Q ∧ e * D.Q ≤ s * (k + 1) * n ∧ i * e ≤ s * b ∧ s * b + (D.m - 1 - i) * e ≤ s * n

instance (b e n k s i : ℕ) : Decidable (D.InPoly b e n k s i) := by
  unfold Data.InPoly; infer_instance

/-- Coverage of the point `(b/n, e/n)`, scaled by the integer weights. -/
def Data.cov (b e n : ℕ) : ℕ :=
  ∑ k ∈ range D.K, ∑ s' ∈ range D.S, ∑ i ∈ range (D.m - 3 * (s' + 1)),
    if D.InPoly b e n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0

/-- Window-minimum hypothesis: every colouring of an `m`-window has weighted count at least `t k`. -/
def Data.WindowMin : Prop :=
  ∀ k < D.K, ∀ x : ℕ → Bool, D.t k ≤ ∑ s' ∈ range D.S, D.W k (s' + 1) * stepMono D.m (s' + 1) x

/-- Coverage hypothesis, at every point with `e, n > 0`. -/
def Data.CovBound : Prop := ∀ b e n : ℕ, 0 < e → 0 < n → D.cov b e n * D.A ≤ D.B

/-- The monochromatic `k`-APs of `[n]`: the filtered set inside `monoCount k`, same text. -/
def msetK (k n : ℕ) (c : ℕ → Bool) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1

/-- The monochromatic 4-APs of `[n]`, as in `monoCount 4`. Stated through `msetK` so the
decidability instance is the one `monoCount` elaborates with (a literal `4` fails to synthesize). -/
def mset (n : ℕ) (c : ℕ → Bool) : Finset (ℕ × ℕ) := msetK 4 n c

theorem mset_card (n : ℕ) (c : ℕ → Bool) : (mset n c).card = monoCount 4 n c := rfl

theorem Data.S_three_le (s' : ℕ) (hs' : s' < D.S) : 3 * (s' + 1) ≤ D.m - 1 := by
  unfold Data.S at hs'; omega

theorem Data.d_le (n k : ℕ) (h : 0 < D.Q) (hk : k < D.K) (d : ℕ) (hd : d ≤ D.lo n (k + 1))
    (hK : 0 < D.K) : (D.m - 1) * d ≤ n := by
  have h1 : d * D.Q ≤ (k + 1) * n := (Nat.le_div_iff_mul_le h).mp hd
  have h2 : (k + 1) * n ≤ D.K * n := Nat.mul_le_mul_right n hk
  have h3 : D.K * ((D.m - 1) * d) ≤ D.K * n := by
    calc D.K * ((D.m - 1) * d) = d * D.Q := by unfold Data.Q; ring
      _ ≤ _ := h1.trans h2
  exact Nat.le_of_mul_le_mul_left h3 hK

/-- Windows of bin `k` whose step-`s` 4-AP at offset `i` is monochromatic. -/
def Data.winMono (c : ℕ → Bool) (n k s i : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (D.win n k).filter fun p : (Σ _ : ℕ, ℕ) => ∀ j : ℕ, j < 4 →
    c (p.2 + (i + j * s) * p.1) = c (p.2 + i * p.1)

/-- Windows of a fixed `(k,s,i)` inject into the 4-APs of `[n]` lying in the polygon. -/
theorem Data.card_step_le (c : ℕ → Bool) (n k s i : ℕ) (hQ : 0 < D.Q) (hK : 0 < D.K) (hk : k < D.K)
    (hs : 0 < s) (hi : i + 3 * s ≤ D.m - 1) :
    (((D.win n k).filter fun p : (Σ _ : ℕ, ℕ) => ∀ j : ℕ, j < 4 →
        c (p.2 + (i + j * s) * p.1) = c (p.2 + i * p.1)).card)
      ≤ ((mset n c).filter fun P : ℕ × ℕ => D.InPoly P.1 P.2 n k s i).card := by
  apply Finset.card_le_card_of_injOn (fun p : (Σ _ : ℕ, ℕ) => ((p.2 + i * p.1, s * p.1) : ℕ × ℕ))
  · intro p hp
    have hp' := Finset.mem_coe.mp hp
    rw [Finset.mem_filter] at hp'
    obtain ⟨hw, hmono⟩ := hp'
    unfold Data.win at hw
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hw
    obtain ⟨⟨hd1, hd2⟩, ha1, ha2⟩ := hw
    have hdn : (D.m - 1) * p.1 ≤ n := D.d_le n k hQ hk p.1 hd2 hK
    have hdpos : 0 < p.1 := by omega
    have ha3 : p.2 + (D.m - 1) * p.1 ≤ n := by omega
    have hmul : i * p.1 + 3 * (s * p.1) ≤ (D.m - 1) * p.1 := by
      calc i * p.1 + 3 * (s * p.1) = (i + 3 * s) * p.1 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hi
    have hsd : 1 ≤ s * p.1 := Nat.mul_pos hs hdpos
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · unfold mset msetK
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨⟨by simp only; omega, by simp only; omega⟩, ?_, ?_⟩, ?_, ?_⟩
      · simp only; omega
      · simp only; omega
      · simp only; omega
      · intro j hj
        have := hmono j hj
        simp only
        rw [← this]
        congr 1
        ring
    · unfold Data.InPoly
      have h1 : D.lo n k * D.Q ≤ k * n := Nat.div_mul_le_self _ _
      have h2 : k * n < p.1 * D.Q := by
        have : k * n / D.Q < p.1 := hd1
        exact (Nat.div_lt_iff_lt_mul hQ).mp this
      have h3 : p.1 * D.Q ≤ (k + 1) * n := (Nat.le_div_iff_mul_le hQ).mp hd2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only
        calc s * k * n = s * (k * n) := by ring
          _ < s * (p.1 * D.Q) := Nat.mul_lt_mul_of_pos_left h2 hs
          _ = s * p.1 * D.Q := by ring
      · simp only
        calc s * p.1 * D.Q = s * (p.1 * D.Q) := by ring
          _ ≤ s * ((k + 1) * n) := Nat.mul_le_mul_left _ h3
          _ = s * (k + 1) * n := by ring
      · simp only
        calc i * (s * p.1) = s * (i * p.1) := by ring
          _ ≤ s * (p.2 + i * p.1) := Nat.mul_le_mul_left _ (by omega)
      · simp only
        have hi' : i ≤ D.m - 1 := by omega
        have heq : (D.m - 1 - i) * p.1 + i * p.1 = (D.m - 1) * p.1 := by
          rw [← Nat.add_mul]; congr 1; omega
        calc s * (p.2 + i * p.1) + (D.m - 1 - i) * (s * p.1)
            = s * (p.2 + ((D.m - 1 - i) * p.1 + i * p.1)) := by ring
          _ = s * (p.2 + (D.m - 1) * p.1) := by rw [heq]
          _ ≤ s * n := Nat.mul_le_mul_left _ ha3
  · intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    rw [Finset.mem_filter] at hp' hq'
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    have hd : p.1 = q.1 := Nat.eq_of_mul_eq_mul_left hs h2
    have ha : p.2 = q.2 := by rw [hd] at h1; omega
    cases p; cases q; simp_all

/-- The exact finite-`n` inequality `LOW ≤ HIGH` (no error term). -/
theorem finite_ineq (hK : 0 < D.K) (hm : 4 ≤ D.m) (hT : D.WindowMin) (hC : D.CovBound)
    (n : ℕ) (hn : 0 < n) (c : ℕ → Bool) :
    (∑ k ∈ range D.K, D.R k * D.t k * (D.win n k).card) * D.A ≤ D.B * monoCount 4 n c := by
  have hQ : 0 < D.Q := by
    unfold Data.Q; exact Nat.mul_pos hK (by omega)
  set M := mset n c with hM
  -- LOW ≤ MID
  have step1 : ∀ k ∈ range D.K, D.R k * D.t k * (D.win n k).card ≤
      ∑ s' ∈ range D.S, ∑ i ∈ range (D.m - 3 * (s' + 1)),
        D.R k * D.W k (s' + 1) *
          (D.winMono c n k (s' + 1) i).card := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h1 : D.t k * (D.win n k).card ≤
        ∑ p ∈ D.win n k, ∑ s' ∈ range D.S,
          D.W k (s' + 1) * stepMono D.m (s' + 1) (fun j => c (p.2 + j * p.1)) := by
      calc D.t k * (D.win n k).card = ∑ _p ∈ D.win n k, D.t k := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun p _ => hT k hk' _
    calc D.R k * D.t k * (D.win n k).card
        = D.R k * (D.t k * (D.win n k).card) := by ring
      _ ≤ D.R k * ∑ p ∈ D.win n k, ∑ s' ∈ range D.S,
          D.W k (s' + 1) * stepMono D.m (s' + 1) (fun j => c (p.2 + j * p.1)) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := by
          simp only [stepMono, Data.winMono, Finset.card_filter, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
          ring
  -- MID ≤ Σ_P cov
  have step2 : ∀ k ∈ range D.K, ∀ s' ∈ range D.S, ∀ i ∈ range (D.m - 3 * (s' + 1)),
      D.R k * D.W k (s' + 1) *
          (D.winMono c n k (s' + 1) i).card ≤
        ∑ P ∈ M, if D.InPoly P.1 P.2 n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0 := by
    intro k hk s' hs' i hi
    have hk' := Finset.mem_range.mp hk
    have hs := Finset.mem_range.mp hs'
    have hi' := Finset.mem_range.mp hi
    have h3 := D.S_three_le s' hs
    have hb := D.card_step_le c n k (s' + 1) i hQ hK hk' (by omega) (by omega)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_left (D.R k * D.W k (s' + 1)) hb).trans_eq (mul_comm _ _)
  -- Σ_P cov ≤ (B/A) |M|
  have hsum : (∑ k ∈ range D.K, D.R k * D.t k * (D.win n k).card) ≤ ∑ P ∈ M, D.cov P.1 P.2 n := by
    calc _ ≤ ∑ k ∈ range D.K, ∑ s' ∈ range D.S, ∑ i ∈ range (D.m - 3 * (s' + 1)),
            D.R k * D.W k (s' + 1) *
              (D.winMono c n k (s' + 1) i).card :=
          Finset.sum_le_sum step1
      _ ≤ ∑ k ∈ range D.K, ∑ s' ∈ range D.S, ∑ i ∈ range (D.m - 3 * (s' + 1)),
            ∑ P ∈ M, (if D.InPoly P.1 P.2 n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun s' hs' =>
            Finset.sum_le_sum fun i hi => step2 k hk s' hs' i hi
      _ = ∑ k ∈ range D.K, ∑ s' ∈ range D.S, ∑ P ∈ M, ∑ i ∈ range (D.m - 3 * (s' + 1)),
            (if D.InPoly P.1 P.2 n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm
      _ = ∑ k ∈ range D.K, ∑ P ∈ M, ∑ s' ∈ range D.S, ∑ i ∈ range (D.m - 3 * (s' + 1)),
            (if D.InPoly P.1 P.2 n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ P ∈ M, D.cov P.1 P.2 n := by
          unfold Data.cov
          exact Finset.sum_comm
  have hM2 : ∀ P ∈ M, D.cov P.1 P.2 n * D.A ≤ D.B := by
    intro P hP
    rw [hM] at hP
    unfold mset msetK at hP
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hP
    exact hC P.1 P.2 n (by omega) hn
  calc (∑ k ∈ range D.K, D.R k * D.t k * (D.win n k).card) * D.A
      ≤ (∑ P ∈ M, D.cov P.1 P.2 n) * D.A := Nat.mul_le_mul_right _ hsum
    _ = ∑ P ∈ M, D.cov P.1 P.2 n * D.A := Finset.sum_mul _ _ _
    _ ≤ ∑ _P ∈ M, D.B := Finset.sum_le_sum hM2
    _ = D.B * monoCount 4 n c := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hM, mset_card]

/-! ### Window count -/

theorem sum_Ioc_lin (a b : ℚ) (L U : ℕ) (h : L ≤ U) :
    ∑ d ∈ Ioc L U, (a - b * (d : ℚ)) =
      ((U : ℚ) - L) * a - b * ((U : ℚ) * (U + 1) - L * (L + 1)) / 2 := by
  induction U, h using Nat.le_induction with
  | base => simp
  | succ U hU ih =>
      rw [Finset.sum_Ioc_succ_top hU, ih]
      push_cast
      ring

/-- `Z k`, closed form of `∫_{e_k}^{e_{k+1}} (1 - (m-1) x) dx` (see `Z_eq_integral`). -/
def Data.Z (k : ℕ) : ℚ :=
  (((k : ℚ) + 1) / D.Q - k / D.Q) - ((D.m : ℚ) - 1) / 2 * ((((k : ℚ) + 1) / D.Q) ^ 2 - ((k : ℚ) / D.Q) ^ 2)

theorem count_alg (n B x y U L c : ℚ) (hn : 0 ≤ n) (hB : 0 ≤ B) (hL0 : 0 ≤ L) (hU0 : 0 ≤ U)
    (hUx : U ≤ x) (hxU : x - U ≤ 1) (hLy : L ≤ y) (hyL : y - L ≤ 1) (hyx : y ≤ x) (hBx : B * x ≤ n)
    (hc : B * (x - y) / 2 + n ≤ c) :
    ((x - y) * n - B / 2 * (x ^ 2 - y ^ 2)) - c - B / 2 ≤
      (U - L) * n - B * (U * (U + 1) - L * (L + 1)) / 2 := by
  have h1 : (x - U) * (n - B * (x + U) / 2) ≤ n := by
    have hnn : n - B * (x + U) / 2 ≤ n := by nlinarith [mul_nonneg hB (by linarith : 0 ≤ x + U)]
    have h0 : 0 ≤ n - B * (x + U) / 2 := by nlinarith [mul_le_mul_of_nonneg_left hUx hB]
    have hxU0 : 0 ≤ x - U := by linarith
    calc (x - U) * (n - B * (x + U) / 2) ≤ 1 * (n - B * (x + U) / 2) :=
          mul_le_mul_of_nonneg_right hxU h0
      _ ≤ n := by linarith
  have h2 : 0 ≤ (y - L) * (n - B * (y + L) / 2) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hLy hB, mul_le_mul_of_nonneg_left hyx hB]
  have h3 : U - L ≤ x - y + 1 := by linarith
  have h4 : B / 2 * (U - L) ≤ B / 2 * (x - y + 1) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have key : (U - L) * n - B * (U * (U + 1) - L * (L + 1)) / 2 -
      (((x - y) * n - B / 2 * (x ^ 2 - y ^ 2))) =
      -((x - U) * (n - B * (x + U) / 2)) + (y - L) * (n - B * (y + L) / 2) - B / 2 * (U - L) := by ring
  nlinarith

theorem card_win_ge (hK : 0 < D.K) (hm : 4 ≤ D.m) (n k : ℕ) (hk : k < D.K) :
    (n : ℚ) ^ 2 * D.Z k - (1 + 1 / (2 * (D.K : ℚ))) * n - ((D.m : ℚ) - 1) / 2
      ≤ ((D.win n k).card : ℚ) := by
  have hQ : 0 < D.Q := by unfold Data.Q; exact Nat.mul_pos hK (by omega)
  have hLU : D.lo n k ≤ D.lo n (k + 1) := by
    unfold Data.lo
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  have hcard : ((D.win n k).card : ℚ) =
      ∑ d ∈ Ioc (D.lo n k) (D.lo n (k + 1)), ((n : ℚ) - ((D.m : ℚ) - 1) * (d : ℚ)) := by
    unfold Data.win
    rw [Finset.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd2 := (Finset.mem_Ioc.mp hd).2
    have hle : (D.m - 1) * d ≤ n := D.d_le n k hQ hk d hd2 hK
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Nat.cast_sub hle]
    push_cast [Nat.cast_sub (by omega : 1 ≤ D.m)]
    ring
  rw [hcard, sum_Ioc_lin _ _ _ _ hLU]
  have hQq : (0 : ℚ) < D.Q := by exact_mod_cast hQ
  have hKq : (0 : ℚ) < D.K := by exact_mod_cast hK
  have hBq : (0 : ℚ) < (D.m : ℚ) - 1 := by
    have : (4 : ℚ) ≤ D.m := by exact_mod_cast hm
    linarith
  have hQeq : (D.Q : ℚ) = D.K * ((D.m : ℚ) - 1) := by
    unfold Data.Q; push_cast [Nat.cast_sub (by omega : 1 ≤ D.m)]; ring
  set U : ℚ := (D.lo n (k + 1) : ℚ) with hU
  set L : ℚ := (D.lo n k : ℚ) with hL
  set x : ℚ := ((k : ℚ) + 1) * n / D.Q with hx
  set y : ℚ := (k : ℚ) * n / D.Q with hy
  have floor_bd : ∀ j : ℕ, (D.lo n j : ℚ) ≤ (j : ℚ) * n / D.Q ∧
      (j : ℚ) * n / D.Q - (D.lo n j : ℚ) ≤ 1 := by
    intro j
    unfold Data.lo
    constructor
    · rw [le_div_iff₀ hQq]
      exact_mod_cast Nat.div_mul_le_self (j * n) D.Q
    · have h1 : j * n < (j * n / D.Q + 1) * D.Q := by
        have := Nat.lt_succ_self (j * n / D.Q)
        exact (Nat.div_lt_iff_lt_mul hQ).mp this
      have h2 : (j : ℚ) * n < ((j * n / D.Q : ℕ) + 1) * D.Q := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ hQq]
      linarith
  have hb1 := floor_bd k
  have hb2 := floor_bd (k + 1)
  push_cast at hb2
  have hnq : (0 : ℚ) ≤ n := by positivity
  have hkq : (0 : ℚ) ≤ k := by positivity
  have hkKq : (k : ℚ) + 1 ≤ D.K := by exact_mod_cast hk
  have hxy : x - y = n / D.Q := by rw [hx, hy]; field_simp; ring
  have hBx : ((D.m : ℚ) - 1) * x ≤ n := by
    have : x = ((k : ℚ) + 1) * n / (D.K * ((D.m : ℚ) - 1)) := by rw [hx, hQeq]
    rw [this]
    have hne : (D.m : ℚ) - 1 ≠ 0 := ne_of_gt hBq
    have : ((D.m : ℚ) - 1) * (((k : ℚ) + 1) * n / (D.K * ((D.m : ℚ) - 1))) =
        ((k : ℚ) + 1) * n / D.K := by field_simp
    rw [this, div_le_iff₀ hKq]
    nlinarith
  have hZ : (n : ℚ) ^ 2 * D.Z k =
      (x - y) * n - ((D.m : ℚ) - 1) / 2 * (x ^ 2 - y ^ 2) := by
    unfold Data.Z; rw [hx, hy]; field_simp
  have hc : ((D.m : ℚ) - 1) * (x - y) / 2 + n ≤ (1 + 1 / (2 * (D.K : ℚ))) * n := by
    have : ((D.m : ℚ) - 1) * (x - y) = n / D.K := by
      rw [hxy, hQeq]; field_simp
    rw [this]
    have : (n : ℚ) / D.K / 2 + n = (1 + 1 / (2 * (D.K : ℚ))) * n := by field_simp; ring
    linarith
  have hyx : y ≤ x := by
    rw [hx, hy]
    apply div_le_div_of_nonneg_right _ hQq.le
    nlinarith
  have hU0 : (0 : ℚ) ≤ U := by positivity
  have hL0 : (0 : ℚ) ≤ L := by positivity
  have := count_alg (n : ℚ) ((D.m : ℚ) - 1) x y U L _ hnq hBq.le hL0 hU0 hb2.1 hb2.2 hb1.1 hb1.2 hyx hBx hc
  linarith [this, hZ]

/-! ### Upper bound and limit -/

theorem monoCount_le_sq (n : ℕ) (c : ℕ → Bool) : monoCount 4 n c ≤ n ^ 2 := by
  unfold monoCount
  calc _ ≤ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n ^ 2 := by rw [Finset.card_product, Nat.card_Icc]; simp [pow_two]

theorem exists_min (n : ℕ) : ∃ c : ℕ → Bool, monoCount 4 n c = minMonoCount 4 n :=
  Nat.sInf_mem (s := {m : ℕ | ∃ c : ℕ → Bool, monoCount 4 n c = m}) ⟨_, ⟨fun _ => true, rfl⟩⟩

/-- **Lemma B** in integer-weight form. `V / (B/A)` is the certified constant. -/
theorem lemmaB (hK : 0 < D.K) (hm : 4 ≤ D.m) (hA : 0 < D.A) (hB : 0 < D.B)
    (hT : D.WindowMin) (hC : D.CovBound) :
    (((∑ k ∈ range D.K, ((D.R k * D.t k : ℕ) : ℚ) * D.Z k) * D.A / D.B : ℚ) : ℝ) ≤ δ 4 := by
  set V : ℚ := ∑ k ∈ range D.K, ((D.R k * D.t k : ℕ) : ℚ) * D.Z k with hV
  set T : ℚ := ∑ k ∈ range D.K, ((D.R k * D.t k : ℕ) : ℚ) with hTs
  set cc : ℚ := 1 + 1 / (2 * (D.K : ℚ)) with hcc
  set E : ℚ := ((D.m : ℚ) - 1) / 2 with hE
  have hAq : (0 : ℚ) < D.A := by exact_mod_cast hA
  have hBq : (0 : ℚ) < D.B := by exact_mod_cast hB
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hcc0 : 0 ≤ cc := by positivity
  have hE0 : 0 ≤ E := by
    have : (4 : ℚ) ≤ D.m := by exact_mod_cast hm
    rw [hE]; linarith
  -- finite `n` bound in ℚ
  have fin : ∀ n : ℕ, 0 < n →
      V * D.A / D.B - T * (cc + E) * D.A / D.B / n ≤ (minMonoCount 4 n : ℚ) / (n : ℚ) ^ 2 := by
    intro n hn
    obtain ⟨c, hc⟩ := exists_min n
    have h := finite_ineq D hK hm hT hC n hn c
    rw [hc] at h
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have h1 : (n : ℚ) ≥ 1 := by exact_mod_cast hn
    have h' : (∑ k ∈ range D.K, ((D.R k * D.t k : ℕ) : ℚ) * ((D.win n k).card : ℚ)) * D.A ≤
        D.B * minMonoCount 4 n := by
      have : ((∑ k ∈ range D.K, D.R k * D.t k * (D.win n k).card) * D.A : ℕ) ≤
          (D.B * minMonoCount 4 n : ℕ) := h
      exact_mod_cast this
    have hlow : (n : ℚ) ^ 2 * V - T * (cc * n + E) ≤
        ∑ k ∈ range D.K, ((D.R k * D.t k : ℕ) : ℚ) * ((D.win n k).card : ℚ) := by
      have : (n : ℚ) ^ 2 * V - T * (cc * n + E) =
          ∑ k ∈ range D.K, ((D.R k * D.t k : ℕ) : ℚ) * ((n : ℚ) ^ 2 * D.Z k - cc * n - E) := by
        rw [hV, hTs, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [this]
      exact Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (card_win_ge D hK hm n k (Finset.mem_range.mp hk)) (by positivity)
    have hE1 : E ≤ E * n := by nlinarith
    have hlow2 : (n : ℚ) ^ 2 * V - T * (cc + E) * n ≤
        ∑ k ∈ range D.K, ((D.R k * D.t k : ℕ) : ℚ) * ((D.win n k).card : ℚ) := by
      have : T * (cc * n + E) ≤ T * (cc + E) * n := by nlinarith [mul_le_mul_of_nonneg_left hE1 hT0]
      linarith
    have hfinal : ((n : ℚ) ^ 2 * V - T * (cc + E) * n) * D.A ≤ D.B * minMonoCount 4 n :=
      (mul_le_mul_of_nonneg_right hlow2 hAq.le).trans h'
    rw [le_div_iff₀ (by positivity)]
    have e1 : (V * D.A / D.B - T * (cc + E) * D.A / D.B / n) * (n : ℚ) ^ 2 =
        ((n : ℚ) ^ 2 * V - T * (cc + E) * n) * D.A / D.B := by field_simp
    rw [e1, div_le_iff₀ hBq]
    linarith
  set B0 : ℝ := ((V * D.A / D.B : ℚ) : ℝ)
  set G : ℝ := ((T * (cc + E) * D.A / D.B : ℚ) : ℝ)
  have hlim : Tendsto (fun n : ℕ => B0 - G / (n : ℝ)) atTop (nhds B0) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat G)
  have hev : ∀ᶠ n : ℕ in atTop, B0 - G / (n : ℝ) ≤ (minMonoCount 4 n : ℝ) / (n : ℝ) ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have := fin n hn
    have hr : ((V * D.A / D.B - T * (cc + E) * D.A / D.B / n : ℚ) : ℝ) ≤
        (((minMonoCount 4 n : ℚ) / (n : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at hr
    simpa [B0, G] using hr
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (minMonoCount 4 n : ℝ) / (n : ℝ) ^ 2) := by
    refine isBoundedUnder_of ⟨1, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnr : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [div_le_one hnr]
      have h1 : minMonoCount 4 n ≤ n ^ 2 :=
        (minMonoCount_le 4 n (fun _ => true)).trans (monoCount_le_sq n _)
      exact_mod_cast h1
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => (minMonoCount 4 n : ℝ) / (n : ℝ) ^ 2) := hbdd.isCoboundedUnder_ge
  have hbelow : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => B0 - G / (n : ℝ)) :=
    hlim.isBoundedUnder_ge
  unfold δ
  calc B0 = liminf (fun n : ℕ => B0 - G / (n : ℝ)) atTop := hlim.liminf_eq.symm
    _ ≤ _ := liminf_le_liminf hev hbelow hcobdd

end LemmaB
end Erdos1186
