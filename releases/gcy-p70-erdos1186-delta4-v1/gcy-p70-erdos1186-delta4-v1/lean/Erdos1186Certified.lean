/-
  Erdos1186Certified.lean
  Standalone zero-Mathlib Lean 4.34.1 formal core for Erdős Problem #1186
  (k = 4 Van der Waerden density δ₄ lower bound via Lemma B, degree-≤ 3 obstacle,
  cyclic colorings, and k = 3 Parrilo–Robertson–Saracino Aut(A) = Z₂ centrosymmetric
  PSD symmetry compression).

  Axiom profile (checked at trustLevel = 0 by CheckReplay.lean):
  - Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
  - Zero `Classical.choice`; 2 targets axiom-free (`[]`), 1 target `[propext]`, 9 targets `[propext, Quot.sound]`.
  - Compiles with `-DwarningAsError=true` (0 errors, 0 warnings).

  Author: Sonny
  Predecessor credit: B. L. van der Waerden (1927), V. Chvátal (1970), K. Gatermann &
  P. A. Parrilo (2004), P. A. Parrilo, A. Robertson & D. Saracino (2006/2008),
  P. Cameron, J. Cilleruelo & O. Serra (2007), S. Butler, K. P. Costello & R. Graham (2010),
  J. Wolf (2010), L. Lu & X. Peng (2012), G. Yang & Y. Mao (2026), C. Toledo (2026),
  C. Snively (2026), and veljjanoski (`google-deepmind/formal-conjectures` #1186).
-/

namespace Erdos1186Certified

theorem decEm (P : Prop) [Decidable P] : P ∨ ¬ P :=
  if h : P then Or.inl h else Or.inr h

theorem not_and_elim {P Q : Prop} [Decidable P] (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q :=
  if hp : P then Or.inr (fun hq => h ⟨hp, hq⟩) else Or.inl hp

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  refine Or.elim (decEm (a < b)) (fun hlt => hlt) (fun hge => ?_)
  have hle : b ≤ a := by omega
  have hmul : b * c ≤ a * c := Nat.mul_le_mul_right c hle
  omega

def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

theorem ite_of_pos {P : Prop} [d : Decidable P] {α : Sort _} {a b : α} (h : P) :
    (if P then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

theorem ite_of_neg {P : Prop} [d : Decidable P] {α : Sort _} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-! ### 1. Generic Finite Sums over `Nat` and `Int` (Zero-Mathlib, Zero `Classical.choice`) -/

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

def anyRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyRange n p || p n

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, Nat.mul_add, ih]

theorem sumRange_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRange n f * c = sumRange n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, Nat.add_mul, ih]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  rw [sumRange_const, Nat.mul_zero]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero n).symm
  | succ m ihm =>
    simp only [sumRange, ihm, ← sumRange_add]

theorem sumRange_ite_eq (n k0 : Nat) (f : Nat → Nat) :
    sumRange n (fun k => if k = k0 then f k else 0) = if k0 < n then f k0 else 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih]
    refine Or.elim (decEm (n = k0)) (fun hkn => ?_) (fun hkn => ?_)
    · subst hkn
      have hlt : ¬ (n < n) := Nat.lt_irrefl n
      have hlt2 : n < n + 1 := Nat.lt_succ_self n
      simp [hlt, hlt2]
    · have hne : ¬ (n = k0) := hkn
      refine Or.elim (decEm (k0 < n)) (fun hlt => ?_) (fun hlt => ?_)
      · have hlt2 : k0 < n + 1 := Nat.lt_succ_of_lt hlt
        simp [hne, hlt, hlt2]
      · have hlt2 : ¬ (k0 < n + 1) := by omega
        simp [hne, hlt, hlt2]

theorem allRange_spec (n : Nat) (p : Nat → Bool) (h : allRange n p = true) (i : Nat) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allRange, Bool.and_eq_true] at h
    refine Or.elim (decEm (i = n)) (fun he => ?_) (fun he => ?_)
    · subst he; exact h.2
    · exact ih h.1 (by omega)

theorem anyRange_spec (n : Nat) (p : Nat → Bool) (h : anyRange n p = true) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyRange] at h
  | succ n ih =>
    simp only [anyRange, Bool.or_eq_true] at h
    cases h with
    | inl hl =>
      obtain ⟨i, hi, hp⟩ := ih hl
      exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    | inr hr =>
      exact ⟨n, Nat.lt_succ_self n, hr⟩

theorem sumRange_interval_le (N lo hi : Nat) :
    sumRange N (fun i => if lo ≤ i ∧ i ≤ hi then 1 else 0) ≤ hi + 1 - lo := by
  have hgen : ∀ k, sumRange k (fun i => if lo ≤ i ∧ i ≤ hi then 1 else 0) ≤
      (min k (hi + 1)) - lo := by
    intro k
    induction k with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange]
      refine Or.elim (decEm (lo ≤ k ∧ k ≤ hi)) (fun hcond => ?_) (fun hcond => ?_)
      · rw [ite_of_pos hcond]
        omega
      · rw [ite_of_neg hcond]
        cases not_and_elim hcond with
        | inl h1 => clear hcond; omega
        | inr h2 => clear hcond; omega
  have hk := hgen N
  omega

theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumInt_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumInt]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumInt]
    exact Int.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih, Int.add_zero]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    c * sumInt n f = sumInt n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, Int.mul_add, ih]

theorem sumInt_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n f * c = sumInt n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, Int.add_mul, ih]

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
      sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    exact (sumInt_zero n).symm
  | succ m ihm =>
    simp only [sumInt, ihm, ← sumInt_add]

theorem sumInt_shift (a b : Nat) (f : Nat → Int) :
    sumInt (a + b) f = sumInt a f + sumInt b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumInt]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [sumInt, ih]
    omega

theorem sumInt_succ_left (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [sumInt, ih, sumInt]
    omega

theorem sumInt_rev (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ_left]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hshift : sumInt n (fun i => f (n - (i + 1))) = sumInt n (fun i => f (n - 1 - i)) := by
      apply sumInt_congr
      intro i _
      have : n - (i + 1) = n - 1 - i := by omega
      rw [this]
    rw [hshift, ih f]
    simp only [sumInt]
    omega

theorem sumInt_split_rev (m : Nat) (f : Nat → Int) :
    sumInt (2 * m) f = sumInt m f + sumInt m (fun i => f (2 * m - 1 - i)) := by
  have h2m : 2 * m = m + m := by omega
  rw [h2m, sumInt_shift]
  have hrev := sumInt_rev m (fun j => f (m + j))
  have heq : sumInt m (fun i => f (m + (m - 1 - i))) = sumInt m (fun i => f (m + m - 1 - i)) := by
    apply sumInt_congr
    intro i hi
    have : m + (m - 1 - i) = m + m - 1 - i := by omega
    rw [this]
  rw [← hrev, heq]

theorem sumInt_ofNat (n : Nat) (f : Nat → Nat) :
    (sumRange n f : Int) = sumInt n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, sumInt, Int.natCast_add, ih]

/-! ### 2. Part A: Erdős #1186 (`k = 4`) Lemma B Data, Counting, and Grid Reduction -/

structure LemmaBData where
  m : Nat
  K : Nat
  W : Nat → Nat → Nat
  R : Nat → Nat
  t : Nat → Nat
  A : Nat
  B : Nat

def LemmaBData.S (D : LemmaBData) : Nat := (D.m - 1) / 3
def LemmaBData.Q (D : LemmaBData) : Nat := D.K * (D.m - 1)
def LemmaBData.lo (D : LemmaBData) (n k : Nat) : Nat := k * n / D.Q

/-- Monochromatic 4-AP `(b, e)` of `[1, n]` (matching `formal-conjectures` `monoCount 4 n c`). -/
def isMono4APBool (n : Nat) (c : Nat → Bool) (b e : Nat) : Bool :=
  decide (1 ≤ b ∧ b ≤ n ∧ 1 ≤ e ∧ e ≤ n ∧ b + 3 * e ≤ n) &&
    (c (b + e) == c b) && (c (b + 2 * e) == c b) && (c (b + 3 * e) == c b)

/-- Exact count of monochromatic 4-APs in `[1, n]` under 2-coloring `c : Nat → Bool`. -/
def monoCount4 (n : Nat) (c : Nat → Bool) : Nat :=
  sumRange n (fun b' => sumRange n (fun e' =>
    if isMono4APBool n c (b' + 1) (e' + 1) then 1 else 0))

/-- Monochromatic step-`s` 4-AP count inside the `m`-window `x 0, ..., x (m - 1)`. -/
def stepMono (m s : Nat) (x : Nat → Bool) : Nat :=
  sumRange (m - 3 * s) (fun i =>
    if (x (i + s) == x i) && (x (i + 2 * s) == x i) && (x (i + 3 * s) == x i) then 1 else 0)

/-- Bin-`k` window membership for `(a, d)` in `[1, n]`. -/
def isWinBool (D : LemmaBData) (n k a d : Nat) : Bool :=
  decide (D.lo n k < d ∧ d ≤ D.lo n (k + 1) ∧ 1 ≤ a ∧ a + (D.m - 1) * d ≤ n)

/-- Exact count of windows `(a, d)` in bin `k` of `[1, n]`. -/
def winCount (D : LemmaBData) (n k : Nat) : Nat :=
  sumRange n (fun d' => sumRange n (fun a' =>
    if isWinBool D n k (a' + 1) (d' + 1) then 1 else 0))

/-- Homogeneous half-open polygon `(s, i, k)` for Lemma B (`s * e_k < e/n ≤ s * e_{k+1}`, etc.). -/
def LemmaBData.InPoly (D : LemmaBData) (b e n k s i : Nat) : Prop :=
  s * k * n < e * D.Q ∧ e * D.Q ≤ s * (k + 1) * n ∧ i * e ≤ s * b ∧ s * b + (D.m - 1 - i) * e ≤ s * n

def inPolyBool (D : LemmaBData) (b e n k s i : Nat) : Bool :=
  decide (s * k * n < e * D.Q ∧ e * D.Q ≤ s * (k + 1) * n ∧ i * e ≤ s * b ∧ s * b + (D.m - 1 - i) * e ≤ s * n)

theorem inPolyBool_eq_true (D : LemmaBData) (b e n k s i : Nat) :
    inPolyBool D b e n k s i = true ↔ D.InPoly b e n k s i := by
  unfold inPolyBool LemmaBData.InPoly
  simp

/-- Integer-scaled polygon coverage at `(b, e, n)`. -/
def LemmaBData.cov (D : LemmaBData) (b e n : Nat) : Nat :=
  sumRange D.K (fun k =>
    sumRange D.S (fun s' =>
      sumRange (D.m - 3 * (s' + 1)) (fun i =>
        if inPolyBool D b e n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0)))

/-- Window-minimum hypothesis `(T)`. -/
def LemmaBData.WindowMin (D : LemmaBData) : Prop :=
  ∀ k, k < D.K → ∀ x : Nat → Bool,
    D.t k ≤ sumRange D.S (fun s' => D.W k (s' + 1) * stepMono D.m (s' + 1) x)

/-- Coverage upper-bound hypothesis `(C)`. -/
def LemmaBData.CovBound (D : LemmaBData) : Prop :=
  ∀ b e n : Nat, 0 < e → 0 < n → D.cov b e n * D.A ≤ D.B

theorem LemmaBData.d_le_of_le_lo (D : LemmaBData) (n k d : Nat)
    (hK : 0 < D.K) (hm : 4 ≤ D.m) (hk : k < D.K) (hd : d ≤ D.lo n (k + 1)) :
    (D.m - 1) * d ≤ n := by
  have hQ : 0 < D.Q := Nat.mul_pos hK (by omega)
  have h1 : d * D.Q ≤ (k + 1) * n := (Nat.le_div_iff_mul_le hQ).mp hd
  have h2 : (k + 1) * n ≤ D.K * n := Nat.mul_le_mul_right n hk
  have h3 : D.K * ((D.m - 1) * d) ≤ D.K * n := by
    have heq : D.K * ((D.m - 1) * d) = d * D.Q := by
      unfold LemmaBData.Q
      rw [Nat.mul_comm d (D.K * (D.m - 1)), Nat.mul_assoc]
    rw [heq]
    exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left h3 hK

/-- **Target Theorem 1:** Exact landing and injectivity of the Lemma B window-to-4-AP map
`(a, d) ↦ (a + i*d, s*d)` for all `m ≥ 4`, `K ≥ 1`, `n ≥ 1`, `k < K`, `s > 0`, `i + 3s ≤ m - 1`. -/
theorem lemmaB_window_injection_and_landing
    (D : LemmaBData) (hK : 0 < D.K) (hm : 4 ≤ D.m) (n k s i : Nat)
    (hk : k < D.K) (hs : 0 < s) (hi : i + 3 * s ≤ D.m - 1) :
    (∀ a d c, isWinBool D n k a d = true →
      (c (a + (i + s) * d) = c (a + i * d)) →
      (c (a + (i + 2 * s) * d) = c (a + i * d)) →
      (c (a + (i + 3 * s) * d) = c (a + i * d)) →
      isMono4APBool n c (a + i * d) (s * d) = true ∧ D.InPoly (a + i * d) (s * d) n k s i) ∧
    (∀ a1 d1 a2 d2, a1 + i * d1 = a2 + i * d2 → s * d1 = s * d2 → a1 = a2 ∧ d1 = d2) := by
  have hQ : 0 < D.Q := Nat.mul_pos hK (by omega)
  constructor
  · intro a d c hw hc1 hc2 hc3
    unfold isWinBool at hw
    simp only [decide_eq_true_eq] at hw
    obtain ⟨hd1, hd2, ha1, ha2⟩ := hw
    have _hdle : (D.m - 1) * d ≤ n := D.d_le_of_le_lo n k d hK hm hk hd2
    have hdpos : 0 < d := by omega
    have hsdpos : 0 < s * d := Nat.mul_pos hs hdpos
    have hmul : i * d + 3 * (s * d) ≤ (D.m - 1) * d := by
      have heq : i * d + 3 * (s * d) = (i + 3 * s) * d := by
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [heq]
      exact Nat.mul_le_mul_right d hi
    have h1 : 1 ≤ a + i * d := by omega
    have h2 : a + i * d + 3 * (s * d) ≤ n := by omega
    have h3 : a + i * d ≤ n := by omega
    have h4 : s * d ≤ n := by omega
    have e1 : a + i * d + s * d = a + (i + s) * d := by rw [Nat.add_mul, Nat.add_assoc]
    have e2 : a + i * d + 2 * (s * d) = a + (i + 2 * s) * d := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have e3 : a + i * d + 3 * (s * d) = a + (i + 3 * s) * d := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    constructor
    · unfold isMono4APBool
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨h1, h3, hsdpos, h4, h2⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [e1]; exact hc1
      · rw [e2]; exact hc2
      · rw [e3]; exact hc3
    · unfold LemmaBData.InPoly
      have hlo_lt : k * n < d * D.Q := (Nat.div_lt_iff_lt_mul hQ).mp hd1
      have hhi_le : d * D.Q ≤ (k + 1) * n := (Nat.le_div_iff_mul_le hQ).mp hd2
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hmul1 : s * (k * n) < s * (d * D.Q) := Nat.mul_lt_mul_of_pos_left hlo_lt hs
        rw [Nat.mul_assoc, Nat.mul_assoc]
        exact hmul1
      · have hmul2 : s * (d * D.Q) ≤ s * ((k + 1) * n) := Nat.mul_le_mul_left s hhi_le
        rw [Nat.mul_assoc, Nat.mul_assoc]
        exact hmul2
      · have heq : i * (s * d) = s * (i * d) := by
          rw [← Nat.mul_assoc, Nat.mul_comm i s, Nat.mul_assoc]
        rw [heq]
        exact Nat.mul_le_mul_left s (Nat.le_add_left (i * d) a)
      · have hi' : i ≤ D.m - 1 := by omega
        have heq1 : (D.m - 1 - i) * d + i * d = (D.m - 1) * d := by
          rw [← Nat.add_mul]
          have : D.m - 1 - i + i = D.m - 1 := by omega
          rw [this]
        have heq2 : s * (a + i * d) + (D.m - 1 - i) * (s * d) = s * (a + (D.m - 1) * d) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (D.m - 1 - i) s, Nat.mul_assoc]
          rw [← Nat.mul_add]
          apply congrArg (s * ·)
          omega
        rw [heq2]
        exact Nat.mul_le_mul_left s ha2
  · intro a1 d1 a2 d2 ha hd
    have hd' : d1 = d2 := Nat.eq_of_mul_eq_mul_left hs hd
    subst hd'
    exact ⟨by omega, rfl⟩

/-- Monochromatic step-`s` offset-`i` indicator on window `(a, d)`. -/
def winMonoAtBool (D : LemmaBData) (c : Nat → Bool) (n k s i a d : Nat) : Bool :=
  isWinBool D n k a d &&
    (c (a + (i + s) * d) == c (a + i * d)) &&
    (c (a + (i + 2 * s) * d) == c (a + i * d)) &&
    (c (a + (i + 3 * s) * d) == c (a + i * d))

theorem card_winMono_le_card_monoPoly
    (D : LemmaBData) (hK : 0 < D.K) (hm : 4 ≤ D.m) (c : Nat → Bool) (n k s i : Nat)
    (hk : k < D.K) (hs : 0 < s) (hi : i + 3 * s ≤ D.m - 1) :
    sumRange n (fun d' => sumRange n (fun a' =>
      if winMonoAtBool D c n k s i (a' + 1) (d' + 1) then 1 else 0)) ≤
    sumRange n (fun b' => sumRange n (fun e' =>
      if isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k s i then 1 else 0)) := by
  have hland := lemmaB_window_injection_and_landing D hK hm n k s i hk hs hi
  have hpoint : ∀ d' a', d' < n → a' < n →
      (if winMonoAtBool D c n k s i (a' + 1) (d' + 1) then 1 else 0) =
      sumRange n (fun b' => sumRange n (fun e' =>
        if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
           decide (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1))
        then 1 else 0)) := by
    intro d' a' _ _
    cases hw : winMonoAtBool D c n k s i (a' + 1) (d' + 1)
    · simp only [Bool.false_eq_true, ite_false, Bool.false_and]
      rw [sumRange_congr n _ (fun _ => 0) (fun _ _ => sumRange_zero n), sumRange_zero]
    · simp only [ite_true, Bool.true_and]
      unfold winMonoAtBool at hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      obtain ⟨⟨⟨hw0, hc1⟩, hc2⟩, hc3⟩ := hw
      have hres := hland.1 (a' + 1) (d' + 1) c hw0 hc1 hc2 hc3
      have hmono := hres.1
      unfold isMono4APBool at hmono
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmono
      obtain ⟨⟨⟨⟨hb1, hbn, he1, hen, _⟩, _⟩, _⟩, _⟩ := hmono
      let b0 := (a' + 1) + i * (d' + 1) - 1
      let e0 := s * (d' + 1) - 1
      have hb0 : b0 < n := by omega
      have he0 : e0 < n := by omega
      have hinner : ∀ b',
          sumRange n (fun e' =>
            if decide (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1)) then 1 else 0) =
          if b' = b0 then 1 else 0 := by
        intro b'
        refine Or.elim (decEm (b' = b0)) (fun hbb => ?_) (fun hbb => ?_)
        · subst hbb
          have h1 : sumRange n (fun e' =>
              if decide (b0 + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1)) then 1 else 0) =
              sumRange n (fun e' => if e' = e0 then 1 else 0) := by
            apply sumRange_congr
            intro e' _
            refine Or.elim (decEm (e' = e0)) (fun hee => ?_) (fun hee => ?_)
            · subst hee
              have hcond : b0 + 1 = (a' + 1) + i * (d' + 1) ∧ e0 + 1 = s * (d' + 1) := ⟨by omega, by omega⟩
              rw [decide_eq_true hcond, ite_of_pos rfl, ite_of_pos rfl]
            · have hcond : ¬ (b0 + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1)) := by
                intro ⟨_, h2⟩; omega
              rw [decide_eq_false hcond, ite_of_neg hee]
              rfl
          rw [h1, sumRange_ite_eq]
          simp [he0]
        · have h0 : sumRange n (fun e' =>
              if decide (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1)) then 1 else 0) =
              sumRange n (fun _ => 0) := by
            apply sumRange_congr
            intro e' _
            have hcond : ¬ (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1)) := by
              intro ⟨h1, _⟩; omega
            simp [hcond]
          rw [h0, sumRange_zero]
          simp [hbb]
      rw [sumRange_congr n _ (fun b' => if b' = b0 then 1 else 0) (fun b' _ => hinner b')]
      rw [sumRange_ite_eq]
      simp [hb0]
  have hrew : sumRange n (fun d' => sumRange n (fun a' =>
      if winMonoAtBool D c n k s i (a' + 1) (d' + 1) then 1 else 0)) =
      sumRange n (fun b' => sumRange n (fun e' =>
        sumRange n (fun d' => sumRange n (fun a' =>
          if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
             decide (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1))
          then 1 else 0)))) := by
    have h1 := sumRange_congr n _ _ (fun d' hd' => sumRange_congr n _ _ (fun a' ha' => hpoint d' a' hd' ha'))
    rw [h1]
    have h2 : sumRange n (fun d' => sumRange n (fun a' => sumRange n (fun b' => sumRange n (fun e' =>
        if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
           decide (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1))
        then 1 else 0)))) =
      sumRange n (fun d' => sumRange n (fun b' => sumRange n (fun a' => sumRange n (fun e' =>
        if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
           decide (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1))
        then 1 else 0)))) :=
      sumRange_congr n _ _ (fun d' _ => sumRange_swap n n _)
    rw [h2, sumRange_swap n n]
    apply sumRange_congr
    intro b' _
    have h3 : sumRange n (fun d' => sumRange n (fun a' => sumRange n (fun e' =>
        if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
           decide (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1))
        then 1 else 0))) =
      sumRange n (fun d' => sumRange n (fun e' => sumRange n (fun a' =>
        if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
           decide (b' + 1 = (a' + 1) + i * (d' + 1) ∧ e' + 1 = s * (d' + 1))
        then 1 else 0))) :=
      sumRange_congr n _ _ (fun d' _ => sumRange_swap n n _)
    rw [h3, sumRange_swap n n]
  rw [hrew]
  apply sumRange_le; intro b' _
  apply sumRange_le; intro e' _
  let b := b' + 1
  let e := e' + 1
  refine Or.elim (decEm (isMono4APBool n c b e = true ∧ inPolyBool D b e n k s i = true)) (fun hhit => ?_) (fun hhit => ?_)
  · have htrue : (isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k s i) = true := by
      rw [hhit.1, hhit.2]; rfl
    rw [htrue, ite_of_pos rfl]
    let d0 := e / s - 1
    let a0 := b - i * (d0 + 1) - 1
    have hd_bound : sumRange n (fun d' => sumRange n (fun a' =>
        if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
           decide (b = (a' + 1) + i * (d' + 1) ∧ e = s * (d' + 1))
        then 1 else 0)) ≤
      sumRange n (fun d' => if d' = d0 then 1 else 0) := by
      apply sumRange_le
      intro d' _
      refine Or.elim (decEm (d' = d0)) (fun hdd => ?_) (fun hdd => ?_)
      · subst hdd
        rw [ite_of_pos rfl]
        have ha_bound : sumRange n (fun a' =>
            if winMonoAtBool D c n k s i (a' + 1) (d0 + 1) &&
               decide (b = (a' + 1) + i * (d0 + 1) ∧ e = s * (d0 + 1))
            then 1 else 0) ≤
          sumRange n (fun a' => if a' = a0 then 1 else 0) := by
          apply sumRange_le
          intro a' _
          refine Or.elim (decEm (a' = a0)) (fun haa => ?_) (fun haa => ?_)
          · subst haa; rw [ite_of_pos rfl]; split <;> omega
          · rw [ite_of_neg haa]
            have hno : ¬ (b = (a' + 1) + i * (d0 + 1) ∧ e = s * (d0 + 1)) := by
              intro ⟨h1, _⟩; omega
            rw [decide_eq_false hno, Bool.and_false]
            exact Nat.le_refl _
        exact Nat.le_trans ha_bound (by rw [sumRange_ite_eq]; split <;> omega)
      · rw [ite_of_neg hdd]
        have hzero : sumRange n (fun a' =>
            if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
               decide (b = (a' + 1) + i * (d' + 1) ∧ e = s * (d' + 1))
            then 1 else 0) = 0 := by
          rw [sumRange_congr n _ (fun _ => 0)]
          · exact sumRange_zero n
          · intro a' _
            have hne : e ≠ s * (d' + 1) := by
              intro heq
              have hdiv : e / s = d' + 1 := by
                rw [heq, Nat.mul_div_cancel_left _ hs]
              omega
            have hno : ¬ (b = (a' + 1) + i * (d' + 1) ∧ e = s * (d' + 1)) := fun h => hne h.2
            rw [decide_eq_false hno, Bool.and_false]
            rfl
        omega
    exact Nat.le_trans hd_bound (by rw [sumRange_ite_eq]; split <;> omega)
  · have hfalse : (isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k s i) = false := by
      cases hm1 : isMono4APBool n c (b' + 1) (e' + 1)
      · rfl
      · cases hp1 : inPolyBool D (b' + 1) (e' + 1) n k s i
        · rfl
        · exact absurd ⟨hm1, hp1⟩ hhit
    rw [hfalse]
    simp only [Bool.false_eq_true, ite_false]
    have hzero : sumRange n (fun d' => sumRange n (fun a' =>
        if winMonoAtBool D c n k s i (a' + 1) (d' + 1) &&
           decide (b = (a' + 1) + i * (d' + 1) ∧ e = s * (d' + 1))
        then 1 else 0)) = 0 := by
      rw [sumRange_congr n _ (fun _ => 0)]
      · exact sumRange_zero n
      · intro d' _
        rw [sumRange_congr n _ (fun _ => 0)]
        · exact sumRange_zero n
        · intro a' _
          cases hw : winMonoAtBool D c n k s i (a' + 1) (d' + 1)
          · simp
          · refine Or.elim (decEm (b = (a' + 1) + i * (d' + 1) ∧ e = s * (d' + 1))) (fun heq => ?_) (fun heq => ?_)
            · unfold winMonoAtBool at hw
              simp only [Bool.and_eq_true, beq_iff_eq] at hw
              obtain ⟨⟨⟨hw0, hc1⟩, hc2⟩, hc3⟩ := hw
              have hres := hland.1 (a' + 1) (d' + 1) c hw0 hc1 hc2 hc3
              rw [← heq.1, ← heq.2] at hres
              have hp2 : inPolyBool D b e n k s i = true := (inPolyBool_eq_true D b e n k s i).mpr hres.2
              exact absurd ⟨hres.1, hp2⟩ hhit
            · simp [heq]
    exact Nat.le_of_eq hzero

/-- **Target Theorem 2:** Complete exact finite-`n` Lemma B charging inequality (`LOW * A ≤ B * monoCount4 n c`,
zero error term) for every `LemmaBData`, every `n ≥ 1`, and every 2-coloring `c : Nat → Bool`. -/
theorem lemmaB_finite_counting_ineq
    (D : LemmaBData) (hK : 0 < D.K) (hm : 4 ≤ D.m)
    (hT : D.WindowMin) (hC : D.CovBound) (n : Nat) (hn : 0 < n) (c : Nat → Bool) :
    sumRange D.K (fun k => D.R k * D.t k * winCount D n k) * D.A ≤ D.B * monoCount4 n c := by
  have hlow_mid : ∀ k, k < D.K →
      D.R k * D.t k * winCount D n k ≤
      sumRange D.S (fun s' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
        D.R k * D.W k (s' + 1) *
          sumRange n (fun d' => sumRange n (fun a' =>
            if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then 1 else 0)))) := by
    intro k hk
    have hwin_step : D.t k * winCount D n k ≤
        sumRange n (fun d' => sumRange n (fun a' =>
          if isWinBool D n k (a' + 1) (d' + 1) then
            sumRange D.S (fun s' =>
              D.W k (s' + 1) * stepMono D.m (s' + 1) (fun j => c ((a' + 1) + j * (d' + 1))))
          else 0)) := by
      unfold winCount
      rw [sumRange_mul_left]
      apply sumRange_le; intro d' _
      rw [sumRange_mul_left]
      apply sumRange_le; intro a' _
      cases isWinBool D n k (a' + 1) (d' + 1)
      · simp
      · simp only [ite_true, Nat.mul_one]
        exact hT k hk (fun j => c ((a' + 1) + j * (d' + 1)))
    have hmulR : D.R k * D.t k * winCount D n k ≤
        sumRange n (fun d' => sumRange n (fun a' =>
          sumRange D.S (fun s' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
            if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then D.R k * D.W k (s' + 1) else 0)))) := by
      rw [Nat.mul_assoc]
      refine Nat.le_trans (Nat.mul_le_mul_left (D.R k) hwin_step) ?_
      rw [sumRange_mul_left]
      apply sumRange_le; intro d' _
      rw [sumRange_mul_left]
      apply sumRange_le; intro a' _
      cases hw : isWinBool D n k (a' + 1) (d' + 1)
      · simp only [Bool.false_eq_true, ite_false, Nat.mul_zero]
        exact Nat.zero_le _
      · simp only [ite_true]
        rw [sumRange_mul_left]
        apply sumRange_le; intro s' _
        rw [← Nat.mul_assoc]
        unfold stepMono
        rw [sumRange_mul_left]
        apply sumRange_le; intro i _
        unfold winMonoAtBool
        simp only [hw, Bool.true_and]
        cases ((c (a' + 1 + (i + (s' + 1)) * (d' + 1)) == c (a' + 1 + i * (d' + 1))) &&
               (c (a' + 1 + (i + 2 * (s' + 1)) * (d' + 1)) == c (a' + 1 + i * (d' + 1))) &&
               (c (a' + 1 + (i + 3 * (s' + 1)) * (d' + 1)) == c (a' + 1 + i * (d' + 1)))) <;> simp
    have hswap :
        sumRange n (fun d' => sumRange n (fun a' =>
          sumRange D.S (fun s' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
            if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then D.R k * D.W k (s' + 1) else 0)))) =
        sumRange D.S (fun s' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
          D.R k * D.W k (s' + 1) *
            sumRange n (fun d' => sumRange n (fun a' =>
              if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then 1 else 0)))) := by
      have ha1 : sumRange n (fun d' => sumRange n (fun a' =>
          sumRange D.S (fun s' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
            if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then D.R k * D.W k (s' + 1) else 0)))) =
        sumRange n (fun d' => sumRange D.S (fun s' => sumRange n (fun a' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
          if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then D.R k * D.W k (s' + 1) else 0)))) :=
        sumRange_congr n _ _ (fun d' _ => sumRange_swap n D.S _)
      rw [ha1, sumRange_swap n D.S]
      apply sumRange_congr; intro s' _
      have ha2 : sumRange n (fun d' => sumRange n (fun a' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
          if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then D.R k * D.W k (s' + 1) else 0))) =
        sumRange n (fun d' => sumRange (D.m - 3 * (s' + 1)) (fun i => sumRange n (fun a' =>
          if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then D.R k * D.W k (s' + 1) else 0))) :=
        sumRange_congr n _ _ (fun d' _ => sumRange_swap n _ _)
      rw [ha2, sumRange_swap n _]
      apply sumRange_congr; intro i _
      rw [sumRange_mul_left]
      apply sumRange_congr; intro d' _
      rw [sumRange_mul_left]
      apply sumRange_congr; intro a' _
      cases winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) <;> simp
    rw [← hswap]
    exact hmulR
  have hmid_cov :
      sumRange D.K (fun k => D.R k * D.t k * winCount D n k) ≤
      sumRange n (fun b' => sumRange n (fun e' =>
        if isMono4APBool n c (b' + 1) (e' + 1) then D.cov (b' + 1) (e' + 1) n else 0)) := by
    have hstep1 := sumRange_le D.K _ _ hlow_mid
    have hstep2 :
        sumRange D.K (fun k => sumRange D.S (fun s' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
          D.R k * D.W k (s' + 1) *
            sumRange n (fun d' => sumRange n (fun a' =>
              if winMonoAtBool D c n k (s' + 1) i (a' + 1) (d' + 1) then 1 else 0))))) ≤
        sumRange D.K (fun k => sumRange D.S (fun s' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
          sumRange n (fun b' => sumRange n (fun e' =>
            if isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k (s' + 1) i
            then D.R k * D.W k (s' + 1) else 0))))) := by
      apply sumRange_le; intro k hk
      apply sumRange_le; intro s' hs'
      apply sumRange_le; intro i hi
      have h3s : 3 * (s' + 1) ≤ D.m - 1 := by unfold LemmaBData.S at hs'; omega
      have hcard := card_winMono_le_card_monoPoly D hK hm c n k (s' + 1) i hk (by omega) (by omega)
      have hmul := Nat.mul_le_mul_left (D.R k * D.W k (s' + 1)) hcard
      refine Nat.le_trans hmul ?_
      rw [sumRange_mul_left]
      apply sumRange_le; intro b' _
      rw [sumRange_mul_left]
      apply sumRange_le; intro e' _
      cases (isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k (s' + 1) i) <;> simp
    have hswap_all :
        sumRange D.K (fun k => sumRange D.S (fun s' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
          sumRange n (fun b' => sumRange n (fun e' =>
            if isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k (s' + 1) i
            then D.R k * D.W k (s' + 1) else 0))))) =
        sumRange n (fun b' => sumRange n (fun e' =>
          if isMono4APBool n c (b' + 1) (e' + 1) then D.cov (b' + 1) (e' + 1) n else 0)) := by
      have hb_i : ∀ k s',
          sumRange (D.m - 3 * (s' + 1)) (fun i => sumRange n (fun b' => sumRange n (fun e' =>
            if isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k (s' + 1) i
            then D.R k * D.W k (s' + 1) else 0))) =
          sumRange n (fun b' => sumRange n (fun e' => sumRange (D.m - 3 * (s' + 1)) (fun i =>
            if isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k (s' + 1) i
            then D.R k * D.W k (s' + 1) else 0))) := by
        intro k s'
        rw [sumRange_swap]
        apply sumRange_congr; intro b' _
        rw [sumRange_swap]
      rw [sumRange_congr D.K _ _ (fun k _ => sumRange_congr D.S _ _ (fun s' _ => hb_i k s'))]
      have hb_s : ∀ k,
          sumRange D.S (fun s' => sumRange n (fun b' => sumRange n (fun e' =>
            sumRange (D.m - 3 * (s' + 1)) (fun i =>
              if isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k (s' + 1) i
              then D.R k * D.W k (s' + 1) else 0)))) =
          sumRange n (fun b' => sumRange n (fun e' => sumRange D.S (fun s' =>
            sumRange (D.m - 3 * (s' + 1)) (fun i =>
              if isMono4APBool n c (b' + 1) (e' + 1) && inPolyBool D (b' + 1) (e' + 1) n k (s' + 1) i
              then D.R k * D.W k (s' + 1) else 0)))) := by
        intro k
        rw [sumRange_swap]
        apply sumRange_congr; intro b' _
        rw [sumRange_swap]
      rw [sumRange_congr D.K _ _ (fun k _ => hb_s k)]
      rw [sumRange_swap]
      apply sumRange_congr; intro b' _
      rw [sumRange_swap]
      apply sumRange_congr; intro e' _
      cases hm_be : isMono4APBool n c (b' + 1) (e' + 1)
      · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        rw [sumRange_congr D.K _ (fun _ => 0) (fun _ _ =>
          by rw [sumRange_congr D.S _ (fun _ => 0) (fun _ _ => sumRange_zero _), sumRange_zero]), sumRange_zero]
      · simp only [Bool.true_and, ite_true]
        rfl
    exact Nat.le_trans hstep1 (Nat.le_trans hstep2 (by rw [hswap_all]; exact Nat.le_refl _))
  have hmulA := Nat.mul_le_mul_right D.A hmid_cov
  refine Nat.le_trans hmulA ?_
  unfold monoCount4
  rw [sumRange_mul_right, sumRange_mul_left]
  apply sumRange_le; intro b' _
  rw [sumRange_mul_right, sumRange_mul_left]
  apply sumRange_le; intro e' _
  cases isMono4APBool n c (b' + 1) (e' + 1)
  · simp
  · simp only [ite_true, Nat.mul_one]
    exact hC (b' + 1) (e' + 1) n (Nat.succ_pos e') hn

/-! ### 3. Cleared-Denominator Window Count & Finite-`n` Density Lower Bound -/

/-- Exact doubled linear sum `2 * ∑_{d=L+1}^U (n - B*d)`. -/
def sumWinLin (n B L U : Nat) : Int :=
  sumInt (U - L) (fun j => (n : Int) - (B : Int) * ((L + 1 + j : Nat) : Int))

theorem two_mul_sumWinLin (n B L U : Nat) (h : L ≤ U) :
    2 * sumWinLin n B L U =
      2 * ((U : Int) - (L : Int)) * (n : Int) -
        (B : Int) * ((U : Int) * ((U : Int) + 1) - (L : Int) * ((L : Int) + 1)) := by
  have hk : ∀ d, 2 * sumWinLin n B L (L + d) =
      2 * (((L + d : Nat) : Int) - (L : Int)) * (n : Int) -
        (B : Int) * ((((L + d : Nat) : Int) * (((L + d : Nat) : Int) + 1)) - (L : Int) * ((L : Int) + 1)) := by
    intro d
    induction d with
    | zero =>
      unfold sumWinLin
      simp [sumInt]
    | succ d ih =>
      unfold sumWinLin at ih ⊢
      have hs : L + (d + 1) - L = d + 1 := by omega
      have hs0 : L + d - L = d := by omega
      rw [hs]
      rw [hs0] at ih
      rw [sumInt, Int.mul_add, ih]
      have hld : ((L + 1 + d : Nat) : Int) = (L : Int) + (d : Int) + 1 := by omega
      have hld0 : ((L + d : Nat) : Int) = (L : Int) + (d : Int) := by omega
      have hld1 : ((L + (d + 1) : Nat) : Int) = (L : Int) + (d : Int) + 1 := by omega
      rw [hld, hld0, hld1]
      let z : Int := (L : Int) + (d : Int)
      have hstep : (z + 1) * (z + 1 + 1) - z * (z + 1) = 2 * (z + 1) := by
        have e1 : (z + 1) * (z + 1 + 1) = z * z + 3 * z + 2 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
        have e2 : z * (z + 1) = z * z + z := by rw [Int.mul_add, Int.mul_one]
        rw [e1, e2]; omega
      have hstep' : ((L : Int) + (d : Int) + 1) * (((L : Int) + (d : Int) + 1) + 1) -
          ((L : Int) + (d : Int)) * (((L : Int) + (d : Int)) + 1) = 2 * ((L : Int) + (d : Int) + 1) := hstep
      have hb : (B : Int) * (((L : Int) + (d : Int) + 1) * (((L : Int) + (d : Int) + 1) + 1) - (L : Int) * ((L : Int) + 1)) =
          (B : Int) * (((L : Int) + (d : Int)) * (((L : Int) + (d : Int)) + 1) - (L : Int) * ((L : Int) + 1)) +
          2 * ((B : Int) * ((L : Int) + (d : Int) + 1)) := by
        have hsum : (((L : Int) + (d : Int) + 1) * (((L : Int) + (d : Int) + 1) + 1) - (L : Int) * ((L : Int) + 1)) =
            (((L : Int) + (d : Int)) * (((L : Int) + (d : Int)) + 1) - (L : Int) * ((L : Int) + 1)) +
            2 * ((L : Int) + (d : Int) + 1) := by omega
        rw [hsum, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (B : Int) 2, Int.mul_assoc]
      have hn1 : 2 * (((L : Int) + (d : Int) + 1) - (L : Int)) * (n : Int) =
          2 * (((L : Int) + (d : Int)) - (L : Int)) * (n : Int) + 2 * (n : Int) := by
        have : ((L : Int) + (d : Int) + 1) - (L : Int) = (((L : Int) + (d : Int)) - (L : Int)) + 1 := by omega
        rw [this, Int.mul_add, Int.add_mul, Int.mul_one]
      rw [hb, hn1, Int.mul_sub]
      omega
  have hU : U = L + (U - L) := by omega
  have hres := hk (U - L)
  rw [← hU] at hres
  exact hres

theorem winCount_eq_sumWinLin (D : LemmaBData) (hK : 0 < D.K) (hm : 4 ≤ D.m) (n k : Nat) (hk : k < D.K) :
    (winCount D n k : Int) = sumWinLin n (D.m - 1) (D.lo n k) (D.lo n (k + 1)) := by
  have hLU : D.lo n k ≤ D.lo n (k + 1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ k))
  have hhi_le_n : D.lo n (k + 1) ≤ n := by
    have h1 := D.d_le_of_le_lo n k (D.lo n (k + 1)) hK hm hk (Nat.le_refl _)
    have hm1 : 1 ≤ D.m - 1 := by omega
    have h2 : 1 * D.lo n (k + 1) ≤ (D.m - 1) * D.lo n (k + 1) := Nat.mul_le_mul_right _ hm1
    omega
  have hinner : ∀ d', d' < n →
      sumRange n (fun a' => if isWinBool D n k (a' + 1) (d' + 1) then 1 else 0) =
      if D.lo n k < d' + 1 ∧ d' + 1 ≤ D.lo n (k + 1) then n - (D.m - 1) * (d' + 1) else 0 := by
    intro d' _
    refine Or.elim (decEm (D.lo n k < d' + 1 ∧ d' + 1 ≤ D.lo n (k + 1))) (fun hd => ?_) (fun hd => ?_)
    · rw [ite_of_pos hd]
      have hdn : (D.m - 1) * (d' + 1) ≤ n := D.d_le_of_le_lo n k (d' + 1) hK hm hk hd.2
      have hcnt : ∀ t, t ≤ n →
          sumRange t (fun a' => if isWinBool D n k (a' + 1) (d' + 1) then 1 else 0) =
          min t (n - (D.m - 1) * (d' + 1)) := by
        intro t ht
        induction t with
        | zero => simp [sumRange]
        | succ t iht =>
          simp only [sumRange, iht (by omega)]
          unfold isWinBool
          refine Or.elim (decEm (t + 1 + (D.m - 1) * (d' + 1) ≤ n)) (fun ha => ?_) (fun ha => ?_)
          · have hcond : D.lo n k < d' + 1 ∧ d' + 1 ≤ D.lo n (k + 1) ∧ 1 ≤ t + 1 ∧ t + 1 + (D.m - 1) * (d' + 1) ≤ n :=
              ⟨hd.1, hd.2, by omega, ha⟩
            rw [decide_eq_true hcond, ite_of_pos rfl]
            omega
          · have hcond : ¬ (D.lo n k < d' + 1 ∧ d' + 1 ≤ D.lo n (k + 1) ∧ 1 ≤ t + 1 ∧ t + 1 + (D.m - 1) * (d' + 1) ≤ n) := by
              intro ⟨_, _, _, h4⟩; exact ha h4
            rw [decide_eq_false hcond]
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            omega
      have hres := hcnt n (Nat.le_refl n)
      omega
    · rw [ite_of_neg hd]
      rw [sumRange_congr n _ (fun _ => 0)]
      · exact sumRange_zero n
      · intro a' _
        unfold isWinBool
        have hcond : ¬ (D.lo n k < d' + 1 ∧ d' + 1 ≤ D.lo n (k + 1) ∧ 1 ≤ a' + 1 ∧ a' + 1 + (D.m - 1) * (d' + 1) ≤ n) := by
          intro ⟨h1, h2, _, _⟩; exact hd ⟨h1, h2⟩
        rw [decide_eq_false hcond]
        rfl
  unfold winCount
  rw [sumRange_congr n _ _ hinner, sumInt_ofNat]
  let L := D.lo n k
  let U := D.lo n (k + 1)
  have hn_split : n = L + ((U - L) + (n - U)) := by omega
  let f : Nat → Int := fun d' =>
    ((if L < d' + 1 ∧ d' + 1 ≤ U then n - (D.m - 1) * (d' + 1) else 0 : Nat) : Int)
  have hsplit : sumInt n f =
      sumInt L f + (sumInt (U - L) (fun j => f (L + j)) + sumInt (n - U) (fun j => f (L + (U - L + j)))) := by
    have h1 : sumInt n f = sumInt (L + ((U - L) + (n - U))) f := congrArg (fun N => sumInt N f) hn_split
    rw [h1, sumInt_shift, sumInt_shift]
  change sumInt n f = _
  rw [hsplit]
  have hleft : sumInt L f = 0 := by
    rw [sumInt_congr L _ (fun _ => 0)]
    · exact sumInt_zero L
    · intro d' hd'
      simp only [f]
      have hno : ¬ (L < d' + 1 ∧ d' + 1 ≤ U) := by intro ⟨h1, _⟩; omega
      rw [ite_of_neg hno]; rfl
  have hright : sumInt (n - U) (fun j => f (L + (U - L + j))) = 0 := by
    rw [sumInt_congr (n - U) _ (fun _ => 0)]
    · exact sumInt_zero (n - U)
    · intro j _
      simp only [f]
      have hno : ¬ (L < L + (U - L + j) + 1 ∧ L + (U - L + j) + 1 ≤ U) := by intro ⟨_, h2⟩; omega
      rw [ite_of_neg hno]; rfl
  rw [hleft, Int.zero_add, hright, Int.add_zero]
  unfold sumWinLin
  apply sumInt_congr
  intro j hj
  simp only [f]
  have hcond : L < L + j + 1 ∧ L + j + 1 ≤ U := ⟨by omega, by omega⟩
  rw [ite_of_pos hcond]
  have hdn : (D.m - 1) * (L + j + 1) ≤ n := D.d_le_of_le_lo n k (L + j + 1) hK hm hk hcond.2
  have hcast : ((n - (D.m - 1) * (L + j + 1) : Nat) : Int) = (n : Int) - ((D.m - 1 : Nat) : Int) * ((L + j + 1 : Nat) : Int) := by
    omega
  rw [hcast]
  have heq : L + j + 1 = L + 1 + j := by omega
  rw [heq]

/-- Cleared-denominator numerator of `Z_k = (2Q - (m-1)(2k+1)) / (2 Q^2)`. -/
def LemmaBData.Znum (D : LemmaBData) (k : Nat) : Int :=
  2 * (D.Q : Int) - ((D.m - 1 : Nat) : Int) * (2 * (k : Int) + 1)

/-- Pure-integer cleared-denominator core of `count_alg`. -/
theorem count_alg_cleared
    (n B Q U L x y : Int)
    (hB : 0 ≤ B) (hQ : 0 < Q)
    (hU0 : 0 ≤ U)
    (hUx : U * Q ≤ x) (hxU : x - U * Q ≤ Q)
    (hLy : L * Q ≤ y) (hyL : y - L * Q ≤ Q)
    (hyx : y ≤ x) (hBx : B * x ≤ n * Q) :
    ((2 * (x - y) * n * Q - B * (x * x - y * y)) -
      (2 * n * Q * Q + B * (x - y) * Q + B * Q * Q)) ≤
    Q * Q * (2 * (U - L) * n - B * (U * (U + 1) - L * (L + 1))) := by
  let a : Int := x - U * Q
  let b : Int := y - L * Q
  have ha0 : 0 ≤ a := by omega
  have haQ : a ≤ Q := by omega
  have hb0 : 0 ≤ b := by omega
  have hident :
      Q * Q * (2 * (U - L) * n - B * (U * (U + 1) - L * (L + 1))) -
      (2 * (x - y) * n * Q - B * (x * x - y * y)) =
      -(a * (2 * n * Q - B * (x + U * Q))) +
      b * (2 * n * Q - B * (y + L * Q)) -
      B * Q * Q * (U - L) := by
    have h1 : Q * Q * (2 * (U - L) * n) = 2 * (U * Q - L * Q) * n * Q := by
      have t1 : (U - L) * Q = U * Q - L * Q := Int.sub_mul U L Q
      have p1 : (n * (U - L)) * (Q * Q) = ((U - L) * Q) * (n * Q) := by
        calc (n * (U - L)) * (Q * Q)
            = ((U - L) * n) * (Q * Q) := by rw [Int.mul_comm n (U - L)]
          _ = (U - L) * (n * (Q * Q)) := Int.mul_assoc (U - L) n (Q * Q)
          _ = (U - L) * (Q * (n * Q)) := by rw [Int.mul_left_comm n Q Q]
          _ = ((U - L) * Q) * (n * Q) := (Int.mul_assoc (U - L) Q (n * Q)).symm
      calc Q * Q * (2 * (U - L) * n)
          = 2 * (n * (U - L)) * (Q * Q) := by
            rw [Int.mul_comm (Q * Q), Int.mul_assoc 2, Int.mul_comm (U - L) n]
        _ = 2 * ((U - L) * Q) * n * Q := by
            rw [Int.mul_assoc 2, p1, ← Int.mul_assoc 2, ← Int.mul_assoc (2 * ((U - L) * Q)) n Q]
        _ = 2 * (U * Q - L * Q) * n * Q := by rw [t1]
    have h2 : Q * Q * (B * (U * (U + 1) - L * (L + 1))) =
        B * ((U * Q) * (U * Q) - (L * Q) * (L * Q)) + B * Q * Q * (U - L) := by
      have p1 : U * (U + 1) - L * (L + 1) = (U * U - L * L) + (U - L) := by
        rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]; omega
      rw [p1, Int.mul_add, Int.mul_add]
      have p2 : Q * Q * (B * (U * U - L * L)) = B * ((U * Q) * (U * Q) - (L * Q) * (L * Q)) := by
        have q1 : Q * Q * (U * U) = (U * Q) * (U * Q) := by
          calc Q * Q * (U * U) = Q * (Q * (U * U)) := Int.mul_assoc Q Q (U * U)
            _ = Q * (U * (Q * U)) := by rw [Int.mul_left_comm Q U U]
            _ = (Q * U) * (Q * U) := (Int.mul_assoc Q U (Q * U)).symm
            _ = (U * Q) * (U * Q) := by rw [Int.mul_comm Q U]
        have q2 : Q * Q * (L * L) = (L * Q) * (L * Q) := by
          calc Q * Q * (L * L) = Q * (Q * (L * L)) := Int.mul_assoc Q Q (L * L)
            _ = Q * (L * (Q * L)) := by rw [Int.mul_left_comm Q L L]
            _ = (Q * L) * (Q * L) := (Int.mul_assoc Q L (Q * L)).symm
            _ = (L * Q) * (L * Q) := by rw [Int.mul_comm Q L]
        rw [Int.mul_left_comm (Q * Q) B, Int.mul_sub, q1, q2]
      have p3 : Q * Q * (B * (U - L)) = B * Q * Q * (U - L) := by
        rw [← Int.mul_assoc, Int.mul_comm (Q * Q) B, Int.mul_assoc B Q Q]
      rw [p2, p3]
    have h3 : (x * x - (U * Q) * (U * Q)) = a * (x + U * Q) := by
      have : (x - U * Q) * (x + U * Q) = x * x - (U * Q) * (U * Q) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (U * Q) x]; omega
      rw [← this]
    have h4 : (y * y - (L * Q) * (L * Q)) = b * (y + L * Q) := by
      have : (y - L * Q) * (y + L * Q) = y * y - (L * Q) * (L * Q) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (L * Q) y]; omega
      rw [← this]
    have h5 : 2 * (U * Q - L * Q) * n * Q - 2 * (x - y) * n * Q =
        -(a * (2 * n * Q)) + b * (2 * n * Q) := by
      have t1 : (U * Q - L * Q) - (x - y) = -a + b := by omega
      have t2 : 2 * (U * Q - L * Q) * n * Q - 2 * (x - y) * n * Q =
          ((U * Q - L * Q) - (x - y)) * (2 * n * Q) := by
        rw [Int.sub_mul]
        have q1 : 2 * (U * Q - L * Q) * n * Q = (U * Q - L * Q) * (2 * n * Q) := by
          rw [Int.mul_comm 2, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc 2 n Q]
        have q2 : 2 * (x - y) * n * Q = (x - y) * (2 * n * Q) := by
          rw [Int.mul_comm 2, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc 2 n Q]
        rw [q1, q2]
      rw [t2, t1, Int.add_mul, Int.neg_mul]
    rw [Int.mul_sub, h1, h2]
    have h6 : B * (x * x - y * y) - B * ((U * Q) * (U * Q) - (L * Q) * (L * Q)) =
        a * (B * (x + U * Q)) - b * (B * (y + L * Q)) := by
      have : (x * x - y * y) - ((U * Q) * (U * Q) - (L * Q) * (L * Q)) =
          (x * x - (U * Q) * (U * Q)) - (y * y - (L * Q) * (L * Q)) := by omega
      rw [← Int.mul_sub, this, h3, h4, Int.mul_sub]
      rw [Int.mul_left_comm B a, Int.mul_left_comm B b]
    rw [Int.mul_sub a, Int.mul_sub b]
    omega
  have h2nQ : 2 * n * Q = n * Q + n * Q := by
    have : 2 * n = n + n := by omega
    rw [this, Int.add_mul]
  have hxUQ_nn : 0 ≤ x + U * Q := by
    have : 0 ≤ U * Q := Int.mul_nonneg hU0 (Int.le_of_lt hQ)
    omega
  have hB_xUQ_le : B * (x + U * Q) ≤ 2 * n * Q := by
    have h1 : B * (U * Q) ≤ B * x := Int.mul_le_mul_of_nonneg_left hUx hB
    rw [Int.mul_add]; omega
  have hterm1 : a * (2 * n * Q - B * (x + U * Q)) ≤ 2 * n * Q * Q := by
    have h0 : 0 ≤ 2 * n * Q - B * (x + U * Q) := by omega
    have hle1 : a * (2 * n * Q - B * (x + U * Q)) ≤ Q * (2 * n * Q - B * (x + U * Q)) :=
      Int.mul_le_mul_of_nonneg_right haQ h0
    have hle2 : 2 * n * Q - B * (x + U * Q) ≤ 2 * n * Q := by
      have := Int.mul_nonneg hB hxUQ_nn; omega
    have hle3 : Q * (2 * n * Q - B * (x + U * Q)) ≤ Q * (2 * n * Q) :=
      Int.mul_le_mul_of_nonneg_left hle2 (Int.le_of_lt hQ)
    have hcomm : Q * (2 * n * Q) = 2 * n * Q * Q := Int.mul_comm Q (2 * n * Q)
    omega
  have hterm2 : 0 ≤ b * (2 * n * Q - B * (y + L * Q)) := by
    apply Int.mul_nonneg hb0
    have h1 : B * (L * Q) ≤ B * y := Int.mul_le_mul_of_nonneg_left hLy hB
    have h2 : B * y ≤ B * x := Int.mul_le_mul_of_nonneg_left hyx hB
    rw [Int.mul_add]; omega
  have hUL_le : (U - L) * Q ≤ (x - y) + Q := by
    rw [Int.sub_mul]; omega
  have hterm3 : B * Q * Q * (U - L) ≤ B * (x - y) * Q + B * Q * Q := by
    have hBQ : 0 ≤ B * Q := Int.mul_nonneg hB (Int.le_of_lt hQ)
    have hm1 := Int.mul_le_mul_of_nonneg_left hUL_le hBQ
    have hl : B * Q * ((U - L) * Q) = B * Q * Q * (U - L) := by
      rw [Int.mul_comm (U - L) Q, ← Int.mul_assoc]
    have hr : B * Q * ((x - y) + Q) = B * (x - y) * Q + B * Q * Q := by
      rw [Int.mul_add, Int.mul_right_comm B Q (x - y)]
    rw [hl, hr] at hm1
    exact hm1
  omega

/-- **Target Theorem 3:** Exact discrete window-count formula and cleared-denominator lower bound
`N_k ≥ n^2 Z_k - (1 + 1/(2K)) n - (m - 1)/2` for all `m ≥ 4`, `K ≥ 1`, `n ≥ 1`, `k < K`. -/
theorem window_count_closed_form_and_error_bound
    (D : LemmaBData) (hK : 0 < D.K) (hm : 4 ≤ D.m) (n k : Nat) (hk : k < D.K) :
    2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) * (winCount D n k : Int) ≥
      (D.K : Int) * ((n : Int) * (n : Int) * D.Znum k) -
      (D.Q : Int) * (D.Q : Int) * ((2 * (D.K : Int) + 1) * (n : Int) + (D.K : Int) * ((D.m - 1 : Nat) : Int)) := by
  have hQ : 0 < D.Q := Nat.mul_pos hK (by omega)
  have hQi : (0 : Int) < (D.Q : Int) := Int.ofNat_lt.mpr hQ
  have hKi : (0 : Int) < (D.K : Int) := Int.ofNat_lt.mpr hK
  have hLU : D.lo n k ≤ D.lo n (k + 1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ k))
  rw [winCount_eq_sumWinLin D hK hm n k hk]
  have hlin := two_mul_sumWinLin n (D.m - 1) (D.lo n k) (D.lo n (k + 1)) hLU
  let Q : Int := (D.Q : Int)
  let B : Int := ((D.m - 1 : Nat) : Int)
  let K : Int := (D.K : Int)
  let U : Int := (D.lo n (k + 1) : Int)
  let L : Int := (D.lo n k : Int)
  let x : Int := ((k + 1 : Nat) : Int) * (n : Int)
  let y : Int := (k : Int) * (n : Int)
  have hUx : U * Q ≤ x := Int.ofNat_le.mpr (Nat.div_mul_le_self ((k + 1) * n) D.Q)
  have hxU : x - U * Q ≤ Q := by
    have hlt : (k + 1) * n < (D.lo n (k + 1) + 1) * D.Q :=
      (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self _)
    have hlti : x < (U + 1) * Q := by
      have := Int.ofNat_lt.mpr hlt
      simpa [x, U, Q, Int.natCast_mul, Int.natCast_add] using this
    rw [Int.add_mul, Int.one_mul] at hlti
    omega
  have hLy : L * Q ≤ y := Int.ofNat_le.mpr (Nat.div_mul_le_self (k * n) D.Q)
  have hyL : y - L * Q ≤ Q := by
    have hlt : k * n < (D.lo n k + 1) * D.Q :=
      (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self _)
    have hlti : y < (L + 1) * Q := by
      have := Int.ofNat_lt.mpr hlt
      simpa [y, L, Q, Int.natCast_mul, Int.natCast_add] using this
    rw [Int.add_mul, Int.one_mul] at hlti
    omega
  have hyx : y ≤ x := Int.ofNat_le.mpr (Nat.mul_le_mul_right n (Nat.le_succ k))
  have hBx : B * x ≤ (n : Int) * Q := by
    have h1 : (D.m - 1) * ((k + 1) * n) ≤ n * D.Q := by
      unfold LemmaBData.Q
      have h3 : (k + 1) * (D.m - 1) ≤ D.K * (D.m - 1) := Nat.mul_le_mul_right (D.m - 1) hk
      have h4 := Nat.mul_le_mul_left n h3
      have hl : (D.m - 1) * ((k + 1) * n) = n * ((k + 1) * (D.m - 1)) := by
        rw [Nat.mul_comm (k + 1) n, ← Nat.mul_assoc, Nat.mul_comm (D.m - 1) n, Nat.mul_assoc,
            Nat.mul_comm (D.m - 1) (k + 1)]
      rw [hl]; exact h4
    exact Int.ofNat_le.mpr h1
  have hcore := count_alg_cleared (n : Int) B Q U L x y
    (Int.natCast_nonneg (D.m - 1)) hQi
    (Int.natCast_nonneg _) hUx hxU hLy hyL hyx hBx
  have hxy : x - y = (n : Int) := by
    have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    simp only [x, y, this, Int.add_mul, Int.one_mul]; omega
  have hx2y2 : x * x - y * y = (2 * (k : Int) + 1) * ((n : Int) * (n : Int)) := by
    have hsum : x + y = (2 * (k : Int) + 1) * (n : Int) := by
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      simp only [x, y, this, Int.add_mul, Int.one_mul]
      have : (k : Int) * (n : Int) + (k : Int) * (n : Int) = 2 * (k : Int) * (n : Int) := by
        have hk2 : (k : Int) + (k : Int) = 2 * (k : Int) := by omega
        rw [← Int.add_mul, hk2]
      omega
    have hdiff : (x - y) * (x + y) = x * x - y * y := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
    rw [← hdiff, hxy, hsum, Int.mul_left_comm (n : Int) (2 * (k : Int) + 1) (n : Int)]
  have hmain : 2 * (x - y) * (n : Int) * Q - B * (x * x - y * y) = (n : Int) * (n : Int) * D.Znum k := by
    rw [hxy, hx2y2]
    unfold LemmaBData.Znum
    rw [Int.mul_sub]
    have t1 : 2 * (n : Int) * (n : Int) * Q = (n : Int) * (n : Int) * (2 * Q) := by
      rw [Int.mul_comm 2 (n : Int), Int.mul_assoc (n : Int) 2 (n : Int),
          Int.mul_comm 2 (n : Int), ← Int.mul_assoc, Int.mul_assoc ((n : Int) * (n : Int)) 2 Q]
    have t2 : B * ((2 * (k : Int) + 1) * ((n : Int) * (n : Int))) =
        (n : Int) * (n : Int) * (B * (2 * (k : Int) + 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm (B * (2 * (k : Int) + 1)) ((n : Int) * (n : Int))]
    rw [t1, t2]
  have hQeq : Q = K * B := by
    simp [Q, K, B, LemmaBData.Q, Int.natCast_mul]
  have hscaled := Int.mul_le_mul_of_nonneg_left hcore (Int.le_of_lt hKi)
  have hlhs_eq :
      K * ((2 * (x - y) * (n : Int) * Q - B * (x * x - y * y)) -
        (2 * (n : Int) * Q * Q + B * (x - y) * Q + B * Q * Q)) =
      K * ((n : Int) * (n : Int) * D.Znum k) -
      Q * Q * ((2 * K + 1) * (n : Int) + K * B) := by
    rw [hmain, hxy, Int.mul_sub]
    have herr : K * (2 * (n : Int) * Q * Q + B * (n : Int) * Q + B * Q * Q) =
        Q * Q * ((2 * K + 1) * (n : Int) + K * B) := by
      have p1 : K * (2 * (n : Int) * Q * Q) = Q * Q * (2 * K * (n : Int)) := by
        have q1 : 2 * (n : Int) * Q * Q = (2 * (n : Int)) * (Q * Q) := Int.mul_assoc _ Q Q
        rw [q1, ← Int.mul_assoc, Int.mul_comm (K * (2 * (n : Int))) (Q * Q),
            Int.mul_left_comm K 2 (n : Int), ← Int.mul_assoc 2 K (n : Int)]
      have p2 : K * (B * (n : Int) * Q) = Q * Q * (n : Int) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← hQeq, Int.mul_right_comm Q (n : Int) Q]
      have p3 : K * (B * Q * Q) = Q * Q * (K * B) := by
        have q1 : B * Q * Q = B * (Q * Q) := Int.mul_assoc B Q Q
        rw [q1, ← Int.mul_assoc, Int.mul_comm (K * B) (Q * Q)]
      rw [Int.mul_add, Int.mul_add, p1, p2, p3]
      rw [Int.add_mul (2 * K) 1 (n : Int), Int.one_mul, Int.mul_add (Q * Q), Int.mul_add (Q * Q)]
    rw [herr]
  have hrhs_eq :
      K * (Q * Q * (2 * (U - L) * (n : Int) - B * (U * (U + 1) - L * (L + 1)))) =
      2 * (K * Q * Q) * sumWinLin n (D.m - 1) (D.lo n k) (D.lo n (k + 1)) := by
    rw [← hlin]
    have t1 : K * (Q * Q) = K * Q * Q := (Int.mul_assoc K Q Q).symm
    rw [← Int.mul_assoc K (Q * Q), t1, Int.mul_left_comm (K * Q * Q) 2, ← Int.mul_assoc 2 (K * Q * Q)]
  rw [hlhs_eq, hrhs_eq] at hscaled
  exact hscaled

/-- Integer weighted numerator `V_num = ∑_k R_k t_k Znum_k` (so `V = V_num / (2 Q^2)`). -/
def LemmaBData.Vnum (D : LemmaBData) : Int :=
  sumInt D.K (fun k => ((D.R k * D.t k : Nat) : Int) * D.Znum k)

/-- Total integer weight `T_sum = ∑_k R_k t_k`. -/
def LemmaBData.Tsum (D : LemmaBData) : Int :=
  sumInt D.K (fun k => ((D.R k * D.t k : Nat) : Int))

/-- **Target Theorem 4:** Combined cleared-denominator finite-`n` density lower bound for Lemma B:
for every `n ≥ 1` and every 2-coloring `c : Nat → Bool`, dividing by `2 K Q^2 B n^2` yields
`monoCount4 n c / n^2 ≥ (V * A / B) - G / n`. -/
theorem finite_n_density_lower_bound
    (D : LemmaBData) (hK : 0 < D.K) (hm : 4 ≤ D.m)
    (hT : D.WindowMin) (hC : D.CovBound) (n : Nat) (hn : 0 < n) (c : Nat → Bool) :
    (D.A : Int) *
      ((D.K : Int) * ((n : Int) * (n : Int) * D.Vnum) -
       D.Tsum * ((D.Q : Int) * (D.Q : Int) *
         ((2 * (D.K : Int) + 1) * (n : Int) + (D.K : Int) * ((D.m - 1 : Nat) : Int)))) ≤
    2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) * (D.B : Int) * (monoCount4 n c : Int) := by
  have hfin := lemmaB_finite_counting_ineq D hK hm hT hC n hn c
  have hfin_i : (sumRange D.K (fun k => D.R k * D.t k * winCount D n k) : Int) * (D.A : Int) ≤
      (D.B : Int) * (monoCount4 n c : Int) := by
    have := Int.ofNat_le.mpr hfin
    simpa [Int.natCast_mul] using this
  have h2KQ2_nn : 0 ≤ 2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) := by
    have h1 : 0 ≤ (D.K : Int) * (D.Q : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have h2 : 0 ≤ (D.K : Int) * (D.Q : Int) * (D.Q : Int) := Int.mul_nonneg h1 (Int.natCast_nonneg _)
    omega
  let E : Int := (D.Q : Int) * (D.Q : Int) *
      ((2 * (D.K : Int) + 1) * (n : Int) + (D.K : Int) * ((D.m - 1 : Nat) : Int))
  have hsum_ge :
      (D.K : Int) * ((n : Int) * (n : Int) * D.Vnum) - D.Tsum * E ≤
      2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) *
        (sumRange D.K (fun k => D.R k * D.t k * winCount D n k) : Int) := by
    have hlhs :
        (D.K : Int) * ((n : Int) * (n : Int) * D.Vnum) - D.Tsum * E =
        sumInt D.K (fun k =>
          ((D.R k * D.t k : Nat) : Int) * ((D.K : Int) * ((n : Int) * (n : Int) * D.Znum k) - E)) := by
      unfold LemmaBData.Vnum LemmaBData.Tsum
      rw [sumInt_mul_left, sumInt_mul_left, sumInt_mul_right, ← sumInt_sub]
      apply sumInt_congr
      intro k _
      rw [Int.mul_sub]
      have h1 : (D.K : Int) * ((n : Int) * (n : Int) * (((D.R k * D.t k : Nat) : Int) * D.Znum k)) =
          ((D.R k * D.t k : Nat) : Int) * ((D.K : Int) * ((n : Int) * (n : Int) * D.Znum k)) := by
        rw [Int.mul_left_comm ((n : Int) * (n : Int)), Int.mul_left_comm (D.K : Int)]
      rw [h1]
    have hrhs :
        2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) *
          (sumRange D.K (fun k => D.R k * D.t k * winCount D n k) : Int) =
        sumInt D.K (fun k =>
          ((D.R k * D.t k : Nat) : Int) *
            (2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) * (winCount D n k : Int))) := by
      rw [sumInt_ofNat, sumInt_mul_left]
      apply sumInt_congr
      intro k _
      rw [Int.natCast_mul, Int.mul_left_comm]
    rw [hlhs, hrhs]
    apply sumInt_le
    intro k hk
    exact Int.mul_le_mul_of_nonneg_left
      (window_count_closed_form_and_error_bound D hK hm n k hk)
      (Int.natCast_nonneg _)
  have h1 := Int.mul_le_mul_of_nonneg_left hsum_ge (Int.natCast_nonneg D.A)
  have h2 := Int.mul_le_mul_of_nonneg_left hfin_i h2KQ2_nn
  have hcomm1 : (D.A : Int) * (2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) *
      (sumRange D.K (fun k => D.R k * D.t k * winCount D n k) : Int)) =
      2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) *
        ((sumRange D.K (fun k => D.R k * D.t k * winCount D n k) : Int) * (D.A : Int)) := by
    rw [Int.mul_left_comm (D.A : Int), Int.mul_comm (D.A : Int)]
  have hcomm2 : 2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) * ((D.B : Int) * (monoCount4 n c : Int)) =
      2 * ((D.K : Int) * (D.Q : Int) * (D.Q : Int)) * (D.B : Int) * (monoCount4 n c : Int) := by
    rw [← Int.mul_assoc]
  rw [hcomm1] at h1
  rw [hcomm2] at h2
  exact Int.le_trans h1 h2

/-! ### 4. Finite-Grid Coverage Reduction (`Grid.lean` Ported Zero-Mathlib, Zero `Classical.choice`) -/

def LemmaBData.bnd (D : LemmaBData) (s σ j H : Nat) : Nat :=
  min (s * j / σ) (D.m - 1 - 3 * s) + 1 -
    (if H = 0 then 0 else (D.m - 1) - (D.Q * s * σ - s * j * H) / (H * σ))

def binAt (left : Bool) (s H : Nat) : Nat :=
  if left then (H - 1) / s else H / s

def LemmaBData.g (D : LemmaBData) (s k : Nat) : Nat :=
  if k < D.K then D.R k * D.W k s else 0

def LemmaBData.val (D : LemmaBData) (left : Bool) (σ j H : Nat) : Nat :=
  sumRange D.S (fun s' => D.g (s' + 1) (binAt left (s' + 1) H) * D.bnd (s' + 1) σ j H)

def LemmaBData.gridRow (D : LemmaBData) (s0 k0 : Nat) : Bool :=
  allRange D.S (fun σ' => allRange (D.m - 3 * (σ' + 1)) (fun j =>
    Nat.ble (D.val true (σ' + 1) j ((s0 + 1) * k0) * D.A) D.B &&
    Nat.ble (D.val false (σ' + 1) j ((s0 + 1) * k0) * D.A) D.B))

def LemmaBData.gridOK (D : LemmaBData) : Bool :=
  allRange D.S (fun s0 => allRange (D.K + 1) (fun k0 => D.gridRow s0 k0))

theorem LemmaBData.gridOK_spec (D : LemmaBData) (h : D.gridOK = true)
    (s0 k0 σ' j : Nat) (hs0 : s0 < D.S) (hk0 : k0 < D.K + 1)
    (hσ : σ' < D.S) (hj : j < D.m - 3 * (σ' + 1)) (left : Bool) :
    D.val left (σ' + 1) j ((s0 + 1) * k0) * D.A ≤ D.B := by
  have h1 := allRange_spec _ _ h s0 hs0
  have h2 := allRange_spec _ _ h1 k0 hk0
  unfold LemmaBData.gridRow at h2
  have h3 := allRange_spec _ _ h2 σ' hσ
  have h4 := allRange_spec _ _ h3 j hj
  rw [Bool.and_eq_true] at h4
  cases left
  · exact Nat.le_of_ble_eq_true h4.2
  · exact Nat.le_of_ble_eq_true h4.1

theorem LemmaBData.card_le_bnd (D : LemmaBData) (s σ j H : Nat)
    (hs3 : 3 * s ≤ D.m - 1) (hσ : 0 < σ) (P : Nat → Bool)
    (hP : ∀ i, i < D.m - 3 * s → P i = true →
      i * σ ≤ s * j ∧ (D.m - 1 - i) * H * σ + s * j * H ≤ D.Q * s * σ) :
    sumRange (D.m - 3 * s) (fun i => if P i then 1 else 0) ≤ D.bnd s σ j H := by
  have _ := hs3
  unfold LemmaBData.bnd
  let hi := min (s * j / σ) (D.m - 1 - 3 * s)
  let lo := if H = 0 then 0 else (D.m - 1) - (D.Q * s * σ - s * j * H) / (H * σ)
  have hle : sumRange (D.m - 3 * s) (fun i => if P i then 1 else 0) ≤
      sumRange (D.m - 3 * s) (fun i => if lo ≤ i ∧ i ≤ hi then 1 else 0) := by
    apply sumRange_le
    intro i him
    cases hpi : P i
    · simp
    · simp only [ite_true]
      obtain ⟨h1, h2⟩ := hP i him hpi
      have hi1 : i ≤ s * j / σ := (Nat.le_div_iff_mul_le hσ).mpr h1
      have hi2 : i ≤ D.m - 1 - 3 * s := by omega
      have hlo : lo ≤ i := by
        simp only [lo]
        refine Or.elim (decEm (H = 0)) (fun hH => ?_) (fun hH => ?_)
        · rw [ite_of_pos hH]; exact Nat.zero_le _
        · rw [ite_of_neg hH]
          have hpos : 0 < H * σ := Nat.mul_pos (Nat.pos_of_ne_zero hH) hσ
          have h3 : (D.m - 1 - i) * (H * σ) ≤ D.Q * s * σ - s * j * H := by
            rw [← Nat.mul_assoc]; omega
          have h4 : D.m - 1 - i ≤ (D.Q * s * σ - s * j * H) / (H * σ) :=
            (Nat.le_div_iff_mul_le hpos).mpr h3
          omega
      have hcond : lo ≤ i ∧ i ≤ hi := ⟨hlo, by omega⟩
      rw [ite_of_pos hcond]
      exact Nat.le_refl 1
  exact Nat.le_trans hle (sumRange_interval_le (D.m - 3 * s) lo hi)

def findMaxBreakInner (D : LemmaBData) (e n s0 : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := findMaxBreakInner D e n s0 k acc
    if (s0 + 1) * k * n ≤ e * D.Q && (acc'.1 + 1) * acc'.2 ≤ (s0 + 1) * k then (s0, k) else acc'

def findMaxBreakOuter (D : LemmaBData) (e n : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, acc => acc
  | s + 1, acc =>
    let acc' := findMaxBreakOuter D e n s acc
    findMaxBreakInner D e n s (D.K + 1) acc'

theorem findMaxBreakInner_spec (D : LemmaBData) (e n s0 Klim : Nat) (acc : Nat × Nat)
    (hs0 : s0 < D.S)
    (hacc_v : acc.1 < D.S ∧ acc.2 < D.K + 1 ∧ (acc.1 + 1) * acc.2 * n ≤ e * D.Q)
    (hKlim : Klim ≤ D.K + 1) :
    let res := findMaxBreakInner D e n s0 Klim acc
    res.1 < D.S ∧ res.2 < D.K + 1 ∧ (res.1 + 1) * res.2 * n ≤ e * D.Q ∧
    (acc.1 + 1) * acc.2 ≤ (res.1 + 1) * res.2 ∧
    (∀ k, k < Klim → (s0 + 1) * k * n ≤ e * D.Q → (s0 + 1) * k ≤ (res.1 + 1) * res.2) := by
  induction Klim with
  | zero =>
    simp only [findMaxBreakInner]
    exact ⟨hacc_v.1, hacc_v.2.1, hacc_v.2.2, Nat.le_refl _, fun k hk _ => by omega⟩
  | succ k ih =>
    have hprev := ih (by omega)
    let acc' := findMaxBreakInner D e n s0 k acc
    simp only [findMaxBreakInner]
    refine Or.elim (decEm ((s0 + 1) * k * n ≤ e * D.Q ∧ (acc'.1 + 1) * acc'.2 ≤ (s0 + 1) * k)) (fun hcond => ?_) (fun hcond => ?_)
    · have hbt : (decide ((s0 + 1) * k * n ≤ e * D.Q) && decide ((acc'.1 + 1) * acc'.2 ≤ (s0 + 1) * k)) = true := by
        simp [hcond.1, hcond.2]
      change (if (decide ((s0 + 1) * k * n ≤ e * D.Q) && decide ((acc'.1 + 1) * acc'.2 ≤ (s0 + 1) * k)) = true
              then (s0, k) else acc').1 < D.S ∧ _
      rw [hbt, ite_of_pos rfl]
      refine ⟨hs0, by omega, hcond.1, Nat.le_trans hprev.2.2.2.1 hcond.2, ?_⟩
      intro j hj hjle
      refine Or.elim (decEm (j = k)) (fun hjk => ?_) (fun hjk => ?_)
      · subst hjk; exact Nat.le_refl _
      · exact Nat.le_trans (hprev.2.2.2.2 j (by omega) hjle) hcond.2
    · have hbf : (decide ((s0 + 1) * k * n ≤ e * D.Q) && decide ((acc'.1 + 1) * acc'.2 ≤ (s0 + 1) * k)) = false := by
        refine Or.elim (decEm ((s0 + 1) * k * n ≤ e * D.Q)) (fun h1 => ?_) (fun h1 => ?_)
        · have h2 : ¬ ((acc'.1 + 1) * acc'.2 ≤ (s0 + 1) * k) := fun h => hcond ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      change (if (decide ((s0 + 1) * k * n ≤ e * D.Q) && decide ((acc'.1 + 1) * acc'.2 ≤ (s0 + 1) * k)) = true
              then (s0, k) else acc').1 < D.S ∧ _
      rw [hbf]
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1, ?_⟩
      intro j hj hjle
      refine Or.elim (decEm (j = k)) (fun hjk => ?_) (fun hjk => ?_)
      · subst hjk
        have h2 : ¬ ((acc'.1 + 1) * acc'.2 ≤ (s0 + 1) * j) := fun h => hcond ⟨hjle, h⟩
        clear hcond
        change (s0 + 1) * j ≤ (acc'.1 + 1) * acc'.2
        omega
      · exact hprev.2.2.2.2 j (by omega) hjle

theorem findMaxBreakOuter_spec (D : LemmaBData) (e n Slim : Nat) (acc : Nat × Nat)
    (hacc_v : acc.1 < D.S ∧ acc.2 < D.K + 1 ∧ (acc.1 + 1) * acc.2 * n ≤ e * D.Q)
    (hSlim : Slim ≤ D.S) :
    let res := findMaxBreakOuter D e n Slim acc
    res.1 < D.S ∧ res.2 < D.K + 1 ∧ (res.1 + 1) * res.2 * n ≤ e * D.Q ∧
    (acc.1 + 1) * acc.2 ≤ (res.1 + 1) * res.2 ∧
    (∀ s' k, s' < Slim → k < D.K + 1 → (s' + 1) * k * n ≤ e * D.Q → (s' + 1) * k ≤ (res.1 + 1) * res.2) := by
  induction Slim with
  | zero =>
    simp only [findMaxBreakOuter]
    exact ⟨hacc_v.1, hacc_v.2.1, hacc_v.2.2, Nat.le_refl _, fun s' _ hs' _ _ => by omega⟩
  | succ s ih =>
    have hprev := ih (by omega)
    let acc' := findMaxBreakOuter D e n s acc
    have hcur := findMaxBreakInner_spec D e n s (D.K + 1) acc' (by omega)
      ⟨hprev.1, hprev.2.1, hprev.2.2.1⟩ (Nat.le_refl _)
    simp only [findMaxBreakOuter]
    refine ⟨hcur.1, hcur.2.1, hcur.2.2.1, Nat.le_trans hprev.2.2.2.1 hcur.2.2.2.1, ?_⟩
    intro s' k hs' hk hle
    refine Or.elim (decEm (s' = s)) (fun hss => ?_) (fun hss => ?_)
    · subst hss; exact hcur.2.2.2.2 k hk hle
    · exact Nat.le_trans (hprev.2.2.2.2 s' k (by omega) hk hle) hcur.2.2.2.1

theorem ray_le_trans (a b c d e f : Nat) (hd : 0 < d) (h1 : a * d ≤ b * c) (h2 : c * f ≤ d * e) :
    a * f ≤ b * e := by
  have m1 : a * f * d = (a * d) * f := by rw [Nat.mul_right_comm]
  have m2 : (a * d) * f ≤ (b * c) * f := Nat.mul_le_mul_right f h1
  have m3 : (b * c) * f = b * (c * f) := Nat.mul_assoc b c f
  have m4 : b * (c * f) ≤ b * (d * e) := Nat.mul_le_mul_left b h2
  have m5 : b * (d * e) = (b * e) * d := by rw [Nat.mul_comm d e, ← Nat.mul_assoc]
  have htot : a * f * d ≤ b * e * d := by
    rw [m1]; exact Nat.le_trans m2 (by rw [m3]; exact Nat.le_trans m4 (by rw [m5]; exact Nat.le_refl _))
  exact Nat.le_of_mul_le_mul_right htot hd

def findMaxRayInner (D : LemmaBData) (b e σ' : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, acc => acc
  | j + 1, acc =>
    let acc' := findMaxRayInner D b e σ' j acc
    if j * e ≤ (σ' + 1) * b && acc'.2 * (σ' + 1) ≤ j * (acc'.1 + 1) then (σ', j) else acc'

def findMaxRayOuter (D : LemmaBData) (b e : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, acc => acc
  | σ + 1, acc =>
    let acc' := findMaxRayOuter D b e σ acc
    findMaxRayInner D b e σ (D.m - 3 * (σ + 1)) acc'

theorem findMaxRayInner_spec (D : LemmaBData) (b e σ' Jlim : Nat) (acc : Nat × Nat)
    (hσ : σ' < D.S)
    (hacc_v : acc.1 < D.S ∧ acc.2 < D.m - 3 * (acc.1 + 1) ∧ acc.2 * e ≤ (acc.1 + 1) * b)
    (hJlim : Jlim ≤ D.m - 3 * (σ' + 1)) :
    let res := findMaxRayInner D b e σ' Jlim acc
    res.1 < D.S ∧ res.2 < D.m - 3 * (res.1 + 1) ∧ res.2 * e ≤ (res.1 + 1) * b ∧
    acc.2 * (res.1 + 1) ≤ res.2 * (acc.1 + 1) ∧
    (∀ j, j < Jlim → j * e ≤ (σ' + 1) * b → j * (res.1 + 1) ≤ res.2 * (σ' + 1)) := by
  induction Jlim with
  | zero =>
    simp only [findMaxRayInner]
    exact ⟨hacc_v.1, hacc_v.2.1, hacc_v.2.2, Nat.le_refl _, fun j hj _ => by omega⟩
  | succ j ih =>
    have hprev := ih (by omega)
    let acc' := findMaxRayInner D b e σ' j acc
    simp only [findMaxRayInner]
    refine Or.elim (decEm (j * e ≤ (σ' + 1) * b ∧ acc'.2 * (σ' + 1) ≤ j * (acc'.1 + 1))) (fun hcond => ?_) (fun hcond => ?_)
    · have hbt : (decide (j * e ≤ (σ' + 1) * b) && decide (acc'.2 * (σ' + 1) ≤ j * (acc'.1 + 1))) = true := by
        simp [hcond.1, hcond.2]
      change (if (decide (j * e ≤ (σ' + 1) * b) && decide (acc'.2 * (σ' + 1) ≤ j * (acc'.1 + 1))) = true
              then (σ', j) else acc').1 < D.S ∧ _
      rw [hbt, ite_of_pos rfl]
      have htrans_acc : acc.2 * (σ' + 1) ≤ j * (acc.1 + 1) := by
        have h1 : acc.2 * (acc'.1 + 1) ≤ (acc.1 + 1) * acc'.2 := by
          rw [Nat.mul_comm (acc.1 + 1) acc'.2]; exact hprev.2.2.2.1
        have h2 : acc'.2 * (σ' + 1) ≤ (acc'.1 + 1) * j := by
          rw [Nat.mul_comm (acc'.1 + 1) j]; exact hcond.2
        have h3 := ray_le_trans acc.2 (acc.1 + 1) acc'.2 (acc'.1 + 1) j (σ' + 1) (Nat.succ_pos _) h1 h2
        rw [Nat.mul_comm (acc.1 + 1) j] at h3
        exact h3
      refine ⟨hσ, by omega, hcond.1, htrans_acc, ?_⟩
      intro i hi hile
      refine Or.elim (decEm (i = j)) (fun hij => ?_) (fun hij => ?_)
      · subst hij; dsimp only; rw [Nat.mul_comm]; exact Nat.le_refl _
      · have hi1 := hprev.2.2.2.2 i (by omega) hile
        have h1 : i * (acc'.1 + 1) ≤ (σ' + 1) * acc'.2 := by
          rw [Nat.mul_comm (σ' + 1) acc'.2]; exact hi1
        have h2 : acc'.2 * (σ' + 1) ≤ (acc'.1 + 1) * j := by
          rw [Nat.mul_comm (acc'.1 + 1) j]; exact hcond.2
        have h3 := ray_le_trans i (σ' + 1) acc'.2 (acc'.1 + 1) j (σ' + 1) (Nat.succ_pos _) h1 h2
        rw [Nat.mul_comm (σ' + 1) j] at h3
        exact h3
    · have hbf : (decide (j * e ≤ (σ' + 1) * b) && decide (acc'.2 * (σ' + 1) ≤ j * (acc'.1 + 1))) = false := by
        refine Or.elim (decEm (j * e ≤ (σ' + 1) * b)) (fun h1 => ?_) (fun h1 => ?_)
        · have h2 : ¬ (acc'.2 * (σ' + 1) ≤ j * (acc'.1 + 1)) := fun h => hcond ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      change (if (decide (j * e ≤ (σ' + 1) * b) && decide (acc'.2 * (σ' + 1) ≤ j * (acc'.1 + 1))) = true
              then (σ', j) else acc').1 < D.S ∧ _
      rw [hbf]
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1, ?_⟩
      intro i hi hile
      refine Or.elim (decEm (i = j)) (fun hij => ?_) (fun hij => ?_)
      · subst hij
        have h2 : ¬ (acc'.2 * (σ' + 1) ≤ i * (acc'.1 + 1)) := fun h => hcond ⟨hile, h⟩
        clear hcond
        change i * (acc'.1 + 1) ≤ acc'.2 * (σ' + 1)
        omega
      · exact hprev.2.2.2.2 i (by omega) hile

theorem findMaxRayOuter_spec (D : LemmaBData) (b e Slim : Nat) (acc : Nat × Nat)
    (hacc_v : acc.1 < D.S ∧ acc.2 < D.m - 3 * (acc.1 + 1) ∧ acc.2 * e ≤ (acc.1 + 1) * b)
    (hSlim : Slim ≤ D.S) :
    let res := findMaxRayOuter D b e Slim acc
    res.1 < D.S ∧ res.2 < D.m - 3 * (res.1 + 1) ∧ res.2 * e ≤ (res.1 + 1) * b ∧
    acc.2 * (res.1 + 1) ≤ res.2 * (acc.1 + 1) ∧
    (∀ s' i, s' < Slim → i < D.m - 3 * (s' + 1) → i * e ≤ (s' + 1) * b →
      i * (res.1 + 1) ≤ res.2 * (s' + 1)) := by
  induction Slim with
  | zero =>
    simp only [findMaxRayOuter]
    exact ⟨hacc_v.1, hacc_v.2.1, hacc_v.2.2, Nat.le_refl _, fun s' _ hs' _ _ => by omega⟩
  | succ σ ih =>
    have hprev := ih (by omega)
    let acc' := findMaxRayOuter D b e σ acc
    have hcur := findMaxRayInner_spec D b e σ (D.m - 3 * (σ + 1)) acc' (by omega)
      ⟨hprev.1, hprev.2.1, hprev.2.2.1⟩ (Nat.le_refl _)
    let res := findMaxRayInner D b e σ (D.m - 3 * (σ + 1)) acc'
    simp only [findMaxRayOuter]
    have htrans : ∀ x d, x * (acc'.1 + 1) ≤ acc'.2 * d → x * (res.1 + 1) ≤ res.2 * d := by
      intro x d hx
      have h1 : x * (acc'.1 + 1) ≤ d * acc'.2 := by rw [Nat.mul_comm d acc'.2]; exact hx
      have h2 : acc'.2 * (res.1 + 1) ≤ (acc'.1 + 1) * res.2 := by
        rw [Nat.mul_comm (acc'.1 + 1) res.2]; exact hcur.2.2.2.1
      have h3 := ray_le_trans x d acc'.2 (acc'.1 + 1) res.2 (res.1 + 1) (Nat.succ_pos _) h1 h2
      rw [Nat.mul_comm d res.2] at h3
      exact h3
    refine ⟨hcur.1, hcur.2.1, hcur.2.2.1, htrans acc.2 (acc.1 + 1) hprev.2.2.2.1, ?_⟩
    intro s' i hs' hi hile
    refine Or.elim (decEm (s' = σ)) (fun hss => ?_) (fun hss => ?_)
    · subst hss; exact hcur.2.2.2.2 i hi hile
    · exact htrans i (s' + 1) (hprev.2.2.2.2 s' i (by omega) hi hile)

/-- **Target Theorem 5:** Complete zero-Mathlib proof of `Grid.covBound_of_grid`:
the finite grid check `D.gridOK = true` implies `D.CovBound` for all `b, e, n` with `e > 0, n > 0`. -/
theorem covBound_of_grid (D : LemmaBData) (hK : 0 < D.K) (hm : 4 ≤ D.m) (h : D.gridOK = true) :
    D.CovBound := by
  have _ := hK
  intro b e n he hn
  have hS : 0 < D.S := by unfold LemmaBData.S; omega
  have hm3 : 0 < D.m - 3 * (0 + 1) := by omega
  have hbrk := findMaxBreakOuter_spec D e n D.S (0, 0) ⟨hS, Nat.succ_pos D.K, by simp⟩ (Nat.le_refl _)
  let pB := findMaxBreakOuter D e n D.S (0, 0)
  let s0 := pB.1
  let k0 := pB.2
  let H := (s0 + 1) * k0
  have hs0 : s0 < D.S := hbrk.1
  have hk0 : k0 < D.K + 1 := hbrk.2.1
  have hle : H * n ≤ e * D.Q := hbrk.2.2.1
  have hHmax : ∀ s' k, s' < D.S → k < D.K + 1 → (s' + 1) * k * n ≤ e * D.Q → (s' + 1) * k ≤ H :=
    hbrk.2.2.2.2
  have hray := findMaxRayOuter_spec D b e D.S (0, 0) ⟨hS, hm3, by simp⟩ (Nat.le_refl _)
  let pR := findMaxRayOuter D b e D.S (0, 0)
  let σ' := pR.1
  let j := pR.2
  have hσ : σ' < D.S := hray.1
  have hj : j < D.m - 3 * (σ' + 1) := hray.2.1
  have hje : j * e ≤ (σ' + 1) * b := hray.2.2.1
  have hrmax : ∀ s' i, s' < D.S → i < D.m - 3 * (s' + 1) → i * e ≤ (s' + 1) * b →
      i * (σ' + 1) ≤ (s' + 1) * j := by
    intro s' i h1 h2 h3
    have hr := hray.2.2.2.2 s' i h1 h2 h3
    rw [Nat.mul_comm (s' + 1) j]
    exact hr
  let left : Bool := decide (e * D.Q = H * n)
  have hact : ∀ k s' i, k < D.K → s' < D.S → i < D.m - 3 * (s' + 1) →
      inPolyBool D b e n k (s' + 1) i = true →
      k = binAt left (s' + 1) H ∧ i * (σ' + 1) ≤ (s' + 1) * j ∧
        (D.m - 1 - i) * H * (σ' + 1) + (s' + 1) * j * H ≤ D.Q * (s' + 1) * (σ' + 1) := by
    intro k s' i hk hs hi hPb
    have hP := (inPolyBool_eq_true D b e n k (s' + 1) i).mp hPb
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hP
    refine ⟨?_, hrmax s' i hs hi hp3, ?_⟩
    · refine Or.elim (decEm (e * D.Q = H * n)) (fun hc => ?_) (fun hc => ?_)
      · have hl : left = true := decide_eq_true hc
        rw [hl]
        simp only [binAt, ite_true]
        have h1 : (s' + 1) * k < H := by
          rw [hc] at hp1; exact nat_lt_of_mul_lt_mul_right hp1
        have h2 : H ≤ (s' + 1) * (k + 1) := by
          rw [hc] at hp2; exact Nat.le_of_mul_le_mul_right hp2 hn
        have hlo : k * (s' + 1) ≤ H - 1 := by rw [Nat.mul_comm]; omega
        have hhi : H - 1 < (k + 1) * (s' + 1) := by rw [Nat.mul_comm]; omega
        exact (Nat.div_eq_of_lt_le hlo hhi).symm
      · have hl : left = false := decide_eq_false hc
        rw [hl]
        simp only [binAt, Bool.false_eq_true, ite_false]
        have h0 : H * n < e * D.Q := Nat.lt_of_le_of_ne hle (fun hEq => hc hEq.symm)
        have h1 : (s' + 1) * k ≤ H := hHmax s' k hs (by omega) (Nat.le_of_lt hp1)
        have h2 : H < (s' + 1) * (k + 1) :=
          nat_lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h0 hp2)
        have hlo : k * (s' + 1) ≤ H := by rw [Nat.mul_comm]; exact h1
        have hhi : H < (k + 1) * (s' + 1) := by rw [Nat.mul_comm]; exact h2
        exact (Nat.div_eq_of_lt_le hlo hhi).symm
    · let v := D.m - 1 - i
      apply Nat.le_of_mul_le_mul_left _ he
      have e1 : e * (v * H * (σ' + 1) + (s' + 1) * j * H) =
          H * ((σ' + 1) * (v * e) + (s' + 1) * (j * e)) := by
        rw [Nat.mul_add e, Nat.mul_add H]
        have p1 : e * (v * H * (σ' + 1)) = H * ((σ' + 1) * (v * e)) := by
          rw [Nat.mul_comm v H, Nat.mul_assoc H v (σ' + 1), Nat.mul_left_comm e H,
              Nat.mul_comm v (σ' + 1), Nat.mul_left_comm e (σ' + 1) v, Nat.mul_comm e v]
        have p2 : e * ((s' + 1) * j * H) = H * ((s' + 1) * (j * e)) := by
          rw [Nat.mul_comm ((s' + 1) * j) H, Nat.mul_left_comm e H,
              Nat.mul_left_comm e (s' + 1) j, Nat.mul_comm e j]
        rw [p1, p2]
      have e2 : H * ((σ' + 1) * (v * e) + (s' + 1) * (j * e)) ≤
          H * ((σ' + 1) * (v * e) + (s' + 1) * ((σ' + 1) * b)) :=
        Nat.mul_le_mul_left H (Nat.add_le_add_left (Nat.mul_le_mul_left (s' + 1) hje) _)
      have e3 : H * ((σ' + 1) * (v * e) + (s' + 1) * ((σ' + 1) * b)) =
          H * (σ' + 1) * ((s' + 1) * b + v * e) := by
        rw [Nat.mul_left_comm (s' + 1) (σ' + 1) b, ← Nat.mul_add (σ' + 1), ← Nat.mul_assoc,
            Nat.add_comm (v * e)]
      have e4 : H * (σ' + 1) * ((s' + 1) * b + v * e) ≤ H * (σ' + 1) * ((s' + 1) * n) :=
        Nat.mul_le_mul_left _ hp4
      have e5 : H * (σ' + 1) * ((s' + 1) * n) = (σ' + 1) * (s' + 1) * (H * n) := by
        rw [Nat.mul_assoc H (σ' + 1), Nat.mul_left_comm H (σ' + 1),
            Nat.mul_left_comm H (s' + 1) n, ← Nat.mul_assoc (σ' + 1) (s' + 1) (H * n)]
      have e6 : (σ' + 1) * (s' + 1) * (H * n) ≤ (σ' + 1) * (s' + 1) * (e * D.Q) :=
        Nat.mul_le_mul_left _ hle
      have e7 : (σ' + 1) * (s' + 1) * (e * D.Q) = e * (D.Q * (s' + 1) * (σ' + 1)) := by
        rw [Nat.mul_left_comm ((σ' + 1) * (s' + 1)) e D.Q]
        apply congrArg (e * ·)
        rw [Nat.mul_comm ((σ' + 1) * (s' + 1)) D.Q, Nat.mul_comm (σ' + 1) (s' + 1), ← Nat.mul_assoc]
      rw [e1]
      exact Nat.le_trans e2 (by rw [e3]; exact Nat.le_trans e4 (by rw [e5]; exact Nat.le_trans e6 (by rw [e7]; exact Nat.le_refl _)))
  have hstep : ∀ s', s' < D.S →
      sumRange D.K (fun k => sumRange (D.m - 3 * (s' + 1)) (fun i =>
        if inPolyBool D b e n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0)) ≤
      D.g (s' + 1) (binAt left (s' + 1) H) * D.bnd (s' + 1) (σ' + 1) j H := by
    intro s' hs
    have hs3 : 3 * (s' + 1) ≤ D.m - 1 := by unfold LemmaBData.S at hs; omega
    let ks := binAt left (s' + 1) H
    have hterm : ∀ k, k < D.K →
        sumRange (D.m - 3 * (s' + 1)) (fun i =>
          if inPolyBool D b e n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0) ≤
        if k = ks then D.R k * D.W k (s' + 1) * D.bnd (s' + 1) (σ' + 1) j H else 0 := by
      intro k hk
      refine Or.elim (decEm (k = ks)) (fun hkk => ?_) (fun hkk => ?_)
      · rw [ite_of_pos hkk]
        have hpull : sumRange (D.m - 3 * (s' + 1)) (fun i =>
            if inPolyBool D b e n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0) =
          D.R k * D.W k (s' + 1) * sumRange (D.m - 3 * (s' + 1)) (fun i =>
            if inPolyBool D b e n k (s' + 1) i then 1 else 0) := by
          rw [sumRange_mul_left]
          apply sumRange_congr; intro i _
          cases inPolyBool D b e n k (s' + 1) i <;> simp
        rw [hpull]
        apply Nat.mul_le_mul_left
        apply D.card_le_bnd (s' + 1) (σ' + 1) j H hs3 (Nat.succ_pos _)
        intro i hi hPb
        exact (hact k s' i hk hs hi hPb).2
      · rw [ite_of_neg hkk]
        have hzero : sumRange (D.m - 3 * (s' + 1)) (fun i =>
            if inPolyBool D b e n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0) = 0 := by
          rw [sumRange_congr _ _ (fun _ => 0)]
          · exact sumRange_zero _
          · intro i hi
            cases hPb : inPolyBool D b e n k (s' + 1) i
            · simp
            · exact absurd (hact k s' i hk hs hi hPb).1 hkk
        omega
    have h1 := sumRange_le D.K _ _ hterm
    rw [sumRange_ite_eq] at h1
    refine Nat.le_trans h1 ?_
    unfold LemmaBData.g
    refine Or.elim (decEm (ks < D.K)) (fun hks => ?_) (fun hks => ?_)
    · rw [ite_of_pos hks, ite_of_pos hks]; exact Nat.le_refl _
    · rw [ite_of_neg hks, ite_of_neg hks]; exact Nat.zero_le _
  have hcov : D.cov b e n ≤ D.val left (σ' + 1) j H := by
    unfold LemmaBData.cov LemmaBData.val
    rw [sumRange_swap]
    exact sumRange_le D.S _ _ hstep
  exact Nat.le_trans (Nat.mul_le_mul_right D.A hcov) (D.gridOK_spec h s0 k0 σ' j hs0 hk0 hσ hj left)

/-! ### 5. Van der Waerden Backtracking Verifier Soundness & `W(2, 4) > 34` Witness -/

def endsMono (x : Nat → Bool) (S p : Nat) : Bool :=
  anyRange S (fun s' =>
    decide (3 * (s' + 1) ≤ p) && (x (p - 3 * (s' + 1)) == x p) &&
      (x (p - 2 * (s' + 1)) == x p) && (x (p - (s' + 1)) == x p))

def setAt (x : Nat → Bool) (p : Nat) (c : Bool) : Nat → Bool :=
  fun j => if j = p then c else x j

def vdwSearch (S : Nat) : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | f + 1, p, x =>
    (endsMono (setAt x p true) S p || vdwSearch S f (p + 1) (setAt x p true)) &&
    (endsMono (setAt x p false) S p || vdwSearch S f (p + 1) (setAt x p false))

/-- Explicit 34-bit coloring avoiding all monochromatic 4-APs (`W(2, 4) > 34`). -/
def vdwWitness34 : List Bool :=
  [false, false, true, false, false, false, true, true, true, false, true, false,
   false, true, false, false, false, true, true, true, false, true, false, false,
   true, false, false, false, true, true, true, false, true, true]

def hasNoMono4AP (w : List Bool) : Bool :=
  let m := w.length
  let S := (m - 1) / 3
  allRange S (fun s' =>
    let s := s' + 1
    allRange (m - 3 * s) (fun i =>
      let c0 := listGetD w i false
      !((listGetD w (i + s) false == c0) && (listGetD w (i + 2 * s) false == c0) && (listGetD w (i + 3 * s) false == c0))))

theorem vdwSearch_sound_aux (S : Nat) :
    ∀ (f p : Nat) (x z : Nat → Bool),
      vdwSearch S f p x = true →
      (∀ j, j < p → z j = x j) →
      ∃ s', s' < S ∧ ∃ q, q < p + f ∧ 3 * (s' + 1) ≤ q ∧
        z (q - 3 * (s' + 1)) = z q ∧ z (q - 2 * (s' + 1)) = z q ∧ z (q - (s' + 1)) = z q := by
  intro f
  induction f with
  | zero => intro p x z h _; simp [vdwSearch] at h
  | succ f ih =>
    intro p x z h hz
    simp only [vdwSearch, Bool.and_eq_true] at h
    have hbranch : ∀ col : Bool, col = z p →
        (endsMono (setAt x p col) S p || vdwSearch S f (p + 1) (setAt x p col)) = true →
        ∃ s', s' < S ∧ ∃ q, q < p + (f + 1) ∧ 3 * (s' + 1) ≤ q ∧
          z (q - 3 * (s' + 1)) = z q ∧ z (q - 2 * (s' + 1)) = z q ∧ z (q - (s' + 1)) = z q := by
      intro col hcol hbr
      have hagree : ∀ j, j < p + 1 → z j = setAt x p col j := by
        intro j hj
        unfold setAt
        refine Or.elim (decEm (j = p)) (fun hjp => ?_) (fun hjp => ?_)
        · simp [hjp, hcol]
        · simp [hjp, hz j (by omega)]
      rw [Bool.or_eq_true] at hbr
      cases hbr with
      | inl hend =>
        unfold endsMono at hend
        obtain ⟨s', hs', hp⟩ := anyRange_spec _ _ hend
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        obtain ⟨⟨⟨h3, h1⟩, h2⟩, h4⟩ := hp
        refine ⟨s', hs', p, by omega, h3, ?_, ?_, ?_⟩
        · rw [hagree _ (by omega), hagree p (by omega)]; exact h1
        · rw [hagree _ (by omega), hagree p (by omega)]; exact h2
        · rw [hagree _ (by omega), hagree p (by omega)]; exact h4
      | inr hrec =>
        obtain ⟨s', hs', q, hq, rest⟩ := ih (p + 1) (setAt x p col) z hrec hagree
        exact ⟨s', hs', q, by omega, rest⟩
    cases hzp : z p
    · exact hbranch false hzp.symm h.2
    · exact hbranch true hzp.symm h.1

/-- **Target Theorem 6:** Soundness of the `vdwSearch` backtracking verifier, exact color-swap
invariance of monochromatic 4-APs, and kernel verification that `vdwWitness34` has length 34 and
contains zero monochromatic 4-APs (`W(2, 4) > 34`). -/
theorem vdw_search_sound_and_len34_witness :
    (∀ (S f p : Nat) (x z : Nat → Bool),
      vdwSearch S f p x = true →
      (∀ j, j < p → z j = x j) →
      ∃ s', s' < S ∧ ∃ q, q < p + f ∧ 3 * (s' + 1) ≤ q ∧
        z (q - 3 * (s' + 1)) = z q ∧ z (q - 2 * (s' + 1)) = z q ∧ z (q - (s' + 1)) = z q) ∧
    (∀ (n : Nat) (c : Nat → Bool), monoCount4 n (fun i => !(c i)) = monoCount4 n c) ∧
    (vdwWitness34.length = 34 ∧ hasNoMono4AP vdwWitness34 = true) := by
  refine ⟨fun S => vdwSearch_sound_aux S, ?_, by decide⟩
  intro n c
  unfold monoCount4
  apply sumRange_congr; intro b' _
  apply sumRange_congr; intro e' _
  have hneg : isMono4APBool n (fun i => !c i) (b' + 1) (e' + 1) =
      isMono4APBool n c (b' + 1) (e' + 1) := by
    unfold isMono4APBool
    cases h0 : c (b' + 1) <;> cases h1 : c (b' + 1 + (e' + 1)) <;>
      cases h2 : c (b' + 1 + 2 * (e' + 1)) <;> cases h3 : c (b' + 1 + 3 * (e' + 1)) <;>
      simp [h0, h1, h2, h3]
  rw [hneg]

/-! ### 6. Exact Rational Certificate Constants, Orderings & Planted Counterexample -/

def cert35RList : List Nat :=
  [5089, 6595, 5195, 2776, 1845, 3253, 5120, 5124, 6456, 8045, 6062, 5600, 664, 4501,
   5848, 4049, 2601, 7346, 6256, 15040, 20093, 27327, 33432, 41274, 59930, 75215, 80608,
   106018, 101722]

def cert35Data : LemmaBData where
  m := 35
  K := 29
  W := fun _ _ => 1
  R := fun k => listGetD cert35RList k 0
  t := fun _ => 1
  A := 1
  B := 999984

def cert41Den : Nat := 45202131107729249813240970569679301864286064408686760

def cert41RList : List Nat :=
  [4002936500709143554838363048056442197994355807600,
   130763312517477919726801369390906887211216372440,
   4766694552736231190521231270289825911756525696905,
   2593831842245096934597259231496316121285726179240,
   4566283870840457975323123827639595276370332179000,
   5004970578893897344892249390946695492222733507840,
   6278745670806038530097025876517836411732243498120,
   12999730505834092563695563286812570881588201143712,
   32399241510272597788259431133198546468073574040840,
   105555665020073318708832857786981228864223911969340]

def cert41TList : List Nat := [338, 190, 276, 343, 281, 308, 269, 343, 284, 201]

def cert41WList : List (List Nat) :=
  [[56, 42, 44, 47, 48, 38, 45, 31, 32, 20, 60, 13, 13],
   [27, 20, 34, 35, 33, 29, 34, 30, 19, 15, 60, 0, 1],
   [47, 34, 27, 41, 43, 32, 42, 22, 31, 14, 60, 10, 9],
   [60, 29, 54, 54, 54, 28, 41, 34, 46, 41, 54, 7, 33],
   [47, 22, 60, 35, 38, 34, 34, 34, 25, 30, 52, 6, 28],
   [60, 53, 33, 41, 32, 34, 37, 29, 34, 26, 51, 17, 37],
   [57, 30, 32, 36, 60, 22, 33, 19, 33, 25, 48, 32, 32],
   [50, 55, 38, 52, 37, 31, 60, 24, 53, 28, 57, 27, 33],
   [39, 27, 20, 33, 50, 54, 39, 43, 33, 60, 47, 44, 38],
   [29, 16, 27, 23, 31, 25, 28, 22, 24, 39, 35, 60, 25]]

def cert41ClosedData : LemmaBData where
  m := 41
  K := 10
  W := fun k s => listGetD (listGetD cert41WList k []) (s - 1) 0
  R := fun k => listGetD cert41RList k 0
  t := fun k => listGetD cert41TList k 0
  A := 137688259
  B := 6189275629891916155442378028731378563451589947528141983365960

def cert41SharpData : LemmaBData :=
  { cert41ClosedData with
      A := 790457
      B := 35302412373825466811643065605213837962988773442540272692400 }

def cert41PlantedData : LemmaBData :=
  { cert41ClosedData with
      A := 5
      B := 223080508879367513633451424553192799387100023588239034 }

/-- Exact Lemma B rational numerator `V_num * A` and denominator `2 * Q^2 * B`. -/
def lemmaBValueMatches (D : LemmaBData) (num den : Nat) : Bool :=
  (D.Vnum * (D.A : Int) * (den : Int)) == ((num : Int) * (2 * (D.Q : Int) * (D.Q : Int) * (D.B : Int)))

def cert35Num : Nat := 1230461
def cert35Den : Nat := 9531180832

def cert41ClosedNum : Nat := 1016692855689445753219210937159050827666892426568058882679
def cert41ClosedDen : Nat := 2171675659611198651032413343414518794193540332466014731005600

def cert41SharpNum : Nat := 140296379650638688888970611546638597018435363503239
def cert41SharpDen : Nat := 297738416922746097608877443514438170686820184969288000

/-- **Target Theorem 7 (`axioms = []`):** Exact rational Lemma B values for `cert35`,
`cert41Closed`, and `cert41Sharp`, strict bound ordering chain
`1/42875 < cert35 < cert41Closed < cert41Sharp < 1/72 < 31/2178 < 1/66 < 1/48`,
strict outward-rounding inequalities, and concrete violation of `cert41Planted` at `(500, 1, 1000)`. -/
theorem exact_rational_delta4_bounds_and_order :
    lemmaBValueMatches cert35Data cert35Num cert35Den = true ∧
    lemmaBValueMatches cert41ClosedData cert41ClosedNum cert41ClosedDen = true ∧
    lemmaBValueMatches cert41SharpData cert41SharpNum cert41SharpDen = true ∧
    (223662645409 * 137688259 < 136924421 * 224910580746) ∧
    (780990 * 224910580746 < 223662645409 * 790457) ∧
    (1 * cert35Den < cert35Num * 42875) ∧
    (cert35Num * cert41ClosedDen < cert41ClosedNum * cert35Den) ∧
    (cert41ClosedNum * cert41SharpDen < cert41SharpNum * cert41ClosedDen) ∧
    (cert41SharpNum * 72 < 1 * cert41SharpDen) ∧
    (1 * 2178 < 31 * 72) ∧
    (31 * 66 < 1 * 2178) ∧
    (1 * 48 < 1 * 66) ∧
    (129098 * cert35Den < cert35Num * 1000000000 ∧ cert35Num * 1000000000 < 129099 * cert35Den) ∧
    (5535 * cert35Den < cert35Num * 42875000) ∧
    (468160 * cert41ClosedDen < cert41ClosedNum * 1000000000 ∧
     cert41ClosedNum * 1000000000 < 468161 * cert41ClosedDen) ∧
    (471206 * cert41SharpDen < cert41SharpNum * 1000000000 ∧
     cert41SharpNum * 1000000000 < 471207 * cert41SharpDen) ∧
    (2020 * cert41SharpDen < cert41SharpNum * 4287500) ∧
    (cert41PlantedData.B < cert41PlantedData.cov 500 1 1000 * cert41PlantedData.A) := by
  decide

/-! ### 7. Proposition A: Exact Degree-`≤ 3` Pointwise Minorant Obstacle for `k = 4` -/

def signOf (b : Bool) : Int := if b then 1 else -1

def mono4Sign (y0 y1 y2 y3 : Bool) : Int :=
  if y0 == y1 && y1 == y2 && y2 == y3 then 1 else 0

/-- General degree-`≤ 3` Walsh polynomial on `{-1, +1}^4` (15 coefficients, zero degree-4 term). -/
structure DegLe3Poly where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c12 : Int
  c13 : Int
  c14 : Int
  c23 : Int
  c24 : Int
  c34 : Int
  c123 : Int
  c124 : Int
  c134 : Int
  c234 : Int

def DegLe3Poly.eval (g : DegLe3Poly) (y0 y1 y2 y3 : Bool) : Int :=
  let s0 := signOf y0
  let s1 := signOf y1
  let s2 := signOf y2
  let s3 := signOf y3
  g.c0 +
  g.c1 * s0 + g.c2 * s1 + g.c3 * s2 + g.c4 * s3 +
  g.c12 * (s0 * s1) + g.c13 * (s0 * s2) + g.c14 * (s0 * s3) +
  g.c23 * (s1 * s2) + g.c24 * (s1 * s3) + g.c34 * (s2 * s3) +
  g.c123 * (s0 * s1 * s2) + g.c124 * (s0 * s1 * s3) +
  g.c134 * (s0 * s2 * s3) + g.c234 * (s1 * s2 * s3)

/-- Sum of `f` over the 8 odd-parity sign patterns `{y ∈ {±1}^4 : y0*y1*y2*y3 = -1}`. -/
def sumOddParity (f : Bool → Bool → Bool → Bool → Int) : Int :=
  f false false false true +
  f false false true false +
  f false true false false +
  f true false false false +
  f true true true false +
  f true true false true +
  f true false true true +
  f false true true true

/-- **Target Theorem 8 (Proposition A):** (i) Exact 4-AP Walsh-Fourier identity on all 16 points of
`{±1}^4`; (ii) every odd-parity pattern is non-monochromatic; (iii) for EVERY degree-`≤ 3`
polynomial `g` and integer scale `M` satisfying `g(y) ≤ M * 1_mono(y)` pointwise on `{±1}^4`,
its constant term (expected value under uniform random coloring) satisfies `g.c0 ≤ 0`. -/
theorem degree_le3_minorant_obstacle :
    (∀ y0 y1 y2 y3 : Bool,
      let s0 := signOf y0; let s1 := signOf y1; let s2 := signOf y2; let s3 := signOf y3
      8 * mono4Sign y0 y1 y2 y3 =
        1 + (s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3) + s0 * s1 * s2 * s3) ∧
    (sumOddParity mono4Sign = 0) ∧
    (∀ (g : DegLe3Poly) (M : Int),
      (∀ y0 y1 y2 y3 : Bool, g.eval y0 y1 y2 y3 ≤ M * mono4Sign y0 y1 y2 y3) →
      g.c0 ≤ 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro g M hle
  have hsum_eq : sumOddParity (fun a b c d => g.eval a b c d) = 8 * g.c0 := by
    simp only [sumOddParity, DegLe3Poly.eval, signOf, ite_true, ite_false, Bool.false_eq_true]
    omega
  have hsum_le : sumOddParity (fun a b c d => g.eval a b c d) ≤ 0 := by
    have h1 : g.eval false false false true ≤ 0 := by
      have := hle false false false true
      have hz : mono4Sign false false false true = 0 := by decide
      rw [hz, Int.mul_zero] at this; exact this
    have h2 : g.eval false false true false ≤ 0 := by
      have := hle false false true false
      have hz : mono4Sign false false true false = 0 := by decide
      rw [hz, Int.mul_zero] at this; exact this
    have h3 : g.eval false true false false ≤ 0 := by
      have := hle false true false false
      have hz : mono4Sign false true false false = 0 := by decide
      rw [hz, Int.mul_zero] at this; exact this
    have h4 : g.eval true false false false ≤ 0 := by
      have := hle true false false false
      have hz : mono4Sign true false false false = 0 := by decide
      rw [hz, Int.mul_zero] at this; exact this
    have h5 : g.eval true true true false ≤ 0 := by
      have := hle true true true false
      have hz : mono4Sign true true true false = 0 := by decide
      rw [hz, Int.mul_zero] at this; exact this
    have h6 : g.eval true true false true ≤ 0 := by
      have := hle true true false true
      have hz : mono4Sign true true false true = 0 := by decide
      rw [hz, Int.mul_zero] at this; exact this
    have h7 : g.eval true false true true ≤ 0 := by
      have := hle true false true true
      have hz : mono4Sign true false true true = 0 := by decide
      rw [hz, Int.mul_zero] at this; exact this
    have h8 : g.eval false true true true ≤ 0 := by
      have := hle false true true true
      have hz : mono4Sign false true true true = 0 := by decide
      rw [hz, Int.mul_zero] at this; exact this
    unfold sumOddParity
    dsimp only
    omega
  omega

/-! ### 8. Cyclic-Lift Upper Bounds (Period-33 `31/2178` & Period-11 `1/66`) -/

def cyclic33Pattern : List Bool :=
  [false, false, false, true, false, false, true, false, true, true, true,
   false, false, false, true, false, false, true, false, true, true, true,
   false, false, false, true, false, true, true, false, true, true, true]

def cyclic11Pattern : List Bool :=
  [false, true, true, true, false, true, false, false, true, false, false]

/-- Count of monochromatic modular 4-APs `(x, x+r, x+2r, x+3r)` in `Z_N` (including `r = 0`). -/
def cyclicMonoSum (pat : List Bool) : Nat :=
  let N := pat.length
  sumRange N (fun r =>
    sumRange N (fun x =>
      let c0 := listGetD pat x false
      if (listGetD pat ((x + r) % N) false == c0) &&
         (listGetD pat ((x + 2 * r) % N) false == c0) &&
         (listGetD pat ((x + 3 * r) % N) false == c0)
      then 1 else 0))

def cyclicOnesCount (pat : List Bool) : Nat :=
  sumRange pat.length (fun x => if listGetD pat x false then 1 else 0)

/-- **Target Theorem 9 (`axioms = []`):** Exact modular 4-AP densities for the period-33 coloring
(`D = 93 / (6 * 33^2) = 31 / 2178 < 0.0142333`, below Butler–Costello–Graham `0.0172202` and above
Lu–Peng `1/72`) and the period-11 coloring (`D = 11 / (6 * 11^2) = 1 / 66`, strictly below random
density at the same 1-point proportion `5/11`, proving 1-point density does not determine `δ₄`). -/
theorem cyclic_coloring_33_and_11_exact_densities :
    cyclic33Pattern.length = 33 ∧
    cyclicMonoSum cyclic33Pattern = 93 ∧
    (93 * 2178 = 31 * (6 * 33 * 33)) ∧
    (31 * 10000000 < 142333 * 2178 ∧ 142332 * 2178 < 31 * 10000000) ∧
    (31 * 10000000 < 172202 * 2178) ∧
    (1 * 2178 < 31 * 72) ∧
    cyclic11Pattern.length = 11 ∧
    cyclicMonoSum cyclic11Pattern = 11 ∧
    cyclicOnesCount cyclic11Pattern = 5 ∧
    (11 * 66 = 1 * (6 * 11 * 11)) ∧
    (5 ^ 4 + 6 ^ 4 = 1921) ∧
    (6 * 11 ^ 4 = 87846) ∧
    (1 * 87846 < 1921 * 66) := by
  decide

/-! ### 9. Part B: Erdős #1186 (`k = 3`) Parrilo–Robertson–Saracino `Aut(A) = Z₂` Compression -/

/-- Entry `(i, j)` (0-indexed) of the PRS (2006) matrix `B_L`: `1` iff `j + 2 ≤ 2(i + 1) ≤ j + L + 1`. -/
def prsB (L i j : Nat) : Int :=
  if j + 2 ≤ 2 * (i + 1) ∧ 2 * (i + 1) ≤ j + L + 1 then 1 else 0

/-- Entry `(i, j)` (0-indexed) of the symmetric matrix `A_L = B_L + B_L^T`. -/
def prsA (L i j : Nat) : Int :=
  prsB L i j + prsB L j i

/-- **Target Theorem 10:** For every even size `L = 2m`, reversal `i ↦ 2m - 1 - i` preserves both
`prsB (2m)` and `prsA (2m)` entrywise; in contrast, cyclic shift `i ↦ (i + 1) mod 128` fails to
preserve `prsA 128` (concrete witness at `(0, 1)`). -/
theorem prs_reversal_invariance_all_even :
    (∀ m i j, i < 2 * m → j < 2 * m →
      prsB (2 * m) (2 * m - 1 - i) (2 * m - 1 - j) = prsB (2 * m) i j ∧
      prsA (2 * m) (2 * m - 1 - i) (2 * m - 1 - j) = prsA (2 * m) i j) ∧
    (prsA 128 0 1 ≠ prsA 128 1 2) := by
  constructor
  · intro m i j hi hj
    have hB : ∀ a b, a < 2 * m → b < 2 * m →
        prsB (2 * m) (2 * m - 1 - a) (2 * m - 1 - b) = prsB (2 * m) a b := by
      intro a b ha hb
      unfold prsB
      have h1_iff : ((2 * m - 1 - b) + 2 ≤ 2 * ((2 * m - 1 - a) + 1)) ↔ (2 * (a + 1) ≤ b + 2 * m + 1) :=
        ⟨fun h => by omega, fun h => by omega⟩
      have h2_iff : (2 * ((2 * m - 1 - a) + 1) ≤ (2 * m - 1 - b) + 2 * m + 1) ↔ (b + 2 ≤ 2 * (a + 1)) :=
        ⟨fun h => by omega, fun h => by omega⟩
      have hiff : ((2 * m - 1 - b) + 2 ≤ 2 * ((2 * m - 1 - a) + 1) ∧
          2 * ((2 * m - 1 - a) + 1) ≤ (2 * m - 1 - b) + 2 * m + 1) ↔
          (b + 2 ≤ 2 * (a + 1) ∧ 2 * (a + 1) ≤ b + 2 * m + 1) :=
        ⟨fun ⟨x, y⟩ => ⟨h2_iff.mp y, h1_iff.mp x⟩, fun ⟨x, y⟩ => ⟨h1_iff.mpr y, h2_iff.mpr x⟩⟩
      refine Or.elim (decEm (b + 2 ≤ 2 * (a + 1) ∧ 2 * (a + 1) ≤ b + 2 * m + 1)) (fun hc => ?_) (fun hc => ?_)
      · rw [ite_of_pos (hiff.mpr hc), ite_of_pos hc]
      · have hc' : ¬ ((2 * m - 1 - b) + 2 ≤ 2 * ((2 * m - 1 - a) + 1) ∧
            2 * ((2 * m - 1 - a) + 1) ≤ (2 * m - 1 - b) + 2 * m + 1) := fun h => hc (hiff.mp h)
        rw [ite_of_neg hc', ite_of_neg hc]
    have h1 := hB i j hi hj
    have h2 := hB j i hj hi
    refine ⟨h1, ?_⟩
    unfold prsA
    rw [h1, h2]
  · decide

/-- Integer quadratic form `v^T M v` of size `n`. -/
def quadForm (n : Nat) (M : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => v i * M i j * v j))

/-- Reversal-symmetric plus block `P + Q J` of size `m`. -/
def plusBlock (m : Nat) (M : Nat → Nat → Int) (i j : Nat) : Int :=
  M i j + M i (2 * m - 1 - j)

/-- Reversal-antisymmetric minus block `P - Q J` of size `m`. -/
def minusBlock (m : Nat) (M : Nat → Nat → Int) (i j : Nat) : Int :=
  M i j - M i (2 * m - 1 - j)

/-- Reversal conjugate `M^rev(i, j) = M(2m - 1 - i, 2m - 1 - j)`. -/
def revMatrix (m : Nat) (M : Nat → Nat → Int) (i j : Nat) : Int :=
  M (2 * m - 1 - i) (2 * m - 1 - j)

/-- Gram congruence matrix `(F diag(w) F^T)_{i,j} = ∑_k F(i,k) * w(k) * F(j,k)`. -/
def gramMat (n : Nat) (F : Nat → Nat → Int) (w : Nat → Int) (i j : Nat) : Int :=
  sumInt n (fun k => F i k * w k * F j k)

theorem quadForm_rev_eq (m : Nat) (M : Nat → Nat → Int) (v : Nat → Int) :
    quadForm (2 * m) (revMatrix m M) v =
      quadForm (2 * m) M (fun i => v (2 * m - 1 - i)) := by
  unfold quadForm revMatrix
  rw [← sumInt_rev (2 * m)]
  apply sumInt_congr
  intro i hi
  rw [← sumInt_rev (2 * m)]
  apply sumInt_congr
  intro j hj
  have hi2 : 2 * m - 1 - (2 * m - 1 - i) = i := by omega
  have hj2 : 2 * m - 1 - (2 * m - 1 - j) = j := by omega
  rw [hi2, hj2]

/-- **Target Theorem 11:** Complete zero-Mathlib centrosymmetric `Z₂` PSD decomposition,
block-PSD soundness (`SGCentro.psd_of_blocks`), convex-averaging invariance, and Gram-factor
PSD soundness (`SGBridge.compact_sound`) for every dimension `m` / `n`. -/
theorem centrosymmetric_block_psd_and_convex_avg :
    (∀ (m : Nat) (M : Nat → Nat → Int) (v : Nat → Int),
      (∀ i j, i < 2 * m → j < 2 * m → M (2 * m - 1 - i) (2 * m - 1 - j) = M i j) →
      2 * quadForm (2 * m) M v =
        quadForm m (plusBlock m M) (fun i => v i + v (2 * m - 1 - i)) +
        quadForm m (minusBlock m M) (fun i => v i - v (2 * m - 1 - i))) ∧
    (∀ (m : Nat) (M : Nat → Nat → Int),
      (∀ i j, i < 2 * m → j < 2 * m → M (2 * m - 1 - i) (2 * m - 1 - j) = M i j) →
      (∀ u, 0 ≤ quadForm m (plusBlock m M) u) →
      (∀ u, 0 ≤ quadForm m (minusBlock m M) u) →
      ∀ v, 0 ≤ quadForm (2 * m) M v) ∧
    (∀ (m : Nat) (M : Nat → Nat → Int),
      (∀ v, 0 ≤ quadForm (2 * m) M v) →
      (∀ i j, i < 2 * m → j < 2 * m →
        (M (2 * m - 1 - i) (2 * m - 1 - j) + revMatrix m M (2 * m - 1 - i) (2 * m - 1 - j)) =
        (M i j + revMatrix m M i j)) ∧
      (∀ v, 0 ≤ quadForm (2 * m) (fun i j => M i j + revMatrix m M i j) v) ∧
      (sumInt (2 * m) (fun i => M i i + revMatrix m M i i) = 2 * sumInt (2 * m) (fun i => M i i))) ∧
    (∀ (n : Nat) (F : Nat → Nat → Int) (w : Nat → Int),
      (∀ k, k < n → 0 ≤ w k) →
      ∀ v, 0 ≤ quadForm n (gramMat n F w) v) := by
  have h1 : ∀ (m : Nat) (M : Nat → Nat → Int) (v : Nat → Int),
      (∀ i j, i < 2 * m → j < 2 * m → M (2 * m - 1 - i) (2 * m - 1 - j) = M i j) →
      2 * quadForm (2 * m) M v =
        quadForm m (plusBlock m M) (fun i => v i + v (2 * m - 1 - i)) +
        quadForm m (minusBlock m M) (fun i => v i - v (2 * m - 1 - i)) := by
    intro m M v hcentro
    unfold quadForm plusBlock minusBlock
    rw [sumInt_split_rev m]
    have hsplit_inner : ∀ i,
        sumInt (2 * m) (fun j => v i * M i j * v j) =
        sumInt m (fun j => v i * M i j * v j + v i * M i (2 * m - 1 - j) * v (2 * m - 1 - j)) := by
      intro i
      rw [sumInt_split_rev m, ← sumInt_add]
    rw [sumInt_congr m _ _ (fun i _ => hsplit_inner i)]
    rw [sumInt_congr m _ _ (fun i _ => hsplit_inner (2 * m - 1 - i))]
    rw [← sumInt_add, sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr
    intro i hi
    rw [← sumInt_add, sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr
    intro j hj
    have hj2 : 2 * m - 1 - j < 2 * m := by omega
    have hrev1 : M (2 * m - 1 - i) (2 * m - 1 - j) = M i j := hcentro i j (by omega) (by omega)
    have hrev2 : M (2 * m - 1 - i) j = M i (2 * m - 1 - j) := by
      have htmp := hcentro i (2 * m - 1 - j) (by omega) hj2
      have hinv : 2 * m - 1 - (2 * m - 1 - j) = j := by omega
      rw [hinv] at htmp
      exact htmp
    rw [hrev1, hrev2]
    dsimp only
    let vi := v i
    let wi := v (2 * m - 1 - i)
    let vj := v j
    let wj := v (2 * m - 1 - j)
    let a := M i j
    let b := M i (2 * m - 1 - j)
    have hp : (vi + wi) * (a + b) * (vj + wj) =
        vi * a * vj + vi * a * wj + vi * b * vj + vi * b * wj +
        wi * a * vj + wi * a * wj + wi * b * vj + wi * b * wj := by
      rw [Int.add_mul vi wi (a + b), Int.mul_add vi a b, Int.mul_add wi a b,
          Int.add_mul, Int.add_mul, Int.add_mul,
          Int.mul_add (vi * a), Int.mul_add (vi * b), Int.mul_add (wi * a), Int.mul_add (wi * b)]
      omega
    have hm_id : (vi - wi) * (a - b) * (vj - wj) =
        vi * a * vj - vi * a * wj - vi * b * vj + vi * b * wj -
        wi * a * vj + wi * a * wj + wi * b * vj - wi * b * wj := by
      rw [Int.sub_mul vi wi (a - b), Int.mul_sub vi a b, Int.mul_sub wi a b,
          Int.sub_mul, Int.sub_mul, Int.sub_mul,
          Int.mul_sub (vi * a), Int.mul_sub (vi * b), Int.mul_sub (wi * a), Int.mul_sub (wi * b)]
      omega
    change 2 * (vi * a * vj + vi * b * wj + (wi * b * vj + wi * a * wj)) =
      (vi + wi) * (a + b) * (vj + wj) + (vi - wi) * (a - b) * (vj - wj)
    rw [hp, hm_id]
    omega
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro m M hcentro hp hm_psd v
    have hEq := h1 m M v hcentro
    have hnn := Int.add_nonneg (hp (fun i => v i + v (2 * m - 1 - i))) (hm_psd (fun i => v i - v (2 * m - 1 - i)))
    omega
  · intro m M hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj
      unfold revMatrix
      have hi2 : 2 * m - 1 - (2 * m - 1 - i) = i := by omega
      have hj2 : 2 * m - 1 - (2 * m - 1 - j) = j := by omega
      rw [hi2, hj2]
      omega
    · intro v
      have hadd : quadForm (2 * m) (fun i j => M i j + revMatrix m M i j) v =
          quadForm (2 * m) M v + quadForm (2 * m) (revMatrix m M) v := by
        unfold quadForm
        rw [← sumInt_add]
        apply sumInt_congr; intro i _
        rw [← sumInt_add]
        apply sumInt_congr; intro j _
        rw [Int.mul_add, Int.add_mul]
      rw [hadd, quadForm_rev_eq]
      exact Int.add_nonneg (hM v) (hM (fun i => v (2 * m - 1 - i)))
    · rw [sumInt_add]
      unfold revMatrix
      rw [sumInt_rev (2 * m) (fun i => M i i)]
      omega
  · intro n F w hw v
    have hgram_eq : quadForm n (gramMat n F w) v =
        sumInt n (fun k => w k * (sumInt n (fun i => v i * F i k)) * (sumInt n (fun j => v j * F j k))) := by
      unfold quadForm gramMat
      have h1_in : ∀ i,
          sumInt n (fun j => v i * sumInt n (fun k => F i k * w k * F j k) * v j) =
          sumInt n (fun k => sumInt n (fun j => v i * F i k * w k * (v j * F j k))) := by
        intro i
        have hstep : ∀ j,
            v i * sumInt n (fun k => F i k * w k * F j k) * v j =
            sumInt n (fun k => v i * F i k * w k * (v j * F j k)) := by
          intro j
          rw [sumInt_mul_left, sumInt_mul_right]
          apply sumInt_congr; intro k _
          calc v i * (F i k * w k * F j k) * v j
              = v i * (F i k * w k) * F j k * v j := by
                rw [← Int.mul_assoc (v i) (F i k * w k) (F j k)]
            _ = v i * F i k * w k * F j k * v j := by
                rw [← Int.mul_assoc (v i) (F i k) (w k)]
            _ = v i * F i k * w k * (F j k * v j) :=
                Int.mul_assoc (v i * F i k * w k) (F j k) (v j)
            _ = v i * F i k * w k * (v j * F j k) := by
                rw [Int.mul_comm (F j k) (v j)]
        rw [sumInt_congr n _ _ (fun j _ => hstep j), sumInt_swap]
      rw [sumInt_congr n _ _ (fun i _ => h1_in i), sumInt_swap]
      apply sumInt_congr; intro k _
      have hfactor : ∀ i,
          sumInt n (fun j => v i * F i k * w k * (v j * F j k)) =
          (v i * F i k) * (w k * sumInt n (fun j => v j * F j k)) := by
        intro i
        rw [← sumInt_mul_left, Int.mul_assoc (v i * F i k) (w k)]
      rw [sumInt_congr n _ _ (fun i _ => hfactor i), ← sumInt_mul_right]
      rw [Int.mul_left_comm (sumInt n (fun i => v i * F i k)) (w k), ← Int.mul_assoc]
    rw [hgram_eq]
    apply sumInt_nonneg
    intro k hk
    let s := sumInt n (fun i => v i * F i k)
    have hsq : 0 ≤ s * s := by
      refine Or.elim (decEm (0 ≤ s)) (fun hs => ?_) (fun hs => ?_)
      · exact Int.mul_nonneg hs hs
      · have hneg : 0 ≤ -s := by omega
        have := Int.mul_nonneg hneg hneg
        have heq : (-s) * (-s) = s * s := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [heq] at this; exact this
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (hw k hk) hsq

/-! ### 10. Published `L = 128` Parrilo–Robertson–Saracino (2006) Palindrome, Bound & Control -/

def prsL128Half : List Nat :=
  [27, 22, 14, 14, 13, 11, 5, 2, 9, 14, 20, 24, 26, 29, 28, 26,
   26, 26, 26, 25, 24, 23, 23, 21, 22, 21, 27, 30, 37, 41, 48, 50,
   54, 53, 53, 53, 53, 55, 59, 65, 70, 76, 79, 83, 84, 86, 84, 81,
   74, 69, 61, 53, 49, 50, 56, 61, 66, 65, 61, 51, 46, 46, 41, 37]

def prsL128Diag : List Nat :=
  prsL128Half ++ prsL128Half.reverse

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listAllPos : List Nat → Bool
  | [] => true
  | x :: xs => decide (0 < x) && listAllPos xs

theorem listSum_append (xs ys : List Nat) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change x + listSum (xs ++ ys) = x + listSum xs + listSum ys
    rw [ih, Nat.add_assoc]

theorem length_append_pure {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [length_append_pure xs ys, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

theorem length_reverseAux_add {α : Type} :
    ∀ (xs acc : List α), (List.reverseAux xs acc).length = xs.length + acc.length
  | [], acc => (Nat.zero_add acc.length).symm
  | _ :: xs, acc => by
    change (List.reverseAux xs (_ :: acc)).length = (xs.length + 1) + acc.length
    rw [length_reverseAux_add xs (_ :: acc)]
    change xs.length + (acc.length + 1) = (xs.length + 1) + acc.length
    rw [Nat.add_assoc, Nat.add_comm 1 acc.length, ← Nat.add_assoc]

theorem length_reverse_pure {α : Type} (xs : List α) : xs.reverse.length = xs.length := by
  change (List.reverseAux xs []).length = xs.length
  rw [length_reverseAux_add]
  exact Nat.add_zero _

theorem reverseAux_eq_append {α : Type} :
    ∀ (xs acc : List α), List.reverseAux xs acc = xs.reverse ++ acc
  | [], _ => rfl
  | x :: xs, acc => by
    change List.reverseAux xs (x :: acc) = (List.reverseAux xs [x]) ++ acc
    rw [reverseAux_eq_append xs (x :: acc), reverseAux_eq_append xs [x], List.append_assoc]
    rfl

theorem reverse_append_pure {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).reverse = ys.reverse ++ xs.reverse
  | [], ys => by
    change ys.reverse = ys.reverse ++ []
    exact (List.append_nil _).symm
  | x :: xs, ys => by
    change List.reverseAux (xs ++ ys) [x] = ys.reverse ++ List.reverseAux xs [x]
    rw [reverseAux_eq_append (xs ++ ys) [x], reverseAux_eq_append xs [x],
        reverse_append_pure xs ys, List.append_assoc]

theorem reverse_reverse_pure {α : Type} :
    ∀ (xs : List α), xs.reverse.reverse = xs
  | [] => rfl
  | x :: xs => by
    change (List.reverseAux xs [x]).reverse = x :: xs
    rw [reverseAux_eq_append xs [x], reverse_append_pure xs.reverse [x], reverse_reverse_pure xs]
    rfl

theorem listSum_reverse (xs : List Nat) : listSum xs.reverse = listSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change listSum (List.reverseAux xs [x]) = x + listSum xs
    rw [reverseAux_eq_append xs [x], listSum_append, ih, listSum, listSum, Nat.add_zero, Nat.add_comm]

theorem listAllPos_append (xs ys : List Nat) :
    listAllPos (xs ++ ys) = (listAllPos xs && listAllPos ys) := by
  induction xs with
  | nil => exact (Bool.true_and _).symm
  | cons x xs ih =>
    change (decide (0 < x) && listAllPos (xs ++ ys)) = ((decide (0 < x) && listAllPos xs) && listAllPos ys)
    rw [ih, Bool.and_assoc]

theorem listAllPos_reverse (xs : List Nat) : listAllPos xs.reverse = listAllPos xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change listAllPos (List.reverseAux xs [x]) = (decide (0 < x) && listAllPos xs)
    rw [reverseAux_eq_append xs [x], listAllPos_append, ih, listAllPos, listAllPos, Bool.and_true, Bool.and_comm]

/-- Counterexample matrix `diag(1, -5)` (`m = 1`): plus/minus blocks are `[1]` (both PSD) yet
the full non-centrosymmetric matrix has quadratic value `-5 < 0` on `e_1`. -/
def nonCentroCounterex (i j : Nat) : Int :=
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -5 else 0

/-- **Target Theorem 12 (`axioms = [propext]`):** Exact kernel verification of the published `L = 128`
Parrilo–Robertson–Saracino (2006) witness diagonal (length 128, strictly positive, exact palindrome,
`sum u = 5456`, `sum d = 5456 / 4 = 1364`, exact PRS bound `(3/8 - (1/512 + 1/4 + 1364/65536))/2 = 1675/32768`),
plus the `2 × 2` counterexample `diag(1, -5)` showing reversal-invariance cannot be dropped from `psd_of_blocks`. -/
theorem prs_l128_palindrome_and_bound_cert :
    prsL128Diag.length = 128 ∧
    prsL128Diag.reverse = prsL128Diag ∧
    listAllPos prsL128Diag = true ∧
    listSum prsL128Diag = 5456 ∧
    (5456 = 4 * 1364) ∧
    ((3 * 128 * 128 - 2 * 128 - 2 * 128 * 128 - 2 * 1364) * 32768 = 1675 * (16 * 128 * 128)) ∧
    (plusBlock 1 nonCentroCounterex 0 0 = 1) ∧
    (minusBlock 1 nonCentroCounterex 0 0 = 1) ∧
    (quadForm 2 nonCentroCounterex (fun i => if i = 1 then 1 else 0) = -5) := by
  have hhalf : prsL128Half.length = 64 ∧ listAllPos prsL128Half = true ∧ listSum prsL128Half = 2728 := by
    decide
  have harith :
      (5456 = 4 * 1364) ∧
      ((3 * 128 * 128 - 2 * 128 - 2 * 128 * 128 - 2 * 1364) * 32768 = 1675 * (16 * 128 * 128)) ∧
      (plusBlock 1 nonCentroCounterex 0 0 = 1) ∧
      (minusBlock 1 nonCentroCounterex 0 0 = 1) ∧
      (quadForm 2 nonCentroCounterex (fun i => if i = 1 then 1 else 0) = -5) := by
    decide
  refine ⟨?_, ?_, ?_, ?_, harith.1, harith.2.1, harith.2.2.1, harith.2.2.2.1, harith.2.2.2.2⟩
  · unfold prsL128Diag
    rw [length_append_pure, length_reverse_pure, hhalf.1]
  · unfold prsL128Diag
    rw [reverse_append_pure, reverse_reverse_pure]
  · unfold prsL128Diag
    rw [listAllPos_append, listAllPos_reverse, hhalf.2.1]; rfl
  · unfold prsL128Diag
    rw [listSum_append, listSum_reverse, hhalf.2.2]

end Erdos1186Certified
