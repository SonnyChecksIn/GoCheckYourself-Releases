/-
Coverage bound from a finite grid check (PROOF.md section 5), Erdős #1186 k = 4, Lemma B.
-/
import LemmaB

open Finset

namespace Erdos1186.LemmaB

variable (D : Data)

def sumRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_eq (n : ℕ) (f : ℕ → ℕ) : sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, ih, Finset.sum_range_succ]

def allRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

theorem allRange_spec (n : ℕ) (p : ℕ → Bool) (h : allRange n p = true) (i : ℕ) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [allRange, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact ih h.1 h'
      · exact h.2

/-- Upper bound for the number of admissible `i` at step `s`, at grid point `q = j/σ`, `h = H/Q`. -/
def Data.bnd (s σ j H : ℕ) : ℕ :=
  min (s * j / σ) (D.m - 1 - 3 * s) + 1 -
    (if H = 0 then 0 else (D.m - 1) - (D.Q * s * σ - s * j * H) / (H * σ))

/-- The single active bin of step `s` at breakpoint `H` (left or right side). -/
def binAt (left : Bool) (s H : ℕ) : ℕ := if left then (H - 1) / s else H / s

def Data.g (s k : ℕ) : ℕ := if k < D.K then D.R k * D.W k s else 0

def Data.val (left : Bool) (σ j H : ℕ) : ℕ :=
  sumRange D.S fun s' => D.g (s' + 1) (binAt left (s' + 1) H) * D.bnd (s' + 1) σ j H

/-- One breakpoint `H = (s₀ + 1) k₀` of the grid check (split out so the kernel can check rows one at a time). -/
def Data.gridRow (s₀ k₀ : ℕ) : Bool :=
  allRange D.S fun σ' => allRange (D.m - 3 * (σ' + 1)) fun j =>
    Nat.ble (D.val true (σ' + 1) j ((s₀ + 1) * k₀) * D.A) D.B &&
    Nat.ble (D.val false (σ' + 1) j ((s₀ + 1) * k₀) * D.A) D.B

def Data.gridOK : Bool :=
  allRange D.S fun s₀ => allRange (D.K + 1) fun k₀ => D.gridRow s₀ k₀

theorem allRange_succ_of (n : ℕ) (p : ℕ → Bool) (h : allRange n p = true) (h' : p n = true) :
    allRange (n + 1) p = true := by
  rw [allRange, h, h']; rfl

theorem Data.gridOK_spec (h : D.gridOK = true) (s₀ k₀ σ' j : ℕ) (hs₀ : s₀ < D.S) (hk₀ : k₀ < D.K + 1)
    (hσ : σ' < D.S) (hj : j < D.m - 3 * (σ' + 1)) (left : Bool) :
    D.val left (σ' + 1) j ((s₀ + 1) * k₀) * D.A ≤ D.B := by
  have h1 := allRange_spec _ _ h s₀ hs₀
  have h2 := allRange_spec _ _ h1 k₀ hk₀
  unfold Data.gridRow at h2
  have h3 := allRange_spec _ _ h2 σ' hσ
  have h4 := allRange_spec _ _ h3 j hj
  rw [Bool.and_eq_true] at h4
  cases left
  · exact Nat.le_of_ble_eq_true h4.2
  · exact Nat.le_of_ble_eq_true h4.1

/-- The number of admissible `i` at step `s` is bounded by `bnd`. -/
theorem Data.card_le_bnd (s σ j H : ℕ) (hs : 0 < s) (hs3 : 3 * s ≤ D.m - 1) (hσ : 0 < σ)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i, i < D.m - 3 * s → P i → i * σ ≤ s * j ∧ (D.m - 1 - i) * H * σ + s * j * H ≤ D.Q * s * σ) :
    ((range (D.m - 3 * s)).filter P).card ≤ D.bnd s σ j H := by
  unfold Data.bnd
  set hi := min (s * j / σ) (D.m - 1 - 3 * s) with hhi
  set lo := (if H = 0 then 0 else (D.m - 1) - (D.Q * s * σ - s * j * H) / (H * σ)) with hlo
  have hsub : ((range (D.m - 3 * s)).filter P) ⊆ Finset.Icc lo hi := by
    intro i hi'
    rw [Finset.mem_filter, Finset.mem_range] at hi'
    obtain ⟨him, hPi⟩ := hi'
    obtain ⟨h1, h2⟩ := hP i him hPi
    have hi1 : i ≤ s * j / σ := (Nat.le_div_iff_mul_le hσ).mpr h1
    have hi2 : i ≤ D.m - 1 - 3 * s := by omega
    rw [Finset.mem_Icc]
    refine ⟨?_, le_min hi1 hi2⟩
    rw [hlo]
    split_ifs with hH
    · exact Nat.zero_le _
    · have hpos : 0 < H * σ := Nat.mul_pos (Nat.pos_of_ne_zero hH) hσ
      have h3 : (D.m - 1 - i) * (H * σ) ≤ D.Q * s * σ - s * j * H := by
        have : (D.m - 1 - i) * H * σ = (D.m - 1 - i) * (H * σ) := by ring
        omega
      have h4 : D.m - 1 - i ≤ (D.Q * s * σ - s * j * H) / (H * σ) :=
        (Nat.le_div_iff_mul_le hpos).mpr h3
      omega
  calc _ ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
    _ = hi + 1 - lo := Nat.card_Icc _ _

/-- The finite grid check implies the coverage hypothesis. -/
theorem covBound_of_grid (hK : 0 < D.K) (hm : 4 ≤ D.m) (h : D.gridOK = true) : D.CovBound := by
  intro b e n he hn
  have hQ : 0 < D.Q := by unfold Data.Q; exact Nat.mul_pos hK (by omega)
  have hS : 0 < D.S := by unfold Data.S; omega
  -- largest breakpoint `H ≤ ε Q`
  obtain ⟨⟨s₀, k₀⟩, hmem, hmax⟩ := Finset.exists_max_image
    ((range D.S ×ˢ range (D.K + 1)).filter fun p : ℕ × ℕ => (p.1 + 1) * p.2 * n ≤ e * D.Q)
    (fun p => (p.1 + 1) * p.2)
    ⟨(0, 0), by simp [hS]⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem hmax
  obtain ⟨⟨hs₀, hk₀⟩, hle⟩ := hmem
  set H := (s₀ + 1) * k₀ with hH
  have hHmax : ∀ s' k, s' < D.S → k < D.K + 1 → (s' + 1) * k * n ≤ e * D.Q → (s' + 1) * k ≤ H :=
    fun s' k h1 h2 h3 => hmax (s', k) ⟨⟨h1, h2⟩, h3⟩
  -- largest ray `q ≤ b/e`
  have hm3 : 0 < D.m - 3 * (0 + 1) := by omega
  obtain ⟨⟨σ', j⟩, hmemr, hmaxr⟩ := Finset.exists_max_image
    ((range D.S ×ˢ range D.m).filter fun p : ℕ × ℕ =>
      p.2 < D.m - 3 * (p.1 + 1) ∧ p.2 * e ≤ (p.1 + 1) * b)
    (fun p : ℕ × ℕ => (p.2 : ℚ) / ((p.1 : ℚ) + 1))
    ⟨(0, 0), by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hS, by omega⟩, hm3, by simp⟩⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmemr hmaxr
  obtain ⟨⟨hσ, _⟩, hj, hje⟩ := hmemr
  have hrmax : ∀ s' i, s' < D.S → i < D.m - 3 * (s' + 1) → i * e ≤ (s' + 1) * b →
      i * (σ' + 1) ≤ (s' + 1) * j := by
    intro s' i h1 h2 h3
    have h4 := hmaxr (s', i) ⟨⟨h1, by omega⟩, h2, h3⟩
    simp only at h4
    have hp1 : (0 : ℚ) < (s' : ℚ) + 1 := by positivity
    have hp2 : (0 : ℚ) < (σ' : ℚ) + 1 := by positivity
    rw [div_le_div_iff₀ hp1 hp2] at h4
    have : ((i * (σ' + 1) : ℕ) : ℚ) ≤ (((s' + 1) * j : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  -- the side of the breakpoint
  set left : Bool := decide (e * D.Q = H * n) with hleft
  -- every admissible `(k, s, i)` has the two grid inequalities and the predicted bin
  have hact : ∀ k s' i, k < D.K → s' < D.S → i < D.m - 3 * (s' + 1) →
      D.InPoly b e n k (s' + 1) i →
      k = binAt left (s' + 1) H ∧ i * (σ' + 1) ≤ (s' + 1) * j ∧
        (D.m - 1 - i) * H * (σ' + 1) + (s' + 1) * j * H ≤ D.Q * (s' + 1) * (σ' + 1) := by
    intro k s' i hk hs hi hP
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hP
    refine ⟨?_, hrmax s' i hs hi hp3, ?_⟩
    · have hspos : 0 < s' + 1 := by omega
      have e1 : k * (s' + 1) = (s' + 1) * k := Nat.mul_comm _ _
      have e2 : (k + 1) * (s' + 1) = (s' + 1) * (k + 1) := Nat.mul_comm _ _
      by_cases hc : e * D.Q = H * n
      · have hl : left = true := by rw [hleft]; exact decide_eq_true hc
        rw [hl]
        simp only [binAt, if_true]
        have h1 : (s' + 1) * k < H := by
          rw [hc] at hp1; exact Nat.lt_of_mul_lt_mul_right hp1
        have h2 : H ≤ (s' + 1) * (k + 1) := by
          rw [hc] at hp2; exact Nat.le_of_mul_le_mul_right hp2 hn
        symm
        apply Nat.div_eq_of_lt_le
        · omega
        · omega
      · have hl : left = false := by rw [hleft]; exact decide_eq_false hc
        rw [hl]
        simp only [binAt, Bool.false_eq_true, if_false]
        have h0 : H * n < e * D.Q := lt_of_le_of_ne hle (fun h => hc h.symm)
        have h1 : (s' + 1) * k ≤ H := hHmax s' k hs (by omega) (le_of_lt hp1)
        have h2 : H < (s' + 1) * (k + 1) :=
          Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h0 hp2)
        symm
        apply Nat.div_eq_of_lt_le
        · omega
        · omega
    · set v := D.m - 1 - i with hv
      apply Nat.le_of_mul_le_mul_left _ he
      calc e * (v * H * (σ' + 1) + (s' + 1) * j * H)
          = H * ((σ' + 1) * (v * e) + (s' + 1) * (j * e)) := by ring
        _ ≤ H * ((σ' + 1) * (v * e) + (s' + 1) * ((σ' + 1) * b)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hje) _)
        _ = H * (σ' + 1) * ((s' + 1) * b + v * e) := by ring
        _ ≤ H * (σ' + 1) * ((s' + 1) * n) := Nat.mul_le_mul_left _ hp4
        _ = (σ' + 1) * (s' + 1) * (H * n) := by ring
        _ ≤ (σ' + 1) * (s' + 1) * (e * D.Q) := Nat.mul_le_mul_left _ hle
        _ = e * (D.Q * (s' + 1) * (σ' + 1)) := by ring
  -- per-step bound
  have hstep : ∀ s' ∈ range D.S,
      ∑ k ∈ range D.K, ∑ i ∈ range (D.m - 3 * (s' + 1)),
        (if D.InPoly b e n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0) ≤
      D.g (s' + 1) (binAt left (s' + 1) H) * D.bnd (s' + 1) (σ' + 1) j H := by
    intro s' hs'
    have hs := Finset.mem_range.mp hs'
    have hs3 := D.S_three_le s' hs
    set ks := binAt left (s' + 1) H with hks
    have hterm : ∀ k ∈ range D.K,
        ∑ i ∈ range (D.m - 3 * (s' + 1)),
          (if D.InPoly b e n k (s' + 1) i then D.R k * D.W k (s' + 1) else 0) ≤
        if k = ks then D.R k * D.W k (s' + 1) * D.bnd (s' + 1) (σ' + 1) j H else 0 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      split_ifs with hkk
      · rw [mul_comm]
        apply Nat.mul_le_mul_left
        apply D.card_le_bnd (s' + 1) (σ' + 1) j H (by omega) hs3 (by omega)
        intro i hi hP
        exact (hact k s' i hk' hs hi hP).2
      · have hempty : (range (D.m - 3 * (s' + 1))).filter
            (fun i => D.InPoly b e n k (s' + 1) i) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro i hi hP
          exact hkk (hact k s' i hk' hs (Finset.mem_range.mp hi) hP).1
        rw [hempty]; simp
    calc _ ≤ ∑ k ∈ range D.K,
          (if k = ks then D.R k * D.W k (s' + 1) * D.bnd (s' + 1) (σ' + 1) j H else 0) :=
          Finset.sum_le_sum hterm
      _ ≤ D.g (s' + 1) ks * D.bnd (s' + 1) (σ' + 1) j H := by
          rw [Finset.sum_ite_eq' (range D.K) ks]
          unfold Data.g
          by_cases hin : ks ∈ range D.K
          · rw [if_pos hin, if_pos (Finset.mem_range.mp hin)]
          · rw [if_neg hin]; exact Nat.zero_le _
  have hcov : D.cov b e n ≤ D.val left (σ' + 1) j H := by
    unfold Data.cov Data.val
    rw [sumRange_eq, Finset.sum_comm]
    exact Finset.sum_le_sum hstep
  calc D.cov b e n * D.A ≤ D.val left (σ' + 1) j H * D.A := Nat.mul_le_mul_right _ hcov
    _ ≤ D.B := D.gridOK_spec h s₀ k₀ σ' j hs₀ hk₀ hσ hj left

end Erdos1186.LemmaB
