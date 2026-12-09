/- Fully kernel-checked instance of Lemma B: m = 35, weights 1, t = 1 (the window step is van der Waerden W(2;4) = 35).
No hypothesis remains. Sonny's route. -/
import Grid

open Finset

namespace Erdos1186.LemmaB

def anyRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyRange n p || p n

theorem anyRange_spec (n : ℕ) (p : ℕ → Bool) (h : anyRange n p = true) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyRange] at h
  | succ n ih =>
      rw [anyRange, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨i, hi, hp⟩ := ih h
        exact ⟨i, by omega, hp⟩
      · exact ⟨n, by omega, h⟩

/-- Is there a monochromatic 4-AP ending at `p`? -/
def endsMono (x : ℕ → Bool) (S p : ℕ) : Bool :=
  anyRange S fun s' =>
    decide (3 * (s' + 1) ≤ p) && (x (p - 3 * (s' + 1)) == x p) &&
      (x (p - 2 * (s' + 1)) == x p) && (x (p - (s' + 1)) == x p)

def setAt (x : ℕ → Bool) (p : ℕ) (c : Bool) : ℕ → Bool := fun j => if j = p then c else x j

/-- `true` means every extension of the colouring of `[0,p)` by `x` makes a mono 4-AP before `p + fuel`. -/
def search (S : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => false
  | f + 1, p, x =>
      (endsMono (setAt x p true) S p || search S f (p + 1) (setAt x p true)) &&
      (endsMono (setAt x p false) S p || search S f (p + 1) (setAt x p false))

theorem search_sound (S : ℕ) : ∀ (f p : ℕ) (x z : ℕ → Bool), search S f p x = true →
    (∀ j < p, z j = x j) →
    ∃ s', s' < S ∧ ∃ q, q < p + f ∧ 3 * (s' + 1) ≤ q ∧ z (q - 3 * (s' + 1)) = z q ∧
      z (q - 2 * (s' + 1)) = z q ∧ z (q - (s' + 1)) = z q := by
  intro f
  induction f with
  | zero => intro p x z h _; simp [search] at h
  | succ f ih =>
    intro p x z h hz
    rw [search, Bool.and_eq_true] at h
    have key : ∀ c : Bool, c = z p →
        (endsMono (setAt x p c) S p || search S f (p + 1) (setAt x p c)) = true →
        ∃ s', s' < S ∧ ∃ q, q < p + (f + 1) ∧ 3 * (s' + 1) ≤ q ∧ z (q - 3 * (s' + 1)) = z q ∧
          z (q - 2 * (s' + 1)) = z q ∧ z (q - (s' + 1)) = z q := by
      intro c hc h'
      have hagree : ∀ j < p + 1, z j = setAt x p c j := by
        intro j hj
        unfold setAt
        split_ifs with hjp
        · rw [hjp, hc]
        · exact hz j (by omega)
      rw [Bool.or_eq_true] at h'
      rcases h' with h' | h'
      · unfold endsMono at h'
        obtain ⟨s', hs', hp⟩ := anyRange_spec _ _ h'
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        obtain ⟨⟨⟨h3, h1⟩, h2⟩, h4⟩ := hp
        refine ⟨s', hs', p, by omega, h3, ?_, ?_, ?_⟩
        · rw [hagree _ (by omega), hagree p (by omega)]; exact h1
        · rw [hagree _ (by omega), hagree p (by omega)]; exact h2
        · rw [hagree _ (by omega), hagree p (by omega)]; exact h4
      · obtain ⟨s', hs', q, hq, rest⟩ := ih (p + 1) (setAt x p c) z h' hagree
        exact ⟨s', hs', q, by omega, rest⟩
    cases hzp : z p with
    | true => exact key true hzp.symm h.1
    | false => exact key false hzp.symm h.2

theorem vdw_35 : search 11 35 0 (fun _ => false) = true := by decide +kernel

def rList35 : List ℕ := [5089, 6595, 5195, 2776, 1845, 3253, 5120, 5124, 6456, 8045, 6062, 5600, 664, 4501, 5848, 4049, 2601, 7346, 6256, 15040, 20093, 27327, 33432, 41274, 59930, 75215, 80608, 106018, 101722]

/-- Data of the fully kernel-checked instance. -/
def cert35 : Data where
  m := 35
  K := 29
  W := fun _ _ => 1
  R := fun k => rList35.getD k 0
  t := fun _ => 1
  A := 1
  B := 999984

theorem cert35_windowMin : cert35.WindowMin := by
  intro k _ x
  obtain ⟨s', hs', q, hq, h3, h1, h2, h4⟩ := search_sound 11 35 0 (fun _ => false) x vdw_35 (by omega)
  have hS : cert35.S = 11 := by decide
  have hm : cert35.m = 35 := rfl
  simp only [Nat.zero_add] at hq
  have hs'' : s' ∈ range cert35.S := by rw [hS]; exact Finset.mem_range.mpr hs'
  set s := s' + 1 with hs
  set i := q - 3 * s with hi
  have hpos : 1 ≤ stepMono 35 s x := by
    unfold stepMono
    apply Finset.card_pos.mpr
    refine ⟨i, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    intro j hj
    have e0 : i + 0 * s = i := by ring
    have e1 : i + 1 * s = q - 2 * s := by omega
    have e2 : i + 2 * s = q - s := by omega
    have e3 : i + 3 * s = q := by omega
    interval_cases j
    · rw [e0]
    · rw [e1, h2, ← h1]
    · rw [e2, h4, ← h1]
    · rw [e3, ← h1]
  calc cert35.t k = 1 := rfl
    _ ≤ cert35.W k s * stepMono cert35.m s x := by
        simp only [cert35]; omega
    _ ≤ ∑ s'' ∈ range cert35.S, cert35.W k (s'' + 1) * stepMono cert35.m (s'' + 1) x :=
        Finset.single_le_sum (f := fun s'' => cert35.W k (s'' + 1) * stepMono cert35.m (s'' + 1) x)
          (fun _ _ => Nat.zero_le _) hs''

theorem cert35_grid : cert35.gridOK = true := by decide +kernel

theorem cert35_value : (∑ k ∈ range cert35.K, ((cert35.R k * cert35.t k : ℕ) : ℚ) * cert35.Z k) * cert35.A / cert35.B =
    (1230461/9531180832 : ℚ) := by
  decide +kernel

/-- **Unconditional:** the explicit bound for the upstream `δ 4`, with no hypothesis. -/
theorem delta4_ge_explicit : ((1230461/9531180832 : ℚ) : ℝ) ≤ δ 4 := by
  have h := lemmaB cert35 (by decide) (by decide) (by decide) (by decide) cert35_windowMin
    (covBound_of_grid cert35 (by decide) (by decide) cert35_grid)
  rwa [cert35_value] at h

end Erdos1186.LemmaB

#print axioms Erdos1186.LemmaB.delta4_ge_explicit
