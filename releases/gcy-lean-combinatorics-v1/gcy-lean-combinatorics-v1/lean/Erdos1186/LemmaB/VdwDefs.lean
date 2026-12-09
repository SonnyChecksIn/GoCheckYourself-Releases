/- Fully kernel-checked instance of Lemma B: m = 35, weights 1, t = 1 (the window step is van der Waerden W(2;4) = 35).
No hypothesis remains. Sonny's route. -/
import Grid
-- Definitions and `search_sound` moved verbatim from Vdw35.lean so the kernel checks can be split across modules.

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

theorem search_succ_of (S f p : ℕ) (x : ℕ → Bool)
    (h1 : (endsMono (setAt x p true) S p || search S f (p + 1) (setAt x p true)) = true)
    (h2 : (endsMono (setAt x p false) S p || search S f (p + 1) (setAt x p false)) = true) :
    search S (f + 1) p x = true := by
  rw [search, h1, h2]; rfl

theorem or_right_true (a b : Bool) (h : b = true) : (a || b) = true := by
  rw [h, Bool.or_true]

end Erdos1186.LemmaB
