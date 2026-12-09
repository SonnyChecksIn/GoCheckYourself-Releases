import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
namespace PrefixWitness
def Feasible (R : List Bool → Prop) (p : List Bool) (n : ℕ) : Prop :=
  ∃ s, s.length = n ∧ R (p++s)

def greedy (dec : ℕ → List Bool → Bool) : ℕ → List Bool → List Bool × ℕ
  | 0,p => (p,0)
  | n+1,p =>
    let b := if dec n (p++[false]) then false else true
    let r := greedy dec n (p++[b])
    (r.1,r.2+1)

theorem word_length (dec : ℕ → List Bool → Bool) (n : ℕ) (p : List Bool) :
    (greedy dec n p).1.length = p.length+n := by
  induction n generalizing p with
  | zero => simp [greedy]
  | succ n ih => simp [greedy,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem query_count (dec : ℕ → List Bool → Bool) (n : ℕ) (p : List Bool) :
    (greedy dec n p).2 = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [greedy,ih]

theorem greedy_correct (R : List Bool → Prop) (dec : ℕ → List Bool → Bool)
    (hdec : ∀ n p, dec n p = true ↔ Feasible R p n) (n : ℕ) (p : List Bool)
    (hf : Feasible R p n) : R (greedy dec n p).1 := by
  induction n generalizing p with
  | zero =>
    obtain ⟨s,hs,hR⟩ := hf
    have he : s = [] := List.length_eq_zero_iff.mp hs
    subst s
    simpa [greedy] using hR
  | succ n ih =>
    by_cases hd : dec n (p++[false]) = true
    · have hr := ih (p++[false]) ((hdec n (p++[false])).mp hd)
      simpa [greedy,hd] using hr
    · have ht : Feasible R (p++[true]) n := by
        obtain ⟨s,hlen,hR⟩ := hf
        cases s with
        | nil => simp at hlen
        | cons b s =>
          have hs : s.length = n := by simpa using hlen
          cases b with
          | false =>
            exfalso
            apply hd
            apply (hdec n (p++[false])).mpr
            exact ⟨s,hs,by simpa [List.append_assoc] using hR⟩
          | true => exact ⟨s,hs,by simpa [List.append_assoc] using hR⟩
      have hr := ih (p++[true]) ht
      simpa [greedy,hd] using hr

def solve (dec : ℕ → List Bool → Bool) (n : ℕ) : Option (List Bool) × ℕ :=
  if dec n [] then
    let r := greedy dec n []
    (some r.1,1+r.2)
  else (none,1)

theorem solve_query_bound (dec : ℕ → List Bool → Bool) (n : ℕ) :
    (solve dec n).2 ≤ n+1 := by
  by_cases hd : dec n [] = true <;> simp [solve,hd,query_count] <;> omega

theorem search_sound (R : List Bool → Prop) (dec : ℕ → List Bool → Bool)
    (hdec : ∀ n p, dec n p = true ↔ Feasible R p n) (n : ℕ) (w : List Bool)
    (hw : (solve dec n).1 = some w) : R w ∧ w.length = n := by
  by_cases hd : dec n [] = true
  · have he : (greedy dec n []).1 = w := by simpa [solve,hd] using hw
    rw [← he]
    exact ⟨greedy_correct R dec hdec n [] ((hdec n []).mp hd),by simpa using word_length dec n []⟩
  · simp [solve,hd] at hw

theorem no_result_iff (R : List Bool → Prop) (dec : ℕ → List Bool → Bool)
    (hdec : ∀ n p, dec n p = true ↔ Feasible R p n) (n : ℕ) :
    (solve dec n).1 = none ↔ ¬ Feasible R [] n := by
  have he := hdec n []
  by_cases hd : dec n [] = true <;> simp [solve,hd,← he]

#print axioms PrefixWitness.word_length
#print axioms PrefixWitness.query_count
#print axioms PrefixWitness.greedy_correct
#print axioms PrefixWitness.solve_query_bound
#print axioms PrefixWitness.search_sound
#print axioms PrefixWitness.no_result_iff
end PrefixWitness
