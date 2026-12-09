import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Lean.Elab.Tactic.Omega

/- Author: Sonny. -/
set_option autoImplicit false
namespace PoolClosure
variable {α : Type*} [DecidableEq α]

inductive Proof (pool seeds : Finset α) (catalog : Finset (Finset α × α)) : α → Prop
  | leaf {s} : s ∈ seeds → s ∈ pool → Proof pool seeds catalog s
  | step {s} (P : Finset α) : (P,s) ∈ catalog → s ∈ pool →
      (∀ p ∈ P, Proof pool seeds catalog p) → Proof pool seeds catalog s

def At (pool seeds : Finset α) (catalog : Finset (Finset α × α)) : ℕ → α → Prop
  | 0,s => s ∈ seeds ∧ s ∈ pool
  | n+1,s => At pool seeds catalog n s ∨
      s ∈ pool ∧ ∃ P, (P,s) ∈ catalog ∧ ∀ p ∈ P, At pool seeds catalog n p

theorem stage_mono (pool seeds : Finset α) (catalog : Finset (Finset α × α))
    {n m : ℕ} (hn : n ≤ m) {s : α} (hs : At pool seeds catalog n s) :
    At pool seeds catalog m s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simpa using hs
  | succ k ih => exact Or.inl ih

theorem stage_sound (pool seeds : Finset α) (catalog : Finset (Finset α × α))
    (n : ℕ) (s : α) (h : At pool seeds catalog n s) : Proof pool seeds catalog s := by
  induction n generalizing s with
  | zero => exact Proof.leaf h.1 h.2
  | succ n ih =>
    rcases h with hold | ⟨hpool,P,hcat,hP⟩
    · exact ih s hold
    · exact Proof.step P hcat hpool (fun p hp => ih p (hP p hp))

theorem reached_iff_proof (pool seeds : Finset α) (catalog : Finset (Finset α × α)) (s : α) :
    (∃ n, At pool seeds catalog n s) ↔ Proof pool seeds catalog s := by
  constructor
  · rintro ⟨n,hn⟩
    exact stage_sound pool seeds catalog n s hn
  · intro h
    induction h with
    | leaf hs hp => exact ⟨0,hs,hp⟩
    | step P hcat hp hP ih =>
      classical
      let height : α → ℕ := fun p => if h : p ∈ P then Nat.find (ih p h) else 0
      let N := P.sup height
      have hh : ∀ p ∈ P, At pool seeds catalog (height p) p := by
        intro p hp
        simp only [height,dif_pos hp]
        exact Nat.find_spec (ih p hp)
      have hN : ∀ p ∈ P, At pool seeds catalog N p := by
        intro p hp
        exact stage_mono pool seeds catalog (Finset.le_sup (f := height) hp) (hh p hp)
      exact ⟨N+1,Or.inr ⟨hp,P,hcat,hN⟩⟩

theorem stage_in_pool (pool seeds : Finset α) (catalog : Finset (Finset α × α))
    (n : ℕ) (s : α) (h : At pool seeds catalog n s) : s ∈ pool := by
  induction n with
  | zero => exact h.2
  | succ n ih => rcases h with hold | hnew; exact ih hold; exact hnew.1

theorem finite_saturation (pool seeds : Finset α) (catalog : Finset (Finset α × α)) :
    ∃ N, ∀ s, (∃ n, At pool seeds catalog n s) ↔ At pool seeds catalog N s := by
  classical
  let height : α → ℕ := fun s => if h : ∃ n, At pool seeds catalog n s then Nat.find h else 0
  refine ⟨pool.sup height,?_⟩
  intro s
  constructor
  · intro h
    have hs : s ∈ pool := by obtain ⟨n,hn⟩ := h; exact stage_in_pool pool seeds catalog n s hn
    have hh : At pool seeds catalog (height s) s := by
      simp only [height,dif_pos h]
      exact Nat.find_spec h
    exact stage_mono pool seeds catalog (Finset.le_sup (f := height) hs) hh
  · intro h
    exact ⟨pool.sup height,h⟩

theorem failure_scope (pool seeds : Finset α) (catalog : Finset (Finset α × α)) (s : α) :
    (¬ ∃ n, At pool seeds catalog n s) ↔ ¬ Proof pool seeds catalog s :=
  not_congr (reached_iff_proof pool seeds catalog s)

theorem zero_premise_rule (pool seeds : Finset α) (catalog : Finset (Finset α × α))
    (s : α) (hp : s ∈ pool) (hc : (∅,s) ∈ catalog) : At pool seeds catalog 1 s := by
  exact Or.inr ⟨hp,∅,hc,by simp⟩

#print axioms PoolClosure.stage_mono
#print axioms PoolClosure.stage_sound
#print axioms PoolClosure.reached_iff_proof
#print axioms PoolClosure.stage_in_pool
#print axioms PoolClosure.finite_saturation
#print axioms PoolClosure.failure_scope
#print axioms PoolClosure.zero_premise_rule
end PoolClosure
