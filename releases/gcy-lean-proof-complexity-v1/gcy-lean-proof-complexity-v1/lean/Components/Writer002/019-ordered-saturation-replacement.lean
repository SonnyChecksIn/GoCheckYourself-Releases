import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega
/- Author: Sonny. -/
set_option autoImplicit false
noncomputable section
namespace SupportWeight

theorem distinct_weight_le_record_weight {α : Type*} [DecidableEq α]
    (w : α → ℕ) (records : List α) :
    (∑ s ∈ records.toFinset, w s) ≤ (records.map w).sum := by
  induction records with
  | nil => simp
  | cons a records ih =>
    by_cases h : a ∈ records.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem h]
      simpa using le_trans ih (Nat.le_add_left _ _)
    · simpa [List.toFinset_cons, Finset.sum_insert h] using Nat.add_le_add_left ih (w a)

theorem missing_weight_le_record_weight {α : Type*} [DecidableEq α]
    (w : α → ℕ) (old : Finset α) (records : List α) :
    (∑ s ∈ records.toFinset \ old, w s) ≤ (records.map w).sum := by
  calc
    _ ≤ ∑ s ∈ records.toFinset, w s :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    _ ≤ _ := distinct_weight_le_record_weight w records

#print axioms SupportWeight.distinct_weight_le_record_weight
#print axioms SupportWeight.missing_weight_le_record_weight
end SupportWeight

namespace OrderedPoolReuse
variable {A : Type*} [DecidableEq A]
def At (pool seeds : Finset A) (catalog : Finset (List A×A)) : ℕ → A → Prop
  | 0,s => s∈seeds ∧ s∈pool
  | n+1,s => At pool seeds catalog n s ∨
      s∈pool ∧ ∃ ps, (ps,s)∈catalog ∧ ∀ p∈ps, At pool seeds catalog n p
def Reach (pool seeds : Finset A) (catalog : Finset (List A×A)) (s : A) : Prop :=
  ∃ n, At pool seeds catalog n s
def reps (pool seeds : Finset A) (catalog : Finset (List A×A)) : Finset A := by
  classical exact pool.filter (Reach pool seeds catalog)
def discoveryRank (pool seeds : Finset A) (catalog : Finset (List A×A)) (s : A) : ℕ := by
  classical exact if h:Reach pool seeds catalog s then Nat.find h else 0

theorem stage_in_pool (pool seeds : Finset A) (catalog : Finset (List A×A))
    (n : ℕ) (s : A) (h : At pool seeds catalog n s) : s∈pool := by
  induction n with
  | zero => exact h.2
  | succ n ih => rcases h with h|h; exact ih h; exact h.1

theorem extract_ordered_witness (pool seeds : Finset A) (catalog : Finset (List A×A)) :
    ∀ s∈reps pool seeds catalog, s∈seeds ∨ ∃ ps, (ps,s)∈catalog ∧
      ∀ p∈ps, p∈reps pool seeds catalog ∧
        discoveryRank pool seeds catalog p < discoveryRank pool seeds catalog s := by
  classical
  intro s hs
  have hr : Reach pool seeds catalog s := (Finset.mem_filter.mp hs).2
  have ha := Nat.find_spec hr
  cases hn : Nat.find hr with
  | zero =>
    rw [hn] at ha
    exact Or.inl ha.1
  | succ n =>
    rw [hn] at ha
    rcases ha with hold | ⟨hpool,ps,hcat,hP⟩
    · have hh := Nat.find_min' hr hold
      omega
    · refine Or.inr ⟨ps,hcat,?_⟩
      intro p hp
      have hpr : Reach pool seeds catalog p := ⟨n,hP p hp⟩
      refine ⟨Finset.mem_filter.mpr ⟨stage_in_pool pool seeds catalog n p (hP p hp),hpr⟩,?_⟩
      simp only [discoveryRank,dif_pos hpr,dif_pos hr]
      have hl := Nat.find_min' hpr (hP p hp)
      omega

structure Dag (Seed : A → Prop) (Rule Forbidden : List A → A → Prop) (goal : A) where
  nodes : Finset A
  goal_mem : goal∈nodes
  rank : A → ℕ
  witness : ∀ s∈nodes, Seed s ∨ ∃ ps, Rule ps s ∧ ¬ Forbidden ps s ∧
    ∀ p∈ps, p∈nodes ∧ rank p < rank s

theorem saturation_builds_dag (pool seeds : Finset A) (catalog : Finset (List A×A))
    (Seed : A → Prop) (Rule Forbidden : List A → A → Prop)
    (hs : ∀ s∈seeds, Seed s)
    (hc : ∀ ps s, (ps,s)∈catalog → Rule ps s ∧ ¬ Forbidden ps s)
    (goal : A) (hgoal : Reach pool seeds catalog goal) :
    ∃ dag : Dag Seed Rule Forbidden goal, dag.nodes⊆pool := by
  classical
  have hgpool : goal∈pool := by
    obtain ⟨n,hn⟩ := hgoal
    exact stage_in_pool pool seeds catalog n goal hn
  refine ⟨⟨reps pool seeds catalog,Finset.mem_filter.mpr ⟨hgpool,hgoal⟩,
    discoveryRank pool seeds catalog,?_⟩,Finset.filter_subset _ _⟩
  intro s hsR
  rcases extract_ordered_witness pool seeds catalog s hsR with hseed | ⟨ps,hps,hparents⟩
  · exact Or.inl (hs s hseed)
  · exact Or.inr ⟨ps,(hc ps s hps).1,(hc ps s hps).2,hparents⟩

theorem pool_weight_bound (U old extra : Finset A) (w : A → ℕ) (T : ℕ)
    (hU : U ⊆ old ∪ extra) (hold : (∑ s ∈ old, w s) ≤ T) :
    (∑ s ∈ U, w s) ≤ T + (∑ s ∈ extra \ old, w s) := by
  have heq : old ∪ extra = old ∪ (extra \ old) := by ext s; simp
  have hd : Disjoint old (extra \ old) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    exact (Finset.mem_sdiff.mp ht).2 hs
  calc
    (∑ s ∈ U, w s) ≤ ∑ s ∈ old ∪ extra, w s := Finset.sum_le_sum_of_subset hU
    _ = (∑ s ∈ old, w s) + (∑ s ∈ extra \ old, w s) := by rw [heq,Finset.sum_union hd]
    _ ≤ _ := Nat.add_le_add_right hold _


theorem conditional_replacement (original : List A) (extra seeds : Finset A)
    (catalog : Finset (List A×A)) (Seed : A → Prop) (Rule Forbidden : List A → A → Prop)
    (hs : ∀ s∈seeds, Seed s)
    (hc : ∀ ps s, (ps,s)∈catalog → Rule ps s ∧ ¬ Forbidden ps s)
    (depth weight : A → ℕ) (d : ℕ)
    (hd : ∀ s∈original.toFinset∪extra, depth s≤d)
    (goal : A) (hgoal : Reach (original.toFinset∪extra) seeds catalog goal) :
    ∃ dag : Dag Seed Rule Forbidden goal,
      (∀ s∈dag.nodes, depth s≤d) ∧
      (∑ s∈dag.nodes, weight s) ≤ (original.map weight).sum+
        (∑ s∈extra\original.toFinset, weight s) := by
  obtain ⟨dag,hsub⟩ := saturation_builds_dag (original.toFinset∪extra) seeds catalog
    Seed Rule Forbidden hs hc goal hgoal
  refine ⟨dag,fun s hs => hd s (hsub hs),?_⟩
  exact pool_weight_bound dag.nodes original.toFinset extra weight (original.map weight).sum
    hsub (SupportWeight.distinct_weight_le_record_weight weight original)

#print axioms OrderedPoolReuse.stage_in_pool
#print axioms OrderedPoolReuse.extract_ordered_witness
#print axioms OrderedPoolReuse.saturation_builds_dag
#print axioms OrderedPoolReuse.pool_weight_bound
#print axioms OrderedPoolReuse.conditional_replacement
end OrderedPoolReuse
