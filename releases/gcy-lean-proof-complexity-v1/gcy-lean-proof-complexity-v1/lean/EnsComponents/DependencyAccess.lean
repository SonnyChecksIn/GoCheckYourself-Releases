import Mathlib.Tactic

/- Author: Sonny. Syntactic ancestral support. Every fresh selector is assigned access
   to all old-variable ancestors of all arguments in its full block.
   This is not unique semantic dependence, nor an algebraic degree lower bound. -/
set_option autoImplicit false
namespace ENSAccess

variable {O V R T : Type} [DecidableEq O] [DecidableEq V]

def blockAccess (A : V → Finset O) (args : Finset V) : Finset O := args.biUnion A

def extendAccess (A : V → Finset O) (args : Finset V) : Sum V R → Finset O
  | .inl v => A v
  | .inr _ => blockAccess A args

theorem old_unchanged (A : V → Finset O) (args : Finset V) (v : V) :
    extendAccess (R:=R) A args (.inl v) = A v := rfl

theorem argument_access (A : V → Finset O) (args : Finset V) (v : V)
    (hv : v ∈ args) : A v ⊆ blockAccess A args := by
  intro o ho
  exact Finset.mem_biUnion.mpr ⟨v,hv,ho⟩

theorem access_card_bound (A : V → Finset O) (args : Finset V) :
    (blockAccess A args).card ≤ ∑ v ∈ args, (A v).card :=
  Finset.card_biUnion_le

theorem fresh_chain_access [DecidableEq R] (A : V → Finset O)
    (args : Finset V) (next : Finset (Sum V R)) (v : V) (r : R) (t : T)
    (hv : v ∈ args) (hr : Sum.inr r ∈ next) :
    A v ⊆ extendAccess (extendAccess A args) next (Sum.inr t) := by
  change A v ⊆ blockAccess (extendAccess A args) next
  have hfirst : A v ⊆ extendAccess A args (Sum.inr r) := argument_access A args v hv
  exact hfirst.trans (argument_access (extendAccess A args) next (Sum.inr r) hr)

/-- Any finite chain of certified argument edges preserves ancestor inclusion. -/
theorem dependency_path_access (A : V → Finset O) (edge : V → V → Prop)
    (sound : ∀ u v, edge u v → A u ⊆ A v) {u v : V}
    (path : Relation.ReflTransGen edge u v) : A u ⊆ A v := by
  induction path with
  | refl => exact fun _ h => h
  | tail hpath hstep ih => exact ih.trans (sound _ _ hstep)

/-- A prefix block over distinct old coordinates declares access to its whole prefix. -/
theorem prefix_access (k : Nat) :
    blockAccess (fun j : Nat => {j}) (Finset.range k) = Finset.range k := by
  ext j
  simp [blockAccess]

#print axioms old_unchanged
#print axioms argument_access
#print axioms access_card_bound
#print axioms fresh_chain_access
#print axioms dependency_path_access
#print axioms prefix_access
end ENSAccess
