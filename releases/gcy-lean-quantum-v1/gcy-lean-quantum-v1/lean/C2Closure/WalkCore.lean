import FiniteCore
namespace FiniteLadder

def column {R : Type} {N : Nat} (W : Matrix (Fin N) (Fin N) R) (k : Fin N) := fun i => W i k

def WalkTable {R : Type} [Semiring R] {N : Nat} (hN : 0<N)
    (A W : Matrix (Fin N) (Fin N) R) (w : Fin N → R) : Prop :=
  column W ⟨0,hN⟩ = w ∧
  ∀ k : Fin N, if h : k.val+1<N then column W ⟨k.val+1,h⟩ = A.mulVec (column W k) else True

instance {N} (W : IM N) (s p c : IV N) (t d a b : ℤ) :
    Decidable (DataCertificate W s p c t d a b) := by unfold DataCertificate; infer_instance
instance {N} (hN : 0<N) (A W : IM N) (w : IV N) :
    Decidable (WalkTable hN A W w) := by unfold WalkTable; infer_instance

def walk {N : Nat} (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) : Nat → (Fin N → ℝ)
 | 0 => w
 | k+1 => A.mulVec (walk A w k)

theorem walk_table_real {N} (hN : 0<N) (A W : IM N) (w : IV N)
    (h : WalkTable hN A W w) :
    WalkTable hN (realM A) (realM W) (realV w) := by
  constructor
  · funext i
    exact congrArg (fun z : ℤ => (z : ℝ)) (congrFun h.1 i)
  · intro k
    by_cases hk : k.val+1<N
    · simp only [dif_pos hk]
      have e := h.2 k
      simp only [dif_pos hk] at e
      funext i
      have ei := congrFun e i
      change (W i ⟨k.val+1,hk⟩:ℝ) = ∑ j, (A i j:ℝ)*(W j k:ℝ)
      exact_mod_cast ei
    · simp only [dif_neg hk]

theorem columns_are_walks {N} (hN : 0<N)
    (A W : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ)
    (h : WalkTable hN A W w) :
    ∀ k hk, column W ⟨k,hk⟩ = walk A w k := by
  intro k
  induction k with
  | zero => intro hk; exact h.1
  | succ k ih =>
    intro hk
    have hk0 : k<N := Nat.lt_of_succ_lt hk
    have hs := h.2 ⟨k,hk0⟩
    simp only [dif_pos hk] at hs
    rw [hs, ih hk0]
    rfl

def receiverMatrix {N} (A : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :=
  fun i (j : Fin N) => walk A w j.val i

theorem projection_of_receiver_walks {N} (hN : 0<N) (A W : IM N) (w s p c : IV N)
    (t d a b : ℤ) (hw : WalkTable hN A W w) (hc : DataCertificate W s p c t d a b) :
    ProjectionClaim (receiverMatrix (realM A) (realV w)) (realV s)
      (fun i => (p i:ℝ)/(t:ℝ)) ((a:ℝ)/(b:ℝ)) := by
  have eqW : realM W = receiverMatrix (realM A) (realV w) := by
    funext i j
    exact congrFun (columns_are_walks hN _ _ _ (walk_table_real hN A W w hw) j.val j.isLt) i
  rw [← eqW]
  exact integer_to_real_projection W s p c t d a b hc

#print axioms walk_table_real
#print axioms columns_are_walks
#print axioms projection_of_receiver_walks
end FiniteLadder

