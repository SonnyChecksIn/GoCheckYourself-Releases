import Mathlib.Data.Set.Basic
/- Author: Sonny. -/
set_option autoImplicit false
namespace DetectorHitting
variable {P X K : Type*} [Zero K]
def Detects (allowed : Set P) (eval : P → X → K) (T : Set X) : Prop :=
  ∀ p∈allowed, ∃ x∈T, eval p x≠0
def Edges (allowed : Set P) (eval : P → X → K) : Set (Set X) :=
  {s | ∃ p∈allowed, s={x | eval p x≠0}}
def Hits (edges : Set (Set X)) (T : Set X) : Prop :=
  ∀ s∈edges, ∃ x∈T, x∈s
theorem detector_iff_hitting (allowed : Set P) (eval : P → X → K) (T : Set X) :
    Detects allowed eval T ↔ Hits (Edges allowed eval) T := by
  constructor
  · intro hd s hs
    obtain ⟨p,hp,rfl⟩ := hs
    exact hd p hp
  · intro hh p hp
    exact hh {x | eval p x≠0} ⟨p,hp,rfl⟩
theorem empty_edge_obstructs (allowed : Set P) (eval : P → X → K)
    (p : P) (hp : p∈allowed) (hz : ∀ x, eval p x=0) (T : Set X) :
    ¬ Detects allowed eval T := by
  intro h
  obtain ⟨x,hx,hne⟩ := h p hp
  exact hne (hz x)
#print axioms DetectorHitting.detector_iff_hitting
#print axioms DetectorHitting.empty_edge_obstructs
end DetectorHitting
