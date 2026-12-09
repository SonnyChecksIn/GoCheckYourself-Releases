import Growth
namespace ArraysGrowth
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
def seedMask : Fin 16 → Nat := ![0,24,20,12,18,10,6,30,17,9,5,29,3,27,23,15]
def paritySeed (r : Fin 16) (c : Fin 5) : Bool := (seedMask r).testBit c.val
def repairBit (z : Fin 32) (c : Fin 5) : Bool := z.val.testBit c.val
theorem parity_seed_covers : Covers paritySeed 4 := by unfold Covers; decide
theorem repair_bit_surjective : ∀ w : Fin 5 → Bool, ∃ z : Fin 32, repairBit z = w := by decide
def triangles : Fin 32 → Fin 3 → Fin 16 := ![![1,2,3],![0,1,2],![0,1,2],![0,1,2],![0,1,4],![0,1,2],![0,1,2],![0,1,2],![0,2,4],![0,1,2],![0,1,2],![0,1,2],![0,1,2],![0,1,2],![0,1,2],![0,1,2],![0,3,5],![0,1,2],![0,1,2],![0,1,2],![0,1,3],![0,1,2],![0,1,2],![0,1,2],![0,2,3],![0,1,2],![0,1,2],![0,1,2],![0,1,4],![0,1,2],![0,1,2],![0,1,2]]
def leftVertex (z : Fin 32) (e : Fin 3) : Fin 16 := triangles z e
def rightVertex (z : Fin 32) (e : Fin 3) : Fin 16 := triangles z ⟨(e.val+1)%3, by omega⟩
def support (z : Fin 32) (e : Fin 3) : Finset (Fin 5) :=
  Finset.univ.filter (fun c => paritySeed (leftVertex z e) c = paritySeed (rightVertex z e) c)

theorem finite_triangle_certificate (z : Fin 32) (e : Fin 3) :
    (support z e).card = 3 ∧
    (∀ r : Fin 16, (∀ c ∈ support z e, paritySeed r c = paritySeed (leftVertex z e) c) →
      r = leftVertex z e ∨ r = rightVertex z e) ∧
    (∃ c ∈ support z e, repairBit z c ≠ paritySeed (leftVertex z e) c) := by
  fin_cases z <;> fin_cases e <;> decide

def oneRowExtension (z : Fin 32) (x : Fin 16 → Bool) (b : Bool) :
    Option (Fin 16) → Option (Fin 5) → Bool
  | none, none => b
  | none, some c => repairBit z c
  | some r, none => x r
  | some r, some c => paritySeed r c

theorem parity_cannot_add_column_and_one_row (z : Fin 32) (x : Fin 16 → Bool) (b : Bool) :
    ¬ Covers (oneRowExtension z x b) 4 := by
  classical
  intro h
  have splitEdge : ∀ e : Fin 3, x (leftVertex z e) ≠ x (rightVertex z e) := by
    intro e heq
    obtain ⟨hc,hex,hmiss⟩ := finite_triangle_certificate z e
    let S : Finset (Option (Fin 5)) := insert none ((support z e).image some)
    have hS : S.card ≤ 4 := by
      have him : ((support z e).image some).card = (support z e).card :=
        Finset.card_image_of_injective _ (Option.some_injective _)
      have hno : (none : Option (Fin 5)) ∉ (support z e).image some := by simp
      simp [S,Finset.card_insert_of_notMem hno,him,hc]
    let w : Option (Fin 5) → Bool := fun c => match c with
      | none => Bool.not (x (leftVertex z e))
      | some c => paritySeed (leftVertex z e) c
    obtain ⟨r,hr⟩ := h S hS w
    have hn := hr none (by simp [S])
    have hold : ∀ c ∈ support z e, oneRowExtension z x b r (some c) =
        paritySeed (leftVertex z e) c := by
      intro c hcs
      exact hr (some c) (by simp [S,hcs])
    cases r with
    | none =>
      obtain ⟨c,hcs,hbad⟩ := hmiss
      exact hbad (hold c hcs)
    | some r =>
      obtain hr | hr := hex r hold
      · subst r
        simpa [oneRowExtension,w] using hn
      · subst r
        simpa [oneRowExtension,w,heq] using hn
  have h01 := splitEdge 0
  have h12 := splitEdge 1
  have h20 := splitEdge 2
  apply triangle_not_two_colorable (x (triangles z 0)) (x (triangles z 1))
    (x (triangles z 2)) h01 h12
  exact h20

#print axioms finite_triangle_certificate
#print axioms parity_cannot_add_column_and_one_row
#print axioms parity_seed_covers
#print axioms repair_bit_surjective
end ArraysGrowth
