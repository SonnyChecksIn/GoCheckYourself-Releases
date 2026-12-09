import P03Prelaunch

/- Sonny. Exact finite obstruction certificates for five-point designs. -/
namespace P03.Exclusion
open scoped BigOperators Matrix

abbrev Choice := Fin 5 → Fin 25

def gridPoint (i : Fin 25) : Point := (i.val / 5 + 1, i.val % 5 + 1)
def choicePoints (c : Choice) : Fin 5 → Point := fun r => gridPoint (c r)

def natEntry (z : Point) (j : Fin 10) : ℕ :=
  z.1 ^ (monomials j).1 * z.2 ^ (monomials j).2

structure Obstruction where
  support : Fin 5 → Fin 10
  coeff : Fin 5 → ℕ
  unitIndex : Fin 5

def valid (c : Choice) (p : ℕ) (w : Obstruction) : Prop :=
  Function.Injective w.support ∧ w.coeff w.unitIndex = 1 ∧
  ∀ r : Fin 5, (∑ i, w.coeff i * natEntry (choicePoints c r) (w.support i)) % p = 0

instance (c : Choice) (p : ℕ) (w : Obstruction) : Decidable (valid c p w) := by
  unfold valid
  infer_instance

structure Certificate where
  choice : Choice
  witness17 : Obstruction
  witness19 : Obstruction

def validBoth (c : Certificate) : Prop := valid c.choice 17 c.witness17 ∧ valid c.choice 19 c.witness19
instance (c : Certificate) : Decidable (validBoth c) := by unfold validBoth; infer_instance

theorem obstruction_sound {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (c : Choice) (w : Obstruction) (hw : valid c p w) : ¬ Hits (choicePoints c) K := by
  intro hh
  obtain ⟨hs, hunit, hz⟩ := hw
  have hev : ∀ r, ∑ i, (w.coeff i : K) * ((choicePoints c r).1 : K) ^
      (monomials (w.support i)).1 * ((choicePoints c r).2 : K) ^
      (monomials (w.support i)).2 = 0 := by
    intro r
    have hd : p ∣ ∑ i, w.coeff i * natEntry (choicePoints c r) (w.support i) :=
      Nat.dvd_of_mod_eq_zero (hz r)
    have hcast := (CharP.cast_eq_zero_iff K p _).mpr hd
    simpa [natEntry, mul_assoc] using hcast
  have hzero := selected_kernel_zero (choicePoints c) hh w.support hs (by decide)
    (fun i => (w.coeff i : K)) hev
  have h := congrFun hzero w.unitIndex
  simpa [hunit] using h

def eligible (c : Choice) : Bool := decide
  (4 ≤ (Finset.univ.image fun r => (choicePoints c r).1).card ∧
   4 ≤ (Finset.univ.image fun r => (choicePoints c r).2).card)

def choices : List Choice :=
  (List.finRange 25).flatMap fun a =>
  ((List.finRange 25).filter fun b => a < b).flatMap fun b =>
  ((List.finRange 25).filter fun c => b < c).flatMap fun c =>
  ((List.finRange 25).filter fun d => c < d).flatMap fun d =>
  ((List.finRange 25).filter fun e => d < e).map fun e => ![a,b,c,d,e]

theorem choices_cover (c : Choice) (hc : StrictMono c) : c ∈ choices := by
  have he : ![c 0,c 1,c 2,c 3,c 4] = c := by funext i; fin_cases i <;> rfl
  rw [← he]
  simp only [choices, List.mem_flatMap, List.mem_filter, List.mem_map,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨c 0, ⟨c 1, hc (by decide), ⟨c 2, hc (by decide),
    ⟨c 3, hc (by decide), ⟨c 4, hc (by decide), rfl⟩⟩⟩⟩⟩

theorem eligible_of_hits {K : Type*} [Field K] (c : Choice)
    (hh : Hits (choicePoints c) K) : eligible c = true := by
  simp only [eligible, decide_eq_true_eq]
  exact ⟨distinct_x_at_least_four _ hh, distinct_y_at_least_four _ hh⟩

#print axioms obstruction_sound
#print axioms choices_cover
end P03.Exclusion
