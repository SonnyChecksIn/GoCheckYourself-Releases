import TheoremI.SoundDesign

/-!
# Splitting the literal design check into one kernel decision per generator

23 October 2026.

`Enc.checkDesign` enumerates every admitted row of `(F, E)`; on the pyramid unions this is too much work for one
kernel `decide` under the 5 GB memory rule of this machine.  `Enc.designRowOk` is the row check of ONE generator
(it is definitionally the `rowOk` inside `checkDesign`), `Enc.designRowOkIdx` addresses a generator by its index in a
list, and `checkDesign_of_parts` reassembles the verdict of `checkDesign` from one proof per generator, so that
`checkDesign_sound` applies unchanged.
-/

namespace ENS

namespace Enc

/-- The row check of `checkDesign` for one generator `(poly, charge)`: `pred` (the design) kills every admitted row
`X μ · poly` with `μ` over the old variables and the selectors of `E`. -/
def designRowOk (nold D : Nat) (E : EPackage) (pred : Nat → Bool) (poly : List Nat) (charge : Nat) : Bool :=
  if charge ≤ D then
    (submasks (List.range nold ++ eselectors E) (D - charge)).all fun μ =>
      xorList (poly.map fun c => pred (μ ||| c)) = false
  else true

/-- The row check for the generator `G[i]` (vacuous if there is none). -/
def designRowOkIdx (nold D : Nat) (E : EPackage) (pred : Nat → Bool) (G : List EGen) (i : Nat) : Bool :=
  match G[i]? with
  | some g => designRowOk nold D E pred g.poly g.charge
  | none => true

/-- `pred` kills every row `X (fixed ||| μ) · poly` with `μ` over `bits`, `|μ| ≤ k` (a chunk of the multiplier
enumeration). -/
def rowsOk (pred : Nat → Bool) (poly : List Nat) (fixed : Nat) (bits : List Nat) (k : Nat) : Bool :=
  (submasks bits k).all fun μ => xorList (poly.map fun c => pred (fixed ||| μ ||| c)) = false

/-- The chunked enumeration: split along the initial `d` variables of `bits` (each split: multipliers without the
variable, and multipliers with it). -/
def rowsOkSplit (pred : Nat → Bool) (poly : List Nat) (fixed : Nat) : Nat → List Nat → Nat → Bool
  | 0, bits, k => rowsOk pred poly fixed bits k
  | _ + 1, [], k => rowsOk pred poly fixed [] k
  | _ + 1, b :: bs, 0 => rowsOk pred poly fixed (b :: bs) 0
  | d + 1, b :: bs, k + 1 => rowsOkSplit pred poly fixed d bs (k + 1) && rowsOk pred poly (fixed ||| (1 <<< b)) bs k

end Enc

theorem rowsOk_cons (pred : ℕ → Bool) (poly : List ℕ) (fixed b : ℕ) (bs : List ℕ) (k : ℕ) :
    Enc.rowsOk pred poly fixed (b :: bs) (k + 1) =
      (Enc.rowsOk pred poly fixed bs (k + 1) && Enc.rowsOk pred poly (fixed ||| (1 <<< b)) bs k) := by
  unfold Enc.rowsOk
  rw [Enc.submasks, List.all_append, List.all_map]
  congr 1
  congr 1
  funext μ
  simp only [Function.comp]
  rw [show fixed ||| (μ ||| 1 <<< b) = fixed ||| 1 <<< b ||| μ by rw [Nat.or_comm μ, ← Nat.or_assoc]]

theorem rowsOkSplit_eq (pred : ℕ → Bool) (poly : List ℕ) (fixed : ℕ) :
    ∀ (d : ℕ) (bits : List ℕ) (k : ℕ), Enc.rowsOkSplit pred poly fixed d bits k = Enc.rowsOk pred poly fixed bits k
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, 0 => rfl
  | d + 1, b :: bs, k + 1 => by
    rw [Enc.rowsOkSplit, rowsOkSplit_eq pred poly fixed d, ← rowsOk_cons]

/-- The row check of one generator through the chunked enumeration. -/
theorem designRowOk_iff_split (d : ℕ) {nold D : ℕ} {E : EPackage} {pred : ℕ → Bool} {poly : List ℕ} {charge : ℕ} :
    Enc.designRowOk nold D E pred poly charge = true ↔
      (charge ≤ D →
        Enc.rowsOkSplit pred poly 0 d (List.range nold ++ Enc.eselectors E) (D - charge) = true) := by
  rw [rowsOkSplit_eq]
  unfold Enc.designRowOk Enc.rowsOk
  split_ifs with h
  · simp only [Nat.zero_or, h, true_implies]
  · simp [h]

theorem checkDesign_eq (n nold D : ℕ) (F : List EGen) (E : EPackage) (pred : ℕ → Bool) :
    Enc.checkDesign n nold D F E pred =
      (Enc.wfCommon n nold F E [] && pred 0 && (F.all fun g => Enc.designRowOk nold D E pred g.poly g.charge) &&
        ((Enc.egens n E).all fun g => Enc.designRowOk nold D E pred g.poly g.charge)) := rfl

theorem designRowOk_of_idx {nold D : ℕ} {E : EPackage} {pred : ℕ → Bool} {G : List EGen}
    (h : ∀ i, i < G.length → Enc.designRowOkIdx nold D E pred G i = true) :
    ∀ g ∈ G, Enc.designRowOk nold D E pred g.poly g.charge = true := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
  have := h i hi
  unfold Enc.designRowOkIdx at this
  rw [List.getElem?_eq_getElem hi] at this
  exact this

/-- The verdict of `checkDesign` from one proof per generator. -/
theorem checkDesign_of_parts {n nold D : ℕ} {F : List EGen} {E : EPackage} {pred : ℕ → Bool}
    (hc : Enc.wfCommon n nold F E [] = true) (h0 : pred 0 = true)
    (hF : ∀ i, i < F.length → Enc.designRowOkIdx nold D E pred F i = true)
    (hE : ∀ i, i < (Enc.egens n E).length → Enc.designRowOkIdx nold D E pred (Enc.egens n E) i = true) :
    Enc.checkDesign n nold D F E pred = true := by
  rw [checkDesign_eq]
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨hc, h0⟩, designRowOk_of_idx hF⟩, designRowOk_of_idx hE⟩

end ENS
