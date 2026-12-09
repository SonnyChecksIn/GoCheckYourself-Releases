import Php8.Sym

/-!
# Lemmas for the lane assembly

Sonny, 23 October 2026. Private. lean-php8-instance-001.

* `isPseudoCompletion_of_parts`: the companion half of `checkPseudoP_sound`, with the base design given as a
  hypothesis (here: from the orbit representatives, `isBaseDesign_of_reps`), not re-checked per package.
* `selShiftE t E`: `E` with its selector indices moved by `fNat^[t]` (arguments unchanged); its decoded selector
  set is the `gP ^ t`-image of `E`'s (`sel_selShiftE`), so the selector-disjointness of all 216 translates is one
  encoded check (`pairwiseDisjointSel`).
-/

open Finset

namespace ENS

section pseudo

variable {n nold D : ℕ} [NeZero n] {F : List EGen} {E : EPackage} {pred : ℕ → Bool} {φ : List (ℕ × List ℕ)}

theorem isPseudoCompletion_of_parts (hcommon : Enc.wfCommon n nold F E [] = true) (hphi : Enc.wfPhi n nold φ = true)
    (hℓ : IsBaseDesign (oldSet n nold) (decEllP n pred) D (F.map (decGen n)))
    (hcomp : ((Enc.egensRed n E).all fun g =>
      Enc.genRowsOk (List.range nold ++ Enc.eselectors E) D (Enc.ellPhiMonoP nold pred φ) g.poly g.charge) = true) :
    IsPseudoCompletion (oldSet n nold) (decEllP n pred) D (F.map (decGen n)) (decPackage n E) (decPhi n φ) := by
  obtain ⟨hnn, -, hF, hwf⟩ := wfCommon_sound hcommon
  have hFv : ∀ f ∈ F.map (decGen n), f.poly.VarsIn (oldSet n nold) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact varsIn_decPoly (wfGen_sound (hF g hg)).2
  refine isPseudoCompletion_of_companions _ hℓ hFv (decPhi_empty φ) (decPhi_varsIn hphi) (decPhi_degLE hphi) ?_
  intro g' hg' m hm hd
  rw [decPackage_gens hnn hwf] at hg'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
  obtain ⟨c, hc, rfl⟩ := exists_code m
  simp only [List.all_eq_true] at hcomp
  have hcode := hcomp ⟨Enc.reduceList g.poly, g.charge⟩ (List.mem_map.2 ⟨g, hg, rfl⟩)
  have hchg : g.charge ≤ D := by
    have := hd; simp only [decGen] at this; omega
  unfold Enc.genRowsOk Enc.rowsOk at hcode
  try simp only at hcode
  rw [if_pos hchg, List.all_eq_true] at hcode
  have hmem : c ∈ Enc.submasks (List.range nold ++ Enc.eselectors E) (D - g.charge) := by
    refine mem_submasks _ _ c hc (bits_subset_U hwf hc hm) ?_
    rw [← deg_decMono]; simp only [decGen] at hd; omega
  have hrow := hcode c hmem
  rw [decide_eq_true_eq] at hrow
  simp only [Nat.zero_or] at hrow
  have hgl : ∀ c ∈ Enc.reduceList g.poly, c < 2 ^ n :=
    fun c hc => egens_codes_lt hnn hwf g hg c (mem_of_mem_reduceList _ c hc)
  rw [decGen]
  try simp only
  rw [← decPoly_reduceList g.poly, ← ellPhiRowP_eq hphi hnn hc hgl, hrow]
  rfl

end pseudo

namespace Php8

/-- `E` with every selector index moved `t` translates forward (arguments unchanged). -/
def selShiftE (t : ℕ) (E : EPackage) : EPackage :=
  ⟨E.blocks.map fun B => ⟨B.args, B.sel.map (List.map fun v => fNat^[t] v)⟩⟩

theorem mem_eselectors_selShiftE {t : ℕ} {E : EPackage} {v : ℕ} :
    v ∈ Enc.eselectors (selShiftE t E) ↔ ∃ w ∈ Enc.eselectors E, fNat^[t] w = v := by
  simp only [mem_eselectors]
  constructor
  · rintro ⟨B', hB', row', hrow', hv⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hrow'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact ⟨w, ⟨B, hB, row, hrow, hw⟩, rfl⟩
  · rintro ⟨w, ⟨B, hB, row, hrow, hw⟩, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨B, hB, rfl⟩, _, List.mem_map.2 ⟨row, hrow, rfl⟩, List.mem_map.2 ⟨w, hw, rfl⟩⟩

theorem sel_selShiftE (t : ℕ) {E : EPackage} (hwf : Enc.wfPackage 747 72 E = true) :
    (decPackage 747 (selShiftE t E)).sel = (decPackage 747 E).sel.map (gP ^ t).toEmbedding := by
  ext i
  rw [mem_sel_decPackage, Finset.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_eselectors_selShiftE.1 hv
    have hw747 := (eselectors_bound hwf w hw).2
    refine ⟨Fin.ofNat 747 w, (mem_sel_decPackage E _).2 ⟨w, hw, rfl⟩, ?_⟩
    apply Fin.ext
    rw [Equiv.coe_toEmbedding, gP_pow_val, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hw747,
      Nat.mod_eq_of_lt (fNat_iter_lt t hw747)]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (mem_sel_decPackage E a).1 ha
    have hw747 := (eselectors_bound hwf w hw).2
    refine ⟨fNat^[t] w, mem_eselectors_selShiftE.2 ⟨w, hw, rfl⟩, ?_⟩
    apply Fin.ext
    rw [Equiv.coe_toEmbedding, gP_pow_val, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hw747,
      Nat.mod_eq_of_lt (fNat_iter_lt t hw747)]

end Php8

end ENS
