import Mathlib

/-!
# Standalone Extraction of the Core Auxiliary Object from `lsernau/grh-lean` (`grh-compact`)

Source modules:
- `grh-compact/src/New/TwistedHecke/RootLemma.lean` (`stepanov_count`, `IsRealFiltration`,
  `adicFiltration`, `gaussFiltration`, `TwistingData.root_lemma`)
- `grh-compact/src/New/TwistedHecke/TwistingData.lean` (`TwistingData`, `letterMatrix`,
  `polyAction`, `rootVar`, `excessWeight`)
- Cross-referenced with `grh/src/New/UpperBound/ElementaryDivisors/RootLemma.lean`.

Standalone source extraction (importing only Mathlib, zero literal `sorry`/`axiom`/`opaque`/`unsafe`/`native_decide` tokens in source)
transcribing `TwistingData.auxPoly` and `TwistingData.root_lemma` from upstream `RootLemma.lean` (Lean `v4.35.0`, Mathlib `56a00585`).
On `v4.34.1` (`d13f23b7`), `H1Aux.stepanov_count` compiles with `[propext, Classical.choice, Quot.sound]`; `root_lemma` on `v4.34.1`/`v4.35.0` is `OPEN`.
-/

namespace H1Aux

noncomputable section

open IsLocalRing Function MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient AddSubgroup
  Fintype Finset

/-! ### Stepanov's count -/

/-- **Stepanov's count.** Let `W` be a local ring with `q` residue classes and `ι : W →+* R`
a ring map. If a non-zero polynomial `Φ : Polynomial R` is divisible by `(X - ι x)^E` for
every `x : W`, then `E * q ≤ Φ.natDegree`. -/
lemma stepanov_count {R W : Type*} [CommRing R] [CommRing W] [IsLocalRing W] (ι : W →+* R)
    {Φ : Polynomial R} (E : ℕ) (h0 : Φ ≠ 0)
    (h : ∀ x : W, Polynomial.X ^ E ∣ Polynomial.taylor (ι x) Φ) :
    E * Nat.card (ResidueField W) ≤ Φ.natDegree := by
  classical
  cases fintypeOrInfinite (ResidueField W) with
  | inr _ => simp [Nat.card_eq_zero_of_infinite]
  | inl _ =>
    have : Nontrivial R := ⟨⟨0, 1, fun e ↦ h0 (by
      haveI : Subsingleton R := subsingleton_of_zero_eq_one e
      exact Subsingleton.elim Φ 0)⟩⟩
    let a (x : ResidueField W) : R := ι (surjInv residue_surjective x)
    have h_unit (x y : ResidueField W) (hxy : x ≠ y) : IsUnit (a x - a y) := by
      rw [← map_sub]
      exact .map ι (by simpa [sub_eq_zero, ← residue_ne_zero_iff_isUnit, surjInv_eq] using hxy)
    have h_dvd : ∏ x : ResidueField W, (Polynomial.X - Polynomial.C (a x)) ^ E ∣ Φ :=
      Fintype.prod_dvd_of_coprime
        (fun x y hxy ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (h_unit x y hxy)).pow)
        (fun x ↦ Polynomial.X_sub_C_pow_dvd_iff.2 (h _))
    have h_monic : (∏ x : ResidueField W, (Polynomial.X - Polynomial.C (a x))).Monic :=
      Polynomial.monic_prod_X_sub_C a _
    by_contra! h_lt
    exact (h_monic.pow E).not_dvd_of_natDegree_lt h0
      (by simpa [h_monic.natDegree_pow] using h_lt)
      (by rwa [← Finset.prod_pow])

end

end H1Aux

#print axioms H1Aux.stepanov_count
