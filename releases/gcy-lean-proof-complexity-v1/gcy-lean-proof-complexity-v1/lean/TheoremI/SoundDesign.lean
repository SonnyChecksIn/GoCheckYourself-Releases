import TheoremI.Sound

/-!
# Soundness of the literal design checker

23 October 2026.

`decEllP n pred` is the functional whose support is the set of monomials whose code satisfies `pred`; a positive
verdict of `checkDesign` makes it a design of `(F, E)` (`checkDesign_sound`), hence `1 ∉ C_D(F, E)`.  This is used
for the pyramid survival instances (a design of `d:337` alone and of `d:7 ∪ d:337`, found by Gaussian elimination
in Python, stored as mask trees and re-checked row by row by the Lean kernel).
-/

open Finset
open scoped Pointwise

namespace ENS

/-- The functional with `ℓ(X d) = 1` iff the code of `d` satisfies `pred`. -/
noncomputable def decEllP (n : ℕ) (pred : ℕ → Bool) : Poly (Fin n) →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.linearCombination (ZMod 2) fun d : Mono (Fin n) =>
      if ∃ c, c < 2 ^ n ∧ decMono n c = d ∧ pred c = true then (1 : ZMod 2) else 0).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

theorem decEllP_X (n : ℕ) (pred : ℕ → Bool) (d : Mono (Fin n)) :
    decEllP n pred (X d) = if ∃ c, c < 2 ^ n ∧ decMono n c = d ∧ pred c = true then 1 else 0 := by
  simp [decEllP, coeff_X, Finsupp.linearCombination_single]

theorem decEllP_X_code {n : ℕ} (pred : ℕ → Bool) {t : ℕ} (ht : t < 2 ^ n) :
    decEllP n pred (X (decMono n t)) = boolZ (pred t) := by
  rw [decEllP_X, boolZ]
  congr 1
  apply propext
  constructor
  · rintro ⟨c, hc, hdec, hp⟩
    rw [decMono_eq_of_lt hc ht hdec] at hp
    exact hp
  · intro h
    exact ⟨t, ht, rfl, h⟩

theorem decEllP_one {n : ℕ} (pred : ℕ → Bool) (h : pred 0 = true) : decEllP n pred 1 = 1 := by
  have : (1 : Poly (Fin n)) = X (decMono n 0) := by rw [decMono_zero]; rfl
  rw [this, decEllP_X_code pred (Nat.two_pow_pos n), h]
  rfl

theorem decEllP_X_mul_decPoly {n : ℕ} (pred : ℕ → Bool) {μ : ℕ} (hμ : μ < 2 ^ n) {l : List ℕ}
    (hl : ∀ c ∈ l, c < 2 ^ n) :
    decEllP n pred (X (decMono n μ) * decPoly n l) = boolZ (Enc.xorList (l.map fun c => pred (μ ||| c))) := by
  rw [← decPoly_map_or, boolZ_xorList, decPoly, map_list_sum]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp]
  exact decEllP_X_code pred (Nat.or_lt_two_pow hμ (hl c hc))

/-- **Soundness of the literal design checker.** -/
theorem checkDesign_sound {n nold D : ℕ} [NeZero n] {F : List EGen} {E : EPackage} {pred : ℕ → Bool}
    (h : Enc.checkDesign n nold D F E pred = true) :
    IsDesign (oldSet n nold) (decEllP n pred) D (F.map (decGen n)) (decPackage n E) := by
  simp only [Enc.checkDesign, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hcommon, hone⟩, hbase⟩, hcomp⟩ := h
  obtain ⟨hnn, -, hF, hwf⟩ := wfCommon_sound hcommon
  refine ⟨decEllP_one pred hone, ?_⟩
  intro p hp
  have : Wext (oldSet n nold) D (F.map (decGen n)) (decPackage n E) ≤ LinearMap.ker (decEllP n pred) := by
    rw [Wext, W, Submodule.span_le]
    rintro q ⟨f, hf, m, hm, hd, rfl⟩
    obtain ⟨c, hc, rfl⟩ := exists_code m
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hbits := bits_subset_U hwf hc hm
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      have hcode := hbase g hg
      have hchg : g.charge ≤ D := by have := hd; simp only [decGen] at this; omega
      rw [ite_eq_left hchg, List.all_eq_true] at hcode
      have hmem : c ∈ Enc.submasks (List.range nold ++ Enc.eselectors E) (D - g.charge) := by
        refine mem_submasks _ _ c hc hbits ?_
        rw [← deg_decMono]; simp only [decGen] at hd; omega
      have hrow := hcode c hmem
      rw [decide_eq_true_eq] at hrow
      have hgl : ∀ c ∈ g.poly, c < 2 ^ n :=
        fun c hc => lt_of_lt_of_le ((wfGen_sound (hF g hg)).2 c hc) (two_pow_le_two_pow hnn)
      rw [decGen, decEllP_X_mul_decPoly pred hc hgl, hrow]; rfl
    · rw [decPackage_gens hnn hwf] at hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      have hcode := hcomp g hg
      have hchg : g.charge ≤ D := by have := hd; simp only [decGen] at this; omega
      rw [ite_eq_left hchg, List.all_eq_true] at hcode
      have hmem : c ∈ Enc.submasks (List.range nold ++ Enc.eselectors E) (D - g.charge) := by
        refine mem_submasks _ _ c hc hbits ?_
        rw [← deg_decMono]; simp only [decGen] at hd; omega
      have hrow := hcode c hmem
      rw [decide_eq_true_eq] at hrow
      rw [decGen, decEllP_X_mul_decPoly pred hc (egens_codes_lt hnn hwf g hg), hrow]; rfl
  exact LinearMap.mem_ker.1 (this hp)

/-- A literal design shows the absence of a degree-`D` extended refutation. -/
theorem checkDesign_not_hasExtRefutation {n nold D : ℕ} [NeZero n] {F : List EGen} {E : EPackage}
    {pred : ℕ → Bool} (h : Enc.checkDesign n nold D F E pred = true) :
    ¬ HasExtRefutation (oldSet n nold) D (F.map (decGen n)) (decPackage n E) :=
  not_hasExtRefutation_of_isDesign _ (checkDesign_sound h)

end ENS
