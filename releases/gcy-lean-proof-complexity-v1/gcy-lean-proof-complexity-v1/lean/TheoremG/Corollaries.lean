import TheoremI.TheoremI
import TheoremG.Restriction

/-!
# Corollary G4 (Column Theorem + completions) and the PHP_8 gateway form of Lemma G5

24 October 2026. Source: THEOREM-G.md, Corollary G4 (Section 3) and "Use" (Section 4).

* `completionColumn` (**Corollary G4**) : a package `E_c` with an `e`-completion, together with any union of packages
  that pass the Column Theorem's per-step test for one base design `ℓ₀` at budget `D* = D + (e - 1)(D - c)`,
  admits no extended refutation of degree `D`.  This composes Lemma G3 (`mixedSubstitution`, this development) with
  the Column Theorem as Lean-verified in lean-theorem-i-002 (`theoremI_not_hasExtRefutation`, unchanged source).
* `gateway` : if no admissible package refutes `¬PHP_m` at degree `D`, none refutes `¬PHP_n` at degree `D` for
  any `n ≥ m` (Lemma G5 for the class of all admissible packages; with `m = 8`, `D = 5` this is the PHP_8 gateway).
-/

namespace ENS

variable {α : Type*} [DecidableEq α]

/-- **Corollary G4.** -/
theorem completionColumn {old : Finset α} {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} {D e c : ℕ} {F : List (Gen α)}
    {Ec : Package α} {σ : α → Poly α} (L : List (Package α × (Finset α → Poly α)))
    (hℓ : IsBaseDesign old ℓ₀ (D + (e - 1) * (D - c)) F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hcF : ∀ f ∈ F, f.poly ≠ 0 → c ≤ f.charge) (hσ : IsCompletion old e Ec σ) (hdo : Disjoint old Ec.sel)
    (hgens : ∀ x ∈ L, x.1.GensIn old) (hold : ∀ x ∈ L, Disjoint old x.1.sel)
    (hpair : (L.map fun x => x.1.sel).Pairwise Disjoint)
    (hcE : ∀ x ∈ L, ∀ g ∈ x.1.gens, g.poly ≠ 0 → c ≤ g.charge)
    (hdc : ∀ x ∈ L, Disjoint Ec.sel x.1.sel)
    (heach : ∀ x ∈ L, IsPseudoCompletion old ℓ₀ (D + (e - 1) * (D - c)) F x.1 x.2) :
    ¬ HasExtRefutation old D F (Ec.union (Package.unionList (L.map Prod.fst))) := by
  intro h
  have hEp : (Package.unionList (L.map Prod.fst)).GensIn old :=
    Package.gensIn_unionList old fun E hE => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hE
      exact hgens x hx
  have hcEp : ∀ g ∈ (Package.unionList (L.map Prod.fst)).gens, g.poly ≠ 0 → c ≤ g.charge := by
    intro g hg h0
    obtain ⟨E, hE, hgE⟩ := (Package.mem_gens_unionList _ g).1 hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hE
    exact hcE x hx g hgE h0
  have hdp : Disjoint Ec.sel (Package.unionList (L.map Prod.fst)).sel :=
    Package.disjoint_sel_unionList fun E hE => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hE
      exact hdc x hx
  have h' := mixedSubstitution hF hEp hcF hcEp hdo hdp hσ h
  exact (theoremI_not_hasExtRefutation old hℓ hF L hgens hold hpair heach).2 h'

/-- **The gateway form of Lemma G5** (all admissible packages). -/
theorem gateway {var : ℕ × ℕ → α} (hvar : Function.Injective var) {m n D : ℕ} (hmn : m ≤ n)
    (hno : ¬ ∃ E, Admissible (phpOldN var m) E ∧ HasExtRefutation (phpOldN var m) D (phpN var m) E) :
    ¬ ∃ E, Admissible (phpOldN var n) E ∧ HasExtRefutation (phpOldN var n) D (phpN var n) E := by
  rintro ⟨E, hE, hr⟩
  obtain ⟨E', -, hE', hr'⟩ := restrictionMonotonicity_le hvar (fun _ _ => True) (fun _ _ _ _ => trivial) hmn D
    ⟨E, trivial, hE, hr⟩
  exact hno ⟨E', hE', hr'⟩

end ENS
