import TheoremI.TheoremI
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The per-step condition as a linear system and as a rank equality

23 October 2026. Source: `induction-candidate-001/THEOREM.md`, Section 2 ("The system",
"Definition (per-step condition, rank form)").

The unknowns are the coefficients of `φ_s` on old monomials `μ` with `deg μ ≤ |s|`, for nonempty selector monomials
`s ⊆ S` (`ENS.Unk`).  The equations are indexed by the admitted rows (`ENS.RowIdx`).  For a row `ρ`,

  `ℓ_φ(ρ) = ℓ₀([1]ρ) + Σ_{(s,μ)} φ_s(μ) · ℓ₀(μ · [s]ρ)`,

so `ℓ_φ` kills every row iff `M x = b` with `M_{ρ,(s,μ)} = ℓ₀(Ψ_{δ_{s,μ}} ρ)` and `b_ρ = ℓ₀([1]ρ)` (`ENS.sysM`,
`ENS.sysb`).

* `ENS.passes_iff_solvable`             : `E` passes for `ℓ₀` ⇔ `∃ x, M x = b` (all admitted rows).
* `ENS.passes_iff_solvable_companions`  : with `ℓ₀` a base design, the companion rows suffice (Lemma I.1).
* `ENS.solvable_iff_rank_eq`            : `∃ x, M x = b` ⇔ `rank M = rank [M | b]` (any field).
* `ENS.passes_iff_rank_eq`, `ENS.passes_iff_rank_eq_companions` : the rank form of the per-step condition.
-/

open Finset Matrix
open scoped Pointwise

noncomputable section

namespace ENS

/-! ## The rank form -/

section rank

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- The augmented matrix `[M | b]`. -/
def augment (M : Matrix m n K) (b : m → K) : Matrix m (n ⊕ Unit) K :=
  Matrix.of fun i => Sum.elim (M i) fun _ => b i

omit [Fintype m] in
theorem mulVec_eq_sum_col (M : Matrix m n K) (x : n → K) : M *ᵥ x = ∑ j, x j • M.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]

omit [Fintype m] in
theorem solvable_iff_mem_span (M : Matrix m n K) (b : m → K) :
    (∃ x, M *ᵥ x = b) ↔ b ∈ Submodule.span K (Set.range M.col) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp_rw [mulVec_eq_sum_col]

omit [Field K] [Fintype m] [Fintype n] in
theorem range_col_augment (M : Matrix m n K) (b : m → K) :
    Set.range (augment M b).col = Set.range M.col ∪ {b} := by
  have : (augment M b).col = Sum.elim M.col (fun _ : Unit => b) := by
    funext j i; cases j <;> rfl
  rw [this, Set.Sum.elim_range, Set.range_const]

/-- **Rouché–Capelli over a field.** `M x = b` is solvable iff `rank M = rank [M | b]`. -/
theorem solvable_iff_rank_eq (M : Matrix m n K) (b : m → K) :
    (∃ x, M *ᵥ x = b) ↔ M.rank = (augment M b).rank := by
  rw [solvable_iff_mem_span, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    range_col_augment, Submodule.span_union]
  have : FiniteDimensional K (Submodule.span K (Set.range M.col)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K (Submodule.span K ({b} : Set (m → K))) :=
    FiniteDimensional.span_of_finite K (Set.finite_singleton _)
  constructor
  · intro hb
    rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem b _).2 hb)]
  · intro h
    have := Submodule.eq_of_le_of_finrank_eq le_sup_left h
    rw [this]
    exact (le_sup_right : Submodule.span K ({b} : Set (m → K)) ≤ _) (Submodule.mem_span_singleton_self b)

end rank

variable {α : Type*} [DecidableEq α] (old : Finset α)

/-! ## `Ψ` is linear in the family `φ` -/

theorem Psi_add (φ ψ : Finset α → Poly α) : Psi old (φ + ψ) = Psi old φ + Psi old ψ := by
  apply Poly.linearMap_ext
  intro m
  simp [Psi_X, add_mul]

theorem Psi_smul (c : ZMod 2) (φ : Finset α → Poly α) : Psi old (c • φ) = c • Psi old φ := by
  apply Poly.linearMap_ext
  intro m
  simp [Psi_X]

theorem Psi_sum {ι : Type*} (s : Finset ι) (φ : ι → Finset α → Poly α) :
    Psi old (∑ i ∈ s, φ i) = ∑ i ∈ s, Psi old (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Poly.linearMap_ext; intro m; simp [Psi_X]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Psi_add, ih]

/-- `Ψ_φ p` depends only on the values `φ_s`, `s ⊆ S`, when `p` is a polynomial over `old ∪ S`. -/
theorem Psi_congr_on {φ φ' : Finset α → Poly α} {S : Finset α} (h : ∀ s ⊆ S, φ s = φ' s) {p : Poly α}
    (hp : p.VarsIn (old ∪ S)) : Psi old φ p = Psi old φ' p := by
  refine Poly.linearMap_ext_varsIn (f := Psi old φ) (g := Psi old φ') ?_ hp
  intro m hm
  rw [Psi_X, Psi_X, h (m.s \ old) (sdiff_le_iff.2 hm)]

/-! ## The linear system -/

section system
variable [Fintype α]

/-- The unknowns: pairs `(s, μ)` with `s ⊆ S` a nonempty selector monomial and `μ ⊆ old` an old monomial of
degree `≤ |s|` (the coefficient of `φ_s` on `μ`). -/
abbrev Unk (old S : Finset α) :=
  {x : Finset α × Finset α // x.1 ⊆ S ∧ x.1.Nonempty ∧ x.2 ⊆ old ∧ x.2.card ≤ x.1.card}

/-- The equations: admitted rows `(m, i)` (multiplier `m ⊆ U`, generator index `i`, `deg m + charge ≤ D`). -/
abbrev RowIdx (D : ℕ) (G : List (Gen α)) (U : Finset α) :=
  {x : Finset α × Fin G.length // x.1 ⊆ U ∧ x.1.card + (G.get x.2).charge ≤ D}

/-- The row polynomial `X m · f_i`. -/
def rowPoly {D : ℕ} {G : List (Gen α)} {U : Finset α} (r : RowIdx D G U) : Poly α :=
  X ⟨r.1.1⟩ * (G.get r.1.2).poly

omit [Fintype α] in
theorem rowPoly_mem_W {D : ℕ} {G : List (Gen α)} {U : Finset α} (r : RowIdx D G U) :
    rowPoly r ∈ W D G U :=
  row_mem_W (List.get_mem G r.1.2) r.2.1 (by simpa [Mono.deg] using r.2.2)

omit [Fintype α] in
theorem rowPoly_varsIn {D : ℕ} {G : List (Gen α)} {U S : Finset α} (hG : ∀ f ∈ G, f.poly.VarsIn (old ∪ S))
    (hU : U ⊆ old ∪ S) (r : RowIdx D G U) : (rowPoly r).VarsIn (old ∪ S) :=
  (Poly.varsIn_X (r.2.1.trans hU)).mul (hG _ (List.get_mem G r.1.2))

/-- The unit family `δ_{s,μ}`: `X μ` at `s`, `0` elsewhere. -/
def delta {S : Finset α} (c : Unk old S) : Finset α → Poly α :=
  fun s => if s = c.1.1 then X ⟨c.1.2⟩ else 0

/-- The constant family: `1` at `s = 1`, `0` elsewhere. -/
def deltaOne : Finset α → Poly α := fun s => if s = ∅ then 1 else 0

/-- `M_{ρ,(s,μ)} = ℓ₀(Ψ_{δ_{s,μ}} ρ) = ℓ₀(μ · [s]ρ)`. -/
def sysM (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (G : List (Gen α)) (U S : Finset α) :
    Matrix (RowIdx D G U) (Unk old S) (ZMod 2) :=
  Matrix.of fun r c => ℓ₀ (Psi old (delta old c) (rowPoly r))

/-- `b_ρ = ℓ₀(Ψ_{δ_1} ρ) = ℓ₀([1]ρ)`. -/
def sysb (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (D : ℕ) (G : List (Gen α)) (U : Finset α) :
    RowIdx D G U → ZMod 2 :=
  fun r => ℓ₀ (Psi old deltaOne (rowPoly r))

/-- The family `φ` determined by a vector of unknowns `x`: `φ_1 = 1`, `φ_s = Σ_μ x_{s,μ} X μ`. -/
def phiOf {S : Finset α} (x : Unk old S → ZMod 2) : Finset α → Poly α :=
  deltaOne + ∑ c, x c • delta old c

/-- The vector of unknowns of a family `φ`: `x_{s,μ} = φ_s(μ)`. -/
def xOf (S : Finset α) (φ : Finset α → Poly α) : Unk old S → ZMod 2 :=
  fun c => (φ c.1.1).coeff ⟨c.1.2⟩

omit [Fintype α] in
theorem delta_empty {S : Finset α} (c : Unk old S) : delta old c ∅ = 0 := by
  unfold delta
  rw [ite_eq_right]
  intro h
  exact c.2.2.1.ne_empty h.symm

theorem phiOf_empty {S : Finset α} (x : Unk old S → ZMod 2) : phiOf old x ∅ = 1 := by
  simp [phiOf, deltaOne, delta_empty]

theorem phiOf_varsIn {S : Finset α} (x : Unk old S → ZMod 2) (s : Finset α) : (phiOf old x s).VarsIn old := by
  simp only [phiOf, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  refine Poly.VarsIn.add ?_ (Poly.VarsIn.sum _ _ fun c _ => Poly.VarsIn.smul ?_ _)
  · unfold deltaOne; split_ifs
    · exact Poly.varsIn_one
    · exact Poly.varsIn_zero
  · unfold delta; split_ifs
    · exact Poly.varsIn_X c.2.2.2.1
    · exact Poly.varsIn_zero

theorem phiOf_degLE {S : Finset α} (x : Unk old S → ZMod 2) (s : Finset α) : (phiOf old x s).DegLE s.card := by
  simp only [phiOf, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  refine Poly.DegLE.add ?_ (Poly.DegLE.sum _ _ fun c _ => Poly.DegLE.smul ?_ _)
  · unfold deltaOne; split_ifs
    · exact Poly.degLE_one
    · exact Poly.degLE_zero
  · unfold delta; split_ifs with h
    · exact Poly.degLE_X (by simp only [Mono.deg]; rw [h]; exact c.2.2.2.2)
    · exact Poly.degLE_zero

/-- `ℓ_{φ_x}(p) = ℓ₀([1]p) + Σ_c x_c · ℓ₀(Ψ_{δ_c} p)`. -/
theorem ell_Psi_phiOf {S : Finset α} (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) (x : Unk old S → ZMod 2) (p : Poly α) :
    ℓ₀ (Psi old (phiOf old x) p) = ℓ₀ (Psi old deltaOne p) + ∑ c, x c * ℓ₀ (Psi old (delta old c) p) := by
  simp only [phiOf, Psi_add, Psi_sum, Psi_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_add, map_sum, map_smul, smul_eq_mul]

/-- A family with `φ_1 = 1`, `φ_s ∈ A`, `deg φ_s ≤ |s|` agrees on `s ⊆ S` with the family of its unknowns. -/
theorem phiOf_xOf_eq {S : Finset α} {φ : Finset α → Poly α} (h1 : φ ∅ = 1) (hv : ∀ s, (φ s).VarsIn old)
    (hd : ∀ s, (φ s).DegLE s.card) {s : Finset α} (hs : s ⊆ S) : phiOf old (xOf old S φ) s = φ s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [phiOf_empty, h1]
  · -- `phiOf x s = Σ_{c : c.s = s} φ_s(c.μ) • X c.μ = Σ_{μ ⊆ old, |μ| ≤ |s|} φ_s(μ) • X μ = φ s`
    have hδ1 : deltaOne s = 0 := by simp [deltaOne, hne.ne_empty]
    simp only [phiOf, Pi.add_apply, hδ1, zero_add, Finset.sum_apply, Pi.smul_apply, delta]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Unk old S => c.1.1 = s)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun c : Unk old S => ¬ c.1.1 = s)
      (fun c hc => by rw [ite_eq_right (fun h => (Finset.mem_filter.1 hc).2 h.symm)]; simp)]
    rw [add_zero]
    set T : Finset (Finset α) := Finset.univ.filter fun μ => μ ⊆ old ∧ μ.card ≤ s.card with hT
    have himage : (Finset.univ.filter fun c : Unk old S => c.1.1 = s).image (fun c => c.1.2) = T := by
      ext μ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hT]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c.2.2.2.1, hc ▸ c.2.2.2.2⟩
      · rintro ⟨hμ, hcard⟩
        exact ⟨⟨(s, μ), hs, hne, hμ, hcard⟩, rfl, rfl⟩
    have hinj : ∀ c ∈ (Finset.univ.filter fun c : Unk old S => c.1.1 = s),
        ∀ c' ∈ (Finset.univ.filter fun c : Unk old S => c.1.1 = s), c.1.2 = c'.1.2 → c = c' := by
      intro c hc c' hc' h
      apply Subtype.ext
      apply Prod.ext
      · rw [(Finset.mem_filter.1 hc).2, (Finset.mem_filter.1 hc').2]
      · exact h
    have hsum : ∑ c ∈ Finset.univ.filter (fun c : Unk old S => c.1.1 = s),
        xOf old S φ c • (if s = c.1.1 then X ⟨c.1.2⟩ else 0) =
        ∑ μ ∈ T, (φ s).coeff ⟨μ⟩ • X ⟨μ⟩ := by
      rw [← himage, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := (Finset.mem_filter.1 hc).2
      rw [ite_eq_left hc'.symm, xOf, hc']
    rw [hsum]
    have hT' : ∑ μ ∈ T, (φ s).coeff ⟨μ⟩ • X ⟨μ⟩ =
        ∑ m ∈ T.image (fun μ => (⟨μ⟩ : Mono α)), (φ s).coeff m • X m := by
      rw [Finset.sum_image (fun a _ b _ h => Mono.mk.inj h)]
    rw [hT']
    conv_rhs => rw [eq_sum_X (φ s)]
    symm
    apply Finset.sum_subset
    · intro m hm
      rw [Finset.mem_image]
      refine ⟨m.s, ?_, rfl⟩
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv s m hm, hd s m hm⟩
    · intro m _ hm
      simp only [Finsupp.mem_support_iff, not_not] at hm
      rw [hm, zero_smul]

/-- **The system.** For every admissible family `φ` and every admitted row `ρ`:
`ℓ_φ(ρ) = b_ρ + (M x_φ)_ρ`. -/
theorem ell_Psi_row_eq {D : ℕ} {G : List (Gen α)} {U S : Finset α} (hG : ∀ f ∈ G, f.poly.VarsIn (old ∪ S))
    (hU : U ⊆ old ∪ S) (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) {φ : Finset α → Poly α} (h1 : φ ∅ = 1)
    (hv : ∀ s, (φ s).VarsIn old) (hd : ∀ s, (φ s).DegLE s.card) (r : RowIdx D G U) :
    ℓ₀ (Psi old φ (rowPoly r)) = sysb old ℓ₀ D G U r + (sysM old ℓ₀ D G U S *ᵥ xOf old S φ) r := by
  rw [Psi_congr_on old (φ' := phiOf old (xOf old S φ))
    (fun s hs => (phiOf_xOf_eq old h1 hv hd hs).symm) (rowPoly_varsIn old hG hU r)]
  rw [ell_Psi_phiOf]
  simp only [sysb, sysM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem ell_Psi_phiOf_row_eq {D : ℕ} {G : List (Gen α)} {U S : Finset α} (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2)
    (x : Unk old S → ZMod 2) (r : RowIdx D G U) :
    ℓ₀ (Psi old (phiOf old x) (rowPoly r)) = sysb old ℓ₀ D G U r + (sysM old ℓ₀ D G U S *ᵥ x) r := by
  rw [ell_Psi_phiOf]
  simp only [sysb, sysM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

omit [Fintype α] in
/-- Every admitted row is some `rowPoly r`. -/
theorem exists_rowIdx {D : ℕ} {G : List (Gen α)} {U : Finset α} {f : Gen α} (hf : f ∈ G) {m : Mono α}
    (hm : m.s ⊆ U) (hd : m.deg + f.charge ≤ D) : ∃ r : RowIdx D G U, rowPoly r = X m * f.poly := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hf
  refine ⟨⟨(m.s, i), hm, ?_⟩, ?_⟩
  · rw [hi]; exact hd
  · simp only [rowPoly, Mono.eta, hi]

/-- **The per-step condition as a linear system (all admitted rows).** `E` passes for `ℓ₀` iff `M x = b` has a
solution, where the rows are all admitted rows of `(F, E)` at budget `D`. -/
theorem passes_iff_solvable {D : ℕ} {F : List (Gen α)} {E : Package α} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hE : E.GensIn old) (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) :
    Passes old ℓ₀ D F E ↔
      ∃ x, sysM old ℓ₀ D (F ++ E.gens) (old ∪ E.sel) E.sel *ᵥ x = sysb old ℓ₀ D (F ++ E.gens) (old ∪ E.sel) := by
  have hG : ∀ f ∈ F ++ E.gens, f.poly.VarsIn (old ∪ E.sel) := by
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact (hF f hf).mono Finset.subset_union_left
    · exact hE f hf
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨xOf old E.sel φ, funext fun r => ?_⟩
    have h0 := hφ.kills (rowPoly r) (rowPoly_mem_W r)
    rw [ell_Psi_row_eq old hG (subset_refl _) ℓ₀ hφ.one hφ.vars hφ.deg r] at h0
    have := eq_neg_of_add_eq_zero_right h0
    rw [this, ZMod.neg_eq_self_mod_two]
  · rintro ⟨x, hx⟩
    refine ⟨phiOf old x, phiOf_empty old x, phiOf_varsIn old x, phiOf_degLE old x, ?_⟩
    intro p hp
    have : Wext old D F E ≤ LinearMap.ker (ℓ₀.comp (Psi old (phiOf old x))) := by
      rw [Wext, W, Submodule.span_le]
      rintro q ⟨f, hf, m, hm, hd, rfl⟩
      obtain ⟨r, hr⟩ := exists_rowIdx hf hm hd
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, ← hr, ell_Psi_phiOf_row_eq, hx]
      exact zmod_two_add_self _
    exact LinearMap.mem_ker.1 (this hp)

/-- **The per-step condition as a linear system (companion rows only; Lemma I.1).** With `ℓ₀` a base design,
`E` passes for `ℓ₀` iff the system restricted to the admitted companion rows is solvable: this is the system
`M φ = b` of THEOREM.md Section 2. -/
theorem passes_iff_solvable_companions {D : ℕ} {F : List (Gen α)} {E : Package α}
    {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hE : E.GensIn old) :
    Passes old ℓ₀ D F E ↔
      ∃ x, sysM old ℓ₀ D E.gens (old ∪ E.sel) E.sel *ᵥ x = sysb old ℓ₀ D E.gens (old ∪ E.sel) := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨xOf old E.sel φ, funext fun r => ?_⟩
    have h0 := hφ.kills (rowPoly r)
      (W_mono_G D (fun g hg => List.mem_append_right _ hg) _ (rowPoly_mem_W r))
    rw [ell_Psi_row_eq old hE (subset_refl _) ℓ₀ hφ.one hφ.vars hφ.deg r] at h0
    have := eq_neg_of_add_eq_zero_right h0
    rw [this, ZMod.neg_eq_self_mod_two]
  · rintro ⟨x, hx⟩
    refine ⟨phiOf old x, isPseudoCompletion_of_companions old hℓ hF (phiOf_empty old x) (phiOf_varsIn old x)
      (phiOf_degLE old x) ?_⟩
    intro g hg m hm hd
    obtain ⟨r, hr⟩ := exists_rowIdx hg hm hd
    rw [← hr, ell_Psi_phiOf_row_eq, hx]
    exact zmod_two_add_self _

/-- **The per-step condition, rank form (all admitted rows).** -/
theorem passes_iff_rank_eq {D : ℕ} {F : List (Gen α)} {E : Package α} (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hE : E.GensIn old) (ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2) :
    Passes old ℓ₀ D F E ↔
      (sysM old ℓ₀ D (F ++ E.gens) (old ∪ E.sel) E.sel).rank =
        (augment (sysM old ℓ₀ D (F ++ E.gens) (old ∪ E.sel) E.sel)
          (sysb old ℓ₀ D (F ++ E.gens) (old ∪ E.sel))).rank := by
  rw [passes_iff_solvable old hF hE ℓ₀, solvable_iff_rank_eq]

/-- **The per-step condition, rank form (companion rows; the solver's system).**
`E` passes the step for `ℓ₀` iff `rank M = rank [M | b]`. -/
theorem passes_iff_rank_eq_companions {D : ℕ} {F : List (Gen α)} {E : Package α}
    {ℓ₀ : Poly α →ₗ[ZMod 2] ZMod 2} (hℓ : IsBaseDesign old ℓ₀ D F) (hF : ∀ f ∈ F, f.poly.VarsIn old)
    (hE : E.GensIn old) :
    Passes old ℓ₀ D F E ↔
      (sysM old ℓ₀ D E.gens (old ∪ E.sel) E.sel).rank =
        (augment (sysM old ℓ₀ D E.gens (old ∪ E.sel) E.sel) (sysb old ℓ₀ D E.gens (old ∪ E.sel))).rank := by
  rw [passes_iff_solvable_companions old hℓ hF hE, solvable_iff_rank_eq]

end system

end ENS

end
