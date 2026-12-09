import TwoBit.Reduce

/-!
# Two-Bit Theorem (C2), part 2: the objects of PROOF-v2.md Section 1

24 October 2026.

Variables are `V ⊕ S`: `Sum.inl v` is the original variable `x_v` (`V₀`), `Sum.inr s` is the selector
`s ∈ S`. The ring is `P = F2[V₀ ∪ S] = MvPolynomial (V ⊕ S) F2`, and `deg` is the ordinary total degree
(`MvPolynomial.totalDegree`) read in `P`, before any reduction.
-/

open MvPolynomial

namespace TwoBit

variable {V S : Type*}

/-- The polynomial ring `P = F2[V₀ ∪ S]`. -/
abbrev P (V S : Type*) := MvPolynomial (V ⊕ S) F2

/-- The original variables `V₀` among the variables of `P`. -/
def orig (V S : Type*) : Set (V ⊕ S) := Set.range Sum.inl

/-- `F2[V₀]`, the original-variable polynomials, as a subspace of `P`. -/
noncomputable def P0 (V S : Type*) : Submodule F2 (P V S) :=
  Subalgebra.toSubmodule (supported F2 (orig V S))

/-- The Boolean axiom (field equation) `v² - v`. -/
noncomputable def boolAx (v : V ⊕ S) : P V S := X v ^ 2 - X v

/-- A base (PROOF-v2.md §1 "Base"): `F ⊆ F2[V₀]` containing `x² - x` for every original `x`. -/
structure IsBase (F : Set (P V S)) : Prop where
  supp : F ⊆ supported F2 (orig V S)
  bool : ∀ v : V, boolAx (Sum.inl v) ∈ F

/-- Admitted rows `m · f` with `f ∈ G`, `m` a monomial of `P` whose variables lie in `W`, and
`deg(m) + deg(f) ≤ D` (ordinary degree in `P`). -/
def rows (G : Set (P V S)) (W : Set (V ⊕ S)) (D : ℕ) : Set (P V S) :=
  {p | ∃ (a : (V ⊕ S) →₀ ℕ) (f : P V S), f ∈ G ∧ ↑a.support ⊆ W ∧
    (monomial a (1 : F2)).totalDegree + f.totalDegree ≤ D ∧ p = monomial a 1 * f}

/-- The same rows with multilinear multipliers only (what the programs use). -/
def rowsML (G : Set (P V S)) (W : Set (V ⊕ S)) (D : ℕ) : Set (P V S) :=
  {p | ∃ (a : (V ⊕ S) →₀ ℕ) (f : P V S), f ∈ G ∧ ↑a.support ⊆ W ∧ (∀ v, a v ≤ 1) ∧
    (monomial a (1 : F2)).totalDegree + f.totalDegree ≤ D ∧ p = monomial a 1 * f}

/-- The generators of the extended system: base, extension polynomials, selector field equations. -/
def gens (F Ext : Set (P V S)) : Set (P V S) :=
  F ∪ Ext ∪ Set.range (fun s : S => boolAx (Sum.inr s))

/-- `R_D^poly(F)`: span of base rows (multipliers are monomials of `F2[V₀]`). -/
noncomputable def Rpoly (F : Set (P V S)) (D : ℕ) : Submodule F2 (P V S) :=
  Submodule.span F2 (rows F (orig V S) D)

/-- `C_D^poly(F,E)` for an arbitrary set `Ext` of extension polynomials: all admitted rows
(multipliers any monomial of `P`), intersected with `F2[V₀]`. -/
noncomputable def CpolyG (F Ext : Set (P V S)) (D : ℕ) : Submodule F2 (P V S) :=
  Submodule.span F2 (rows (gens F Ext) Set.univ D) ⊓ P0 V S

/-- `R_D(F)`, reduced form: multilinear reductions of base-row combinations. -/
noncomputable def Rred (F : Set (P V S)) (D : ℕ) : Submodule F2 (P V S) :=
  (Rpoly F D).map rho

/-- `C_D(F,E)`, reduced form: `{ρ(Σ λ m f) : admitted λ} ∩ F2[V₀]` (the selector columns cancel). -/
noncomputable def CredG (F Ext : Set (P V S)) (D : ℕ) : Submodule F2 (P V S) :=
  (Submodule.span F2 (rows (gens F Ext) Set.univ D)).map rho ⊓ P0 V S

/-- `R_D(F)` exactly as the programs compute it (multilinear multipliers). -/
noncomputable def RredML (F : Set (P V S)) (D : ℕ) : Submodule F2 (P V S) :=
  (Submodule.span F2 (rowsML F (orig V S) D)).map rho

/-- `C_D(F,E)` exactly as the programs compute it (multilinear multipliers). -/
noncomputable def CredGML (F Ext : Set (P V S)) (D : ℕ) : Submodule F2 (P V S) :=
  (Submodule.span F2 (rowsML (gens F Ext) Set.univ D)).map rho ⊓ P0 V S

/-! ### Packages (Krajíček 2023, Definition 2.1; accuracy per block) -/

/-- The companion `E_i = g_i · ∏_{u<h} (1 + Σ_j r_{u,j} g_j)` (over `F2`, `1 - Σ = 1 + Σ`). -/
noncomputable def companionRaw {m h : ℕ} (arg : Fin m → P V S) (sel : Fin h → Fin m → S)
    (i : Fin m) : P V S :=
  arg i * ∏ u : Fin h, (1 + ∑ j : Fin m, X (Sum.inr (sel u j)) * arg j)

/-- A block: arguments `g_1..g_m`, accuracy `h ≥ 1`, selectors `r_{u,j}`. -/
structure Block (V S : Type*) where
  m : ℕ
  h : ℕ
  h_pos : 1 ≤ h
  arg : Fin m → P V S
  sel : Fin h → Fin m → S

/-- The `m` companions of a block. -/
noncomputable def Block.comp (B : Block V S) (i : Fin B.m) : P V S := companionRaw B.arg B.sel i

/-- A package: finitely many blocks, each with a level. -/
structure Package (V S : Type*) where
  n : ℕ
  blk : Fin n → Block V S
  lvl : Fin n → ℕ

namespace Package

variable (E : Package V S)

/-- Index of a selector occurrence: block `b`, row `u`, column `j`. -/
def SelIdx := Σ b : Fin E.n, Fin (E.blk b).h × Fin (E.blk b).m

/-- The selector variable `r_{u,j}` of block `b`. -/
def selOf (q : E.SelIdx) : S := (E.blk q.1).sel q.2.1 q.2.2

/-- Fresh selectors: all `r_{u,j}` of all blocks are distinct variables (they are never original
variables because they live in `S`). -/
def Fresh : Prop := Function.Injective E.selOf

/-- The variables available to block `b`: originals and selectors of blocks of lower level. -/
def lowerVars (b : Fin E.n) : Set (V ⊕ S) :=
  orig V S ∪ {v | ∃ q : E.SelIdx, E.lvl q.1 < E.lvl b ∧ v = Sum.inr (E.selOf q)}

/-- Leveled: the arguments of a level-`t` block use originals and selectors of levels `< t`. -/
def Leveled : Prop := ∀ b j, (E.blk b).arg j ∈ supported F2 (E.lowerVars b)

/-- `Comp(E)`: every companion of every block (complete package). -/
def comps : Set (P V S) := {f | ∃ b i, f = (E.blk b).comp i}

/-- Two-variable package: each block's arguments lie in `F2[w_a, w_b]` for at most two variables. -/
def TwoVar : Prop :=
  ∀ b, ∃ W : Finset (V ⊕ S), W.card ≤ 2 ∧ ∀ j, (E.blk b).arg j ∈ supported F2 (↑W : Set (V ⊕ S))

end Package

/-- `C_D^poly(F,E)` for a package. -/
noncomputable abbrev Cpoly (F : Set (P V S)) (E : Package V S) (D : ℕ) := CpolyG F E.comps D

/-- `C_D(F,E)` (reduced form) for a package. -/
noncomputable abbrev Cred (F : Set (P V S)) (E : Package V S) (D : ℕ) := CredG F E.comps D

/-- `C_D(F,E)` as the programs compute it, for a package. -/
noncomputable abbrev CredML (F : Set (P V S)) (E : Package V S) (D : ℕ) := CredGML F E.comps D

/-! ### Affine completions -/

/-- The substitution `σ̃ : P → P`, fixing originals and sending selector `s` to `τ s`. -/
noncomputable def subst (τ : S → P V S) : P V S →ₐ[F2] P V S :=
  bind₁ (Sum.elim (fun v => X (Sum.inl v)) τ)

/-- An affine polynomial in the original variables (degree `≤ 1`). -/
def IsAffine (q : P V S) : Prop := q ∈ supported F2 (orig V S) ∧ q.totalDegree ≤ 1

/-- The point of `{0,1}^{V₀}` given by `x`, extended by `0` on the selectors. -/
def pt (x : V → F2) : V ⊕ S → F2 := Sum.elim x (fun _ => 0)

/-- Affine completion of a set of extension polynomials: every selector gets an affine value, and
every extension polynomial, after substitution, vanishes at every point of `{0,1}^{V₀}`. -/
def AffineCompletionG (Ext : Set (P V S)) (τ : S → P V S) : Prop :=
  (∀ s, IsAffine (τ s)) ∧ ∀ f ∈ Ext, ∀ x : V → F2, eval (pt x) (subst τ f) = 0

/-- Affine completion of a package (PROOF-v2.md §1). -/
abbrev AffineCompletion (E : Package V S) (τ : S → P V S) : Prop := AffineCompletionG E.comps τ

end TwoBit
