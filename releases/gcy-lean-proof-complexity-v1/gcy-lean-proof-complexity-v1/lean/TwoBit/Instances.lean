import TwoBit.TwoVar

/-!
# Two-Bit Theorem (C2), part 5: instances

24 October 2026.

* `Php2`: positive instance. Functional pigeonhole `¬PHP_2` (3 pigeons, 2 holes) with a concrete
  two-variable package (arguments `x₀₀ + x₀₁, x₀₀, x₀₁`, accuracy 1): every hypothesis of `theoremC2`
  is discharged, a companion row is admitted at `D = 3` (the theorem is not vacuous there), and no
  two-variable package refutes `¬PHP_2` at degree 1.
* `Three`: boundary instance (sharpness, review fix 1). One block over three variables
  (`x₀, x₁, x₂`, accuracy 1), base `1 + x₀x₁x₃` with the Boolean axioms, `D = 5`:
  `C_5(F,E) ≠ R_5(F)` (the space equality fails), but `1 ∉ C_D` and `1 ∉ R_D` for every `D`
  (no degree lowering here). Consequently the package is not two-variable and has no affine completion.
* `threeVar_no_affine_fun`: the arguments `(x, y, z)` have no affine completion (PROOF-v2.md Lemma 3
  remark (ii)).
* `H0`: accuracy `h = 0` is excluded for a reason: with `h = 0` the "companion" of the argument `1` is
  `1`, and `C_D ≠ R_D` at every `D`.
-/

open MvPolynomial

namespace TwoBit

/-! ### Helpers -/

section Helpers

variable {V S : Type*}

lemma td_X (v : V ⊕ S) : (X v : P V S).totalDegree ≤ 1 := by rw [totalDegree_X]

lemma td_mul {p q : P V S} {a b : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p * q).totalDegree ≤ a + b := (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

lemma td_add {p q : P V S} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)

/-- Degree of a companion: `deg E_i ≤ d + h (d + 1)` when every argument has degree `≤ d`. -/
lemma td_comp (B : Block V S) {d : ℕ} (hd : ∀ j, (B.arg j).totalDegree ≤ d) (i : Fin B.m) :
    (B.comp i).totalDegree ≤ d + B.h * (d + 1) := by
  refine td_mul (hd i) ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [show B.h * (d + 1) = ∑ _u : Fin B.h, (d + 1) by simp]
  refine Finset.sum_le_sum fun u _ => td_add (by simp) ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  rw [add_comm d 1]
  exact td_mul (td_X _) (hd j)

lemma td_X_mul_X {a b : V ⊕ S} (hab : a ≠ b) : (X a * X b : P V S).totalDegree = 2 := by
  rw [X, X, monomial_mul_monomial, one_mul, totalDegree_monomial _ one_ne_zero]
  change Finsupp.degree _ = 2
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

lemma mem_span_rows_of_mul {G : Set (P V S)} {D : ℕ} {q f : P V S} (hf : f ∈ G)
    (hD : q.totalDegree + f.totalDegree ≤ D) : q * f ∈ Submodule.span F2 (rows G Set.univ D) := by
  rw [q.as_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun d hd => ?_
  have : monomial d (q.coeff d) * f = q.coeff d • (monomial d (1 : F2) * f) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, f, hf, Set.subset_univ _, ?_, rfl⟩)
  rw [totalDegree_monomial_one]
  exact le_trans (Nat.add_le_add_right (le_totalDegree hd) _) hD

lemma vanish_span {G : Set (P V S)} (y : V ⊕ S → F2) (hG : ∀ p ∈ G, eval y p = 0) {p : P V S}
    (hp : p ∈ Submodule.span F2 G) : eval y p = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => simp
  | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
  | smul a x _ hx => rw [smul_eq_C_mul, map_mul, hx, mul_zero]

lemma vanish_rows {G : Set (P V S)} {W : Set (V ⊕ S)} {D : ℕ} (y : V ⊕ S → F2)
    (hG : ∀ f ∈ G, eval y f = 0) : ∀ p ∈ rows G W D, eval y p = 0 := by
  rintro p ⟨a, f, hf, -, -, rfl⟩
  rw [map_mul, hG f hf, mul_zero]

lemma vanish_map_rho {M : Submodule F2 (P V S)} (y : V ⊕ S → F2) (h : ∀ p ∈ M, eval y p = 0) :
    ∀ p ∈ M.map rho, eval y p = 0 := by
  rintro _ ⟨p, hp, rfl⟩
  rw [eval_rho]; exact h p hp

lemma rho_eq_of_eval [Finite V] [Finite S] {p q : P V S} (h : ∀ x, eval x p = eval x q) :
    rho p = rho q := by
  have : rho (p - q) = 0 := rho_eq_zero_of_vanish fun x => by rw [map_sub, h x, sub_self]
  rwa [map_sub, sub_eq_zero] at this

lemma boolAx_eval (y : V ⊕ S → F2) (v : V ⊕ S) : eval y (boolAx v : P V S) = 0 := by
  simp only [boolAx, map_sub, map_pow, eval_X, F2_sq_sub_self]

lemma eval_monomial_one (y : V ⊕ S → F2) (a : (V ⊕ S) →₀ ℕ) :
    eval y (monomial a (1 : F2)) = ∏ n ∈ a.support, y n := by
  rw [eval_monomial, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl fun n hn => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hn)
  rw [hk, pow_succ_F2]

lemma card_support_le_deg (a : (V ⊕ S) →₀ ℕ) : a.support.card ≤ deg a := by
  rw [deg, Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun n hn => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hn)

end Helpers

/-! ### Positive instance: functional `¬PHP_2` with a two-variable package -/

namespace Php2

abbrev V := Fin 3 × Fin 2
abbrev S := Fin 3

/-- The variable `x_{ij}` (pigeon `i`, hole `j`). -/
noncomputable abbrev x (i : Fin 3) (j : Fin 2) : P V S := X (Sum.inl (i, j))

/-- Functional `¬PHP_2` over `F2` (Krajíček 2023 §4): Boolean axioms, pigeon axioms
`1 + x_{i0} + x_{i1}`, hole axioms `x_{ij} x_{i'j}` (`i ≠ i'`), functional axioms `x_{i0} x_{i1}`. -/
def PHP : Set (P V S) :=
  {f | (∃ v, f = boolAx (Sum.inl v)) ∨ (∃ i, f = 1 + x i 0 + x i 1) ∨
    (∃ i i' j, i ≠ i' ∧ f = x i j * x i' j) ∨ (∃ i, f = x i 0 * x i 1)}

lemma x_mem (i : Fin 3) (j : Fin 2) : x i j ∈ supported F2 (orig V S) :=
  X_mem_supported.mpr ⟨(i, j), rfl⟩

theorem isBase : IsBase PHP := by
  refine ⟨?_, fun v => Or.inl ⟨v, rfl⟩⟩
  rintro f (⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨i, i', j, -, rfl⟩ | ⟨i, rfl⟩)
  · exact Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (X_mem_supported.mpr (Set.mem_range_self v)) _)
      (X_mem_supported.mpr (Set.mem_range_self v))
  · exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) (x_mem _ _)) (x_mem _ _)
  · exact Subalgebra.mul_mem _ (x_mem _ _) (x_mem _ _)
  · exact Subalgebra.mul_mem _ (x_mem _ _) (x_mem _ _)

/-- The block: arguments `(x₀₀ + x₀₁, x₀₀, x₀₁)`, accuracy 1, selectors `r_{0,j} = j`. -/
noncomputable abbrev B : Block V S where
  m := 3
  h := 1
  h_pos := le_rfl
  arg := ![x 0 0 + x 0 1, x 0 0, x 0 1]
  sel := fun _ j => j

noncomputable abbrev E : Package V S where
  n := 1
  blk := fun _ => B
  lvl := fun _ => 0

theorem fresh : E.Fresh := by
  rintro ⟨b, u, j⟩ ⟨b', u', j'⟩ h
  have hb : b = b' := Subsingleton.elim _ _
  subst hb
  have hu : u = u' := Fin.ext (by
    have h1 := u.isLt; have h2 := u'.isLt; change _ < 1 at h1 h2; omega)
  subst hu
  have hj : j = j' := h
  subst hj
  rfl

lemma arg_mem (j : Fin 3) : B.arg j ∈ supported F2 (orig V S) := by
  fin_cases j
  · exact Subalgebra.add_mem _ (x_mem _ _) (x_mem _ _)
  · exact x_mem _ _
  · exact x_mem _ _

theorem leveled : E.Leveled := fun _ j => supported_mono Set.subset_union_left (arg_mem j)

theorem twoVar : E.TwoVar := by
  intro _
  refine ⟨{Sum.inl (0, 0), Sum.inl (0, 1)}, Finset.card_le_two, fun j => ?_⟩
  have h0 : x 0 0 ∈ supported F2 (↑({Sum.inl (0, 0), Sum.inl (0, 1)} : Finset (V ⊕ S))) :=
    X_mem_supported.mpr (by simp)
  have h1 : x 0 1 ∈ supported F2 (↑({Sum.inl (0, 0), Sum.inl (0, 1)} : Finset (V ⊕ S))) :=
    X_mem_supported.mpr (by simp)
  fin_cases j
  · exact Subalgebra.add_mem _ h0 h1
  · exact h0
  · exact h1

/-- **C2 at `¬PHP_2`**: for this package, `C_D = R_D` at every budget (all three forms). -/
theorem c2_php2 (D : ℕ) :
    Cred PHP E D = Rred PHP D ∧ Cpoly PHP E D = Rpoly PHP D ∧ CredML PHP E D = RredML PHP D :=
  theoremC2 isBase E fresh leveled twoVar D

/-- Non-vacuity: a companion row of the package is admitted at `D = 3`. -/
theorem companion_admitted :
    monomial 0 (1 : F2) * (E.blk 0).comp 0 ∈ rows (gens PHP E.comps) Set.univ 3 := by
  refine ⟨0, _, Or.inl (Or.inr ⟨0, 0, rfl⟩), Set.subset_univ _, ?_, rfl⟩
  rw [totalDegree_monomial_one, show deg (0 : (V ⊕ S) →₀ ℕ) = 0 from map_zero _, zero_add]
  refine (td_comp B (d := 1) (fun j => ?_) 0).trans (by simp [B])
  fin_cases j
  · exact td_add (td_X _) (td_X _)
  · exact td_X _
  · exact td_X _

/-- The point "every pigeon in hole 0". -/
def αstar : V ⊕ S → F2 := Sum.elim (fun p => if p.2 = 0 then 1 else 0) (fun _ => 0)

lemma rows_deg1_vanish : ∀ p ∈ rows PHP (orig V S) 1, eval αstar p = 0 := by
  rintro p ⟨a, f, hf, -, hD, rfl⟩
  rw [map_mul]
  rcases hf with ⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩ | ⟨i, rfl⟩
  · rw [boolAx_eval, mul_zero]
  · have : eval αstar (1 + x i 0 + x i 1) = 0 := by simp [αstar]; decide
    rw [this, mul_zero]
  · rw [td_X_mul_X (by simp [hii'])] at hD; omega
  · rw [td_X_mul_X (by simp)] at hD; omega

/-- No refutation of `¬PHP_2` at degree 1, without and with any two-variable package. -/
theorem no_refutation_deg1 : (1 : P V S) ∉ Rred PHP 1 ∧
    ∀ E' : Package V S, E'.Fresh → E'.Leveled → E'.TwoVar → (1 : P V S) ∉ Cred PHP E' 1 := by
  have hR : (1 : P V S) ∉ Rred PHP 1 := fun h => by
    have := vanish_map_rho αstar (fun p hp => vanish_span αstar rows_deg1_vanish hp) 1 h
    simp at this
  refine ⟨hR, fun E' h1 h2 h3 h => hR ?_⟩
  rwa [(theoremC2 isBase E' h1 h2 h3 1).1] at h

end Php2

/-! ### Lemma 3, remark (ii): `(x, y, z)` has no affine completion -/

/-- Affine function on the Boolean cube in three variables. -/
def aff3 (c : F2 × F2 × F2 × F2) (β : F2 × F2 × F2) : F2 :=
  c.1 + c.2.1 * β.1 + c.2.2.1 * β.2.1 + c.2.2.2 * β.2.2

/-- The coordinates `x, y, z`. -/
def coord3 (j : Fin 3) (β : F2 × F2 × F2) : F2 := ![β.1, β.2.1, β.2.2] j

lemma sum_aff3_coord : ∀ (c : F2 × F2 × F2 × F2) (j : Fin 3),
    ∑ β : F2 × F2 × F2, aff3 c β * coord3 j β = 0 := by decide

/-- No affine `ℓ_x, ℓ_y, ℓ_z` give `ℓ_x x + ℓ_y y + ℓ_z z = x ∨ y ∨ z` on `{0,1}³`
(the sum over the cube of a degree-2 function is 0, of `x ∨ y ∨ z` it is 7 = 1). -/
theorem threeVar_no_affine_fun : ¬ ∃ c : Fin 3 → F2 × F2 × F2 × F2, ∀ β : F2 × F2 × F2,
    ∑ j, aff3 (c j) β * coord3 j β = if β = (0, 0, 0) then 0 else 1 := by
  rintro ⟨c, hc⟩
  have h1 : ∑ β : F2 × F2 × F2, ∑ j, aff3 (c j) β * coord3 j β = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => sum_aff3_coord (c j) j
  have h2 : ∑ β : F2 × F2 × F2, (if β = (0, 0, 0) then (0 : F2) else 1) = 1 := by decide
  rw [Finset.sum_congr rfl fun β _ => hc β, h2] at h1
  exact one_ne_zero h1

/-! ### Boundary instance: a three-variable block breaks the space equality -/

namespace Three

abbrev V := Fin 4
abbrev S := Fin 3

noncomputable abbrev x (i : Fin 4) : P V S := X (Sum.inl i)
noncomputable abbrev r (j : Fin 3) : P V S := X (Sum.inr j)

/-- The base polynomial `f₀ = 1 + x₀x₁x₃`. -/
noncomputable def f0 : P V S := 1 + x 0 * x 1 * x 3

def F : Set (P V S) := {f | f = f0 ∨ ∃ v, f = boolAx (Sum.inl v)}

/-- The block: arguments `(x₀, x₁, x₂)`, accuracy 1, selectors `r_{0,j} = r_j`. -/
noncomputable abbrev B : Block V S where
  m := 3
  h := 1
  h_pos := le_rfl
  arg := ![x 0, x 1, x 2]
  sel := fun _ j => j

noncomputable abbrev E : Package V S where
  n := 1
  blk := fun _ => B
  lvl := fun _ => 0

lemma x_mem (i : Fin 4) : x i ∈ supported F2 (orig V S) := X_mem_supported.mpr ⟨i, rfl⟩

theorem isBase : IsBase F := by
  refine ⟨?_, fun v => Or.inr ⟨v, rfl⟩⟩
  rintro f (rfl | ⟨v, rfl⟩)
  · exact Subalgebra.add_mem _ (Subalgebra.one_mem _)
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (x_mem _) (x_mem _)) (x_mem _))
  · exact Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (x_mem _) _) (x_mem _)

theorem fresh : E.Fresh := by
  rintro ⟨b, u, j⟩ ⟨b', u', j'⟩ h
  have hb : b = b' := Subsingleton.elim _ _
  subst hb
  have hu : u = u' := Fin.ext (by
    have h1 := u.isLt; have h2 := u'.isLt; change _ < 1 at h1 h2; omega)
  subst hu
  have hj : j = j' := h
  subst hj
  rfl

lemma arg_mem (j : Fin 3) : B.arg j ∈ supported F2 (orig V S) := by
  fin_cases j <;> exact x_mem _

theorem leveled : E.Leveled := fun _ j => supported_mono Set.subset_union_left (arg_mem j)

/-- Every block uses at most three variables. -/
theorem threeVar : ∀ b, ∃ W : Finset (V ⊕ S), W.card ≤ 3 ∧
    ∀ j, (E.blk b).arg j ∈ supported F2 (↑W : Set (V ⊕ S)) := by
  intro _
  refine ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2}, Finset.card_le_three, fun j => ?_⟩
  fin_cases j <;> exact X_mem_supported.mpr (by simp)

lemma td_f0_le : f0.totalDegree ≤ 3 :=
  td_add (by simp) (td_mul (td_mul (td_X _) (td_X _)) (td_X _))

lemma td_f0_ge : 3 ≤ f0.totalDegree := by
  set s : (V ⊕ S) →₀ ℕ := Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 1) 1 +
    Finsupp.single (Sum.inl 3) 1 with hs
  have hm : x 0 * x 1 * x 3 = monomial s 1 := by
    simp only [X, monomial_mul_monomial, one_mul, hs]
  have hs0 : s ≠ 0 := by
    intro h0
    have := congrArg (fun t => t (Sum.inl 0)) h0
    simp [hs] at this
  have hmem : s ∈ f0.support := by
    rw [MvPolynomial.mem_support_iff, f0, hm, MvPolynomial.coeff_add, coeff_one, coeff_monomial,
      if_neg hs0.symm, if_pos rfl]
    decide
  have h1 := le_totalDegree hmem
  change Finsupp.degree s ≤ _ at h1
  have h3 : Finsupp.degree s = 3 := by simp [hs, map_add, Finsupp.degree_single]
  omega

noncomputable abbrev Ei (i : Fin 3) : P V S := (E.blk 0).comp i

lemma td_comp3 (i : Fin 3) : ((E.blk 0).comp i).totalDegree ≤ 3 := by
  refine (td_comp B (d := 1) (fun j => ?_) i).trans (by simp [B])
  fin_cases j <;> exact td_X _

lemma td_Ei (i : Fin 3) : (Ei i).totalDegree ≤ 3 := td_comp3 i

/-- The extra element: `q = x₀x₁x₂ + x₀x₁x₃ + x₀x₂ + x₁ + x₁x₂ + x₂`. -/
noncomputable def q : P V S :=
  x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 + x 1 + x 1 * x 2 + x 2

/-- The combination of admitted rows (13 rows; `tools/witness3.py`). -/
noncomputable def cert : P V S :=
  1 * Ei 0 + 1 * Ei 1 + 1 * Ei 2 + x 0 * f0 + x 0 * Ei 1 + x 0 * Ei 2 + x 1 * Ei 2 +
    (x 0 * x 1) * f0 + (x 0 * x 1) * Ei 2 + (x 0 * x 3) * Ei 1 + (x 0 * r 0) * f0 +
    (x 1 * r 1) * f0 + (x 2 * r 2) * f0

lemma cert_mem : cert ∈ Submodule.span F2 (rows (gens F E.comps) Set.univ 5) := by
  have hf0 : f0 ∈ gens F E.comps := Or.inl (Or.inl (Or.inl rfl))
  have hE : ∀ i, Ei i ∈ gens F E.comps := fun i => Or.inl (Or.inr ⟨0, i, rfl⟩)
  have t2 : ∀ a b : V ⊕ S, (X a * X b : P V S).totalDegree ≤ 2 := fun a b => td_mul (td_X a) (td_X b)
  have r0 : ∀ i, (1 : P V S) * Ei i ∈ Submodule.span F2 (rows (gens F E.comps) Set.univ 5) :=
    fun i => mem_span_rows_of_mul (hE i) (by have := td_Ei i; simp only [totalDegree_one]; omega)
  have r1 : ∀ i (v : V ⊕ S), X v * Ei i ∈ Submodule.span F2 (rows (gens F E.comps) Set.univ 5) :=
    fun i v => mem_span_rows_of_mul (hE i) (by have := td_Ei i; have := td_X (S := S) v; omega)
  have r2 : ∀ i (a b : V ⊕ S),
      (X a * X b) * Ei i ∈ Submodule.span F2 (rows (gens F E.comps) Set.univ 5) :=
    fun i a b => mem_span_rows_of_mul (hE i) (by have := td_Ei i; have := t2 a b; omega)
  have r3 : ∀ v : V ⊕ S, X v * f0 ∈ Submodule.span F2 (rows (gens F E.comps) Set.univ 5) :=
    fun v => mem_span_rows_of_mul hf0 (by have := td_f0_le; have := td_X (S := S) v; omega)
  have r4 : ∀ a b : V ⊕ S, (X a * X b) * f0 ∈ Submodule.span F2 (rows (gens F E.comps) Set.univ 5) :=
    fun a b => mem_span_rows_of_mul hf0 (by have := td_f0_le; have := t2 a b; omega)
  have A := Submodule.add_mem _ (r0 0) (r0 1)
  have A := Submodule.add_mem _ A (r0 2)
  have A := Submodule.add_mem _ A (r3 (Sum.inl 0))
  have A := Submodule.add_mem _ A (r1 1 (Sum.inl 0))
  have A := Submodule.add_mem _ A (r1 2 (Sum.inl 0))
  have A := Submodule.add_mem _ A (r1 2 (Sum.inl 1))
  have A := Submodule.add_mem _ A (r4 (Sum.inl 0) (Sum.inl 1))
  have A := Submodule.add_mem _ A (r2 2 (Sum.inl 0) (Sum.inl 1))
  have A := Submodule.add_mem _ A (r2 1 (Sum.inl 0) (Sum.inl 3))
  have A := Submodule.add_mem _ A (r4 (Sum.inl 0) (Sum.inr 0))
  have A := Submodule.add_mem _ A (r4 (Sum.inl 1) (Sum.inr 1))
  have A := Submodule.add_mem _ A (r4 (Sum.inl 2) (Sum.inr 2))
  exact A

/-- The combination and `q` agree at every point of `{0,1}^{V₀ ∪ S}` (all 128 points). -/
lemma cert_eval (y : V ⊕ S → F2) : eval y cert = eval y q := by
  simp only [cert, q, Ei, f0, E, B, Block.comp, companionRaw, Fin.prod_univ_one,
    Fin.sum_univ_three, map_add, map_mul, map_one, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  generalize y (Sum.inl 0) = a0
  generalize y (Sum.inl 1) = a1
  generalize y (Sum.inl 2) = a2
  generalize y (Sum.inl 3) = a3
  generalize y (Sum.inr 0) = b0
  generalize y (Sum.inr 1) = b1
  generalize y (Sum.inr 2) = b2
  revert a0 a1 a2 a3 b0 b1 b2
  decide

lemma q_mem : q ∈ supported F2 (orig V S) := by
  unfold q
  repeat' first
    | apply Subalgebra.add_mem
    | apply Subalgebra.mul_mem
    | exact x_mem _

/-- `ρ q ∈ C_5(F,E)`. -/
theorem rho_q_mem_C : rho q ∈ Cred F E 5 := by
  refine ⟨⟨cert, cert_mem, rho_eq_of_eval cert_eval⟩, rho_mem_supported q_mem⟩

/-- The separating functional `L(p) = Σ_{α ∈ {0,1}⁴} (α₀ + α₃) p(α)`. -/
noncomputable def L (p : P V S) : F2 := ∑ α : Fin 4 → F2, (α 0 + α 3) * eval (pt α) p

lemma L_rho (p : P V S) : L (rho p) = L p := by simp only [L, eval_rho]

lemma L_eq (p : P V S) (g : (Fin 4 → F2) → F2) (h : ∀ α, eval (pt α) p = g α) :
    L p = ∑ α : Fin 4 → F2, (α 0 + α 3) * g α := by
  simp only [L, h]

lemma keyL : ∀ U : Finset (V ⊕ S), U.card ≤ 2 →
    ∑ α : Fin 4 → F2, (α 0 + α 3) * ((∏ n ∈ U, pt α n) * (1 + α 0 * α 1 * α 3)) = 0 := by
  decide +kernel

lemma L_rows : ∀ p ∈ rows F (orig V S) 5, L p = 0 := by
  rintro p ⟨a, f, hf, -, hD, rfl⟩
  rcases hf with rfl | ⟨v, rfl⟩
  · have hdeg : a.support.card ≤ 2 := by
      have := td_f0_ge; rw [totalDegree_monomial_one] at hD
      have := card_support_le_deg a; omega
    rw [L_eq _ (fun α => (∏ n ∈ a.support, pt α n) * (1 + α 0 * α 1 * α 3)) (fun α => by
      rw [map_mul, eval_monomial_one]; simp [f0, pt])]
    exact keyL _ hdeg
  · rw [L_eq _ (fun _ => 0) (fun α => by rw [map_mul, boolAx_eval, mul_zero])]
    simp

lemma L_Rpoly {p : P V S} (hp : p ∈ Rpoly F 5) : L p = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact L_rows x hx
  | zero => simp [L]
  | add x z _ _ hx hz =>
    simp only [L, map_add, mul_add, Finset.sum_add_distrib] at hx hz ⊢; rw [hx, hz, add_zero]
  | smul c x _ hx =>
    simp only [L, smul_eq_C_mul, map_mul, eval_C] at hx ⊢
    rw [show (∑ α : Fin 4 → F2, (α 0 + α 3) * (c * eval (pt α) x)) =
        c * ∑ α : Fin 4 → F2, (α 0 + α 3) * eval (pt α) x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring, hx, mul_zero]

lemma L_q : L q = 1 := by
  rw [L_eq q (fun α => α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 + α 1 + α 1 * α 2 + α 2)
    (fun α => by simp [q, pt])]
  decide +kernel

/-- `ρ q ∉ R_5(F)`. -/
theorem rho_q_not_mem_R : rho q ∉ Rred F 5 := by
  rintro ⟨p, hp, hpq⟩
  have h1 : L (rho p) = L (rho q) := by rw [hpq]
  rw [L_rho, L_rho, L_Rpoly hp, L_q] at h1
  exact zero_ne_one h1

/-- The point `x = (1,1,0,1)`, `r = (1,0,0)`: it satisfies the base and every companion. -/
def ystar : V ⊕ S → F2 := Sum.elim ![1, 1, 0, 1] ![1, 0, 0]

lemma gens_vanish : ∀ f ∈ gens F E.comps, eval ystar f = 0 := by
  rintro f ((((rfl | ⟨v, rfl⟩)) | ⟨b, i, rfl⟩) | ⟨s, rfl⟩)
  · simp [f0, ystar] <;> decide
  · exact boolAx_eval _ _
  · have hfac : eval ystar (∏ u : Fin 1, (1 + ∑ j : Fin 3, X (Sum.inr (B.sel u j)) * B.arg j)) = 0 := by
      simp [Fin.sum_univ_three, ystar, B] <;> decide
    rw [Block.comp, companionRaw, map_mul]
    exact mul_eq_zero_of_right _ hfac
  · exact boolAx_eval _ _

/-- No refutation at any budget, with or without the block (so no degree lowering here). -/
theorem no_refutation (D : ℕ) : (1 : P V S) ∉ Cred F E D ∧ (1 : P V S) ∉ Rred F D := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := vanish_map_rho ystar
      (fun p hp => vanish_span ystar (vanish_rows ystar gens_vanish) hp) 1 h.1
    simp at this
  · have := vanish_map_rho ystar (fun p hp => vanish_span ystar
      (vanish_rows ystar fun f hf => gens_vanish f (Or.inl (Or.inl hf))) hp) 1 h
    simp at this

/-- **Sharpness (space equality), Lean-checked.** A fresh, leveled, complete package with one block
over three variables, a base with the Boolean axioms, and `D = 5` with `C_5(F,E) ≠ R_5(F)`;
yet neither side ever contains `1`. -/
theorem sharpness :
    IsBase F ∧ E.Fresh ∧ E.Leveled ∧
    (∀ b, ∃ W : Finset (V ⊕ S), W.card ≤ 3 ∧ ∀ j, (E.blk b).arg j ∈ supported F2 (↑W : Set _)) ∧
    Cred F E 5 ≠ Rred F 5 ∧ (∀ D, (1 : P V S) ∉ Cred F E D ∧ (1 : P V S) ∉ Rred F D) :=
  ⟨isBase, fresh, leveled, threeVar, fun h => rho_q_not_mem_R (h ▸ rho_q_mem_C), no_refutation⟩

/-- Consistency with C2: this package is not two-variable, and has no affine completion. -/
theorem not_twoVar_and_no_completion : ¬ E.TwoVar ∧ ¬ ∃ τ, AffineCompletion E τ := by
  have hne : Cred F E 5 ≠ Rred F 5 := fun h => rho_q_not_mem_R (h ▸ rho_q_mem_C)
  exact ⟨fun h2 => hne (theoremC2 isBase E fresh leveled h2 5).1,
    fun ⟨τ, hτ⟩ => hne (c2_general_red isBase hτ 5)⟩

end Three

/-! ### Accuracy `h = 0` is excluded for a reason -/

namespace H0

abbrev V := Fin 1
abbrev S := Fin 1

/-- The "companion" of the single argument `1` with accuracy `0`: the empty product, so `1`. -/
noncomputable def c0 : P V S := companionRaw (m := 1) (h := 0) (fun _ => 1) (fun u _ => u.elim0) 0

def F : Set (P V S) := {boolAx (Sum.inl 0)}

def Ext : Set (P V S) := {c0}

lemma c0_eq : c0 = 1 := by simp [c0, companionRaw]

lemma one_mem_C (D : ℕ) : (1 : P V S) ∈ CredG F Ext D := by
  refine ⟨⟨monomial 0 1 * c0, Submodule.subset_span ⟨0, c0, Or.inl (Or.inr rfl),
    Set.subset_univ _, ?_, rfl⟩, ?_⟩, Subalgebra.one_mem _⟩
  · rw [c0_eq, totalDegree_one, totalDegree_monomial_one]
    simp
  · rw [c0_eq, mul_one, rho_monomial]
    have : red (0 : (V ⊕ S) →₀ ℕ) = 0 := by ext; simp
    rw [this, monomial_zero', C_1]

lemma one_not_mem_R (D : ℕ) : (1 : P V S) ∉ Rred F D := fun h => by
  have := vanish_map_rho (pt fun _ => 0) (fun p hp => vanish_span _
    (vanish_rows _ fun f hf => by rw [Set.mem_singleton_iff.mp hf]; exact boolAx_eval _ _) hp) 1 h
  simp at this

/-- With accuracy `0` the space equality fails at every budget. -/
theorem accuracy_zero_breaks (D : ℕ) : CredG F Ext D ≠ Rred F D :=
  fun h => one_not_mem_R D (h ▸ one_mem_C D)

end H0

end TwoBit
