import TwoBit.Model

/-!
# Two-Bit Theorem (C2), part 3: the general form and Lemma 0

24 October 2026.

* `c2_general_poly`: Theorem C2 (general form), polynomial form `C_D^poly = R_D^poly`.
* `lemma0_C`, `lemma0_R`: Lemma 0, `C_D = ρ(C_D^poly)` and `R_D = ρ(R_D^poly)`.
* `c2_general_red`: Theorem C2 (general form), reduced form `C_D = R_D`.
* `multiplier_bridge_C`, `multiplier_bridge_R`: multilinear multipliers give the same reduced spaces.
-/

open MvPolynomial

namespace TwoBit

variable {V S : Type*}

section Aux

variable {σ : Type*}

lemma bind₁_mem_supported {W : Set σ} {g : σ → MvPolynomial σ F2} (hg : ∀ v, g v ∈ supported F2 W)
    (p : MvPolynomial σ F2) : bind₁ g p ∈ supported F2 W := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [bind₁_C_right]; exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp => rw [map_mul, bind₁_X_right]; exact Subalgebra.mul_mem _ hp (hg v)

lemma totalDegree_bind₁_le {g : σ → MvPolynomial σ F2} (hg : ∀ v, (g v).totalDegree ≤ 1)
    (p : MvPolynomial σ F2) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  calc d i * (g i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hg i)
    _ = d i := mul_one _

lemma bind₁_congr {W : Set σ} {g g' : σ → MvPolynomial σ F2} {p : MvPolynomial σ F2}
    (hp : p ∈ supported F2 W) (h : ∀ v ∈ W, g v = g' v) : bind₁ g p = bind₁ g' p := by
  simp only [bind₁, aeval_def]
  apply eval₂_congr
  intro i c hi hc
  exact h _ (support_subset_of_mem_supported hp (Finsupp.mem_support_iff.mpr hc) hi)

lemma eval_congr {W : Set σ} {x y : σ → F2} {p : MvPolynomial σ F2}
    (hp : p ∈ supported F2 W) (h : ∀ v ∈ W, x v = y v) : eval x p = eval y p := by
  simp only [eval, coe_eval₂Hom]
  apply eval₂_congr
  intro i c hi hc
  exact h _ (support_subset_of_mem_supported hp (Finsupp.mem_support_iff.mpr hc) hi)

lemma eval_bind₁ (x : σ → F2) (g : σ → MvPolynomial σ F2) (p : MvPolynomial σ F2) :
    eval x (bind₁ g p) = eval (fun v => eval x (g v)) p := by
  simp only [eval]
  rw [eval₂Hom_bind₁]

lemma totalDegree_mem_span_rows_aux {G : Set (MvPolynomial σ F2)} {D : ℕ}
    (hG : ∀ p ∈ G, p.totalDegree ≤ D) {p : MvPolynomial σ F2} (hp : p ∈ Submodule.span F2 G) :
    p.totalDegree ≤ D := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => simp
  | add x y _ _ hx hy => exact (totalDegree_add _ _).trans (max_le hx hy)
  | smul a x _ hx => exact (totalDegree_smul_le _ _).trans hx

lemma red_red (d : σ →₀ ℕ) : red (red d) = red d := by
  ext v; simp only [red_apply]; omega

lemma rho_rho (p : MvPolynomial σ F2) : rho (rho p) = rho p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [rho_monomial, rho_monomial, red_red]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

lemma totalDegree_boolAx_le (v : σ) : (X v ^ 2 - X v : MvPolynomial σ F2).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X]; omega

lemma totalDegree_monomial_one (a : σ →₀ ℕ) :
    (monomial a (1 : F2)).totalDegree = deg a := by
  rw [totalDegree_monomial a one_ne_zero]; rfl

lemma monomial_mem_supported {W : Set σ} {a : σ →₀ ℕ} (ha : ↑a.support ⊆ W) (c : F2) :
    monomial a c ∈ supported F2 W :=
  mem_supported_of_support fun d hd => by
    rw [Finset.mem_singleton.mp (support_monomial_subset hd)]; exact ha

end Aux

/-! ### Rows and spans -/

lemma totalDegree_le_of_mem_rows {G : Set (P V S)} {W : Set (V ⊕ S)} {D : ℕ} {p : P V S}
    (hp : p ∈ rows G W D) : p.totalDegree ≤ D := by
  obtain ⟨a, f, -, -, hD, rfl⟩ := hp
  exact (totalDegree_mul _ _).trans hD

lemma totalDegree_le_of_mem_span_rows {G : Set (P V S)} {W : Set (V ⊕ S)} {D : ℕ} {p : P V S}
    (hp : p ∈ Submodule.span F2 (rows G W D)) : p.totalDegree ≤ D :=
  totalDegree_mem_span_rows_aux (fun _ hq => totalDegree_le_of_mem_rows hq) hp

lemma Rpoly_le_P0 {F : Set (P V S)} (hF : IsBase F) (D : ℕ) : Rpoly F D ≤ P0 V S := by
  refine Submodule.span_le.mpr ?_
  rintro p ⟨a, f, hf, ha, -, rfl⟩
  exact Subalgebra.mul_mem _ (monomial_mem_supported ha 1) (hF.supp hf)

/-- A polynomial `q ∈ F2[V₀]` times a base polynomial `f` is a base-row combination when
`deg q + deg f ≤ D`. -/
lemma mul_base_mem_Rpoly {F : Set (P V S)} {D : ℕ} {q f : P V S}
    (hq : q ∈ supported F2 (orig V S)) (hf : f ∈ F) (hD : q.totalDegree + f.totalDegree ≤ D) :
    q * f ∈ Rpoly F D := by
  rw [q.as_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun d hd => ?_
  have : monomial d (q.coeff d) * f = q.coeff d • (monomial d (1 : F2) * f) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, f, hf,
    support_subset_of_mem_supported hq hd, ?_, rfl⟩)
  rw [totalDegree_monomial_one]
  exact le_trans (Nat.add_le_add_right (le_totalDegree hd) _) hD

/-- The Boolean rows over `V₀` are base rows. -/
lemma J_orig_le_Rpoly {F : Set (P V S)} (hF : IsBase F) (D : ℕ) : J (orig V S) D ≤ Rpoly F D := by
  refine Submodule.span_le.mpr ?_
  rintro p ⟨a, v, ha, ⟨v', rfl⟩, hD, rfl⟩
  refine Submodule.subset_span ⟨a, _, hF.bool v', ha, ?_, rfl⟩
  rw [totalDegree_monomial_one]
  exact le_trans (Nat.add_le_add_left (totalDegree_boolAx_le _) _) hD

/-- All Boolean rows of `P` are admitted extended rows. -/
lemma J_univ_le_span {F Ext : Set (P V S)} (hF : IsBase F) (D : ℕ) :
    J Set.univ D ≤ Submodule.span F2 (rows (gens F Ext) Set.univ D) := by
  refine Submodule.span_le.mpr ?_
  rintro p ⟨a, v, -, -, hD, rfl⟩
  refine Submodule.subset_span ⟨a, X v ^ 2 - X v, ?_, Set.subset_univ _, ?_, rfl⟩
  · rcases v with v | s
    · exact Or.inl (Or.inl (hF.bool v))
    · exact Or.inr ⟨s, rfl⟩
  · rw [totalDegree_monomial_one]
    exact le_trans (Nat.add_le_add_left (totalDegree_boolAx_le _) _) hD

/-! ### The substitution `σ̃` -/

lemma subst_X_inl (τ : S → P V S) (v : V) : subst τ (X (Sum.inl v)) = X (Sum.inl v) := by
  simp [subst]

lemma subst_X_inr (τ : S → P V S) (s : S) : subst τ (X (Sum.inr s)) = τ s := by
  simp [subst]

/-- (P2) `σ̃` is the identity on `F2[V₀]`. -/
lemma subst_eq_self {τ : S → P V S} {p : P V S} (hp : p ∈ supported F2 (orig V S)) :
    subst τ p = p := by
  have h := bind₁_congr (g := Sum.elim (fun v => X (Sum.inl v)) τ) (g' := X) hp
    (by rintro _ ⟨v, rfl⟩; rfl)
  rw [subst, h, bind₁_X_left]; rfl

lemma subst_mem_supported {τ : S → P V S} (hτ : ∀ s, IsAffine (τ s)) (p : P V S) :
    subst τ p ∈ supported F2 (orig V S) := by
  refine bind₁_mem_supported ?_ p
  rintro (v | s)
  · exact X_mem_supported.mpr ⟨v, rfl⟩
  · exact (hτ s).1

/-- (P1) `σ̃` never raises ordinary degree. -/
lemma totalDegree_subst_le {τ : S → P V S} (hτ : ∀ s, IsAffine (τ s)) (p : P V S) :
    (subst τ p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_bind₁_le ?_ p
  rintro (v | s)
  · simp [totalDegree_X]
  · exact (hτ s).2

lemma eval_pt_restrict {p : P V S} (hp : p ∈ supported F2 (orig V S)) (x : V ⊕ S → F2) :
    eval x p = eval (pt (V := V) (S := S) (fun v => x (Sum.inl v))) p :=
  eval_congr hp (by rintro _ ⟨v, rfl⟩; rfl)

lemma F2_sq_sub_self (y : F2) : y ^ 2 - y = 0 := by rw [ZMod.pow_card, sub_self]

/-! ### Theorem C2, general form -/

/-- **Theorem C2 (general form), polynomial form.** If the extension polynomials have an affine
completion, then `C_D^poly(F,E) = R_D^poly(F)` for every `D`. -/
theorem c2_general_poly [Finite V] [Finite S] {F Ext : Set (P V S)} (hF : IsBase F)
    {τ : S → P V S} (hτ : AffineCompletionG Ext τ) (D : ℕ) : CpolyG F Ext D = Rpoly F D := by
  apply le_antisymm
  · -- `C ⊆ R`: apply `σ̃`
    have hspan : Submodule.span F2 (rows (gens F Ext) Set.univ D) ≤
        (Rpoly F D).comap (subst τ).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro p ⟨a, f, hf, -, hD, rfl⟩
      show subst τ (monomial a 1 * f) ∈ Rpoly F D
      rw [map_mul]
      have hma := subst_mem_supported hτ.1 (monomial a (1 : F2))
      have hdm := totalDegree_subst_le hτ.1 (monomial a (1 : F2))
      by_cases hfF : f ∈ F
      · rw [subst_eq_self (hF.supp hfF)]
        exact mul_base_mem_Rpoly hma hfF (le_trans (Nat.add_le_add_right hdm _) hD)
      · -- companion or selector field equation: the image vanishes on the cube
        have hvan : ∀ x : V ⊕ S → F2, eval x (subst τ f) = 0 := by
          intro x
          rcases hf with (hf | hf) | ⟨s, rfl⟩
          · exact absurd hf hfF
          · rw [eval_pt_restrict (subst_mem_supported hτ.1 f)]
            exact hτ.2 f hf _
          · simp only [boolAx, map_sub, map_pow, subst_X_inr, F2_sq_sub_self]
        refine J_orig_le_Rpoly hF D (lemma1 ?_ ?_ ?_)
        · exact Subalgebra.mul_mem _ hma (subst_mem_supported hτ.1 f)
        · refine (totalDegree_mul _ _).trans (le_trans ?_ hD)
          exact Nat.add_le_add hdm (totalDegree_subst_le hτ.1 f)
        · intro x; rw [map_mul, hvan x, mul_zero]
    rintro p ⟨hp, hp0⟩
    have h1 := hspan hp
    simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply] at h1
    rwa [subst_eq_self hp0] at h1
  · -- `R ⊆ C`: base rows are admitted extended rows
    refine le_inf (Submodule.span_mono ?_) (Rpoly_le_P0 hF D)
    rintro p ⟨a, f, hf, -, hD, rfl⟩
    exact ⟨a, f, Or.inl (Or.inl hf), Set.subset_univ _, hD, rfl⟩

/-! ### Lemma 0 -/

/-- **Lemma 0** for `C`: `C_D(F,E) = ρ(C_D^poly(F,E))`. -/
theorem lemma0_C {F Ext : Set (P V S)} (hF : IsBase F) (D : ℕ) :
    CredG F Ext D = (CpolyG F Ext D).map rho := by
  apply le_antisymm
  · rintro q ⟨⟨s, hs, rfl⟩, hq0⟩
    -- `s - ρ s` is a combination of Boolean rows of degree `≤ D`, hence admitted
    have hsJ : s - rho s ∈ J Set.univ D :=
      J_mono (totalDegree_le_of_mem_span_rows hs) (sub_rho_mem_J (by simp))
    have hmem : rho s ∈ Submodule.span F2 (rows (gens F Ext) Set.univ D) := by
      have := Submodule.sub_mem _ hs (J_univ_le_span hF D hsJ)
      rwa [sub_sub_cancel] at this
    exact ⟨rho s, ⟨hmem, hq0⟩, rho_rho s⟩
  · rintro q ⟨p, ⟨hp, hp0⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, rho_mem_supported hp0⟩

/-- **Lemma 0** for `R`: `R_D(F) = ρ(R_D^poly(F))` (this is the definition of `Rred`). -/
theorem lemma0_R (F : Set (P V S)) (D : ℕ) : Rred F D = (Rpoly F D).map rho := rfl

/-- **Theorem C2 (general form), reduced form**: `C_D(F,E) = R_D(F)` for every `D`. -/
theorem c2_general_red [Finite V] [Finite S] {F Ext : Set (P V S)} (hF : IsBase F)
    {τ : S → P V S} (hτ : AffineCompletionG Ext τ) (D : ℕ) : CredG F Ext D = Rred F D := by
  rw [lemma0_C hF, c2_general_poly hF hτ, lemma0_R]

/-! ### Multiplier bridge: multilinear multipliers give the same reduced spaces -/

lemma map_rho_span_rows_eq (G : Set (P V S)) (W : Set (V ⊕ S)) (D : ℕ) :
    (Submodule.span F2 (rows G W D)).map rho = (Submodule.span F2 (rowsML G W D)).map rho := by
  apply le_antisymm
  · rw [Submodule.map_span_le]
    rintro p ⟨a, f, hf, ha, hD, rfl⟩
    have : rho (monomial a 1 * f) = rho (monomial (red a) 1 * f) := by
      rw [rho_mul, rho_monomial]
    rw [this]
    refine Submodule.mem_map_of_mem (Submodule.subset_span ⟨red a, f, hf, ?_, ?_, ?_, rfl⟩)
    · rw [red_support]; exact ha
    · intro v; simp
    · rw [totalDegree_monomial_one] at hD ⊢
      exact le_trans (Nat.add_le_add_right (deg_red_le a) _) hD
  · refine Submodule.map_mono (Submodule.span_mono ?_)
    rintro p ⟨a, f, hf, ha, -, hD, rfl⟩
    exact ⟨a, f, hf, ha, hD, rfl⟩

/-- Multiplier bridge for `C`. -/
theorem multiplier_bridge_C (F Ext : Set (P V S)) (D : ℕ) : CredGML F Ext D = CredG F Ext D := by
  rw [CredGML, CredG, map_rho_span_rows_eq]

/-- Multiplier bridge for `R`. -/
theorem multiplier_bridge_R (F : Set (P V S)) (D : ℕ) : RredML F D = Rred F D := by
  rw [RredML, Rred, Rpoly, map_rho_span_rows_eq]

end TwoBit
