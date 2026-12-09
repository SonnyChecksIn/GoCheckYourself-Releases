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

/-! ### Minimal self-contained algebra & group helpers -/

/-- For an `m × σ` matrix `z` over `R`, the `R`-algebra map sending `X_b ↦ ∑_t z_{tb} X_t`. -/
def linSubst {σ m R : Type*} [Fintype m] [CommRing R] (z : Matrix m σ R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial m R :=
  aeval fun b ↦ ∑ t, z t b • X t

@[simp] lemma linSubst_X {σ m R : Type*} [Fintype m] [CommRing R] (z : Matrix m σ R) (b : σ) :
    linSubst z (X b) = ∑ t, C (z t b) * X t := by
  simp [linSubst, MvPolynomial.smul_eq_C_mul]

@[simp] lemma linSubst_one {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (f : MvPolynomial σ R) :
    linSubst (1 : Matrix σ σ R) f = f := by
  have h : linSubst (1 : Matrix σ σ R) = AlgHom.id R (MvPolynomial σ R) := by
    ext1 b
    simp [linSubst, Matrix.one_apply]
  exact congrArg (· f) h

lemma linSubst_mul {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (A B : Matrix σ σ R)
    (f : MvPolynomial σ R) :
    linSubst (A * B) f = linSubst A (linSubst B f) := by
  have h : linSubst (A * B) = (linSubst A).comp (linSubst B) := by
    ext1 b
    simp only [AlgHom.comp_apply, linSubst_X, map_sum, map_mul, algHom_C,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show (algebraMap R (MvPolynomial σ R)) (B i b) = C (B i b) from rfl, mul_left_comm]
    congr 1
    rw [← C_mul, ← C_mul, mul_comm]
  exact congrArg (· f) h

/-- For distinct indices `i, j` and `a : R`, the transvection `1 + a E_{ij}` in `GL n R`. -/
@[simps] def transvectionGL {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {i j : n} (h : i ≠ j) (a : R) : GL n R := by
  use transvection i j a, transvection i j (-a) <;> simp [transvection_mul_transvection_same, h]

/-- Block upper triangular matrices in `GL n R` for `lev : n → α`. -/
def parabolic {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α]
    (lev : n → α) (R : Type*) [CommRing R] : Subgroup (GL n R) where
  carrier := {g | g.1.BlockTriangular lev}
  mul_mem' hx hy := hx.mul hy
  one_mem' := blockTriangular_one
  inv_mem' := fun {g} hx ↦ by
    change (g⁻¹ : GL n R).1.BlockTriangular lev
    exact blockTriangular_inv_of_blockTriangular hx

/-- The Levi subgroup of a labelling `τ : Fin k → ℕ` in `GL (Fin k) W`: matrices whose
`(i, j)` entry vanishes whenever `τ i ≠ τ j`. -/
def levi {k : ℕ} (W : Type*) [CommRing W] (τ : Fin k → ℕ) : Subgroup (GL (Fin k) W) :=
  parabolic τ W ⊓ parabolic (OrderDual.toDual ∘ τ) W

lemma mem_levi {k : ℕ} {W : Type*} [CommRing W] {τ : Fin k → ℕ} {g : GL (Fin k) W} :
    g ∈ levi W τ ↔ ∀ i j, τ i ≠ τ j → g i j = 0 := by
  simp only [levi, Subgroup.mem_inf, parabolic, Subgroup.mem_mk, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_setOf_eq, BlockTriangular, Function.comp_apply,
    OrderDual.toDual_lt_toDual]
  constructor
  · intro ⟨h1, h2⟩ i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h2 hlt
    · exact h1 hgt
  · intro h
    exact ⟨fun _ _ hlt ↦ h _ _ hlt.ne', fun _ _ hlt ↦ h _ _ hlt.ne⟩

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

/-! ### Real-indexed filtrations and Gauss filtrations -/

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups `F t`. -/
class IsRealFiltration {R : Type*} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where
  antitone : Antitone F

/-- For `w : R` and `t : ℝ`, the additive subgroup `{x | w ^ ⌈t⌉₊ ∣ x}`. -/
@[simp] def adicFiltration {R : Type*} [CommRing R] (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp
  neg_mem' := by simp

lemma mem_adicFiltration_iff {R : Type*} [CommRing R] {w : R} {t : ℝ} {x : R} :
    x ∈ adicFiltration w t ↔ w ^ ⌈t⌉₊ ∣ x := Iff.rfl

lemma mem_adicFiltration_of_nonpos {R : Type*} [CommRing R] {w : R} {t : ℝ} {x : R}
    (h : x ≠ 0 → t ≤ 0) : x ∈ adicFiltration w t := by
  by_cases hx : x = 0 <;> simp_all [Nat.ceil_eq_zero.2]

instance {R : Type*} [CommRing R] (w : R) : IsRealFiltration (adicFiltration w) where
  one_mem := by simp
  mul_mem s t x y hx hy := by
    rw [mem_adicFiltration_iff] at hx hy ⊢
    exact (pow_dvd_pow w (Nat.ceil_add_le s t)).trans (by simpa [pow_add] using mul_dvd_mul hx hy)
  antitone s t hst x hx := (pow_dvd_pow w (Nat.ceil_mono hst)).trans hx

/-- The Gauss filtration on `MvPolynomial σ R` for subgroups `F t` and weights `c : σ → ℝ`. -/
def gaussFiltration {σ R : Type*} [CommRing R] (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f | ∀ α, f.coeff α ∈ F (t - Finsupp.weight c α)}
  add_mem' hf hg α := by simpa using add_mem (hf α) (hg α)
  zero_mem' := by simp
  neg_mem' := by simp

lemma mem_gaussFiltration_iff {σ R : Type*} [CommRing R] {F : ℝ → AddSubgroup R}
    {c : σ → ℝ} {t : ℝ} {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α, f.coeff α ∈ F (t - Finsupp.weight c α) := Iff.rfl

lemma monomial_mem_gaussFiltration {σ R : Type*} [CommRing R] {F : ℝ → AddSubgroup R}
    {c : σ → ℝ} {t : ℝ} {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - Finsupp.weight c α)) :
    monomial α x ∈ gaussFiltration F c t := by
  classical
  intro β
  rw [coeff_monomial]
  split_ifs with h
  · subst h; exact hx
  · exact zero_mem _

lemma C_mem_gaussFiltration {σ R : Type*} [CommRing R] {F : ℝ → AddSubgroup R}
    {c : σ → ℝ} {t : ℝ} {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t :=
  monomial_mem_gaussFiltration (by simpa using hx)

instance {σ R : Type*} [CommRing R] {F : ℝ → AddSubgroup R} {c : σ → ℝ}
    [IsRealFiltration F] : IsRealFiltration (gaussFiltration F c) where
  one_mem := monomial_mem_gaussFiltration (by simp [SetLike.one_mem_graded])
  mul_mem s t f g hf hg α := by
    classical
    rw [coeff_mul]
    refine sum_mem fun (β, γ) hβγ ↦ ?_
    obtain rfl : β + γ = α := by simpa using hβγ
    simpa [add_sub_add_comm] using SetLike.mul_mem_graded (hf β) (hg γ)
  antitone s t hst f hf α := IsRealFiltration.antitone (sub_le_sub_right hst _) (hf α)

/-- Perturbation-stability of `gaussFiltration` under `MvPolynomial` algebra maps. -/
lemma algHom_sub_mem_of_mem_gaussFiltration {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {F : ℝ → AddSubgroup R} (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {c : σ → ℝ} {t : ℝ} {f : MvPolynomial σ R}
    (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + 20⁻¹) := by
  classical
  induction f using induction_on'' generalizing t with
  | C x => simpa using hF (hf 0)
  | monomial_add α x f hα _ ih_f ih_monomial =>
    have h_monomial : monomial α x ∈ gaussFiltration F c t :=
      monomial_mem_gaussFiltration (by simpa [f.notMem_support_iff.1 hα] using hf α)
    have h_rest : f ∈ gaussFiltration F c t := (add_mem_cancel_left h_monomial).1 hf
    simpa [add_sub_add_comm, add_mem (ih_monomial h_monomial).1 (ih_f h_rest).1] using
      add_mem (ih_monomial h_monomial).2 (ih_f h_rest).2
  | mul_X p i ih =>
    have hp : p ∈ gaussFiltration F c (t - c i) := fun α ↦ by
      have h_level : t - c i - Finsupp.weight c α = t - Finsupp.weight c (α + .single i 1) := by
        simp [Finsupp.weight_single, sub_add_eq_sub_sub_swap]
      rw [h_level, ← coeff_mul_X α i p]
      exact hf _
    obtain ⟨hψp, h_diff⟩ : ψ p ∈ G (t - c i) ∧ ψ p - χ p ∈ G (t - c i + 20⁻¹) := ih hp
    have hψX : ψ (X i) ∈ G (c i) := by
      simpa using add_mem (hχ i) (IsRealFiltration.antitone (by simp) (hψ i))
    refine ⟨by simpa using SetLike.mul_mem_graded hψp hψX, ?_⟩
    rw [show ψ (p * X i) - χ (p * X i) =
      (ψ p - χ p) * χ (X i) + ψ p * (ψ (X i) - χ (X i)) by simp [sub_mul, mul_sub]]
    exact add_mem (by simpa [add_right_comm] using SetLike.mul_mem_graded h_diff (hχ i))
      (by simpa [← add_assoc] using SetLike.mul_mem_graded hψp (hψ i))

/-! ### Frobenius-twisted `TwistingData` and the auxiliary polynomial -/

/-- Twisting data: a prime `p`, `P = p^o₀ ≥ 5`, a local ring `W` with `P^N` residue classes,
alternately even and odd ring maps `ι_s : W →+* R` (`s ∈ ZMod N`) satisfying
`ι_{s+1}(x) ≡ ι_s(x)^P mod p`, and `w ∈ R` with `w^2 = p`. -/
structure TwistingData (N : ℕ) (W R : Type*) [CommRing W] [IsLocalRing W] [CommRing R] where
  p : ℕ
  o₀ : ℕ
  ι : ZMod N → W →+* R
  isEven : ZMod N → Bool
  w : R
  prime : p.Prime
  five_le_P : 5 ≤ p ^ o₀
  w_sq : w ^ 2 = p
  frobenius_congr : ∀ s x, (p : R) ∣ ι (s + 1) x - ι s x ^ p ^ o₀
  isEven_succ : ∀ s, isEven (s + 1) = !isEven s
  card_residueField : Nat.card (ResidueField W) = (p ^ o₀) ^ N

namespace TwistingData

variable {N k : ℕ} {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R]

abbrev P (T : TwistingData N W R) : ℕ := T.p ^ T.o₀
abbrev q (T : TwistingData N W R) : ℕ := T.P ^ N

lemma one_lt_P (T : TwistingData N W R) : (1 : ℝ) < T.P :=
  mod_cast (lt_of_lt_of_le (by norm_num) T.five_le_P)

lemma one_lt_q [NeZero N] (T : TwistingData N W R) : (1 : ℝ) < T.q := by
  have hP : 1 < T.P := lt_of_lt_of_le (by norm_num) T.five_le_P
  exact mod_cast one_lt_pow₀ hP (NeZero.ne N)

lemma frobenius_pow_congr (T : TwistingData N W R) (s : ZMod N) (n : ℕ) (x : W) :
    (T.p : R) ∣ T.ι (s + n) x - T.ι s x ^ T.P ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := T.frobenius_congr (s + n) x
    have h2 : (T.p : R) ∣ (T.ι (s + n) x) ^ T.P - (T.ι s x ^ T.P ^ n) ^ T.P :=
      dvd_trans ih (sub_dvd_pow_sub_pow _ _ T.P)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, pow_succ, pow_mul]
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this

lemma five_mul_P_pow_le_q [NeZero N] (T : TwistingData N W R) (s : ZMod N) :
    5 * T.P ^ s.val ≤ T.q := by
  have hlt : s.val + 1 ≤ N := ZMod.val_lt s
  calc 5 * T.P ^ s.val ≤ T.P * T.P ^ s.val := Nat.mul_le_mul_right _ T.five_le_P
    _ = T.P ^ (s.val + 1) := (pow_succ' _ _).symm
    _ ≤ T.P ^ N := Nat.pow_le_pow_right (by linarith [T.five_le_P]) hlt

/-- For indices `a, a'` and letter `s`, `(a', s)` if `s` is even and `(a, s)` if `s` is odd. -/
@[simp] def rootVar (T : TwistingData N W R) (a a' : Fin k) (s : ZMod N) : Fin k × ZMod N :=
  (if T.isEven s then a' else a, s)

lemma rootVar_ne_swap (T : TwistingData N W R) {a a' : Fin k} (ha : a ≠ a') (s t : ZMod N) :
    T.rootVar a a' s ≠ T.rootVar a' a t := by
  intro h
  have hs : s = t := congrArg Prod.snd h
  subst hs
  have hf := congrArg Prod.fst h
  simp only [rootVar] at hf
  split_ifs at hf
  · exact ha hf.symm
  · exact ha hf

/-- The action of `g : GL (Fin k) W` at letter `s` via `ι_s(g)` (even) or `ι_s((g⁻¹)ᵀ)` (odd). -/
def letterMatrix (T : TwistingData N W R) (s : ZMod N) (g : GL (Fin k) W) :
    Matrix (Fin k) (Fin k) R :=
  (if T.isEven s then (g : Matrix (Fin k) (Fin k) W) else (g⁻¹ : Matrix (Fin k) (Fin k) W)ᵀ).map
    (T.ι s)

lemma letterMatrix_one (T : TwistingData N W R) (s : ZMod N) :
    T.letterMatrix s (1 : GL (Fin k) W) = 1 := by
  simp [letterMatrix]

lemma letterMatrix_mul (T : TwistingData N W R) (s : ZMod N) (g h : GL (Fin k) W) :
    T.letterMatrix s (g * h) = T.letterMatrix s g * T.letterMatrix s h := by
  unfold letterMatrix
  split_ifs
  · simp [Units.val_mul, Matrix.map_mul]
  · have hgh : ((g * h)⁻¹ : GL (Fin k) W) = h⁻¹ * g⁻¹ := _root_.mul_inv_rev g h
    rw [hgh, Units.val_mul, Matrix.transpose_mul, Matrix.map_mul]

/-- The diagonal-block matrix `blockDiagonal` over letters `s : ZMod N`. -/
def blockMat [NeZero N] (T : TwistingData N W R) (g : GL (Fin k) W) :
    Matrix (Fin k × ZMod N) (Fin k × ZMod N) R :=
  Matrix.blockDiagonal (fun s ↦ T.letterMatrix s g)

/-- The action of `GL_k(W)` on `R[x_{b, s}]` via `TwistingData.letterMatrix`. -/
def polyAction [NeZero N] (T : TwistingData N W R) (g : GL (Fin k) W) :
    MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) R :=
  linSubst (T.blockMat g)

lemma polyAction_one [NeZero N] (T : TwistingData N W R) (f : MvPolynomial (Fin k × ZMod N) R) :
    T.polyAction 1 f = f := by
  have hb : T.blockMat (1 : GL (Fin k) W) = 1 := by
    ext ⟨b₁, s₁⟩ ⟨b₂, s₂⟩
    simp only [blockMat, Matrix.blockDiagonal_apply, letterMatrix_one, Matrix.one_apply, Prod.ext_iff]
    split_ifs with h <;> simp_all
  rw [polyAction, hb, linSubst_one]

lemma polyAction_mul [NeZero N] (T : TwistingData N W R) (g h : GL (Fin k) W)
    (f : MvPolynomial (Fin k × ZMod N) R) :
    T.polyAction (g * h) f = T.polyAction g (T.polyAction h f) := by
  have hb : T.blockMat (g * h) = T.blockMat g * T.blockMat h := by
    simp only [blockMat, ← Matrix.blockDiagonal_mul]
    congr 1
    ext1 s
    exact T.letterMatrix_mul s g h
  rw [polyAction, hb, linSubst_mul, polyAction, polyAction]

lemma polyAction_X [NeZero N] (T : TwistingData N W R) (g : GL (Fin k) W)
    (z : Fin k × ZMod N) :
    T.polyAction g (X z) = ∑ b : Fin k, C (T.letterMatrix z.2 g b z.1) * X (b, z.2) := by
  rw [polyAction, linSubst_X, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single z.2]
  · simp [blockMat]
  · intro (s : ZMod N) _ hs
    simp [blockMat, Matrix.blockDiagonal_apply, hs.symm]
  · simp

/-- Excess weight at letter `i` along root `(a, a')`. -/
def excessWeight [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (x : Fin k × ZMod N) : ℝ :=
  ((if x = T.rootVar a a' x.2 then (T.P ^ (1 + (x.2 - 1 - i).val) : ℝ) else 0) -
   (if x = T.rootVar a' a x.2 then (T.P ^ (x.2 - i).val : ℝ) else 0)) / T.q

lemma one_add_val_sub_one_sub [NeZero N] (s i : ZMod N) :
    1 + (s - 1 - i).val = if s = i then N else (s - i).val := by
  by_cases h : s = i
  · subst h
    cases N with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n =>
      have : (-1 : ZMod (n + 1)).val = n := ZMod.val_neg_one n
      simp [sub_self, this]
      omega
  · have hne : s - i ≠ 0 := sub_ne_zero.mpr h
    have hpos : 0 < (s - i).val := ZMod.val_pos.mpr hne
    have hsub : s - 1 - i = (s - i) - 1 := by ring
    rw [hsub]
    have hval : ((s - i) - 1).val = (s - i).val - 1 := by
      haveI : Fact (1 < N) := ⟨by
        by_contra hle
        have : N = 1 := by have := NeZero.pos N; omega
        subst this
        exact hne (Subsingleton.elim _ _)⟩
      have h1le : (1 : ZMod N).val ≤ (s - i).val := by
        rw [ZMod.val_one]
        exact hpos
      rw [ZMod.val_sub h1le, ZMod.val_one]
    simp [h, hval]
    omega

/-! ### Construction of the auxiliary univariate polynomial `auxPoly` -/

/-- Variable merge map: identifies `Y_i = rootVar a a' i` with `X_i = rootVar a' a i`. -/
def mergeVar [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (z : Fin k × ZMod N) : Fin k × ZMod N :=
  if z = T.rootVar a a' i then T.rootVar a' a i else z

/-- Variable swap map along root `(a, a')`. -/
def swapVar (a a' : Fin k) (z : Fin k × ZMod N) : Fin k × ZMod N :=
  (Equiv.swap a a' z.1, z.2)

@[simp] lemma swapVar_snd (a a' : Fin k) (z : Fin k × ZMod N) :
    (swapVar a a' z).2 = z.2 := rfl

lemma swapVar_rootVar_left (T : TwistingData N W R) (a a' : Fin k) (s : ZMod N) :
    swapVar a a' (T.rootVar a a' s) = T.rootVar a' a s := by
  simp only [swapVar, rootVar]
  split_ifs <;> simp

lemma swapVar_rootVar_right (T : TwistingData N W R) (a a' : Fin k) (s : ZMod N) :
    swapVar a a' (T.rootVar a' a s) = T.rootVar a a' s := by
  simp only [swapVar, rootVar]
  split_ifs <;> simp

@[simp] lemma swapVar_involutive (a a' : Fin k) (z : Fin k × ZMod N) :
    swapVar a a' (swapVar a a' z) = z := by
  simp [swapVar]

/-- Pole-order weights `m_z`: `P^{(s - i) mod N} * q` at `X_s = rootVar a' a s`, `0` elsewhere. -/
def poleWt [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (z : Fin k × ZMod N) : ℕ :=
  if z = T.rootVar a' a z.2 then T.P ^ (z.2 - i).val * T.q else 0

/-- Zero-order weights `e_z`: `P^{1 + (s - 1 - i) mod N}` at `Y_s = rootVar a a' s`, `0` elsewhere. -/
def zeroWt [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (z : Fin k × ZMod N) : ℕ :=
  if z = T.rootVar a a' z.2 then T.P ^ (1 + (z.2 - 1 - i).val) else 0

/-- Main substitution `χ : z ↦ t^{m_z} X_{merge(z)}` into `(R[t])[x_{b, s}]`. -/
def mainSubst [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (z : Fin k × ZMod N) : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
  monomial (single (T.mergeVar i a a' z) 1) (monomial (single () (T.poleWt i a a' z)) (1 : R))

/-- Sign `ε_z` at `Y_s = rootVar a a' s`: `-1` if `s` has the parity of `i`, `+1` otherwise; `0` off `Y_s`. -/
def rootSign (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k) (z : Fin k × ZMod N) : ℤ :=
  if z = T.rootVar a a' z.2 then (if T.isEven z.2 = T.isEven i then -1 else 1) else 0

/-- Cross substitution `η` coupling adjacent letters `s ≠ i` with Frobenius powers `e(σ z)`. -/
def crossSubst [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (z : Fin k × ZMod N) : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
  let σz := swapVar a a' z
  let coeff : R := if z.2 = i then 0 else ((T.rootSign i a a' z + T.rootSign i a a' σz : ℤ) : R)
  monomial (single σz 1) (monomial (single () (T.zeroWt i a a' σz)) coeff)

/-- Univariate coefficient extraction at `mapDomain (mergeVar i a a') α`. -/
def mergedCoeff [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (α : Fin k × ZMod N →₀ ℕ) (p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    Polynomial R :=
  MvPolynomial.uniqueAlgEquiv R Unit (p.coeff (mapDomain (T.mergeVar i a a') α))

/-- **The core auxiliary polynomial `Φ(t) ∈ (R / (w^(l+1)))[t]`** extracted from
`(aeval (χ - η) f)` at the merged monomial `mapDomain (mergeVar i a a') α`, reduced modulo `w^(l+1)`. -/
def auxPoly [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (f : MvPolynomial (Fin k × ZMod N) R) (α : Fin k × ZMod N →₀ ℕ) (l : ℕ) :
    Polynomial (R ⧸ Ideal.span {T.w ^ (l + 1)}) :=
  let p := aeval (fun z ↦ T.mainSubst i a a' z - T.crossSubst i a a' z) f
  (T.mergedCoeff i a a' α p).map (Ideal.Quotient.mk (Ideal.span {T.w ^ (l + 1)}))

/-! ### Key helper lemmas for `auxPoly` and `TwistingData.root_lemma` -/

lemma add_pow_prime_pow_dvd {R₀ : Type*} [CommRing R₀] {p : ℕ} (hp : p.Prime)
    (a b : R₀) (n : ℕ) :
    (p : R₀) ∣ (a + b) ^ (p ^ n) - a ^ (p ^ n) - b ^ (p ^ n) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hp_base : ∀ x y : R₀, (p : R₀) ∣ (x + y) ^ p - x ^ p - y ^ p := fun x y ↦ by
      haveI : Fact p.Prime := ⟨hp⟩
      have hchar : ((x + y : R₀) ^ p - x ^ p - y ^ p) =
          ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R₀) * x ^ k * y ^ (p - k) := by
        rw [add_pow]
        have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
          have := hp.pos; omega
        have h0p : (0 : ℕ) ≠ p := hp.ne_zero.symm
        rw [hsplit, Finset.sum_insert (by simp [h0p]), Finset.sum_insert (by simp)]
        simp only [pow_zero, one_mul, mul_one, tsub_zero, Nat.sub_self, Nat.choose_zero_right,
          Nat.choose_self, Nat.cast_one]
        ring_nf
      rw [hchar]
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self (Finset.mem_Ioo.1 hk).1.ne' (Finset.mem_Ioo.1 hk).2
      rcases hdvd with ⟨c, hc⟩
      rw [hc, Nat.cast_mul]
      exact ⟨c * x ^ k * y ^ (p - k), by ring⟩
    rw [_root_.pow_succ']
    have hpow : (a + b) ^ (p * p ^ n) = ((a + b) ^ (p ^ n)) ^ p := by rw [pow_mul']
    have ha : a ^ (p * p ^ n) = (a ^ (p ^ n)) ^ p := by rw [pow_mul']
    have hb : b ^ (p * p ^ n) = (b ^ (p ^ n)) ^ p := by rw [pow_mul']
    rw [hpow, ha, hb]
    rcases ih a b with ⟨c, hc⟩
    have heq : (a + b) ^ (p ^ n) = (a ^ (p ^ n) + b ^ (p ^ n)) + (p : R₀) * c := by
      linear_combination hc
    rw [heq]
    have h1 := hp_base (a ^ (p ^ n) + b ^ (p ^ n)) ((p : R₀) * c)
    have h2 : (p : R₀) ∣ ((p : R₀) * c) ^ p := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne_zero) _
    have h3 := hp_base (a ^ (p ^ n)) (b ^ (p ^ n))
    have hsum : ((a ^ (p ^ n) + b ^ (p ^ n)) + (p : R₀) * c) ^ p -
        (a ^ (p ^ n)) ^ p - (b ^ (p ^ n)) ^ p =
        (((a ^ (p ^ n) + b ^ (p ^ n) + (p : R₀) * c) ^ p -
          (a ^ (p ^ n) + b ^ (p ^ n)) ^ p - ((p : R₀) * c) ^ p) +
        ((p : R₀) * c) ^ p) +
        ((a ^ (p ^ n) + b ^ (p ^ n)) ^ p - (a ^ (p ^ n)) ^ p - (b ^ (p ^ n)) ^ p) := by ring
    rw [hsum]
    exact dvd_add (dvd_add h1 h2) h3

/-- Self-inverse permutation matrix swapping `a` and `a'` in `GL (Fin k) W₀`. -/
def swapGL (W₀ : Type*) [CommRing W₀] {k : ℕ} (a a' : Fin k) : GL (Fin k) W₀ :=
  let M : Matrix (Fin k) (Fin k) W₀ := Matrix.of fun i j ↦ if i = Equiv.swap a a' j then 1 else 0
  have hM : M * M = 1 := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap a a' i)]
    · simp only [Equiv.swap_apply_self, ↓reduceIte, one_mul, Equiv.swap_apply_eq_iff, eq_comm]
    · intro t _ ht
      simp [show i ≠ Equiv.swap a a' t from fun h ↦ ht (by
        have := congrArg (Equiv.swap a a') h; simpa using this.symm)]
    · simp
  ⟨M, M, hM, hM⟩

@[simp] lemma swapGL_apply {W₀ : Type*} [CommRing W₀] {k : ℕ} (a a' i j : Fin k) :
    (swapGL W₀ a a' : Matrix (Fin k) (Fin k) W₀) i j = if i = Equiv.swap a a' j then 1 else 0 := rfl

lemma swap_mul_transvection_apply {W₀ : Type*} [CommRing W₀] {k : ℕ} {a a' : Fin k}
    (ha : a ≠ a') (x : W₀) (b c : Fin k) :
    ((swapGL W₀ a a').1 * transvection a a' x) b c =
      (if b = Equiv.swap a a' c then 1 else 0) +
      (if b = a' ∧ c = a' then x else 0) := by
  rw [Matrix.mul_apply]
  simp only [swapGL_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single (Equiv.swap a a' b)]
  · by_cases hbc : b = Equiv.swap a a' c
    · subst hbc
      simp only [Equiv.swap_apply_self, ↓reduceIte, Equiv.apply_symm_apply]
      by_cases hca : c = a'
      · subst hca; simp [Equiv.swap_apply_right, ha.symm]
      · simp [hca]
    · have hneq : Equiv.swap a a' b ≠ c := fun h ↦ hbc (by simpa [h] using (Equiv.swap_apply_self a a' b).symm)
      simp only [hbc, ↓reduceIte, hneq, zero_add]
      by_cases hba : Equiv.swap a a' b = a
      · have hb : b = a' := by
          have := congrArg (Equiv.swap a a') hba
          simpa using this
        subst hb
        by_cases hca : c = a'
        · subst hca; simp [Equiv.swap_apply_right, ha.symm]
        · simp [hca]
      · simp [hba, show ¬(b = a' ∧ c = a') by
          rintro ⟨rfl, rfl⟩; exact hba (Equiv.swap_apply_right a a')]
  · intro t _ ht
    have hneq : b ≠ Equiv.swap a a' t := fun h ↦ ht (by
      have := congrArg (Equiv.swap a a') h
      simpa using this.symm)
    simp [hneq]
  · simp

lemma swapGL_transvection_mem_levi {W₀ : Type*} [CommRing W₀] {k : ℕ} {a a' : Fin k}
    (ha : a ≠ a') (τ : Fin k → ℕ) (hτ : τ a = τ a') (x : W₀) :
    swapGL W₀ a a' * transvectionGL ha x ∈ levi W₀ τ := by
  rw [mem_levi]
  intro b c hbc
  change ((swapGL W₀ a a').1 * transvection a a' x) b c = 0
  rw [swap_mul_transvection_apply ha x b c]
  have h1 : b ≠ Equiv.swap a a' c := by
    intro h
    subst h
    apply hbc
    rcases eq_or_ne c a with rfl | hca
    · simpa using hτ.symm
    · rcases eq_or_ne c a' with rfl | hca'
      · simpa using hτ
      · simp [Equiv.swap_apply_of_ne_of_ne hca hca']
  have h2 : ¬(b = a' ∧ c = a') := by
    rintro ⟨rfl, rfl⟩
    exact hbc rfl
  simp [h1, h2]

lemma polyAction_swapTransvection [NeZero N] (T : TwistingData N W R) {a a' : Fin k}
    (ha : a ≠ a') (i : ZMod N) (r : W) (z : Fin k × ZMod N) :
    let g := swapGL W a a' * transvectionGL ha (if T.isEven i then -r else r)
    T.polyAction g (X z) =
      X (swapVar a a' z) + C ((T.rootSign i a a' z : R) * T.ι z.2 r) * X z := by
  intro g
  rw [T.polyAction_X]
  let x : W := if T.isEven i then -r else r
  have hM : ∀ b : Fin k,
      T.letterMatrix z.2 g b z.1 =
      (if b = Equiv.swap a a' z.1 then 1 else 0) +
      (if b = z.1 then (T.rootSign i a a' z : R) * T.ι z.2 r else 0) := by
    intro b
    unfold letterMatrix
    split_ifs with heven
    · have hgval : (g : Matrix (Fin k) (Fin k) W) =
          (swapGL W a a').1 * transvection a a' x := rfl
      rw [Matrix.map_apply, hgval, swap_mul_transvection_apply ha x b z.1, map_add]
      congr 1
      · split_ifs <;> simp
      · by_cases hbz : b = z.1 <;> by_cases hz : z.1 = a'
        · subst hbz; subst hz
          simp only [↓reduceIte, rootSign, rootVar, heven, Prod.ext_iff, and_true]
          by_cases hi : T.isEven i = true
          · simp [x, hi, map_neg]
          · simp [x, hi]
        · have : ¬(b = a' ∧ z.1 = a') := by tauto
          simp [hbz, this, rootSign, rootVar, heven, hz]
        · have : ¬(b = a' ∧ z.1 = a') := by tauto
          simp [hbz, this]
        · have : ¬(b = a' ∧ z.1 = a') := by tauto
          simp [hbz, this]
    · have hswap_inv : (swapGL W a a' : GL (Fin k) W)⁻¹ = swapGL W a a' := rfl
      have hg_inv_t : ((g⁻¹ : GL (Fin k) W) : Matrix (Fin k) (Fin k) W)ᵀ =
          (swapGL W a a').1 * transvection a' a (-x) := by
        have h1 : (g⁻¹ : GL (Fin k) W) = transvectionGL ha (-x) * swapGL W a a' := by
          change (swapGL W a a' * transvectionGL ha x)⁻¹ = _
          rw [mul_inv_rev, hswap_inv]
          rfl
        rw [h1, Units.val_mul, Matrix.transpose_mul]
        have hswap_t : (swapGL W a a').1ᵀ = (swapGL W a a').1 := by
          ext p q
          simp [swapGL_apply, Equiv.swap_apply_eq_iff, eq_comm]
        have htr_t : (transvection a a' (-x))ᵀ = transvection a' a (-x) := by
          ext p q
          simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
        rw [hswap_t, htr_t]
      rw [Matrix.map_apply, hg_inv_t, swap_mul_transvection_apply ha.symm (-x) b z.1, map_add]
      congr 1
      · simp only [Equiv.swap_comm]
        split_ifs <;> simp
      · by_cases hbz : b = z.1 <;> by_cases hz : z.1 = a
        · subst hbz; subst hz
          simp only [↓reduceIte, rootSign, rootVar, heven, Bool.false_eq_true, Prod.ext_iff, and_true]
          by_cases hi : T.isEven i = true
          · simp [x, hi, map_neg]
          · simp [x, hi, map_neg]
        · have : ¬(b = a ∧ z.1 = a) := by tauto
          simp [hbz, this, rootSign, rootVar, heven, hz]
        · have : ¬(b = a ∧ z.1 = a) := by tauto
          simp [hbz, this]
        · have : ¬(b = a ∧ z.1 = a) := by tauto
          simp [hbz, this]
  simp_rw [hM, map_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (Equiv.swap a a' z.1) (fun b _ hb ↦ by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single z.1 (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp [swapVar]

/-- Shift `t ↦ t + x` in the coefficients of `MvPolynomial σ (MvPolynomial Unit R)`. -/
def shiftCoeff (σ : Type*) (x : R) :
    MvPolynomial σ (MvPolynomial Unit R) →ₐ[R] MvPolynomial σ (MvPolynomial Unit R) :=
  mapAlgHom (((MvPolynomial.uniqueAlgEquiv R Unit).arrowCongr
    (MvPolynomial.uniqueAlgEquiv R Unit)).symm (Polynomial.taylorAlgHom x))

lemma shiftCoeff_monomial (σ : Type*) (x : R) (α : σ →₀ ℕ) (p : MvPolynomial Unit R) :
    shiftCoeff σ x (monomial α p) =
      monomial α ((MvPolynomial.uniqueAlgEquiv R Unit).symm
        (Polynomial.taylor x (MvPolynomial.uniqueAlgEquiv R Unit p))) := by
  simp [shiftCoeff, mapAlgHom]

lemma mergedCoeff_shiftCoeff [NeZero N] (T : TwistingData N W R) (i : ZMod N) (a a' : Fin k)
    (α : Fin k × ZMod N →₀ ℕ) (x : R) (p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    T.mergedCoeff i a a' α (shiftCoeff (Fin k × ZMod N) x p) =
      (T.mergedCoeff i a a' α p).taylor x := by
  simpa [mergedCoeff, shiftCoeff, coeff_map] using
    (MvPolynomial.uniqueAlgEquiv R Unit).apply_symm_apply
      ((T.mergedCoeff i a a' α p).taylor x)

/-- Error in Frobenius shift `(t + ι_i(r))^(P^n) - t^(P^n) - ι_{i+n}(r)`. -/
def frobErr (T : TwistingData N W R) (i : ZMod N) (r : W) (n : ℕ) : MvPolynomial Unit R :=
  (X () + C (T.ι i r)) ^ T.P ^ n - X () ^ T.P ^ n - C (T.ι (i + n) r)

lemma p_dvd_frobErr (T : TwistingData N W R) (i : ZMod N) (r : W) (n : ℕ) :
    (C (T.p : R) : MvPolynomial Unit R) ∣ T.frobErr i r n := by
  unfold frobErr
  have h1 : (C (T.p : R) : MvPolynomial Unit R) ∣
      (X () + C (T.ι i r)) ^ T.P ^ n - X () ^ T.P ^ n - (C (T.ι i r)) ^ T.P ^ n := by
    have := add_pow_prime_pow_dvd T.prime (X () : MvPolynomial Unit R) (C (T.ι i r)) (T.o₀ * n)
    simpa [P, pow_mul, C_eq_natCast] using this
  have h2 : (C (T.p : R) : MvPolynomial Unit R) ∣ C (T.ι (i + n) r) - (C (T.ι i r)) ^ T.P ^ n := by
    simpa [← map_pow] using map_dvd C (T.frobenius_pow_congr i n r)
  have hsub := dvd_sub h1 h2
  have heq : ((X () + C (T.ι i r)) ^ T.P ^ n - X () ^ T.P ^ n - (C (T.ι i r)) ^ T.P ^ n) -
      (C (T.ι (i + n) r) - (C (T.ι i r)) ^ T.P ^ n) =
      (X () + C (T.ι i r)) ^ T.P ^ n - X () ^ T.P ^ n - C (T.ι (i + n) r) := by ring
  rwa [heq] at hsub

lemma frobErr_mul_X_mem [NeZero N] (T : TwistingData N W R)
    {c : Fin k × ZMod N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (v : Fin k × ZMod N → ℕ)
    (z : Fin k × ZMod N) (i : ZMod N) (r : W) (n : ℕ) :
    monomial (single z 1) (T.frobErr i r n) ∈
      gaussFiltration (gaussFiltration (adicFiltration T.w) fun _ : Unit ↦ ρ)
        (fun y ↦ c y - v y * ρ) (c z - v z * ρ + 2) := by
  refine monomial_mem_gaussFiltration fun β ↦ ?_
  have hdvd : T.w ^ 2 ∣ (T.frobErr i r n).coeff β := by
    rw [T.w_sq]
    rcases T.p_dvd_frobErr i r n with ⟨q, hq⟩
    rw [hq, C_mul']
    exact ⟨q.coeff β, by simp [coeff_smul, smul_eq_mul]⟩
  rw [mem_adicFiltration_iff]
  refine (pow_dvd_pow T.w ?_).trans hdvd
  rw [Nat.ceil_le]
  have hwt : 0 ≤ Finsupp.weight (fun _ : Unit ↦ ρ) β := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (by positivity) hρ
  rw [Finsupp.weight_single]
  linarith

lemma shiftCoeff_taylor_monomial_one (x : R) (n : ℕ) :
    ((MvPolynomial.uniqueAlgEquiv R Unit).symm
      (Polynomial.taylor x (MvPolynomial.uniqueAlgEquiv R Unit (monomial (single () n) (1 : R))))) =
      (X () + C x) ^ n := by
  have h1 : MvPolynomial.uniqueAlgEquiv R Unit (monomial (single () n) (1 : R)) = Polynomial.X ^ n := by
    simp [MvPolynomial.uniqueAlgEquiv, Polynomial.X_pow_eq_monomial]
  rw [h1, map_pow, Polynomial.taylor_X]
  simp [MvPolynomial.uniqueAlgEquiv, Polynomial.X_add_C]

lemma shiftCoeff_taylor_C (x r : R) :
    ((MvPolynomial.uniqueAlgEquiv R Unit).symm
      (Polynomial.taylor x (MvPolynomial.uniqueAlgEquiv R Unit (C r)))) = C r := by
  simp [MvPolynomial.uniqueAlgEquiv]

lemma shiftCoeff_psi_swapTransvection_X [NeZero N] (T : TwistingData N W R) {a a' : Fin k}
    (ha : a ≠ a') (i : ZMod N) (r : W) (z : Fin k × ZMod N) :
    let χη := fun w ↦ T.mainSubst i a a' w - T.crossSubst i a a' w
    let g := swapGL W a a' * transvectionGL ha (if T.isEven i then -r else r)
    shiftCoeff (Fin k × ZMod N) (T.ι i r) (aeval χη (T.polyAction g (X z))) -
      χη (swapVar a a' z) =
    monomial (single (swapVar a a' z) 1)
      (if z = T.rootVar a a' z.2 then T.frobErr i r (N + (z.2 - i).val) else 0) -
    ((T.rootSign i a a' z : ℤ) •
      monomial (single z 1) (T.frobErr i r (z.2 - i).val)) := by
  intro χη g
  rw [T.polyAction_swapTransvection ha i r z, map_add, map_mul, aeval_X, aeval_X, algHom_C]
  rw [map_add, map_mul, AlgHom.commutes]
  have h_inv_shift : ∀ (m : Fin k × ZMod N) (c : R),
      shiftCoeff (Fin k × ZMod N) (T.ι i r) (monomial (single m 1) (C c)) =
      monomial (single m 1) (C c) := by
    intro m c
    rw [shiftCoeff_monomial, shiftCoeff_taylor_C]
  have h_one_shift : ∀ (m : Fin k × ZMod N),
      shiftCoeff (Fin k × ZMod N) (T.ι i r) (monomial (single m 1) (1 : MvPolynomial Unit R)) =
      monomial (single m 1) 1 := by
    intro m
    simpa using h_inv_shift m 1
  have h_pow_shift : ∀ (m : Fin k × ZMod N) (n : ℕ),
      shiftCoeff (Fin k × ZMod N) (T.ι i r) (monomial (single m 1) (monomial (single () n) (1 : R))) =
      monomial (single m 1) ((X () + C (T.ι i r)) ^ n) := by
    intro m n
    rw [shiftCoeff_monomial, shiftCoeff_taylor_monomial_one]
  by_cases hYi : z = T.rootVar a a' i
  · subst hYi
    have hσ : swapVar a a' (T.rootVar a a' i) = T.rootVar a' a i := T.swapVar_rootVar_left a a' i
    have hne : T.rootVar a' a i ≠ T.rootVar a a' i := (T.rootVar_ne_swap ha i i).symm
    have h1 : χη (T.rootVar a' a i) =
        monomial (single (T.rootVar a' a i) 1) (monomial (single () T.q) (1 : R)) := by
      simp [χη, mainSubst, crossSubst, mergeVar, poleWt, hne]
    have h2 : χη (T.rootVar a a' i) = monomial (single (T.rootVar a' a i) 1) (1 : MvPolynomial Unit R) := by
      simp [χη, mainSubst, crossSubst, mergeVar, poleWt, T.rootVar_ne_swap ha]
    have hsign : T.rootSign i a a' (T.rootVar a a' i) = -1 := by simp [rootSign]
    rw [hσ, h1, h2, hsign]
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, rootVar, sub_self, ZMod.val_zero,
      frobErr, pow_zero, pow_one, add_sub_cancel_left, smul_zero, sub_zero, ↓reduceIte]
    rw [h_pow_shift, h_one_shift]
    have hq_eq : T.q = T.P ^ (N + 0) := by simp [q]
    have hi_eq : (i + ↑(N + 0) : ZMod N) = i := by simp
    have h_alg : (algebraMap R (MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R))) (-T.ι i r) =
        C (-C (T.ι i r)) := rfl
    rw [h_alg, C_mul_monomial, mul_one, ← monomial_add, ← monomial_sub, hq_eq, hi_eq]
    congr 1
    ring
  · by_cases hXi : z = T.rootVar a' a i
    · subst hXi
      have hσ : swapVar a a' (T.rootVar a' a i) = T.rootVar a a' i := T.swapVar_rootVar_right a a' i
      have hsign : T.rootSign i a a' (T.rootVar a' a i) = 0 := by
        simp [rootSign, (T.rootVar_ne_swap ha i i).symm]
      have hne : T.rootVar a a' i ≠ T.rootVar a' a i := T.rootVar_ne_swap ha i i
      have h1 : χη (T.rootVar a a' i) = monomial (single (T.rootVar a' a i) 1) (1 : MvPolynomial Unit R) := by
        simp [χη, mainSubst, crossSubst, mergeVar, poleWt]
      rw [hσ, h1, hsign]
      simp only [Int.cast_zero, zero_mul, map_zero, zero_mul, add_zero, h_one_shift, sub_self,
        if_neg hne.symm, monomial_zero, zero_smul, sub_zero]
    · by_cases hY : z = T.rootVar a a' z.2
      · have hs_ne : z.2 ≠ i := by
          intro heq; apply hYi; rw [hY, heq]
        have hσ : swapVar a a' z = T.rootVar a' a z.2 := by rw [hY, T.swapVar_rootVar_left]
        have hσ_ne_Yi : swapVar a a' z ≠ T.rootVar a a' i := by
          rw [hσ]; exact (T.rootVar_ne_swap ha i z.2).symm
        have h_ne_Yi : z ≠ T.rootVar a a' i := hYi
        have hsignσ : T.rootSign i a a' (swapVar a a' z) = 0 := by
          simp [rootSign, hσ, (T.rootVar_ne_swap ha z.2 z.2).symm]
        let ε : ℤ := T.rootSign i a a' z
        have hε_sq : (ε : R) * (ε : R) = 1 := by
          have : ε = -1 ∨ ε = 1 := by
            simp only [ε, rootSign, hY, ↓reduceIte]
            split_ifs <;> [left; right] <;> rfl
          rcases this with h | h <;> simp [h]
        have h1 : χη (swapVar a a' z) =
            monomial (single (swapVar a a' z) 1) (monomial (single () (T.P ^ (z.2 - i).val * T.q)) (1 : R)) -
            monomial (single z 1) (monomial (single () (T.P ^ (z.2 - i).val)) (ε : R)) := by
          simp only [χη, mainSubst, crossSubst, mergeVar, if_neg hσ_ne_Yi, poleWt, if_pos hσ,
            swapVar_snd, if_neg hs_ne, swapVar_involutive, zeroWt, if_pos hY,
            T.one_add_val_sub_one_sub z.2 i, hsignσ, add_zero, ε]
        have h2 : χη z =
            monomial (single z 1) (1 : MvPolynomial Unit R) -
            monomial (single (swapVar a a' z) 1) (C (ε : R)) := by
          simp only [χη, mainSubst, crossSubst, mergeVar, if_neg h_ne_Yi, poleWt, hY,
            if_neg (T.rootVar_ne_swap ha z.2 z.2), if_neg hs_ne, zeroWt, hσ,
            if_neg (T.rootVar_ne_swap ha z.2 z.2).symm, hsignσ, add_zero, ε, monomial_zero']
          rfl
        rw [h1, h2, map_sub, map_sub, h_pow_shift, h_one_shift, h_inv_shift]
        have h_pow_shift_eps :
            shiftCoeff (Fin k × ZMod N) (T.ι i r)
              (monomial (single z 1) (monomial (single () (T.P ^ (z.2 - i).val)) (ε : R))) =
            monomial (single z 1) ((ε : R) • (X () + C (T.ι i r)) ^ T.P ^ (z.2 - i).val) := by
          rw [shiftCoeff_monomial]
          have hpol : MvPolynomial.uniqueAlgEquiv R Unit
              (monomial (single () (T.P ^ (z.2 - i).val)) (ε : R)) =
              (ε : R) • Polynomial.X ^ T.P ^ (z.2 - i).val := by
            simp [MvPolynomial.uniqueAlgEquiv, Polynomial.X_pow_eq_monomial, smul_monomial]
          rw [hpol, map_smul, map_pow, Polynomial.taylor_X]
          simp [MvPolynomial.uniqueAlgEquiv, Polynomial.X_add_C, smul_eq_C_mul]
        rw [h_pow_shift_eps]
        have hi1 : (i + ↑(N + (z.2 - i).val) : ZMod N) = z.2 := by
          push_cast; simp
        have hi2 : (i + ↑(z.2 - i).val : ZMod N) = z.2 := by
          rw [ZMod.natCast_zmod_val]; ring
        have hP_add : T.P ^ (z.2 - i).val * T.q = T.P ^ (N + (z.2 - i).val) := by
          rw [q, pow_add, mul_comm]
        rw [if_pos hY]
        simp only [frobErr, ← hP_add, hi1, hi2]
        have hC_alg : (algebraMap R (MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)))
            ((ε : R) * T.ι z.2 r) = C (C ((ε : R) * T.ι z.2 r)) := rfl
        rw [hC_alg, mul_sub, C_mul_monomial, C_mul_monomial, mul_one]
        have h_eps_mul : C ((ε : R) * T.ι z.2 r) * C (ε : R) = C (T.ι z.2 r) := by
          rw [← map_mul]
          congr 1
          calc (ε : R) * T.ι z.2 r * (ε : R) = ((ε : R) * (ε : R)) * T.ι z.2 r := by ring
            _ = 1 * T.ι z.2 r := by rw [hε_sq]
            _ = T.ι z.2 r := one_mul _
        have h_smul_mon : (ε : ℤ) • monomial (single z 1) ((X () + C (T.ι i r)) ^ T.P ^ (z.2 - i).val -
            monomial (single () (T.P ^ (z.2 - i).val)) (1 : R) - C (T.ι z.2 r)) =
            monomial (single z 1) ((ε : R) • ((X () + C (T.ι i r)) ^ T.P ^ (z.2 - i).val -
              monomial (single () (T.P ^ (z.2 - i).val)) (1 : R) - C (T.ι z.2 r))) := by
          simp [zsmul_eq_mul, smul_monomial, smul_eq_mul]
        have h_mon_eps : monomial (single z 1) (monomial (single () (T.P ^ (z.2 - i).val)) (ε : R)) =
            monomial (single z 1) ((ε : R) • monomial (single () (T.P ^ (z.2 - i).val)) (1 : R)) := by
          simp [smul_monomial, smul_eq_mul]
        rw [h_eps_mul, h_smul_mon, h_mon_eps]
        simp only [smul_sub, ← monomial_sub, ← monomial_add, C_mul']
        have h_cz : monomial (single z 1) (C ((ε : R) * T.ι z.2 r)) =
            monomial (single z 1) ((ε : R) • C (T.ι z.2 r)) := by
          simp [smul_eq_mul, C_mul]
        rw [h_cz]
        abel_nf
      · by_cases hX : z = T.rootVar a' a z.2
        · have hs_ne : z.2 ≠ i := by
            intro heq; apply hXi; rw [hX, heq]
          have hσ : swapVar a a' z = T.rootVar a a' z.2 := by rw [hX, T.swapVar_rootVar_right]
          have hσ_ne_Yi : swapVar a a' z ≠ T.rootVar a a' i := by
            intro heq; apply hs_ne; exact congrArg Prod.snd heq
          have hsign : T.rootSign i a a' z = 0 := by
            simp [rootSign, hX, (T.rootVar_ne_swap ha z.2 z.2).symm]
          have hsignσ : T.rootSign i a a' (swapVar a a' z) =
              if T.isEven z.2 = T.isEven i then -1 else 1 := by
            simp [rootSign, hσ]
          have h1 : χη (swapVar a a' z) =
              monomial (single (swapVar a a' z) 1) (1 : MvPolynomial Unit R) -
              monomial (single z 1) (C ((T.rootSign i a a' (swapVar a a' z) : ℤ) : R)) := by
            simp only [χη, mainSubst, crossSubst, mergeVar, if_neg hσ_ne_Yi, poleWt, hσ,
              if_neg (T.rootVar_ne_swap ha z.2 z.2), swapVar_snd, if_neg hs_ne,
              swapVar_involutive, zeroWt, if_neg (T.rootVar_ne_swap ha z.2 z.2).symm, hsign,
              zero_add, monomial_zero']
            rfl
          rw [h1, hsign]
          simp only [Int.cast_zero, zero_mul, map_zero, zero_mul, add_zero, map_sub,
            h_one_shift, h_inv_shift, sub_self, if_neg hY, zero_smul, sub_zero, monomial_zero]
        · have hσ : swapVar a a' z = z := by
            have hz1 : z.1 ≠ a := fun h ↦ by
              by_cases hev : T.isEven z.2
              · exact hX (Prod.ext (by simp [hev, h]) rfl)
              · exact hY (Prod.ext (by simp [hev, h]) rfl)
            have hz2 : z.1 ≠ a' := fun h ↦ by
              by_cases hev : T.isEven z.2
              · exact hY (Prod.ext (by simp [hev, h]) rfl)
              · exact hX (Prod.ext (by simp [hev, h]) rfl)
            simp [swapVar, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
          have hne_Yi : z ≠ T.rootVar a a' i := fun h ↦ hY (by rw [h]; rfl)
          have hsign : T.rootSign i a a' z = 0 := by simp [rootSign, hY]
          have h1 : χη z = monomial (single z 1) (1 : MvPolynomial Unit R) := by
            simp only [χη, mainSubst, crossSubst, mergeVar, if_neg hne_Yi, poleWt, if_neg hX, hσ,
              hsign, add_zero, if_t_t, Int.cast_zero, monomial_zero, sub_zero, monomial_zero']
            rfl
          rw [hσ, h1, hsign]
          simp only [Int.cast_zero, zero_mul, map_zero, zero_mul, add_zero, h_one_shift,
            sub_self, if_neg hY, zero_smul, sub_zero, monomial_zero]

/-! ### Main Theorem (`TwistingData.root_lemma`) -/

/-- **Root lemma (`TwistingData.root_lemma`).**
Let `T : TwistingData N W R`, `i : ZMod N`, `a ≠ a'`, `τ a = τ a'`, and suppose the variable
weights `c` satisfy `c(u_s) - c(ū_s) ∈ [2/5, 8/5]` for all `s : ZMod N`, where
`u_s = T.rootVar a a' s` and `ū_s = T.rootVar a' a s`.
If every `τ`-Levi translate `T.polyAction g⁻¹ f` (`g ∈ levi W τ`) lies in
`gaussFiltration (adicFiltration T.w) c (l + weight c α)` and `¬ T.w ^ (l + 1) ∣ f.coeff α`,
then `Finsupp.weight (T.excessWeight i a a') α ≤ 0`. -/
theorem root_lemma [NeZero N] (T : TwistingData N W R) (i : ZMod N) {a a' : Fin k} (ha : a ≠ a')
    (τ : Fin k → ℕ) (c : Fin k × ZMod N → ℝ) {f : MvPolynomial (Fin k × ZMod N) R}
    {α : Fin k × ZMod N →₀ ℕ} (l : ℕ)
    (h : ∀ g ∈ levi W τ, T.polyAction g⁻¹ f ∈ gaussFiltration (adicFiltration T.w) c
      (l + Finsupp.weight c α))
    (h0 : ¬ T.w ^ (l + 1) ∣ f.coeff α)
    (hτ : τ a = τ a')
    (hc : ∀ s : ZMod N, c (T.rootVar a a' s) - c (T.rootVar a' a s) ∈ Set.Icc (2 / 5 : ℝ) (8 / 5)) :
    Finsupp.weight (T.excessWeight i a a') α ≤ 0 := by
  let ω : ℝ := (c (T.rootVar a a' i) - c (T.rootVar a' a i)) / T.q
  have hq_pos : (0 : ℝ) < T.q := lt_trans zero_lt_one T.one_lt_q
  have hω_pos : 0 < ω := div_pos (by linarith [(hc i).1]) hq_pos
  have hqω : (T.q : ℝ) * ω = c (T.rootVar a a' i) - c (T.rootVar a' a i) :=
    mul_div_cancel₀ _ hq_pos.ne'
  let G (u : ℝ) (v : Fin k × ZMod N → ℕ) :=
    gaussFiltration (gaussFiltration (adicFiltration T.w) fun _ : Unit ↦ u) (fun z ↦ c z - v z * u)
  let χ : MvPolynomial (Fin k × ZMod N) R →ₐ[R]
      MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) := aeval (T.mainSubst i a a')
  let ψ : MvPolynomial (Fin k × ZMod N) R →ₐ[R]
      MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
    aeval (fun z ↦ T.mainSubst i a a' z - T.crossSubst i a a' z)
  have hf1 : f ∈ gaussFiltration (adicFiltration T.w) c (l + Finsupp.weight c α) := by
    simpa [T.polyAction_one] using h 1 (one_mem _)
  -- Step 1: Filtration estimate at `t = ∞` (weight `-ω` on `t`, `poleWt` on variables)
  have h_inf_main (z : Fin k × ZMod N) :
      χ (X z) ∈ G (-ω) (T.poleWt i a a') (c z) := by
    rw [aeval_X]
    refine monomial_mem_gaussFiltration (monomial_mem_gaussFiltration (mem_adicFiltration_of_nonpos
      fun _ ↦ ?_))
    rw [Finsupp.weight_single, Finsupp.weight_single]
    by_cases hz : z = T.rootVar a a' i
    · subst hz
      simp [mergeVar, poleWt, T.rootVar_ne_swap ha]
      linarith [hqω]
    · simp [mergeVar, hz]
      ring_nf; exact le_rfl
  have h_inf_cross (z : Fin k × ZMod N) :
      ψ (X z) - χ (X z) ∈ G (-ω) (T.poleWt i a a') (c z + 20⁻¹) := by
    rw [aeval_X, aeval_X, sub_sub_cancel_left, neg_mem_iff]
    refine monomial_mem_gaussFiltration (monomial_mem_gaussFiltration (mem_adicFiltration_of_nonpos
      fun hne ↦ ?_))
    have hs_ne : z.2 ≠ i := by
      intro heq; apply hne; simp [crossSubst, heq]
    have hcoeff_ne : (T.rootSign i a a' z + T.rootSign i a a' (swapVar a a' z) : ℤ) ≠ 0 := by
      intro heq; apply hne; simp [crossSubst, hs_ne, heq]
    have hcases : z = T.rootVar a a' z.2 ∨ z = T.rootVar a' a z.2 := by
      by_contra hneither
      push_neg at hneither
      apply hcoeff_ne
      have h1 : T.rootSign i a a' z = 0 := by simp [rootSign, hneither.1]
      have h2 : T.rootSign i a a' (swapVar a a' z) = 0 := by
        simp only [rootSign, swapVar_snd]
        rw [if_neg]
        intro heq
        apply hneither.2
        have := congrArg (swapVar a a') heq
        simpa [T.swapVar_rootVar_left] using this
      simp [h1, h2]
    rw [Finsupp.weight_single, Finsupp.weight_single]
    rcases hcases with hY | hX
    · have hσ : swapVar a a' z = T.rootVar a' a z.2 := by rw [hY, T.swapVar_rootVar_left]
      have h_zero : T.zeroWt i a a' (swapVar a a' z) = 0 := by
        simp [zeroWt, hσ, (T.rootVar_ne_swap ha z.2 z.2).symm]
      have h_pole : T.poleWt i a a' (swapVar a a' z) = T.P ^ (z.2 - i).val * T.q := by
        simp [poleWt, hσ]
      rw [h_zero, h_pole]
      have hP5 : (5 : ℝ) ≤ T.P ^ (z.2 - i).val := by
        have hpos : z.2 - i ≠ 0 := sub_ne_zero.mpr hs_ne
        have hval : 1 ≤ (z.2 - i).val := ZMod.val_pos.mpr hpos
        exact mod_cast T.five_le_P.trans (Nat.le_self_pow hval.ne' _)
      have hqω_lo : (2 / 5 : ℝ) ≤ T.q * ω := by rw [hqω]; exact (hc i).1
      have hprod : (2 : ℝ) ≤ T.P ^ (z.2 - i).val * (T.q * ω) := by nlinarith
      have hc_hi : c z - c (swapVar a a' z) ≤ 8 / 5 := by
        rw [hY, hσ]; exact (hc z.2).2
      push_cast
      nlinarith
    · have hσ : swapVar a a' z = T.rootVar a a' z.2 := by rw [hX, T.swapVar_rootVar_right]
      have h_zero : T.zeroWt i a a' (swapVar a a' z) = T.P ^ (1 + (z.2 - 1 - i).val) := by
        simp [zeroWt, hσ]
      have h_pole : T.poleWt i a a' (swapVar a a' z) = 0 := by
        simp [poleWt, hσ, T.rootVar_ne_swap ha z.2 z.2]
      rw [h_zero, h_pole, T.one_add_val_sub_one_sub z.2 i, if_neg hs_ne]
      have h5P : (5 * T.P ^ (z.2 - i).val : ℝ) ≤ T.q := mod_cast T.five_mul_P_pow_le_q (z.2 - i)
      have hqω_hi : (T.q : ℝ) * ω ≤ 8 / 5 := by rw [hqω]; exact (hc i).2
      have hPω : (T.P ^ (z.2 - i).val : ℝ) * ω ≤ 8 / 25 := by nlinarith
      have hc_lo : (2 / 5 : ℝ) ≤ c (swapVar a a' z) - c z := by
        rw [hX, hσ]; exact (hc z.2).1
      push_cast
      linarith
  have h_alg_inf := algHom_sub_mem_of_mem_gaussFiltration χ (G (-ω) (T.poleWt i a a')) hf1
    h_inf_main ψ h_inf_cross (fun hs ↦ C_mem_gaussFiltration hs)
  -- Step 2: Filtration estimate at each finite point `t = ι_i(r)`
  have h_finite (r : W) :
      shiftCoeff (Fin k × ZMod N) (T.ι i r) (ψ f) ∈ G ω (T.zeroWt i a a') (l + Finsupp.weight c α) := by
    let g : GL (Fin k) W := swapGL W a a' * transvectionGL ha (if T.isEven i then -r else r)
    have hg_levi : g ∈ levi W τ := swapGL_transvection_mem_levi ha τ hτ _
    have hf_g := h g hg_levi
    let θ : MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
      aeval fun z ↦ T.mainSubst i a a' (swapVar a a' z) - T.crossSubst i a a' (swapVar a a' z)
    let ψ_r : MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
      (shiftCoeff (Fin k × ZMod N) (T.ι i r)).comp (ψ.comp (T.polyAction g))
    have hθ (z : Fin k × ZMod N) : θ (X z) ∈ G ω (T.zeroWt i a a') (c z) := by
      rw [aeval_X]
      refine sub_mem ?_ ?_
      · refine monomial_mem_gaussFiltration (monomial_mem_gaussFiltration (mem_adicFiltration_of_nonpos
          fun _ ↦ ?_))
        rw [Finsupp.weight_single, Finsupp.weight_single]
        by_cases hσ : swapVar a a' z = T.rootVar a a' i
        · have hz : z = T.rootVar a' a i := by
            have := congrArg (swapVar a a') hσ
            simpa [T.swapVar_rootVar_left] using this
          subst hz
          simp [hσ, mergeVar, poleWt, zeroWt, T.rootVar_ne_swap ha]
        · have hσ_ne : T.mergeVar i a a' (swapVar a a' z) = swapVar a a' z := by simp [mergeVar, hσ]
          rw [hσ_ne]
          by_cases hX : swapVar a a' z = T.rootVar a' a z.2
          · have hz : z = T.rootVar a a' z.2 := by
              have := congrArg (swapVar a a') hX
              simpa [T.swapVar_rootVar_right] using this
            have hzero_σ : T.zeroWt i a a' (swapVar a a' z) = 0 := by
              simp [zeroWt, hX, (T.rootVar_ne_swap ha z.2 z.2).symm]
            have hpole_σ : T.poleWt i a a' (swapVar a a' z) = T.P ^ (z.2 - i).val * T.q := by
              simp [poleWt, hX]
            rw [hzero_σ, hpole_σ]
            by_cases hs_eq : z.2 = i
            · rw [hz, hX, hs_eq, sub_self, ZMod.val_zero, pow_zero, one_mul]
              push_cast; linarith [hqω]
            · have hP5 : (5 : ℝ) ≤ T.P ^ (z.2 - i).val := by
                have hval : 1 ≤ (z.2 - i).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hs_eq)
                exact mod_cast T.five_le_P.trans (Nat.le_self_pow hval.ne' _)
              have hqω_lo : (2 / 5 : ℝ) ≤ T.q * ω := by rw [hqω]; exact (hc i).1
              have hprod : (2 : ℝ) ≤ T.P ^ (z.2 - i).val * (T.q * ω) := by nlinarith
              have hc_hi : c z - c (swapVar a a' z) ≤ 8 / 5 := by
                rw [hz, hX]; exact (hc z.2).2
              push_cast; nlinarith
          · have hpole_σ : T.poleWt i a a' (swapVar a a' z) = 0 := by simp [poleWt, hX]
            rw [hpole_σ]
            by_cases hY : swapVar a a' z = T.rootVar a a' z.2
            · have hz : z = T.rootVar a' a z.2 := by
                have := congrArg (swapVar a a') hY
                simpa [T.swapVar_rootVar_left] using this
              have hs_ne : z.2 ≠ i := by
                intro heq; apply hσ; rw [hY, heq]
              rw [zeroWt, if_pos hY, T.one_add_val_sub_one_sub z.2 i, if_neg hs_ne]
              have h5P : (5 * T.P ^ (z.2 - i).val : ℝ) ≤ T.q := mod_cast T.five_mul_P_pow_le_q (z.2 - i)
              have hqω_hi : (T.q : ℝ) * ω ≤ 8 / 5 := by rw [hqω]; exact (hc i).2
              have hPω : (T.P ^ (z.2 - i).val : ℝ) * ω ≤ 8 / 25 := by nlinarith
              have hc_lo : (2 / 5 : ℝ) ≤ c (swapVar a a' z) - c z := by
                rw [hz, hY]; exact (hc z.2).1
              push_cast; linarith
            · have hzero_σ : T.zeroWt i a a' (swapVar a a' z) = 0 := by simp [zeroWt, hY]
              rw [hzero_σ]
              have hz_neY : z ≠ T.rootVar a a' z.2 := fun h ↦ hX (by rw [h, T.swapVar_rootVar_left])
              have hz_neX : z ≠ T.rootVar a' a z.2 := fun h ↦ hY (by rw [h, T.swapVar_rootVar_right])
              have hc_eq : c (swapVar a a' z) = c z := by
                have hnz1 : z.1 ≠ a := fun h ↦ by
                  by_cases hev : T.isEven z.2
                  · exact hz_neX (Prod.ext (by simp [hev, h]) rfl)
                  · exact hz_neY (Prod.ext (by simp [hev, h]) rfl)
                have hnz2 : z.1 ≠ a' := fun h ↦ by
                  by_cases hev : T.isEven z.2
                  · exact hz_neY (Prod.ext (by simp [hev, h]) rfl)
                  · exact hz_neX (Prod.ext (by simp [hev, h]) rfl)
                simp [swapVar, Equiv.swap_apply_of_ne_of_ne hnz1 hnz2]
              rw [hc_eq]; push_cast; linarith
      · refine monomial_mem_gaussFiltration (monomial_mem_gaussFiltration (mem_adicFiltration_of_nonpos
          fun _ ↦ ?_))
        rw [Finsupp.weight_single, Finsupp.weight_single, swapVar_involutive]
        push_cast; linarith
    have hψ_diff (z : Fin k × ZMod N) :
        ψ_r (X z) - θ (X z) ∈ G ω (T.zeroWt i a a') (c z + 20⁻¹) := by
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      have h_id := T.shiftCoeff_psi_swapTransvection_X ha i r z
      have h_sub : ψ_r (X z) - θ (X z) =
          monomial (single (swapVar a a' z) 1)
            (if z = T.rootVar a a' z.2 then T.frobErr i r (N + (z.2 - i).val) else 0) -
          ((T.rootSign i a a' z : ℤ) •
            monomial (single z 1) (T.frobErr i r (z.2 - i).val)) := by
        simpa [ψ_r, θ, ψ] using h_id
      rw [h_sub]
      refine sub_mem ?_ ?_
      · by_cases hY : z = T.rootVar a a' z.2
        · rw [if_pos hY]
          refine IsRealFiltration.antitone ?_ (T.frobErr_mul_X_mem hω_pos.le (T.zeroWt i a a')
            (swapVar a a' z) i r (N + (z.2 - i).val))
          have hσ : swapVar a a' z = T.rootVar a' a z.2 := by rw [hY, T.swapVar_rootVar_left]
          have hzero_σ : T.zeroWt i a a' (swapVar a a' z) = 0 := by
            simp [zeroWt, hσ, (T.rootVar_ne_swap ha z.2 z.2).symm]
          rw [hzero_σ, hY, hσ]
          simp only [Nat.cast_zero, zero_mul, sub_zero]
          have hc_hi : c (T.rootVar a a' z.2) - c (T.rootVar a' a z.2) ≤ 8 / 5 := (hc z.2).2
          linarith
        · rw [if_neg hY, monomial_zero]
          exact zero_mem _
      · refine zsmul_mem ?_ _
        refine IsRealFiltration.antitone ?_ (T.frobErr_mul_X_mem hω_pos.le (T.zeroWt i a a')
          z i r (z.2 - i).val)
        by_cases hY : z = T.rootVar a a' z.2
        · by_cases hs_eq : z.2 = i
          · have hzi : z = T.rootVar a a' i := by rw [hY, hs_eq]
            rw [hzi, zeroWt, if_pos rfl, T.one_add_val_sub_one_sub i i, if_pos rfl]
            have hqω_hi : (T.q : ℝ) * ω ≤ 8 / 5 := by rw [hqω]; exact (hc i).2
            linarith
          · rw [zeroWt, if_pos hY, T.one_add_val_sub_one_sub z.2 i, if_neg hs_eq]
            have h5P : (5 * T.P ^ (z.2 - i).val : ℝ) ≤ T.q := mod_cast T.five_mul_P_pow_le_q (z.2 - i)
            have hqω_hi : (T.q : ℝ) * ω ≤ 8 / 5 := by rw [hqω]; exact (hc i).2
            have hPω : (T.P ^ (z.2 - i).val : ℝ) * ω ≤ 8 / 25 := by nlinarith
            linarith
        · have hzero_z : T.zeroWt i a a' z = 0 := by simp [zeroWt, hY]
          rw [hzero_z]
          simp only [Nat.cast_zero, zero_mul, sub_zero]
          linarith
    have h_res := (algHom_sub_mem_of_mem_gaussFiltration θ (G ω (T.zeroWt i a a')) hf_g hθ ψ_r
      hψ_diff (fun hs ↦ C_mem_gaussFiltration hs)).1
    have h_cancel : T.polyAction g (T.polyAction g⁻¹ f) = f := by
      rw [← T.polyAction_mul, mul_inv_cancel, T.polyAction_one]
    simpa [ψ_r, h_cancel] using h_res
  -- Step 3: Extract `auxPoly` coefficients and apply `stepanov_count`
  have h_eq_merge : ∀ {γ δ : Fin k × ZMod N →₀ ℕ},
      mapDomain (T.mergeVar i a a') γ = mapDomain (T.mergeVar i a a') δ →
      Finsupp.weight (T.poleWt i a a') γ = Finsupp.weight (T.poleWt i a a') δ →
      γ = δ := by
    intro γ δ hm hw
    have h_add : ∀ η : Fin k × ZMod N →₀ ℕ,
        mapDomain (T.mergeVar i a a') η + single (T.rootVar a a' i) (η (T.rootVar a a' i)) =
          η + single (T.rootVar a' a i) (η (T.rootVar a a' i)) := by
      intro η
      induction η using induction_linear with
      | zero => simp
      | add η₁ η₂ h₁ h₂ =>
        rw [mapDomain_add, Finsupp.add_apply, Finsupp.single_add, Finsupp.single_add]
        have := congr($h₁ + $h₂)
        simpa [add_assoc, add_left_comm, add_comm] using this
      | single z n =>
        by_cases hz : z = T.rootVar a a' i
        · subst hz; simp [mergeVar, add_comm]
        · simp [mergeVar, hz, Ne.symm hz]
    have h_wt : ∀ η : Fin k × ZMod N →₀ ℕ,
        Finsupp.weight (T.poleWt i a a') (mapDomain (T.mergeVar i a a') η) =
          Finsupp.weight (T.poleWt i a a') η + η (T.rootVar a a' i) * T.q := by
      intro η
      have hcon := congrArg (Finsupp.weight (T.poleWt i a a')) (h_add η)
      simp only [map_add, Finsupp.weight_single, poleWt, T.rootVar_ne_swap ha i i,
        ↓reduceIte, sub_self, ZMod.val_zero, pow_zero, one_mul, mul_zero, add_zero] at hcon
      exact hcon
    have h_sum : Finsupp.weight (T.poleWt i a a') δ + γ (T.rootVar a a' i) * T.q =
        Finsupp.weight (T.poleWt i a a') δ + δ (T.rootVar a a' i) * T.q := by
      rw [← h_wt γ, hm, h_wt δ, hw]
    have hq_ne : T.q ≠ 0 := (Nat.pow_pos (by linarith [T.five_le_P]) N).ne'
    have h_exp : γ (T.rootVar a a' i) = δ (T.rootVar a a' i) := by
      have := add_left_cancel h_sum
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq_ne) this
    refine add_right_cancel (b := single (T.rootVar a' a i) (δ (T.rootVar a a' i))) ?_
    rw [← h_add γ, hm, ← h_exp, h_add δ]
  have h_main_coeff : (T.mergedCoeff i a a' α (χ f)).coeff (Finsupp.weight (T.poleWt i a a') α) =
      f.coeff α := by
    induction f using MvPolynomial.induction_on' with
    | monomial β r =>
      have h_im : χ (monomial β r) =
          monomial (mapDomain (T.mergeVar i a a') β)
            (monomial (single () (Finsupp.weight (T.poleWt i a a') β)) r) := by
        simp [χ, mainSubst, aeval_monomial, monomial_pow, Finsupp.prod, ← monomial_sum_prod,
          mapDomain, Finsupp.weight_apply, Finsupp.sum, single_finsetSum]
      have h_iff : mapDomain (T.mergeVar i a a') β = mapDomain (T.mergeVar i a a') α ∧
          Finsupp.weight (T.poleWt i a a') β = Finsupp.weight (T.poleWt i a a') α ↔ β = α :=
        ⟨fun h' ↦ h_eq_merge h'.1 h'.2, fun h' ↦ by simp [h']⟩
      rw [h_im, mergedCoeff, MvPolynomial.coeff_uniqueAlgEquiv, coeff_monomial, coeff_monomial]
      split_ifs with h1 h2
      · simp_all [coeff_monomial]
      · simp_all [h_iff]
      · simp_all [h_iff]
      · rfl
    | add p p' hp hp' =>
      simp [mergedCoeff, hp, hp']
  have h_pow_dvd : ∀ {u : ℝ} {v : Fin k × ZMod N → ℕ} {b : ℝ}
      {p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)} {j : ℕ},
      p ∈ G u v b →
      c (T.rootVar a' a i) - v (T.rootVar a' a i) * u =
        c (T.rootVar a a' i) - v (T.rootVar a a' i) * u →
      (l : ℝ) < b - (Finsupp.weight c α - Finsupp.weight v α * u) - j * u →
      T.w ^ (l + 1) ∣ (T.mergedCoeff i a a' α p).coeff j := by
    intro u v b p j hp h_mw hj
    have h_var : ∀ z, c (T.mergeVar i a a' z) - v (T.mergeVar i a a' z) * u = c z - v z * u := by
      intro z; by_cases hz : z = T.rootVar a a' i <;> simp [mergeVar, hz, h_mw]
    have h_wt : Finsupp.weight (fun z ↦ c z - v z * u) (mapDomain (T.mergeVar i a a') α) =
        Finsupp.weight c α - Finsupp.weight v α * u := by
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      simp [h_var, Finsupp.weight_apply, mul_sub, Finsupp.sum_mul, mul_assoc]
    have h_cf := hp (mapDomain (T.mergeVar i a a') α) (single () j)
    rw [mem_adicFiltration_iff, h_wt, Finsupp.weight_single] at h_cf
    rw [mergedCoeff, MvPolynomial.coeff_uniqueAlgEquiv]
    exact (pow_dvd_pow T.w (Nat.lt_ceil.2 hj)).trans h_cf
  have h_mw_inf : c (T.rootVar a' a i) - T.poleWt i a a' (T.rootVar a' a i) * (-ω) =
      c (T.rootVar a a' i) - T.poleWt i a a' (T.rootVar a a' i) * (-ω) := by
    simp [poleWt, T.rootVar_ne_swap ha i i]; linarith [hqω]
  have h_mw_fin : c (T.rootVar a' a i) - T.zeroWt i a a' (T.rootVar a' a i) * ω =
      c (T.rootVar a a' i) - T.zeroWt i a a' (T.rootVar a a' i) * ω := by
    simp [zeroWt, (T.rootVar_ne_swap ha i i).symm, T.one_add_val_sub_one_sub i i]; linarith [hqω]
  let Φ := T.auxPoly i a a' f α l
  have hΦ_top : T.w ^ (l + 1) ∣
      (T.mergedCoeff i a a' α (ψ f)).coeff (Finsupp.weight (T.poleWt i a a') α) - f.coeff α := by
    rw [← h_main_coeff, ← Polynomial.coeff_sub]
    have hsub_mc : T.mergedCoeff i a a' α (ψ f) - T.mergedCoeff i a a' α (χ f) =
        T.mergedCoeff i a a' α (ψ f - χ f) := by simp [mergedCoeff]
    rw [hsub_mc]
    exact h_pow_dvd h_alg_inf.2 h_mw_inf (by linarith)
  have hΦ_ne : Φ ≠ 0 := by
    intro h0_Φ
    apply h0
    refine (dvd_sub_right ?_).1 hΦ_top
    have h_cf0 := Polynomial.ext_iff.1 h0_Φ (Finsupp.weight (T.poleWt i a a') α)
    simpa [Φ, auxPoly, Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_dvd,
      Ideal.mem_span_singleton] using h_cf0
  have hΦ_deg : Φ.natDegree ≤ Finsupp.weight (T.poleWt i a a') α := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_
    have h_gap : (Finsupp.weight (T.poleWt i a a') α : ℝ) * ω < j * ω := by gcongr
    rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_dvd, Ideal.mem_span_singleton]
    exact h_pow_dvd h_alg_inf.1 h_mw_inf (by linarith)
  have hΦ_zero : ∀ r : W, Polynomial.X ^ Finsupp.weight (T.zeroWt i a a') α ∣
      Polynomial.taylor ((Ideal.Quotient.mk (Ideal.span {T.w ^ (l + 1)})) (T.ι i r)) Φ := by
    intro r
    refine Polynomial.X_pow_dvd_iff.2 fun j hj ↦ ?_
    have h_gap : (j : ℝ) * ω < Finsupp.weight (T.zeroWt i a a') α * ω := by gcongr
    have h_sh := h_pow_dvd (h_finite r) h_mw_fin (by linarith)
    rw [T.mergedCoeff_shiftCoeff] at h_sh
    simpa [Φ, auxPoly, ← Polynomial.map_taylor, Polynomial.coeff_map,
      Ideal.Quotient.eq_zero_iff_dvd, Ideal.mem_span_singleton] using h_sh
  have h_step := stepanov_count ((Ideal.Quotient.mk (Ideal.span {T.w ^ (l + 1)})).comp (T.ι i))
    (Finsupp.weight (T.zeroWt i a a') α) hΦ_ne hΦ_zero
  have h_le_pole : Finsupp.weight (T.zeroWt i a a') α * T.q ≤
      Finsupp.weight (T.poleWt i a a') α := by
    calc Finsupp.weight (T.zeroWt i a a') α * T.q
        = Finsupp.weight (T.zeroWt i a a') α * Nat.card (ResidueField W) := by
          rw [T.card_residueField, q, P]
      _ ≤ Φ.natDegree := h_step
      _ ≤ Finsupp.weight (T.poleWt i a a') α := hΦ_deg
  have h_le_real : (Finsupp.weight (T.zeroWt i a a') α : ℝ) * T.q ≤
      Finsupp.weight (T.poleWt i a a') α := mod_cast h_le_pole
  have h_ex : Finsupp.weight (T.excessWeight i a a') α =
      ((Finsupp.weight (T.zeroWt i a a') α : ℝ) - Finsupp.weight (T.poleWt i a a') α / T.q) / T.q := by
    simp only [Finsupp.weight_apply, Finsupp.sum, excessWeight, zeroWt, poleWt, Nat.cast_sum]
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx_ne : T.q ≠ 0 := (Nat.pow_pos (by linarith [T.five_le_P]) N).ne'
    split_ifs <;> simp [field, hx_ne]
  rw [h_ex]
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hq_pos.le
  exact (le_div_iff₀ hq_pos).2 h_le_real

end TwistingData

end

end H1Aux

#print axioms H1Aux.stepanov_count
-- Pending compilation on v4.34.1/v4.35.0: #print axioms H1Aux.TwistingData.root_lemma
