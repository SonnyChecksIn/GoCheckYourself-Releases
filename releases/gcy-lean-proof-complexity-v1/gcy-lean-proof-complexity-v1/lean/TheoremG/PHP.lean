import TheoremG.CompletionFloor

/-!
# The pigeonhole system `¬PHP`, Corollary G1-PHP and the Parity Obstruction (Proposition G6)

24 October 2026. Provisional name (provisional label): **Parity Obstruction**.

The functional pigeonhole system over F2, exactly as `probe_lib.php` of the battery (Krajíček 2023, Section 4
form): pigeons `P`, holes `H`, a variable `var (i, j)` for each pair (`var` injective into the ambient variable
type `α`, so selectors of packages can live in the same type), and the generators

* the choice axiom of pigeon `i`: `1 + Σ_{j ∈ H} x_{i,j}`, charge `1`;
* the hole collision `x_{i,j} x_{i',j}` (`i < i'`), charge `2`;
* the functional axiom `x_{i,j} x_{i,j'}` (`j < j'`), charge `2`.

The Boolean axioms `x² - x` reduce to `0` and are not listed (`W_cons_zero`).  `¬PHP_n` has the pigeons
`0..n` and the holes `0..n-1` (`phpN`, `phpOldN`).

* `completionFloor_php` (**Corollary G1-PHP**) : with the Nullstellensatz lower bound `d_NS(¬PHP_n) ≥ ⌊n/2⌋ + 1`
  as an explicit hypothesis (cited from Krajíček 2023, Lemma 4.1; not proved here), every extended refutation
  of `¬PHP_n` of degree `D` with an `e`-completable package has `D ≥ ⌈⌊n/2⌋/e⌉ + 1`.
* `parityObstruction` (**Proposition G6**) : `¬PHP_n` has a base design at budget `D` that is invariant under
  all permutations of pigeons and holes iff `D = 0` or (`D = 1` and `n` odd).  The "only if" direction needs
  invariance under hole transpositions only, and no injectivity of `var` (`no_holeSymmetric_design`).
-/

open Finset

noncomputable section

namespace ENS

variable {α : Type*} [DecidableEq α] (var : ℕ × ℕ → α)

/-! ## The system -/

/-- The original variables `x_{i,j}`, `i ∈ P`, `j ∈ H`. -/
def phpVars (P H : Finset ℕ) : Finset α := (P ×ˢ H).image var

/-- The choice axiom of pigeon `i`. -/
def pigeonGen (H : Finset ℕ) (i : ℕ) : Gen α := ⟨1 + ∑ j ∈ H, Xv (var (i, j)), 1⟩

/-- A collision axiom `x_a x_b` (hole collision or functional axiom). -/
def pairGen (a b : ℕ × ℕ) : Gen α := ⟨Xv (var a) * Xv (var b), 2⟩

/-- The generator list of the functional pigeonhole system with pigeons `P` and holes `H`. -/
def php (P H : Finset ℕ) : List (Gen α) :=
  P.toList.map (pigeonGen var H) ++
  (((H ×ˢ (P ×ˢ P)).filter fun t => t.2.1 < t.2.2).toList.map
    fun t => pairGen var (t.2.1, t.1) (t.2.2, t.1)) ++
  (((P ×ˢ (H ×ˢ H)).filter fun t => t.2.1 < t.2.2).toList.map
    fun t => pairGen var (t.1, t.2.1) (t.1, t.2.2))

/-- `¬PHP_n`: pigeons `0..n`, holes `0..n-1`. -/
def phpN (n : ℕ) : List (Gen α) := php var (range (n + 1)) (range n)

/-- The original variables of `¬PHP_n`. -/
def phpOldN (n : ℕ) : Finset α := phpVars var (range (n + 1)) (range n)

variable {var}

theorem mem_php {P H : Finset ℕ} {f : Gen α} :
    f ∈ php var P H ↔ (∃ i ∈ P, f = pigeonGen var H i) ∨
      (∃ j ∈ H, ∃ i ∈ P, ∃ i' ∈ P, i < i' ∧ f = pairGen var (i, j) (i', j)) ∨
      (∃ i ∈ P, ∃ j ∈ H, ∃ j' ∈ H, j < j' ∧ f = pairGen var (i, j) (i, j')) := by
  simp only [php, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨j, i, i', ⟨⟨hj, hi, hi'⟩, hlt⟩, rfl⟩) | ⟨i, j, j', ⟨⟨hi, hj, hj'⟩, hlt⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, i, hi, i', hi', hlt, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, j, hj, j', hj', hlt, rfl⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, i', hi', hlt, rfl⟩ | ⟨i, hi, j, hj, j', hj', hlt, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, i, i', ⟨⟨hj, hi, hi'⟩, hlt⟩, rfl⟩)
    · exact Or.inr ⟨i, j, j', ⟨⟨hi, hj, hj'⟩, hlt⟩, rfl⟩

theorem var_mem_phpVars {P H : Finset ℕ} {i j : ℕ} (hi : i ∈ P) (hj : j ∈ H) : var (i, j) ∈ phpVars var P H :=
  Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hi, hj⟩)

/-- `¬PHP` is a base: every generator uses only its own variables. -/
theorem php_varsIn {P H : Finset ℕ} : ∀ f ∈ php var P H, f.poly.VarsIn (phpVars var P H) := by
  intro f hf
  rcases mem_php.1 hf with ⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, i', hi', _, rfl⟩ | ⟨i, hi, j, hj, j', hj', _, rfl⟩
  · exact Poly.varsIn_one.add (Poly.VarsIn.sum _ _ fun j hj => Poly.varsIn_Xv (var_mem_phpVars hi hj))
  · exact (Poly.varsIn_Xv (var_mem_phpVars hi hj)).mul (Poly.varsIn_Xv (var_mem_phpVars hi' hj))
  · exact (Poly.varsIn_Xv (var_mem_phpVars hi hj)).mul (Poly.varsIn_Xv (var_mem_phpVars hi hj'))

/-- Every generator of `¬PHP` has charge `≥ 1` (`c_F = 1`). -/
theorem php_charge {P H : Finset ℕ} : ∀ f ∈ php var P H, 1 ≤ f.charge := by
  intro f hf
  rcases mem_php.1 hf with ⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, i', hi', _, rfl⟩ | ⟨i, hi, j, hj, j', hj', _, rfl⟩ <;>
    simp [pigeonGen, pairGen]

/-! ## Corollary G1-PHP -/

/-- **Corollary G1-PHP.**  Assume the Nullstellensatz lower bound `d_NS(¬PHP_n) ≥ ⌊n/2⌋ + 1` (hypothesis `hNS`;
Krajíček 2023, Lemma 4.1, citing Razborov 1998 and Buss 1998; not proved here).  Then every extended
refutation of `¬PHP_n` of degree `D` with a package that has an `e`-completion (`e ≥ 1`) has
`D ≥ ⌈⌊n/2⌋ / e⌉ + 1`. -/
theorem completionFloor_php {n D e : ℕ} {E : Package α} {σ : α → Poly α} (he : 1 ≤ e)
    (hNS : ∀ D', (1 : Poly α) ∈ R (phpOldN var n) D' (phpN var n) → n / 2 + 1 ≤ D')
    (hdo : Disjoint (phpOldN var n) E.sel) (hσ : IsCompletion (phpOldN var n) e E σ)
    (h : HasExtRefutation (phpOldN var n) D (phpN var n) E) :
    (n / 2 + (e - 1)) / e + 1 ≤ D := by
  have := completionFloor_degree (cF := 1) (d := n / 2 + 1) php_varsIn
    (fun f hf _ => php_charge f hf) le_rfl he hNS hdo hσ h
  simpa using this

/-- The floor of G1-PHP passes the constant five exactly from `n = 18` for `e = 2`. -/
theorem floor_e2_passes_five (n : ℕ) : 6 ≤ (n / 2 + (2 - 1)) / 2 + 1 ↔ 18 ≤ n := by omega

/-- The floor of G1-PHP passes the constant five exactly from `n = 26` for `e = 3`. -/
theorem floor_e3_passes_five (n : ℕ) : 6 ≤ (n / 2 + (3 - 1)) / 3 + 1 ↔ 26 ≤ n := by omega

/-- For fixed `e ≥ 1` the floor of G1-PHP is unbounded in `n`. -/
theorem floor_unbounded (e B : ℕ) (he : 1 ≤ e) : ∃ n, B ≤ (n / 2 + (e - 1)) / e + 1 := by
  refine ⟨2 * e * B, ?_⟩
  have h1 : 2 * e * B / 2 = e * B := by rw [Nat.mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
  rw [h1]
  have h2 : e * B ≤ e * B + (e - 1) := Nat.le_add_right _ _
  have h3 : B ≤ (e * B + (e - 1)) / e := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [Nat.mul_comm]; exact h2
  omega

/-! ## Proposition G6 (Parity Obstruction) -/

/-- `ℓ` is invariant under every permutation `π` of the pigeons `0..n` and `τ` of the holes `0..n-1`, on the
monomials over the original variables. -/
def IsSymmetric (n : ℕ) (ℓ : Poly α →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ π τ : Equiv.Perm ℕ, (∀ i, i < n + 1 → π i < n + 1) → (∀ j, j < n → τ j < n) →
    ∀ s : Finset (ℕ × ℕ), s ⊆ range (n + 1) ×ˢ range n →
      ℓ (X ⟨s.image var⟩) = ℓ (X ⟨(s.image (Prod.map π τ)).image var⟩)

/-- `ℓ` is invariant under the transpositions of holes (a weaker hypothesis). -/
def IsHoleSymmetric (n : ℕ) (ℓ : Poly α →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ a b : ℕ, a < n → b < n → ∀ s : Finset (ℕ × ℕ), s ⊆ range (n + 1) ×ˢ range n →
    ℓ (X ⟨s.image var⟩) = ℓ (X ⟨(s.image (Prod.map id (Equiv.swap a b))).image var⟩)

theorem IsSymmetric.holeSymmetric {n : ℕ} {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} (h : IsSymmetric (var := var) n ℓ) :
    IsHoleSymmetric (var := var) n ℓ := by
  intro a b ha hb s hs
  have := h (Equiv.refl ℕ) (Equiv.swap a b) (fun i hi => hi) (fun j hj => by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega) s hs
  simpa using this

theorem Poly.add_self_eq_zero (p : Poly α) : p + p = 0 := by
  rw [← two_smul (ZMod 2) p, Poly.two_eq_zero, zero_smul]

theorem X_singleton_image (a : ℕ × ℕ) : X (⟨({a} : Finset (ℕ × ℕ)).image var⟩ : Mono α) = Xv (var a) := by
  simp [Xv]

theorem X_pair_image (a b : ℕ × ℕ) :
    X (⟨({a, b} : Finset (ℕ × ℕ)).image var⟩ : Mono α) = Xv (var a) * Xv (var b) := by
  rw [Xv, Xv, X_mul_X, Mono.mk_mul_mk, Finset.image_insert, Finset.image_singleton, Finset.insert_eq]

/-- The value of a hole-symmetric functional on a variable `x_{i,j}` does not depend on the hole. -/
theorem holeSym_var {n : ℕ} {ℓ : Poly α →ₗ[ZMod 2] ZMod 2} (h : IsHoleSymmetric (var := var) n ℓ)
    {i j : ℕ} (hi : i < n + 1) (hj : j < n) : ℓ (Xv (var (i, j))) = ℓ (Xv (var (i, 0))) := by
  have h0 : 0 < n := by omega
  have := h 0 j h0 hj {(i, 0)} (by simp [hi, h0])
  have himg : (({(i, 0)} : Finset (ℕ × ℕ)).image (Prod.map id (Equiv.swap 0 j))) = {(i, j)} := by
    simp [Equiv.swap_apply_left]
  rw [X_singleton_image] at this
  rw [himg, X_singleton_image] at this
  exact this.symm

/-- **Proposition G6, "only if".**  A base design of `¬PHP_n` at budget `D ≥ 1` invariant under the hole
transpositions forces `D = 1` and `n` odd. -/
theorem no_holeSymmetric_design {n D : ℕ} {ℓ : Poly α →ₗ[ZMod 2] ZMod 2}
    (hD : 1 ≤ D) (hℓ : IsBaseDesign (phpOldN var n) ℓ D (phpN var n)) (hs : IsHoleSymmetric (var := var) n ℓ) :
    D = 1 ∧ n % 2 = 1 := by
  -- the choice row of pigeon 0
  have hrow0 : ℓ (X 1 * (pigeonGen var (range n) 0).poly) = 0 := by
    refine hℓ.2 _ (row_mem_W ?_ (by simp) (by simp [Mono.deg, pigeonGen]; omega))
    exact mem_php.2 (Or.inl ⟨0, by simp, rfl⟩)
  simp only [X_one, one_mul, pigeonGen, map_add, map_sum, hℓ.1] at hrow0
  have hsum : ∑ j ∈ range n, ℓ (Xv (var (0, j))) = n • ℓ (Xv (var (0, 0))) := by
    rw [Finset.sum_congr rfl fun j hj => holeSym_var hs (by omega) (Finset.mem_range.1 hj),
      Finset.sum_const, Finset.card_range]
  rw [hsum] at hrow0
  set c1 := ℓ (Xv (var (0, 0)))
  have hodd : n % 2 = 1 := by
    by_contra hev
    have : n • c1 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rw [mul_smul, two_smul, ← two_smul (ZMod 2), Poly.two_eq_zero, zero_smul]
    rw [this, add_zero] at hrow0
    exact one_ne_zero hrow0
  have hc1 : c1 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [hk, add_smul, one_smul, mul_smul, two_smul, ← two_smul (ZMod 2), Poly.two_eq_zero, zero_smul,
      zero_add] at hrow0
    have : c1 = -1 := eq_neg_of_add_eq_zero_right hrow0
    rw [this]; rfl
  refine ⟨?_, hodd⟩
  by_contra hD1
  have hD2 : 2 ≤ D := by omega
  have hn1 : 1 ≤ n := by omega
  -- the choice row of pigeon 1 multiplied by x_{0,0}
  have hrow1 : ℓ (X ⟨{var (0, 0)}⟩ * (pigeonGen var (range n) 1).poly) = 0 := by
    refine hℓ.2 _ (row_mem_W ?_ ?_ (by simp [Mono.deg, pigeonGen]; omega))
    · exact mem_php.2 (Or.inl ⟨1, by simp; omega, rfl⟩)
    · simp only [Finset.singleton_subset_iff]
      exact var_mem_phpVars (by simp) (by simp; omega)
  simp only [pigeonGen, mul_add, mul_one, Finset.mul_sum, map_add, map_sum] at hrow1
  have hx00 : X (⟨{var (0, 0)}⟩ : Mono α) = Xv (var (0, 0)) := rfl
  rw [hx00] at hrow1
  -- the term j = 0 is a hole collision row
  have hcol : ℓ (Xv (var (0, 0)) * Xv (var (1, 0))) = 0 := by
    have := hℓ.2 _ (row_mem_W (m := 1) (f := pairGen var (0, 0) (1, 0))
      (mem_php.2 (Or.inr (Or.inl ⟨0, by simp; omega, 0, by simp, 1, by simp; omega, by omega, rfl⟩)))
      (by simp) (by simp [Mono.deg, pairGen]; omega))
    simpa [pairGen] using this
  -- the terms j ≥ 1 are all equal
  have hpair : ∀ j ∈ (range n).erase 0, ℓ (Xv (var (0, 0)) * Xv (var (1, j))) =
      ℓ (Xv (var (0, 0)) * Xv (var (1, 1))) := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_range] at hj
    have h1n : 1 < n := by omega
    have := hs 1 j (by omega) hj.2 {(0, 0), (1, 1)} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp <;> omega)
    rw [X_pair_image] at this
    have himg : (({(0, 0), (1, 1)} : Finset (ℕ × ℕ)).image (Prod.map id (Equiv.swap 1 j))) = {(0, 0), (1, j)} := by
      rw [Finset.image_insert, Finset.image_singleton]
      simp only [Prod.map, id, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rw [himg, X_pair_image] at this
    exact this.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : 0 < n)), hcol, zero_add,
    Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_erase_of_mem (by simp; omega),
    Finset.card_range] at hrow1
  have hev : n - 1 = 2 * (n / 2) := by omega
  rw [hev, mul_smul, two_smul, ← two_smul (ZMod 2), Poly.two_eq_zero, zero_smul, add_zero] at hrow1
  exact one_ne_zero (hc1.symm.trans hrow1)

/-- The weight functional `p ↦ Σ_{m, deg m ≤ k} p_m`. -/
def lowFun (k : ℕ) : Poly α →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.linearCombination (ZMod 2) fun m : Mono α => if m.deg ≤ k then (1 : ZMod 2) else 0).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

theorem lowFun_X (k : ℕ) (m : Mono α) : lowFun k (X m) = if m.deg ≤ k then 1 else 0 := by
  simp [lowFun, coeff_X, Finsupp.linearCombination_single]

theorem lowFun_symmetric (hvar : Function.Injective var) (n k : ℕ) :
    IsSymmetric (var := var) n (lowFun k) := by
  intro π τ _ _ s _
  have hpt : Function.Injective (Prod.map π τ) := Function.Injective.prodMap π.injective τ.injective
  rw [lowFun_X, lowFun_X]
  simp only [Mono.deg, Finset.card_image_of_injective _ hvar, Finset.card_image_of_injective _ hpt]

/-- **Proposition G6 (Parity Obstruction).**  `¬PHP_n` has a base design at budget `D` invariant under all
permutations of pigeons and holes iff `D = 0` or (`D = 1` and `n` odd). -/
theorem parityObstruction (hvar : Function.Injective var) (n D : ℕ) :
    (∃ ℓ, IsBaseDesign (phpOldN var n) ℓ D (phpN var n) ∧ IsSymmetric (var := var) n ℓ) ↔
      (D = 0 ∨ (D = 1 ∧ n % 2 = 1)) := by
  constructor
  · rintro ⟨ℓ, hℓ, hs⟩
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (no_holeSymmetric_design hpos hℓ hs.holeSymmetric)
  · intro hD
    refine ⟨lowFun D, ⟨?_, ?_⟩, lowFun_symmetric hvar n D⟩
    · rw [← X_one, lowFun_X]; simp [Mono.deg]
    · intro p hp
      have hle : R (phpOldN var n) D (phpN var n) ≤ LinearMap.ker (lowFun D) := by
        rw [R, W, Submodule.span_le]
        rintro q ⟨f, hf, m, _, hd, rfl⟩
        show lowFun D (X m * f.poly) = 0
        rcases mem_php.1 hf with ⟨i, _, rfl⟩ | ⟨j, _, i, _, i', _, _, rfl⟩ | ⟨i, _, j, _, j', _, _, rfl⟩
        · -- a choice row: only admitted with m = 1 at D = 1
          simp only [pigeonGen] at hd
          rcases hD with rfl | ⟨rfl, hodd⟩
          · omega
          · have hm : m = 1 := by
              have : m.s.card = 0 := by unfold Mono.deg at hd; omega
              exact Mono.ext (Finset.card_eq_zero.1 this)
            subst hm
            simp only [pigeonGen, X_one, one_mul, map_add, map_sum]
            rw [← X_one, lowFun_X]
            simp only [Xv, lowFun_X, Mono.deg, Finset.card_singleton, Mono.one_s, Finset.card_empty]
            simp only [le_refl, zero_le, if_true, Finset.sum_const, Finset.card_range]
            obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
            rw [add_smul, one_smul, mul_smul, two_smul, ← two_smul (ZMod 2), Poly.two_eq_zero, zero_smul,
              zero_add]
            rfl
        · simp only [pairGen] at hd; rcases hD with rfl | ⟨rfl, _⟩ <;> omega
        · simp only [pairGen] at hd; rcases hD with rfl | ⟨rfl, _⟩ <;> omega
      exact hle hp

end ENS

end
