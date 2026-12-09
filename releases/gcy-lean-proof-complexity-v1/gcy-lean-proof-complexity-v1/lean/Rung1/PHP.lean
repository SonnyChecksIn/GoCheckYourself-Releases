import Rung1.HoleIdentity

/-!
# Functional PHP in lean-theorem-i-002's NS model (pvnp-rung1-001 FINDING, "Encoding throughout")

24 October 2026.

Variables `x_{p,h}` are the elements `(p, h)` of `π × η`; a PHP instance is a pigeon set `P : Finset π` and a hole
set `H : Finset η` (PHP_n: `|P| = n + 1`, `|H| = n`).  The original variables are `P ×ˢ H`.

* `phpGens P H` : the generators, each with the charge "ordinary degree before reduction" of `ENS.Gen`:
  the pigeon axioms `ρ_p - 1 = ρ_p + 1` (charge 1, `ρ_p = Σ_{h ∈ H} x_{p,h}`), and `x_a x_b` for every ordered
  pair of distinct variables in the same pigeon (`x_{ph} x_{ph'}`) or the same hole (`x_{ph} x_{p'h}`) (charge 2).
  The Boolean axioms `x² - x` reduce to `0` and are not listed (`ENS.W_cons_zero`, as in lean-theorem-i-002).
* `Refutes D P H` : `1 ∈ ENS.R (P ×ˢ H) D (phpGens P H)`, i.e. an NS refutation of degree `D` in the model of
  `TheoremI/Model.lean`; `refutes_iff_hasExtRefutation` identifies it with `HasExtRefutation … Package.empty`.
* `bad_mem_W` (the rook bridge): a monomial of degree `≤ D` over `P ×ˢ H` that is not a partial matching is an
  admitted row at budget `D`.  `Bad P H D` is the span of such monomials; `Bad_le_W`, `mul_mem_Bad`.
* `prod_rho_add_one_mem`, `esymRho_add_mem` : FINDING §2(b), the telescoping degree lemma.
* `q_mul_self` : `q_h² = q_h` exactly in the Boolean ring over F2.  Hence `phi P : Poly η →ₐ Poly (π × η)`,
  `Q_h ↦ q_h` (FINDING §2(a): the ring map `F2[Q]/(Q² - Q) → rook algebra`; here it even lands in the Boolean ring).
-/

open Finset

noncomputable section

namespace Rung1

open ENS

variable {π η : Type*} [DecidableEq π] [DecidableEq η]

/-! ## The instance -/

/-- The variable `x_{p,h}`. -/
def x (p : π) (h : η) : Poly (π × η) := Xv (p, h)

/-- `ρ_p = Σ_{h ∈ H} x_{p,h}`. -/
def rho (H : Finset η) (p : π) : Poly (π × η) := ∑ h ∈ H, x p h

/-- `q_h = Σ_{p ∈ P} x_{p,h}`, the occupancy of hole `h`. -/
def q (P : Finset π) (h : η) : Poly (π × η) := ∑ p ∈ P, x p h

/-- Ordered pairs of distinct variables in the same pigeon or the same hole. -/
def conflictPairs (P : Finset π) (H : Finset η) : Finset ((π × η) × (π × η)) :=
  ((P ×ˢ H) ×ˢ (P ×ˢ H)).filter fun ab => ab.1 ≠ ab.2 ∧ (ab.1.1 = ab.2.1 ∨ ab.1.2 = ab.2.2)

/-- The generators of functional PHP with their charges. -/
def phpGens (P : Finset π) (H : Finset η) : List (Gen (π × η)) :=
  P.toList.map (fun p => (⟨rho H p + 1, 1⟩ : Gen (π × η))) ++
    (conflictPairs P H).toList.map (fun ab => (⟨Xv ab.1 * Xv ab.2, 2⟩ : Gen (π × η)))

/-- An NS refutation of degree `D` of PHP on pigeons `P` and holes `H`. -/
def Refutes (D : ℕ) (P : Finset π) (H : Finset η) : Prop :=
  (1 : Poly (π × η)) ∈ ENS.R (P ×ˢ H) D (phpGens P H)

/-- `Refutes` is lean-theorem-i-002's `HasExtRefutation` with the empty package. -/
theorem refutes_iff_hasExtRefutation (D : ℕ) (P : Finset π) (H : Finset η) :
    Refutes D P H ↔ HasExtRefutation (P ×ˢ H) D (phpGens P H) Package.empty := by
  rw [Refutes, HasExtRefutation, one_mem_C_iff, R_eq_Wext_empty]

theorem pig_mem_gens {P : Finset π} {H : Finset η} {p : π} (hp : p ∈ P) :
    (⟨rho H p + 1, 1⟩ : Gen (π × η)) ∈ phpGens P H :=
  List.mem_append_left _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 hp, rfl⟩)

theorem conf_mem_gens {P : Finset π} {H : Finset η} {a b : π × η} (ha : a ∈ P ×ˢ H) (hb : b ∈ P ×ˢ H)
    (hab : a ≠ b) (hc : a.1 = b.1 ∨ a.2 = b.2) : (⟨Xv a * Xv b, 2⟩ : Gen (π × η)) ∈ phpGens P H := by
  refine List.mem_append_right _ (List.mem_map.2 ⟨(a, b), Finset.mem_toList.2 ?_, rfl⟩)
  simp only [conflictPairs, Finset.mem_filter]
  exact ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab, hc⟩

/-! ## Arithmetic facts in characteristic two -/

theorem add_self' (p : Poly (π × η)) : p + p = 0 := by
  rw [← two_smul (ZMod 2) p]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_smul]

theorem Xv_mul_self (v : π × η) : Xv v * Xv v = Xv v := by
  rw [Xv, X_mul_X]; congr 1; ext1; simp

theorem Xv_mul_X (v : π × η) (m : Finset (π × η)) : Xv v * X ⟨m⟩ = X ⟨insert v m⟩ := by
  rw [Xv, X_mul_X]; congr 1

theorem X_union (m n : Finset (π × η)) : X ⟨m⟩ * X ⟨n⟩ = X ⟨m ∪ n⟩ := by rw [X_mul_X]; rfl

/-- In characteristic two, `(Σ a_i)² = Σ a_i²`. -/
theorem sum_mul_self_of_idem {ι : Type*} (s : Finset ι) (f : ι → Poly (π × η)) (hf : ∀ i ∈ s, f i * f i = f i) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self _ _)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    calc (f a + ∑ i ∈ s, f i) * (f a + ∑ i ∈ s, f i)
        = f a * f a + (f a * ∑ i ∈ s, f i + f a * ∑ i ∈ s, f i) + (∑ i ∈ s, f i) * (∑ i ∈ s, f i) := by ring
      _ = f a + ∑ i ∈ s, f i := by rw [h1, h2, add_self', add_zero]

theorem q_mul_self (P : Finset π) (h : η) : q P h * q P h = q P h :=
  sum_mul_self_of_idem P _ fun p _ => Xv_mul_self _

/-! ## Degrees and variables -/

theorem x_degLE (p : π) (h : η) : (x p h).DegLE 1 := Poly.degLE_X (by simp [Mono.deg])

theorem x_varsIn {P : Finset π} {H : Finset η} {p : π} {h : η} (hp : p ∈ P) (hh : h ∈ H) :
    (x p h).VarsIn (P ×ˢ H) :=
  Poly.varsIn_X (by simp [hp, hh])

theorem rho_degLE (H : Finset η) (p : π) : (rho H p).DegLE 1 := Poly.DegLE.sum _ _ fun _ _ => x_degLE _ _

theorem rho_varsIn {P : Finset π} {H : Finset η} {p : π} (hp : p ∈ P) : (rho H p).VarsIn (P ×ˢ H) :=
  Poly.VarsIn.sum _ _ fun _ hh => x_varsIn hp hh

theorem q_degLE (P : Finset π) (h : η) : (q P h).DegLE 1 := Poly.DegLE.sum _ _ fun _ _ => x_degLE _ _

theorem q_varsIn {P : Finset π} {H : Finset η} {h : η} (hh : h ∈ H) : (q P h).VarsIn (P ×ˢ H) :=
  Poly.VarsIn.sum _ _ fun _ hp => x_varsIn hp hh

theorem prod_degLE {ι : Type*} (s : Finset ι) (f : ι → Poly (π × η)) (hf : ∀ i ∈ s, (f i).DegLE 1) :
    (∏ i ∈ s, f i).DegLE s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.degLE_one : (1 : Poly (π × η)).DegLE 0)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prod_varsIn {ι : Type*} (s : Finset ι) (f : ι → Poly (π × η)) {U : Finset (π × η)}
    (hf : ∀ i ∈ s, (f i).VarsIn U) : (∏ i ∈ s, f i).VarsIn U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.varsIn_one : (1 : Poly (π × η)).VarsIn U)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## The rook bridge: non-matching monomials are admitted rows -/

/-- A partial matching: no two distinct variables share a pigeon or a hole. -/
def IsMatching (m : Finset (π × η)) : Prop := ∀ a ∈ m, ∀ b ∈ m, (a.1 = b.1 ∨ a.2 = b.2) → a = b

instance (m : Finset (π × η)) : Decidable (IsMatching m) := by
  unfold IsMatching; infer_instance

theorem IsMatching.mono {m m' : Finset (π × η)} (h : IsMatching m') (hsub : m ⊆ m') : IsMatching m :=
  fun a ha b hb hc => h a (hsub ha) b (hsub hb) hc

theorem isMatching_empty : IsMatching (∅ : Finset (π × η)) := by simp [IsMatching]

/-- **Rook bridge.** A monomial over `P ×ˢ H` of degree `≤ D` that is not a partial matching is an admitted row
at budget `D`: split off a conflicting pair `x_a x_b` (charge 2); the rest has degree `≤ D - 2`. -/
theorem bad_mem_W {P : Finset π} {H : Finset η} {D : ℕ} {m : Finset (π × η)} (hm : m ⊆ P ×ˢ H)
    (hbad : ¬ IsMatching m) (hcard : m.card ≤ D) : X ⟨m⟩ ∈ W D (phpGens P H) (P ×ˢ H) := by
  simp only [IsMatching, not_forall] at hbad
  obtain ⟨a, ha, b, hb, hc, hab⟩ := hbad
  have hbm : b ∈ m.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
  have heq : X ⟨m⟩ = X ⟨(m.erase a).erase b⟩ * (Xv a * Xv b) := by
    simp only [Xv]
    rw [X_union, X_union]
    congr 2
    ext y
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      by_cases hya : y = a
      · exact Or.inr (Or.inl hya)
      by_cases hyb : y = b
      · exact Or.inr (Or.inr hyb)
      exact Or.inl ⟨hyb, hya, hy⟩
    · rintro (⟨_, _, hy⟩ | rfl | rfl) <;> assumption
  rw [heq]
  refine row_mem_W (conf_mem_gens (hm ha) (hm hb) hab hc) ?_ ?_
  · exact (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hm)
  · show ((m.erase a).erase b).card + 2 ≤ D
    rw [Finset.card_erase_of_mem hbm, Finset.card_erase_of_mem ha]
    have : 2 ≤ m.card := by
      have h1 := Finset.card_erase_of_mem ha
      have h2 : 0 < (m.erase a).card := Finset.card_pos.2 ⟨b, hbm⟩
      omega
    omega

/-- The span of the non-matching monomials of degree `≤ D` over `P ×ˢ H`. -/
def Bad (P : Finset π) (H : Finset η) (D : ℕ) : Submodule (ZMod 2) (Poly (π × η)) :=
  Submodule.span (ZMod 2) {p | ∃ m : Finset (π × η), m ⊆ P ×ˢ H ∧ ¬ IsMatching m ∧ m.card ≤ D ∧ p = X ⟨m⟩}

theorem X_mem_Bad {P : Finset π} {H : Finset η} {D : ℕ} {m : Finset (π × η)} (hm : m ⊆ P ×ˢ H)
    (hbad : ¬ IsMatching m) (hcard : m.card ≤ D) : X ⟨m⟩ ∈ Bad P H D :=
  Submodule.subset_span ⟨m, hm, hbad, hcard, rfl⟩

theorem Bad_le_W (P : Finset π) (H : Finset η) (D : ℕ) : Bad P H D ≤ W D (phpGens P H) (P ×ˢ H) := by
  rw [Bad, Submodule.span_le]
  rintro _ ⟨m, hm, hbad, hcard, rfl⟩
  exact bad_mem_W hm hbad hcard

theorem Bad_mono (P : Finset π) (H : Finset η) {D D' : ℕ} (h : D ≤ D') : Bad P H D ≤ Bad P H D' := by
  rw [Bad, Submodule.span_le]
  rintro _ ⟨m, hm, hbad, hcard, rfl⟩
  exact X_mem_Bad hm hbad (hcard.trans h)

/-- `a · Bad_D ⊆ Bad_{D+j}` for `deg a ≤ j`, `a` over `P ×ˢ H` (non-matching is closed upwards). -/
theorem mul_mem_Bad {P : Finset π} {H : Finset η} {D j : ℕ} {a : Poly (π × η)} (ha : a.DegLE j)
    (haU : a.VarsIn (P ×ˢ H)) {p : Poly (π × η)} (hp : p ∈ Bad P H D) : a * p ∈ Bad P H (D + j) := by
  have : Bad P H D ≤ (Bad P H (D + j)).comap (LinearMap.mulLeft (ZMod 2) a) := by
    rw [Bad, Submodule.span_le]
    rintro _ ⟨m, hm, hbad, hcard, rfl⟩
    show a * X ⟨m⟩ ∈ Bad P H (D + j)
    rw [eq_sum_X a, Finset.sum_mul]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    rw [smul_mul_assoc, X_mul_X]
    refine Submodule.smul_mem _ _ ?_
    show X ⟨μ.s ∪ m⟩ ∈ Bad P H (D + j)
    refine X_mem_Bad (Finset.union_subset (haU μ hμ) hm)
      (fun h => hbad (h.mono Finset.subset_union_right)) ?_
    have h1 := Finset.card_union_le μ.s m
    have h2 := ha μ hμ
    simp only [Mono.deg] at h2
    omega
  exact this hp

/-! ## FINDING §2(b): the telescoping degree lemma -/

/-- `Π_{p ∈ S} ρ_p - 1 ∈ W_{|S|}` for `S ⊆ P` (telescoping, multipliers of degree `≤ |S| - 1`). -/
theorem prod_rho_add_one_mem {P : Finset π} {H : Finset η} {S : Finset π} (hS : S ⊆ P) :
    (∏ p ∈ S, rho H p) + 1 ∈ W S.card (phpGens P H) (P ×ˢ H) := by
  induction S using Finset.induction_on with
  | empty => simp [add_self']
  | insert p S hp ih =>
    have hpP : p ∈ P := hS (Finset.mem_insert_self _ _)
    have ih' := ih ((Finset.subset_insert _ _).trans hS)
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
    have heq : rho H p * ∏ i ∈ S, rho H i + 1 = rho H p * (∏ i ∈ S, rho H i + 1) + (rho H p + 1) := by
      rw [mul_add, mul_one, add_assoc, ← add_assoc (rho H p) (rho H p), add_self', zero_add]
    rw [heq]
    refine Submodule.add_mem _ (mul_mem_W (rho_degLE H p) (rho_varsIn hpP) ih') ?_
    have := row_mem_W (D := S.card + 1) (U := P ×ˢ H) (pig_mem_gens (H := H) hpP) (m := (1 : Mono (π × η)))
      (by simp) (by simp [Mono.deg])
    simpa using this

/-- `e_k(ρ) = Σ_{S ⊆ P, |S| = k} Π_{p ∈ S} ρ_p`. -/
def esymRho (P : Finset π) (H : Finset η) (k : ℕ) : Poly (π × η) := ∑ S ∈ P.powersetCard k, ∏ p ∈ S, rho H p

/-- **FINDING §2(b)** (with `A = ∅`): `e_k(ρ) - C(|P|, k) ∈ W_k`. -/
theorem esymRho_add_mem (P : Finset π) (H : Finset η) (k : ℕ) :
    esymRho P H k + c P.card k • 1 ∈ W k (phpGens P H) (P ×ˢ H) := by
  have : esymRho P H k + c P.card k • 1 = ∑ S ∈ P.powersetCard k, ((∏ p ∈ S, rho H p) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard, esymRho, c,
      Nat.cast_smul_eq_nsmul]
  rw [this]
  refine Submodule.sum_mem _ fun S hS => ?_
  obtain ⟨hSP, hSk⟩ := Finset.mem_powersetCard.1 hS
  exact hSk ▸ prod_rho_add_one_mem hSP

/-! ## FINDING §2(a): the ring map `Q_h ↦ q_h` -/

theorem prod_union_of_idem {ι : Type*} [DecidableEq ι] (f : ι → Poly (π × η)) (hf : ∀ i, f i * f i = f i)
    (s t : Finset ι) : ∏ i ∈ s ∪ t, f i = (∏ i ∈ s, f i) * ∏ i ∈ t, f i := by
  rw [← Finset.prod_union_inter]
  have hsub : s ∩ t ⊆ s ∪ t := Finset.inter_subset_left.trans Finset.subset_union_left
  have hidem : (∏ i ∈ s ∩ t, f i) * (∏ i ∈ s ∩ t, f i) = ∏ i ∈ s ∩ t, f i := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hf i
  rw [← Finset.prod_sdiff hsub, mul_assoc, hidem]

/-- `X m ↦ Π_{h ∈ m} q_h` is multiplicative because the `q_h` are commuting idempotents. -/
def qMono (P : Finset π) : Mono η →* Poly (π × η) where
  toFun m := ∏ h ∈ m.s, q P h
  map_one' := by simp
  map_mul' m n := by
    simp only [Mono.mul_s]
    exact prod_union_of_idem _ (q_mul_self P) _ _

/-- The algebra map `F2[Q]/(Q² - Q) → F2[x]/(x² - x)`, `Q_h ↦ q_h`. -/
def phi (P : Finset π) : Poly η →ₐ[ZMod 2] Poly (π × η) := MonoidAlgebra.lift (ZMod 2) (Poly (π × η)) (Mono η) (qMono P)

theorem phi_X (P : Finset π) (m : Mono η) : phi P (X m) = ∏ h ∈ m.s, q P h := by
  rw [phi, X, MonoidAlgebra.lift_single, one_smul]; rfl

end Rung1
