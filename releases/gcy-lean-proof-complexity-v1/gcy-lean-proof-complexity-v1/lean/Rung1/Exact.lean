import Rung1.Instances

/-!
# Renaming invariance, the literal `d(n+1) ≤ d(n) + 1`, one exact cell, and a binomial-free instance route

24 October 2026.

* `refutes_map`        : NS refutations are invariant under injective renaming of pigeons and holes (rows map to rows
  of no larger degree: pigeon axioms to pigeon axioms, conflicts to conflicts).
* `RefutesFin n D`     : the canonical PHP_n (`Fin (n+1)` pigeons, `Fin n` holes) has an F2 NS refutation of degree
  `D`; so `d(n) = min {D | RefutesFin n D}`.
* `refutesFin_succ`    : **`d(n+1) ≤ d(n) + 1`**, literally: one refutation of PHP_n at degree `D` gives one of
  PHP_{n+1} at degree `D + 1` (case split + renaming).
* `refutesFin_closed_form`, `refutesFin_two_pow_sub_one` : the two families in canonical form.
* `not_refutesFin_two_one`, `php2_exact` : the model can refuse: PHP_2 has **no** degree-1 refutation, so
  `d(2) = 2` holds exactly in Lean (a design: `ℓ(1) = 1`, `ℓ(x_{p,0}) = 1`, other monomials `0`).
* `php6_core`, `php14_core`, `php30_core` : PHP_6, PHP_14, PHP_30 refuted at degrees 4, 8, 16 through
  `refutes_of_core` fed by the kernel computations `coreAll_K4/K8/K16`, i.e. without `genfun_sum` or the Lucas
  lemmas (a second route for these instances).
-/

open Finset

noncomputable section

namespace Rung1

open ENS

/-! ## Renaming -/

section rename

variable {π η π' η' : Type*} [DecidableEq π] [DecidableEq η] [DecidableEq π'] [DecidableEq η']

/-- `X m ↦ X (image of m)` under `(p, h) ↦ (e p, f h)`. -/
def renMono (e : π → π') (f : η → η') : Mono (π × η) →* Poly (π' × η') where
  toFun m := X ⟨m.s.image (Prod.map e f)⟩
  map_one' := by simp only [Mono.one_s, Finset.image_empty]; rfl
  map_mul' m n := by simp only [Mono.mul_s, Finset.image_union]; rw [X_union]

/-- The renaming algebra map. -/
def ren (e : π → π') (f : η → η') : Poly (π × η) →ₐ[ZMod 2] Poly (π' × η') :=
  MonoidAlgebra.lift (ZMod 2) (Poly (π' × η')) (Mono (π × η)) (renMono e f)

theorem ren_X (e : π → π') (f : η → η') (m : Mono (π × η)) :
    ren e f (X m) = X ⟨m.s.image (Prod.map e f)⟩ := by
  rw [ren, X, MonoidAlgebra.lift_single, one_smul]; rfl

theorem ren_Xv (e : π → π') (f : η → η') (a : π × η) : ren e f (Xv a) = Xv (Prod.map e f a) := by
  rw [Xv, ren_X]; simp only [Finset.image_singleton]; rfl

theorem ren_rho (e : π → π') {f : η → η'} (hf : Function.Injective f) (H : Finset η) (p : π) :
    ren e f (rho H p) = rho (H.image f) (e p) := by
  rw [rho, map_sum, rho, Finset.sum_image (fun _ _ _ _ h => hf h)]
  exact Finset.sum_congr rfl fun h _ => by rw [x, ren_Xv]; rfl

/-- **Renaming invariance.**  An NS refutation of degree `D` of PHP on `P`, `H` gives one of PHP on `e P`, `f H`
for injective `e`, `f`. -/
theorem refutes_map {e : π → π'} {f : η → η'} (he : Function.Injective e) (hf : Function.Injective f) {D : ℕ}
    {P : Finset π} {H : Finset η} (h : Refutes D P H) : Refutes D (P.image e) (H.image f) := by
  have hg : Function.Injective (Prod.map e f) := he.prodMap hf
  have key : W D (phpGens P H) (P ×ˢ H) ≤
      (W D (phpGens (P.image e) (H.image f)) (P.image e ×ˢ H.image f)).comap (ren e f).toLinearMap := by
    rw [W, Submodule.span_le]
    rintro _ ⟨g, hgen, m, hm, hd, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, ren_X]
    have himg : ∀ a ∈ P ×ˢ H, Prod.map e f a ∈ P.image e ×ˢ H.image f := by
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 ha
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem e h1, Finset.mem_image_of_mem f h2⟩
    have hmU : (⟨m.s.image (Prod.map e f)⟩ : Mono (π' × η')).s ⊆ P.image e ×ˢ H.image f := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact himg a (hm ha)
    have hdeg : (⟨m.s.image (Prod.map e f)⟩ : Mono (π' × η')).deg ≤ m.deg := Finset.card_image_le
    rcases List.mem_append.1 hgen with hgen | hgen
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hgen
      have hpP := Finset.mem_toList.1 hp
      dsimp only at hd ⊢
      rw [map_add, map_one, ren_rho e hf]
      exact row_mem_W (pig_mem_gens (Finset.mem_image_of_mem e hpP)) hmU (by dsimp only; omega)
    · obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 hgen
      simp only [conflictPairs, Finset.mem_toList, Finset.mem_filter] at hab
      obtain ⟨hab', hne, hc⟩ := hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab'
      dsimp only at hd ⊢
      rw [map_mul, ren_Xv, ren_Xv]
      refine row_mem_W (conf_mem_gens (himg _ ha) (himg _ hb) (fun h => hne (hg h)) ?_) hmU (by dsimp only; omega)
      rcases hc with h | h
      · exact Or.inl (by simp [Prod.map, h])
      · exact Or.inr (by simp [Prod.map, h])
  have := key h
  rwa [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one] at this

end rename

/-! ## The canonical instance and `d(n+1) ≤ d(n) + 1` -/

/-- The canonical PHP_n (`n+1` pigeons `Fin (n+1)`, `n` holes `Fin n`) has an F2 NS refutation of degree `D`. -/
def RefutesFin (n D : ℕ) : Prop := Refutes D (univ : Finset (Fin (n + 1))) (univ : Finset (Fin n))

theorem refutesFin_mono {n D D' : ℕ} (h : D ≤ D') (hr : RefutesFin n D) : RefutesFin n D' :=
  W_mono_D h _ _ hr

/-- **`d(n+1) ≤ d(n) + 1`** (FINDING §2(d)), for the canonical instances: place the last pigeon in each hole, rename
the restriction back to PHP_n, and use `case_split`. -/
theorem refutesFin_succ {n D : ℕ} (h : RefutesFin n D) : RefutesFin (n + 1) (D + 1) := by
  refine case_split (p0 := Fin.last (n + 1)) (Finset.mem_univ _) fun hole _ => ?_
  have e1 : (univ : Finset (Fin (n + 2))).erase (Fin.last (n + 1)) = univ.image Fin.castSucc := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact Fin.exists_castSucc_eq.symm
  have e2 : (univ : Finset (Fin (n + 1))).erase hole = univ.image hole.succAbove := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact Fin.exists_succAbove_eq_iff.symm
  rw [e1, e2]
  exact refutes_map (Fin.castSucc_injective _) (Fin.succAbove_right_injective) h

theorem refutesFin_closed_form (t : ℕ) : RefutesFin (2 * 2 ^ t - 2) (2 ^ t) := by
  have hK : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  exact refutes_closed_form t _ _ (by simp) (by simp; omega)

theorem refutesFin_two_pow_sub_one (t : ℕ) : RefutesFin (2 * 2 ^ t - 1) (2 ^ t + 1) := by
  have hK : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have h := refutesFin_succ (refutesFin_closed_form t)
  rwa [show 2 * 2 ^ t - 2 + 1 = 2 * 2 ^ t - 1 by omega] at h

/-! ## The model refuses: PHP_2 has no degree-1 refutation -/

/-- The design for PHP_2 at degree 1: `ℓ(p) = coeff of 1 + Σ_i coeff of x_{i,0}`. -/
def ell2 : Poly (Fin 3 × Fin 2) →ₗ[ZMod 2] ZMod 2 where
  toFun p := p.coeff 1 + ∑ i : Fin 3, p.coeff ⟨{(i, 0)}⟩
  map_add' p q := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_add_distrib]; ring
  map_smul' r p := by
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]

theorem ell2_X (m : Mono (Fin 3 × Fin 2)) :
    ell2 (X m) = (if m = 1 then 1 else 0) + ∑ i : Fin 3, (if m = ⟨{(i, 0)}⟩ then 1 else 0) := by
  simp only [ell2, LinearMap.coe_mk, AddHom.coe_mk, coeff_X, Finsupp.single_apply]

/-- **PHP_2 has no F2 NS refutation of degree 1** (at budget 1 the only admitted rows are the pigeon axioms, and
`ell2` kills them while `ell2 1 = 1`). -/
theorem not_refutesFin_two_one : ¬ RefutesFin 2 1 := by
  intro h
  have hker : W 1 (phpGens (univ : Finset (Fin 3)) (univ : Finset (Fin 2))) (univ ×ˢ univ) ≤
      LinearMap.ker ell2 := by
    rw [W, Submodule.span_le]
    rintro _ ⟨g, hgen, m, hm, hd, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases List.mem_append.1 hgen with hgen | hgen
    · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hgen
      dsimp only at hd ⊢
      have hm1 : m = 1 := by
        have : m.s.card = 0 := by simp only [Mono.deg] at hd; omega
        exact Mono.ext (Finset.card_eq_zero.1 this)
      subst hm1
      rw [X_one, one_mul, rho, Fin.sum_univ_two, x, x, Xv, Xv, ← X_one]
      simp only [map_add]
      rw [ell2_X, ell2_X, ell2_X]
      fin_cases p <;> decide
    · obtain ⟨ab, _, rfl⟩ := List.mem_map.1 hgen
      dsimp only at hd
      omega
  have h1 := hker h
  rw [LinearMap.mem_ker, ← X_one, ell2_X] at h1
  exact absurd h1 (by decide)

/-- **`d(2) = 2` exactly, in Lean**: a degree-2 refutation exists and none of degree `< 2`. -/
theorem php2_exact : RefutesFin 2 2 ∧ ∀ D < 2, ¬ RefutesFin 2 D := by
  refine ⟨php2, fun D hD hr => not_refutesFin_two_one (refutesFin_mono (by omega) hr)⟩

/-! ## A second route for three instances: kernel-computed core, no generating functions or Lucas -/

theorem coreHolds_of_all {K : ℕ} (h : coreAllUV K (2 * K - 1) K K = true) : CoreHolds K :=
  fun _ _ hu hv => core_of_all h hu hv

/-- PHP_6 at degree 4 from `coreAll_K4` (no `genfun_sum`, no Lucas). -/
theorem php6_core : Refutes 4 (univ : Finset (Fin 7)) (univ : Finset (Fin 6)) := by
  obtain ⟨T, hTH, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin 6))) (n := 3) (by simp)
  exact refutes_of_core 4 (by norm_num) (coreHolds_of_all coreAll_K4) _ _ T hTH hT (by simp) (by simp)

/-- PHP_14 at degree 8 from `coreAll_K8`. -/
theorem php14_core : Refutes 8 (univ : Finset (Fin 15)) (univ : Finset (Fin 14)) := by
  obtain ⟨T, hTH, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin 14))) (n := 7) (by simp)
  exact refutes_of_core 8 (by norm_num) (coreHolds_of_all coreAll_K8) _ _ T hTH hT (by simp) (by simp)

/-- PHP_30 at degree 16 from `coreAll_K16`. -/
theorem php30_core : Refutes 16 (univ : Finset (Fin 31)) (univ : Finset (Fin 30)) := by
  obtain ⟨T, hTH, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin 30))) (n := 15) (by simp)
  exact refutes_of_core 16 (by norm_num) (coreHolds_of_all coreAll_K16) _ _ T hTH hT (by simp) (by simp)

end Rung1
