import Rung1.PHP

/-!
# The closed-form certificate: PHP_{2K-2} has an F2 NS refutation of degree K (pvnp-rung1-001 FINDING §2(a)-(c))

24 October 2026.

* `prod_lineSum_sub`  : FINDING §2(a), both expansions at once.  For a projection `f` (`Prod.snd`: holes,
  `Prod.fst`: pigeons) and a set of lines `B`, `Π_{c ∈ B} (Σ_{f a = c} x_a)` equals the sum of the partial matchings
  whose `f`-image is `B`, modulo non-matching monomials of degree `≤ |B|`.
* `esymQ_sub_esymRho_mem_Bad` : `e_k(q) - e_k(ρ) ∈ Bad_k` (both are `M_k`, the sum of all k-matchings).
* `phpCert_eq_one`    : **the closed form, FINDING §2(c), exactly in the Boolean ring**:
  `Σ_{A ⊆ T} q_A Σ_{k=1}^{K-|A|} C(K-|A|, k) (e_k(q) + C(n+1, k)) = 1` for `K = 2^t`, `n = 2K - 2`, `|T| = K - 1`.
* `refutes_of_phpCert`, `refutes_closed_form` : **PHP_{2K-2} has an NS refutation of degree K over F2**, in the
  model of lean-theorem-i-002, for every `t` (any pigeon type, any hole type).
-/

open Finset

noncomputable section

namespace Rung1

open ENS

variable {π η : Type*} [DecidableEq π] [DecidableEq η]

/-! ## Line sums and matchings with a prescribed image -/

section lines

variable {γ : Type*} [DecidableEq γ]

/-- The line sum `Σ_{a ∈ O, f a = c} x_a`. -/
def lineSum (O : Finset (π × η)) (f : π × η → γ) (c : γ) : Poly (π × η) := ∑ a ∈ O.filter (fun a => f a = c), Xv a

/-- The partial matchings inside `O` whose `f`-image is `B`. -/
def matchImg (O : Finset (π × η)) (f : π × η → γ) (B : Finset γ) : Finset (Finset (π × η)) :=
  O.powerset.filter fun m => IsMatching m ∧ m.image f = B

/-- The `k`-matchings inside `O`. -/
def matchK (O : Finset (π × η)) (k : ℕ) : Finset (Finset (π × η)) :=
  O.powerset.filter fun m => IsMatching m ∧ m.card = k

/-- `f` identifies only variables that share a pigeon or a hole (true for `Prod.fst` and `Prod.snd`). -/
def LineProj (f : π × η → γ) : Prop := ∀ a b, f a = f b → (a.1 = b.1 ∨ a.2 = b.2)

theorem injOn_of_matching {f : π × η → γ} (hf : LineProj f) {m : Finset (π × η)} (hm : IsMatching m) :
    Set.InjOn f m := fun a ha b hb hab => hm a ha b hb (hf a b hab)

theorem card_image_of_matching {f : π × η → γ} (hf : LineProj f) {m : Finset (π × η)} (hm : IsMatching m) :
    (m.image f).card = m.card := Finset.card_image_of_injOn (injOn_of_matching hf hm)

theorem matchImg_empty (O : Finset (π × η)) (f : π × η → γ) : matchImg O f ∅ = {∅} := by
  ext m
  simp only [matchImg, Finset.mem_filter, Finset.mem_powerset, Finset.image_eq_empty, Finset.mem_singleton]
  constructor
  · exact fun h => h.2.2
  · rintro rfl; exact ⟨Finset.empty_subset _, isMatching_empty, rfl⟩

theorem image_erase_of_matching {f : π × η → γ} (hf : LineProj f) {m : Finset (π × η)} (hm : IsMatching m)
    {a : π × η} (ha : a ∈ m) : (m.erase a).image f = (m.image f).erase (f a) := by
  ext c
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨y, ⟨hya, hy⟩, rfl⟩
    exact ⟨fun he => hya (injOn_of_matching hf hm hy ha he), y, hy, rfl⟩
  · rintro ⟨hc, y, hy, rfl⟩
    exact ⟨y, ⟨fun hya => hc (hya ▸ rfl), hy⟩, rfl⟩

/-- **FINDING §2(a), the expansion of a product of line sums.** Modulo non-matching monomials of degree `≤ |B|`,
`Π_{c ∈ B} lineSum c` is the sum of the partial matchings with `f`-image `B`. -/
theorem prod_lineSum_sub (P : Finset π) (H : Finset η) {f : π × η → γ} (hf : LineProj f) (B : Finset γ) :
    (∏ c ∈ B, lineSum (P ×ˢ H) f c) - ∑ m ∈ matchImg (P ×ˢ H) f B, X ⟨m⟩ ∈ Bad P H B.card := by
  set O := P ×ˢ H with hO
  induction B using Finset.induction_on with
  | empty =>
    rw [matchImg_empty, Finset.sum_singleton, Finset.prod_empty]
    have : X (⟨∅⟩ : Mono (π × η)) = 1 := rfl
    rw [this, sub_self]; exact Submodule.zero_mem _
  | insert b B hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb]
    set PB := ∏ c ∈ B, lineSum O f c
    set SB := ∑ m ∈ matchImg O f B, X ⟨m⟩
    -- the line sum over `b` times the matchings of `B`
    set pairs := (O.filter fun a => f a = b) ×ˢ matchImg O f B
    have hexp : lineSum O f b * SB = ∑ p ∈ pairs, X ⟨insert p.1 p.2⟩ := by
      rw [lineSum, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => Xv_mul_X a m
    have hsplit := Finset.sum_filter_add_sum_filter_not pairs (fun p => IsMatching (insert p.1 p.2))
      (fun p => X ⟨insert p.1 p.2⟩)
    -- the matching part is exactly the matchings of `insert b B`
    have hgood : ∑ p ∈ pairs.filter (fun p => IsMatching (insert p.1 p.2)), X ⟨insert p.1 p.2⟩ =
        ∑ m ∈ matchImg O f (insert b B), X ⟨m⟩ := by
      refine Finset.sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨a, m⟩ hp
        simp only [pairs, Finset.mem_filter, Finset.mem_product, matchImg, Finset.mem_powerset] at hp ⊢
        obtain ⟨⟨⟨haO, hab⟩, hmO, _, hmB⟩, hgood⟩ := hp
        exact ⟨Finset.insert_subset haO hmO, hgood, by rw [Finset.image_insert, hab, hmB]⟩
      · rintro ⟨a, m⟩ hp ⟨a', m'⟩ hp' heq
        simp only [pairs, Finset.mem_filter, Finset.mem_product, matchImg, Finset.mem_powerset] at hp hp' heq
        obtain ⟨⟨⟨_, hab⟩, _, _, hmB⟩, _⟩ := hp
        obtain ⟨⟨⟨_, hab'⟩, _, _, hmB'⟩, _⟩ := hp'
        have ham : a ∉ m := fun h => hb (hmB ▸ hab ▸ Finset.mem_image_of_mem f h)
        have ham' : a' ∉ m' := fun h => hb (hmB' ▸ hab' ▸ Finset.mem_image_of_mem f h)
        have haa : a = a' := by
          have : a ∈ insert a' m' := heq ▸ Finset.mem_insert_self a m
          rcases Finset.mem_insert.1 this with h | h
          · exact h
          · exact absurd (hmB' ▸ hab ▸ Finset.mem_image_of_mem f h) hb
        subst haa
        have : m = m' := by
          rw [← Finset.erase_insert ham, heq, Finset.erase_insert ham']
        rw [this]
      · intro m' hm'
        simp only [matchImg, Finset.mem_filter, Finset.mem_powerset] at hm'
        obtain ⟨hm'O, hm'M, hm'B⟩ := hm'
        have hbim : b ∈ m'.image f := hm'B ▸ Finset.mem_insert_self b B
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 hbim
        refine ⟨(a, m'.erase a), ?_, by simp [Finset.insert_erase ha]⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_product, matchImg, Finset.mem_powerset]
        refine ⟨⟨⟨hm'O ha, hab⟩, (Finset.erase_subset _ _).trans hm'O, hm'M.mono (Finset.erase_subset _ _), ?_⟩, ?_⟩
        · rw [image_erase_of_matching hf hm'M ha, hm'B, hab, Finset.erase_insert hb]
        · rw [Finset.insert_erase ha]; exact hm'M
    -- the non-matching part is in `Bad`
    have hbad : ∑ p ∈ pairs.filter (fun p => ¬ IsMatching (insert p.1 p.2)), X ⟨insert p.1 p.2⟩ ∈
        Bad P H (B.card + 1) := by
      refine Submodule.sum_mem _ fun p hp => ?_
      simp only [pairs, Finset.mem_filter, Finset.mem_product, matchImg, Finset.mem_powerset] at hp
      obtain ⟨⟨⟨haO, _⟩, hmO, hmM, hmB⟩, hnot⟩ := hp
      refine X_mem_Bad (Finset.insert_subset haO hmO) hnot ?_
      have := Finset.card_insert_le p.1 p.2
      have hc : p.2.card = B.card := by rw [← card_image_of_matching hf hmM, hmB]
      omega
    have hPB : lineSum O f b * (PB - SB) ∈ Bad P H (B.card + 1) :=
      mul_mem_Bad (Poly.DegLE.sum _ _ fun a _ => Poly.degLE_X (by simp [Mono.deg]))
        (Poly.VarsIn.sum _ _ fun a ha => Poly.varsIn_X (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 ha).1)) ih
    have : lineSum O f b * PB - ∑ m ∈ matchImg O f (insert b B), X ⟨m⟩ =
        lineSum O f b * (PB - SB) +
          ∑ p ∈ pairs.filter (fun p => ¬ IsMatching (insert p.1 p.2)), X ⟨insert p.1 p.2⟩ := by
      rw [← hgood, mul_sub, hexp, ← hsplit]; ring
    rw [this]
    exact Submodule.add_mem _ hPB hbad

/-- Grouping the `k`-matchings by their `f`-image. -/
theorem sum_matchImg (O : Finset (π × η)) {f : π × η → γ} (hf : LineProj f) (L : Finset γ)
    (hL : ∀ a ∈ O, f a ∈ L) (k : ℕ) :
    ∑ B ∈ L.powersetCard k, ∑ m ∈ matchImg O f B, X ⟨m⟩ = ∑ m ∈ matchK O k, X ⟨m⟩ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := matchK O k) (t := L.powersetCard k) (g := fun m => m.image f)]
  · refine Finset.sum_congr rfl fun B hB => Finset.sum_congr ?_ fun _ _ => rfl
    have hBk := (Finset.mem_powersetCard.1 hB).2
    ext m
    simp only [matchImg, matchK, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hmO, hmM, hmB⟩
      exact ⟨⟨hmO, hmM, by rw [← card_image_of_matching hf hmM, hmB, hBk]⟩, hmB⟩
    · rintro ⟨⟨hmO, hmM, _⟩, hmB⟩
      exact ⟨hmO, hmM, hmB⟩
  · intro m hm
    simp only [matchK, Finset.mem_filter, Finset.mem_powerset] at hm
    refine Finset.mem_powersetCard.2 ⟨?_, by rw [card_image_of_matching hf hm.2.1, hm.2.2]⟩
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    exact hL a (hm.1 ha)

end lines

theorem lineProj_fst : LineProj (Prod.fst : π × η → π) := fun _ _ h => Or.inl h
theorem lineProj_snd : LineProj (Prod.snd : π × η → η) := fun _ _ h => Or.inr h

theorem lineSum_snd (P : Finset π) {H : Finset η} {h : η} (hh : h ∈ H) :
    lineSum (P ×ˢ H) Prod.snd h = q P h := by
  rw [lineSum, Finset.sum_filter, Finset.sum_product, q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq' H h, if_pos hh]; rfl

theorem lineSum_fst {P : Finset π} (H : Finset η) {p : π} (hp : p ∈ P) :
    lineSum (P ×ˢ H) Prod.fst p = rho H p := by
  rw [lineSum, Finset.sum_filter, Finset.sum_product, Finset.sum_comm, rho]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_ite_eq' P p, if_pos hp]; rfl

/-- `e_k(q) = Σ_{B ⊆ H, |B| = k} Π_{h ∈ B} q_h`. -/
def esymQ (P : Finset π) (H : Finset η) (k : ℕ) : Poly (π × η) := ∑ B ∈ H.powersetCard k, ∏ h ∈ B, q P h

theorem esymQ_sub_matchK (P : Finset π) (H : Finset η) (k : ℕ) :
    esymQ P H k - ∑ m ∈ matchK (P ×ˢ H) k, X ⟨m⟩ ∈ Bad P H k := by
  rw [← sum_matchImg (P ×ˢ H) lineProj_snd H (fun a ha => (Finset.mem_product.1 ha).2) k, esymQ,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun B hB => ?_
  obtain ⟨hBH, hBk⟩ := Finset.mem_powersetCard.1 hB
  rw [← Finset.prod_congr rfl fun h hh => lineSum_snd P (hBH hh), ← hBk]
  exact prod_lineSum_sub P H lineProj_snd B

theorem esymRho_sub_matchK (P : Finset π) (H : Finset η) (k : ℕ) :
    esymRho P H k - ∑ m ∈ matchK (P ×ˢ H) k, X ⟨m⟩ ∈ Bad P H k := by
  rw [← sum_matchImg (P ×ˢ H) lineProj_fst P (fun a ha => (Finset.mem_product.1 ha).1) k, esymRho,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun S hS => ?_
  obtain ⟨hSP, hSk⟩ := Finset.mem_powersetCard.1 hS
  rw [← Finset.prod_congr rfl fun p hp => lineSum_fst H (hSP hp), ← hSk]
  exact prod_lineSum_sub P H lineProj_fst S

/-- **FINDING §2(a)**: `e_k(q) ≡ e_k(ρ)` modulo non-matching monomials of degree `≤ k` (both are `M_k`). -/
theorem esymQ_sub_esymRho_mem_Bad (P : Finset π) (H : Finset η) (k : ℕ) :
    esymQ P H k - esymRho P H k ∈ Bad P H k := by
  have := Submodule.sub_mem _ (esymQ_sub_matchK P H k) (esymRho_sub_matchK P H k)
  rwa [sub_sub_sub_cancel_right] at this

/-! ## The closed form and the refutation -/

/-- **The closed-form certificate of FINDING §2(c)** in the PHP variables:
`Σ_{A ⊆ T} q_A · Σ_{k=1}^{K-|A|} C(K-|A|, k) · (e_k(q) + C(|P|, k))`. -/
def phpCert (P : Finset π) (H T : Finset η) (K : ℕ) : Poly (π × η) :=
  ∑ A ∈ T.powerset, (∏ h ∈ A, q P h) * ∑ k ∈ Icc 1 (K - A.card), c (K - A.card) k • (esymQ P H k + c P.card k • 1)

theorem phi_esym (P : Finset π) (H : Finset η) (k : ℕ) : phi P (esym H k) = esymQ P H k := by
  rw [esym, map_sum, esymQ]
  exact Finset.sum_congr rfl fun B _ => phi_X P _

/-- **The closed form equals 1, exactly in `F2[x]/(x² - x)`**, from the numerical core `CoreHolds K`
(FINDING §2(c) states it in the rook algebra; the Boolean ring is finer).  `|H| = 2K - 2`, `|P| = 2K - 1`,
`T ⊆ H`, `|T| = K - 1`. -/
theorem phpCert_eq_one_of_core (K : ℕ) (hK1 : 1 ≤ K) (hcore : CoreHolds K) (P : Finset π) (H T : Finset η)
    (hTH : T ⊆ H) (hT : T.card = K - 1) (hH : H.card = 2 * K - 2) (hP : P.card = 2 * K - 1) :
    phpCert P H T K = 1 := by
  have h := congrArg (phi P) (holeCert_eq_one_of_core K hK1 hcore H T hTH hT hH)
  rw [map_one] at h
  rw [← h, holeCert, map_sum, phpCert, hP]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_mul, phi_X, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_add, map_smul, map_one, phi_esym]

/-- **The closed form equals 1** for `K = 2^t`, `|H| = 2K - 2`, `|P| = 2K - 1`, `T ⊆ H`, `|T| = K - 1`. -/
theorem phpCert_eq_one (t : ℕ) (P : Finset π) (H T : Finset η) (hTH : T ⊆ H) (hT : T.card = 2 ^ t - 1)
    (hH : H.card = 2 * 2 ^ t - 2) (hP : P.card = 2 * 2 ^ t - 1) : phpCert P H T (2 ^ t) = 1 :=
  phpCert_eq_one_of_core (2 ^ t) Nat.one_le_two_pow (coreHolds_two_pow t) P H T hTH hT hH hP

/-- Each summand `q_A (e_k(q) + C(|P|, k))` of the closed form lies in `W_{|A| + k}`: the `e_k(ρ)` part by the
telescoping lemma (§2(b)), the difference `e_k(q) - e_k(ρ)` by the rook bridge. -/
theorem summand_mem (P : Finset π) (H : Finset η) {A : Finset η} (hA : A ⊆ H) (k : ℕ) :
    (∏ h ∈ A, q P h) * (esymQ P H k + c P.card k • 1) ∈ W (k + A.card) (phpGens P H) (P ×ˢ H) := by
  have hdeg := prod_degLE A (q P) fun h _ => q_degLE P h
  have hvar := prod_varsIn A (q P) (U := P ×ˢ H) fun h hh => q_varsIn (hA hh)
  have heq : (∏ h ∈ A, q P h) * (esymQ P H k + c P.card k • 1) =
      (∏ h ∈ A, q P h) * (esymRho P H k + c P.card k • 1) + (∏ h ∈ A, q P h) * (esymQ P H k - esymRho P H k) := by
    ring
  rw [heq]
  exact Submodule.add_mem _ (mul_mem_W hdeg hvar (esymRho_add_mem P H k))
    (Bad_le_W P H _ (mul_mem_Bad hdeg hvar (esymQ_sub_esymRho_mem_Bad P H k)))

/-- **PHP_{2K-2} has an NS refutation of degree K over F2, witnessed by the closed form**, for any `K ≥ 1`
satisfying the numerical core and any `T`. -/
theorem refutes_of_core (K : ℕ) (hK1 : 1 ≤ K) (hcore : CoreHolds K) (P : Finset π) (H T : Finset η)
    (hTH : T ⊆ H) (hT : T.card = K - 1) (hH : H.card = 2 * K - 2) (hP : P.card = 2 * K - 1) : Refutes K P H := by
  rw [Refutes, R, ← phpCert_eq_one_of_core K hK1 hcore P H T hTH hT hH hP, phpCert]
  refine Submodule.sum_mem _ fun A hA => ?_
  have hAT : A ⊆ T := Finset.mem_powerset.1 hA
  have hAK : A.card ≤ K - 1 := hT ▸ Finset.card_le_card hAT
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hk' := (Finset.mem_Icc.1 hk).2
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ (W_mono_D ?_ _ _ (summand_mem P H (hAT.trans hTH) k))
  omega

/-- **PHP_{2K-2} has an NS refutation of degree K over F2, witnessed by the closed form** (`K = 2^t`, any `T`). -/
theorem refutes_of_phpCert (t : ℕ) (P : Finset π) (H T : Finset η) (hTH : T ⊆ H) (hT : T.card = 2 ^ t - 1)
    (hH : H.card = 2 * 2 ^ t - 2) (hP : P.card = 2 * 2 ^ t - 1) : Refutes (2 ^ t) P H :=
  refutes_of_core (2 ^ t) Nat.one_le_two_pow (coreHolds_two_pow t) P H T hTH hT hH hP

/-- **Theorem (pvnp-rung1-001, upper bound of `d(2^(t+1) - 2) = 2^t`).**  For every `t`, functional PHP with
`2K - 1` pigeons and `2K - 2` holes, `K = 2^t`, has an F2 Nullstellensatz refutation of degree `K`. -/
theorem refutes_closed_form (t : ℕ) (P : Finset π) (H : Finset η) (hH : H.card = 2 * 2 ^ t - 2)
    (hP : P.card = 2 * 2 ^ t - 1) : Refutes (2 ^ t) P H := by
  obtain ⟨T, hTH, hT⟩ := Finset.exists_subset_card_eq (s := H) (n := 2 ^ t - 1) (by omega)
  exact refutes_of_phpCert t P H T hTH hT hH hP

end Rung1
