import TheoremI.Model
import Rung1.Binom

/-!
# The closed-form identity in the hole variables (pvnp-rung1-001 FINDING §2(c))

24 October 2026.

We work in `ENS.Poly η` (lean-theorem-i-002's Boolean ring `F2[V]/(v² - v)`, here with one variable `Q_h` per hole
`h : η`).  FINDING §2(c) proves the identity "as a function on {0,1}^n"; this file makes that step rigorous:

* `evHom`             : evaluation at the 0/1 point `S` (the set of variables equal to 1), an algebra map
  `Poly η → (Finset η → ZMod 2)`, `X m ↦ [m ⊆ S]`.
* `eq_zero_of_ev`     : a multilinear polynomial over F2 vanishing at every 0/1 point is `0` (minimal-monomial argument).
* `esym H k`          : `e_k(Q)`, the k-th elementary symmetric polynomial in the hole variables of `H`.
* `holeCert H T K N`  : `Σ_{A ⊆ T} Q_A · Σ_{k=1}^{K-|A|} C(K-|A|, k) · (e_k(Q) + C(N, k))`, the right-hand side of
  FINDING §2(c) with `Q_h` in place of `q_h`.
* `holeCert_eq_one_of_core` : the identity from the numerical core `CoreHolds K` (any `K ≥ 1`).
* `holeCert_eq_one`   : for `K = 2^t`, `|H| = 2K - 2`, `T ⊆ H`, `|T| = K - 1`, `N = 2K - 1`: `holeCert H T K N = 1`.
-/

open Finset

noncomputable section

namespace Rung1

open ENS

variable {η : Type*} [DecidableEq η]

/-! ## Evaluation at 0/1 points -/

/-- `X m ↦ (S ↦ [m ⊆ S])` as a monoid map. -/
def evMono : Mono η →* (Finset η → ZMod 2) where
  toFun m := fun S => if m.s ⊆ S then 1 else 0
  map_one' := by funext S; simp
  map_mul' m n := by
    funext S
    simp only [Mono.mul_s, Finset.union_subset_iff, Pi.mul_apply]
    split_ifs <;> simp_all

/-- Evaluation at all 0/1 points at once. -/
def evHom : Poly η →ₐ[ZMod 2] (Finset η → ZMod 2) := MonoidAlgebra.lift (ZMod 2) (Finset η → ZMod 2) (Mono η) evMono

theorem ev_X (m : Mono η) (S : Finset η) : evHom (X m) S = if m.s ⊆ S then 1 else 0 := by
  simp [evHom, X, evMono]

theorem ev_add (p q : Poly η) (S : Finset η) : evHom (p + q) S = evHom p S + evHom q S := by
  rw [map_add]; rfl
theorem ev_mul (p q : Poly η) (S : Finset η) : evHom (p * q) S = evHom p S * evHom q S := by
  rw [map_mul]; rfl
theorem ev_smul (r : ZMod 2) (p : Poly η) (S : Finset η) : evHom (r • p) S = r * evHom p S := by
  rw [map_smul]; rfl
theorem ev_one (S : Finset η) : evHom (1 : Poly η) S = 1 := by
  rw [map_one]; rfl
theorem ev_sum {ι : Type*} (s : Finset ι) (f : ι → Poly η) (S : Finset η) :
    evHom (∑ i ∈ s, f i) S = ∑ i ∈ s, evHom (f i) S := by
  rw [map_sum, Finset.sum_apply]

/-- **A multilinear polynomial over F2 that vanishes at every 0/1 point is zero.**  Take a support monomial `m₀`
of least degree and evaluate at `S = m₀`: every other support monomial below `m₀` would have smaller degree. -/
theorem eq_zero_of_ev (p : Poly η) (h : ∀ S, evHom p S = 0) : p = 0 := by
  by_contra hp
  have hne : p.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact hp (MonoidAlgebra.coeff_injective (by rw [h0, MonoidAlgebra.coeff_zero]))
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image p.coeff.support (fun m => m.s.card) hne
  have hsum : evHom p m₀.s = ∑ m ∈ p.coeff.support, p.coeff m * (if m.s ⊆ m₀.s then 1 else 0) := by
    conv_lhs => rw [eq_sum_X p]
    rw [ev_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ev_smul, ev_X]
  rw [Finset.sum_eq_single m₀] at hsum
  · rw [if_pos subset_rfl, mul_one, h] at hsum
    exact (Finsupp.mem_support_iff.1 hm₀) hsum.symm
  · intro m hm hne'
    rw [if_neg, mul_zero]
    intro hsub
    have hss : m.s ⊂ m₀.s := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => hne' (Mono.ext he)⟩
    exact absurd (hmin m hm) (not_le.2 (Finset.card_lt_card hss))
  · intro h'; exact absurd hm₀ h'

theorem eq_of_ev {p q : Poly η} (h : ∀ S, evHom p S = evHom q S) : p = q := by
  have := eq_zero_of_ev (p - q) fun S => by rw [map_sub, Pi.sub_apply, h S, sub_self]
  exact sub_eq_zero.1 this

/-! ## The certificate in the hole variables -/

/-- `e_k(Q) = Σ_{B ⊆ H, |B| = k} Q_B`. -/
def esym (H : Finset η) (k : ℕ) : Poly η := ∑ B ∈ H.powersetCard k, X ⟨B⟩

/-- The closed form of FINDING §2(c) in the hole variables:
`Σ_{A ⊆ T} Q_A · Σ_{k=1}^{K-|A|} C(K-|A|, k) · (e_k(Q) + C(N, k))`. -/
def holeCert (H T : Finset η) (K N : ℕ) : Poly η :=
  ∑ A ∈ T.powerset, X ⟨A⟩ * ∑ k ∈ Icc 1 (K - A.card), c (K - A.card) k • (esym H k + c N k • 1)

theorem ev_esym (H : Finset η) (k : ℕ) (S : Finset η) : evHom (esym H k) S = c (H ∩ S).card k := by
  rw [esym, ev_sum]
  simp only [ev_X]
  rw [Finset.sum_boole]
  have : (H.powersetCard k).filter (fun B => B ⊆ S) = (H ∩ S).powersetCard k := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]; tauto
  rw [this, Finset.card_powersetCard]

theorem powerset_filter_subset (T S : Finset η) : T.powerset.filter (fun A => A ⊆ S) = (T ∩ S).powerset := by
  ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]

/-- The value of `holeCert` at the 0/1 point `S`: the numerical sum of `Binom.lean` with `u = |T ∩ S|` and
weight `w = |H ∩ S|`. -/
theorem ev_holeCert (H T : Finset η) (K N : ℕ) (S : Finset η) :
    evHom (holeCert H T K N) S = ∑ a ∈ range ((T ∩ S).card + 1), c (T ∩ S).card a *
      ∑ k ∈ Icc 1 (K - a), c (K - a) k * (c (H ∩ S).card k + c N k) := by
  rw [holeCert, ev_sum]
  simp only [ev_mul, ev_X, ev_sum, ev_smul, ev_add, ev_esym, ev_one, mul_one, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, powerset_filter_subset]
  rw [Finset.sum_powerset_apply_card (fun a => ∑ k ∈ Icc 1 (K - a), c (K - a) k * (c (H ∩ S).card k + c N k))]
  simp only [nsmul_eq_mul]

/-- The numerical core at `K` (the hypothesis through which the closed form depends on binomial arithmetic). -/
def CoreHolds (K : ℕ) : Prop :=
  ∀ u v, u < K → v < K → ∑ a ∈ range (u + 1), c u a *
    ∑ k ∈ Icc 1 (K - a), c (K - a) k * (c (u + v) k + c (2 * K - 1) k) = 1

/-- `CoreHolds (2^t)` for every `t` (generating functions + Lucas, `Binom.lean`). -/
theorem coreHolds_two_pow (t : ℕ) : CoreHolds (2 ^ t) := fun u v hu hv => core_eq_one t u v hu hv

/-- **The closed-form identity in the hole variables, from the numerical core.**  If `CoreHolds K` (`K ≥ 1`), a
hole set `H` with `|H| = 2K - 2`, `T ⊆ H` with `|T| = K - 1`, and `N = 2K - 1`, then
`Σ_{A ⊆ T} Q_A Σ_{k=1}^{K-|A|} C(K-|A|, k) (e_k(Q) + C(N, k)) = 1` in `F2[Q]/(Q² - Q)`. -/
theorem holeCert_eq_one_of_core (K : ℕ) (hK1 : 1 ≤ K) (hcore : CoreHolds K) (H T : Finset η) (hTH : T ⊆ H)
    (hT : T.card = K - 1) (hH : H.card = 2 * K - 2) : holeCert H T K (2 * K - 1) = 1 := by
  refine eq_of_ev fun S => ?_
  rw [ev_holeCert, ev_one]
  set u := (T ∩ S).card with hu
  have hTS : T ∩ S ⊆ H ∩ S := Finset.inter_subset_inter_right hTH
  have huw : u ≤ (H ∩ S).card := Finset.card_le_card hTS
  have hvle : (H ∩ S).card - u ≤ K - 1 := by
    have h1 : (H ∩ S).card - u = ((H ∩ S) \ (T ∩ S)).card := (Finset.card_sdiff_of_subset hTS).symm
    have h2 : (H ∩ S) \ (T ∩ S) ⊆ H \ T := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
      exact ⟨hx.1.1, fun hxT => hx.2 ⟨hxT, hx.1.2⟩⟩
    have h3 : (H \ T).card = H.card - T.card := Finset.card_sdiff_of_subset hTH
    have := Finset.card_le_card h2
    omega
  have huT : u ≤ K - 1 := hT ▸ Finset.card_le_card Finset.inter_subset_left
  have hcore' := hcore u ((H ∩ S).card - u) (by omega) (by omega)
  rwa [show u + ((H ∩ S).card - u) = (H ∩ S).card by omega] at hcore'

/-- **The closed-form identity in the hole variables.**  For `K = 2^t`, a hole set `H` with `|H| = 2K - 2`, any
`T ⊆ H` with `|T| = K - 1`, and `N = 2K - 1` pigeons:
`Σ_{A ⊆ T} Q_A Σ_{k=1}^{K-|A|} C(K-|A|, k) (e_k(Q) + C(N, k)) = 1` in `F2[Q]/(Q² - Q)`. -/
theorem holeCert_eq_one (t : ℕ) (H T : Finset η) (hTH : T ⊆ H) (hT : T.card = 2 ^ t - 1)
    (hH : H.card = 2 * 2 ^ t - 2) : holeCert H T (2 ^ t) (2 * 2 ^ t - 1) = 1 :=
  holeCert_eq_one_of_core (2 ^ t) Nat.one_le_two_pow (coreHolds_two_pow t) H T hTH hT hH

end Rung1
