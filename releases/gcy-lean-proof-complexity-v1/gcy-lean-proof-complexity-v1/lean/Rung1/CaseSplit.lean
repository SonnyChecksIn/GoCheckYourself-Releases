import Rung1.ClosedForm

/-!
# The case-split lemma `d(n+1) ≤ d(n) + 1` and the family `d(2^(t+1) - 1) ≤ 2^t + 1` (FINDING §2(d))

24 October 2026.

* `mul_x_mem_W`      : multiplying any admitted row of the instance left after pigeon `p0` is placed in hole `h`
  (pigeons `P \ {p0}`, holes `H \ {h}`) by `x_{p0,h}` gives an element of `W_{D+1}` of the full instance: the
  restricted `ρ'_p` becomes the full `ρ_p` because `x_{p0,h} x_{p,h}` is a conflict (rook bridge).
* `case_split`       : refutations of degree `D` of every such restriction give a refutation of degree `D + 1`
  (multiply by `x_{p0,h}`, sum over `h`, add `ρ_{p0} - 1`).
* `case_split_card`  : `d(n+1) ≤ d(n) + 1` in cardinality form.
* `refutes_two_pow_sub_one` : PHP_{2^(t+1) - 1} has an F2 NS refutation of degree `2^t + 1`.
-/

open Finset

noncomputable section

namespace Rung1

open ENS

variable {π η : Type*} [DecidableEq π] [DecidableEq η]

theorem rho_erase {H : Finset η} {h : η} (hh : h ∈ H) (p : π) : rho (H.erase h) p = rho H p + x p h := by
  rw [rho, rho, ← Finset.sum_erase_add H _ hh, add_assoc, add_self', add_zero]

/-- Multiplying the admitted rows of the restricted instance by `x_{p0,h}` lands in `W_{D+1}` of the full one. -/
theorem mul_x_mem_W {P : Finset π} {H : Finset η} {p0 : π} {h : η} (hp0 : p0 ∈ P) (hh : h ∈ H) (D : ℕ) :
    W D (phpGens (P.erase p0) (H.erase h)) ((P.erase p0) ×ˢ (H.erase h)) ≤
      (W (D + 1) (phpGens P H) (P ×ˢ H)).comap (LinearMap.mulLeft (ZMod 2) (x p0 h)) := by
  have hsub : (P.erase p0) ×ˢ (H.erase h) ⊆ P ×ˢ H :=
    Finset.product_subset_product (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hx1 := x_degLE p0 h
  have hxU : (x p0 h).VarsIn (P ×ˢ H) := x_varsIn hp0 hh
  rw [W, Submodule.span_le]
  rintro _ ⟨f, hf, m, hm, hd, rfl⟩
  show x p0 h * (X m * f.poly) ∈ W (D + 1) (phpGens P H) (P ×ˢ H)
  have hmU : m.s ⊆ P ×ˢ H := hm.trans hsub
  rcases List.mem_append.1 hf with hf | hf
  · -- a pigeon axiom `ρ'_p + 1` of the restricted instance, `p ≠ p0`
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    have hp' := Finset.mem_toList.1 hp
    have hpp0 : p ≠ p0 := Finset.ne_of_mem_erase hp'
    have hpP : p ∈ P := Finset.mem_of_mem_erase hp'
    simp only at hd ⊢
    rw [rho_erase hh, add_right_comm, mul_add, mul_add]
    refine Submodule.add_mem _ (mul_row_mem_W hx1 hxU (pig_mem_gens hpP) hmU (by dsimp only at hd ⊢; omega)) ?_
    have heq : x p0 h * (X m * x p h) = X ⟨insert (p0, h) (insert (p, h) m.s)⟩ := by
      rw [show x p0 h * (X m * x p h) = Xv (p0, h) * (Xv (p, h) * X ⟨m.s⟩) by rw [x, x]; ring,
        Xv_mul_X, Xv_mul_X]
    rw [heq]
    refine bad_mem_W ?_ ?_ ?_
    · refine Finset.insert_subset (by simp [hp0, hh]) (Finset.insert_subset (by simp [hpP, hh]) hmU)
    · intro hM
      have := hM (p0, h) (Finset.mem_insert_self _ _) (p, h)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Or.inr rfl)
      exact hpp0 (congrArg Prod.fst this).symm
    · have h1 := Finset.card_insert_le (p0, h) (insert (p, h) m.s)
      have h2 := Finset.card_insert_le (p, h) m.s
      simp only [Mono.deg] at hd
      omega
  · -- a conflict `x_a x_b` of the restricted instance is a conflict of the full one
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 hf
    simp only [conflictPairs, Finset.mem_toList, Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨⟨ha, hb⟩, hne, hc⟩ := hab
    exact mul_row_mem_W hx1 hxU (conf_mem_gens (hsub (Finset.mem_product.2 ha)) (hsub (Finset.mem_product.2 hb))
      hne hc) hmU (by dsimp only at hd ⊢; omega)

/-- **Case-split lemma (FINDING §2(d)).**  If, for some pigeon `p0`, every instance obtained by placing `p0` in a
hole `h` has an NS refutation of degree `D`, then the full instance has one of degree `D + 1`. -/
theorem case_split {P : Finset π} {H : Finset η} {p0 : π} (hp0 : p0 ∈ P) {D : ℕ}
    (hr : ∀ h ∈ H, Refutes D (P.erase p0) (H.erase h)) : Refutes (D + 1) P H := by
  have hx : ∀ h ∈ H, x p0 h ∈ W (D + 1) (phpGens P H) (P ×ˢ H) := by
    intro h hh
    have := mul_x_mem_W hp0 hh D (hr h hh)
    simpa using this
  have hrho : rho H p0 ∈ W (D + 1) (phpGens P H) (P ×ˢ H) := Submodule.sum_mem _ hx
  have hgen : rho H p0 + 1 ∈ W (D + 1) (phpGens P H) (P ×ˢ H) := by
    have := row_mem_W (D := D + 1) (U := P ×ˢ H) (pig_mem_gens (H := H) hp0) (m := (1 : Mono (π × η)))
      (by simp) (by simp [Mono.deg])
    simpa using this
  have : (1 : Poly (π × η)) = (rho H p0 + 1) + rho H p0 := by
    rw [add_comm (rho H p0) 1, add_assoc, add_self', add_zero]
  rw [Refutes, R, this]
  exact Submodule.add_mem _ hgen hrho

/-- **`d(n+1) ≤ d(n) + 1`** (cardinality form, for fixed pigeon and hole types). -/
theorem case_split_card {n D : ℕ}
    (hn : ∀ (P : Finset π) (H : Finset η), H.card = n → P.card = n + 1 → Refutes D P H)
    (P : Finset π) (H : Finset η) (hH : H.card = n + 1) (hP : P.card = n + 2) : Refutes (D + 1) P H := by
  obtain ⟨p0, hp0⟩ : P.Nonempty := Finset.card_pos.1 (by omega)
  refine case_split hp0 fun h hh => hn _ _ ?_ ?_
  · rw [Finset.card_erase_of_mem hh, hH]; rfl
  · rw [Finset.card_erase_of_mem hp0, hP]; rfl

/-- **Theorem (pvnp-rung1-001, upper bound of `d(2^(t+1) - 1) = 2^t + 1`).**  Functional PHP with `2K` pigeons
and `2K - 1` holes, `K = 2^t`, has an F2 Nullstellensatz refutation of degree `K + 1`. -/
theorem refutes_two_pow_sub_one (t : ℕ) (P : Finset π) (H : Finset η) (hH : H.card = 2 * 2 ^ t - 1)
    (hP : P.card = 2 * 2 ^ t) : Refutes (2 ^ t + 1) P H := by
  have hK : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  exact case_split_card (n := 2 * 2 ^ t - 2) (fun P H hH hP => refutes_closed_form t P H hH (by omega))
    P H (by omega) (by omega)

end Rung1
