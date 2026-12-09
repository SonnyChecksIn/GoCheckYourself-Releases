/-
Sonny. Private. 2026-10-24-gluing-replay-001.
The basis-free overlap identity (narrow form of "Theorem 2" (basis-free overlap)), over any commutative ring of
characteristic 2. Only the two completing arguments a, b need to be idempotent.

Reading: g l, h k are the affine arguments of E_1, E_2; t l, r k their selectors; P1 = 1 + Σ t g, P2 = 1 + Σ r h.
a ∈ span(g), b ∈ span(h) complete S = span(g) ∩ span(h) (mod R_1(F)) in each span, and every h k lies in
span(g) + ⟨b⟩ + R_1, every g l in span(h) + ⟨a⟩ + R_1 (the ρ's are the R_1 parts). With q = 1 + a + b the
theorem writes y_* + Θ_* = q(P2+1) + q(P1+1) as an explicit sum of
  (r k · affine) · (g j · P1)      -- E_1-companion rows, multiplier degree ≤ 2, charge 3
  (t l · affine) · (h k · P2)      -- E_2-companion rows of type t·a, multiplier degree ≤ 2, charge 3
  (r k · q · P1) · ρ k, (t l · q · P2) · ρ' l   -- base rows of charge ≤ 1, multiplier degree ≤ 4
which is the budget-5 membership y_* + Θ_* ∈ W^∪_5 once the degree count on the right is read off.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Finset

namespace GluingReplay

variable {α : Type*} [CommRing α]

/-- One-sided transfer: if `x = Σ A j g j + β b + ρ`, `a = Σ c j g j` and `b q = b a`, then
`x q = Σ (A j q + β c j b) g j + ρ q`. -/
theorem transfer {n : ℕ} (g A c : Fin n → α) (a b q x β ρ : α)
    (hbq : b * q = b * a) (ha : a = ∑ j, c j * g j)
    (hx : x = ∑ j, A j * g j + β * b + ρ) :
    x * q = ∑ j, (A j * q + β * c j * b) * g j + ρ * q := by
  have hsum : ∑ j, (A j * q + β * c j * b) * g j
      = (∑ j, A j * g j) * q + β * (b * (∑ j, c j * g j)) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum, ← ha, ← hbq, hx]
  ring

/-- Characteristic-2 split: q(P2+1) + q(P1+1) = q P1 (P2+1) + q (P1+1) P2. -/
theorem split (two : (2 : α) = 0) (q P1 P2 : α) :
    q * (P2 + 1) + q * (P1 + 1) = q * P1 * (P2 + 1) + q * (P1 + 1) * P2 := by
  linear_combination (q - q * P1 * P2) * two

/-- One side: q P1 (P2+1) as E_1-companion rows with R-multipliers plus base rows. -/
theorem side {n m : ℕ} (two : (2 : α) = 0) (g c : Fin n → α) (h r ρ β : Fin m → α)
    (A : Fin m → Fin n → α) (a b q P1 P2 : α)
    (hbq : b * q = b * a) (ha : a = ∑ j, c j * g j)
    (hh : ∀ k, h k = ∑ j, A k j * g j + β k * b + ρ k)
    (hP2 : P2 = 1 + ∑ k, r k * h k) :
    q * P1 * (P2 + 1)
      = ∑ k, ∑ j, (r k * (A k j * q + β k * c j * b)) * (g j * P1)
        + ∑ k, (r k * q * P1) * ρ k := by
  have e2 : P2 + 1 = ∑ k, r k * h k := by rw [hP2]; linear_combination two
  have hk : ∀ k, r k * h k * q * P1
      = ∑ j, (r k * (A k j * q + β k * c j * b)) * (g j * P1) + (r k * q * P1) * ρ k := by
    intro k
    have t := transfer g (A k) c a b q (h k) (β k) (ρ k) hbq ha (hh k)
    have : ∑ j, (r k * (A k j * q + β k * c j * b)) * (g j * P1)
        = r k * P1 * ∑ j, (A k j * q + β k * c j * b) * g j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]
    calc r k * h k * q * P1 = r k * P1 * (h k * q) := by ring
      _ = _ := by rw [t]; ring
  rw [e2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by rw [← hk k]; ring)

/-- The overlap identity (basis-free form). -/
theorem overlap_identity {n m : ℕ} (two : (2 : α) = 0)
    (g t c ρ' δ : Fin n → α) (h r d ρ β : Fin m → α)
    (A : Fin m → Fin n → α) (G : Fin n → Fin m → α) (a b q P1 P2 : α)
    (ha2 : a * a = a) (hb2 : b * b = b)
    (ha : a = ∑ j, c j * g j) (hb : b = ∑ k, d k * h k)
    (hh : ∀ k, h k = ∑ j, A k j * g j + β k * b + ρ k)
    (hg : ∀ l, g l = ∑ k, G l k * h k + δ l * a + ρ' l)
    (hq : q = 1 + a + b)
    (hP1 : P1 = 1 + ∑ l, t l * g l) (hP2 : P2 = 1 + ∑ k, r k * h k) :
    q * (P2 + 1) + q * (P1 + 1)
      = ∑ k, ∑ j, (r k * (A k j * q + β k * c j * b)) * (g j * P1)
        + ∑ l, ∑ k, (t l * (G l k * q + δ l * d k * a)) * (h k * P2)
        + ∑ k, (r k * q * P1) * ρ k + ∑ l, (t l * q * P2) * ρ' l := by
  have hbq : b * q = b * a := by rw [hq]; linear_combination hb2 + b * two
  have haq : a * q = a * b := by rw [hq]; linear_combination ha2 + a * two
  have s1 := side two g c h r ρ β A a b q P1 P2 hbq ha hh hP2
  have s2 := side two h d g t ρ' δ G b a q P2 P1 haq hb hg hP1
  rw [split two q P1 P2, s1]
  have : q * (P1 + 1) * P2 = q * P2 * (P1 + 1) := by ring
  rw [this, s2]
  ring

/-- Concrete bridge: instance gapboth_s9_i12 (the stored R0T counterexample of prove-r5-001), where the narrow literal hypothesis (g_1 = h_1, g_2 = h_2) FAILS: g = (x5, x3, x3+x4), h = (x4, 1+x1+x2+x6, x4+x5), no g_l equals an
h_k. With a = x3, b = 1+x1+x2+x6 and q = x1+x2+x3+x6 (the q printed by gluing-review-001), y_* + Θ_* is the explicit
sum below of E_1-companion rows (multipliers r_k · affine), t·a cross rows (multipliers t_l · affine); no base rows. -/
theorem instance_s9_i12 (two : (2 : α) = 0) (x : ℕ → α) (hx : ∀ i, x i * x i = x i) (t r : Fin 3 → α) :
    let g : Fin 3 → α := ![x 5, x 3, x 3 + x 4]
    let h : Fin 3 → α := ![x 4, 1 + x 1 + x 2 + x 6, x 4 + x 5]
    let a : α := x 3
    let b : α := 1 + x 1 + x 2 + x 6
    let q : α := x 1 + x 2 + x 3 + x 6
    let c : Fin 3 → α := ![0, 1, 0]
    let d : Fin 3 → α := ![0, 1, 0]
    let A : Fin 3 → Fin 3 → α := ![![0, 1, 1], ![0, 0, 0], ![1, 1, 1]]
    let β : Fin 3 → α := ![0, 1, 0]
    let G : Fin 3 → Fin 3 → α := ![![1, 0, 1], ![0, 0, 0], ![1, 0, 0]]
    let δ : Fin 3 → α := ![0, 1, 1]
    let P1 : α := 1 + ∑ l, t l * g l
    let P2 : α := 1 + ∑ k, r k * h k
    q * (P2 + 1) + q * (P1 + 1)
      = ∑ k, ∑ j, (r k * (A k j * q + β k * c j * b)) * (g j * P1)
        + ∑ l, ∑ k, (t l * (G l k * q + δ l * d k * a)) * (h k * P2)
        + ∑ k, (r k * q * P1) * (0 : Fin 3 → α) k + ∑ l, (t l * q * P2) * (0 : Fin 3 → α) l := by
  intro g h a b q c d A β G δ P1 P2
  have hb2 : b * b = b := by
    simp only [b]
    linear_combination hx 1 + hx 2 + hx 6
      + (x 1 + x 2 + x 6 + x 1 * x 2 + x 1 * x 6 + x 2 * x 6) * two
  have ha : a = ∑ j, c j * g j := by
    simp only [a, c, g]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hb : b = ∑ k, d k * h k := by
    simp only [b, d, h]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hh : ∀ k, h k = ∑ j, A k j * g j + β k * b + (0 : Fin 3 → α) k := by
    intro k
    match k with
    | 0 => simp only [h, A, g, β, b]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]; linear_combination (-x 3) * two
    | 1 => simp only [h, A, g, β, b]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]; ring
    | 2 => simp only [h, A, g, β, b]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]; linear_combination (-x 3) * two
  have hg : ∀ l, g l = ∑ k, G l k * h k + δ l * a + (0 : Fin 3 → α) l := by
    intro l
    match l with
    | 0 => simp only [h, G, g, δ, a]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]; linear_combination (-x 4) * two
    | 1 => simp only [h, G, g, δ, a]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]; ring
    | 2 => simp only [h, G, g, δ, a]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]; ring
  have hq : q = 1 + a + b := by
    simp only [q, a, b]; linear_combination (-1 : α) * two
  exact overlap_identity two g t c 0 δ h r d 0 β A G a b q P1 P2 (hx 3) hb2 ha hb hh hg hq rfl rfl

end GluingReplay

#print axioms GluingReplay.overlap_identity
#print axioms GluingReplay.instance_s9_i12
