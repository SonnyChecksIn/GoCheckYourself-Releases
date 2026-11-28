import QuantumErasureRecovery

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace QuantumErasure

/-- Minimal zero-Mathlib algebraic interface for a scalar algebra with an explicit
multiplicative half (`half * x + half * x = x`), satisfied by `ℚ`, `ℝ`, `ℂ`,
and every characteristic-zero field. -/
structure FieldWithHalf (K : Type) where
  zero : K
  one : K
  half : K
  add : K → K → K
  mul : K → K → K
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  mul_zero : ∀ x, mul x zero = zero
  zero_mul : ∀ x, mul zero x = zero
  mul_one : ∀ x, mul x one = x
  one_mul : ∀ x, mul one x = x
  half_add_half : ∀ x, add (mul half x) (mul half x) = x

/-- Embed the `{0, 1}` entries of the integer code matrix `W` into `K`. -/
def embedW {K : Type} (F : FieldWithHalf K) (r : Physical) (a : Logical) : K :=
  if W r a = 1 then F.one else F.zero

/-- Finite sum over `Fin n` in `K`. -/
def stateSumF {K : Type} (F : FieldWithHalf K) {n : Nat} (f : Fin n → K) : K :=
  (List.ofFn f).foldl F.add F.zero

/-- Normalized logical-to-physical encoding `Enc(rho) = (1/2) W rho W^T` over `K`. -/
def stateEncodeF {K : Type} (F : FieldWithHalf K)
    (rho : Logical → Logical → K) : Physical → Physical → K :=
  fun r s =>
    F.mul F.half (stateSumF F (fun a : Logical =>
      stateSumF F (fun b : Logical =>
        F.mul (F.mul (embedW F r a) (rho a b)) (embedW F s b))))

/-- Single-carrier erasure channel (partial trace over erased carrier `j`). -/
def stateEraseF {K : Type} (F : FieldWithHalf K) (j : Fin 4)
    (rho : Physical → Physical → K) : Survivor → Survivor → K :=
  fun r s => stateSumF F (fun b : Logical => rho (inserted j b r) (inserted j b s))

/-- Append fresh ancilla `|0><0|` to the three surviving carriers. -/
def stateAttachZeroF {K : Type} (F : FieldWithHalf K)
    (rho : Survivor → Survivor → K) : Physical → Physical → K :=
  fun r s => if r.val % 2 = 0 ∧ s.val % 2 = 0 then rho (lowIndex r) (lowIndex s) else F.zero

/-- Explicit unitary-permutation recovery channel tracing out the three non-output wires. -/
def stateRecoverF {K : Type} (F : FieldWithHalf K) (j : Fin 4)
    (rho : Survivor → Survivor → K) : Logical → Logical → K :=
  fun a b =>
    stateSumF F (fun s : Survivor =>
      stateAttachZeroF F rho (inverseIndex j (outputIndex s a)) (inverseIndex j (outputIndex s b)))

/-- Blockwise extension of `stateRecoverF ∘ stateEraseF ∘ stateEncodeF` to any
finite external reference space `Fin d`. -/
def recoveryWithReferenceF {K : Type} (F : FieldWithHalf K) {d : Nat} (j : Fin 4)
    (rho : (Fin d × Logical) → (Fin d × Logical) → K) :
    (Fin d × Logical) → (Fin d × Logical) → K :=
  fun x y => stateRecoverF F j (stateEraseF F j
    (stateEncodeF F (fun a b => rho (x.1, a) (y.1, b)))) x.2 y.2

private def codeSlot (r : Physical) : Option Logical :=
  if r.val = 0 ∨ r.val = 15 then some 0
  else if r.val = 3 ∨ r.val = 12 then some 1
  else none

private theorem w_eq_one_iff_codeSlot :
    ∀ (r : Physical) (a : Logical), (W r a = 1) ↔ (codeSlot r = some a) := by
  decide

private theorem sumFin2_eq {K : Type} (F : FieldWithHalf K) (f : Fin 2 → K) :
    stateSumF F f = F.add (f 0) (f 1) := by
  simp [stateSumF, List.ofFn_succ, F.zero_add]

private theorem sumFin8_eq {K : Type} (F : FieldWithHalf K) (f : Fin 8 → K) :
    stateSumF F f =
      F.add (F.add (F.add (F.add (F.add (F.add (F.add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)) (f 7) := by
  simp [stateSumF, List.ofFn_succ, F.zero_add]

private theorem stateEncodeF_eq_slot {K : Type} (F : FieldWithHalf K)
    (rho : Logical → Logical → K) (r s : Physical) :
    stateEncodeF F rho r s =
      match codeSlot r, codeSlot s with
      | some a, some b => F.mul F.half (rho a b)
      | _, _ => F.zero := by
  unfold stateEncodeF embedW
  simp only [sumFin2_eq, w_eq_one_iff_codeSlot]
  cases hr : codeSlot r with
  | none =>
    simp [F.zero_mul, F.add_zero, F.mul_zero]
  | some a =>
    cases hs : codeSlot s with
    | none =>
      simp [F.mul_zero, F.add_zero]
    | some b =>
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
        simp [F.zero_mul, F.mul_zero, F.one_mul, F.mul_one, F.add_zero, F.zero_add]

/-- Concrete witness of the exact syndrome survivor index carrying branch `k : Logical`
after erasing carrier `j : Fin 4`. -/
private def activeBranchSurvivor (j : Fin 4) (k : Logical) : Survivor :=
  if j.val < 2 then
    if k.val = 0 then ⟨0, by omega⟩ else ⟨4, by omega⟩
  else
    if k.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩

private theorem other_survivor_vanishes :
    ∀ (j : Fin 4) (s : Survivor) (a b : Logical),
      s ≠ activeBranchSurvivor j 0 →
      s ≠ activeBranchSurvivor j 1 →
      let p := inverseIndex j (outputIndex s a)
      let q := inverseIndex j (outputIndex s b)
      ¬ (p.val % 2 = 0 ∧ q.val % 2 = 0) ∨
      (∀ k : Logical,
        codeSlot (inserted j k (lowIndex p)) = none ∨
        codeSlot (inserted j k (lowIndex q)) = none) := by
  decide

private theorem active_branch0_slots :
    ∀ (j : Fin 4) (a b : Logical),
      let s := activeBranchSurvivor j 0
      let p := inverseIndex j (outputIndex s a)
      let q := inverseIndex j (outputIndex s b)
      p.val % 2 = 0 ∧ q.val % 2 = 0 ∧
      ((codeSlot (inserted j 0 (lowIndex p)) = some a ∧
        codeSlot (inserted j 0 (lowIndex q)) = some b ∧
        (codeSlot (inserted j 1 (lowIndex p)) = none ∨
         codeSlot (inserted j 1 (lowIndex q)) = none)) ∨
       (codeSlot (inserted j 1 (lowIndex p)) = some a ∧
        codeSlot (inserted j 1 (lowIndex q)) = some b ∧
        (codeSlot (inserted j 0 (lowIndex p)) = none ∨
         codeSlot (inserted j 0 (lowIndex q)) = none))) := by
  decide

private theorem active_branch1_slots :
    ∀ (j : Fin 4) (a b : Logical),
      let s := activeBranchSurvivor j 1
      let p := inverseIndex j (outputIndex s a)
      let q := inverseIndex j (outputIndex s b)
      p.val % 2 = 0 ∧ q.val % 2 = 0 ∧
      ((codeSlot (inserted j 0 (lowIndex p)) = some a ∧
        codeSlot (inserted j 0 (lowIndex q)) = some b ∧
        (codeSlot (inserted j 1 (lowIndex p)) = none ∨
         codeSlot (inserted j 1 (lowIndex q)) = none)) ∨
       (codeSlot (inserted j 1 (lowIndex p)) = some a ∧
        codeSlot (inserted j 1 (lowIndex q)) = some b ∧
        (codeSlot (inserted j 0 (lowIndex p)) = none ∨
         codeSlot (inserted j 0 (lowIndex q)) = none))) := by
  decide

private theorem slot_term_zero {K : Type} (F : FieldWithHalf K)
    (rho : Logical → Logical → K) (r s : Physical)
    (h : codeSlot r = none ∨ codeSlot s = none) :
    stateEncodeF F rho r s = F.zero := by
  rw [stateEncodeF_eq_slot]
  rcases h with hr | hs
  · simp [hr]
  · cases codeSlot r <;> simp [hs]

private theorem term_at_inactive {K : Type} (F : FieldWithHalf K)
    (j : Fin 4) (rho : Logical → Logical → K) (s : Survivor) (a b : Logical)
    (h0 : s ≠ activeBranchSurvivor j 0) (h1 : s ≠ activeBranchSurvivor j 1) :
    stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho))
      (inverseIndex j (outputIndex s a)) (inverseIndex j (outputIndex s b)) = F.zero := by
  have hv := other_survivor_vanishes j s a b h0 h1
  unfold stateAttachZeroF
  rcases hv with hodd | hnone
  · simp [hodd]
  · split
    · unfold stateEraseF
      rw [sumFin2_eq]
      rw [slot_term_zero F rho _ _ (hnone 0), slot_term_zero F rho _ _ (hnone 1), F.add_zero]
    · rfl

private theorem term_at_active0 {K : Type} (F : FieldWithHalf K)
    (j : Fin 4) (rho : Logical → Logical → K) (a b : Logical) :
    stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho))
      (inverseIndex j (outputIndex (activeBranchSurvivor j 0) a))
      (inverseIndex j (outputIndex (activeBranchSurvivor j 0) b)) = F.mul F.half (rho a b) := by
  have ha := active_branch0_slots j a b
  rcases ha with ⟨hp, hq, hcases⟩
  unfold stateAttachZeroF
  simp only [hp, hq, and_self, ↓reduceIte]
  unfold stateEraseF
  rw [sumFin2_eq]
  rcases hcases with ⟨h0p, h0q, h1n⟩ | ⟨h1p, h1q, h0n⟩
  · rw [stateEncodeF_eq_slot, h0p, h0q, slot_term_zero F rho _ _ h1n, F.add_zero]
  · rw [slot_term_zero F rho _ _ h0n, stateEncodeF_eq_slot, h1p, h1q, F.zero_add]

private theorem term_at_active1 {K : Type} (F : FieldWithHalf K)
    (j : Fin 4) (rho : Logical → Logical → K) (a b : Logical) :
    stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho))
      (inverseIndex j (outputIndex (activeBranchSurvivor j 1) a))
      (inverseIndex j (outputIndex (activeBranchSurvivor j 1) b)) = F.mul F.half (rho a b) := by
  have ha := active_branch1_slots j a b
  rcases ha with ⟨hp, hq, hcases⟩
  unfold stateAttachZeroF
  simp only [hp, hq, and_self, ↓reduceIte]
  unfold stateEraseF
  rw [sumFin2_eq]
  rcases hcases with ⟨h0p, h0q, h1n⟩ | ⟨h1p, h1q, h0n⟩
  · rw [stateEncodeF_eq_slot, h0p, h0q, slot_term_zero F rho _ _ h1n, F.add_zero]
  · rw [slot_term_zero F rho _ _ h0n, stateEncodeF_eq_slot, h1p, h1q, F.zero_add]

/-- Every logical 2x2 matrix over any `FieldWithHalf K` (including `ℚ`, `ℝ`, `ℂ`)
is recovered identically after any single-carrier erasure `j : Fin 4`. -/
theorem recovery_all_matrices_field {K : Type} (F : FieldWithHalf K)
    (j : Fin 4) (rho : Logical → Logical → K) :
    stateRecoverF F j (stateEraseF F j (stateEncodeF F rho)) = rho := by
  funext a b
  unfold stateRecoverF
  rw [sumFin8_eq]
  by_cases hj : j.val < 2
  · have ha0 : activeBranchSurvivor j 0 = ⟨0, by omega⟩ := by simp [activeBranchSurvivor, hj]
    have ha1 : activeBranchSurvivor j 1 = ⟨4, by omega⟩ := by simp [activeBranchSurvivor, hj]
    have t0 := term_at_active0 F j rho a b; rw [ha0] at t0
    have t4 := term_at_active1 F j rho a b; rw [ha1] at t4
    have t1 := term_at_inactive F j rho ⟨1, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t2 := term_at_inactive F j rho ⟨2, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t3 := term_at_inactive F j rho ⟨3, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t5 := term_at_inactive F j rho ⟨5, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t6 := term_at_inactive F j rho ⟨6, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t7 := term_at_inactive F j rho ⟨7, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    change F.add (F.add (F.add (F.add (F.add (F.add (F.add
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨0, by omega⟩ a)) (inverseIndex j (outputIndex ⟨0, by omega⟩ b)))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨1, by omega⟩ a)) (inverseIndex j (outputIndex ⟨1, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨2, by omega⟩ a)) (inverseIndex j (outputIndex ⟨2, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨3, by omega⟩ a)) (inverseIndex j (outputIndex ⟨3, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨4, by omega⟩ a)) (inverseIndex j (outputIndex ⟨4, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨5, by omega⟩ a)) (inverseIndex j (outputIndex ⟨5, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨6, by omega⟩ a)) (inverseIndex j (outputIndex ⟨6, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨7, by omega⟩ a)) (inverseIndex j (outputIndex ⟨7, by omega⟩ b))) = rho a b
    rw [t0, t1, t2, t3, t4, t5, t6, t7]
    simp only [F.add_zero, F.half_add_half]
  · have ha0 : activeBranchSurvivor j 0 = ⟨0, by omega⟩ := by simp [activeBranchSurvivor, hj]
    have ha1 : activeBranchSurvivor j 1 = ⟨1, by omega⟩ := by simp [activeBranchSurvivor, hj]
    have t0 := term_at_active0 F j rho a b; rw [ha0] at t0
    have t1 := term_at_active1 F j rho a b; rw [ha1] at t1
    have t2 := term_at_inactive F j rho ⟨2, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t3 := term_at_inactive F j rho ⟨3, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t4 := term_at_inactive F j rho ⟨4, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t5 := term_at_inactive F j rho ⟨5, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t6 := term_at_inactive F j rho ⟨6, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    have t7 := term_at_inactive F j rho ⟨7, by omega⟩ a b (by rw [ha0]; simp) (by rw [ha1]; simp)
    change F.add (F.add (F.add (F.add (F.add (F.add (F.add
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨0, by omega⟩ a)) (inverseIndex j (outputIndex ⟨0, by omega⟩ b)))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨1, by omega⟩ a)) (inverseIndex j (outputIndex ⟨1, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨2, by omega⟩ a)) (inverseIndex j (outputIndex ⟨2, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨3, by omega⟩ a)) (inverseIndex j (outputIndex ⟨3, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨4, by omega⟩ a)) (inverseIndex j (outputIndex ⟨4, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨5, by omega⟩ a)) (inverseIndex j (outputIndex ⟨5, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨6, by omega⟩ a)) (inverseIndex j (outputIndex ⟨6, by omega⟩ b))))
      (stateAttachZeroF F (stateEraseF F j (stateEncodeF F rho)) (inverseIndex j (outputIndex ⟨7, by omega⟩ a)) (inverseIndex j (outputIndex ⟨7, by omega⟩ b))) = rho a b
    rw [t0, t1, t2, t3, t4, t5, t6, t7]
    simp only [F.add_zero, F.half_add_half]

/-- Exact recovery preserves arbitrary entanglement with any finite external reference
dimension `d : Nat` over any `FieldWithHalf K`. -/
theorem recovery_arbitrary_reference_field {K : Type} (F : FieldWithHalf K) {d : Nat}
    (j : Fin 4) (rho : (Fin d × Logical) → (Fin d × Logical) → K) :
    recoveryWithReferenceF F j rho = rho := by
  funext x y
  exact congrFun (congrFun (recovery_all_matrices_field F j
    (fun a b => rho (x.1, a) (y.1, b))) x.2) y.2

/-- Explicit existential recovery-map witness over any `FieldWithHalf K`. -/
theorem exists_exact_recovery_field {K : Type} (F : FieldWithHalf K) (j : Fin 4) :
    ∃ D : ((Survivor → Survivor → K) → Logical → Logical → K),
      ∀ rho : Logical → Logical → K,
        D (stateEraseF F j (stateEncodeF F rho)) = rho :=
  ⟨stateRecoverF F j, fun rho => recovery_all_matrices_field F j rho⟩

/-- Concrete complex extension `ComplexPair R := R × R` built over any `FieldWithHalf R`
carrying an additive inverse `neg`. -/
structure ComplexPair (R : Type) where
  re : R
  im : R

/-- Concrete `FieldWithHalf` instance on `ComplexPair R`. -/
def complexPairField {R : Type} (F : FieldWithHalf R)
    (neg : R → R)
    (neg_zero : neg F.zero = F.zero) :
    FieldWithHalf (ComplexPair R) where
  zero := ⟨F.zero, F.zero⟩
  one := ⟨F.one, F.zero⟩
  half := ⟨F.half, F.zero⟩
  add z w := ⟨F.add z.re w.re, F.add z.im w.im⟩
  mul z w := ⟨F.add (F.mul z.re w.re) (neg (F.mul z.im w.im)),
              F.add (F.mul z.re w.im) (F.mul z.im w.re)⟩
  add_zero z := by cases z; simp [F.add_zero]
  zero_add z := by cases z; simp [F.zero_add]
  add_assoc x y z := by cases x; cases y; cases z; simp [F.add_assoc]
  mul_zero z := by cases z; simp [F.mul_zero, neg_zero, F.add_zero]
  zero_mul z := by cases z; simp [F.zero_mul, neg_zero, F.add_zero]
  mul_one z := by cases z; simp [F.mul_one, F.mul_zero, neg_zero, F.add_zero, F.zero_add]
  one_mul z := by cases z; simp [F.one_mul, F.zero_mul, neg_zero, F.add_zero]
  half_add_half z := by
    cases z
    simp [F.zero_mul, neg_zero, F.add_zero, F.half_add_half]

/-- Complex-pair single-erasure recovery over arbitrary `ComplexPair R`. -/
theorem recovery_complex_pair {R : Type} (F : FieldWithHalf R)
    (neg : R → R) (neg_zero : neg F.zero = F.zero)
    (j : Fin 4) (rho : Logical → Logical → ComplexPair R) :
    stateRecoverF (complexPairField F neg neg_zero) j
      (stateEraseF (complexPairField F neg neg_zero) j
        (stateEncodeF (complexPairField F neg neg_zero) rho)) = rho :=
  recovery_all_matrices_field (complexPairField F neg neg_zero) j rho

/-- Complex-pair arbitrary finite-reference entanglement preservation. -/
theorem recovery_complex_pair_reference {R : Type} (F : FieldWithHalf R)
    (neg : R → R) (neg_zero : neg F.zero = F.zero) {d : Nat}
    (j : Fin 4) (rho : (Fin d × Logical) → (Fin d × Logical) → ComplexPair R) :
    recoveryWithReferenceF (complexPairField F neg neg_zero) j rho = rho :=
  recovery_arbitrary_reference_field (complexPairField F neg neg_zero) j rho

end QuantumErasure
