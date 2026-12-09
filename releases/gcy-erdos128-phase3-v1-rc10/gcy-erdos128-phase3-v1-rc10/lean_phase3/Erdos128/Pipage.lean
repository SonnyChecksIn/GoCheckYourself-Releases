module

public import Erdos128.RoleSums

@[expose] public section

namespace Erdos128

/-!
# Zero-Mathlib Scaled Integer Pipage Rounding & Odd-Order Downward Drop (`W9`)

Adapts `lean-002`'s `Rounding.lean`, `RoundingIterate.lean`, and `RoundingFinal.lean`
to pure `Int`-scaled fractional halves (`IsScaledFractionalHalf n M y`) over
`List.finRange n`, together with `pipage_concavity_and_odd_downward_rounding` and the
exhaustive `C_5` rounding witness.
-/

/- ========================================================================= -/
/- 1. Scalar Pipage Concavity & Exhaustive `C_5` Witness                     -/
/- ========================================================================= -/

def pipageDelta (L w z : Int) : Int :=
  L * z - w * (z * z)

def c5Edges (mask : Nat) : Nat :=
  let has (i : Nat) : Nat := (mask >>> i) &&& 1
  (has 0 * has 1) + (has 1 * has 2) + (has 2 * has 3) + (has 3 * has 4) + (has 4 * has 0)

def c5Size (mask : Nat) : Nat :=
  ((mask >>> 0) &&& 1) + ((mask >>> 1) &&& 1) + ((mask >>> 2) &&& 1) +
  ((mask >>> 3) &&& 1) + ((mask >>> 4) &&& 1)

def c5EveryCeilingHalfHasEdge : Bool :=
  (List.range 32).all fun m =>
    if c5Size m == 3 then c5Edges m >= 1 else true

def c5FloorHalfStats : Nat × Nat :=
  let sz2 := (List.range 32).filter fun m => c5Size m == 2
  let sz3 := (List.range 32).filter fun m => c5Size m == 3
  (sz2.length, sz3.length)

theorem pipage_concavity_and_odd_downward_rounding :
    (∀ (L w z_min z_max : Int),
      0 ≤ w → z_min ≤ 0 → 0 ≤ z_max →
      intMin (pipageDelta L w z_min) (pipageDelta L w z_max) ≤ 0) ∧
    (∀ (obj deg_k : Int), 0 ≤ deg_k → obj - deg_k ≤ obj) ∧
    (c5EveryCeilingHalfHasEdge = true ∧ c5FloorHalfStats = (10, 10) ∧
      c5Edges 0b00101 = 0 ∧ c5Edges 0b10101 = 1 ∧ 0 * 400 ≤ 253 ∧ 253 < 1 * 400) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L w z_min z_max hw hzmin hzmax
    dsimp only [intMin]
    split
    · rename_i hcmp
      dsimp only [pipageDelta] at hcmp ⊢
      by_cases h1 : z_min = 0
      · subst h1; simp
      · by_cases h2 : z_max = 0
        · subst h2; simp at hcmp; omega
        · have ha : 0 < -z_min := by omega
          have hb : 0 < z_max := by omega
          have ha2 : 0 ≤ (-z_min) * (-z_min) := Int.mul_nonneg (by omega) (by omega)
          have hb2 : 0 ≤ z_max * z_max := Int.mul_nonneg (by omega) (by omega)
          have hcomb :
              z_max * (L * z_min - w * (z_min * z_min)) +
              (-z_min) * (L * z_max - w * (z_max * z_max)) ≤ 0 := by
            have hzsq : z_min * z_min = (-z_min) * (-z_min) := (Int.neg_mul_neg z_min z_min).symm
            have hlin1 : z_max * (L * z_min - w * (z_min * z_min)) =
                z_max * (L * z_min) - z_max * (w * (z_min * z_min)) := Int.mul_sub _ _ _
            have hlin2 : (-z_min) * (L * z_max - w * (z_max * z_max)) =
                (-z_min) * (L * z_max) - (-z_min) * (w * (z_max * z_max)) := Int.mul_sub _ _ _
            have hcancel : z_max * (L * z_min) + (-z_min) * (L * z_max) = 0 := by
              have p1 : z_max * (L * z_min) = -(z_max * (L * (-z_min))) := by
                have : L * z_min = -(L * (-z_min)) := by rw [Int.mul_neg, Int.neg_neg]
                rw [this, Int.mul_neg]
              have p2 : (-z_min) * (L * z_max) = z_max * (L * (-z_min)) := by
                rw [Int.mul_comm L z_max, ← Int.mul_assoc, Int.mul_comm (-z_min) z_max,
                    Int.mul_assoc, Int.mul_comm (-z_min) L]
              rw [p1, p2]; omega
            have ht1 : 0 ≤ z_max * (w * (z_min * z_min)) := by
              rw [hzsq]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hw ha2)
            have ht2 : 0 ≤ (-z_min) * (w * (z_max * z_max)) :=
              Int.mul_nonneg (by omega) (Int.mul_nonneg hw hb2)
            omega
          by_cases hle0 : L * z_min - w * (z_min * z_min) ≤ 0
          · exact hle0
          · have hp1 : 0 < L * z_min - w * (z_min * z_min) := by omega
            have hp2 : 0 < L * z_max - w * (z_max * z_max) := by omega
            have hm1 : 0 < z_max * (L * z_min - w * (z_min * z_min)) := Int.mul_pos hb hp1
            have hm2 : 0 < (-z_min) * (L * z_max - w * (z_max * z_max)) := Int.mul_pos ha hp2
            omega
    · rename_i hcmp
      dsimp only [pipageDelta] at hcmp ⊢
      by_cases h2 : z_max = 0
      · subst h2; simp
      · by_cases h1 : z_min = 0
        · subst h1; simp at hcmp; omega
        · have ha : 0 < -z_min := by omega
          have hb : 0 < z_max := by omega
          have ha2 : 0 ≤ (-z_min) * (-z_min) := Int.mul_nonneg (by omega) (by omega)
          have hb2 : 0 ≤ z_max * z_max := Int.mul_nonneg (by omega) (by omega)
          have hcomb :
              z_max * (L * z_min - w * (z_min * z_min)) +
              (-z_min) * (L * z_max - w * (z_max * z_max)) ≤ 0 := by
            have hzsq : z_min * z_min = (-z_min) * (-z_min) := (Int.neg_mul_neg z_min z_min).symm
            have hlin1 : z_max * (L * z_min - w * (z_min * z_min)) =
                z_max * (L * z_min) - z_max * (w * (z_min * z_min)) := Int.mul_sub _ _ _
            have hlin2 : (-z_min) * (L * z_max - w * (z_max * z_max)) =
                (-z_min) * (L * z_max) - (-z_min) * (w * (z_max * z_max)) := Int.mul_sub _ _ _
            have hcancel : z_max * (L * z_min) + (-z_min) * (L * z_max) = 0 := by
              have p1 : z_max * (L * z_min) = -(z_max * (L * (-z_min))) := by
                have : L * z_min = -(L * (-z_min)) := by rw [Int.mul_neg, Int.neg_neg]
                rw [this, Int.mul_neg]
              have p2 : (-z_min) * (L * z_max) = z_max * (L * (-z_min)) := by
                rw [Int.mul_comm L z_max, ← Int.mul_assoc, Int.mul_comm (-z_min) z_max,
                    Int.mul_assoc, Int.mul_comm (-z_min) L]
              rw [p1, p2]; omega
            have ht1 : 0 ≤ z_max * (w * (z_min * z_min)) := by
              rw [hzsq]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hw ha2)
            have ht2 : 0 ≤ (-z_min) * (w * (z_max * z_max)) :=
              Int.mul_nonneg (by omega) (Int.mul_nonneg hw hb2)
            omega
          by_cases hle0 : L * z_max - w * (z_max * z_max) ≤ 0
          · exact hle0
          · have hp2 : 0 < L * z_max - w * (z_max * z_max) := by omega
            have hp1 : 0 < L * z_min - w * (z_min * z_min) := by omega
            have hm1 : 0 < z_max * (L * z_min - w * (z_min * z_min)) := Int.mul_pos hb hp1
            have hm2 : 0 < (-z_min) * (L * z_max - w * (z_max * z_max)) := Int.mul_pos ha hp2
            omega
  · intro obj deg_k hdk; omega
  · decide

/- ========================================================================= -/
/- 2. Edge Bilinear Polarization & Pair-Transfer Move                        -/
/- ========================================================================= -/

def edgeBilin (n : Nat) (adj : Fin n → Fin n → Bool) (x y : Fin n → Int) : Int :=
  sumList (List.finRange n) fun i =>
    sumList (List.finRange n) fun j =>
      if adj i j then x i * y j else 0

theorem edgeBilin_symm {n : Nat} {adj : Fin n → Fin n → Bool} (h_symm : IsSymm n adj)
    (x y : Fin n → Int) :
    edgeBilin n adj x y = edgeBilin n adj y x := by
  unfold edgeBilin
  rw [sumList_swap]
  apply sumList_congr; intro i _
  apply sumList_congr; intro j _
  rw [h_symm j i]
  cases adj i j <;> simp [Int.mul_comm]

theorem edgeBilin_add_left {n : Nat} (adj : Fin n → Fin n → Bool) (x y z : Fin n → Int) :
    edgeBilin n adj (fun w => x w + y w) z = edgeBilin n adj x z + edgeBilin n adj y z := by
  unfold edgeBilin
  rw [← sumList_add]
  apply sumList_congr; intro i _
  rw [← sumList_add]
  apply sumList_congr; intro j _
  cases adj i j <;> simp [Int.add_mul]

theorem edgeBilin_add_right {n : Nat} (adj : Fin n → Fin n → Bool) (x y z : Fin n → Int) :
    edgeBilin n adj x (fun w => y w + z w) = edgeBilin n adj x y + edgeBilin n adj x z := by
  unfold edgeBilin
  rw [← sumList_add]
  apply sumList_congr; intro i _
  rw [← sumList_add]
  apply sumList_congr; intro j _
  cases adj i j <;> simp [Int.mul_add]

theorem edgeBilin_smul_left {n : Nat} (adj : Fin n → Fin n → Bool) (c : Int) (x y : Fin n → Int) :
    edgeBilin n adj (fun w => c * x w) y = c * edgeBilin n adj x y := by
  unfold edgeBilin
  rw [← sumList_smul_left]
  apply sumList_congr; intro i _
  rw [← sumList_smul_left]
  apply sumList_congr; intro j _
  cases adj i j <;> simp [Int.mul_assoc]

theorem edgeBilin_smul_right {n : Nat} (adj : Fin n → Fin n → Bool) (c : Int) (x y : Fin n → Int) :
    edgeBilin n adj x (fun w => c * y w) = c * edgeBilin n adj x y := by
  unfold edgeBilin
  rw [← sumList_smul_left]
  apply sumList_congr; intro i _
  rw [← sumList_smul_left]
  apply sumList_congr; intro j _
  cases h : adj i j
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
  · simp only [↓reduceIte]; rw [← Int.mul_assoc, Int.mul_comm (x i) c, Int.mul_assoc]

theorem edgeCost_add_smul {n : Nat} {adj : Fin n → Fin n → Bool} (h_symm : IsSymm n adj)
    (x d : Fin n → Int) (t : Int) :
    orderedEdgeCost n adj (fun w => x w + t * d w) =
      orderedEdgeCost n adj x + 2 * t * edgeBilin n adj x d + t * t * orderedEdgeCost n adj d := by
  change edgeBilin n adj (fun w => x w + t * d w) (fun w => x w + t * d w) =
    edgeBilin n adj x x + 2 * t * edgeBilin n adj x d + t * t * edgeBilin n adj d d
  rw [edgeBilin_add_left, edgeBilin_add_right, edgeBilin_add_right]
  rw [edgeBilin_smul_left, edgeBilin_smul_right, edgeBilin_smul_right, edgeBilin_smul_left]
  rw [edgeBilin_symm h_symm d x]
  have h1 : 2 * t * edgeBilin n adj x d = t * edgeBilin n adj x d + t * edgeBilin n adj x d := by
    rw [Int.mul_assoc 2 t _]; omega
  have h2 : t * (t * edgeBilin n adj d d) = t * t * edgeBilin n adj d d := by
    rw [← Int.mul_assoc]
  rw [h1, h2]
  omega

def pointInd {n : Nat} (u w : Fin n) : Int :=
  if w == u then 1 else 0

def pairDir {n : Nat} (u v w : Fin n) : Int :=
  pointInd u w - pointInd v w

theorem sumList_pointInd_nodup {n : Nat} (u : Fin n) :
    ∀ (xs : List (Fin n)), xs.Nodup → u ∈ xs →
      ∀ (f : Fin n → Int), sumList xs (fun w => pointInd u w * f w) = f u
  | [], _, hu, _ => by simp at hu
  | x :: xs, hnodup, hu, f => by
    cases hnodup with
    | cons hxmem hrest =>
      simp only [sumList]
      by_cases hxu : x = u
      · subst hxu
        have hrest0 : sumList xs (fun w => pointInd x w * f w) = 0 := by
          rw [sumList_congr (g := fun _ => (0 : Int))]
          · exact sumList_zero _
          · intro y hy
            have hne : y ≠ x := (hxmem y hy).symm
            have hbf : (y == x) = false := by cases h : (y == x) <;> simp_all
            simp [pointInd, hbf]
        rw [hrest0, Int.add_zero]; simp [pointInd]
      · have hxf : (x == u) = false := beq_false_of_ne hxu
        have hu_xs : u ∈ xs := by
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hmem
          · exact False.elim (hxu rfl)
          · exact hmem
        have ih := sumList_pointInd_nodup u xs hrest hu_xs f
        have h0 : pointInd u x = 0 := by unfold pointInd; simp [hxf]
        rw [h0, Int.zero_mul, Int.zero_add]
        exact ih

theorem sumList_pointInd_one {n : Nat} (u : Fin n) :
    sumList (List.finRange n) (pointInd u) = 1 := by
  have h1 : ∀ w ∈ List.finRange n, pointInd u w = pointInd u w * 1 := fun w _ => (Int.mul_one _).symm
  rw [sumList_congr h1]
  exact sumList_pointInd_nodup u (List.finRange n) (List.nodup_finRange n) (List.mem_finRange u) (fun _ => 1)

theorem sumList_pairDir {n : Nat} (u v : Fin n) :
    sumList (List.finRange n) (pairDir u v) = 0 := by
  unfold pairDir
  rw [sumList_sub, sumList_pointInd_one, sumList_pointInd_one]
  omega

theorem edgeBilin_pointInd {n : Nat} (adj : Fin n → Fin n → Bool) (u v : Fin n) :
    edgeBilin n adj (pointInd u) (pointInd v) = boolToInt (adj u v) := by
  unfold edgeBilin
  have h1 : ∀ i ∈ List.finRange n,
      sumList (List.finRange n) (fun j => if adj i j then pointInd u i * pointInd v j else 0) =
      pointInd u i * sumList (List.finRange n) (fun j => pointInd v j * (if adj i j then 1 else 0)) := by
    intro i _
    rw [← sumList_smul_left]
    apply sumList_congr; intro j _
    cases h : adj i j
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
    · simp only [↓reduceIte, Int.mul_one]
  rw [sumList_congr h1]
  have h2 : ∀ i ∈ List.finRange n,
      pointInd u i * sumList (List.finRange n) (fun j => pointInd v j * (if adj i j then 1 else 0)) =
      pointInd u i * (if adj i v then 1 else 0) := by
    intro i _
    rw [sumList_pointInd_nodup v (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)]
  rw [sumList_congr h2]
  rw [sumList_pointInd_nodup u (List.finRange n) (List.nodup_finRange n) (List.mem_finRange u)]
  rfl

theorem edgeCost_pairDir_nonpos {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_irrefl : IsIrrefl n adj) (h_symm : IsSymm n adj) (u v : Fin n) :
    orderedEdgeCost n adj (pairDir u v) ≤ 0 := by
  have hdir : (fun w => pointInd u w + (-1) * pointInd v w) = pairDir u v := by
    funext w; unfold pairDir; omega
  have hsub := edgeCost_add_smul h_symm (pointInd u) (pointInd v) (-1)
  rw [hdir] at hsub
  change orderedEdgeCost n adj (pairDir u v) =
    edgeBilin n adj (pointInd u) (pointInd u) +
    2 * (-1) * edgeBilin n adj (pointInd u) (pointInd v) +
    (-1) * (-1) * edgeBilin n adj (pointInd v) (pointInd v) at hsub
  rw [edgeBilin_pointInd, edgeBilin_pointInd, edgeBilin_pointInd] at hsub
  rw [h_irrefl u, h_irrefl v] at hsub
  have h0 : boolToInt false = 0 := rfl
  have hnn : 0 ≤ boolToInt (adj u v) := boolToInt_nonneg _
  rw [h0] at hsub
  omega

def IsZeroOrM (M a : Int) : Prop := a = 0 ∨ a = M

theorem exists_pair_rounding_int {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_irrefl : IsIrrefl n adj) (h_symm : IsSymm n adj)
    (M : Int) (y : Fin n → Int) {u v : Fin n} (huv : u ≠ v)
    (hy : ∀ w, 0 ≤ y w ∧ y w ≤ M)
    (hu : 0 < y u ∧ y u < M) (hv : 0 < y v ∧ y v < M) :
    ∃ y' : Fin n → Int,
      (∀ w, 0 ≤ y' w ∧ y' w ≤ M) ∧
      sumList (List.finRange n) y' = sumList (List.finRange n) y ∧
      orderedEdgeCost n adj y' ≤ orderedEdgeCost n adj y ∧
      (IsZeroOrM M (y' u) ∨ IsZeroOrM M (y' v)) ∧
      (∀ w, w ≠ u → w ≠ v → y' w = y w) := by
  let d := pairDir u v
  let p := intMin (M - y u) (y v)
  let q := intMin (y u) (M - y v)
  let yp := fun w => y w + p * d w
  let ym := fun w => y w + (-q) * d w
  have hp0 : 0 < p := by dsimp [p, intMin]; split <;> omega
  have hq0 : 0 < q := by dsimp [q, intMin]; split <;> omega
  have hpleft : p ≤ M - y u := by dsimp [p, intMin]; split <;> omega
  have hpright : p ≤ y v := by dsimp [p, intMin]; split <;> omega
  have hqleft : q ≤ y u := by dsimp [q, intMin]; split <;> omega
  have hqright : q ≤ M - y v := by dsimp [q, intMin]; split <;> omega
  have hdu : d u = 1 := by
    have hvu : (u == v) = false := by cases h : (u == v) <;> simp_all
    simp [d, pairDir, pointInd, hvu]
  have hdv : d v = -1 := by
    have huvf : (v == u) = false := by cases h : (v == u) <;> simp_all [huv.symm]
    simp [d, pairDir, pointInd, huvf]
  have hdother : ∀ w, w ≠ u → w ≠ v → d w = 0 := by
    intro w hwu hwv
    have h1 : (w == u) = false := by cases h : (w == u) <;> simp_all
    have h2 : (w == v) = false := by cases h : (w == v) <;> simp_all
    simp [d, pairDir, pointInd, h1, h2]
  have hyp_bounds : ∀ w, 0 ≤ yp w ∧ yp w ≤ M := by
    intro w
    by_cases hwu : w = u
    · subst hwu; simp only [yp, hdu, Int.mul_one]; constructor <;> omega
    · by_cases hwv : w = v
      · subst hwv; simp only [yp, hdv, Int.mul_neg, Int.mul_one]; constructor <;> omega
      · simp only [yp, hdother w hwu hwv, Int.mul_zero, Int.add_zero]; exact hy w
  have hym_bounds : ∀ w, 0 ≤ ym w ∧ ym w ≤ M := by
    intro w
    by_cases hwu : w = u
    · subst hwu; simp only [ym, hdu, Int.mul_one]; constructor <;> omega
    · by_cases hwv : w = v
      · subst hwv; simp only [ym, hdv, Int.neg_mul, Int.mul_neg, Int.mul_one, Int.neg_neg]; constructor <;> omega
      · simp only [ym, hdother w hwu hwv, Int.mul_zero, Int.add_zero]; exact hy w
  have hyp_sum : sumList (List.finRange n) yp = sumList (List.finRange n) y := by
    dsimp [yp]
    rw [sumList_add, sumList_smul_left, sumList_pairDir, Int.mul_zero, Int.add_zero]
  have hym_sum : sumList (List.finRange n) ym = sumList (List.finRange n) y := by
    dsimp [ym]
    rw [sumList_add, sumList_smul_left, sumList_pairDir, Int.mul_zero, Int.add_zero]
  have hyp_int : IsZeroOrM M (yp u) ∨ IsZeroOrM M (yp v) := by
    dsimp only [yp, p, intMin]
    split
    · left; right; simp [hdu]; omega
    · right; left; simp [hdv]; omega
  have hym_int : IsZeroOrM M (ym u) ∨ IsZeroOrM M (ym v) := by
    dsimp only [ym, q, intMin]
    split
    · left; left; simp [hdu]; omega
    · right; right; simp [hdv]; omega
  have hyp_other : ∀ w, w ≠ u → w ≠ v → yp w = y w := fun w hwu hwv => by
    simp [yp, hdother w hwu hwv]
  have hym_other : ∀ w, w ≠ u → w ≠ v → ym w = y w := fun w hwu hwv => by
    simp [ym, hdother w hwu hwv]
  have hd_nonpos : orderedEdgeCost n adj d ≤ 0 := edgeCost_pairDir_nonpos h_irrefl h_symm u v
  by_cases hlin : edgeBilin n adj y d ≤ 0
  · refine ⟨yp, hyp_bounds, hyp_sum, ?_, hyp_int, hyp_other⟩
    dsimp only [yp]
    rw [edgeCost_add_smul h_symm y d p]
    have h1 : 2 * p * edgeBilin n adj y d ≤ 0 := by
      have hp2 : 0 ≤ 2 * p := by omega
      have := Int.mul_le_mul_of_nonneg_left hlin hp2
      simpa [Int.mul_zero, Int.mul_assoc] using this
    have h2 : p * p * orderedEdgeCost n adj d ≤ 0 := by
      have hp2 : 0 ≤ p * p := Int.mul_nonneg (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_left hd_nonpos hp2
      simpa [Int.mul_zero] using this
    omega
  · refine ⟨ym, hym_bounds, hym_sum, ?_, hym_int, hym_other⟩
    dsimp only [ym]
    rw [edgeCost_add_smul h_symm y d (-q)]
    have hlin' : 0 ≤ edgeBilin n adj y d := by omega
    have h1 : 2 * (-q) * edgeBilin n adj y d ≤ 0 := by
      have hq2 : 2 * (-q) ≤ 0 := by omega
      have := Int.mul_le_mul_of_nonneg_right hq2 hlin'
      simpa [Int.zero_mul] using this
    have h2 : (-q) * (-q) * orderedEdgeCost n adj d ≤ 0 := by
      have hq2 : 0 ≤ (-q) * (-q) := by rw [Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_left hd_nonpos hq2
      simpa [Int.mul_zero] using this
    omega

/- ========================================================================= -/
/- 3. Iterated Rounding (`nonIntegralCount ≤ 1`) & Odd-Order Downward Drop    -/
/- ========================================================================= -/

def isNonInt (M a : Int) : Bool :=
  !(decide (a = 0 ∨ a = M))

def nonIntegralCount (n : Nat) (M : Int) (y : Fin n → Int) : Nat :=
  (List.finRange n).countP (fun v => isNonInt M (y v))

theorem isNonInt_true_iff {M a : Int} :
    isNonInt M a = true ↔ ¬ IsZeroOrM M a := by
  unfold isNonInt IsZeroOrM
  cases h : decide (a = 0 ∨ a = M)
  · simp [of_decide_eq_false h]
  · simp [of_decide_eq_true h]

theorem one_of_countP_ge_one {α : Type} (p : α → Bool) :
    ∀ (xs : List α), 1 ≤ xs.countP p → ∃ v ∈ xs, p v = true
  | [], h => by simp [List.countP_nil] at h
  | x :: rest, h => by
    simp only [List.countP_cons] at h
    by_cases hpx : p x = true
    · exact ⟨x, List.Mem.head rest, hpx⟩
    · have hpf : p x = false := by cases hm : p x <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨v, hv, hpv⟩ := one_of_countP_ge_one p rest (by omega)
      exact ⟨v, List.Mem.tail x hv, hpv⟩

theorem two_distinct_of_countP_ge_two_nodup {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.Nodup → 2 ≤ xs.countP p →
      ∃ u ∈ xs, ∃ v ∈ xs, u ≠ v ∧ p u = true ∧ p v = true
  | [], _, h => by simp [List.countP_nil] at h
  | x :: rest, hnodup, h => by
    cases hnodup with
    | cons hxmem hrest =>
      simp only [List.countP_cons] at h
      by_cases hpx : p x = true
      · simp only [hpx, ↓reduceIte] at h
        obtain ⟨v, hv, hpv⟩ := one_of_countP_ge_one p rest (by omega)
        exact ⟨x, List.Mem.head rest, v, List.Mem.tail x hv, hxmem v hv, hpx, hpv⟩
      · have hpf : p x = false := by cases hm : p x <;> simp_all
        simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨u, hu, v, hv, huv, hpu, hpv⟩ := two_distinct_of_countP_ge_two_nodup p rest hrest (by omega)
        exact ⟨u, List.Mem.tail x hu, v, List.Mem.tail x hv, huv, hpu, hpv⟩

theorem countP_lt_of_step {α : Type} (p q : α → Bool) :
    ∀ (xs : List α),
      (∀ w ∈ xs, q w = true → p w = true) →
      (∃ w ∈ xs, p w = true ∧ q w = false) →
      xs.countP q < xs.countP p
  | [], _, ⟨w, hw, _⟩ => by simp at hw
  | x :: rest, hsub, ⟨w, hw, hpw, hqw⟩ => by
    simp only [List.countP_cons]
    have hle_tail : rest.countP q ≤ rest.countP p := by
      clear hw hpw hqw
      induction rest with
      | nil => simp [List.countP_nil]
      | cons y yr ih =>
        simp only [List.countP_cons]
        have hyq := hsub y (List.Mem.tail x (List.Mem.head yr))
        have ih' := ih (fun z hz => hsub z (by
          simp only [List.mem_cons] at hz ⊢
          rcases hz with rfl | hz
          · left; rfl
          · right; right; exact hz))
        cases hqy : q y <;> cases hpy : p y
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · exact False.elim (by have := hyq hqy; rw [hpy] at this; cases this)
        · simp only [↓reduceIte]; omega
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw_rest
    · simp [hpw, hqw]; omega
    · have htail_lt := countP_lt_of_step p q rest
        (fun z hz => hsub z (List.Mem.tail x hz)) ⟨w, hw_rest, hpw, hqw⟩
      by_cases hqx : q x = true
      · have hpx := hsub x (List.Mem.head rest) hqx
        simp [hqx, hpx]; omega
      · have hqxf : q x = false := by cases hm : q x <;> simp_all
        cases p x <;> simp [hqxf] <;> omega

private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ k, (∀ m, m < k → P m) → P k) : ∀ k, P k := by
  have hall : ∀ n m, m ≤ n → P m := by
    intro n
    induction n with
    | zero => intro m hm; exact h m (fun j hj => False.elim (by omega))
    | succ n ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  intro k; exact hall k k (Nat.le_refl k)

theorem exists_rounding_at_most_one_int {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_irrefl : IsIrrefl n adj) (h_symm : IsSymm n adj)
    (M : Int) (_hM : 0 < M) (y : Fin n → Int) (hy : ∀ w, 0 ≤ y w ∧ y w ≤ M) :
    ∃ y' : Fin n → Int,
      (∀ w, 0 ≤ y' w ∧ y' w ≤ M) ∧
      sumList (List.finRange n) y' = sumList (List.finRange n) y ∧
      orderedEdgeCost n adj y' ≤ orderedEdgeCost n adj y ∧
      nonIntegralCount n M y' ≤ 1 := by
  refine nat_strong_ind
    (P := fun k => ∀ y : Fin n → Int, nonIntegralCount n M y = k → (∀ w, 0 ≤ y w ∧ y w ≤ M) →
      ∃ y' : Fin n → Int, (∀ w, 0 ≤ y' w ∧ y' w ≤ M) ∧
        sumList (List.finRange n) y' = sumList (List.finRange n) y ∧
        orderedEdgeCost n adj y' ≤ orderedEdgeCost n adj y ∧
        nonIntegralCount n M y' ≤ 1)
    (fun k ih y hk hy => ?_) (nonIntegralCount n M y) y rfl hy
  · by_cases hk1 : k ≤ 1
    · exact ⟨y, hy, rfl, Int.le_refl _, hk ▸ hk1⟩
    · have hk2 : 2 ≤ (List.finRange n).countP (fun v => isNonInt M (y v)) := by
        unfold nonIntegralCount at hk; omega
      obtain ⟨u, _, v, _, huv, hnu, hnv⟩ :=
        two_distinct_of_countP_ge_two_nodup (fun w => isNonInt M (y w))
          (List.finRange n) (List.nodup_finRange n) hk2
      have hxu0 : ¬ IsZeroOrM M (y u) := isNonInt_true_iff.mp hnu
      have hxv0 : ¬ IsZeroOrM M (y v) := isNonInt_true_iff.mp hnv
      have hxu : 0 < y u ∧ y u < M := by
        have hb := hy u
        unfold IsZeroOrM at hxu0
        omega
      have hxv : 0 < y v ∧ y v < M := by
        have hb := hy v
        unfold IsZeroOrM at hxv0
        omega
      obtain ⟨y1, hy1_bounds, hy1_sum, hy1_cost, hy1_int, hy1_other⟩ :=
        exists_pair_rounding_int h_irrefl h_symm M y huv hy hxu hxv
      have hdec : nonIntegralCount n M y1 < k := by
        rw [← hk]
        unfold nonIntegralCount
        apply countP_lt_of_step (fun w => isNonInt M (y w)) (fun w => isNonInt M (y1 w)) (List.finRange n)
        · intro w _ hqw
          by_cases hwu : w = u
          · subst hwu; exact hnu
          · by_cases hwv : w = v
            · subst hwv; exact hnv
            · rw [hy1_other w hwu hwv] at hqw; exact hqw
        · rcases hy1_int with hy1u | hy1v
          · refine ⟨u, List.mem_finRange u, hnu, ?_⟩
            cases hm : isNonInt M (y1 u)
            · rfl
            · exfalso; exact (isNonInt_true_iff.mp hm) hy1u
          · refine ⟨v, List.mem_finRange v, hnv, ?_⟩
            cases hm : isNonInt M (y1 v)
            · rfl
            · exfalso; exact (isNonInt_true_iff.mp hm) hy1v
      obtain ⟨y2, hy2_bounds, hy2_sum, hy2_cost, hy2_cnt⟩ :=
        ih (nonIntegralCount n M y1) hdec y1 rfl hy1_bounds
      exact ⟨y2, hy2_bounds, hy2_sum.trans hy1_sum, Int.le_trans hy2_cost hy1_cost, hy2_cnt⟩

theorem sumList_rounded_decomp {n : Nat} (M : Int) (hM : 0 < M) (y : Fin n → Int) :
    ∀ (xs : List (Fin n)),
      (∀ w ∈ xs, 0 ≤ y w ∧ y w ≤ M) →
      xs.countP (fun w => isNonInt M (y w)) ≤ 1 →
      ∃ rem : Int,
        sumList xs y = Int.ofNat (xs.countP (fun w => decide (y w = M))) * M + rem ∧
        0 ≤ rem ∧ rem < M
  | [], _, _ => ⟨0, by simp [sumList, List.countP_nil], Int.le_refl 0, hM⟩
  | x :: rest, hbounds, hcnt => by
    have hx := hbounds x (List.Mem.head rest)
    have hrest_b : ∀ w ∈ rest, 0 ≤ y w ∧ y w ≤ M := fun w hw => hbounds w (List.Mem.tail x hw)
    simp only [List.countP_cons] at hcnt
    by_cases hx0 : y x = 0
    · have hni : isNonInt M (y x) = false := by simp [isNonInt, hx0]
      have hdm : decide (y x = M) = false := decide_eq_false (by omega)
      simp only [hni, Bool.false_eq_true, ↓reduceIte] at hcnt
      obtain ⟨rem, hsum, hr0, hrM⟩ := sumList_rounded_decomp M hM y rest hrest_b hcnt
      refine ⟨rem, ?_, hr0, hrM⟩
      have h0M : decide (0 = M) = false := decide_eq_false (by omega)
      simp only [sumList, List.countP_cons, hx0, h0M, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.zero_add]
      exact hsum
    · by_cases hxM : y x = M
      · have hni : isNonInt M (y x) = false := by simp [isNonInt, hxM]
        have hdm : decide (y x = M) = true := decide_eq_true hxM
        simp only [hni, Bool.false_eq_true, ↓reduceIte] at hcnt
        obtain ⟨rem, hsum, hr0, hrM⟩ := sumList_rounded_decomp M hM y rest hrest_b hcnt
        refine ⟨rem, ?_, hr0, hrM⟩
        rw [sumList, List.countP_cons, hdm]
        simp only [hxM, ↓reduceIte]
        have hnat : Int.ofNat (rest.countP (fun w => decide (y w = M)) + 1) =
            Int.ofNat (rest.countP (fun w => decide (y w = M))) + 1 := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hnat, Int.add_mul, Int.one_mul, hsum]
        omega
      · have hni : isNonInt M (y x) = true := by
          unfold isNonInt
          rw [decide_eq_false (fun h => by cases h <;> contradiction)]
          rfl
        have hdm : decide (y x = M) = false := decide_eq_false hxM
        simp only [hni, ↓reduceIte] at hcnt
        have hrest_zero : rest.countP (fun w => isNonInt M (y w)) = 0 := by omega
        have hrem_all : ∀ ys : List (Fin n),
            (∀ w ∈ ys, 0 ≤ y w ∧ y w ≤ M) →
            ys.countP (fun w => isNonInt M (y w)) = 0 →
            sumList ys y = Int.ofNat (ys.countP (fun w => decide (y w = M))) * M := by
          intro ys hys_b hys_z
          induction ys with
          | nil => simp [sumList, List.countP_nil]
          | cons z zr ihz =>
            simp only [List.countP_cons] at hys_z ⊢
            have hz_not : isNonInt M (y z) = false := by
              cases h : isNonInt M (y z)
              · rfl
              · simp [h] at hys_z
            have hz0M : y z = 0 ∨ y z = M := by
              have hdec : decide (y z = 0 ∨ y z = M) = true := by
                cases hd : decide (y z = 0 ∨ y z = M) <;> simp_all [isNonInt]
              exact of_decide_eq_true hdec
            have hzr0 : zr.countP (fun w => isNonInt M (y w)) = 0 := by
              cases h : isNonInt M (y z) <;> simp_all
            have ihz' := ihz (fun w hw => hys_b w (List.Mem.tail z hw)) hzr0
            simp only [sumList]
            rcases hz0M with hz0 | hzM
            · have h0M : decide (0 = M) = false := decide_eq_false (by omega)
              simp only [hz0, h0M, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.zero_add]
              exact ihz'
            · have hzd : decide (y z = M) = true := decide_eq_true hzM
              rw [hzd]
              simp only [hzM, ↓reduceIte, ihz']
              have hnat : Int.ofNat (zr.countP (fun w => decide (y w = M)) + 1) =
                  Int.ofNat (zr.countP (fun w => decide (y w = M))) + 1 := by
                simp only [Int.ofNat_eq_natCast]; omega
              rw [hnat, Int.add_mul, Int.one_mul]
              omega
        have hrem0 := hrem_all rest hrest_b hrest_zero
        refine ⟨y x, ?_, by omega, by omega⟩
        simp only [sumList, List.countP_cons, hdm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hrem0]
        omega

/-- Full integer-scaled pipage rounding theorem (`W9`, Anuta output signature). -/
theorem has_sparse_half_of_scaled_fractional_half_bound
    (n : Nat) (adj : Fin n → Fin n → Bool)
    (h_irrefl : IsIrrefl n adj) (h_symm : IsSymm n adj)
    (M : Int) (y : Fin n → Int)
    (hy : IsScaledFractionalHalf n M y)
    (hbound : 5000 * orderedEdgeCost n adj y ≤ 253 * (Int.ofNat n * Int.ofNat n) * (M * M)) :
    ∃ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 ∧
      10000 * orderedAdjPairs n adj S ≤ 506 * n * n := by
  obtain ⟨hM, hy_bounds, hy_sum⟩ := hy
  obtain ⟨y', hy'_bounds, hy'_sum, hy'_cost, hy'_cnt⟩ :=
    exists_rounding_at_most_one_int h_irrefl h_symm M hM y hy_bounds
  let S : Fin n → Bool := fun v => decide (y' v = M)
  obtain ⟨rem, hdecomp, hr0, hrM⟩ :=
    sumList_rounded_decomp M hM y' (List.finRange n) (fun w _ => hy'_bounds w) hy'_cnt
  let k := (List.finRange n).countP S
  have h2eq : 2 * Int.ofNat k * M + 2 * rem = Int.ofNat n * M := by
    change 2 * Int.ofNat ((List.finRange n).countP (fun w => decide (y' w = M))) * M + 2 * rem = Int.ofNat n * M
    rw [Int.mul_assoc 2 (Int.ofNat _) M, ← Int.mul_add, ← hdecomp, hy'_sum, hy_sum]
  have hlow : M * (2 * Int.ofNat k) ≤ M * Int.ofNat n := by
    have h1 : M * (2 * Int.ofNat k) = 2 * Int.ofNat k * M := by
      rw [Int.mul_comm M (2 * Int.ofNat k)]
    have h2 : M * Int.ofNat n = Int.ofNat n * M := Int.mul_comm M (Int.ofNat n)
    rw [h1, h2]
    omega
  have hhigh : M * Int.ofNat n < M * (2 * Int.ofNat k + 2) := by
    have h1 : M * Int.ofNat n = Int.ofNat n * M := Int.mul_comm M (Int.ofNat n)
    have h2 : M * (2 * Int.ofNat k + 2) = 2 * Int.ofNat k * M + 2 * M := by
      rw [Int.mul_add, Int.mul_comm M (2 * Int.ofNat k), Int.mul_comm M 2]
    rw [h1, h2]
    omega
  have hk_low : 2 * k ≤ n := by
    have h12 := int_cancel_pos_left hM hlow
    change (2 : Int) * (k : Int) ≤ (n : Int) at h12
    omega
  have hk_high : n < 2 * k + 2 := by
    have h13 := int_cancel_pos_lt_left hM hhigh
    change (n : Int) < (2 : Int) * (k : Int) + 2 at h13
    omega
  have hcard : (List.finRange n).countP (fun v => S v) = n / 2 := by
    change k = n / 2
    omega
  have hind_le : ∀ v : Fin n, 0 ≤ M * boolToInt (S v) ∧ M * boolToInt (S v) ≤ y' v := by
    intro v
    cases hsv : S v
    · simp [boolToInt]; exact (hy'_bounds v).1
    · have hveq : y' v = M := of_decide_eq_true hsv
      simp [boolToInt, hveq]; omega
  have hcost_le : (M * M) * Int.ofNat (orderedAdjPairs n adj S) ≤ orderedEdgeCost n adj y' := by
    rw [orderedAdjPairs_eq_sumList]
    unfold orderedEdgeCost
    have hmul_sum : (M * M) * sumList (List.finRange n) (fun i =>
        sumList (List.finRange n) (fun j => if S i && S j && adj i j then 1 else 0)) =
        sumList (List.finRange n) (fun i =>
          sumList (List.finRange n) (fun j =>
            if adj i j then (M * boolToInt (S i)) * (M * boolToInt (S j)) else 0)) := by
      rw [← sumList_smul_left]
      apply sumList_congr; intro i _
      rw [← sumList_smul_left]
      apply sumList_congr; intro j _
      cases S i <;> cases S j <;> cases adj i j <;> simp [boolToInt, Int.mul_zero, Int.zero_mul]
    rw [hmul_sum]
    apply sumList_le; intro i _
    apply sumList_le; intro j _
    cases adj i j
    · exact Int.le_refl 0
    · exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_right (hind_le i).2 (hind_le j).1)
        (Int.mul_le_mul_of_nonneg_left (hind_le j).2 (hy'_bounds i).1)
  have hMM_pos : 0 < M * M := Int.mul_pos hM hM
  have h5000 : (M * M) * (5000 * Int.ofNat (orderedAdjPairs n adj S)) ≤
      (M * M) * (253 * (Int.ofNat n * Int.ofNat n)) := by
    have hL : (M * M) * (5000 * Int.ofNat (orderedAdjPairs n adj S)) =
        5000 * ((M * M) * Int.ofNat (orderedAdjPairs n adj S)) := by
      rw [← Int.mul_assoc, Int.mul_comm (M * M) 5000, Int.mul_assoc]
    have hR : (M * M) * (253 * (Int.ofNat n * Int.ofNat n)) =
        253 * (Int.ofNat n * Int.ofNat n) * (M * M) := by
      rw [Int.mul_comm (M * M) _]
    rw [hL, hR]
    omega
  have hfin := int_cancel_pos_left hMM_pos h5000
  have hnat_mul : Int.ofNat (10000 * orderedAdjPairs n adj S) ≤ Int.ofNat (506 * n * n) := by
    have h1 : Int.ofNat (10000 * orderedAdjPairs n adj S) = 2 * (5000 * Int.ofNat (orderedAdjPairs n adj S)) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; omega
    have h2 : Int.ofNat (506 * n * n) = 2 * (253 * (Int.ofNat n * Int.ofNat n)) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
      have h506 : (↑(506 : Nat) : Int) = 2 * 253 := rfl
      rw [Int.mul_assoc _ (n : Int) (n : Int), h506, Int.mul_assoc]
    rw [h1, h2]
    omega
  change ((10000 * orderedAdjPairs n adj S : Nat) : Int) ≤ ((506 * n * n : Nat) : Int) at hnat_mul
  exact ⟨S, hcard, by omega⟩

end Erdos128

end
