module

public import Erdos128.Core

@[expose] public section

namespace Erdos128

/-!
# Role-Sum Polynomial Identities (`W2–W4`) for All 13 Half & Regularity Specs

Matches `HALF_SPECS` in `scripts/verify_bundle.py` term-for-term (`4*N` and `4*D`),
verifying both the scalar cleared-denominator identities and the full `Fin n` graph-level
role-sum factorizations against scaled integer fractional halves `(M, y)`.
-/

/- ========================================================================= -/
/- 1. Exact Half Polynomial Specifications (`HALF_SPECS` parity)             -/
/- ========================================================================= -/

inductive HalfName where
  | V_deg | V_pad | E_mu1 | E_mu2
  | C_reg | N_reg | C_shr_u | C_shr_w | C_shr_sym | C_hom | N_pad | C_sq | N_sq
  deriving Repr, DecidableEq

inductive Feature where
  | u | w | ru | a | b | c | s | r | xor | hu | hw | hc | hs
  deriving Repr, DecidableEq

structure PolyTerm where
  coeff : Int
  factors : List (Nat × Feature)
  edge : Option (Nat × Nat)
  deriving Repr, DecidableEq

def specMeta : HalfName → Nat × Nat × Option Bool
  | .V_deg => (1, 1, none)
  | .V_pad => (1, 4, none)
  | .E_mu1 => (2, 4, none)
  | .E_mu2 => (2, 4, none)
  | .C_reg => (2, 1, some true)
  | .N_reg => (2, 1, some false)
  | .C_shr_u => (2, 3, some true)
  | .C_shr_w => (2, 3, some true)
  | .C_shr_sym => (2, 4, some true)
  | .C_hom => (2, 2, some true)
  | .N_pad => (2, 4, some false)
  | .C_sq => (2, 0, some true)
  | .N_sq => (2, 0, some false)

def spec4N : HalfName → List PolyTerm
  | .V_deg => [⟨2, [(0, .hu)], none⟩]
  | .V_pad =>
    [ ⟨4, [(0, .hu), (1, .ru), (2, .u), (3, .ru)], some (2, 3)⟩,
      ⟨1, [(0, .hu), (1, .hu), (2, .ru), (3, .ru)], some (2, 3)⟩ ]
  | .E_mu1 =>
    [ ⟨4, [(0, .hu), (1, .r), (2, .u), (3, .r)], some (2, 3)⟩,
      ⟨1, [(0, .hu), (1, .hu), (2, .r), (3, .r)], some (2, 3)⟩ ]
  | .E_mu2 =>
    [ ⟨4, [(0, .hw), (1, .r), (2, .w), (3, .r)], some (2, 3)⟩,
      ⟨1, [(0, .hw), (1, .hw), (2, .r), (3, .r)], some (2, 3)⟩ ]
  | .C_reg => [⟨-2, [(0, .hs)], none⟩]
  | .N_reg => [⟨2, [(0, .hs)], none⟩]
  | .C_shr_u => [⟨4, [(0, .hu), (1, .u), (2, .b)], some (1, 2)⟩]
  | .C_shr_w => [⟨4, [(0, .hw), (1, .w), (2, .a)], some (1, 2)⟩]
  | .C_shr_sym => [⟨2, [(0, .hc), (1, .hc), (2, .a), (3, .b)], some (2, 3)⟩]
  | .C_hom => [⟨4, [(0, .s), (1, .s)], some (0, 1)⟩]
  | .N_pad =>
    [ ⟨4, [(0, .r), (1, .r), (2, .s), (3, .s)], some (2, 3)⟩,
      ⟨4, [(0, .hs), (1, .r), (2, .s), (3, .r)], some (2, 3)⟩,
      ⟨1, [(0, .hs), (1, .hs), (2, .r), (3, .r)], some (2, 3)⟩ ]
  | .C_sq => [⟨4, [], none⟩]
  | .N_sq => [⟨4, [], none⟩]

def spec4D : HalfName → List PolyTerm
  | .V_deg => []
  | .V_pad => [⟨4, [(0, .ru), (1, .ru)], none⟩]
  | .E_mu1 => [⟨4, [(0, .r), (1, .r)], none⟩]
  | .E_mu2 => [⟨4, [(0, .r), (1, .r)], none⟩]
  | .C_reg => []
  | .N_reg => []
  | .C_shr_u => [⟨4, [(0, .b)], none⟩]
  | .C_shr_w => [⟨4, [(0, .a)], none⟩]
  | .C_shr_sym => [⟨4, [(0, .xor), (1, .xor)], none⟩]
  | .C_hom => [⟨16, [(0, .s), (1, .s)], none⟩]
  | .N_pad => [⟨4, [(0, .r), (1, .r)], none⟩]
  | .C_sq => []
  | .N_sq => []

def evalFeature {n : Nat} (adj : Fin n → Fin n → Bool) (u w v : Fin n) : Feature → Int
  | .u => boolToInt (adj u v)
  | .w => boolToInt (adj w v)
  | .ru => 1 - boolToInt (adj u v)
  | .a => boolToInt (adj u v && !(adj w v))
  | .b => boolToInt (adj w v && !(adj u v))
  | .c => boolToInt (adj u v && adj w v)
  | .s => boolToInt (adj u v || adj w v)
  | .r => 1 - boolToInt (adj u v || adj w v)
  | .xor => boolToInt (adj u v != adj w v)
  | .hu => 1 - 2 * boolToInt (adj u v)
  | .hw => 1 - 2 * boolToInt (adj w v)
  | .hc => 1 - 2 * boolToInt (adj u v && adj w v)
  | .hs => 1 - 2 * boolToInt (adj u v || adj w v)

def evalTermList {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (roles : Nat → Fin n) (poly : List PolyTerm) : Int :=
  poly.foldl (fun acc t =>
    let edgeOk : Bool := match t.edge with
      | none => true
      | some (i, j) => adj (roles i) (roles j)
    if edgeOk then
      let prod := t.factors.foldl (fun p (pos, feat) => p * evalFeature adj u w (roles pos) feat) t.coeff
      acc + prod
    else acc) 0

def roleSumList {n : Nat} (xs : List (Fin n)) : Nat → (List (Fin n) → Int) → Int
  | 0, F => F []
  | d + 1, F => sumList xs fun x => roleSumList xs d (fun rest => F (x :: rest))

def rolesFn {n : Nat} (u : Fin n) (rs : List (Fin n)) (i : Nat) : Fin n :=
  rs.getD i u

private theorem rolesFn_0 {n : Nat} (u a : Fin n) (rest : List (Fin n)) :
    rolesFn u (a :: rest) 0 = a := rfl
private theorem rolesFn_1 {n : Nat} (u a b : Fin n) (rest : List (Fin n)) :
    rolesFn u (a :: b :: rest) 1 = b := rfl
private theorem rolesFn_2 {n : Nat} (u a b c : Fin n) (rest : List (Fin n)) :
    rolesFn u (a :: b :: c :: rest) 2 = c := rfl
private theorem rolesFn_3 {n : Nat} (u a b c d : Fin n) (rest : List (Fin n)) :
    rolesFn u (a :: b :: c :: d :: rest) 3 = d := rfl

def roleSum4N (name : HalfName) (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) : Int :=
  let (_, d, _) := specMeta name
  roleSumList (List.finRange n) d fun rs => evalTermList adj u w (rolesFn u rs) (spec4N name)

def roleSum4D (name : HalfName) (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) : Int :=
  let (_, d, _) := specMeta name
  roleSumList (List.finRange n) d fun rs => evalTermList adj u w (rolesFn u rs) (spec4D name)

def roleGap (name : HalfName) (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) : Int :=
  5000 * roleSum4N name n adj u w - 253 * roleSum4D name n adj u w

/- ========================================================================= -/
/- 2. Scaled Fractional Half Specification & Multi-Sum Factor Helpers        -/
/- ========================================================================= -/

def IsScaledFractionalHalf (n : Nat) (M : Int) (y : Fin n → Int) : Prop :=
  0 < M ∧ (∀ v : Fin n, 0 ≤ y v ∧ y v ≤ M) ∧
  2 * sumList (List.finRange n) y = Int.ofNat n * M

def NoLowScaledFractionalHalf (n : Nat) (adj : Fin n → Fin n → Bool) (num den2 : Int) : Prop :=
  ∀ (M : Int) (y : Fin n → Int), IsScaledFractionalHalf n M y →
    num * (Int.ofNat n * Int.ofNat n) * (M * M) < den2 * orderedEdgeCost n adj y

theorem sum2_factor {α : Type} (xs : List α) (f0 f1 : α → Int) :
    sumList xs (fun x0 => sumList xs (fun x1 => f0 x0 * f1 x1)) =
      sumList xs f0 * sumList xs f1 := by
  have h1 : ∀ x0 ∈ xs, sumList xs (fun x1 => f0 x0 * f1 x1) = f0 x0 * sumList xs f1 :=
    fun x0 _ => sumList_smul_left xs (f0 x0) f1
  rw [sumList_congr h1]
  exact sumList_prod xs xs f0 f1

theorem sum2_const_mul {α : Type} (xs : List α) (c : Int) (g : α → α → Int) :
    sumList xs (fun x0 => sumList xs (fun x1 => c * g x0 x1)) =
      c * sumList xs (fun x0 => sumList xs (fun x1 => g x0 x1)) := by
  have h1 : ∀ x0 ∈ xs, sumList xs (fun x1 => c * g x0 x1) = c * sumList xs (fun x1 => g x0 x1) :=
    fun x0 _ => sumList_smul_left xs c (g x0)
  rw [sumList_congr h1]
  exact sumList_smul_left xs c _

theorem sum3_factor {α : Type} (xs : List α) (f0 : α → Int) (g : α → α → Int) :
    sumList xs (fun x0 => sumList xs (fun x1 => sumList xs (fun x2 => f0 x0 * g x1 x2))) =
      sumList xs f0 * sumList xs (fun x1 => sumList xs (fun x2 => g x1 x2)) := by
  have h1 : ∀ x0 ∈ xs,
      sumList xs (fun x1 => sumList xs (fun x2 => f0 x0 * g x1 x2)) =
        f0 x0 * sumList xs (fun x1 => sumList xs (fun x2 => g x1 x2)) :=
    fun x0 _ => sum2_const_mul xs (f0 x0) g
  rw [sumList_congr h1]
  exact sumList_smul_right xs f0 _

theorem sum3_den_factor {α : Type} (xs : List α) (f0 : α → Int) :
    sumList xs (fun x0 => sumList xs (fun _ => sumList xs (fun _ => 4 * f0 x0))) =
      4 * (Int.ofNat xs.length * Int.ofNat xs.length) * sumList xs f0 := by
  have h1 : ∀ x0 ∈ xs,
      sumList xs (fun _ => sumList xs (fun _ => 4 * f0 x0)) =
        (Int.ofNat xs.length * Int.ofNat xs.length) * (4 * f0 x0) := by
    intro x0 _
    have hinner : ∀ _ ∈ xs, sumList xs (fun _ => 4 * f0 x0) = Int.ofNat xs.length * (4 * f0 x0) :=
      fun _ _ => sumList_const xs (4 * f0 x0)
    rw [sumList_congr hinner, sumList_const, Int.mul_assoc]
  rw [sumList_congr h1, sumList_smul_left]
  have hre : (Int.ofNat xs.length * Int.ofNat xs.length) * (4 * sumList xs f0) =
      4 * (Int.ofNat xs.length * Int.ofNat xs.length) * sumList xs f0 := by
    rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat xs.length * Int.ofNat xs.length) 4, Int.mul_assoc]
  rw [sumList_smul_left] at *
  have hre2 : (Int.ofNat xs.length * Int.ofNat xs.length) * (4 * sumList xs f0) =
      4 * (Int.ofNat xs.length * Int.ofNat xs.length) * sumList xs f0 := by
    rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat xs.length * Int.ofNat xs.length) 4]
  exact hre2

theorem sum4_factor {α : Type} (xs : List α) (f0 f1 : α → Int) (g : α → α → Int) :
    sumList xs (fun x0 => sumList xs (fun x1 => sumList xs (fun x2 => sumList xs (fun x3 =>
      f0 x0 * f1 x1 * g x2 x3)))) =
      (sumList xs f0 * sumList xs f1) * sumList xs (fun x2 => sumList xs (fun x3 => g x2 x3)) := by
  have h1 : ∀ x0 ∈ xs,
      sumList xs (fun x1 => sumList xs (fun x2 => sumList xs (fun x3 => f0 x0 * f1 x1 * g x2 x3))) =
        (f0 x0 * sumList xs f1) * sumList xs (fun x2 => sumList xs (fun x3 => g x2 x3)) := by
    intro x0 _
    have h2 : ∀ x1 ∈ xs,
        sumList xs (fun x2 => sumList xs (fun x3 => f0 x0 * f1 x1 * g x2 x3)) =
          (f0 x0 * f1 x1) * sumList xs (fun x2 => sumList xs (fun x3 => g x2 x3)) :=
      fun x1 _ => sum2_const_mul xs (f0 x0 * f1 x1) g
    rw [sumList_congr h2, sumList_smul_right]
    have h3 : sumList xs (fun x1 => f0 x0 * f1 x1) = f0 x0 * sumList xs f1 :=
      sumList_smul_left xs (f0 x0) f1
    rw [h3]
  rw [sumList_congr h1, sumList_smul_right, sumList_smul_right]

theorem sum4_den_factor {α : Type} (xs : List α) (f0 f1 : α → Int) :
    sumList xs (fun x0 => sumList xs (fun x1 => sumList xs (fun _ => sumList xs (fun _ =>
      4 * (f0 x0 * f1 x1))))) =
      4 * (Int.ofNat xs.length * Int.ofNat xs.length) * (sumList xs f0 * sumList xs f1) := by
  have h1 : ∀ x0 ∈ xs,
      sumList xs (fun x1 => sumList xs (fun _ => sumList xs (fun _ => 4 * (f0 x0 * f1 x1)))) =
        4 * (Int.ofNat xs.length * Int.ofNat xs.length) * (f0 x0 * sumList xs f1) := by
    intro x0 _
    have h2 : ∀ x1 ∈ xs,
        sumList xs (fun _ => sumList xs (fun _ => 4 * (f0 x0 * f1 x1))) =
          4 * (Int.ofNat xs.length * Int.ofNat xs.length) * (f0 x0 * f1 x1) := by
      intro x1 _
      have h3 : ∀ _ ∈ xs, sumList xs (fun _ => 4 * (f0 x0 * f1 x1)) =
          Int.ofNat xs.length * (4 * (f0 x0 * f1 x1)) :=
        fun _ _ => sumList_const xs _
      rw [sumList_congr h3, sumList_const]
      rw [← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm (Int.ofNat xs.length * Int.ofNat xs.length) 4, Int.mul_assoc]
    rw [sumList_congr h2, sumList_smul_left, sumList_smul_left]
  rw [sumList_congr h1, sumList_smul_left, sumList_smul_right]

/- ========================================================================= -/
/- 3. Partition Counts, Symm Edge Measure & Two-Piece Edge Cost              -/
/- ========================================================================= -/

def maskU {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) : Fin n → Bool :=
  fun v => adj u v

def maskRU {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) : Fin n → Bool :=
  fun v => !(adj u v)

def maskA {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Bool :=
  fun v => adj u v && !(adj w v)

def maskB {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Bool :=
  fun v => adj w v && !(adj u v)

def maskC {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Bool :=
  fun v => adj u v && adj w v

def maskS {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Bool :=
  fun v => adj u v || adj w v

def maskR {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Bool :=
  fun v => !(adj u v || adj w v)

def maskXor {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Bool :=
  fun v => adj u v != adj w v

def cardMask {n : Nat} (P : Fin n → Bool) : Int :=
  sumList (List.finRange n) (fun v => boolToInt (P v))

theorem cardMask_nonneg {n : Nat} (P : Fin n → Bool) : 0 ≤ cardMask P :=
  sumList_nonneg (fun _ _ => boolToInt_nonneg _)

theorem cardMask_U_eq_deg {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) :
    cardMask (maskU adj u) = deg n adj u := rfl

theorem cardMask_RU {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) :
    cardMask (maskRU adj u) = Int.ofNat n - deg n adj u := by
  unfold cardMask maskRU deg
  have h1 : ∀ v ∈ List.finRange n, boolToInt (!(adj u v)) = 1 - boolToInt (adj u v) := by
    intro v _; cases adj u v <;> decide
  rw [sumList_congr h1, sumList_sub, sumList_const, List.length_finRange, Int.mul_one]

theorem cardMask_R {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) :
    cardMask (maskR adj u w) = Int.ofNat n - cardMask (maskS adj u w) := by
  unfold cardMask maskR maskS
  have h1 : ∀ v ∈ List.finRange n,
      boolToInt (!(adj u v || adj w v)) = 1 - boolToInt (adj u v || adj w v) := by
    intro v _; cases adj u v <;> cases adj w v <;> decide
  rw [sumList_congr h1, sumList_sub, sumList_const, List.length_finRange, Int.mul_one]

theorem cardMask_partition_UW {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) :
    deg n adj u = cardMask (maskA adj u w) + cardMask (maskC adj u w) ∧
    deg n adj w = cardMask (maskB adj u w) + cardMask (maskC adj u w) ∧
    cardMask (maskS adj u w) =
      cardMask (maskA adj u w) + cardMask (maskB adj u w) + cardMask (maskC adj u w) ∧
    cardMask (maskXor adj u w) = cardMask (maskA adj u w) + cardMask (maskB adj u w) := by
  unfold deg cardMask maskA maskB maskC maskS maskXor
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sumList_add]; apply sumList_congr; intro v _; cases adj u v <;> cases adj w v <;> decide
  · rw [← sumList_add]; apply sumList_congr; intro v _; cases adj u v <;> cases adj w v <;> decide
  · rw [← sumList_add, ← sumList_add]; apply sumList_congr; intro v _
    cases adj u v <;> cases adj w v <;> decide
  · rw [← sumList_add]; apply sumList_congr; intro v _; cases adj u v <;> cases adj w v <;> decide

theorem sumList_hu {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) :
    sumList (List.finRange n) (fun v => 1 - 2 * boolToInt (adj u v)) =
      Int.ofNat n - 2 * deg n adj u := by
  rw [sumList_sub, sumList_const, List.length_finRange, Int.mul_one, sumList_smul_left]
  rfl

theorem sumList_hc {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) :
    sumList (List.finRange n) (fun v => 1 - 2 * boolToInt (adj u v && adj w v)) =
      Int.ofNat n - 2 * cardMask (maskC adj u w) := by
  rw [sumList_sub, sumList_const, List.length_finRange, Int.mul_one, sumList_smul_left]
  rfl

theorem sumList_hs {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) :
    sumList (List.finRange n) (fun v => 1 - 2 * boolToInt (adj u v || adj w v)) =
      Int.ofNat n - 2 * cardMask (maskS adj u w) := by
  rw [sumList_sub, sumList_const, List.length_finRange, Int.mul_one, sumList_smul_left]
  rfl

theorem edgeMeasure_symm {n : Nat} {adj : Fin n → Fin n → Bool} (h_symm : IsSymm n adj)
    (P Q : Fin n → Bool) :
    edgeMeasure n adj P Q = edgeMeasure n adj Q P := by
  unfold edgeMeasure
  rw [sumList_swap]
  apply sumList_congr; intro i _
  apply sumList_congr; intro j _
  rw [h_symm j i]
  cases P j <;> cases Q i <;> cases adj i j <;> decide

theorem orderedEdgeCost_two_piece {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_symm : IsSymm n adj) (P Q : Fin n → Bool) (c1 c2 : Int) :
    orderedEdgeCost n adj (fun v => c1 * boolToInt (P v) + c2 * boolToInt (Q v)) =
      c1 * c1 * edgeMeasure n adj P P +
      2 * c1 * c2 * edgeMeasure n adj P Q +
      c2 * c2 * edgeMeasure n adj Q Q := by
  unfold orderedEdgeCost edgeMeasure
  have hterm : ∀ i j : Fin n,
      (if adj i j then (c1 * boolToInt (P i) + c2 * boolToInt (Q i)) *
        (c1 * boolToInt (P j) + c2 * boolToInt (Q j)) else 0) =
      (c1 * c1) * (if P i && P j && adj i j then 1 else 0) +
      (c1 * c2) * (if P i && Q j && adj i j then 1 else 0) +
      (c2 * c1) * (if Q i && P j && adj i j then 1 else 0) +
      (c2 * c2) * (if Q i && Q j && adj i j then 1 else 0) := by
    intro i j
    cases P i <;> cases P j <;> cases Q i <;> cases Q j <;> cases adj i j <;>
      simp [boolToInt] <;>
      simp only [Int.mul_add, Int.add_mul] <;>
      (try omega) <;>
      (try (rw [Int.mul_comm c2 c1]; omega))
  have h1 : ∀ i ∈ List.finRange n,
      sumList (List.finRange n) (fun j =>
        if adj i j then (c1 * boolToInt (P i) + c2 * boolToInt (Q i)) *
          (c1 * boolToInt (P j) + c2 * boolToInt (Q j)) else 0) =
      (c1 * c1) * sumList (List.finRange n) (fun j => if P i && P j && adj i j then 1 else 0) +
      (c1 * c2) * sumList (List.finRange n) (fun j => if P i && Q j && adj i j then 1 else 0) +
      (c2 * c1) * sumList (List.finRange n) (fun j => if Q i && P j && adj i j then 1 else 0) +
      (c2 * c2) * sumList (List.finRange n) (fun j => if Q i && Q j && adj i j then 1 else 0) := by
    intro i _
    rw [sumList_congr (fun j _ => hterm i j)]
    rw [sumList_add, sumList_add, sumList_add]
    rw [sumList_smul_left, sumList_smul_left, sumList_smul_left, sumList_smul_left]
  rw [sumList_congr h1, sumList_add, sumList_add, sumList_add]
  rw [sumList_smul_left, sumList_smul_left, sumList_smul_left, sumList_smul_left]
  have hsym := edgeMeasure_symm h_symm Q P
  unfold edgeMeasure at hsym
  rw [hsym]
  have hcomm : (c2 * c1) * sumList (List.finRange n) (fun i =>
      sumList (List.finRange n) (fun j => if P i && Q j && adj i j then (1 : Int) else 0)) =
      (c1 * c2) * sumList (List.finRange n) (fun i =>
      sumList (List.finRange n) (fun j => if P i && Q j && adj i j then (1 : Int) else 0)) := by
    rw [Int.mul_comm c2 c1]
  rw [hcomm]
  have h2 : 2 * c1 * c2 = c1 * c2 + c1 * c2 := by
    rw [Int.mul_assoc 2 c1 c2]; omega
  rw [h2, Int.add_mul]
  omega

theorem edgeMeasure_U_U_zero {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_tf : IsTriFree n adj) (u : Fin n) :
    edgeMeasure n adj (maskU adj u) (maskU adj u) = 0 :=
  edgeMeasure_eq_zero_of_indep (fun x y hx hy => neigh_indep_of_triFree h_tf u x y hx hy)

theorem edgeMeasure_A_A_zero {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_tf : IsTriFree n adj) (u w : Fin n) :
    edgeMeasure n adj (maskA adj u w) (maskA adj u w) = 0 :=
  edgeMeasure_eq_zero_of_indep (fun x y hx hy => by
    have hux : adj u x = true := by simp [maskA] at hx; exact hx.1
    have huy : adj u y = true := by simp [maskA] at hy; exact hy.1
    exact neigh_indep_of_triFree h_tf u x y hux huy)

theorem edgeMeasure_B_B_zero {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_tf : IsTriFree n adj) (u w : Fin n) :
    edgeMeasure n adj (maskB adj u w) (maskB adj u w) = 0 :=
  edgeMeasure_eq_zero_of_indep (fun x y hx hy => by
    have hwx : adj w x = true := by simp [maskB] at hx; exact hx.1
    have hwy : adj w y = true := by simp [maskB] at hy; exact hy.1
    exact neigh_indep_of_triFree h_tf w x y hwx hwy)

theorem edgeMeasure_C_S_zero {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_tf : IsTriFree n adj) (u w : Fin n) :
    edgeMeasure n adj (maskC adj u w) (maskS adj u w) = 0 := by
  unfold edgeMeasure
  have h1 : ∀ i ∈ List.finRange n,
      sumList (List.finRange n) (fun j =>
        if maskC adj u w i && maskS adj u w j && adj i j then (1 : Int) else 0) = 0 := by
    intro i _
    rw [sumList_congr (g := fun _ => (0 : Int))]
    · exact sumList_zero _
    · intro j _
      by_cases hci : maskC adj u w i = true
      · by_cases hsj : maskS adj u w j = true
        · simp [maskC] at hci
          simp [maskS] at hsj
          rcases hsj with huj | hwj
          · have hij := neigh_indep_of_triFree h_tf u i j hci.1 huj
            simp [hij]
          · have hij := neigh_indep_of_triFree h_tf w i j hci.2 hwj
            simp [hij]
        · have : maskS adj u w j = false := by cases h : maskS adj u w j <;> simp_all
          simp [this]
      · have : maskC adj u w i = false := by cases h : maskC adj u w i <;> simp_all
        simp [this]
  rw [sumList_congr h1]
  exact sumList_zero _

theorem edgeMeasure_U_W_zero_of_adj {n : Nat} {adj : Fin n → Fin n → Bool}
    (h_tf : IsTriFree n adj) {u w : Fin n} (huw : adj u w = true) :
    ∀ v : Fin n, !(adj u v && adj w v) = true := by
  intro v
  cases huv : adj u v <;> cases hwv : adj w v
  · rfl
  · rfl
  · rfl
  · have hres := neigh_indep_of_triFree h_tf u w v huw huv
    rw [hwv] at hres
    cases hres

theorem edgeMeasure_U_R_eq_E_U_R_adj {n : Nat} {adj : Fin n → Fin n → Bool} :
    ∀ u w : Fin n,
      edgeMeasure n adj (maskU adj u) (maskR adj u w) =
        sumList (List.finRange n) fun i =>
          sumList (List.finRange n) fun j =>
            if adj i j then boolToInt (adj u i) * (1 - boolToInt (adj u j || adj w j)) else 0 := by
  intro u w
  unfold edgeMeasure maskU maskR
  apply sumList_congr; intro i _
  apply sumList_congr; intro j _
  cases adj u i <;> cases adj u j <;> cases adj w j <;> cases adj i j <;> decide

/- ========================================================================= -/
/- 4. Closed-Form Role-Sum Identities for All 13 Specs (`W2–W4`)             -/
/- ========================================================================= -/

theorem roleGap_V_deg_nonneg {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (hdu : 2 * deg n adj u < Int.ofNat n) :
    0 ≤ roleGap .V_deg n adj u w := by
  simp only [roleGap, roleSum4N, roleSum4D, specMeta, roleSumList]
  have hN : sumList (List.finRange n) (fun x =>
      evalTermList adj u w (rolesFn u [x]) (spec4N .V_deg)) =
      2 * (Int.ofNat n - 2 * deg n adj u) := by
    have hcon : ∀ x ∈ List.finRange n,
        evalTermList adj u w (rolesFn u [x]) (spec4N .V_deg) =
          2 * (1 - 2 * boolToInt (adj u x)) := by
      intro x _
      cases h : adj u x <;>
        simp only [evalTermList, spec4N, evalFeature, rolesFn_0, List.foldl, h, boolToInt] <;>
        decide
    rw [sumList_congr hcon, sumList_smul_left, sumList_hu]
  have hD : sumList (List.finRange n) (fun x =>
      evalTermList adj u w (rolesFn u [x]) (spec4D .V_deg)) = 0 := by
    have hcon : ∀ x ∈ List.finRange n,
        evalTermList adj u w (rolesFn u [x]) (spec4D .V_deg) = 0 := by
      intro x _
      unfold evalTermList spec4D
      rfl
    rw [sumList_congr hcon, sumList_zero]
  rw [hN, hD]
  omega

theorem roleGap_C_reg_nonneg {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (hs : Int.ofNat n ≤ 2 * cardMask (maskS adj u w)) :
    0 ≤ roleGap .C_reg n adj u w := by
  simp only [roleGap, roleSum4N, roleSum4D, specMeta, roleSumList]
  have hN : sumList (List.finRange n) (fun x =>
      evalTermList adj u w (rolesFn u [x]) (spec4N .C_reg)) =
      (-2) * (Int.ofNat n - 2 * cardMask (maskS adj u w)) := by
    have hcon : ∀ x ∈ List.finRange n,
        evalTermList adj u w (rolesFn u [x]) (spec4N .C_reg) =
          (-2) * (1 - 2 * boolToInt (adj u x || adj w x)) := by
      intro x _
      cases h1 : adj u x <;> cases h2 : adj w x <;>
        simp only [evalTermList, spec4N, evalFeature, rolesFn_0, List.foldl, h1, h2, boolToInt] <;>
        decide
    rw [sumList_congr hcon, sumList_smul_left, sumList_hs]
  have hD : sumList (List.finRange n) (fun x =>
      evalTermList adj u w (rolesFn u [x]) (spec4D .C_reg)) = 0 := by
    have hcon : ∀ x ∈ List.finRange n,
        evalTermList adj u w (rolesFn u [x]) (spec4D .C_reg) = 0 := by
      intro x _; unfold evalTermList spec4D; rfl
    rw [sumList_congr hcon, sumList_zero]
  rw [hN, hD]
  omega

theorem roleGap_N_reg_nonneg {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (hs : 2 * cardMask (maskS adj u w) ≤ Int.ofNat n) :
    0 ≤ roleGap .N_reg n adj u w := by
  simp only [roleGap, roleSum4N, roleSum4D, specMeta, roleSumList]
  have hN : sumList (List.finRange n) (fun x =>
      evalTermList adj u w (rolesFn u [x]) (spec4N .N_reg)) =
      2 * (Int.ofNat n - 2 * cardMask (maskS adj u w)) := by
    have hcon : ∀ x ∈ List.finRange n,
        evalTermList adj u w (rolesFn u [x]) (spec4N .N_reg) =
          2 * (1 - 2 * boolToInt (adj u x || adj w x)) := by
      intro x _
      cases h1 : adj u x <;> cases h2 : adj w x <;>
        simp only [evalTermList, spec4N, evalFeature, rolesFn_0, List.foldl, h1, h2, boolToInt] <;>
        decide
    rw [sumList_congr hcon, sumList_smul_left, sumList_hs]
  have hD : sumList (List.finRange n) (fun x =>
      evalTermList adj u w (rolesFn u [x]) (spec4D .N_reg)) = 0 := by
    have hcon : ∀ x ∈ List.finRange n,
        evalTermList adj u w (rolesFn u [x]) (spec4D .N_reg) = 0 := by
      intro x _; unfold evalTermList spec4D; rfl
    rw [sumList_congr hcon, sumList_zero]
  rw [hN, hD]
  omega

theorem roleGap_sq_nonneg {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) :
    0 ≤ roleGap .C_sq n adj u w ∧ 0 ≤ roleGap .N_sq n adj u w := by
  constructor <;> (
    simp only [roleGap, roleSum4N, roleSum4D, specMeta, spec4N, spec4D, roleSumList, evalTermList, List.foldl]
    decide)

/-- Scaled integer fractional half for `V_pad`: `M = 2*r_u`, `y(v) = 2*r_u` on `U`, `n - 2*d_u` on `R_u`. -/
def yVPad (n : Nat) (adj : Fin n → Fin n → Bool) (u : Fin n) : Fin n → Int :=
  let du := deg n adj u
  let ru := Int.ofNat n - du
  fun v => 2 * ru * boolToInt (maskU adj u v) + (Int.ofNat n - 2 * du) * boolToInt (maskRU adj u v)

theorem isScaledFractionalHalf_VPad {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n)
    (hn : 0 < n) (hdu : 2 * deg n adj u < Int.ofNat n) :
    IsScaledFractionalHalf n (2 * (Int.ofNat n - deg n adj u)) (yVPad n adj u) := by
  have hn_int : (0 : Int) < Int.ofNat n := by change (0 : Int) < (n : Int); omega
  have hdu0 : 0 ≤ deg n adj u := cardMask_nonneg (maskU adj u)
  have hru : 0 < Int.ofNat n - deg n adj u := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    unfold yVPad maskU maskRU
    cases h : adj u v <;>
      simp only [boolToInt, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] <;>
      ((try exact ⟨by omega, by omega⟩); (try omega))
  · unfold yVPad
    rw [sumList_add, sumList_smul_left, sumList_smul_left]
    change 2 * (2 * (Int.ofNat n - deg n adj u) * cardMask (maskU adj u) +
        (Int.ofNat n - 2 * deg n adj u) * cardMask (maskRU adj u)) =
      Int.ofNat n * (2 * (Int.ofNat n - deg n adj u))
    rw [cardMask_U_eq_deg, cardMask_RU]
    let d := deg n adj u
    let r := Int.ofNat n - d
    change 2 * (2 * r * d + (Int.ofNat n - 2 * d) * r) = Int.ofNat n * (2 * r)
    have hcomm : 2 * r * d = 2 * d * r := by
      rw [Int.mul_assoc, Int.mul_comm r d, ← Int.mul_assoc]
    rw [hcomm, ← Int.add_mul]
    have hsum : 2 * d + (Int.ofNat n - 2 * d) = Int.ofNat n := by omega
    rw [hsum, ← Int.mul_assoc, Int.mul_comm 2 (Int.ofNat n), Int.mul_assoc]

private theorem vpad_pt_N (e23 u0 u1 u2 u3 : Bool) :
    (if e23 = true then
      (if e23 = true then
          0 + 4 * (1 - 2 * boolToInt u0) * (1 - boolToInt u1) * boolToInt u2 * (1 - boolToInt u3)
        else 0) +
        1 * (1 - 2 * boolToInt u0) * (1 - 2 * boolToInt u1) * (1 - boolToInt u2) * (1 - boolToInt u3)
    else
      (if e23 = true then
          0 + 4 * (1 - 2 * boolToInt u0) * (1 - boolToInt u1) * boolToInt u2 * (1 - boolToInt u3)
        else 0)) =
      (4 * (1 - 2 * boolToInt u0) * (1 - boolToInt u1) * if (u2 && !u3 && e23) = true then 1 else 0) +
        (1 - 2 * boolToInt u0) * (1 - 2 * boolToInt u1) * if (!u2 && !u3 && e23) = true then 1 else 0 := by
  cases e23 <;> cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> decide

theorem roleSum_V_pad_identity {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n) :
    roleSum4N .V_pad n adj u w = orderedEdgeCost n adj (yVPad n adj u) ∧
    roleSum4D .V_pad n adj u w =
      (Int.ofNat n * Int.ofNat n) * ((2 * (Int.ofNat n - deg n adj u)) * (2 * (Int.ofNat n - deg n adj u))) := by
  let du := deg n adj u
  let ru := Int.ofNat n - du
  constructor
  · have hsplit : roleSum4N .V_pad n adj u w =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (4 * (1 - 2 * boolToInt (adj u x0))) * (1 - boolToInt (adj u x1)) *
              (if maskU adj u x2 && maskRU adj u x3 && adj x2 x3 then 1 else 0))))) +
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (1 - 2 * boolToInt (adj u x0)) * (1 - 2 * boolToInt (adj u x1)) *
              (if maskRU adj u x2 && maskRU adj u x3 && adj x2 x3 then 1 else 0))))) := by
      simp only [roleSum4N, specMeta, spec4N, roleSumList, evalTermList, evalFeature,
        rolesFn_0, rolesFn_1, rolesFn_2, rolesFn_3, maskU, maskRU, List.foldl]
      simp only [← sumList_add]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      exact vpad_pt_N (adj x2 x3) (adj u x0) (adj u x1) (adj u x2) (adj u x3)
    rw [hsplit]
    rw [sum4_factor, sum4_factor]
    rw [sumList_smul_left, sumList_hu]
    have hru_sum : sumList (List.finRange n) (fun x1 => 1 - boolToInt (adj u x1)) = ru := by
      have h1 : ∀ x1 ∈ List.finRange n, 1 - boolToInt (adj u x1) = boolToInt (maskRU adj u x1) := by
        intro x1 _; cases h : adj u x1 <;> simp only [maskRU, h, boolToInt] <;> decide
      rw [sumList_congr h1]
      exact cardMask_RU adj u
    rw [hru_sum]
    change (4 * (Int.ofNat n - 2 * du) * ru) * edgeMeasure n adj (maskU adj u) (maskRU adj u) +
        ((Int.ofNat n - 2 * du) * (Int.ofNat n - 2 * du)) * edgeMeasure n adj (maskRU adj u) (maskRU adj u) =
      orderedEdgeCost n adj (yVPad n adj u)
    unfold yVPad
    rw [orderedEdgeCost_two_piece h_symm (maskU adj u) (maskRU adj u) (2 * ru) (Int.ofNat n - 2 * du)]
    rw [edgeMeasure_U_U_zero h_tf u, Int.mul_zero, Int.zero_add]
    have hcoef : 2 * (2 * ru) * (Int.ofNat n - 2 * du) = 4 * (Int.ofNat n - 2 * du) * ru := by
      rw [← Int.mul_assoc 2 2 ru]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22, Int.mul_assoc 4 ru _, Int.mul_comm ru _, ← Int.mul_assoc]
    rw [hcoef]
  · have h4 : ∀ x0 x1 x2 x3 : Fin n,
        evalTermList adj u w (rolesFn u [x0, x1, x2, x3]) (spec4D .V_pad) =
          4 * (boolToInt (maskRU adj u x0) * boolToInt (maskRU adj u x1)) := by
      intro x0 x1 x2 x3
      cases h0 : adj u x0 <;> cases h1 : adj u x1 <;>
        simp only [evalTermList, spec4D, evalFeature, rolesFn_0, rolesFn_1, maskRU, List.foldl, h0, h1, boolToInt] <;>
        decide
    have hcong : roleSumList (List.finRange n) 4 (fun rs =>
          evalTermList adj u w (rolesFn u rs) (spec4D .V_pad)) =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun _ => sumList (List.finRange n) (fun _ =>
            4 * (boolToInt (maskRU adj u x0) * boolToInt (maskRU adj u x1)))))) := by
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      exact h4 x0 x1 x2 x3
    rw [show roleSum4D .V_pad n adj u w = roleSumList (List.finRange n) 4 (fun rs =>
        evalTermList adj u w (rolesFn u rs) (spec4D .V_pad)) from rfl]
    rw [hcong, sum4_den_factor, List.length_finRange]
    change 4 * (Int.ofNat n * Int.ofNat n) * (cardMask (maskRU adj u) * cardMask (maskRU adj u)) =
      (Int.ofNat n * Int.ofNat n) * ((2 * ru) * (2 * ru))
    rw [cardMask_RU]
    have h2 : (2 * ru) * (2 * ru) = 4 * (ru * ru) := by
      rw [Int.mul_assoc 2 ru (2 * ru), Int.mul_comm ru (2 * ru),
          Int.mul_assoc 2 ru ru, ← Int.mul_assoc 2 2 (ru * ru)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    rw [h2, Int.mul_comm 4 (Int.ofNat n * Int.ofNat n), Int.mul_assoc]

theorem roleGap_V_pad_nonneg {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n)
    (hn : 0 < n) (hdu : 2 * deg n adj u < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ roleGap .V_pad n adj u w := by
  obtain ⟨hN, hD⟩ := roleSum_V_pad_identity adj h_symm h_tf u w
  have hhalf := isScaledFractionalHalf_VPad adj u hn hdu
  have hlt := hnolow _ _ hhalf
  unfold roleGap
  rw [hN, hD, ← Int.mul_assoc 253]
  omega

/-- Scaled fractional half for `E_mu1` (and `E_mu2` by swapping `u` and `w`). -/
def yEMu (n : Nat) (adj : Fin n → Fin n → Bool) (p q : Fin n) : Fin n → Int :=
  let dp := deg n adj p
  let r := Int.ofNat n - cardMask (maskS adj p q)
  fun v => 2 * r * boolToInt (maskU adj p v) + (Int.ofNat n - 2 * dp) * boolToInt (maskR adj p q v)

theorem isScaledFractionalHalf_EMu {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_tf : IsTriFree n adj) {p q : Fin n} (hpq : adj p q = true)
    (hdp : 2 * deg n adj p < Int.ofNat n) (hdq : 2 * deg n adj q < Int.ofNat n) :
    IsScaledFractionalHalf n (2 * (Int.ofNat n - cardMask (maskS adj p q))) (yEMu n adj p q) := by
  have hdisj := edgeMeasure_U_W_zero_of_adj h_tf hpq
  have hs_eq : cardMask (maskS adj p q) = deg n adj p + deg n adj q := by
    unfold cardMask maskS deg
    rw [← sumList_add]
    apply sumList_congr; intro v _
    have hv := hdisj v
    cases h1 : adj p v <;> cases h2 : adj q v
    · simp [boolToInt]
    · simp [boolToInt]
    · simp [boolToInt]
    · rw [h1, h2] at hv; cases hv
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hn_int : (0 : Int) < Int.ofNat n := by change (0 : Int) < (n : Int); omega
  have hr_pos : 0 < Int.ofNat n - cardMask (maskS adj p q) := by omega
  have hdp0 : 0 ≤ deg n adj p := cardMask_nonneg (maskU adj p)
  have hdq0 : 0 ≤ deg n adj q := cardMask_nonneg (maskU adj q)
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    unfold yEMu maskU maskR
    have hv := hdisj v
    cases h1 : adj p v <;> cases h2 : adj q v
    · simp only [boolToInt, Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Int.mul_zero, Int.mul_one, Int.zero_add]; exact ⟨by omega, by omega⟩
    · simp only [boolToInt, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Int.mul_zero, Int.add_zero]; exact ⟨by omega, by omega⟩
    · simp only [boolToInt, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Int.mul_zero, Int.mul_one, Int.add_zero]; exact ⟨by omega, by omega⟩
    · rw [h1, h2] at hv; cases hv
  · unfold yEMu
    rw [sumList_add, sumList_smul_left, sumList_smul_left]
    change 2 * (2 * (Int.ofNat n - cardMask (maskS adj p q)) * cardMask (maskU adj p) +
        (Int.ofNat n - 2 * deg n adj p) * cardMask (maskR adj p q)) =
      Int.ofNat n * (2 * (Int.ofNat n - cardMask (maskS adj p q)))
    rw [cardMask_U_eq_deg, cardMask_R]
    let r := Int.ofNat n - cardMask (maskS adj p q)
    let dp := deg n adj p
    change 2 * (2 * r * dp + (Int.ofNat n - 2 * dp) * r) = Int.ofNat n * (2 * r)
    have hcomm : 2 * r * dp = 2 * dp * r := by
      rw [Int.mul_assoc, Int.mul_comm r dp, ← Int.mul_assoc]
    rw [hcomm, ← Int.add_mul]
    have hsum : 2 * dp + (Int.ofNat n - 2 * dp) = Int.ofNat n := by omega
    rw [hsum, ← Int.mul_assoc, Int.mul_comm 2 (Int.ofNat n), Int.mul_assoc]

private theorem emu1_pt_N (e23 u0 u1 w1 u2 w2 u3 w3 : Bool) :
    (if e23 = true then
      (if e23 = true then
          0 + 4 * (1 - 2 * boolToInt u0) * (1 - boolToInt (u1 || w1)) * boolToInt u2 * (1 - boolToInt (u3 || w3))
        else 0) +
        1 * (1 - 2 * boolToInt u0) * (1 - 2 * boolToInt u1) *
          (1 - boolToInt (u2 || w2)) * (1 - boolToInt (u3 || w3))
    else
      (if e23 = true then
          0 + 4 * (1 - 2 * boolToInt u0) * (1 - boolToInt (u1 || w1)) * boolToInt u2 * (1 - boolToInt (u3 || w3))
        else 0)) =
      (4 * (1 - 2 * boolToInt u0) * boolToInt (!(u1 || w1)) * if (u2 && !(u3 || w3) && e23) = true then 1 else 0) +
        (1 - 2 * boolToInt u0) * (1 - 2 * boolToInt u1) *
          if (!(u2 || w2) && !(u3 || w3) && e23) = true then 1 else 0 := by
  cases e23
  · cases u2 <;> cases w2 <;> cases u3 <;> cases w3 <;> simp [boolToInt]
  · cases u0 <;> cases u1 <;> cases w1 <;> cases u2 <;> cases w2 <;> cases u3 <;> cases w3 <;> decide

theorem roleSum_E_mu1_identity {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n) :
    roleSum4N .E_mu1 n adj u w = orderedEdgeCost n adj (yEMu n adj u w) ∧
    roleSum4D .E_mu1 n adj u w =
      (Int.ofNat n * Int.ofNat n) *
        ((2 * (Int.ofNat n - cardMask (maskS adj u w))) * (2 * (Int.ofNat n - cardMask (maskS adj u w)))) := by
  let du := deg n adj u
  let r := Int.ofNat n - cardMask (maskS adj u w)
  constructor
  · have hsplit : roleSum4N .E_mu1 n adj u w =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (4 * (1 - 2 * boolToInt (adj u x0))) * boolToInt (maskR adj u w x1) *
              (if maskU adj u x2 && maskR adj u w x3 && adj x2 x3 then 1 else 0))))) +
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (1 - 2 * boolToInt (adj u x0)) * (1 - 2 * boolToInt (adj u x1)) *
              (if maskR adj u w x2 && maskR adj u w x3 && adj x2 x3 then 1 else 0))))) := by
      simp only [roleSum4N, specMeta, spec4N, roleSumList, evalTermList, evalFeature,
        rolesFn_0, rolesFn_1, rolesFn_2, rolesFn_3, maskU, maskR, List.foldl]
      simp only [← sumList_add]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      exact emu1_pt_N (adj x2 x3) (adj u x0) (adj u x1) (adj w x1) (adj u x2) (adj w x2) (adj u x3) (adj w x3)
    rw [hsplit, sum4_factor, sum4_factor, sumList_smul_left, sumList_hu]
    change (4 * (Int.ofNat n - 2 * du) * cardMask (maskR adj u w)) *
          edgeMeasure n adj (maskU adj u) (maskR adj u w) +
        ((Int.ofNat n - 2 * du) * (Int.ofNat n - 2 * du)) *
          edgeMeasure n adj (maskR adj u w) (maskR adj u w) =
      orderedEdgeCost n adj (yEMu n adj u w)
    rw [cardMask_R]
    unfold yEMu
    rw [orderedEdgeCost_two_piece h_symm (maskU adj u) (maskR adj u w) (2 * r) (Int.ofNat n - 2 * du)]
    rw [edgeMeasure_U_U_zero h_tf u, Int.mul_zero, Int.zero_add]
    have hcoef : 2 * (2 * r) * (Int.ofNat n - 2 * du) = 4 * (Int.ofNat n - 2 * du) * r := by
      rw [← Int.mul_assoc 2 2 r]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22, Int.mul_assoc 4 r _, Int.mul_comm r _, ← Int.mul_assoc]
    rw [hcoef]
  · have hcong : roleSumList (List.finRange n) 4 (fun rs =>
          evalTermList adj u w (rolesFn u rs) (spec4D .E_mu1)) =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun _ => sumList (List.finRange n) (fun _ =>
            4 * (boolToInt (maskR adj u w x0) * boolToInt (maskR adj u w x1)))))) := by
      simp only [roleSumList]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      cases h0 : adj u x0 <;> cases h1 : adj w x0 <;> cases h2 : adj u x1 <;> cases h3 : adj w x1 <;>
        simp only [evalTermList, spec4D, evalFeature, rolesFn_0, rolesFn_1, maskR, List.foldl, h0, h1, h2, h3, boolToInt] <;>
        decide
    rw [show roleSum4D .E_mu1 n adj u w = roleSumList (List.finRange n) 4 (fun rs =>
        evalTermList adj u w (rolesFn u rs) (spec4D .E_mu1)) from rfl]
    rw [hcong, sum4_den_factor, List.length_finRange]
    change 4 * (Int.ofNat n * Int.ofNat n) * (cardMask (maskR adj u w) * cardMask (maskR adj u w)) =
      (Int.ofNat n * Int.ofNat n) * ((2 * r) * (2 * r))
    rw [cardMask_R]
    have h2 : (2 * r) * (2 * r) = 4 * (r * r) := by
      rw [Int.mul_assoc 2 r (2 * r), Int.mul_comm r (2 * r),
          Int.mul_assoc 2 r r, ← Int.mul_assoc 2 2 (r * r)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    rw [h2, Int.mul_comm 4 (Int.ofNat n * Int.ofNat n), Int.mul_assoc]

private theorem emu2_pt_N (e23 w0 u1 w1 u2 w2 u3 w3 : Bool) :
    (if e23 = true then
      (if e23 = true then
          0 + 4 * (1 - 2 * boolToInt w0) * (1 - boolToInt (u1 || w1)) * boolToInt w2 * (1 - boolToInt (u3 || w3))
        else 0) +
        1 * (1 - 2 * boolToInt w0) * (1 - 2 * boolToInt w1) *
          (1 - boolToInt (u2 || w2)) * (1 - boolToInt (u3 || w3))
    else
      (if e23 = true then
          0 + 4 * (1 - 2 * boolToInt w0) * (1 - boolToInt (u1 || w1)) * boolToInt w2 * (1 - boolToInt (u3 || w3))
        else 0)) =
      (4 * (1 - 2 * boolToInt w0) * boolToInt (!(w1 || u1)) * if (w2 && !(w3 || u3) && e23) = true then 1 else 0) +
        (1 - 2 * boolToInt w0) * (1 - 2 * boolToInt w1) *
          if (!(w2 || u2) && !(w3 || u3) && e23) = true then 1 else 0 := by
  cases e23
  · cases u2 <;> cases w2 <;> cases u3 <;> cases w3 <;> simp [boolToInt]
  · cases w0 <;> cases u1 <;> cases w1 <;> cases u2 <;> cases w2 <;> cases u3 <;> cases w3 <;> decide

theorem roleSum_E_mu2_identity {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n) :
    roleSum4N .E_mu2 n adj u w = orderedEdgeCost n adj (yEMu n adj w u) ∧
    roleSum4D .E_mu2 n adj u w =
      (Int.ofNat n * Int.ofNat n) *
        ((2 * (Int.ofNat n - cardMask (maskS adj w u))) * (2 * (Int.ofNat n - cardMask (maskS adj w u)))) := by
  let dw := deg n adj w
  let r := Int.ofNat n - cardMask (maskS adj w u)
  constructor
  · have hsplit : roleSum4N .E_mu2 n adj u w =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (4 * (1 - 2 * boolToInt (adj w x0))) * boolToInt (maskR adj w u x1) *
              (if maskU adj w x2 && maskR adj w u x3 && adj x2 x3 then 1 else 0))))) +
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (1 - 2 * boolToInt (adj w x0)) * (1 - 2 * boolToInt (adj w x1)) *
              (if maskR adj w u x2 && maskR adj w u x3 && adj x2 x3 then 1 else 0))))) := by
      simp only [roleSum4N, specMeta, spec4N, roleSumList, evalTermList, evalFeature,
        rolesFn_0, rolesFn_1, rolesFn_2, rolesFn_3, maskU, maskR, List.foldl]
      simp only [← sumList_add]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      exact emu2_pt_N (adj x2 x3) (adj w x0) (adj u x1) (adj w x1) (adj u x2) (adj w x2) (adj u x3) (adj w x3)
    rw [hsplit, sum4_factor, sum4_factor, sumList_smul_left, sumList_hu]
    change (4 * (Int.ofNat n - 2 * dw) * cardMask (maskR adj w u)) *
          edgeMeasure n adj (maskU adj w) (maskR adj w u) +
        ((Int.ofNat n - 2 * dw) * (Int.ofNat n - 2 * dw)) *
          edgeMeasure n adj (maskR adj w u) (maskR adj w u) =
      orderedEdgeCost n adj (yEMu n adj w u)
    rw [cardMask_R]
    unfold yEMu
    rw [orderedEdgeCost_two_piece h_symm (maskU adj w) (maskR adj w u) (2 * r) (Int.ofNat n - 2 * dw)]
    rw [edgeMeasure_U_U_zero h_tf w, Int.mul_zero, Int.zero_add]
    have hcoef : 2 * (2 * r) * (Int.ofNat n - 2 * dw) = 4 * (Int.ofNat n - 2 * dw) * r := by
      rw [← Int.mul_assoc 2 2 r]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22, Int.mul_assoc 4 r _, Int.mul_comm r _, ← Int.mul_assoc]
    rw [hcoef]
  · have hcong : roleSumList (List.finRange n) 4 (fun rs =>
          evalTermList adj u w (rolesFn u rs) (spec4D .E_mu2)) =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun _ => sumList (List.finRange n) (fun _ =>
            4 * (boolToInt (maskR adj w u x0) * boolToInt (maskR adj w u x1)))))) := by
      simp only [roleSumList]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      cases h0 : adj u x0 <;> cases h1 : adj w x0 <;> cases h2 : adj u x1 <;> cases h3 : adj w x1 <;>
        simp only [evalTermList, spec4D, evalFeature, rolesFn_0, rolesFn_1, maskR, List.foldl, h0, h1, h2, h3, boolToInt] <;>
        decide
    rw [show roleSum4D .E_mu2 n adj u w = roleSumList (List.finRange n) 4 (fun rs =>
        evalTermList adj u w (rolesFn u rs) (spec4D .E_mu2)) from rfl]
    rw [hcong, sum4_den_factor, List.length_finRange]
    change 4 * (Int.ofNat n * Int.ofNat n) * (cardMask (maskR adj w u) * cardMask (maskR adj w u)) =
      (Int.ofNat n * Int.ofNat n) * ((2 * r) * (2 * r))
    rw [cardMask_R]
    have h2 : (2 * r) * (2 * r) = 4 * (r * r) := by
      rw [Int.mul_assoc 2 r (2 * r), Int.mul_comm r (2 * r),
          Int.mul_assoc 2 r r, ← Int.mul_assoc 2 2 (r * r)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    rw [h2, Int.mul_comm 4 (Int.ofNat n * Int.ofNat n), Int.mul_assoc]

theorem roleGap_E_mu_nonneg {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) {u w : Fin n} (huw : adj u w = true)
    (hdu : 2 * deg n adj u < Int.ofNat n) (hdw : 2 * deg n adj w < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ roleGap .E_mu1 n adj u w ∧ 0 ≤ roleGap .E_mu2 n adj u w := by
  have hwu : adj w u = true := by rw [← h_symm u w]; exact huw
  constructor
  · obtain ⟨hN, hD⟩ := roleSum_E_mu1_identity adj h_symm h_tf u w
    have hlt := hnolow _ _ (isScaledFractionalHalf_EMu adj h_tf huw hdu hdw)
    unfold roleGap; rw [hN, hD, ← Int.mul_assoc 253]; omega
  · obtain ⟨hN, hD⟩ := roleSum_E_mu2_identity adj h_symm h_tf u w
    have hlt := hnolow _ _ (isScaledFractionalHalf_EMu adj h_tf hwu hdw hdu)
    unfold roleGap; rw [hN, hD, ← Int.mul_assoc 253]; omega

/-- Scaled fractional half for `C_shr_u`: `M = 2*b`, `y(v) = 2*b` on `U`, `n - 2*d_u` on `B'`. -/
def yCShrU (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Int :=
  let du := deg n adj u
  let b := cardMask (maskB adj u w)
  fun v => 2 * b * boolToInt (maskU adj u v) + (Int.ofNat n - 2 * du) * boolToInt (maskB adj u w v)

theorem isScaledFractionalHalf_CShrU {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (hdu : 2 * deg n adj u < Int.ofNat n) (hs : Int.ofNat n ≤ 2 * cardMask (maskS adj u w)) :
    IsScaledFractionalHalf n (2 * cardMask (maskB adj u w)) (yCShrU n adj u w) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hn_int : (0 : Int) < Int.ofNat n := by change (0 : Int) < (n : Int); omega
  rcases cardMask_partition_UW adj u w with ⟨hdu_eq, hdw_eq, hs_eq, hxor_eq⟩
  have ha0 : 0 ≤ cardMask (maskA adj u w) := cardMask_nonneg _
  have hb0 : 0 ≤ cardMask (maskB adj u w) := cardMask_nonneg _
  have hc0 : 0 ≤ cardMask (maskC adj u w) := cardMask_nonneg _
  have hb_pos : 0 < cardMask (maskB adj u w) := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    unfold yCShrU
    have hu_val : maskU adj u v = adj u v := rfl
    have hb_val : maskB adj u w v = (adj w v && !adj u v) := rfl
    rw [hu_val, hb_val]
    cases h1 : adj u v <;> cases h2 : adj w v <;>
      simp only [boolToInt, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        ↓reduceIte, Bool.false_eq_true, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] <;>
      ((try exact ⟨by omega, by omega⟩); (try omega))
  · unfold yCShrU
    rw [sumList_add, sumList_smul_left, sumList_smul_left]
    change 2 * (2 * cardMask (maskB adj u w) * cardMask (maskU adj u) +
        (Int.ofNat n - 2 * deg n adj u) * cardMask (maskB adj u w)) =
      Int.ofNat n * (2 * cardMask (maskB adj u w))
    rw [cardMask_U_eq_deg]
    let b := cardMask (maskB adj u w)
    let du := deg n adj u
    change 2 * (2 * b * du + (Int.ofNat n - 2 * du) * b) = Int.ofNat n * (2 * b)
    have hcomm : 2 * b * du = 2 * du * b := by
      rw [Int.mul_assoc, Int.mul_comm b du, ← Int.mul_assoc]
    rw [hcomm, ← Int.add_mul]
    have hsum : 2 * du + (Int.ofNat n - 2 * du) = Int.ofNat n := by omega
    rw [hsum, ← Int.mul_assoc, Int.mul_comm 2 (Int.ofNat n), Int.mul_assoc]

theorem roleSum_C_shr_u_identity {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n) :
    cardMask (maskB adj u w) * roleSum4N .C_shr_u n adj u w = orderedEdgeCost n adj (yCShrU n adj u w) ∧
    cardMask (maskB adj u w) * roleSum4D .C_shr_u n adj u w =
      (Int.ofNat n * Int.ofNat n) * ((2 * cardMask (maskB adj u w)) * (2 * cardMask (maskB adj u w))) := by
  let b := cardMask (maskB adj u w)
  let du := deg n adj u
  constructor
  · have hsum : roleSum4N .C_shr_u n adj u w =
        4 * (Int.ofNat n - 2 * du) * edgeMeasure n adj (maskU adj u) (maskB adj u w) := by
      have hcong : roleSum4N .C_shr_u n adj u w =
          sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
            sumList (List.finRange n) (fun x2 =>
              (4 * (1 - 2 * boolToInt (adj u x0))) *
                (if maskU adj u x1 && maskB adj u w x2 && adj x1 x2 then 1 else 0)))) := by
        simp only [roleSum4N, specMeta, spec4N, roleSumList]
        apply sumList_congr; intro x0 _
        apply sumList_congr; intro x1 _
        apply sumList_congr; intro x2 _
        cases h0 : adj x1 x2 <;> cases h1 : adj u x0 <;> cases h2 : adj u x1 <;>
          cases h3 : adj u x2 <;> cases h4 : adj w x2 <;>
          simp only [evalTermList, evalFeature, rolesFn_0, rolesFn_1, rolesFn_2,
            maskU, maskB, List.foldl, h0, h1, h2, h3, h4, boolToInt] <;>
          decide
      rw [hcong, sum3_factor, sumList_smul_left, sumList_hu]
      rfl
    rw [hsum]
    unfold yCShrU
    rw [orderedEdgeCost_two_piece h_symm (maskU adj u) (maskB adj u w) (2 * b) (Int.ofNat n - 2 * du)]
    rw [edgeMeasure_U_U_zero h_tf u, edgeMeasure_B_B_zero h_tf u w]
    simp only [Int.mul_zero, Int.zero_add, Int.add_zero]
    have h1 : b * (4 * (Int.ofNat n - 2 * du) * edgeMeasure n adj (maskU adj u) (maskB adj u w)) =
        2 * (2 * b) * (Int.ofNat n - 2 * du) * edgeMeasure n adj (maskU adj u) (maskB adj u w) := by
      have h4 : (2 : Int) * (2 * b) = 4 * b := by omega
      rw [h4, ← Int.mul_assoc b (4 * (Int.ofNat n - 2 * du)) _,
          Int.mul_comm b (4 * (Int.ofNat n - 2 * du)),
          Int.mul_assoc 4 (Int.ofNat n - 2 * du) b,
          Int.mul_comm (Int.ofNat n - 2 * du) b,
          ← Int.mul_assoc 4 b (Int.ofNat n - 2 * du)]
    exact h1
  · have hcong : roleSumList (List.finRange n) 3 (fun rs =>
          evalTermList adj u w (rolesFn u rs) (spec4D .C_shr_u)) =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun _ =>
          sumList (List.finRange n) (fun _ => 4 * boolToInt (maskB adj u w x0)))) := by
      simp only [roleSumList]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      cases h0 : adj u x0 <;> cases h1 : adj w x0 <;>
        simp only [evalTermList, spec4D, evalFeature, rolesFn_0, maskB, List.foldl, h0, h1, boolToInt] <;>
        decide
    rw [show roleSum4D .C_shr_u n adj u w = roleSumList (List.finRange n) 3 (fun rs =>
        evalTermList adj u w (rolesFn u rs) (spec4D .C_shr_u)) from rfl]
    rw [hcong, sum3_den_factor, List.length_finRange]
    change b * (4 * (Int.ofNat n * Int.ofNat n) * b) =
      (Int.ofNat n * Int.ofNat n) * ((2 * b) * (2 * b))
    have h2 : (2 * b) * (2 * b) = 4 * (b * b) := by
      rw [Int.mul_assoc 2 b (2 * b), Int.mul_comm b (2 * b), Int.mul_assoc 2 b b, ← Int.mul_assoc 2 2 (b * b)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    rw [h2, Int.mul_comm (4 * (Int.ofNat n * Int.ofNat n)) b]
    rw [← Int.mul_assoc b b (4 * (Int.ofNat n * Int.ofNat n))]
    rw [Int.mul_comm (b * b) (4 * (Int.ofNat n * Int.ofNat n))]
    rw [Int.mul_comm 4 (Int.ofNat n * Int.ofNat n), Int.mul_assoc]

theorem roleGap_C_shr_u_nonneg {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n)
    (hdu : 2 * deg n adj u < Int.ofNat n) (hs : Int.ofNat n ≤ 2 * cardMask (maskS adj u w))
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ roleGap .C_shr_u n adj u w := by
  rcases cardMask_partition_UW adj u w with ⟨hdu_eq, hdw_eq, hs_eq, hxor_eq⟩
  have ha0 : 0 ≤ cardMask (maskA adj u w) := cardMask_nonneg _
  have hc0 : 0 ≤ cardMask (maskC adj u w) := cardMask_nonneg _
  have hb_pos : 0 < cardMask (maskB adj u w) := by omega
  obtain ⟨hN, hD⟩ := roleSum_C_shr_u_identity adj h_symm h_tf u w
  have hlt := hnolow _ _ (isScaledFractionalHalf_CShrU adj u w hdu hs)
  have hmul : 0 < cardMask (maskB adj u w) * roleGap .C_shr_u n adj u w := by
    unfold roleGap
    rw [Int.mul_sub]
    have h1 : cardMask (maskB adj u w) * (5000 * roleSum4N .C_shr_u n adj u w) =
        5000 * (cardMask (maskB adj u w) * roleSum4N .C_shr_u n adj u w) := by
      rw [← Int.mul_assoc, Int.mul_comm (cardMask (maskB adj u w)) 5000, Int.mul_assoc]
    have h2 : cardMask (maskB adj u w) * (253 * roleSum4D .C_shr_u n adj u w) =
        253 * (cardMask (maskB adj u w) * roleSum4D .C_shr_u n adj u w) := by
      rw [← Int.mul_assoc, Int.mul_comm (cardMask (maskB adj u w)) 253, Int.mul_assoc]
    rw [h1, h2, hN, hD, ← Int.mul_assoc 253]
    omega
  have hle : cardMask (maskB adj u w) * 0 ≤ cardMask (maskB adj u w) * roleGap .C_shr_u n adj u w := by
    rw [Int.mul_zero]; omega
  exact int_cancel_pos_left hb_pos hle

/-- `C_shr_w` mirrors `C_shr_u` with `u` and `w` swapped. -/
theorem roleGap_C_shr_w_nonneg {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n)
    (hdw : 2 * deg n adj w < Int.ofNat n) (hs : Int.ofNat n ≤ 2 * cardMask (maskS adj u w))
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ roleGap .C_shr_w n adj u w := by
  have hS_swap : maskS adj u w = maskS adj w u := by funext v; simp [maskS, Bool.or_comm]
  have hB_swap : maskB adj w u = maskA adj u w := by funext v; simp [maskB, maskA]
  have hswapN : roleSum4N .C_shr_w n adj u w = roleSum4N .C_shr_u n adj w u := by
    simp only [roleSum4N, specMeta, spec4N, roleSumList]
    apply sumList_congr; intro x0 _
    apply sumList_congr; intro x1 _
    apply sumList_congr; intro x2 _
    cases h0 : adj x1 x2 <;> cases h1 : adj w x0 <;>
      cases h2 : adj w x1 <;> cases h3 : adj u x2 <;> cases h4 : adj w x2 <;>
      simp only [evalTermList, evalFeature, rolesFn_0, rolesFn_1, rolesFn_2, List.foldl,
        h0, h1, h2, h3, h4, boolToInt] <;>
      decide
  have hswapD : roleSum4D .C_shr_w n adj u w = roleSum4D .C_shr_u n adj w u := by
    simp only [roleSum4D, specMeta, spec4D, roleSumList]
    apply sumList_congr; intro x0 _
    apply sumList_congr; intro x1 _
    apply sumList_congr; intro x2 _
    cases h0 : adj u x0 <;> cases h1 : adj w x0 <;>
      simp only [evalTermList, evalFeature, rolesFn_0, List.foldl, h0, h1, boolToInt] <;>
      decide
  have hgap : roleGap .C_shr_w n adj u w = roleGap .C_shr_u n adj w u := by
    unfold roleGap; rw [hswapN, hswapD]
  rw [hgap]
  apply roleGap_C_shr_u_nonneg adj h_symm h_tf w u hdw
  · rw [← hS_swap]; exact hs
  · exact hnolow

/-- Scaled fractional half for `C_shr_sym`: `M = 2*(a+b)`, `y = 2*(a+b)` on `C`, `n - 2*c` on `A ∪ B'`. -/
def yCShrSym (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Int :=
  let ab := cardMask (maskXor adj u w)
  let c := cardMask (maskC adj u w)
  fun v => 2 * ab * boolToInt (maskC adj u w v) + (Int.ofNat n - 2 * c) * boolToInt (maskXor adj u w v)

theorem isScaledFractionalHalf_CShrSym {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (hdu : 2 * deg n adj u < Int.ofNat n) (hdw : 2 * deg n adj w < Int.ofNat n)
    (hs : Int.ofNat n ≤ 2 * cardMask (maskS adj u w)) :
    IsScaledFractionalHalf n (2 * cardMask (maskXor adj u w)) (yCShrSym n adj u w) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hn_int : (0 : Int) < Int.ofNat n := by change (0 : Int) < (n : Int); omega
  rcases cardMask_partition_UW adj u w with ⟨hdu_eq, hdw_eq, hs_eq, hxor_eq⟩
  have ha0 : 0 ≤ cardMask (maskA adj u w) := cardMask_nonneg _
  have hb0 : 0 ≤ cardMask (maskB adj u w) := cardMask_nonneg _
  have hc0 : 0 ≤ cardMask (maskC adj u w) := cardMask_nonneg _
  have hab_pos : 0 < cardMask (maskXor adj u w) := by omega
  have h2c : 2 * cardMask (maskC adj u w) < Int.ofNat n := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    unfold yCShrSym
    have hc_val : maskC adj u w v = (adj u v && adj w v) := rfl
    have hx_val : maskXor adj u w v = (adj u v != adj w v) := rfl
    rw [hc_val, hx_val]
    cases h1 : adj u v <;> cases h2 : adj w v <;>
      (simp only [boolToInt, Bool.and_true, Bool.and_false, Bool.bne_true, Bool.bne_false,
        Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add];
       ((try exact ⟨by omega, by omega⟩); (try omega)))
  · unfold yCShrSym
    rw [sumList_add, sumList_smul_left, sumList_smul_left]
    change 2 * (2 * cardMask (maskXor adj u w) * cardMask (maskC adj u w) +
        (Int.ofNat n - 2 * cardMask (maskC adj u w)) * cardMask (maskXor adj u w)) =
      Int.ofNat n * (2 * cardMask (maskXor adj u w))
    let ab := cardMask (maskXor adj u w)
    let c := cardMask (maskC adj u w)
    change 2 * (2 * ab * c + (Int.ofNat n - 2 * c) * ab) = Int.ofNat n * (2 * ab)
    have hcomm : 2 * ab * c = 2 * c * ab := by
      rw [Int.mul_assoc, Int.mul_comm ab c, ← Int.mul_assoc]
    rw [hcomm, ← Int.add_mul]
    have hsum : 2 * c + (Int.ofNat n - 2 * c) = Int.ofNat n := by omega
    rw [hsum, ← Int.mul_assoc, Int.mul_comm 2 (Int.ofNat n), Int.mul_assoc]

private theorem cshrsym_pt_N (e23 u0 w0 u1 w1 u2 w2 u3 w3 : Bool) :
    (if e23 = true then
      0 + 2 * (1 - 2 * boolToInt (u0 && w0)) * (1 - 2 * boolToInt (u1 && w1)) *
        boolToInt (u2 && !w2) * boolToInt (w3 && !u3)
    else 0) =
      2 * (1 - 2 * boolToInt (u0 && w0)) * (1 - 2 * boolToInt (u1 && w1)) *
        if ((u2 && !w2) && (w3 && !u3) && e23) = true then 1 else 0 := by
  cases e23
  · cases u2 <;> cases w2 <;> cases u3 <;> cases w3 <;> simp [boolToInt]
  · cases u0 <;> cases w0 <;> cases u1 <;> cases w1 <;> cases u2 <;> cases w2 <;> cases u3 <;> cases w3 <;> decide

theorem roleSum_C_shr_sym_identity {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n) :
    roleSum4N .C_shr_sym n adj u w = orderedEdgeCost n adj (yCShrSym n adj u w) ∧
    roleSum4D .C_shr_sym n adj u w =
      (Int.ofNat n * Int.ofNat n) * ((2 * cardMask (maskXor adj u w)) * (2 * cardMask (maskXor adj u w))) := by
  let ab := cardMask (maskXor adj u w)
  let c := cardMask (maskC adj u w)
  constructor
  · have hN : roleSum4N .C_shr_sym n adj u w =
        2 * ((Int.ofNat n - 2 * c) * (Int.ofNat n - 2 * c)) *
          edgeMeasure n adj (maskA adj u w) (maskB adj u w) := by
      have hcong : roleSum4N .C_shr_sym n adj u w =
          sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
            sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
              (2 * (1 - 2 * boolToInt (adj u x0 && adj w x0))) *
                (1 - 2 * boolToInt (adj u x1 && adj w x1)) *
                (if maskA adj u w x2 && maskB adj u w x3 && adj x2 x3 then 1 else 0))))) := by
        simp only [roleSum4N, specMeta, spec4N, roleSumList, evalTermList, evalFeature,
          rolesFn_0, rolesFn_1, rolesFn_2, rolesFn_3, maskA, maskB, List.foldl]
        apply sumList_congr; intro x0 _
        apply sumList_congr; intro x1 _
        apply sumList_congr; intro x2 _
        apply sumList_congr; intro x3 _
        exact cshrsym_pt_N (adj x2 x3) (adj u x0) (adj w x0) (adj u x1) (adj w x1)
          (adj u x2) (adj w x2) (adj u x3) (adj w x3)
      rw [hcong, sum4_factor, sumList_smul_left, sumList_hc]
      rw [Int.mul_assoc 2 (Int.ofNat n - 2 * c) (Int.ofNat n - 2 * c)]
      rfl
    have hC_zero : edgeMeasure n adj (maskC adj u w) (maskC adj u w) = 0 :=
      edgeMeasure_eq_zero_of_indep (fun x y hx hy => by
        simp [maskC] at hx hy; exact neigh_indep_of_triFree h_tf u x y hx.1 hy.1)
    have hCX_zero : edgeMeasure n adj (maskC adj u w) (maskXor adj u w) = 0 := by
      unfold edgeMeasure
      have h1 : ∀ i ∈ List.finRange n,
          sumList (List.finRange n) (fun j =>
            if maskC adj u w i && maskXor adj u w j && adj i j then (1 : Int) else 0) = 0 := by
        intro i _
        rw [sumList_congr (g := fun _ => (0 : Int))]
        · exact sumList_zero _
        · intro j _
          by_cases hci : maskC adj u w i = true
          · by_cases hxj : maskXor adj u w j = true
            · simp [maskC] at hci; simp [maskXor] at hxj
              cases huj : adj u j <;> cases hwj : adj w j <;> simp_all
              · have hij := neigh_indep_of_triFree h_tf w i j hci.2 hwj; simp [hij]
              · have hij := neigh_indep_of_triFree h_tf u i j hci.1 huj; simp [hij]
            · have : maskXor adj u w j = false := by cases h : maskXor adj u w j <;> simp_all
              simp [this]
          · have : maskC adj u w i = false := by cases h : maskC adj u w i <;> simp_all
            simp [this]
      rw [sumList_congr h1]; exact sumList_zero _
    have hX_split : edgeMeasure n adj (maskXor adj u w) (maskXor adj u w) =
        2 * edgeMeasure n adj (maskA adj u w) (maskB adj u w) := by
      have h1 : edgeMeasure n adj (maskXor adj u w) (maskXor adj u w) =
          edgeMeasure n adj (maskA adj u w) (maskA adj u w) +
          edgeMeasure n adj (maskA adj u w) (maskB adj u w) +
          edgeMeasure n adj (maskB adj u w) (maskA adj u w) +
          edgeMeasure n adj (maskB adj u w) (maskB adj u w) := by
        unfold edgeMeasure maskXor maskA maskB
        rw [← sumList_add, ← sumList_add, ← sumList_add]
        apply sumList_congr; intro i _
        rw [← sumList_add, ← sumList_add, ← sumList_add]
        apply sumList_congr; intro j _
        cases h0 : adj u i <;> cases h1 : adj w i <;>
          cases h2 : adj u j <;> cases h3 : adj w j <;> cases h4 : adj i j <;>
          decide
      rw [h1, edgeMeasure_A_A_zero h_tf u w, edgeMeasure_B_B_zero h_tf u w]
      rw [edgeMeasure_symm h_symm (maskB adj u w) (maskA adj u w)]
      omega
    rw [hN]
    unfold yCShrSym
    rw [orderedEdgeCost_two_piece h_symm (maskC adj u w) (maskXor adj u w) (2 * ab) (Int.ofNat n - 2 * c)]
    rw [hC_zero, hCX_zero, hX_split]
    simp only [Int.mul_zero, Int.zero_add]
    rw [Int.mul_comm 2 ((Int.ofNat n - 2 * c) * (Int.ofNat n - 2 * c)), Int.mul_assoc]
  · have hcong : roleSumList (List.finRange n) 4 (fun rs =>
          evalTermList adj u w (rolesFn u rs) (spec4D .C_shr_sym)) =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun _ => sumList (List.finRange n) (fun _ =>
            4 * (boolToInt (maskXor adj u w x0) * boolToInt (maskXor adj u w x1)))))) := by
      simp only [roleSumList]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      cases h0 : adj u x0 <;> cases h1 : adj w x0 <;> cases h2 : adj u x1 <;> cases h3 : adj w x1 <;>
        simp only [evalTermList, spec4D, evalFeature, rolesFn_0, rolesFn_1, maskXor, List.foldl, h0, h1, h2, h3, boolToInt] <;>
        decide
    rw [show roleSum4D .C_shr_sym n adj u w = roleSumList (List.finRange n) 4 (fun rs =>
        evalTermList adj u w (rolesFn u rs) (spec4D .C_shr_sym)) from rfl]
    rw [hcong, sum4_den_factor, List.length_finRange]
    change 4 * (Int.ofNat n * Int.ofNat n) * (ab * ab) =
      (Int.ofNat n * Int.ofNat n) * ((2 * ab) * (2 * ab))
    have h2 : (2 * ab) * (2 * ab) = 4 * (ab * ab) := by
      rw [Int.mul_assoc 2 ab (2 * ab), Int.mul_comm ab (2 * ab), Int.mul_assoc 2 ab ab, ← Int.mul_assoc 2 2 (ab * ab)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    rw [h2, Int.mul_comm 4 (Int.ofNat n * Int.ofNat n), Int.mul_assoc]

theorem roleGap_C_shr_sym_nonneg {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj) (u w : Fin n)
    (hdu : 2 * deg n adj u < Int.ofNat n) (hdw : 2 * deg n adj w < Int.ofNat n)
    (hs : Int.ofNat n ≤ 2 * cardMask (maskS adj u w))
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ roleGap .C_shr_sym n adj u w := by
  obtain ⟨hN, hD⟩ := roleSum_C_shr_sym_identity adj h_symm h_tf u w
  have hlt := hnolow _ _ (isScaledFractionalHalf_CShrSym adj u w hdu hdw hs)
  unfold roleGap; rw [hN, hD, ← Int.mul_assoc 253]; omega

/-- Scaled fractional half for `C_hom`: `M = 2*s`, `y(v) = n` on `S`, `0` on `R`. -/
def yCHom (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Int :=
  fun v => Int.ofNat n * boolToInt (maskS adj u w v)

theorem isScaledFractionalHalf_CHom {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (hn : 0 < n) (hs : Int.ofNat n ≤ 2 * cardMask (maskS adj u w)) :
    IsScaledFractionalHalf n (2 * cardMask (maskS adj u w)) (yCHom n adj u w) := by
  have hn_int : (0 : Int) < Int.ofNat n := by change (0 : Int) < (n : Int); omega
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    unfold yCHom
    have hs_val : maskS adj u w v = (adj u v || adj w v) := rfl
    rw [hs_val]
    cases h1 : adj u v <;> cases h2 : adj w v <;>
      (simp only [boolToInt, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true,
        Int.mul_zero, Int.mul_one];
       ((try exact ⟨by omega, by omega⟩); (try omega)))
  · unfold yCHom
    rw [sumList_smul_left]
    change 2 * (Int.ofNat n * cardMask (maskS adj u w)) = Int.ofNat n * (2 * cardMask (maskS adj u w))
    rw [← Int.mul_assoc, Int.mul_comm 2 (Int.ofNat n), Int.mul_assoc]

theorem roleSum_C_hom_identity {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n) :
    (Int.ofNat n * Int.ofNat n) * roleSum4N .C_hom n adj u w = 4 * orderedEdgeCost n adj (yCHom n adj u w) ∧
    (Int.ofNat n * Int.ofNat n) * roleSum4D .C_hom n adj u w =
      4 * ((Int.ofNat n * Int.ofNat n) * ((2 * cardMask (maskS adj u w)) * (2 * cardMask (maskS adj u w)))) := by
  let s := cardMask (maskS adj u w)
  constructor
  · have hN : roleSum4N .C_hom n adj u w = 4 * edgeMeasure n adj (maskS adj u w) (maskS adj u w) := by
      have hcong : roleSum4N .C_hom n adj u w =
          sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
            4 * (if maskS adj u w x0 && maskS adj u w x1 && adj x0 x1 then 1 else 0))) := by
        simp only [roleSum4N, specMeta, spec4N, roleSumList]
        apply sumList_congr; intro x0 _
        apply sumList_congr; intro x1 _
        cases h0 : adj x0 x1 <;> cases h1 : adj u x0 <;> cases h2 : adj w x0 <;>
          cases h3 : adj u x1 <;> cases h4 : adj w x1 <;>
          simp only [evalTermList, evalFeature, rolesFn_0, rolesFn_1, maskS, List.foldl,
            h0, h1, h2, h3, h4, boolToInt] <;>
          decide
      rw [hcong, sum2_const_mul]; rfl
    have hE : orderedEdgeCost n adj (yCHom n adj u w) =
        (Int.ofNat n * Int.ofNat n) * edgeMeasure n adj (maskS adj u w) (maskS adj u w) := by
      unfold orderedEdgeCost yCHom edgeMeasure
      have hcong : ∀ i ∈ List.finRange n,
          sumList (List.finRange n) (fun j =>
            if adj i j then (Int.ofNat n * boolToInt (maskS adj u w i)) * (Int.ofNat n * boolToInt (maskS adj u w j)) else 0) =
          (Int.ofNat n * Int.ofNat n) * sumList (List.finRange n) (fun j =>
            if maskS adj u w i && maskS adj u w j && adj i j then 1 else 0) := by
        intro i _
        rw [← sumList_smul_left]
        apply sumList_congr; intro j _
        cases hsi : maskS adj u w i <;> cases hsj : maskS adj u w j <;> cases he : adj i j <;>
          simp only [boolToInt, Bool.and_true, Bool.and_false, ↓reduceIte,
            Bool.false_eq_true, Int.mul_zero, Int.mul_one, Int.zero_mul]
      rw [sumList_congr hcong, sumList_smul_left]
    rw [hN, hE, Int.mul_comm (Int.ofNat n * Int.ofNat n) (4 * _),
        Int.mul_assoc 4 _ _, Int.mul_comm _ (Int.ofNat n * Int.ofNat n)]
  · have hD : roleSum4D .C_hom n adj u w = 16 * (s * s) := by
      have hcong : roleSum4D .C_hom n adj u w =
          sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
            16 * (boolToInt (maskS adj u w x0) * boolToInt (maskS adj u w x1)))) := by
        simp only [roleSum4D, specMeta, spec4D, roleSumList]
        apply sumList_congr; intro x0 _
        apply sumList_congr; intro x1 _
        cases h0 : adj u x0 <;> cases h1 : adj w x0 <;> cases h2 : adj u x1 <;> cases h3 : adj w x1 <;>
          simp only [evalTermList, evalFeature, rolesFn_0, rolesFn_1, maskS, List.foldl,
            h0, h1, h2, h3, boolToInt] <;>
          decide
      rw [hcong, sum2_const_mul, sum2_factor]
      rfl
    rw [hD]
    have h16 : (2 * s) * (2 * s) = 4 * (s * s) := by
      rw [Int.mul_assoc 2 s (2 * s), Int.mul_comm s (2 * s), Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2 (s * s)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    rw [h16, ← Int.mul_assoc 4 (Int.ofNat n * Int.ofNat n) (4 * (s * s)),
        Int.mul_comm 4 (Int.ofNat n * Int.ofNat n), Int.mul_assoc (Int.ofNat n * Int.ofNat n) 4 (4 * (s * s)),
        ← Int.mul_assoc 4 4 (s * s)]
    have h44 : (4 : Int) * 4 = 16 := by decide
    rw [h44]

theorem roleGap_C_hom_nonneg {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (hn : 0 < n) (hs : Int.ofNat n ≤ 2 * cardMask (maskS adj u w))
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ roleGap .C_hom n adj u w := by
  obtain ⟨hN, hD⟩ := roleSum_C_hom_identity adj u w
  have hlt := hnolow _ _ (isScaledFractionalHalf_CHom adj u w hn hs)
  have hn_int : (0 : Int) < Int.ofNat n := by change (0 : Int) < (n : Int); omega
  have hnn_pos : 0 < Int.ofNat n * Int.ofNat n := Int.mul_pos hn_int hn_int
  have hmul : 0 < (Int.ofNat n * Int.ofNat n) * roleGap .C_hom n adj u w := by
    unfold roleGap
    rw [Int.mul_sub]
    have h1 : (Int.ofNat n * Int.ofNat n) * (5000 * roleSum4N .C_hom n adj u w) =
        5000 * ((Int.ofNat n * Int.ofNat n) * roleSum4N .C_hom n adj u w) := by
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat n * Int.ofNat n) 5000, Int.mul_assoc]
    have h2 : (Int.ofNat n * Int.ofNat n) * (253 * roleSum4D .C_hom n adj u w) =
        253 * ((Int.ofNat n * Int.ofNat n) * roleSum4D .C_hom n adj u w) := by
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat n * Int.ofNat n) 253, Int.mul_assoc]
    rw [h1, h2, hN, hD]
    rw [← Int.mul_assoc 5000 4 _, Int.mul_comm 5000 4, Int.mul_assoc 4 5000 _]
    rw [← Int.mul_assoc 253 4 _, Int.mul_comm 253 4, Int.mul_assoc 4 253 _, ← Int.mul_sub 4]
    have h4 : 0 < 4 * (5000 * orderedEdgeCost n adj (yCHom n adj u w) -
        253 * (Int.ofNat n * Int.ofNat n) * ((2 * cardMask (maskS adj u w)) * (2 * cardMask (maskS adj u w)))) := by
      omega
    rw [Int.mul_assoc 253] at h4
    exact h4
  have hle : (Int.ofNat n * Int.ofNat n) * 0 ≤ (Int.ofNat n * Int.ofNat n) * roleGap .C_hom n adj u w := by
    rw [Int.mul_zero]; omega
  exact int_cancel_pos_left hnn_pos hle

/-- Scaled fractional half for `N_pad`: `M = 2*r`, `y = 2*r` on `S`, `n - 2*s` on `R`. -/
def yNPad (n : Nat) (adj : Fin n → Fin n → Bool) (u w : Fin n) : Fin n → Int :=
  let s := cardMask (maskS adj u w)
  let r := Int.ofNat n - s
  fun v => 2 * r * boolToInt (maskS adj u w v) + (Int.ofNat n - 2 * s) * boolToInt (maskR adj u w v)

theorem isScaledFractionalHalf_NPad {n : Nat} (adj : Fin n → Fin n → Bool) (u w : Fin n)
    (hn : 0 < n) (hs : 2 * cardMask (maskS adj u w) < Int.ofNat n) :
    IsScaledFractionalHalf n (2 * (Int.ofNat n - cardMask (maskS adj u w))) (yNPad n adj u w) := by
  have hn_int : (0 : Int) < Int.ofNat n := by change (0 : Int) < (n : Int); omega
  have hs0 : 0 ≤ cardMask (maskS adj u w) := cardMask_nonneg _
  have hr : 0 < Int.ofNat n - cardMask (maskS adj u w) := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro v
    unfold yNPad
    have hs_val : maskS adj u w v = (adj u v || adj w v) := rfl
    have hr_val : maskR adj u w v = !(adj u v || adj w v) := rfl
    rw [hs_val, hr_val]
    cases h1 : adj u v <;> cases h2 : adj w v <;>
      (simp only [boolToInt, Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add];
       ((try exact ⟨by omega, by omega⟩); (try omega)))
  · unfold yNPad
    rw [sumList_add, sumList_smul_left, sumList_smul_left]
    change 2 * (2 * (Int.ofNat n - cardMask (maskS adj u w)) * cardMask (maskS adj u w) +
        (Int.ofNat n - 2 * cardMask (maskS adj u w)) * cardMask (maskR adj u w)) =
      Int.ofNat n * (2 * (Int.ofNat n - cardMask (maskS adj u w)))
    rw [cardMask_R]
    let s := cardMask (maskS adj u w)
    let r := Int.ofNat n - s
    change 2 * (2 * r * s + (Int.ofNat n - 2 * s) * r) = Int.ofNat n * (2 * r)
    have hcomm : 2 * r * s = 2 * s * r := by
      rw [Int.mul_assoc, Int.mul_comm r s, ← Int.mul_assoc]
    rw [hcomm, ← Int.add_mul]
    have hsum : 2 * s + (Int.ofNat n - 2 * s) = Int.ofNat n := by omega
    rw [hsum, ← Int.mul_assoc, Int.mul_comm 2 (Int.ofNat n), Int.mul_assoc]

private theorem npad_pt_N (e23 u0 w0 u1 w1 u2 w2 u3 w3 : Bool) :
    (if e23 = true then
      (if e23 = true then
          (if e23 = true then
              0 + 4 * (1 - boolToInt (u0 || w0)) * (1 - boolToInt (u1 || w1)) *
                boolToInt (u2 || w2) * boolToInt (u3 || w3)
            else 0) +
            4 * (1 - 2 * boolToInt (u0 || w0)) * (1 - boolToInt (u1 || w1)) *
              boolToInt (u2 || w2) * (1 - boolToInt (u3 || w3))
        else
          (if e23 = true then
              0 + 4 * (1 - boolToInt (u0 || w0)) * (1 - boolToInt (u1 || w1)) *
                boolToInt (u2 || w2) * boolToInt (u3 || w3)
            else 0)) +
        1 * (1 - 2 * boolToInt (u0 || w0)) * (1 - 2 * boolToInt (u1 || w1)) *
          (1 - boolToInt (u2 || w2)) * (1 - boolToInt (u3 || w3))
    else
      (if e23 = true then
          (if e23 = true then
              0 + 4 * (1 - boolToInt (u0 || w0)) * (1 - boolToInt (u1 || w1)) *
                boolToInt (u2 || w2) * boolToInt (u3 || w3)
            else 0) +
            4 * (1 - 2 * boolToInt (u0 || w0)) * (1 - boolToInt (u1 || w1)) *
              boolToInt (u2 || w2) * (1 - boolToInt (u3 || w3))
        else
          (if e23 = true then
              0 + 4 * (1 - boolToInt (u0 || w0)) * (1 - boolToInt (u1 || w1)) *
                boolToInt (u2 || w2) * boolToInt (u3 || w3)
            else 0))) =
      ((((4 * boolToInt (!(u0 || w0)) * boolToInt (!(u1 || w1))) *
          if ((u2 || w2) && (u3 || w3) && e23) = true then 1 else 0) +
        (4 * (1 - 2 * boolToInt (u0 || w0)) * boolToInt (!(u1 || w1))) *
          if ((u2 || w2) && !(u3 || w3) && e23) = true then 1 else 0) +
        (1 - 2 * boolToInt (u0 || w0)) * (1 - 2 * boolToInt (u1 || w1)) *
          if (!(u2 || w2) && !(u3 || w3) && e23) = true then 1 else 0) := by
  cases e23
  · cases u2 <;> cases w2 <;> cases u3 <;> cases w3 <;> simp [boolToInt]
  · cases (u0 || w0) <;> cases (u1 || w1) <;> cases (u2 || w2) <;> cases (u3 || w3) <;> decide

theorem roleSum_N_pad_identity {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (u w : Fin n) :
    roleSum4N .N_pad n adj u w = orderedEdgeCost n adj (yNPad n adj u w) ∧
    roleSum4D .N_pad n adj u w =
      (Int.ofNat n * Int.ofNat n) *
        ((2 * (Int.ofNat n - cardMask (maskS adj u w))) * (2 * (Int.ofNat n - cardMask (maskS adj u w)))) := by
  let s := cardMask (maskS adj u w)
  let r := Int.ofNat n - s
  constructor
  · have hsplit : roleSum4N .N_pad n adj u w =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (4 * boolToInt (maskR adj u w x0)) * boolToInt (maskR adj u w x1) *
              (if maskS adj u w x2 && maskS adj u w x3 && adj x2 x3 then 1 else 0))))) +
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (4 * (1 - 2 * boolToInt (adj u x0 || adj w x0))) * boolToInt (maskR adj u w x1) *
              (if maskS adj u w x2 && maskR adj u w x3 && adj x2 x3 then 1 else 0))))) +
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun x2 => sumList (List.finRange n) (fun x3 =>
            (1 - 2 * boolToInt (adj u x0 || adj w x0)) * (1 - 2 * boolToInt (adj u x1 || adj w x1)) *
              (if maskR adj u w x2 && maskR adj u w x3 && adj x2 x3 then 1 else 0))))) := by
      simp only [roleSum4N, specMeta, spec4N, roleSumList, evalTermList, evalFeature,
        rolesFn_0, rolesFn_1, rolesFn_2, rolesFn_3, maskS, maskR, List.foldl]
      simp only [← sumList_add]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      exact npad_pt_N (adj x2 x3) (adj u x0) (adj w x0) (adj u x1) (adj w x1)
        (adj u x2) (adj w x2) (adj u x3) (adj w x3)
    rw [hsplit, sum4_factor, sum4_factor, sum4_factor]
    rw [sumList_smul_left, sumList_smul_left, sumList_hs]
    change (4 * cardMask (maskR adj u w) * cardMask (maskR adj u w)) *
          edgeMeasure n adj (maskS adj u w) (maskS adj u w) +
        (4 * (Int.ofNat n - 2 * s) * cardMask (maskR adj u w)) *
          edgeMeasure n adj (maskS adj u w) (maskR adj u w) +
        ((Int.ofNat n - 2 * s) * (Int.ofNat n - 2 * s)) *
          edgeMeasure n adj (maskR adj u w) (maskR adj u w) =
      orderedEdgeCost n adj (yNPad n adj u w)
    rw [cardMask_R]
    unfold yNPad
    rw [orderedEdgeCost_two_piece h_symm (maskS adj u w) (maskR adj u w) (2 * r) (Int.ofNat n - 2 * s)]
    have h1 : 4 * r * r = (2 * r) * (2 * r) := by
      rw [Int.mul_assoc 2 r (2 * r), Int.mul_comm r (2 * r), Int.mul_assoc 2 r r, ← Int.mul_assoc 2 2 (r * r)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22, ← Int.mul_assoc]
    have h2 : 4 * (Int.ofNat n - 2 * s) * r = 2 * (2 * r) * (Int.ofNat n - 2 * s) := by
      rw [← Int.mul_assoc 2 2 r]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22, Int.mul_assoc 4 r _, Int.mul_comm r _, ← Int.mul_assoc]
    rw [h1, h2]
  · have hcong : roleSumList (List.finRange n) 4 (fun rs =>
          evalTermList adj u w (rolesFn u rs) (spec4D .N_pad)) =
        sumList (List.finRange n) (fun x0 => sumList (List.finRange n) (fun x1 =>
          sumList (List.finRange n) (fun _ => sumList (List.finRange n) (fun _ =>
            4 * (boolToInt (maskR adj u w x0) * boolToInt (maskR adj u w x1)))))) := by
      simp only [roleSumList]
      apply sumList_congr; intro x0 _
      apply sumList_congr; intro x1 _
      apply sumList_congr; intro x2 _
      apply sumList_congr; intro x3 _
      cases h0 : adj u x0 <;> cases h1 : adj w x0 <;> cases h2 : adj u x1 <;> cases h3 : adj w x1 <;>
        simp only [evalTermList, spec4D, evalFeature, rolesFn_0, rolesFn_1, maskR, List.foldl, h0, h1, h2, h3, boolToInt] <;>
        decide
    rw [show roleSum4D .N_pad n adj u w = roleSumList (List.finRange n) 4 (fun rs =>
        evalTermList adj u w (rolesFn u rs) (spec4D .N_pad)) from rfl]
    rw [hcong, sum4_den_factor, List.length_finRange]
    change 4 * (Int.ofNat n * Int.ofNat n) * (cardMask (maskR adj u w) * cardMask (maskR adj u w)) =
      (Int.ofNat n * Int.ofNat n) * ((2 * r) * (2 * r))
    rw [cardMask_R]
    have h2 : (2 * r) * (2 * r) = 4 * (r * r) := by
      rw [Int.mul_assoc 2 r (2 * r), Int.mul_comm r (2 * r), Int.mul_assoc 2 r r, ← Int.mul_assoc 2 2 (r * r)]
      have h22 : (2 : Int) * 2 = 4 := by decide
      rw [h22]
    rw [h2, Int.mul_comm 4 (Int.ofNat n * Int.ofNat n), Int.mul_assoc]

theorem roleGap_N_pad_nonneg {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (u w : Fin n)
    (hn : 0 < n) (hs : 2 * cardMask (maskS adj u w) < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000) :
    0 ≤ roleGap .N_pad n adj u w := by
  obtain ⟨hN, hD⟩ := roleSum_N_pad_identity adj h_symm u w
  have hlt := hnolow _ _ (isScaledFractionalHalf_NPad adj u w hn hs)
  unfold roleGap; rw [hN, hD, ← Int.mul_assoc 253]; omega

/-- Master `W2–W4` dispatcher: every valid half/regularity/square spec has `0 ≤ roleGap`. -/
theorem roleGap_nonneg_of_valid {n : Nat} (adj : Fin n → Fin n → Bool)
    (h_symm : IsSymm n adj) (h_tf : IsTriFree n adj)
    (hn : 0 < n)
    (hsub : ∀ v : Fin n, 2 * deg n adj v < Int.ofNat n)
    (hnolow : NoLowScaledFractionalHalf n adj 253 5000)
    (name : HalfName) (u w : Fin n)
    (hadj_ok : (name = .E_mu1 ∨ name = .E_mu2) → adj u w = true)
    (hbranch_ok : match (specMeta name).2.2 with
      | none => True
      | some true => Int.ofNat n ≤ 2 * cardMask (maskS adj u w)
      | some false => 2 * cardMask (maskS adj u w) < Int.ofNat n) :
    0 ≤ roleGap name n adj u w := by
  cases name with
  | V_deg => exact roleGap_V_deg_nonneg adj u w (hsub u)
  | V_pad => exact roleGap_V_pad_nonneg adj h_symm h_tf u w hn (hsub u) hnolow
  | E_mu1 => exact (roleGap_E_mu_nonneg adj h_symm h_tf (hadj_ok (Or.inl rfl)) (hsub u) (hsub w) hnolow).1
  | E_mu2 => exact (roleGap_E_mu_nonneg adj h_symm h_tf (hadj_ok (Or.inr rfl)) (hsub u) (hsub w) hnolow).2
  | C_reg => exact roleGap_C_reg_nonneg adj u w hbranch_ok
  | N_reg => exact roleGap_N_reg_nonneg adj u w (Int.le_of_lt hbranch_ok)
  | C_shr_u => exact roleGap_C_shr_u_nonneg adj h_symm h_tf u w (hsub u) hbranch_ok hnolow
  | C_shr_w => exact roleGap_C_shr_w_nonneg adj h_symm h_tf u w (hsub w) hbranch_ok hnolow
  | C_shr_sym => exact roleGap_C_shr_sym_nonneg adj h_symm h_tf u w (hsub u) (hsub w) hbranch_ok hnolow
  | C_hom => exact roleGap_C_hom_nonneg adj u w hn hbranch_ok hnolow
  | N_pad => exact roleGap_N_pad_nonneg adj h_symm u w hn hbranch_ok hnolow
  | C_sq => exact (roleGap_sq_nonneg adj u w).1
  | N_sq => exact (roleGap_sq_nonneg adj u w).2

end Erdos128

end
