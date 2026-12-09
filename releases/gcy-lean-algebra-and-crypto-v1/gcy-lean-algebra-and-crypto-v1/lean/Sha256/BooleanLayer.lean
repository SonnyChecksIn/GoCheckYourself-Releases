/- Author: Sonny. Prepared source, not compiled in this run.
   The combinatorial statements are generic. The actual SHA instantiation has
   four explicit input/output premises; the FIPS computation is external.
   No source-to-string compiler or polynomial-time model is formalized here. -/
import Init

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace GCY.ShaReference

def nand (a b : Bool) : Bool := !(a && b)

theorem nand_diag (a : Bool) : nand a a = !a := by
  cases a <;> rfl

theorem double_not (a : Bool) : Bool.not (Bool.not a) = a := by
  cases a <;> rfl

theorem nand_and (a b : Bool) :
    nand (nand a b) (nand a b) = (a && b) := by
  cases a <;> cases b <;> rfl

theorem nand_or (a b : Bool) :
    nand (nand a a) (nand b b) = (a || b) := by
  cases a <;> cases b <;> rfl

theorem variable_pair (x u : Bool) :
    (x = nand u u ∧ u = nand x x) ↔ u = !x := by
  cases x <;> cases u <;> decide

theorem closing_forces_true (t y : Bool)
    (h : t = nand t (nand y y)) : y = true := by
  cases t <;> cases y <;> simp_all [nand]

theorem closing_true : true = nand true (nand true true) := rfl

structure Network (I : Type) where
  left : I → I
  right : I → I

def Solution {I : Type} (N : Network I) (b : I → Bool) : Prop :=
  ∀ i, b i = nand (b (N.left i)) (b (N.right i))

def NoSelf {I : Type} (N : Network I) : Prop :=
  ∀ i, N.left i ≠ i ∧ N.right i ≠ i

/- Canonical three-copy variant of the selective helper construction.
   All original inputs are redirected through double inversion. With finite
   I this has exactly three times as many nodes. It does not require equality
   tests on I and still permits the two input ports to name the same node. -/
inductive Role where
  | base
  | neg
  | copy
  deriving DecidableEq

def triple {I : Type} (N : Network I) : Network (I × Role) where
  left := fun
    | (i, Role.base) => (N.left i, Role.copy)
    | (i, Role.neg) => (i, Role.base)
    | (i, Role.copy) => (i, Role.neg)
  right := fun
    | (i, Role.base) => (N.right i, Role.copy)
    | (i, Role.neg) => (i, Role.base)
    | (i, Role.copy) => (i, Role.neg)

def extend {I : Type} (b : I → Bool) : (I × Role) → Bool
  | (i, Role.base) => b i
  | (i, Role.neg) => !(b i)
  | (i, Role.copy) => b i

def project {I : Type} (w : (I × Role) → Bool) : I → Bool :=
  fun i => w (i, Role.base)

theorem triple_no_self {I : Type} (N : Network I) : NoSelf (triple N) := by
  intro p
  rcases p with ⟨i, r⟩
  cases r <;> simp [triple]

theorem extend_solution {I : Type} (N : Network I) (b : I → Bool)
    (hb : Solution N b) : Solution (triple N) (extend b) := by
  intro p
  rcases p with ⟨i, r⟩
  cases r with
  | base =>
      change b i = nand (b (N.left i)) (b (N.right i))
      exact hb i
  | neg =>
      change Bool.not (b i) = nand (b i) (b i)
      exact (nand_diag (b i)).symm
  | copy =>
      change b i = nand (!(b i)) (!(b i))
      rw [nand_diag, double_not]

theorem helper_neg {I : Type} (N : Network I) (w : (I × Role) → Bool)
    (hw : Solution (triple N) w) (i : I) :
    w (i, Role.neg) = !(w (i, Role.base)) := by
  have hi := hw (i, Role.neg)
  change w (i, Role.neg) = nand (w (i, Role.base)) (w (i, Role.base)) at hi
  exact hi.trans (nand_diag (w (i, Role.base)))

theorem helper_copy {I : Type} (N : Network I) (w : (I × Role) → Bool)
    (hw : Solution (triple N) w) (i : I) :
    w (i, Role.copy) = w (i, Role.base) := by
  calc
    w (i, Role.copy) = nand (w (i, Role.neg)) (w (i, Role.neg)) := hw (i, Role.copy)
    _ = !(w (i, Role.neg)) := nand_diag (w (i, Role.neg))
    _ = !(!(w (i, Role.base))) := congrArg Bool.not (helper_neg N w hw i)
    _ = w (i, Role.base) := double_not (w (i, Role.base))

theorem project_solution {I : Type} (N : Network I) (w : (I × Role) → Bool)
    (hw : Solution (triple N) w) : Solution N (project w) := by
  intro i
  have hi := hw (i, Role.base)
  change w (i, Role.base) = nand (w (N.left i, Role.copy)) (w (N.right i, Role.copy)) at hi
  rw [helper_copy N w hw (N.left i), helper_copy N w hw (N.right i)] at hi
  exact hi

theorem project_extend {I : Type} (b : I → Bool) : project (extend b) = b := rfl

theorem extend_project {I : Type} (N : Network I) (w : (I × Role) → Bool)
    (hw : Solution (triple N) w) : extend (project w) = w := by
  funext p
  rcases p with ⟨i, r⟩
  cases r with
  | base => rfl
  | neg => exact (helper_neg N w hw i).symm
  | copy => exact (helper_copy N w hw i).symm

theorem triple_exists_iff {I : Type} (N : Network I) :
    (∃ w, Solution (triple N) w) ↔ ∃ b, Solution N b := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨project w, project_solution N w hw⟩
  · rintro ⟨b, hb⟩
    exact ⟨extend b, extend_solution N b hb⟩

/- The generic lifting layer requires only a fixed two-input gadget and its
   Boolean output law. It does not need hash injectivity or hash security. -/
def HashSolution {I D : Type} (N : Network I)
    (q : Bool → Bool → D) (beta : D → Bool) (d : I → D) : Prop :=
  ∀ i, d i = q (beta (d (N.left i))) (beta (d (N.right i)))

def decode {I D : Type} (beta : D → Bool) (d : I → D) : I → Bool :=
  fun i => beta (d i)

def lift {I D : Type} (N : Network I) (q : Bool → Bool → D)
    (b : I → Bool) : I → D :=
  fun i => q (b (N.left i)) (b (N.right i))

theorem decode_solution {I D : Type} (N : Network I)
    (q : Bool → Bool → D) (beta : D → Bool)
    (law : ∀ a b, beta (q a b) = nand a b)
    (d : I → D) (hd : HashSolution N q beta d) :
    Solution N (decode beta d) := by
  intro i
  exact (congrArg beta (hd i)).trans (law (beta (d (N.left i))) (beta (d (N.right i))))

theorem decode_lift_at {I D : Type} (N : Network I)
    (q : Bool → Bool → D) (beta : D → Bool)
    (law : ∀ a b, beta (q a b) = nand a b)
    (b : I → Bool) (hb : Solution N b) (i : I) :
    beta (lift N q b i) = b i :=
  (law (b (N.left i)) (b (N.right i))).trans (hb i).symm

theorem lift_solution {I D : Type} (N : Network I)
    (q : Bool → Bool → D) (beta : D → Bool)
    (law : ∀ a b, beta (q a b) = nand a b)
    (b : I → Bool) (hb : Solution N b) :
    HashSolution N q beta (lift N q b) := by
  intro i
  change q (b (N.left i)) (b (N.right i)) =
    q (beta (lift N q b (N.left i))) (beta (lift N q b (N.right i)))
  rw [decode_lift_at N q beta law b hb (N.left i),
      decode_lift_at N q beta law b hb (N.right i)]

theorem decode_lift {I D : Type} (N : Network I)
    (q : Bool → Bool → D) (beta : D → Bool)
    (law : ∀ a b, beta (q a b) = nand a b)
    (b : I → Bool) (hb : Solution N b) : decode beta (lift N q b) = b := by
  funext i
  exact decode_lift_at N q beta law b hb i

theorem lift_decode {I D : Type} (N : Network I)
    (q : Bool → Bool → D) (beta : D → Bool)
    (d : I → D) (hd : HashSolution N q beta d) : lift N q (decode beta d) = d := by
  funext i
  exact (hd i).symm

theorem hash_exists_iff {I D : Type} (N : Network I)
    (q : Bool → Bool → D) (beta : D → Bool)
    (law : ∀ a b, beta (q a b) = nand a b) :
    (∃ d, HashSolution N q beta d) ↔ ∃ b, Solution N b := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨decode beta d, decode_solution N q beta law d hd⟩
  · rintro ⟨b, hb⟩
    exact ⟨lift N q b, lift_solution N q beta law b hb⟩

/- Concrete table values. Fin (2^256) is a 256-bit unsigned value in the
   big-endian digest convention. This table is not a SHA implementation. -/
abbrev Digest256 := Fin (2 ^ 256)
abbrev Byte := Fin 256

def asciiDigit : Bool → Byte
  | false => ⟨48, by decide⟩
  | true => ⟨49, by decide⟩

def asciiPair (a b : Bool) : List Byte := [asciiDigit a, asciiDigit b]

def observedQ : Bool → Bool → Digest256
  | false, false => ⟨0xf1534392279bddbf9d43dde8701cb5be14b82f76ec6607bf8d6ad557f60f304e, by decide⟩
  | false, true => ⟨0x938db8c9f82c8cb58d3f3ef4fd250036a48d26a712753d2fde5abd03a85cabf4, by decide⟩
  | true, false => ⟨0x4a44dc15364204a80fe80e9039455cc1608281820fe2b24f1e5233ade6af1dd5, by decide⟩
  | true, true => ⟨0x4fc82b26aecb47d2868c4efbe3581732a3e7cbcc6c2efb32062c08170a05eeb8, by decide⟩

def bit2 (d : Digest256) : Bool := (d.val / 4) % 2 == 1

theorem observed_table_law (a b : Bool) : bit2 (observedQ a b) = nand a b := by
  cases a <;> cases b <;> decide

/- Explicit external interface. H may denote FIPS SHA-256, but its evaluation
   on these four messages is a premise, never a hidden global assumption. -/
structure ShaRows (H : List Byte → Digest256) : Prop where
  ff : H (asciiPair false false) = observedQ false false
  ft : H (asciiPair false true) = observedQ false true
  tf : H (asciiPair true false) = observedQ true false
  tt : H (asciiPair true true) = observedQ true true

theorem sha_rows_all (H : List Byte → Digest256) (rows : ShaRows H)
    (a b : Bool) : H (asciiPair a b) = observedQ a b := by
  cases a <;> cases b
  · exact rows.ff
  · exact rows.ft
  · exact rows.tf
  · exact rows.tt

theorem actual_sha_law (H : List Byte → Digest256) (rows : ShaRows H)
    (a b : Bool) : bit2 (H (asciiPair a b)) = nand a b :=
  (congrArg bit2 (sha_rows_all H rows a b)).trans (observed_table_law a b)

theorem actual_sha_no_self_equivalence {I : Type} (N : Network I)
    (H : List Byte → Digest256) (rows : ShaRows H) :
    NoSelf (triple N) ∧
    ((∃ d, HashSolution (triple N) (fun a b => H (asciiPair a b)) bit2 d) ↔
      ∃ b, Solution N b) := by
  constructor
  · exact triple_no_self N
  · exact (hash_exists_iff (triple N) (fun a b => H (asciiPair a b)) bit2
      (actual_sha_law H rows)).trans (triple_exists_iff N)

#print axioms nand_diag
#print axioms double_not
#print axioms nand_and
#print axioms nand_or
#print axioms variable_pair
#print axioms closing_forces_true
#print axioms closing_true
#print axioms triple_no_self
#print axioms extend_solution
#print axioms helper_neg
#print axioms helper_copy
#print axioms project_solution
#print axioms project_extend
#print axioms extend_project
#print axioms triple_exists_iff
#print axioms decode_solution
#print axioms decode_lift_at
#print axioms lift_solution
#print axioms decode_lift
#print axioms lift_decode
#print axioms hash_exists_iff
#print axioms observed_table_law
#print axioms sha_rows_all
#print axioms actual_sha_law
#print axioms actual_sha_no_self_equivalence
#print actual_sha_no_self_equivalence

end GCY.ShaReference
