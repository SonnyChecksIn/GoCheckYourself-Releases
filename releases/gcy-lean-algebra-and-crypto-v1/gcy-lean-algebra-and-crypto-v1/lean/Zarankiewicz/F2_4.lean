import Std

/- Author: Sonny.
   A finite certificate with explicit matrix semantics.
   Row i and column j are zero based. Bit j of rowMasks[i] is entry (i,j).
   Only the first columnCount bits are columns; mask bounds certify there
   are no extra set bits. Row and column vertex sets are disjoint copies. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace F2_4

def rowMasks : List Nat := [21845, 26214, 13107, 30840, 11565, 7710, 19275, 32640, 10965, 6630, 19635, 2040, 21165, 24990, 13515]
def columnCount : Nat := 15

abbrev Row := Fin rowMasks.length
abbrev Column := Fin columnCount

def entry (r : Row) (c : Column) : Bool :=
  (rowMasks.get r).testBit c.val

def rowNeighbors (r : Row) : List Column :=
  (List.finRange columnCount).filter (entry r)

def edgeCount : Nat :=
  ((List.finRange rowMasks.length).map (fun r => (rowNeighbors r).length)).sum

def commonNeighbors (a b c : Row) : List Column :=
  (List.finRange columnCount).filter
    (fun x => entry a x && entry b x && entry c x)

/-- Every ordered triple of pairwise distinct rows has at most two common
    columns. The list enumerating columns contains each column once. -/
def TripleBound : Prop :=
  ∀ a b c : Row, a ≠ b → a ≠ c → b ≠ c →
    (commonNeighbors a b c).length ≤ 2

/-- A forbidden submatrix uses three distinct rows, three distinct columns,
    and all nine row-column entries equal to true. -/
def HasAllOnes3x3 : Prop :=
  ∃ a b c : Row, ∃ x y z : Column,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    entry a x = true ∧ entry a y = true ∧ entry a z = true ∧
    entry b x = true ∧ entry b y = true ∧ entry b z = true ∧
    entry c x = true ∧ entry c y = true ∧ entry c z = true

def NoAllOnes3x3 : Prop := ¬ HasAllOnes3x3

theorem commonNeighbors_nodup (a b c : Row) :
    (commonNeighbors a b c).Nodup := by
  exact (List.nodup_finRange columnCount).filter _

/-- The counting property rules out every all-ones 3-by-3 submatrix. -/
theorem tripleBound_implies_noAllOnes (bound : TripleBound) : NoAllOnes3x3 := by
  intro witness
  obtain ⟨a, b, c, x, y, z, hab, hac, hbc, hxy, hxz, hyz,
    hax, hay, haz, hbx, hby, hbz, hcx, hcy, hcz⟩ := witness
  have hx : x ∈ commonNeighbors a b c := by
    simp [commonNeighbors, hax, hbx, hcx]
  have hy : y ∈ commonNeighbors a b c := by
    simp [commonNeighbors, hay, hby, hcy]
  have hz : z ∈ commonNeighbors a b c := by
    simp [commonNeighbors, haz, hbz, hcz]
  have distinct : [x, y, z].Nodup := by simp [hxy, hxz, hyz]
  have contained : [x, y, z] ⊆ commonNeighbors a b c := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have lower : 3 ≤ (commonNeighbors a b c).length :=
    distinct.length_le_of_subset contained
  have upper := bound a b c hab hac hbc
  omega

theorem shape : rowMasks.length = 15 ∧ columnCount = 15 ∧
    (∀ r : Row, rowMasks.get r < 2 ^ columnCount) := by decide

theorem exact_edge_count : edgeCount = 120 := by decide

theorem all_distinct_row_triples : TripleBound := by
  unfold TripleBound
  decide

theorem no_all_ones_3_by_3 : NoAllOnes3x3 :=
  tripleBound_implies_noAllOnes all_distinct_row_triples

/-- Parity of the d low bits. A natural in 1..2^d-1 represents a nonzero
    vector with coordinate t equal to bit t. -/
def parity (d n : Nat) : Bool :=
  ((List.range d).countP (fun t => n.testBit t)) % 2 == 1

/-- Row and column indices i represent the nonzero vector numbered i+1.
    The intersection of binary digits computes coordinatewise products.
    Odd parity is precisely dot product one over F2. -/
theorem parity_construction :
    ∀ r : Row, ∀ c : Column,
      entry r c = parity 4 ((r.val + 1) &&& (c.val + 1)) := by decide

/-- Exported finite witness certificate, including the forbidden-submatrix
    statement derived above. -/
theorem certificate :
    (rowMasks.length = 15 ∧ columnCount = 15 ∧
      (∀ r : Row, rowMasks.get r < 2 ^ columnCount)) ∧
    edgeCount = 120 ∧ TripleBound ∧ NoAllOnes3x3 :=
  ⟨shape, exact_edge_count, all_distinct_row_triples, no_all_ones_3_by_3⟩

#print axioms shape
#print axioms exact_edge_count
#print axioms all_distinct_row_triples
#print axioms no_all_ones_3_by_3
#print axioms certificate
#print axioms parity_construction

end F2_4
