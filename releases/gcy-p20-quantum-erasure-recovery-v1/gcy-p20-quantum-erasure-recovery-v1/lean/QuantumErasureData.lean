import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace QuantumErasure

abbrev Logical := Fin 2
abbrev Physical := Fin 16
abbrev Survivor := Fin 8
abbrev Mat (m n : Nat) := Fin m → Fin n → Int

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  (List.ofFn f).foldl Int.add 0

def transpose {m n : Nat} (A : Mat m n) : Mat n m := fun j i => A i j

def mul {m n p : Nat} (A : Mat m n) (B : Mat n p) : Mat m p :=
  fun i j => sumFin (fun k => A i k * B k j)

def eye (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0

def W : Mat 16 2 := fun r l =>
  if (l.val = 0 ∧ (r.val = 0 ∨ r.val = 15)) ∨
     (l.val = 1 ∧ (r.val = 3 ∨ r.val = 12)) then 1 else 0

def wrongW : Mat 16 2 := fun r l =>
  if (l.val = 0 ∧ (r.val = 0 ∨ r.val = 15)) ∨
     (l.val = 1 ∧ (r.val = 5 ∨ r.val = 12)) then 1 else 0

def codeSpace : (Physical → Int) → Prop :=
  fun v => ∃ a b : Int, ∀ r, v r = a * W r 0 + b * W r 1

def bit (j : Fin 4) (r : Physical) : Nat :=
  (r.val / (2 ^ (3 - j.val))) % 2

def inserted (j : Fin 4) (b : Logical) (r : Survivor) : Physical :=
  if j.val = 0 then ⟨8 * b.val + r.val, by omega⟩
  else if j.val = 1 then ⟨8 * (r.val / 4) + 4 * b.val + r.val % 4, by omega⟩
  else if j.val = 2 then ⟨4 * (r.val / 2) + 2 * b.val + r.val % 2, by omega⟩
  else ⟨2 * r.val + b.val, by omega⟩

def erasureKraus (j : Fin 4) (b : Logical) : Mat 8 16 :=
  fun r c => if c = inserted j b r then 1 else 0

def erase (j : Fin 4) (A : Mat 16 16) : Mat 8 8 :=
  fun r s => sumFin (fun b : Logical => A (inserted j b r) (inserted j b s))

def localUnit (j : Fin 4) (a b : Logical) : Mat 16 16 :=
  fun r s =>
    if bit j r = a.val ∧ bit j s = b.val ∧
       (∀ k : Fin 4, k ≠ j → bit k r = bit k s) then 1 else 0

def pairUnit (j k : Fin 4) (a1 a2 b1 b2 : Logical) : Mat 16 16 :=
  fun r s =>
    if bit j r = a1.val ∧ bit k r = a2.val ∧
       bit j s = b1.val ∧ bit k s = b2.val ∧
       (∀ m : Fin 4, m ≠ j → m ≠ k → bit m r = bit m s) then 1 else 0

def logicalUnit (a b : Logical) : Mat 2 2 :=
  fun i k => if i = a ∧ k = b then 1 else 0

def encodedScaled (A : Mat 2 2) : Mat 16 16 :=
  mul (mul W A) (transpose W)

def pairProjector02 : Mat 16 16 :=
  fun r s => if r = s ∧ bit 0 r = 0 ∧ bit 2 r = 0 then 1 else 0

end QuantumErasure
