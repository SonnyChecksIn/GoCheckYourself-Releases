/-!
# A pigeon-byte trie for the support of `ℓ₀` on PHP_8

Sonny, 23 October 2026. Private. lean-php8-instance-001.

Old variables of PHP_8: `x_{p,h}` is bit `8 p + h` (pigeon `p = 0..8`, hole `h = 0..7`), so a monomial code
splits into nine bytes, one per pigeon.  The support of the lane's base design `ℓ₀` is collision-free (at most one
hole per pigeon, at most one pigeon per hole), so each byte is `0` or a power of two.  The trie branches on the
bytes of pigeons `0..5` (nine children: byte `0, 1, 2, 4, …, 128`; any other byte is absent), and a leaf is a
bitmask over the three remaining pigeons, indexed by `100 d₆ + 10 d₇ + d₈` with digit `d = 0` (no hole) or
`h + 1`; a byte with two or more holes gets digit `9`, whose index bits are never set.

Nothing here is trusted: `PTrie.lookup` only DEFINES the oracle `pred` of `checkPseudoP`; the kernel evaluates it,
and `checkPseudoP_sound` is a theorem about whatever functional the oracle defines.  That the oracle is the lane's
`ℓ₀` is a data-generation statement (tools/gen_php8.py, round-trip checked in Python).
-/

namespace ENS.Php8

inductive PTrie where
  | leaf (m : Nat)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 c8 : PTrie)

namespace PTrie

/-- The child for one pigeon byte; bytes with two or more holes (and bytes of a leaf) are absent. -/
def child : PTrie → Nat → PTrie
  | leaf _, _ => leaf 0
  | node c0 c1 c2 c3 c4 c5 c6 c7 c8, b =>
    cond (Nat.beq (b &&& (b - 1)) 0)
      (cond (Nat.beq b 0) c0 (cond (Nat.beq b 1) c1 (cond (Nat.beq b 2) c2 (cond (Nat.beq b 4) c3
        (cond (Nat.beq b 8) c4 (cond (Nat.beq b 16) c5 (cond (Nat.beq b 32) c6 (cond (Nat.beq b 64) c7
          (cond (Nat.beq b 128) c8 (leaf 0))))))))))
      (leaf 0)

/-- Digit of a pigeon byte: `0` empty, `h + 1` for the single hole `h`, `9` for two or more holes. -/
def digit (b : Nat) : Nat :=
  cond (Nat.beq (b &&& (b - 1)) 0)
    (cond (Nat.beq b 0) 0 (cond (Nat.beq b 1) 1 (cond (Nat.beq b 2) 2 (cond (Nat.beq b 4) 3
      (cond (Nat.beq b 8) 4 (cond (Nat.beq b 16) 5 (cond (Nat.beq b 32) 6 (cond (Nat.beq b 64) 7
        (cond (Nat.beq b 128) 8 9)))))))))
    9

def leafMask : PTrie → Nat
  | leaf m => m
  | node .. => 0

/-- Membership of the old monomial code `c` in the support. -/
def lookup (t : PTrie) (c : Nat) : Bool :=
  let t1 := t.child (c &&& 255)
  let t2 := t1.child ((c >>> 8) &&& 255)
  let t3 := t2.child ((c >>> 16) &&& 255)
  let t4 := t3.child ((c >>> 24) &&& 255)
  let t5 := t4.child ((c >>> 32) &&& 255)
  let t6 := t5.child ((c >>> 40) &&& 255)
  (leafMask t6).testBit (100 * digit ((c >>> 48) &&& 255) + 10 * digit ((c >>> 56) &&& 255) +
    digit ((c >>> 64) &&& 255))

end PTrie

end ENS.Php8
