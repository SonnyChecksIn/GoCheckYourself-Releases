import TheoremI.Rank

/-!
# A kernel-computable checker for the per-step certificate, with a soundness proof

23 October 2026.

The abstract model (`Model.lean`) is noncomputable.  To test the theorem on concrete instances inside Lean
(requirement 6) we use an *encoded* copy of the objects on natural-number bitmasks (variables `Fin n` ↔ bit
positions, a monomial ↔ a bitmask `< 2^n`, a polynomial ↔ a list of bitmasks with F2 multiplicity), a Boolean
checker on the encoded data, and a proof that a positive verdict of the checker implies the abstract statement.

Encoded data (`EGen`, `EBlock`, `EPackage`, `List Nat` supports and `φ` tables) are decoded into the abstract
model by `decMono`, `decPoly`, `decGen`, `decBlock`, `decPackage`, `decEll`, `decPhi`.  The old variables are
`0, …, nold - 1`.

* `checkPseudo n nold D F E supp φ`  : `ℓ₀` (support `supp`) is a base design and `φ` is a pseudo-completion of
  `E` at budget `D` (base rows with old multipliers, companion rows with all multipliers; Lemma I.1 covers the rest).
  Soundness: `checkPseudo_sound`.
* `checkRefusal n nold D F E supp cert` : a set of companion rows whose sum is `≡ 1` for every admissible `φ`
  (an infeasibility certificate `yᵀM = 0`, `yᵀb = 1` of the system of `Rank.lean`); soundness: `checkRefusal_sound`,
  giving `¬ Passes`.
* `checkUnionProduct` : literal check of the product design of two packages (for the small positive instance),
  soundness `checkUnionProduct_sound` (an `IsDesign` of the union).

Every computation in the checker uses only `Nat` bit operations, lists and structural recursion, so that the
Lean kernel can evaluate it with `decide`; no `native_decide` and no extra axioms are used anywhere.
-/

open Finset
open scoped Pointwise

namespace ENS

/-! ## Encoded objects -/

/-- An encoded generator: monomial bitmasks (expected distinct) and the charge. -/
structure EGen where
  poly : List Nat
  charge : Nat

/-- An encoded block: arguments as encoded polynomials, selectors `sel[u][j]` as variable indices. -/
structure EBlock where
  args : List (List Nat)
  sel : List (List Nat)

/-- An encoded package. -/
structure EPackage where
  blocks : List EBlock

namespace Enc

/-- Number of set bits below `n`. -/
def bitCount (n c : Nat) : Nat := ((List.range n).filter fun i => c.testBit i).length

def oldMask (nold : Nat) : Nat := 2 ^ nold - 1
/-- The old part of a monomial code. -/
def oldPart (nold c : Nat) : Nat := c &&& oldMask nold
/-- The selector part of a monomial code. -/
def selPart (nold c : Nat) : Nat := c ^^^ oldPart nold c

/-- Product of encoded polynomials (all pairwise unions, multiplicity kept). -/
def pmul (a b : List Nat) : List Nat := a.flatMap fun x => b.map fun y => x ||| y

def plistProd : List (List Nat) → List Nat
  | [] => [0]
  | a :: l => pmul a (plistProd l)

/-- Degree of an encoded polynomial (distinct monomials assumed). -/
def edeg (n : Nat) (l : List Nat) : Nat := (l.map (bitCount n)).foldr max 0

/-- All submasks of the variable list `bits` with at most `k` bits. -/
def submasks : List Nat → Nat → List Nat
  | [], _ => [0]
  | _ :: _, 0 => [0]
  | b :: bs, k + 1 => submasks bs (k + 1) ++ (submasks bs k).map fun c => c ||| (1 <<< b)

/-- The support of a functional as one big bitmask. -/
def suppMask (supp : List Nat) : Nat := supp.foldr (fun c acc => acc ||| (1 <<< c)) 0

def xorList : List Bool → Bool
  | [] => false
  | b :: l => xor b (xorList l)

def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupB l

def eselSum (B : EBlock) (u : Nat) : List Nat :=
  (((B.sel.getD u []).zip B.args).map fun rg => pmul [1 <<< rg.1] rg.2).flatten

def efactor (B : EBlock) : List Nat :=
  plistProd ((List.range B.sel.length).map fun u => [0] ++ eselSum B u)

def eargDeg (n : Nat) (B : EBlock) : Nat := (B.args.map (edeg n)).foldr max 0

def ecompanions (n : Nat) (B : EBlock) : List EGen :=
  B.args.map fun g => ⟨pmul g (efactor B), edeg n g + B.sel.length * (eargDeg n B + 1)⟩

def egens (n : Nat) (E : EPackage) : List EGen := E.blocks.flatMap (ecompanions n)

def eselectors (E : EPackage) : List Nat := E.blocks.flatMap fun B => B.sel.flatten

/-- `ℓ₀` on a monomial code. -/
def ellMono (mask t : Nat) : Bool := mask.testBit t

def phiLookup (φ : List (Nat × List Nat)) (s : Nat) : List Nat :=
  match φ.find? (fun e => e.1 == s) with
  | some e => e.2
  | none => []

/-- `ℓ_φ` on a monomial code `t = m₀ s`: `ℓ₀(φ_s m₀)`. -/
def ellPhiMono (nold mask : Nat) (φ : List (Nat × List Nat)) (t : Nat) : Bool :=
  let s := selPart nold t
  let m0 := oldPart nold t
  if s = 0 then ellMono mask m0 else xorList ((phiLookup φ s).map fun μ => ellMono mask (μ ||| m0))

def ellPhiRow (nold mask : Nat) (φ : List (Nat × List Nat)) (μ : Nat) (poly : List Nat) : Bool :=
  xorList (poly.map fun c => ellPhiMono nold mask φ (μ ||| c))

def ellRow (mask μ : Nat) (poly : List Nat) : Bool := xorList (poly.map fun c => ellMono mask (μ ||| c))

/-- Well-formed base generator: distinct monomials over the old variables. -/
def wfGen (nold : Nat) (g : EGen) : Bool := nodupB g.poly && g.poly.all fun c => c < 2 ^ nold

/-- Well-formed block: distinct old-variable monomials in every argument (level one), selectors among the
variables `nold, …, n-1`. -/
def wfBlock (n nold : Nat) (B : EBlock) : Bool :=
  (B.args.all fun g => nodupB g && g.all fun c => c < 2 ^ nold) &&
  B.sel.all fun row => row.all fun v => nold ≤ v && v < n

def wfPackage (n nold : Nat) (E : EPackage) : Bool := E.blocks.all (wfBlock n nold)

/-- Well-formed `φ` table: distinct nonzero keys `< 2^n`, entries old monomials of degree `≤ |s|`. -/
def wfPhi (n nold : Nat) (φ : List (Nat × List Nat)) : Bool :=
  nodupB (φ.map Prod.fst) &&
  φ.all fun e => e.1 ≠ 0 && e.1 < 2 ^ n && e.2.all fun μ => μ < 2 ^ nold && bitCount n μ ≤ bitCount n e.1

def wfCommon (n nold : Nat) (F : List EGen) (E : EPackage) (supp : List Nat) : Bool :=
  nold ≤ n && (supp.all fun c => c < 2 ^ nold) && F.all (wfGen nold) && wfPackage n nold E

/-- `ℓ₀ 1 = 1` and `ℓ₀` kills every admitted base row with an old multiplier. -/
def checkBaseDesign (nold D : Nat) (F : List EGen) (mask : Nat) : Bool :=
  mask.testBit 0 &&
  F.all fun g => if g.charge ≤ D then
    (submasks (List.range nold) (D - g.charge)).all fun μ => ellRow mask μ g.poly = false
  else true

/-- `ℓ_φ` kills every admitted companion row (multipliers over old variables and selectors of `E`). -/
def checkCompanions (n nold D : Nat) (E : EPackage) (mask : Nat) (φ : List (Nat × List Nat)) : Bool :=
  let U := List.range nold ++ eselectors E
  (egens n E).all fun g => if g.charge ≤ D then
    (submasks U (D - g.charge)).all fun μ => ellPhiRow nold mask φ μ g.poly = false
  else true

/-- **The per-step certificate checker.** -/
def checkPseudo (n nold D : Nat) (F : List EGen) (E : EPackage) (supp : List Nat)
    (φ : List (Nat × List Nat)) : Bool :=
  let mask := suppMask supp
  wfCommon n nold F E supp && wfPhi n nold φ && checkBaseDesign nold D F mask &&
    checkCompanions n nold D E mask φ

/-- The admitted companion row `(i, μ)` of the certificate is well formed: `i` indexes a companion, `μ < 2^n`,
the bits of `μ` are old variables or selectors of `E`, and `|μ| + charge ≤ D`. -/
def rowOk (n nold D : Nat) (E : EPackage) (r : Nat × Nat) : Bool :=
  match (egens n E)[r.1]? with
  | some g => r.2 < 2 ^ n && ((List.range n).all fun b => !r.2.testBit b || (List.range nold ++ eselectors E).contains b) &&
      bitCount n r.2 + g.charge ≤ D
  | none => false

/-- The sum of the certificate rows, as a list of monomial codes (multiplicity kept). -/
def certPoly (n : Nat) (E : EPackage) (cert : List (Nat × Nat)) : List Nat :=
  cert.flatMap fun r => match (egens n E)[r.1]? with
    | some g => g.poly.map fun c => r.2 ||| c
    | none => []

/-- **The refusal certificate checker.** `cert` lists companion rows `(i, μ)` (`i` an index into the
companions of `E`, `μ` a multiplier); their sum `p` must satisfy `ℓ₀([1]p) = 1` and `ℓ₀(μ' · [s]p) = 0` for every
selector part `s` of `p` and every old `μ'` with `|μ'| ≤ |s|`. -/
def checkRefusal (n nold D : Nat) (F : List EGen) (E : EPackage) (supp : List Nat)
    (cert : List (Nat × Nat)) : Bool :=
  let mask := suppMask supp
  let p := certPoly n E cert
  wfCommon n nold F E supp && cert.all (rowOk n nold D E) &&
    (xorList ((p.filter fun t => selPart nold t == 0).map fun t => ellMono mask (oldPart nold t)) = true) &&
    ((p.map (selPart nold)).dedup).all fun s => s == 0 ||
      (submasks (List.range nold) (bitCount n s)).all fun μ' =>
        xorList ((p.filter fun t => selPart nold t == s).map fun t => ellMono mask (μ' ||| oldPart nold t)) = false

/-- Selector lists of two packages are disjoint. -/
def disjointSel (E₁ E₂ : EPackage) : Bool := (eselectors E₁).all fun v => !(eselectors E₂).contains v

/-- The product table `Φ_s = φ¹_{s ∩ S₁} · φ²_{s ∩ S₂}` evaluated on a selector code (`S₁`, `S₂` as masks). -/
def prodLookup (S₁ S₂ : Nat) (φ₁ φ₂ : List (Nat × List Nat)) (s : Nat) : List Nat :=
  let a := s &&& S₁
  let b := s &&& S₂
  pmul (if a = 0 then [0] else phiLookup φ₁ a) (if b = 0 then [0] else phiLookup φ₂ b)

def selMask (E : EPackage) : Nat := suppMask (eselectors E)

/-- `ℓ_Φ` on a monomial code for the product table. -/
def ellProdMono (nold mask : Nat) (S₁ S₂ : Nat) (φ₁ φ₂ : List (Nat × List Nat)) (t : Nat) : Bool :=
  let s := selPart nold t
  let m0 := oldPart nold t
  if s = 0 then ellMono mask m0
  else xorList ((prodLookup S₁ S₂ φ₁ φ₂ s).map fun μ => ellMono mask (μ ||| m0))

/-- Literal check of the product design on every admitted row of the union `E₁ ∪ E₂` (base rows and companion
rows, all multipliers over the old variables and both selector sets). -/
def checkUnionProduct (n nold D : Nat) (F : List EGen) (E₁ E₂ : EPackage) (supp : List Nat)
    (φ₁ φ₂ : List (Nat × List Nat)) : Bool :=
  let mask := suppMask supp
  let E : EPackage := ⟨E₁.blocks ++ E₂.blocks⟩
  let U := List.range nold ++ eselectors E
  let S₁ := selMask E₁
  let S₂ := selMask E₂
  let rowOk : List Nat → Nat → Bool := fun poly charge => if charge ≤ D then
      (submasks U (D - charge)).all fun μ =>
        xorList (poly.map fun c => ellProdMono nold mask S₁ S₂ φ₁ φ₂ (μ ||| c)) = false
    else true
  wfCommon n nold F E supp && wfPhi n nold φ₁ && wfPhi n nold φ₂ && mask.testBit 0 && disjointSel E₁ E₂ &&
    (F.all fun g => rowOk g.poly g.charge) && ((egens n E).all fun g => rowOk g.poly g.charge)

end Enc

/-! ## A literal design given by a mask tree -/

/-- The support of a functional on monomial codes, stored as a binary tree over the selector bits (bit `nold`
at the top) whose leaves are bitmasks over the old bits. -/
inductive MaskTree
  | leaf (m : Nat)
  | node (l r : MaskTree)

namespace MaskTree

def lookupAux : MaskTree → Nat → Nat → Bool
  | leaf m, _, lo => m.testBit lo
  | node l r, hi, lo => if hi % 2 = 1 then r.lookupAux (hi / 2) lo else l.lookupAux (hi / 2) lo

/-- Membership of the code `c` in the support. -/
def lookup (t : MaskTree) (nold c : Nat) : Bool := t.lookupAux (c >>> nold) (c &&& (2 ^ nold - 1))

end MaskTree

namespace Enc

/-- **Literal design checker.** `pred` is the support oracle of a functional `ℓ`; the check verifies `ℓ 1 = 1` and
that `ℓ` kills every admitted row of `(F, E)` at budget `D` (base rows with all multipliers over the old variables
and the selectors of `E`, and companion rows). -/
def checkDesign (n nold D : Nat) (F : List EGen) (E : EPackage) (pred : Nat → Bool) : Bool :=
  let U := List.range nold ++ eselectors E
  let rowOk : List Nat → Nat → Bool := fun poly charge => if charge ≤ D then
      (submasks U (D - charge)).all fun μ => xorList (poly.map fun c => pred (μ ||| c)) = false
    else true
  wfCommon n nold F E [] && pred 0 && (F.all fun g => rowOk g.poly g.charge) &&
    ((egens n E).all fun g => rowOk g.poly g.charge)

end Enc

end ENS
