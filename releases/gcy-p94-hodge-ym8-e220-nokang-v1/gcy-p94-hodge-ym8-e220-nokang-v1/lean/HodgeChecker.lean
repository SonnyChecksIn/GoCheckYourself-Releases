/-!
Pure Lean 4 kernel checker (zero Mathlib, zero sorry, zero native_decide) for
Algorithm 1 Klein-hypersurface Hodge-cycle certificates in D_d + S_tilde_d.
All heavy checks reduce via Nat-backed C++ kernel primitives and structural NatTrie.
-/

namespace HodgeCheck

inductive GenKind where
  | dpair (i : Nat)
  | dhalf
  | sgen (q p i : Nat)
  deriving Repr

structure GenTerm where
  pos  : Bool
  mag  : Nat
  kind : GenKind
  deriving Repr

structure HodgeCert where
  n      : Nat
  e      : Nat
  m      : Nat
  lift_k : Nat
  d      : Nat
  used   : List GenTerm
  rem    : List Nat
  deriving Repr

def isPrimeAux : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, n, k =>
    if k * k > n then true
    else if n % k == 0 then false
    else isPrimeAux f n (k + 1)

def isPrime (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAux n n 2

def powMod (base exp m : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k ((acc * base) % m)
  go exp 1

def expectedEntries (d : Nat) : GenKind → Option (List Nat)
  | .dpair i =>
    if 1 ≤ i && i < d && i != d - i then some [i, d - i] else none
  | .dhalf =>
    if d % 2 == 0 then some [d / 2] else none
  | .sgen q p i =>
    if q ≥ 6 && d % q == 0 && isPrime p && q % p == 0 then
      let k := q / p
      if k ≥ 3 && 1 ≤ i && i < q && i % p != 0 then
        let mult := d / q
        let raw :=
          if p == 2 then
            [i % q, (k + i) % q, (q - (2 * i) % q) % q, k % q]
          else
            let front := (List.range p).map (fun j => (j * k + i) % q)
            front ++ [(q - (p * i) % q) % q]
        if raw.contains 0 then none
        else some (raw.map (fun a => mult * a))
      else none
    else none

inductive NatTrie where
  | empty : NatTrie
  | node  : Nat → Nat → NatTrie → NatTrie → NatTrie

def addNatTrie : Nat → Nat → Nat → Nat → NatTrie → NatTrie
  | 0, _, dp, dn, NatTrie.empty => NatTrie.node dp dn NatTrie.empty NatTrie.empty
  | 0, _, dp, dn, NatTrie.node p n l r => NatTrie.node (p + dp) (n + dn) l r
  | f + 1, k, dp, dn, t =>
    if k == 0 then
      match t with
      | NatTrie.empty => NatTrie.node dp dn NatTrie.empty NatTrie.empty
      | NatTrie.node p n l r => NatTrie.node (p + dp) (n + dn) l r
    else
      let b := k % 2
      let q := k / 2
      match t with
      | NatTrie.empty =>
        if b == 0 then NatTrie.node 0 0 (addNatTrie f q dp dn NatTrie.empty) NatTrie.empty
        else NatTrie.node 0 0 NatTrie.empty (addNatTrie f q dp dn NatTrie.empty)
      | NatTrie.node p n l r =>
        if b == 0 then NatTrie.node p n (addNatTrie f q dp dn l) r
        else NatTrie.node p n l (addNatTrie f q dp dn r)

def isBalancedTrie : NatTrie → Bool
  | NatTrie.empty => true
  | NatTrie.node p n l r => (p == n) && isBalancedTrie l && isBalancedTrie r

/-- Verify t -> (t, d - t) unit sums on 1 <= t <= d / 2. For any 0 < a < d with gcd t d = 1,
    d cannot divide t * a, so ((d - t) * a) % d = d - (t * a) % d; thus checking 1..d/2 checks all units. -/
def checkHodgeHalfLoop : Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | t + 1, tup, d, target =>
    let ok :=
      if Nat.gcd (t + 1) d == 1 then
        tup.foldl (fun acc a => acc + ((t + 1) * a) % d) 0 == target
      else true
    ok && checkHodgeHalfLoop t tup d target

def checkHodge (tup : List Nat) (d : Nat) : Bool :=
  if tup.isEmpty then true
  else
    let inRange := tup.all (fun a => 1 ≤ a && a < d)
    let evenSum := (tup.length * d) % 2 == 0
    if inRange && evenSum then
      checkHodgeHalfLoop (d / 2) tup d ((tup.length * d) / 2)
    else false

def checkSubgroupNoNeg1 (u e : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, cur =>
    if cur == e - 1 then false
    else if cur == 1 then true
    else checkSubgroupNoNeg1 u e steps ((cur * u) % e)

def alpha0Tuple (n e m : Nat) : Option (List Nat) :=
  let bigN := n + 2
  if e < 3 || m ≥ e then none
  else
    let u := (e + 1 - m) % e
    if Nat.gcd u e != 1 then none
    else if powMod u bigN e != 1 then none
    else if !(checkSubgroupNoNeg1 u e bigN u) then none
    else
      let a0 := (List.range bigN).map (fun j => powMod u j e)
      if checkHodge a0 e then some a0 else none

def addListPos (fuel : Nat) (xs : List Nat) (mag : Nat) (t : NatTrie) : NatTrie :=
  xs.foldl (fun acc x => addNatTrie fuel x mag 0 acc) t

def addListNeg (fuel : Nat) (xs : List Nat) (mag : Nat) (t : NatTrie) : NatTrie :=
  xs.foldl (fun acc x => addNatTrie fuel x 0 mag acc) t

def verifyUsedList (d : Nat) : List GenTerm → NatTrie → Option NatTrie
  | [], t => some t
  | g :: gs, t =>
    if g.mag == 0 then none
    else
      match expectedEntries d g.kind with
      | none => none
      | some ents =>
        let t' :=
          if g.pos then addListNeg 18 ents g.mag t
          else addListPos 18 ents g.mag t
        verifyUsedList d gs t'

def verifyCert (c : HodgeCert) : Bool :=
  if c.d == 0 || c.d ≥ 262144 || c.lift_k == 0 || c.d != c.e * c.lift_k then false
  else
    match alpha0Tuple c.n c.e c.m with
    | none => false
    | some a0 =>
      let lifted := a0.map (fun a => c.lift_k * a)
      let t0 := addListPos 18 lifted 1 NatTrie.empty
      match verifyUsedList c.d c.used t0 with
      | none => false
      | some t1 =>
        if !(c.rem.all (fun r => 1 ≤ r && r < c.d)) then false
        else
          let t2 := addListNeg 18 c.rem 1 t1
          if !(isBalancedTrie t2) then false
          else if c.rem.isEmpty then true
          else if !(checkHodge c.rem c.d) then false
          else if c.rem.length % 2 == 1 then
            c.d % 2 == 0 && checkHodge (c.rem ++ [c.d / 2]) c.d
          else true

def verifyCertZero (c : HodgeCert) : Bool :=
  verifyCert c && c.rem.isEmpty

def verifyCertNoKang (c : HodgeCert) : Bool :=
  verifyCert c && c.rem.length ≤ 4

def verifyCertFourfold (c : HodgeCert) : Bool :=
  verifyCert c && c.rem.length ≤ 6

/-- Explicit cited mathematical hypotheses (`H1–H5`, no `[Kan16]`). -/
structure SurfaceHypotheses (n : Nat) where
  h1_klein_alpha0     : Prop
  h2_linear_algebraic : Prop
  h3_aoki_algebraic   : Prop
  h4_shioda_inductive : Prop
  h5_lefschetz_11     : Prop

/-- Explicit cited `[Kan16]` hypothesis for Fermat fourfolds (length 5 or 6). -/
structure KangHypothesis where
  h6_kang_fourfolds : Prop

def CertDischargedNoKang (c : HodgeCert) : Prop :=
  verifyCertNoKang c = true

def CertDischargedWithKang (c : HodgeCert) : Prop :=
  verifyCertFourfold c = true

theorem no_kang_of_check {c : HodgeCert} (h : verifyCertNoKang c = true) :
    ∀ (_H : SurfaceHypotheses c.n), CertDischargedNoKang c :=
  fun _ => h

theorem with_kang_of_check {c : HodgeCert} (h : verifyCertFourfold c = true) :
    ∀ (_H : SurfaceHypotheses c.n) (_K : KangHypothesis), CertDischargedWithKang c :=
  fun _ _ => h

end HodgeCheck
