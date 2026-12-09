/-
  AreaLawChecker.lean
  Author: Sonny
  Zero-Mathlib Lean 4 (v4.34.1) kernel checker for tightened explicit constants
  of arXiv:2505.16585 (Lattice U(N) Yang-Mills Area Law).
  Pure Nat arithmetic + rational Taylor bounds, zero sorryAx, zero Classical.choice.
-/

namespace YmAreaLawLean

structure QPos where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

def QPos.norm (q : QPos) : QPos :=
  if q.den = 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd q.num q.den
    ⟨q.num / g, q.den / g⟩

def QPos.mkNorm (n d : Nat) : QPos :=
  QPos.norm ⟨n, d⟩

def QPos.ofNat (n : Nat) : QPos := ⟨n, 1⟩

def QPos.le (a b : QPos) : Bool :=
  (a.den > 0) && (b.den > 0) && (a.num * b.den ≤ b.num * a.den)

def QPos.lt (a b : QPos) : Bool :=
  (a.den > 0) && (b.den > 0) && (a.num * b.den < b.num * a.den)

def QPos.add (a b : QPos) : QPos :=
  QPos.mkNorm (a.num * b.den + b.num * a.den) (a.den * b.den)

def QPos.sub? (a b : QPos) : Option QPos :=
  if (a.den > 0) && (b.den > 0) && (b.num * a.den ≤ a.num * b.den) then
    some (QPos.mkNorm (a.num * b.den - b.num * a.den) (a.den * b.den))
  else none

def QPos.mul (a b : QPos) : QPos :=
  QPos.mkNorm (a.num * b.num) (a.den * b.den)

def QPos.div (a b : QPos) : Option QPos :=
  if (b.num > 0) && (a.den > 0) && (b.den > 0) then
    some (QPos.mkNorm (a.num * b.den) (a.den * b.num))
  else none

def QPos.inv (a : QPos) : Option QPos :=
  if (a.num > 0) && (a.den > 0) then some ⟨a.den, a.num⟩ else none

def QPos.powAux (fuel : Nat) (base acc : QPos) (exp : Nat) : QPos :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then QPos.mul acc base else acc
      QPos.powAux fuel' (QPos.mul base base) acc' (exp / 2)

def QPos.pow (a : QPos) (k : Nat) : QPos :=
  QPos.powAux 32 a ⟨1, 1⟩ k

/-- Exact rational Taylor lower/upper bounds for exp(x), valid for x < deg + 2. -/
def expTaylorBounds (x : QPos) (deg : Nat) : Option (QPos × QPos) :=
  let rec go (steps k : Nat) (acc term : QPos) : QPos × QPos :=
    match steps with
    | 0 => (acc, term)
    | steps' + 1 =>
      let acc' := QPos.add acc term
      let term' := QPos.mul term (QPos.mkNorm x.num (x.den * (k + 1)))
      go steps' (k + 1) acc' term'
  let (s, remTerm) := go (deg + 1) 0 (QPos.ofNat 0) (QPos.ofNat 1)
  let bound := QPos.ofNat (deg + 2)
  if QPos.lt x bound then
    match QPos.div x bound with
    | none => none
    | some ratio =>
      match QPos.sub? (QPos.ofNat 1) ratio with
      | none => none
      | some denom =>
        match QPos.div remTerm denom with
        | none => none
        | some rem => some (s, QPos.add s rem)
  else none

structure DimCert where
  d : Nat
  allRect : Bool
  theta12 : QPos
  theta3 : QPos
  theta4 : QPos
  rho : QPos
  cQ : QPos
  beta0 : QPos
  bMin : Nat
  n0 : Nat
  bTrunc : Nat
  n0Trunc : Nat
  lEta : QPos
  rNetWitness : QPos
  expRLo : QPos
  uBad : QPos
  deriving DecidableEq, Repr

theorem geom_invariants_exact (d : Nat) (hd : d ≥ 2) :
    let m_d := 2 * (d - 1)
    let delta_d := 4 * (m_d - 1)
    let c_M := 2 * delta_d + 1
    delta_d = 8 * d - 12 ∧ c_M = 16 * d - 23 := by
  cases d with
  | zero => cases hd
  | succ n =>
    cases n with
    | zero => exact absurd hd (by decide)
    | succ k =>
      have hm : 2 * (k + 1 + 1 - 1) = 2 * k + 2 := by
        calc 2 * (k + 1 + 1 - 1) = 2 * (k + 1) := rfl
        _ = 2 * k + 2 := Nat.mul_succ 2 k
      have hdelta : 4 * (2 * (k + 1 + 1 - 1) - 1) = 8 * k + 4 := by
        rw [hm]
        calc 4 * (2 * k + 2 - 1) = 4 * (2 * k + 1) := rfl
        _ = 4 * (2 * k) + 4 := Nat.mul_succ 4 (2 * k)
        _ = (4 * 2) * k + 4 := by rw [← Nat.mul_assoc]
        _ = 8 * k + 4 := rfl
      have hrhs1 : 8 * (k + 1 + 1) - 12 = 8 * k + 4 := by
        calc 8 * (k + 1 + 1) - 12 = (8 * (k + 1) + 8) - 12 := by rw [Nat.mul_succ]
        _ = (8 * k + 8 + 8) - 12 := by rw [Nat.mul_succ]
        _ = (8 * k + 16) - 12 := by rw [Nat.add_assoc]
        _ = 8 * k + (16 - 12) := Nat.add_sub_assoc (by decide) (8 * k)
        _ = 8 * k + 4 := rfl
      have hcM : 2 * (4 * (2 * (k + 1 + 1 - 1) - 1)) + 1 = 16 * k + 9 := by
        rw [hdelta]
        calc 2 * (8 * k + 4) + 1 = 2 * (8 * k) + 2 * 4 + 1 := by rw [Nat.mul_add]
        _ = (2 * 8) * k + 8 + 1 := by rw [← Nat.mul_assoc]
        _ = 16 * k + 9 := by rw [Nat.add_assoc]
      have hrhs2 : 16 * (k + 1 + 1) - 23 = 16 * k + 9 := by
        calc 16 * (k + 1 + 1) - 23 = (16 * (k + 1) + 16) - 23 := by rw [Nat.mul_succ]
        _ = (16 * k + 16 + 16) - 23 := by rw [Nat.mul_succ]
        _ = (16 * k + 32) - 23 := by rw [Nat.add_assoc]
        _ = 16 * k + (32 - 23) := Nat.add_sub_assoc (by decide) (16 * k)
        _ = 16 * k + 9 := rfl
      exact ⟨by rw [hdelta, hrhs1], by rw [hcM, hrhs2]⟩

/-- Certify Lemma B(1)-(3) rational bounds at truncation floor `bFloor >= 1`. -/
def verifyLemmaB3At (c : DimCert) (bFloor : Nat) : Bool :=
  if c.d < 2 || bFloor < 1 then false else
  let m_d := 2 * (c.d - 1)
  let half := QPos.mkNorm 1 2
  let one := QPos.ofNat 1
  let two := QPos.ofNat 2
  let thetaBMax := QPos.mkNorm c.theta12.num (c.theta12.den * m_d)
  let thetaBMin := QPos.mul thetaBMax (QPos.mkNorm 9 10)
  let eHi := QPos.mkNorm 2718282 1000000
  match expTaylorBounds one 12 with
  | none => false
  | some (_, eUpper) =>
    if !QPos.le eUpper eHi then false else
    match QPos.div (QPos.mul two c.beta0) thetaBMin with
    | none => false
    | some eta0 =>
      if !QPos.lt eta0 half then false else
      match expTaylorBounds eta0 6, expTaylorBounds (QPos.mul two eta0) 6 with
      | some (_, expEtaHi), some (_, exp2EtaHi) =>
        let tailBaseHi := QPos.mul (QPos.mul eHi expEtaHi) eta0
        if !QPos.lt tailBaseHi one then false else
        match QPos.sub? one eta0 with
        | none => false
        | some oneMinusEta =>
          match QPos.div (QPos.mul eHi eta0) oneMinusEta with
          | none => false
          | some preEta =>
            let deltaTauHi := QPos.mul preEta (QPos.pow tailBaseHi bFloor)
            if !QPos.lt deltaTauHi (QPos.mkNorm 1 100) then false else
            match QPos.sub? one deltaTauHi, QPos.sub? one (QPos.mul two eta0), QPos.inv c.rho with
            | some oneMinusDelta, some oneMinus2Eta, some invRho =>
              let subASq := QPos.mul c.rho (QPos.pow exp2EtaHi 2)
              if !QPos.lt subASq one then false else
              let subARhs := QPos.mul (QPos.pow oneMinusDelta 2) invRho
              if !QPos.le (QPos.pow subASq bFloor) subARhs then false else
              let subBBaseHi := QPos.mul (QPos.mul (QPos.mul two eHi) exp2EtaHi) eta0
              if !QPos.lt subBBaseHi one then false else
              match QPos.div (QPos.pow subBBaseHi ((bFloor + 3) / 2)) (QPos.mul oneMinusDelta oneMinus2Eta) with
              | none => false
              | some subBRem => QPos.le (QPos.add one subBRem) invRho
            | _, _, _ => false
      | _, _ => false

/-- Certify Theorem 3.1 truncated-model budget, odd-B interval at `n0Trunc`, and Lemma B3 at `bTrunc = floor(thetaBMin * n0Trunc)`. -/
def verifyTruncB3Cert (c : DimCert) : Bool :=
  if c.d < 2 || c.bTrunc < 1 then false else
  let m_d := 2 * (c.d - 1)
  let half := QPos.mkNorm 1 2
  let two := QPos.ofNat 2
  let thetaBMax := QPos.mkNorm c.theta12.num (c.theta12.den * m_d)
  let thetaBMin := QPos.mul thetaBMax (QPos.mkNorm 9 10)
  match QPos.sub? thetaBMax thetaBMin with
  | none => false
  | some width =>
    if !QPos.le two (QPos.mul width (QPos.ofNat c.n0Trunc)) then false else
    let truncFloorQ := QPos.mul thetaBMin (QPos.ofNat c.n0Trunc)
    if !QPos.le (QPos.ofNat c.bTrunc) truncFloorQ then false else
    if !QPos.lt truncFloorQ (QPos.ofNat (c.bTrunc + 1)) then false else
    let truncBudget := QPos.add c.theta12 (QPos.mkNorm 1 4)
    if !QPos.le truncBudget half then false else
    match QPos.div (QPos.mul (QPos.ofNat (2 * m_d)) c.beta0) (QPos.mul (QPos.mkNorm 1 4) c.rho) with
    | none => false
    | some gammaTrunc =>
      if !QPos.le gammaTrunc half then false else
      verifyLemmaB3At c c.bTrunc

def verifyDimCert (c : DimCert) : Bool :=
  if c.d < 2 then false else
  if !verifyTruncB3Cert c then false else
  if !verifyLemmaB3At c c.bMin then false else
  let m_d := 2 * (c.d - 1)
  let delta_d := 8 * c.d - 12
  let c_M := 2 * delta_d + 1
  let half := QPos.mkNorm 1 2
  let one := QPos.ofNat 1
  let two := QPos.ofNat 2
  -- 1. Contraction budget <= 1/2
  let thetaSum := QPos.add (QPos.add c.theta12 c.theta3) c.theta4
  if !QPos.le thetaSum half then false else
  -- 2. Odd-B existence and threshold B >= B_min
  if c.bMin % 2 != 1 || c.bMin < 1 then false else
  let thetaBMax := QPos.mkNorm c.theta12.num (c.theta12.den * m_d)
  let thetaBMin := QPos.mul thetaBMax (QPos.mkNorm 9 10)
  match QPos.sub? thetaBMax thetaBMin with
  | none => false
  | some width =>
    if !QPos.le two (QPos.mul width (QPos.ofNat c.n0)) then false else
    if !QPos.le (QPos.ofNat c.bMin) (QPos.mul thetaBMin (QPos.ofNat c.n0)) then false else
    -- 3. Cluster constants at p = 1/delta_d
    let kComb := QPos.mkNorm (2 * (delta_d ^ delta_d)) ((delta_d - 1) ^ (delta_d - 1))
    let cPerim := QPos.pow (QPos.mkNorm delta_d (delta_d - 1)) m_d
    let kEff := if c.allRect then QPos.mul kComb (QPos.pow cPerim 4) else kComb
    -- 4. Good plaquette factor <= 1/2
    match QPos.div (QPos.mul (QPos.ofNat (2 * m_d)) c.beta0) (QPos.mul c.theta3 c.rho) with
    | none => false
    | some gamma0 =>
      if !QPos.le gamma0 one then false else
      if !QPos.le (QPos.mul kEff gamma0) half then false else
      -- 5. Truncated exp bounds and e <= 2718282/1000000
      let eHi := QPos.mkNorm 2718282 1000000
      match expTaylorBounds one 12 with
      | none => false
      | some (_, eUpper) =>
        if !QPos.le eUpper eHi then false else
        match QPos.div (QPos.mul two c.beta0) thetaBMin with
        | none => false
        | some eta0 =>
          if !QPos.lt eta0 half then false else
          match QPos.inv eta0 with
          | none => false
          | some invEta0 =>
            match expTaylorBounds c.lEta 25 with
            | none => false
            | some (_, expLHi) =>
              if !QPos.le expLHi invEta0 then false else
              match expTaylorBounds eta0 6 with
              | none => false
              | some (_, expEtaHi) =>
                let tailBaseHi := QPos.mul (QPos.mul eHi expEtaHi) eta0
                if !QPos.lt tailBaseHi one then false else
                match QPos.sub? one eta0 with
                | none => false
                | some oneMinusEta =>
                  match QPos.div (QPos.mul eHi eta0) oneMinusEta with
                  | none => false
                  | some preEta =>
                    let deltaTauHi := QPos.mul preEta (QPos.pow tailBaseHi c.bMin)
                    if !QPos.lt deltaTauHi (QPos.mkNorm 1 100) then false else
                    match QPos.sub? one deltaTauHi, QPos.inv c.theta4 with
                    | some oneMinusDelta, some invTheta4 =>
                      -- 6. Revival contraction exp(-(cQ - delta_d*eta0)*bMin) <= theta4
                      match QPos.sub? c.cQ (QPos.mul (QPos.ofNat delta_d) eta0) with
                      | none => false
                      | some revUnit =>
                        match expTaylorBounds revUnit 10 with
                        | none => false
                        | some (revUnitLo, _) =>
                          if !QPos.le invTheta4 (QPos.pow revUnitLo c.bMin) then false else
                          -- 7. Terminal + bad-plaquette cluster decay <= 1/2
                          let loss := QPos.add (QPos.add one eta0) (QPos.add c.cQ (QPos.mul (QPos.ofNat (2 * delta_d)) eta0))
                          match QPos.sub? c.lEta loss with
                          | none => false
                          | some rNetLo =>
                            if !QPos.le c.rNetWitness rNetLo then false else
                            match expTaylorBounds c.rNetWitness 22 with
                            | none => false
                            | some (expRLoVal, _) =>
                              if !QPos.le c.expRLo expRLoVal then false else
                              match QPos.div preEta oneMinusDelta, QPos.inv (QPos.pow oneMinusDelta delta_d) with
                              | some pre1, some invPow =>
                                let prefHi := QPos.mul pre1 invPow
                                if !QPos.lt prefHi one then false else
                                if !QPos.le (QPos.mul kEff c.uBad) half then false else
                                let rhs := QPos.mul (QPos.pow c.uBad c_M) (QPos.pow c.expRLo c.bMin)
                                QPos.le prefHi rhs
                              | _, _ => false
                    | _, _ => false

end YmAreaLawLean
