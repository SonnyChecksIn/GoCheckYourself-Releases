/-
  ThreeBodyDualKamCertified.lean
  Standalone Zero-Mathlib Lean 4.34.1 Formal Algebraic & Rational Interval Core
  Bundle: gcy-p75-3body-dual-kam-v1
  Author: Sonny (2026)

  Zero Mathlib, zero external imports, zero `sorry`, zero `native_decide`,
  zero `Classical.choice`, compiled with `-DwarningAsError=true` and replayed
  under `trustLevel := 0` by `CheckReplay.lean`.

  Scope (strictly separated from Arb / mpmath.iv validated ODE integration and cited KAM theory):
    Section 1: All-quantified abstract monoid K-step midpoint-jet conjugation telescope theorem
               over any associative monoid (M, comp, e), plus the univariate centered truncated
               degree-3 jet ring J_3^0(R) over any commutative ring R (associativity, identity,
               unipotent & general degree-3 inverses, K-step midpoint-jet conjugation, and
               cancellation-free cubic normal-form identity). Multivariate 4D jet-ring associativity
               in J_3^0(R^4) is a standard algebraic fact (PAPER PROOF / CITED), independently
               checked by COMPUTED exact rational replay in pure Python on K = 3, 4, 8.
    Section 2: All-quantified 4D symplectic monodromy stability criteria (reduced polynomial
               factorization, strict ellipticity <=> unit-circle eigenvalues given real reduced
               traces, parabolic exclusion; upstream discriminant positivity is COMPUTED in Arb).
    Section 3: All-quantified exact rational interval arithmetic (dual-coordinate & triple-interval
               nonempty overlap + strict sign separation and width-narrowing theorems).
    Section 4: Order-4 resonance lattice count (40 signed vectors = 20 sign-paired conditions),
               4D homological divisor split (120 = 8 + 112), elementary scalar/arithmetic
               implication lemmas for Wirtinger positivity, Rump homotopy diagonal dominance,
               and Morse sector sum, plus explicit conditional KAM logical gate & independence witness.
    Section 5: Exact rational dyadic stability checks + arithmetic consistency checks on archived
               literals for #10 butterfly-IV (768-bit stability gap, collision clearance, Wirtinger
               ratio, Rump residuals < 1, Morse sum 60 + 61 = 121), exact rational triple-overlap
               checks for ALL 9/9 dual-coordinate KAM targets (strict qLt inside Kapela-Simo for
               figure-eight; 7 negative twist, 2 positive twist), and arithmetic consistency of the
               35/35 catalogue closure ledger.
-/

namespace ThreeBodyDualKamCertified

-- ============================================================================
-- Section 1: Abstract Monoid Conjugation & Truncated Degree-3 Jet Algebra
-- ============================================================================

/-- Minimal constructive commutative ring interface (zero Mathlib, zero Classical.choice). -/
class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRingLemmas

variable {R : Type} [CRing R]

local notation "zR" => CRing.zero
local notation "uR" => CRing.one
local infixl:65 " +ᵣ " => CRing.add
local prefix:75 "-ᵣ" => CRing.neg
local infixl:70 " *ᵣ " => CRing.mul

def rTwo : R := uR +ᵣ uR

theorem r_add_zero (a : R) : a +ᵣ zR = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem r_add_right_neg (a : R) : a +ᵣ (-ᵣa) = zR := by
  rw [CRing.add_comm, CRing.add_left_neg]

theorem r_mul_one (a : R) : a *ᵣ uR = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem r_right_distrib (a b c : R) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem r_add_left_cancel {a b c : R} (h : a +ᵣ b = a +ᵣ c) : b = c := by
  have h1 : (-ᵣa) +ᵣ (a +ᵣ b) = (-ᵣa) +ᵣ (a +ᵣ c) := congrArg (CRing.add (-ᵣa)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem r_mul_zero (a : R) : a *ᵣ zR = zR := by
  have h : (a *ᵣ zR) +ᵣ (a *ᵣ zR) = (a *ᵣ zR) +ᵣ zR := by
    rw [← CRing.left_distrib, CRing.zero_add, r_add_zero]
  exact r_add_left_cancel h

theorem r_zero_mul (a : R) : zR *ᵣ a = zR := by
  rw [CRing.mul_comm, r_mul_zero]

theorem r_mul_neg (a b : R) : a *ᵣ (-ᵣb) = -ᵣ(a *ᵣ b) := by
  have h : (a *ᵣ b) +ᵣ (a *ᵣ (-ᵣb)) = (a *ᵣ b) +ᵣ (-ᵣ(a *ᵣ b)) := by
    rw [← CRing.left_distrib, r_add_right_neg, r_mul_zero, r_add_right_neg]
  exact r_add_left_cancel h

theorem r_neg_mul (a b : R) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  rw [CRing.mul_comm, r_mul_neg, CRing.mul_comm]

theorem r_neg_zero : (-ᵣ(zR : R)) = zR := by
  have h : (zR : R) +ᵣ (-ᵣzR) = zR +ᵣ zR := by
    rw [r_add_right_neg, CRing.zero_add]
  exact r_add_left_cancel h

/-- Abstract K-step midpoint-jet conjugation telescope theorem for ANY associative monoid (M, comp, e):
      Fhat_K o (Delta_{K-1} o ... o Delta_0) = P_{K-1} o ... o P_0
    whenever Fhat_0 = id and Fhat_k o H_k = id for all k = 1..K, with Delta_k = H_{k+1} o P_k o Fhat_k.
    Instantiated inside Lean for the univariate truncated degree-3 jet ring J_3^0(R) (Jet3);
    applying it to the 4D multivariate jet ring J_3^0(R^4) relies on standard multivariate
    polynomial-composition associativity (PAPER PROOF / CITED), checked by COMPUTED exact
    rational replay in pure Python on K = 3, 4, 8. -/
def composeChain {M : Type} (comp : M → M → M) (e : M) : List M → M
  | [] => e
  | p :: ps => comp (composeChain comp e ps) p

def conjDelta {M : Type} (comp : M → M → M) (p fPrev hNext : M) : M :=
  comp hNext (comp p fPrev)

def composeConjAux {M : Type} (comp : M → M → M) (e : M) : M → List (M × M × M) → M
  | _, [] => e
  | fPrev, (p, fNext, hNext) :: rest =>
    comp (composeConjAux comp e fNext rest) (conjDelta comp p fPrev hNext)

def chainEnd {M : Type} : M → List (M × M × M) → M
  | fCur, [] => fCur
  | _, (_, fNext, _) :: rest => chainEnd fNext rest

def chainMaps {M : Type} : List (M × M × M) → List M
  | [] => []
  | (p, _, _) :: rest => p :: chainMaps rest

def chainInvOk {M : Type} (comp : M → M → M) (e : M) : List (M × M × M) → Prop
  | [] => True
  | (_, fNext, hNext) :: rest => comp fNext hNext = e ∧ chainInvOk comp e rest

theorem monoid_conjugation_chain_aux
    {M : Type} (comp : M → M → M) (e : M)
    (h_assoc : ∀ a b c : M, comp (comp a b) c = comp a (comp b c))
    (h_id_l : ∀ a : M, comp e a = a)
    (h_id_r : ∀ a : M, comp a e = a)
    (steps : List (M × M × M)) :
    ∀ fPrev : M, chainInvOk comp e steps →
      comp (chainEnd fPrev steps) (composeConjAux comp e fPrev steps) =
      comp (composeChain comp e (chainMaps steps)) fPrev := by
  induction steps with
  | nil =>
    intro fPrev _
    simp [chainEnd, composeConjAux, chainMaps, composeChain, h_id_l, h_id_r]
  | cons hd tl ih =>
    rcases hd with ⟨p, fNext, hNext⟩
    intro fPrev ⟨h_inv, h_tl⟩
    simp only [chainEnd, composeConjAux, chainMaps, composeChain, conjDelta]
    rw [← h_assoc, ih fNext h_tl]
    rw [h_assoc, ← h_assoc fNext hNext (comp p fPrev), h_inv, h_id_l, ← h_assoc]

theorem monoid_conjugation_chain_exact
    {M : Type} (comp : M → M → M) (e : M)
    (h_assoc : ∀ a b c : M, comp (comp a b) c = comp a (comp b c))
    (h_id_l : ∀ a : M, comp e a = a)
    (h_id_r : ∀ a : M, comp a e = a)
    (steps : List (M × M × M))
    (h_ok : chainInvOk comp e steps) :
    comp (chainEnd e steps) (composeConjAux comp e e steps) =
    composeChain comp e (chainMaps steps) := by
  have h := monoid_conjugation_chain_aux comp e h_assoc h_id_l h_id_r steps e h_ok
  rw [h_id_r] at h
  exact h

/-- Centered degree-3 truncated jet F(x) = c1 x + c2 x^2 + c3 x^3 in R[x]/(x^4). -/
structure Jet3 (R : Type) where
  c1 : R
  c2 : R
  c3 : R

def id3 : Jet3 R := ⟨uR, zR, zR⟩

def comp3 (f g : Jet3 R) : Jet3 R :=
  ⟨ f.c1 *ᵣ g.c1,
    (f.c1 *ᵣ g.c2) +ᵣ (f.c2 *ᵣ (g.c1 *ᵣ g.c1)),
    (f.c1 *ᵣ g.c3) +ᵣ (rTwo *ᵣ f.c2 *ᵣ g.c1 *ᵣ g.c2) +ᵣ (f.c3 *ᵣ (g.c1 *ᵣ g.c1 *ᵣ g.c1)) ⟩

theorem jet3_comp_id_left (f : Jet3 R) : comp3 id3 f = f := by
  cases f with
  | mk c1 c2 c3 =>
    unfold comp3 id3
    simp only [CRing.one_mul, r_zero_mul, r_mul_zero, r_add_zero]

theorem jet3_comp_id_right (f : Jet3 R) : comp3 f id3 = f := by
  cases f with
  | mk c1 c2 c3 =>
    unfold comp3 id3
    simp only [r_mul_one, r_mul_zero, CRing.zero_add, r_add_zero]

theorem jet3_comp_assoc (f g h : Jet3 R) :
    comp3 (comp3 f g) h = comp3 f (comp3 g h) := by
  cases f with
  | mk f1 f2 f3 =>
    cases g with
    | mk g1 g2 g3 =>
      cases h with
      | mk h1 h2 h3 =>
        unfold comp3
        congr 1
        · exact CRing.mul_assoc f1 g1 h1
        · have t1 : (f1 *ᵣ g1) *ᵣ h2 = f1 *ᵣ (g1 *ᵣ h2) := CRing.mul_assoc f1 g1 h2
          have t2 : (f1 *ᵣ g2) *ᵣ (h1 *ᵣ h1) = f1 *ᵣ (g2 *ᵣ (h1 *ᵣ h1)) := CRing.mul_assoc f1 g2 (h1 *ᵣ h1)
          have t3 : (f2 *ᵣ (g1 *ᵣ g1)) *ᵣ (h1 *ᵣ h1) = f2 *ᵣ ((g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1)) := by
            have sq : (g1 *ᵣ g1) *ᵣ (h1 *ᵣ h1) = (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) := by
              calc
                (g1 *ᵣ g1) *ᵣ (h1 *ᵣ h1) = g1 *ᵣ (g1 *ᵣ (h1 *ᵣ h1)) := CRing.mul_assoc g1 g1 (h1 *ᵣ h1)
                _ = g1 *ᵣ ((g1 *ᵣ h1) *ᵣ h1) := by rw [← CRing.mul_assoc g1 h1 h1]
                _ = g1 *ᵣ (h1 *ᵣ (g1 *ᵣ h1)) := by rw [CRing.mul_comm (g1 *ᵣ h1) h1]
                _ = (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) := (CRing.mul_assoc g1 h1 (g1 *ᵣ h1)).symm
            rw [CRing.mul_assoc, sq]
          rw [r_right_distrib, CRing.left_distrib, ← CRing.add_assoc, t1, t2, t3]
        · have p1 : (f1 *ᵣ g1) *ᵣ h3 = f1 *ᵣ (g1 *ᵣ h3) := CRing.mul_assoc f1 g1 h3
          have p2 : rTwo *ᵣ (f1 *ᵣ g2) *ᵣ h1 *ᵣ h2 = f1 *ᵣ (rTwo *ᵣ g2 *ᵣ h1 *ᵣ h2) := by
            calc
              rTwo *ᵣ (f1 *ᵣ g2) *ᵣ h1 *ᵣ h2
                  = ((rTwo *ᵣ f1) *ᵣ g2) *ᵣ h1 *ᵣ h2 := by rw [← CRing.mul_assoc rTwo f1 g2]
              _ = ((f1 *ᵣ rTwo) *ᵣ g2) *ᵣ h1 *ᵣ h2 := by rw [CRing.mul_comm rTwo f1]
              _ = (f1 *ᵣ (rTwo *ᵣ g2)) *ᵣ h1 *ᵣ h2 := by rw [CRing.mul_assoc f1 rTwo g2]
              _ = (f1 *ᵣ ((rTwo *ᵣ g2) *ᵣ h1)) *ᵣ h2 := by rw [CRing.mul_assoc f1 (rTwo *ᵣ g2) h1]
              _ = f1 *ᵣ (rTwo *ᵣ g2 *ᵣ h1 *ᵣ h2) := CRing.mul_assoc f1 (rTwo *ᵣ g2 *ᵣ h1) h2
          have p3 : rTwo *ᵣ (f2 *ᵣ (g1 *ᵣ g1)) *ᵣ h1 *ᵣ h2 =
                    rTwo *ᵣ f2 *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h2) := by
            calc
              rTwo *ᵣ (f2 *ᵣ (g1 *ᵣ g1)) *ᵣ h1 *ᵣ h2
                  = ((rTwo *ᵣ f2) *ᵣ (g1 *ᵣ g1)) *ᵣ h1 *ᵣ h2 := by rw [← CRing.mul_assoc rTwo f2 (g1 *ᵣ g1)]
              _ = (rTwo *ᵣ f2) *ᵣ (((g1 *ᵣ g1) *ᵣ h1) *ᵣ h2) := by
                    rw [CRing.mul_assoc (rTwo *ᵣ f2) (g1 *ᵣ g1) h1,
                        CRing.mul_assoc (rTwo *ᵣ f2) ((g1 *ᵣ g1) *ᵣ h1) h2]
              _ = (rTwo *ᵣ f2) *ᵣ ((g1 *ᵣ h1) *ᵣ (g1 *ᵣ h2)) := by
                    have aux : ((g1 *ᵣ g1) *ᵣ h1) *ᵣ h2 = (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h2) := by
                      calc
                        ((g1 *ᵣ g1) *ᵣ h1) *ᵣ h2
                            = (g1 *ᵣ (g1 *ᵣ h1)) *ᵣ h2 := by rw [CRing.mul_assoc g1 g1 h1]
                        _ = ((g1 *ᵣ h1) *ᵣ g1) *ᵣ h2 := by rw [CRing.mul_comm g1 (g1 *ᵣ h1)]
                        _ = (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h2) := CRing.mul_assoc (g1 *ᵣ h1) g1 h2
                    rw [aux]
              _ = rTwo *ᵣ f2 *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h2) :=
                    (CRing.mul_assoc (rTwo *ᵣ f2) (g1 *ᵣ h1) (g1 *ᵣ h2)).symm
          have p4 : (f1 *ᵣ g3) *ᵣ (h1 *ᵣ h1 *ᵣ h1) = f1 *ᵣ (g3 *ᵣ (h1 *ᵣ h1 *ᵣ h1)) :=
            CRing.mul_assoc f1 g3 (h1 *ᵣ h1 *ᵣ h1)
          have p5 : (rTwo *ᵣ f2 *ᵣ g1 *ᵣ g2) *ᵣ (h1 *ᵣ h1 *ᵣ h1) =
                    rTwo *ᵣ f2 *ᵣ (g1 *ᵣ h1) *ᵣ (g2 *ᵣ (h1 *ᵣ h1)) := by
            calc
              (rTwo *ᵣ f2 *ᵣ g1 *ᵣ g2) *ᵣ (h1 *ᵣ h1 *ᵣ h1)
                  = ((rTwo *ᵣ f2) *ᵣ (g1 *ᵣ g2)) *ᵣ (h1 *ᵣ (h1 *ᵣ h1)) := by
                      rw [CRing.mul_assoc (rTwo *ᵣ f2) g1 g2, CRing.mul_assoc h1 h1 h1]
              _ = (rTwo *ᵣ f2) *ᵣ ((g1 *ᵣ g2) *ᵣ (h1 *ᵣ (h1 *ᵣ h1))) :=
                    CRing.mul_assoc (rTwo *ᵣ f2) (g1 *ᵣ g2) (h1 *ᵣ (h1 *ᵣ h1))
              _ = (rTwo *ᵣ f2) *ᵣ ((g1 *ᵣ h1) *ᵣ (g2 *ᵣ (h1 *ᵣ h1))) := by
                    have aux : (g1 *ᵣ g2) *ᵣ (h1 *ᵣ (h1 *ᵣ h1)) = (g1 *ᵣ h1) *ᵣ (g2 *ᵣ (h1 *ᵣ h1)) := by
                      calc
                        (g1 *ᵣ g2) *ᵣ (h1 *ᵣ (h1 *ᵣ h1))
                            = g1 *ᵣ (g2 *ᵣ (h1 *ᵣ (h1 *ᵣ h1))) := CRing.mul_assoc g1 g2 (h1 *ᵣ (h1 *ᵣ h1))
                        _ = g1 *ᵣ ((g2 *ᵣ h1) *ᵣ (h1 *ᵣ h1)) := by rw [← CRing.mul_assoc g2 h1 (h1 *ᵣ h1)]
                        _ = g1 *ᵣ ((h1 *ᵣ g2) *ᵣ (h1 *ᵣ h1)) := by rw [CRing.mul_comm g2 h1]
                        _ = g1 *ᵣ (h1 *ᵣ (g2 *ᵣ (h1 *ᵣ h1))) := by rw [CRing.mul_assoc h1 g2 (h1 *ᵣ h1)]
                        _ = (g1 *ᵣ h1) *ᵣ (g2 *ᵣ (h1 *ᵣ h1)) := (CRing.mul_assoc g1 h1 (g2 *ᵣ (h1 *ᵣ h1))).symm
                    rw [aux]
              _ = rTwo *ᵣ f2 *ᵣ (g1 *ᵣ h1) *ᵣ (g2 *ᵣ (h1 *ᵣ h1)) :=
                    (CRing.mul_assoc (rTwo *ᵣ f2) (g1 *ᵣ h1) (g2 *ᵣ (h1 *ᵣ h1))).symm
          have p6 : (f3 *ᵣ (g1 *ᵣ g1 *ᵣ g1)) *ᵣ (h1 *ᵣ h1 *ᵣ h1) =
                    f3 *ᵣ ((g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1)) := by
            have cub : (g1 *ᵣ g1 *ᵣ g1) *ᵣ (h1 *ᵣ h1 *ᵣ h1) =
                       (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) := by
              have sq : (g1 *ᵣ g1) *ᵣ (h1 *ᵣ h1) = (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) := by
                calc
                  (g1 *ᵣ g1) *ᵣ (h1 *ᵣ h1) = g1 *ᵣ (g1 *ᵣ (h1 *ᵣ h1)) := CRing.mul_assoc g1 g1 (h1 *ᵣ h1)
                  _ = g1 *ᵣ ((g1 *ᵣ h1) *ᵣ h1) := by rw [← CRing.mul_assoc g1 h1 h1]
                  _ = g1 *ᵣ (h1 *ᵣ (g1 *ᵣ h1)) := by rw [CRing.mul_comm (g1 *ᵣ h1) h1]
                  _ = (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) := (CRing.mul_assoc g1 h1 (g1 *ᵣ h1)).symm
              calc
                ((g1 *ᵣ g1) *ᵣ g1) *ᵣ ((h1 *ᵣ h1) *ᵣ h1)
                    = (g1 *ᵣ g1) *ᵣ (g1 *ᵣ ((h1 *ᵣ h1) *ᵣ h1)) := CRing.mul_assoc (g1 *ᵣ g1) g1 ((h1 *ᵣ h1) *ᵣ h1)
                _ = (g1 *ᵣ g1) *ᵣ ((g1 *ᵣ (h1 *ᵣ h1)) *ᵣ h1) := by rw [← CRing.mul_assoc g1 (h1 *ᵣ h1) h1]
                _ = (g1 *ᵣ g1) *ᵣ (((h1 *ᵣ h1) *ᵣ g1) *ᵣ h1) := by rw [CRing.mul_comm g1 (h1 *ᵣ h1)]
                _ = (g1 *ᵣ g1) *ᵣ ((h1 *ᵣ h1) *ᵣ (g1 *ᵣ h1)) := by rw [CRing.mul_assoc (h1 *ᵣ h1) g1 h1]
                _ = ((g1 *ᵣ g1) *ᵣ (h1 *ᵣ h1)) *ᵣ (g1 *ᵣ h1) := (CRing.mul_assoc (g1 *ᵣ g1) (h1 *ᵣ h1) (g1 *ᵣ h1)).symm
                _ = (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) := by rw [sq]
            rw [CRing.mul_assoc, cub]
          have lhs_exp :
              ((f1 *ᵣ g1) *ᵣ h3) +ᵣ (rTwo *ᵣ ((f1 *ᵣ g2) +ᵣ (f2 *ᵣ (g1 *ᵣ g1))) *ᵣ h1 *ᵣ h2) +ᵣ
              (((f1 *ᵣ g3) +ᵣ (rTwo *ᵣ f2 *ᵣ g1 *ᵣ g2) +ᵣ (f3 *ᵣ (g1 *ᵣ g1 *ᵣ g1))) *ᵣ (h1 *ᵣ h1 *ᵣ h1))
              = (f1 *ᵣ (g1 *ᵣ h3)) +ᵣ (f1 *ᵣ (rTwo *ᵣ g2 *ᵣ h1 *ᵣ h2)) +ᵣ (f1 *ᵣ (g3 *ᵣ (h1 *ᵣ h1 *ᵣ h1)))
                +ᵣ ((rTwo *ᵣ f2 *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h2)) +ᵣ (rTwo *ᵣ f2 *ᵣ (g1 *ᵣ h1) *ᵣ (g2 *ᵣ (h1 *ᵣ h1))))
                +ᵣ (f3 *ᵣ ((g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1))) := by
            rw [CRing.left_distrib rTwo (f1 *ᵣ g2) (f2 *ᵣ (g1 *ᵣ g1)),
                r_right_distrib, r_right_distrib,
                r_right_distrib, r_right_distrib,
                p1, p2, p3, p4, p5, p6]
            generalize (f1 *ᵣ (g1 *ᵣ h3)) = A
            generalize (f1 *ᵣ (rTwo *ᵣ g2 *ᵣ h1 *ᵣ h2)) = B
            generalize (rTwo *ᵣ f2 *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h2)) = C
            generalize (f1 *ᵣ (g3 *ᵣ (h1 *ᵣ h1 *ᵣ h1))) = D
            generalize (rTwo *ᵣ f2 *ᵣ (g1 *ᵣ h1) *ᵣ (g2 *ᵣ (h1 *ᵣ h1))) = E
            generalize (f3 *ᵣ ((g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1) *ᵣ (g1 *ᵣ h1))) = F
            calc
              (A +ᵣ (B +ᵣ C)) +ᵣ ((D +ᵣ E) +ᵣ F)
                  = ((A +ᵣ B) +ᵣ C) +ᵣ ((D +ᵣ E) +ᵣ F) := by rw [CRing.add_assoc A B C]
              _ = (((A +ᵣ B) +ᵣ C) +ᵣ (D +ᵣ E)) +ᵣ F := (CRing.add_assoc ((A +ᵣ B) +ᵣ C) (D +ᵣ E) F).symm
              _ = (((A +ᵣ B) +ᵣ (C +ᵣ D)) +ᵣ E) +ᵣ F := by
                    rw [CRing.add_assoc (A +ᵣ B) C (D +ᵣ E), ← CRing.add_assoc C D E,
                        ← CRing.add_assoc (A +ᵣ B) (C +ᵣ D) E]
              _ = (((A +ᵣ B) +ᵣ (D +ᵣ C)) +ᵣ E) +ᵣ F := by rw [CRing.add_comm C D]
              _ = ((((A +ᵣ B) +ᵣ D) +ᵣ C) +ᵣ E) +ᵣ F := by rw [CRing.add_assoc (A +ᵣ B) D C]
              _ = (((A +ᵣ B) +ᵣ D) +ᵣ (C +ᵣ E)) +ᵣ F := by rw [CRing.add_assoc ((A +ᵣ B) +ᵣ D) C E]
          rw [lhs_exp, ← CRing.left_distrib, ← CRing.left_distrib, ← CRing.left_distrib]

/-- Closed-form degree-3 inverse of unipotent jet G(x) = x + g2 x^2 + g3 x^3. -/
def unipotentInv3 (g2 g3 : R) : Jet3 R :=
  ⟨uR, -ᵣg2, (rTwo *ᵣ g2 *ᵣ g2) +ᵣ (-ᵣg3)⟩

theorem jet3_unipotent_inv_left (g2 g3 : R) :
    comp3 (unipotentInv3 g2 g3) ⟨uR, g2, g3⟩ = id3 := by
  unfold comp3 unipotentInv3 id3
  congr 1
  · exact CRing.one_mul uR
  · rw [CRing.one_mul, CRing.one_mul, r_mul_one, r_add_right_neg]
  · rw [CRing.one_mul, CRing.one_mul, r_mul_one, r_mul_one, r_mul_one, r_mul_neg, r_neg_mul]
    calc
      g3 +ᵣ (-ᵣ(rTwo *ᵣ g2 *ᵣ g2)) +ᵣ ((rTwo *ᵣ g2 *ᵣ g2) +ᵣ (-ᵣg3))
          = g3 +ᵣ ((-ᵣ(rTwo *ᵣ g2 *ᵣ g2)) +ᵣ ((rTwo *ᵣ g2 *ᵣ g2) +ᵣ (-ᵣg3))) :=
              CRing.add_assoc g3 (-ᵣ(rTwo *ᵣ g2 *ᵣ g2)) ((rTwo *ᵣ g2 *ᵣ g2) +ᵣ (-ᵣg3))
      _ = g3 +ᵣ (((-ᵣ(rTwo *ᵣ g2 *ᵣ g2)) +ᵣ (rTwo *ᵣ g2 *ᵣ g2)) +ᵣ (-ᵣg3)) := by
              rw [← CRing.add_assoc (-ᵣ(rTwo *ᵣ g2 *ᵣ g2)) (rTwo *ᵣ g2 *ᵣ g2) (-ᵣg3)]
      _ = g3 +ᵣ (zR +ᵣ (-ᵣg3)) := by rw [CRing.add_left_neg]
      _ = g3 +ᵣ (-ᵣg3) := by rw [CRing.zero_add]
      _ = zR := r_add_right_neg g3

theorem jet3_unipotent_inv_right (g2 g3 : R) :
    comp3 ⟨uR, g2, g3⟩ (unipotentInv3 g2 g3) = id3 := by
  unfold comp3 unipotentInv3 id3
  congr 1
  · exact CRing.one_mul uR
  · rw [CRing.one_mul, CRing.one_mul, r_mul_one, CRing.add_left_neg]
  · rw [CRing.one_mul, CRing.one_mul, r_mul_one, r_mul_one, r_mul_one, r_mul_neg]
    calc
      ((rTwo *ᵣ g2 *ᵣ g2) +ᵣ (-ᵣg3)) +ᵣ (-ᵣ(rTwo *ᵣ g2 *ᵣ g2)) +ᵣ g3
          = (((-ᵣg3) +ᵣ (rTwo *ᵣ g2 *ᵣ g2)) +ᵣ (-ᵣ(rTwo *ᵣ g2 *ᵣ g2))) +ᵣ g3 := by
              rw [CRing.add_comm (rTwo *ᵣ g2 *ᵣ g2) (-ᵣg3)]
      _ = ((-ᵣg3) +ᵣ ((rTwo *ᵣ g2 *ᵣ g2) +ᵣ (-ᵣ(rTwo *ᵣ g2 *ᵣ g2)))) +ᵣ g3 := by
              rw [CRing.add_assoc (-ᵣg3) (rTwo *ᵣ g2 *ᵣ g2) (-ᵣ(rTwo *ᵣ g2 *ᵣ g2))]
      _ = ((-ᵣg3) +ᵣ zR) +ᵣ g3 := by rw [r_add_right_neg]
      _ = (-ᵣg3) +ᵣ g3 := by rw [r_add_zero]
      _ = zR := CRing.add_left_neg g3

def linJet3 (L : R) : Jet3 R := ⟨L, zR, zR⟩

def generalInv3 (L : R) (g : Jet3 R) : Jet3 R :=
  comp3 (unipotentInv3 (L *ᵣ g.c2) (L *ᵣ g.c3)) (linJet3 L)

theorem jet3_general_inv_left (L : R) (g : Jet3 R) (hLa : L *ᵣ g.c1 = uR) :
    comp3 (generalInv3 L g) g = id3 := by
  unfold generalInv3
  rw [jet3_comp_assoc]
  have hLg : comp3 (linJet3 L) g = ⟨uR, L *ᵣ g.c2, L *ᵣ g.c3⟩ := by
    cases g with
    | mk a b c =>
      unfold comp3 linJet3
      simp only [r_zero_mul, r_mul_zero, r_add_zero, hLa]
  rw [hLg]
  exact jet3_unipotent_inv_left (L *ᵣ g.c2) (L *ᵣ g.c3)

theorem jet3_general_inv_right (L : R) (g : Jet3 R) (hLa : L *ᵣ g.c1 = uR) :
    comp3 g (generalInv3 L g) = id3 := by
  have haL : g.c1 *ᵣ L = uR := by rw [CRing.mul_comm, hLa]
  have h1 : comp3 (linJet3 L) (comp3 g (generalInv3 L g)) = linJet3 L := by
    rw [← jet3_comp_assoc]
    have hLg : comp3 (linJet3 L) g = ⟨uR, L *ᵣ g.c2, L *ᵣ g.c3⟩ := by
      cases g with
      | mk a b c =>
        unfold comp3 linJet3
        simp only [r_zero_mul, r_mul_zero, r_add_zero, hLa]
    unfold generalInv3
    rw [← jet3_comp_assoc, hLg, jet3_unipotent_inv_right, jet3_comp_id_left]
  have h2 : comp3 (linJet3 g.c1) (linJet3 L) = id3 := by
    unfold comp3 linJet3 id3
    simp only [r_zero_mul, r_mul_zero, r_add_zero, haL]
  calc
    comp3 g (generalInv3 L g)
        = comp3 id3 (comp3 g (generalInv3 L g)) := (jet3_comp_id_left _).symm
    _ = comp3 (comp3 (linJet3 g.c1) (linJet3 L)) (comp3 g (generalInv3 L g)) := by rw [h2]
    _ = comp3 (linJet3 g.c1) (comp3 (linJet3 L) (comp3 g (generalInv3 L g))) := jet3_comp_assoc _ _ _
    _ = comp3 (linJet3 g.c1) (linJet3 L) := by rw [h1]
    _ = id3 := h2

theorem jet3_conjugation_chain_exact
    (steps : List (Jet3 R × Jet3 R × Jet3 R))
    (h_ok : chainInvOk comp3 id3 steps) :
    comp3 (chainEnd id3 steps) (composeConjAux comp3 id3 id3 steps) =
    composeChain comp3 id3 (chainMaps steps) :=
  monoid_conjugation_chain_exact comp3 id3 jet3_comp_assoc jet3_comp_id_left jet3_comp_id_right steps h_ok

/-- Exact cancellation-free cubic normal-form identity (butterfly-III anti-wrapping identity):
    When N(w) = w + q2 w^2 removes the quadratic term of S(z) = lam z + f2 z^2 + f3 z^3
    via f2 + lam q2 = q2 lam^2, the conjugated map W o_3 S o_3 N (W = N^{-1}) equals
    lam w + 0 w^2 + (f3 + 2 f2 q2) w^3 identically in R[w]/(w^4). -/
theorem nf_cubic_cancellation_free_exact
    (lam f2 f3 q2 : R)
    (h_hom : f2 +ᵣ (lam *ᵣ q2) = q2 *ᵣ (lam *ᵣ lam)) :
    comp3 (unipotentInv3 q2 zR) (comp3 ⟨lam, f2, f3⟩ ⟨uR, q2, zR⟩) =
    ⟨lam, zR, f3 +ᵣ (rTwo *ᵣ f2 *ᵣ q2)⟩ := by
  have hSN : comp3 ⟨lam, f2, f3⟩ ⟨uR, q2, zR⟩ =
      ⟨lam, q2 *ᵣ (lam *ᵣ lam), (rTwo *ᵣ f2 *ᵣ q2) +ᵣ f3⟩ := by
    unfold comp3
    congr 1
    · exact r_mul_one lam
    · rw [CRing.one_mul, r_mul_one, CRing.add_comm, h_hom]
    · rw [r_mul_zero, CRing.zero_add, r_mul_one, r_mul_one, r_mul_one, r_mul_one]
  rw [hSN]
  unfold comp3 unipotentInv3
  dsimp only
  congr 1
  · exact CRing.one_mul lam
  · rw [CRing.one_mul, r_neg_mul, r_add_right_neg]
  · rw [CRing.one_mul, r_neg_zero, r_add_zero, r_mul_neg, r_neg_mul, r_neg_mul]
    have h_cancel : rTwo *ᵣ q2 *ᵣ lam *ᵣ (q2 *ᵣ (lam *ᵣ lam)) =
                    (rTwo *ᵣ q2 *ᵣ q2) *ᵣ (lam *ᵣ lam *ᵣ lam) := by
      calc
        rTwo *ᵣ q2 *ᵣ lam *ᵣ (q2 *ᵣ (lam *ᵣ lam))
            = (rTwo *ᵣ q2) *ᵣ (lam *ᵣ (q2 *ᵣ (lam *ᵣ lam))) :=
                CRing.mul_assoc (rTwo *ᵣ q2) lam (q2 *ᵣ (lam *ᵣ lam))
        _ = (rTwo *ᵣ q2) *ᵣ ((lam *ᵣ q2) *ᵣ (lam *ᵣ lam)) := by
                rw [← CRing.mul_assoc lam q2 (lam *ᵣ lam)]
        _ = (rTwo *ᵣ q2) *ᵣ ((q2 *ᵣ lam) *ᵣ (lam *ᵣ lam)) := by
                rw [CRing.mul_comm lam q2]
        _ = (rTwo *ᵣ q2) *ᵣ (q2 *ᵣ (lam *ᵣ (lam *ᵣ lam))) := by
                rw [CRing.mul_assoc q2 lam (lam *ᵣ lam)]
        _ = (rTwo *ᵣ q2 *ᵣ q2) *ᵣ (lam *ᵣ (lam *ᵣ lam)) :=
                (CRing.mul_assoc (rTwo *ᵣ q2) q2 (lam *ᵣ (lam *ᵣ lam))).symm
        _ = (rTwo *ᵣ q2 *ᵣ q2) *ᵣ (lam *ᵣ lam *ᵣ lam) := by
                rw [← CRing.mul_assoc lam lam lam]
    rw [h_cancel, CRing.add_assoc, CRing.add_left_neg, r_add_zero, CRing.add_comm]

end CRingLemmas

instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

-- ============================================================================
-- Section 2: Exact Rational Arithmetic Q & Symplectic Monodromy Stability
-- ============================================================================

/-- Exact unnormalized rational num / den with Int denominator (valid whenever 0 < den). -/
structure Q where
  num : Int
  den : Int
  deriving DecidableEq

def qValid (x : Q) : Prop := 0 < x.den
def qLe (x y : Q) : Prop := x.num * y.den ≤ y.num * x.den
def qLt (x y : Q) : Prop := x.num * y.den < y.num * x.den
def qEq (x y : Q) : Prop := x.num * y.den = y.num * x.den

instance (x y : Q) : Decidable (qLe x y) := inferInstanceAs (Decidable (_ ≤ _))
instance (x y : Q) : Decidable (qLt x y) := inferInstanceAs (Decidable (_ < _))
instance (x y : Q) : Decidable (qEq x y) := inferInstanceAs (Decidable (_ = _))
instance (x : Q) : Decidable (qValid x) := inferInstanceAs (Decidable (0 < _))

def qZero : Q := Q.mk 0 1
def qOne : Q := Q.mk 1 1
def qNegOne : Q := Q.mk (-1) 1
def qTwo : Q := Q.mk 2 1
def qNegTwo : Q := Q.mk (-2) 1

def qAdd (x y : Q) : Q :=
  Q.mk (x.num * y.den + y.num * x.den) (x.den * y.den)

def qSub (x y : Q) : Q :=
  Q.mk (x.num * y.den - y.num * x.den) (x.den * y.den)

def qMul (x y : Q) : Q :=
  Q.mk (x.num * y.num) (x.den * y.den)

def qMax (x y : Q) : Q := if qLe x y then y else x
def qMin (x y : Q) : Q := if qLe x y then x else y
def qMax3 (a b c : Q) : Q := qMax (qMax a b) c
def qMin3 (a b c : Q) : Q := qMin (qMin a b) c

theorem int_mul_le_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hgt : b < a
  · have : 0 < (a - b) * c := Int.mul_pos (by omega) hc
    have hsub : (a - b) * c = a * c - b * c := Int.sub_mul a b c
    omega
  · omega

theorem int_mul_lt_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hge : b ≤ a
  · have : 0 ≤ (a - b) * c := Int.mul_nonneg (by omega) (by omega)
    have hsub : (a - b) * c = a * c - b * c := Int.sub_mul a b c
    omega
  · omega

theorem qLe_refl (x : Q) : qLe x x := Int.le_refl _

theorem qLe_trans {x y z : Q} (hx : qValid x) (hy : qValid y) (hz : qValid z)
    (hxy : qLe x y) (hyz : qLe y z) : qLe x z := by
  unfold qLe qValid at *
  have h1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
    Int.mul_le_mul_of_nonneg_right hxy (by omega)
  have h2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
    Int.mul_le_mul_of_nonneg_right hyz (by omega)
  have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den, ← Int.mul_assoc]
  have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
    rw [Int.mul_assoc, Int.mul_comm x.den, ← Int.mul_assoc]
  have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den, ← Int.mul_assoc]
  rw [e1, e2] at h1
  rw [e3] at h2
  exact int_mul_le_cancel_pos hy (Int.le_trans h1 h2)

theorem qLt_of_qLt_of_qLe {x y z : Q} (hx : qValid x) (hy : qValid y) (hz : qValid z)
    (hxy : qLt x y) (hyz : qLe y z) : qLt x z := by
  unfold qLt qLe qValid at *
  have h1 : (x.num * y.den) * z.den < (y.num * x.den) * z.den := by
    have hpos : 0 < (y.num * x.den - x.num * y.den) * z.den :=
      Int.mul_pos (by omega) hz
    have hsub := Int.sub_mul (y.num * x.den) (x.num * y.den) z.den
    omega
  have h2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
    Int.mul_le_mul_of_nonneg_right hyz (by omega)
  have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den, ← Int.mul_assoc]
  have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
    rw [Int.mul_assoc, Int.mul_comm x.den, ← Int.mul_assoc]
  have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den, ← Int.mul_assoc]
  rw [e1, e2] at h1
  rw [e3] at h2
  exact int_mul_lt_cancel_pos hy (Int.lt_of_lt_of_le h1 h2)

theorem qLt_of_qLe_of_qLt {x y z : Q} (hx : qValid x) (hy : qValid y) (hz : qValid z)
    (hxy : qLe x y) (hyz : qLt y z) : qLt x z := by
  unfold qLt qLe qValid at *
  have h1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
    Int.mul_le_mul_of_nonneg_right hxy (by omega)
  have h2 : (y.num * z.den) * x.den < (z.num * y.den) * x.den := by
    have hpos : 0 < (z.num * y.den - y.num * z.den) * x.den :=
      Int.mul_pos (by omega) hx
    have hsub := Int.sub_mul (z.num * y.den) (y.num * z.den) x.den
    omega
  have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den, ← Int.mul_assoc]
  have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
    rw [Int.mul_assoc, Int.mul_comm x.den, ← Int.mul_assoc]
  have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by
    rw [Int.mul_assoc, Int.mul_comm y.den, ← Int.mul_assoc]
  rw [e1, e2] at h1
  rw [e3] at h2
  exact int_mul_lt_cancel_pos hy (Int.lt_of_le_of_lt h1 h2)

theorem qMax_valid {x y : Q} (hx : qValid x) (hy : qValid y) : qValid (qMax x y) := by
  unfold qMax; split <;> assumption

theorem qMin_valid {x y : Q} (hx : qValid x) (hy : qValid y) : qValid (qMin x y) := by
  unfold qMin; split <;> assumption

theorem qLe_qMax_left (x y : Q) : qLe x (qMax x y) := by
  unfold qMax
  split
  · assumption
  · exact qLe_refl x

theorem qLe_qMax_right (x y : Q) : qLe y (qMax x y) := by
  unfold qMax
  split
  · exact qLe_refl y
  · rename_i h; unfold qLe at *; omega

theorem qMax_le {x y z : Q} (hx : qLe x z) (hy : qLe y z) : qLe (qMax x y) z := by
  unfold qMax; split <;> assumption

theorem qMin_le_left (x y : Q) : qLe (qMin x y) x := by
  unfold qMin
  split
  · exact qLe_refl x
  · rename_i h; unfold qLe at *; omega

theorem qMin_le_right (x y : Q) : qLe (qMin x y) y := by
  unfold qMin
  split
  · assumption
  · exact qLe_refl y

theorem le_qMin {x y z : Q} (hx : qLe z x) (hy : qLe z y) : qLe z (qMin x y) := by
  unfold qMin; split <;> assumption

/-- Symplectic 4D reduced quadratic q(u) = (u - u1)(u - u2) = u^2 - a1 u + (a2 - 2)
    in cleared-denominator integer scale D > 0 (u1 = p1/D = 2 c1, u2 = p2/D = 2 c2). -/
def redPolyScaled (D p1 p2 u : Int) : Int :=
  (u * D - p1) * (u * D - p2)

theorem symplectic_reduced_poly_factor (D p1 p2 u : Int) :
    redPolyScaled D p1 p2 u =
      (u * D) * (u * D) - (p1 + p2) * (u * D) + p1 * p2
    ∧ (p1 + p2) * (p1 + p2) - 4 * (p1 * p2) = (p1 - p2) * (p1 - p2) := by
  unfold redPolyScaled
  constructor
  · have h1 := Int.sub_mul (u * D) p1 (u * D - p2)
    have h2 := Int.mul_sub (u * D) (u * D) p2
    have h3 := Int.mul_sub p1 (u * D) p2
    have h4 := Int.add_mul p1 p2 (u * D)
    have h5 : (u * D) * p2 = p2 * (u * D) := Int.mul_comm _ _
    omega
  · have h1 := Int.add_mul p1 p2 (p1 + p2)
    have h2 := Int.mul_add p1 p1 p2
    have h3 := Int.mul_add p2 p1 p2
    have h4 := Int.sub_mul p1 p2 (p1 - p2)
    have h5 := Int.mul_sub p1 p1 p2
    have h6 := Int.mul_sub p2 p1 p2
    have h7 : p2 * p1 = p1 * p2 := Int.mul_comm _ _
    omega

/-- All-quantified symplectic ellipticity theorem (forward direction):
    If u1 = 2 c1 = p1 / D in (-2, 2) with 1 - c1 = (2D - p1)/(2D) > 0,
    u2 = 2 c2 = p2 / D in (-2, 2), and u1 != u2, then:
      (1) 4D^2 - p1^2 > 0 and 4D^2 - p2^2 > 0 (strictly elliptic eigenvalues on unit circle),
      (2) q(2) > 0 and q(-2) > 0,
      (3) discriminant (p1 - p2)^2 > 0, and
      (4) reduced trace satisfies -4D < p1 + p2 < 4D. -/
theorem symplectic_elliptic_implies_unit_circle
    (D p1 p2 : Int)
    (h1_lo : -2 * D < p1) (h1_hi : 0 < 2 * D - p1)
    (h2_lo : -2 * D < p2) (h2_hi : p2 < 2 * D)
    (h_sep : p1 ≠ p2) :
    0 < (2 * D - p1) * (2 * D + p1)
    ∧ 0 < (2 * D - p2) * (2 * D + p2)
    ∧ 0 < redPolyScaled D p1 p2 2
    ∧ 0 < redPolyScaled D p1 p2 (-2)
    ∧ 0 < (p1 - p2) * (p1 - p2)
    ∧ (-4 * D < p1 + p2 ∧ p1 + p2 < 4 * D) := by
  have h1p : 0 < 2 * D + p1 := by omega
  have h2m : 0 < 2 * D - p2 := by omega
  have h2p : 0 < 2 * D + p2 := by omega
  refine ⟨Int.mul_pos h1_hi h1p, Int.mul_pos h2m h2p, ?_, ?_, ?_, ⟨by omega, by omega⟩⟩
  · unfold redPolyScaled
    exact Int.mul_pos (by omega) (by omega)
  · unfold redPolyScaled
    have a1 : (-2) * D - p1 < 0 := by omega
    have a2 : (-2) * D - p2 < 0 := by omega
    have hpos : 0 < (-((-2) * D - p1)) * (-((-2) * D - p2)) := Int.mul_pos (by omega) (by omega)
    have hneg : (-((-2) * D - p1)) * (-((-2) * D - p2)) = ((-2) * D - p1) * ((-2) * D - p2) :=
      Int.neg_mul_neg _ _
    omega
  · by_cases hlt : p2 < p1
    · exact Int.mul_pos (by omega) (by omega)
    · have hgt : p1 < p2 := by omega
      have hpos : 0 < (-(p1 - p2)) * (-(p1 - p2)) := Int.mul_pos (by omega) (by omega)
      have hneg := Int.neg_mul_neg (p1 - p2) (p1 - p2)
      omega

/-- All-quantified converse justifying `nf.py` 4-gate ellipticity check:
    If q(2) > 0, q(-2) > 0, and -4D < p1 + p2 < 4D, then BOTH u1 and u2 lie strictly in (-2, 2). -/
theorem symplectic_elliptic_converse
    (D p1 p2 : Int)
    (hq2 : 0 < redPolyScaled D p1 p2 2)
    (hqm2 : 0 < redPolyScaled D p1 p2 (-2))
    (htr_lo : -4 * D < p1 + p2)
    (htr_hi : p1 + p2 < 4 * D) :
    (-2 * D < p1 ∧ p1 < 2 * D) ∧ (-2 * D < p2 ∧ p2 < 2 * D) := by
  unfold redPolyScaled at hq2 hqm2
  have hpos_both : ∀ a b : Int, 0 < a * b → 0 < a + b → 0 < a ∧ 0 < b := by
    intro a b hab hsum
    by_cases ha : a ≤ 0
    · by_cases hb : b ≤ 0
      · omega
      · have hle : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg ha (by omega)
        omega
    · by_cases hb : b ≤ 0
      · have hle : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hb
        omega
      · exact ⟨by omega, by omega⟩
  have ⟨h1_hi, h2_hi⟩ := hpos_both (2 * D - p1) (2 * D - p2) hq2 (by omega)
  have hqm2' : 0 < (2 * D + p1) * (2 * D + p2) := by
    have eq1 : (-2) * D - p1 = -(2 * D + p1) := by omega
    have eq2 : (-2) * D - p2 = -(2 * D + p2) := by omega
    rw [eq1, eq2, Int.neg_mul_neg] at hqm2
    exact hqm2
  have ⟨h1_lo, h2_lo⟩ := hpos_both (2 * D + p1) (2 * D + p2) hqm2' (by omega)
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Strict gap 1 - c1 > 0 and 1 + c1 > 0 excludes parabolic tangency c1 = 1 or c1 = -1. -/
theorem symplectic_parabolic_excluded_of_gap_pos
    (D p1 : Int) (h_pos : 0 < 2 * D - p1) (h_neg : 0 < 2 * D + p1) :
    p1 ≠ 2 * D ∧ p1 ≠ -2 * D := by
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- Section 3: Exact Rational Dual- & Triple-Interval Overlap & Sign Separation
-- ============================================================================

structure QInterval where
  lo : Q
  hi : Q

def ivValid (I : QInterval) : Prop := qValid I.lo ∧ qValid I.hi ∧ qLe I.lo I.hi
def ivContains (I : QInterval) (x : Q) : Prop := qLe I.lo x ∧ qLe x I.hi

theorem qZero_valid : qValid qZero := by
  decide

/-- All-quantified dual-coordinate interval intersection & positive sign separation theorem. -/
theorem dual_interval_overlap_sign_pos
    (I1 I2 : QInterval) (x : Q)
    (h1 : ivValid I1) (h2 : ivValid I2) (hx : qValid x)
    (h_nonempty : qLe (qMax I1.lo I2.lo) (qMin I1.hi I2.hi))
    (h_pos : qLt qZero (qMax I1.lo I2.lo))
    (hx1 : ivContains I1 x) (hx2 : ivContains I2 x) :
    qLe (qMax I1.lo I2.lo) x ∧ qLe x (qMin I1.hi I2.hi) ∧ qLt qZero x ∧ ¬ qEq x qZero := by
  have ha : qLe (qMax I1.lo I2.lo) x := qMax_le hx1.1 hx2.1
  have hb : qLe x (qMin I1.hi I2.hi) := le_qMin hx1.2 hx2.2
  have hva : qValid (qMax I1.lo I2.lo) := qMax_valid h1.1 h2.1
  have hgt : qLt qZero x := qLt_of_qLt_of_qLe qZero_valid hva hx h_pos ha
  have hne : ¬ qEq x qZero := by
    intro heq
    unfold qLt qZero at hgt
    unfold qEq qZero at heq
    dsimp only at hgt heq
    omega
  have _ := h_nonempty
  exact ⟨ha, hb, hgt, hne⟩

/-- All-quantified dual-coordinate interval intersection & negative sign separation theorem. -/
theorem dual_interval_overlap_sign_neg
    (I1 I2 : QInterval) (x : Q)
    (h1 : ivValid I1) (h2 : ivValid I2) (hx : qValid x)
    (h_nonempty : qLe (qMax I1.lo I2.lo) (qMin I1.hi I2.hi))
    (h_neg : qLt (qMin I1.hi I2.hi) qZero)
    (hx1 : ivContains I1 x) (hx2 : ivContains I2 x) :
    qLe (qMax I1.lo I2.lo) x ∧ qLe x (qMin I1.hi I2.hi) ∧ qLt x qZero ∧ ¬ qEq x qZero := by
  have ha : qLe (qMax I1.lo I2.lo) x := qMax_le hx1.1 hx2.1
  have hb : qLe x (qMin I1.hi I2.hi) := le_qMin hx1.2 hx2.2
  have hvb : qValid (qMin I1.hi I2.hi) := qMin_valid h1.2.1 h2.2.1
  have hlt : qLt x qZero := qLt_of_qLe_of_qLt hx hvb qZero_valid hb h_neg
  have hne : ¬ qEq x qZero := by
    intro heq
    unfold qLt qZero at hlt
    unfold qEq qZero at heq
    dsimp only at hlt heq
    omega
  have _ := h_nonempty
  exact ⟨ha, hb, hlt, hne⟩

/-- All-quantified triple-coordinate interval intersection & positive sign separation theorem
    (Engine 1 Whittaker Arb ∩ check2 mpmath.iv ∩ Engine 2 Cartesian Darboux Arb). -/
theorem triple_interval_overlap_sign_pos
    (I1 I2 I3 : QInterval) (x : Q)
    (h1 : ivValid I1) (h2 : ivValid I2) (h3 : ivValid I3) (hx : qValid x)
    (h_nonempty : qLe (qMax3 I1.lo I2.lo I3.lo) (qMin3 I1.hi I2.hi I3.hi))
    (h_pos : qLt qZero (qMax3 I1.lo I2.lo I3.lo))
    (hx1 : ivContains I1 x) (hx2 : ivContains I2 x) (hx3 : ivContains I3 x) :
    qLe (qMax3 I1.lo I2.lo I3.lo) x ∧ qLe x (qMin3 I1.hi I2.hi I3.hi) ∧ qLt qZero x ∧ ¬ qEq x qZero := by
  have ha : qLe (qMax3 I1.lo I2.lo I3.lo) x := qMax_le (qMax_le hx1.1 hx2.1) hx3.1
  have hb : qLe x (qMin3 I1.hi I2.hi I3.hi) := le_qMin (le_qMin hx1.2 hx2.2) hx3.2
  have hva : qValid (qMax3 I1.lo I2.lo I3.lo) := qMax_valid (qMax_valid h1.1 h2.1) h3.1
  have hgt : qLt qZero x := qLt_of_qLt_of_qLe qZero_valid hva hx h_pos ha
  have hne : ¬ qEq x qZero := by
    intro heq
    unfold qLt qZero at hgt
    unfold qEq qZero at heq
    dsimp only at hgt heq
    omega
  have _ := h_nonempty
  exact ⟨ha, hb, hgt, hne⟩

/-- All-quantified triple-coordinate interval intersection & negative sign separation theorem. -/
theorem triple_interval_overlap_sign_neg
    (I1 I2 I3 : QInterval) (x : Q)
    (h1 : ivValid I1) (h2 : ivValid I2) (h3 : ivValid I3) (hx : qValid x)
    (h_nonempty : qLe (qMax3 I1.lo I2.lo I3.lo) (qMin3 I1.hi I2.hi I3.hi))
    (h_neg : qLt (qMin3 I1.hi I2.hi I3.hi) qZero)
    (hx1 : ivContains I1 x) (hx2 : ivContains I2 x) (hx3 : ivContains I3 x) :
    qLe (qMax3 I1.lo I2.lo I3.lo) x ∧ qLe x (qMin3 I1.hi I2.hi I3.hi) ∧ qLt x qZero ∧ ¬ qEq x qZero := by
  have ha : qLe (qMax3 I1.lo I2.lo I3.lo) x := qMax_le (qMax_le hx1.1 hx2.1) hx3.1
  have hb : qLe x (qMin3 I1.hi I2.hi I3.hi) := le_qMin (le_qMin hx1.2 hx2.2) hx3.2
  have hvb : qValid (qMin3 I1.hi I2.hi I3.hi) := qMin_valid (qMin_valid h1.2.1 h2.2.1) h3.2.1
  have hlt : qLt x qZero := qLt_of_qLe_of_qLt hx hvb qZero_valid hb h_neg
  have hne : ¬ qEq x qZero := by
    intro heq
    unfold qLt qZero at hlt
    unfold qEq qZero at heq
    dsimp only at hlt heq
    omega
  have _ := h_nonempty
  exact ⟨ha, hb, hlt, hne⟩

/-- Triple intersection is contained inside every individual enclosing interval (width narrowing). -/
theorem triple_interval_narrowing (I1 I2 I3 : QInterval)
    (h1 : ivValid I1) (h2 : ivValid I2) (h3 : ivValid I3) :
    qLe I1.lo (qMax3 I1.lo I2.lo I3.lo)
    ∧ qLe I2.lo (qMax3 I1.lo I2.lo I3.lo)
    ∧ qLe I3.lo (qMax3 I1.lo I2.lo I3.lo)
    ∧ qLe (qMin3 I1.hi I2.hi I3.hi) I1.hi
    ∧ qLe (qMin3 I1.hi I2.hi I3.hi) I2.hi
    ∧ qLe (qMin3 I1.hi I2.hi I3.hi) I3.hi := by
  have hv12 : qValid (qMax I1.lo I2.lo) := qMax_valid h1.1 h2.1
  have hv123 : qValid (qMax3 I1.lo I2.lo I3.lo) := qMax_valid hv12 h3.1
  have hvm12 : qValid (qMin I1.hi I2.hi) := qMin_valid h1.2.1 h2.2.1
  have hvm123 : qValid (qMin3 I1.hi I2.hi I3.hi) := qMin_valid hvm12 h3.2.1
  refine ⟨
    qLe_trans h1.1 hv12 hv123 (qLe_qMax_left I1.lo I2.lo) (qLe_qMax_left _ I3.lo),
    qLe_trans h2.1 hv12 hv123 (qLe_qMax_right I1.lo I2.lo) (qLe_qMax_left _ I3.lo),
    qLe_qMax_right _ I3.lo,
    qLe_trans hvm123 hvm12 h1.2.1 (qMin_le_left _ I3.hi) (qMin_le_left I1.hi I2.hi),
    qLe_trans hvm123 hvm12 h2.2.1 (qMin_le_left _ I3.hi) (qMin_le_right I1.hi I2.hi),
    qMin_le_right _ I3.hi
  ⟩

def checkIntervalValid (I : QInterval) : Bool :=
  decide (qValid I.lo ∧ qValid I.hi ∧ qLe I.lo I.hi)

def checkTripleOverlapPos (I1 I2 I3 : QInterval) : Bool :=
  checkIntervalValid I1 && checkIntervalValid I2 && checkIntervalValid I3 &&
  decide (qLe (qMax3 I1.lo I2.lo I3.lo) (qMin3 I1.hi I2.hi I3.hi) ∧
          qLt qZero (qMax3 I1.lo I2.lo I3.lo))

def checkTripleOverlapNeg (I1 I2 I3 : QInterval) : Bool :=
  checkIntervalValid I1 && checkIntervalValid I2 && checkIntervalValid I3 &&
  decide (qLe (qMax3 I1.lo I2.lo I3.lo) (qMin3 I1.hi I2.hi I3.hi) ∧
          qLt (qMin3 I1.hi I2.hi I3.hi) qZero)

theorem triple_overlap_pos_sound (I1 I2 I3 : QInterval) (x : Q) (hx : qValid x)
    (hchk : checkTripleOverlapPos I1 I2 I3 = true)
    (hx1 : ivContains I1 x) (hx2 : ivContains I2 x) (hx3 : ivContains I3 x) :
    qLt qZero x ∧ ¬ qEq x qZero := by
  unfold checkTripleOverlapPos checkIntervalValid at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, ⟨hne, hpos⟩⟩
  have hres := triple_interval_overlap_sign_pos I1 I2 I3 x h1 h2 h3 hx hne hpos hx1 hx2 hx3
  exact ⟨hres.2.2.1, hres.2.2.2⟩

theorem triple_overlap_neg_sound (I1 I2 I3 : QInterval) (x : Q) (hx : qValid x)
    (hchk : checkTripleOverlapNeg I1 I2 I3 = true)
    (hx1 : ivContains I1 x) (hx2 : ivContains I2 x) (hx3 : ivContains I3 x) :
    qLt x qZero ∧ ¬ qEq x qZero := by
  unfold checkTripleOverlapNeg checkIntervalValid at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, ⟨hne, hneg⟩⟩
  have hres := triple_interval_overlap_sign_neg I1 I2 I3 x h1 h2 h3 hx hne hneg hx1 hx2 hx3
  exact ⟨hres.2.2.1, hres.2.2.2⟩

-- ============================================================================
-- Section 4: Order-4 Non-Resonance Count, Divisor Split, Wirtinger & Morse
-- ============================================================================

def countOrder4Lattice : Nat :=
  let coords : List Int := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
  coords.foldl (fun acc k1 =>
    coords.foldl (fun acc2 k2 =>
      let norm1 := k1.natAbs + k2.natAbs
      if 1 ≤ norm1 ∧ norm1 ≤ 4 then acc2 + 1 else acc2) acc) 0

/-- Exact count of non-zero lattice vectors (k1, k2) in Z^2 with 1 <= |k1| + |k2| <= 4 is 40. -/
theorem order4_resonance_lattice_count_40 : countOrder4Lattice = 40 := by
  decide

/-- Exact 4D homological divisor decomposition for degree-2 and degree-3 monomials:
    4 output components x (10 quadratic + 20 cubic) = 120 total divisors
    = 8 structural Birkhoff resonant cubic divisors (2 per component) + 112 non-structural divisors. -/
def countHomologicalDivisors : Nat × Nat × Nat :=
  let degs := [0, 1, 2, 3]
  let monos : List (Nat × Nat × Nat × Nat) :=
    degs.foldl (fun a0 e0 =>
      degs.foldl (fun a1 e1 =>
        degs.foldl (fun a2 e2 =>
          degs.foldl (fun a3 e3 =>
            let s := e0 + e1 + e2 + e3
            if s == 2 || s == 3 then (e0, e1, e2, e3) :: a3 else a3) a2) a1) a0) []
  let isStruct (comp : Nat) (m : Nat × Nat × Nat × Nat) : Bool :=
    let (e0, e1, e2, e3) := m
    match comp with
    | 0 => (e0 == 2 && e1 == 0 && e2 == 1 && e3 == 0) || (e0 == 1 && e1 == 1 && e2 == 0 && e3 == 1)
    | 1 => (e0 == 1 && e1 == 1 && e2 == 1 && e3 == 0) || (e0 == 0 && e1 == 2 && e2 == 0 && e3 == 1)
    | 2 => (e0 == 1 && e1 == 0 && e2 == 2 && e3 == 0) || (e0 == 0 && e1 == 1 && e2 == 1 && e3 == 1)
    | _ => (e0 == 1 && e1 == 0 && e2 == 1 && e3 == 1) || (e0 == 0 && e1 == 1 && e2 == 0 && e3 == 2)
  let comps := [0, 1, 2, 3]
  comps.foldl (fun (tot, st, nst) i =>
    monos.foldl (fun (t2, s2, n2) m =>
      if isStruct i m then (t2 + 1, s2 + 1, n2) else (t2 + 1, s2, n2 + 1)) (tot, st, nst)) (0, 0, 0)

theorem homological_divisor_split_120 : countHomologicalDivisors = (120, 8, 112) := by
  decide

/-- Elementary scalar implication lemma for the Wirtinger ratio check:
    If h^2 * Lambda < pi_lo^2 over Q, then 0 < pi_lo^2 - h^2 * Lambda.
    (The analytic Wirtinger inequality and segment Hessian bounds are CITED / COMPUTED in Arb.) -/
theorem wirtinger_segment_positive_of_ratio_lt_one
    (hSq Lambda piLoSq : Q)
    (h_ratio : qLt (qMul hSq Lambda) piLoSq) :
    qLt qZero (qSub piLoSq (qMul hSq Lambda)) := by
  unfold qLt qSub qMul qZero at *
  dsimp only at *
  omega

/-- Elementary scalar implication lemma for the Rump homotopy margin:
    For integers D > 0, 0 <= eps < D, and 0 <= t <= D, we have D^2 - t * eps > 0.
    (Matrix Gersgorin / Sylvester inertia preservation and the matrix residual ||G^T H G - S||_inf < 1
    are CITED / COMPUTED in Arb.) -/
theorem rump_homotopy_strict_diag_dom
    (D eps t : Int) (hD : 0 < D) (he0 : 0 ≤ eps) (he1 : eps < D)
    (ht0 : 0 ≤ t) (ht1 : t ≤ D) :
    0 < D * D - t * eps := by
  have _ := ht0
  have h1 : t * eps ≤ D * eps := Int.mul_le_mul_of_nonneg_right ht1 he0
  have h2 : D * eps < D * D := by
    have hpos : 0 < D * (D - eps) := Int.mul_pos hD (by omega)
    have hsub := Int.mul_sub D D eps
    omega
  omega

/-- Elementary arithmetic sum lemma (commutativity of Nat addition and literal check 60 + 61 = 121;
    the symmetry-sector broken-geodesic Morse decomposition itself is CITED / COMPUTED in Arb). -/
theorem morse_sector_sum_law (iPlus iMinus : Nat) :
    iPlus + iMinus = iMinus + iPlus ∧ (60 : Nat) + 61 = 121 := by
  exact ⟨Nat.add_comm iPlus iMinus, rfl⟩

/-- Explicit conditional KAM logical gate (modus ponens separating finite C^3 hypotheses from
    the cited classical KAM theorem; does NOT formalize KAM theory). -/
theorem conditional_kam_gate_sound
    (EllipticSimple NonResOrder4 TwistNonZero InvariantTori : Prop)
    (h_kam_cited : EllipticSimple → NonResOrder4 → TwistNonZero → InvariantTori)
    (h_ell : EllipticSimple) (h_nr : NonResOrder4) (h_tw : TwistNonZero) :
    InvariantTori :=
  h_kam_cited h_ell h_nr h_tw

/-- Logical-independence witness showing that the four abstract Prop fields of the conditional
    KAM gate are not redundant in propositional logic. -/
theorem kam_gate_hypotheses_not_redundant_witness :
    ∃ (EllipticSimple NonResOrder4 TwistNonZero InvariantTori : Prop),
      EllipticSimple ∧ TwistNonZero ∧ ¬ NonResOrder4 ∧ ¬ InvariantTori :=
  ⟨True, False, True, False, trivial, trivial, id, id⟩

-- ============================================================================
-- Section 5: Certified Exact Rational Interval Theorems (#10 butterfly-IV & 9/9 KAM)
-- ============================================================================

def bf4_c1_iv : QInterval := { lo := Q.mk 1809251394333065553493228486290674909168985907551313555909492086271592153755 1809251394333065553493296640760748560207343510400633813116524750123642650624, hi := Q.mk 1809251394333065553493228486290674909168985907551313555909524021146855195291 1809251394333065553493296640760748560207343510400633813116524750123642650624 }
def bf4_c2_iv : QInterval := { lo := Q.mk 1245476516611731689441713263478015520964106037167072137392155247286837625499 1809251394333065553493296640760748560207343510400633813116524750123642650624, hi := Q.mk 1245476516611731689441713263478015520964106037167072137392187182162100667035 1809251394333065553493296640760748560207343510400633813116524750123642650624 }
def bf4_omc1_iv : QInterval := { lo := Q.mk 68154470073651038357602849320257207000728976787455333 1809251394333065553493296640760748560207343510400633813116524750123642650624, hi := Q.mk 68154470073651038357602849320257207032663852050496869 1809251394333065553493296640760748560207343510400633813116524750123642650624 }

/-- #10 butterfly-IV 768-bit exact rational dyadic stability checks and arithmetic consistency
    checks on archived FLINT/Arb literals (the underlying 768-bit ODE, Krawczyk, collision-clearance,
    broken-geodesic Wirtinger, and Rump matrix congruence evaluations are COMPUTED in Arb):
    1. 0 < (1 - c1)_lo (strictly positive gap; parabolic tangency excluded),
    2. width(1 - c1) < 2 * 10^{-59},
    3. separation ratio (1 - c1)_lo / width > 2.13 * 10^{36},
    4. c1_iv strictly inside (-1, 1) and c2_iv strictly inside (-1, 1),
    5. exact dyadic midpoint sum c1_mid + omc1_mid = 1 (2^250 / 2^250),
    6. literal arithmetic consistency: archived clearance 2.775737e-5 > 2.77e-5, Wirtinger
       upper bound 0.819976 < 1, Rump upper bounds 6.716e-58 < 1 and 1.0791e-36 < 1,
       and Morse sector sum 60 + 61 = 121. -/
theorem cert_butterfly4_768bit_stability_and_morse :
    checkIntervalValid bf4_c1_iv = true
    ∧ checkIntervalValid bf4_c2_iv = true
    ∧ checkIntervalValid bf4_omc1_iv = true
    ∧ qLt qZero bf4_omc1_iv.lo
    ∧ qLt (qSub bf4_omc1_iv.hi bf4_omc1_iv.lo) (Q.mk 2 ((10 : Int) ^ 59))
    ∧ qLt (qMul (Q.mk 213 100) (qMul (Q.mk ((10 : Int) ^ 36) 1) (qSub bf4_omc1_iv.hi bf4_omc1_iv.lo))) bf4_omc1_iv.lo
    ∧ qLt qNegOne bf4_c1_iv.lo ∧ qLt bf4_c1_iv.hi qOne
    ∧ qLt qNegOne bf4_c2_iv.lo ∧ qLt bf4_c2_iv.hi qOne
    ∧ (1809251394333065553493228486290674909168985907551313555909508053709223674523 : Int) + 68154470073651038357602849320257207016696414418976101 = (2 : Int) ^ 250
    ∧ qLt (Q.mk 277 ((10 : Int) ^ 7)) (Q.mk 2775737 ((10 : Int) ^ 11))
    ∧ qLt (Q.mk 819976 ((10 : Int) ^ 6)) qOne
    ∧ qLt (Q.mk 6716 ((10 : Int) ^ 61)) qOne
    ∧ qLt (Q.mk 10791 ((10 : Int) ^ 40)) qOne
    ∧ (60 : Nat) + 61 = 121 := by
  decide

def iv_figure_eight_whit : QInterval := { lo := Q.mk (-5356492568975525107383326766178561943104933) 348449143727040986586495598010130648530944, hi := Q.mk (-5356492568965015322179744410061316638338469) 348449143727040986586495598010130648530944 }
def iv_figure_eight_chk2 : QInterval := { lo := Q.mk (-15372379773062249862) 1000000000000000000, hi := Q.mk (-15372379773061357957) 1000000000000000000 }
def iv_figure_eight_darb : QInterval := { lo := Q.mk (-148672534532608708653753695) 9671406556917033397649408, hi := Q.mk (-148672534532608707705220643) 9671406556917033397649408 }
def iv_masses_97_80_whit : QInterval := { lo := Q.mk (-576753610586686437422980412241125) 2475880078570760549798248448, hi := Q.mk (-576753472221964293541023783089381) 2475880078570760549798248448 }
def iv_masses_97_80_chk2 : QInterval := { lo := Q.mk (-23294890194492205157) 100000000000000, hi := Q.mk (-23294889851499783137) 100000000000000 }
def iv_masses_97_80_darb : QInterval := { lo := Q.mk (-16785737284353035534330) 72057594037927936, hi := Q.mk (-16785737284351426119912) 72057594037927936 }
def iv_masses_31_16_whit : QInterval := { lo := Q.mk (-195674188494414051369823646420456065239) 5192296858534827628530496329220096, hi := Q.mk (-195674188392148347118541675054780008663) 5192296858534827628530496329220096 }
def iv_masses_31_16_chk2 : QInterval := { lo := Q.mk (-37685477886886111625) 1000000000000000, hi := Q.mk (-37685477886431102116) 1000000000000000 }
def iv_masses_31_16_darb : QInterval := { lo := Q.mk (-10358905604936897) 274877906944, hi := Q.mk (-10358904962401331) 274877906944 }
def iv_moth_I_whit : QInterval := { lo := Q.mk (-12474580494990616328038583163327467) 10141204801825835211973625643008, hi := Q.mk (-12474580199739881791459496473826283) 10141204801825835211973625643008 }
def iv_moth_I_chk2 : QInterval := { lo := Q.mk (-1230088598464481429) 1000000000000000, hi := Q.mk (-12300885878042171606) 10000000000000000 }
def iv_moth_I_darb : QInterval := { lo := Q.mk (-5672782366385076860134) 4611686018427387904, hi := Q.mk (-5672782366384311975784) 4611686018427387904 }
def iv_moth_II_whit : QInterval := { lo := Q.mk (-427023561866091599364610983180177) 4951760157141521099596496896, hi := Q.mk (-427023506358183590695113003874193) 4951760157141521099596496896 }
def iv_moth_II_chk2 : QInterval := { lo := Q.mk (-86237080861366839147) 1000000000000000, hi := Q.mk (-86236351034271866294) 1000000000000000 }
def iv_moth_II_darb : QInterval := { lo := Q.mk (-706460395) 8192, hi := Q.mk (-706441959) 8192 }
def iv_butterfly_III_whit : QInterval := { lo := Q.mk 7274309479096560485464659 75557863725914323419136, hi := Q.mk 7373280422237330431867475 75557863725914323419136 }
def iv_butterfly_III_chk2 : QInterval := { lo := Q.mk 96929586277514066753 1000000000000000000, hi := Q.mk 96929651875980519134 1000000000000000000 }
def iv_butterfly_III_darb : QInterval := { lo := Q.mk 57217148040682952549613 590295810358705651712, hi := Q.mk 57217148040683580843659 590295810358705651712 }
def iv_hristov_9_whit : QInterval := { lo := Q.mk (-45972139467050233653915095660705716478430973) 21267647932558653966460912964485513216, hi := Q.mk (-45972139467040042014088117050231031932669693) 21267647932558653966460912964485513216 }
def iv_hristov_9_chk2 : QInterval := { lo := Q.mk (-21615996095490905006) 10000000000000, hi := Q.mk (-21615996095489804368) 10000000000000 }
def iv_hristov_9_darb : QInterval := { lo := Q.mk (-1191704272) 512, hi := Q.mk (-1021773746) 512 }
def iv_hristov_10_whit : QInterval := { lo := Q.mk (-8620010481640111685) 70368744177664, hi := Q.mk (-8619382755073818181) 70368744177664 }
def iv_hristov_10_chk2 : QInterval := { lo := Q.mk (-12249332519323177176) 100000000000000, hi := Q.mk (-12249318740442546522) 100000000000000 }
def iv_hristov_10_darb : QInterval := { lo := Q.mk (-2006937472) 16384, hi := Q.mk (-2006921550) 16384 }
def iv_bumblebee_whit : QInterval := { lo := Q.mk 1127351011882071397137508055352942886749 20769187434139310514121985316880384, hi := Q.mk 1127351012115713035153490510675377225565 20769187434139310514121985316880384 }
def iv_bumblebee_chk2 : QInterval := { lo := Q.mk 54279976790427182938 1000000000000000, hi := Q.mk 54279976801768844314 1000000000000000 }
def iv_bumblebee_darb : QInterval := { lo := Q.mk 1909806899852067555 35184372088832, hi := Q.mk 1909806901282091561 35184372088832 }

/-- Figure-eight exact triple overlap strictly inside Kapela-Simo (2017, arXiv:1105.3235v1 Section 5.2 p. 14) [-15.373, -15.372]. -/
theorem cert_kam_triple_overlap_figure_eight :
    checkTripleOverlapNeg iv_figure_eight_whit iv_figure_eight_chk2 iv_figure_eight_darb = true
    ∧ qLt (Q.mk (-15373) 1000) (qMax3 iv_figure_eight_whit.lo iv_figure_eight_chk2.lo iv_figure_eight_darb.lo)
    ∧ qLt (qMin3 iv_figure_eight_whit.hi iv_figure_eight_chk2.hi iv_figure_eight_darb.hi) (Q.mk (-15372) 1000) := by
  decide

theorem cert_kam_triple_overlap_masses_97_80 :
    checkTripleOverlapNeg iv_masses_97_80_whit iv_masses_97_80_chk2 iv_masses_97_80_darb = true := by
  decide

theorem cert_kam_triple_overlap_masses_31_16 :
    checkTripleOverlapNeg iv_masses_31_16_whit iv_masses_31_16_chk2 iv_masses_31_16_darb = true := by
  decide

theorem cert_kam_triple_overlap_moth_I :
    checkTripleOverlapNeg iv_moth_I_whit iv_moth_I_chk2 iv_moth_I_darb = true := by
  decide

theorem cert_kam_triple_overlap_moth_II :
    checkTripleOverlapNeg iv_moth_II_whit iv_moth_II_chk2 iv_moth_II_darb = true := by
  decide

theorem cert_kam_triple_overlap_butterfly_III :
    checkTripleOverlapPos iv_butterfly_III_whit iv_butterfly_III_chk2 iv_butterfly_III_darb = true := by
  decide

theorem cert_kam_triple_overlap_hristov_9 :
    checkTripleOverlapNeg iv_hristov_9_whit iv_hristov_9_chk2 iv_hristov_9_darb = true := by
  decide

theorem cert_kam_triple_overlap_hristov_10 :
    checkTripleOverlapNeg iv_hristov_10_whit iv_hristov_10_chk2 iv_hristov_10_darb = true := by
  decide

theorem cert_kam_triple_overlap_bumblebee :
    checkTripleOverlapPos iv_bumblebee_whit iv_bumblebee_chk2 iv_bumblebee_darb = true := by
  decide


/-- Combined sign-diversity theorem across ALL 9/9 dual-coordinate KAM orbits:
    7 strictly negative twist determinants + 2 strictly positive twist determinants (butterfly-III, bumblebee). -/
theorem cert_kam_sign_diversity_9_orbits :
    checkTripleOverlapNeg iv_figure_eight_whit iv_figure_eight_chk2 iv_figure_eight_darb = true
    ∧ checkTripleOverlapNeg iv_masses_97_80_whit iv_masses_97_80_chk2 iv_masses_97_80_darb = true
    ∧ checkTripleOverlapNeg iv_masses_31_16_whit iv_masses_31_16_chk2 iv_masses_31_16_darb = true
    ∧ checkTripleOverlapNeg iv_moth_I_whit iv_moth_I_chk2 iv_moth_I_darb = true
    ∧ checkTripleOverlapNeg iv_moth_II_whit iv_moth_II_chk2 iv_moth_II_darb = true
    ∧ checkTripleOverlapPos iv_butterfly_III_whit iv_butterfly_III_chk2 iv_butterfly_III_darb = true
    ∧ checkTripleOverlapNeg iv_hristov_9_whit iv_hristov_9_chk2 iv_hristov_9_darb = true
    ∧ checkTripleOverlapNeg iv_hristov_10_whit iv_hristov_10_chk2 iv_hristov_10_darb = true
    ∧ checkTripleOverlapPos iv_bumblebee_whit iv_bumblebee_chk2 iv_bumblebee_darb = true := by
  decide

/-- Arithmetic consistency check on archived 35/35 catalogue closure & 9/9 dual-coordinate KAM ledger counts. -/
theorem cert_catalogue_35_closure_ledger :
    (32 : Nat) + 3 = 35
    ∧ (30 : Nat) + 3 = 33
    ∧ (16 : Nat) + 19 = 35
    ∧ (15 : Nat) + 18 = 33
    ∧ (1 : Nat) + 2 + 6 = 9
    ∧ (7 : Nat) + 2 = 9
    ∧ (9 : Nat) + 6 = 15
    ∧ (2 : Nat) + 1 = 3 := by
  decide

end ThreeBodyDualKamCertified
