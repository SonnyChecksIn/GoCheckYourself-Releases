import Mathlib

/-!
# Yang–Mills existence and mass gap: a Lean statement (statement only, no claim of a solution)

Formalizes the Jaffe–Witten problem statement for quantum Yang–Mills theory on ℝ⁴:
for every compact simple gauge group G, there exists a non-trivial quantum Yang–Mills
theory on ℝ⁴ satisfying the Wightman axioms, and it has a mass gap Δ > 0.

What is encoded exactly:
* compact gauge group: a closed subgroup of U(n+1), with its Lie algebra; simple = non-abelian
  with no proper non-zero ideals (`GaugeGroup.IsSimple`);
* Minkowski ℝ⁴, Poincaré covariance, and Wightman axioms W0–W3 (`WightmanTheory.Axioms`);
* mass gap: no joint spectrum with energy in (0, m) for some m > 0, and non-trivial
  excitations (`MassGap`);
* the top-level proposition `YangMillsMassGapStatement` (∀ compact simple G, ∃ witness).

INTERPRETATION (not part of the official wording): the official statement requires the theory to be
a quantization of Yang–Mills and to be consistent with known short-distance behaviour, but it states
this in words. Here that requirement is encoded by `TraceTest`: the theory is not a free (Wick-profile)
field, and a centred trace two-point function obeys the asymptotic-freedom law
r⁸ (log r⁻¹)² · ⟨tr F² tr F²⟩ → 3·dim(g)/π⁴. Other encodings are possible; this one is the author's
choice and is labelled as such everywhere it is used.

Proved here (sanity checks on the statement, standard axioms only):
1. `u1_not_isSimple`: the abelian U(1) fails `GaugeGroup.IsSimple`.
2. `wickProfile_fails_traceTest`: any free-field (Wick-profile) two-point function fails `TraceTest`.
3. `pure_power8_fails_shortDistance`: a pure c/r⁸ law (no logarithm) fails the short-distance clause.
4. `free_field_not_witness`: no witness has a free-field trace two-point function.
-/

set_option autoImplicit false

namespace GcyYm.Statement

open MeasureTheory Set Function Filter
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.Frobenius NNReal

noncomputable section

/-! ## 1. Compact Simple Matrix Gauge Groups -/

abbrev UnitaryRepresentation (n : ℕ) := Matrix.unitaryGroup (Fin (n + 1)) ℂ

structure GaugeGroup where
  n : ℕ
  image : Subgroup (UnitaryRepresentation n)
  imageClosed : IsClosed (image : Set (UnitaryRepresentation n))
  lieAlgebra : Submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  generates : ∀ X,
    X ∈ lieAlgebra ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        Set.range (fun u : image ↦ (u.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))

namespace GaugeGroup

def IsSimple (gauge : GaugeGroup) : Prop :=
  (∃ X ∈ gauge.lieAlgebra, ∃ Y ∈ gauge.lieAlgebra,
    X * Y - Y * X ≠ 0) ∧
  ∀ ideal : Submodule ℝ (Matrix (Fin (gauge.n + 1)) (Fin (gauge.n + 1)) ℂ),
    ideal ≤ gauge.lieAlgebra →
    (∀ X ∈ gauge.lieAlgebra, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) →
    ideal = ⊥ ∨ ideal = gauge.lieAlgebra

end GaugeGroup

/-! ## 2. 4D Spacetime, Lorentz/Poincaré, and Wightman Axioms -/

abbrev Axis := Fin 4
abbrev SpaceAxis := Fin 3
abbrev timeAxis : Axis := Fin.last 3
abbrev Spacetime := EuclideanSpace ℝ Axis
abbrev Space := EuclideanSpace ℝ SpaceAxis

def time (x : Spacetime) : ℝ := x timeAxis

def spatial (x : Spacetime) : Space :=
  WithLp.toLp 2 fun i ↦ x i.castSucc

def forwardCone : Set Spacetime := {x | ‖spatial x‖ ≤ time x}
def minkowskiSquare (x : Spacetime) : ℝ := time x ^ 2 - ‖spatial x‖ ^ 2
def spacelike : Set Spacetime := {x | minkowskiSquare x < 0}

abbrev TestFunction := SchwartzMap Spacetime ℂ

def conjugateTest : TestFunction →L[ℝ] TestFunction :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

structure HilbertSpace where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

attribute [instance] HilbertSpace.normedAddCommGroup
attribute [instance] HilbertSpace.innerProductSpace
attribute [instance] HilbertSpace.completeSpace

abbrev HilbertSpace.Operator (H : HilbertSpace) := H.carrier →L[ℂ] H.carrier

structure FieldLabels where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]

attribute [instance] FieldLabels.addCommGroup FieldLabels.module

structure FieldSystem (H : HilbertSpace) (Labels : FieldLabels) where
  domain : Submodule ℂ H.carrier
  vacuum : domain
  field : Labels.carrier →ₗ[ℂ] TestFunction →ₗ[ℂ] (domain →ₗ[ℂ] domain)

namespace FieldSystem
variable {H : HilbertSpace} {Labels : FieldLabels}

def vector (fields : FieldSystem H Labels) :
    List (Labels.carrier × TestFunction) → fields.domain
  | [] => fields.vacuum
  | letter :: word => fields.field letter.1 letter.2 (fields.vector word)

def vacuumExpectation (fields : FieldSystem H Labels) {n : ℕ}
    (labels : Fin n → Labels.carrier) (tests : Fin n → TestFunction) : ℂ :=
  inner ℂ fields.vacuum.1
    (fields.vector (List.ofFn fun i ↦ (labels i, tests i))).1

structure DomainAxioms (fields : FieldSystem H Labels) : Prop where
  normalizedVacuum : ‖fields.vacuum.1‖ = 1
  denseDomain : Dense (fields.domain : Set H.carrier)
  cyclicVacuum : fields.domain =
    Submodule.span ℂ (Set.range fun word ↦ (fields.vector word).1)
  tempered (label : Labels.carrier) (state : fields.domain) :
    Continuous fun test ↦ (fields.field label test state).1

def AdjointAxiom (fields : FieldSystem H Labels)
    (adjointLabel : Labels.carrier →ₛₗ[starRingEnd ℂ] Labels.carrier) : Prop :=
  ∀ label test (left right : fields.domain),
    inner ℂ (fields.field label test left).1 right.1 =
      inner ℂ left.1
        (fields.field (adjointLabel label) (conjugateTest test) right).1

def SpacelikeSeparated (left right : TestFunction) : Prop :=
  ∀ x ∈ tsupport left, ∀ y ∈ tsupport right, x - y ∈ spacelike

def LocalCommutativity (fields : FieldSystem H Labels) : Prop :=
  ∀ leftLabel rightLabel leftTest rightTest,
    SpacelikeSeparated leftTest rightTest →
    ∀ state : fields.domain,
      fields.field leftLabel leftTest
          (fields.field rightLabel rightTest state) =
        fields.field rightLabel rightTest
          (fields.field leftLabel leftTest state)

def Faithful (fields : FieldSystem H Labels) : Prop :=
  ∀ label : Labels.carrier, label ≠ 0 →
    ∃ test : TestFunction, fields.field label test ≠ 0

end FieldSystem

structure TranslationAction (H : HilbertSpace) where
  operator : Spacetime → H.Operator
  identity : operator 0 = ContinuousLinearMap.id ℂ _
  add (x y : Spacetime) :
    (operator x).comp (operator y) = operator (x + y)
  unitary (x : Spacetime) (state : H.carrier) :
    ‖operator x state‖ = ‖state‖
  stronglyContinuous (state : H.carrier) :
    Continuous fun x ↦ operator x state

structure EnergyMomentumMeasure (H : HilbertSpace) where
  projection : Set Spacetime → H.Operator
  empty : projection ∅ = 0
  univ : projection Set.univ = ContinuousLinearMap.id ℂ _
  intersection {left right : Set Spacetime} :
    MeasurableSet left → MeasurableSet right →
      (projection left).comp (projection right) = projection (left ∩ right)
  selfAdjoint {region : Set Spacetime} :
    MeasurableSet region →
      (projection region).adjoint = projection region
  countablyAdditive (regions : ℕ → Set Spacetime)
      (measurable : ∀ i, MeasurableSet (regions i))
      (disjoint : Pairwise (Disjoint on regions)) (state : H.carrier) :
    HasSum (fun i ↦ projection (regions i) state)
      (projection (⋃ i, regions i) state)
  diagonal : H.carrier → Measure Spacetime
  finite (state : H.carrier) : IsFiniteMeasure (diagonal state)
  diagonalIdentity {region : Set Spacetime} (measurable : MeasurableSet region)
      (state : H.carrier) :
    ↑((diagonal state).real region) =
      inner ℂ state (projection region state)

attribute [instance] EnergyMomentumMeasure.finite

abbrev ProperLorentz := {g : (Spacetime →L[ℝ] Spacetime)ˣ //
  LinearMap.det g.val.toLinearMap = 1 ∧
  (∀ x, minkowskiSquare (g.val x) = minkowskiSquare x) ∧
  (∀ x, g.val x ∈ forwardCone ↔ x ∈ forwardCone)}

abbrev PoincareCoordinates := ProperLorentz × Spacetime

structure PoincareAction (H : HilbertSpace) (Labels : FieldLabels) where
  Symmetry : Type
  [one : One Symmetry]
  [mul : Mul Symmetry]
  [topology : TopologicalSpace Symmetry]
  onStates : Symmetry → H.Operator
  onLabels : Symmetry → Labels.carrier ≃ₗ[ℂ] Labels.carrier
  onTests : Symmetry → TestFunction → TestFunction
  pureTranslation : Spacetime → Symmetry
  identity : onStates 1 = ContinuousLinearMap.id ℂ _
  composition (g h : Symmetry) :
    onStates (g * h) = (onStates g).comp (onStates h)
  unitary (g : Symmetry) (state : H.carrier) :
    ‖onStates g state‖ = ‖state‖
  stronglyContinuous (state : H.carrier) :
    Continuous fun g ↦ onStates g state
  coordinates : Symmetry ≃ₜ PoincareCoordinates
  identityCoordinates : (coordinates 1).1.val = 1 ∧ (coordinates 1).2 = 0
  productCoordinates (g h : Symmetry) :
    (coordinates (g * h)).1.val = (coordinates g).1.val * (coordinates h).1.val ∧
    (coordinates (g * h)).2 = (coordinates g).1.val.val (coordinates h).2 + (coordinates g).2
  translationCoordinates (x : Spacetime) :
    (coordinates (pureTranslation x)).1.val = 1 ∧ (coordinates (pureTranslation x)).2 = x
  pullback (g : Symmetry) (f : TestFunction) (x : Spacetime) :
    onTests g f x = f (((coordinates g).1.val⁻¹).val (x - (coordinates g).2))
  translationZero : pureTranslation 0 = 1
  translationAdd (x y : Spacetime) :
    pureTranslation (x + y) = pureTranslation x * pureTranslation y

attribute [instance] PoincareAction.one PoincareAction.mul PoincareAction.topology

structure WightmanTheory (H : HilbertSpace) (Labels : FieldLabels) where
  fields : FieldSystem H Labels
  adjointLabel : Labels.carrier →ₛₗ[starRingEnd ℂ] Labels.carrier
  translations : TranslationAction H
  energyMomentum : EnergyMomentumMeasure H
  poincare : PoincareAction H Labels
  translationCompatibility (x : Spacetime) :
    poincare.onStates (poincare.pureTranslation x) = translations.operator x

namespace WightmanTheory
variable {H : HilbertSpace} {Labels : FieldLabels}

structure W0 (theory : WightmanTheory H Labels) : Prop where
  spectralRepresentation : ∀ state : H.carrier, ∀ momentum : Spacetime,
    charFun (theory.energyMomentum.diagonal state) momentum =
      inner ℂ state (theory.translations.operator momentum state)
  positiveEnergy :
    theory.energyMomentum.projection forwardConeᶜ = 0
  uniqueVacuum (state : H.carrier) :
    (∀ x, theory.translations.operator x state = state) →
      ∃ scalar : ℂ, scalar • theory.fields.vacuum.1 = state

structure W1 (theory : WightmanTheory H Labels) : Prop where
  domain : theory.fields.DomainAxioms
  adjoint : theory.fields.AdjointAxiom theory.adjointLabel

structure W2 (theory : WightmanTheory H Labels) : Prop where
  labelIdentity (label : Labels.carrier) :
    theory.poincare.onLabels 1 label = label
  labelComposition (g h : theory.poincare.Symmetry) (label : Labels.carrier) :
    theory.poincare.onLabels (g * h) label =
      theory.poincare.onLabels g (theory.poincare.onLabels h label)
  domainInvariant (g : theory.poincare.Symmetry) :
    Set.MapsTo (theory.poincare.onStates g)
      (theory.fields.domain : Set H.carrier) theory.fields.domain
  vacuumInvariant (g : theory.poincare.Symmetry) :
    theory.poincare.onStates g theory.fields.vacuum.1 = theory.fields.vacuum.1
  fieldCovariance (g : theory.poincare.Symmetry)
      (label : Labels.carrier) (test : TestFunction) (state : theory.fields.domain) :
    theory.poincare.onStates g (theory.fields.field label test state).1 =
      (theory.fields.field (theory.poincare.onLabels g label)
        (theory.poincare.onTests g test)
        ⟨theory.poincare.onStates g state.1, domainInvariant g state.2⟩).1

structure W3 (theory : WightmanTheory H Labels) : Prop where
  locality : theory.fields.LocalCommutativity

structure Axioms (theory : WightmanTheory H Labels) : Prop where
  w0 : W0 theory
  w1 : W1 theory
  w2 : W2 theory
  w3 : W3 theory

end WightmanTheory

/-! ## 3. Mass gap, interpretive non-triviality clause, and the statement -/

def energyWindow (m : ℝ) : Set Spacetime :=
  {p | 0 < time p ∧ time p < m}

def HasGap {H : HilbertSpace} {L : FieldLabels} (theory : WightmanTheory H L) (m : ℝ) : Prop :=
  theory.energyMomentum.projection (energyWindow m) = 0

def HasExcitations {H : HilbertSpace} {L : FieldLabels} (theory : WightmanTheory H L) : Prop :=
  theory.energyMomentum.projection {p : Spacetime | 0 < time p} ≠ 0

def MassGap {H : HilbertSpace} {L : FieldLabels} (theory : WightmanTheory H L) : Prop :=
  (∃ m : ℝ, 0 < m ∧ HasGap theory m) ∧ HasExcitations theory

structure Mode where
  mass : ℝ≥0
  spatialOrder : ℕ
  timeOrder : ℕ
  numerator : Space → ℝ
  continuous : Continuous numerator
  homogeneous (p : Space) (r : ℝ) : 0 < r → numerator (r • p) = r ^ spatialOrder * numerator p

def Mode.kernel (m : Mode) (r : ℝ) (p : Space) : ℝ :=
  let E := Real.sqrt ((m.mass : ℝ) ^ 2 + ‖p‖ ^ 2)
  1 / (2 * E) * E ^ m.timeOrder * m.numerator p * Real.exp (-r * E)

structure Track where
  n : ℕ
  modes : Fin n → Mode

def wickProfile (terms : List (ℂ × Track)) (r : ℝ) : ℂ :=
  (terms.map fun (c, t) => c * ((∏ i, ∫ p : Space, (t.modes i).kernel r p : ℝ) : ℂ)).sum

/-- INTERPRETATION (author's encoding of "a quantization of Yang–Mills"): non-triviality and the
    leading asymptotic-freedom short-distance law for a centred trace two-point function. -/
structure TraceTest (g : GaugeGroup) (H : HilbertSpace) (L : FieldLabels)
    (theory : WightmanTheory H L) (centeredLabel : L.carrier) (traceTwo : ℝ → ℂ) : Prop where
  centered (f : TestFunction) :
    inner ℂ theory.fields.vacuum.1
      (theory.fields.field centeredLabel f theory.fields.vacuum).1 = 0
  amplitudePositive : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4
  shortDistance : Tendsto (fun r : ℝ => ((r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) : ℂ) * traceTwo r)
    (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ))
  excludes (terms : List (ℂ × Track)) : ¬ traceTwo =ᶠ[𝓝[>] 0] wickProfile terms

/-- A witness for one gauge group: a Wightman theory with the encoded non-triviality clause and a mass gap. -/
structure YangMillsWitness (g : GaugeGroup) where
  simple : g.IsSimple
  H : HilbertSpace
  L : FieldLabels
  theory : WightmanTheory H L
  axioms : theory.Axioms
  faithful : theory.fields.Faithful
  centeredLabel : L.carrier
  traceTwo : ℝ → ℂ
  nonfree : TraceTest g H L theory centeredLabel traceTwo
  massGap : MassGap theory

/-- The full statement: for every compact simple gauge group there is a witness.
    (This file states it; it does not prove or refute it.) -/
def YangMillsMassGapStatement : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → Nonempty (YangMillsWitness g)

/-! ## 4. Planted-Fault Negations: Sanity checks: U(1) and free fields are excluded -/

/-- Every `1 x 1` matrix commutes, so ANY `GaugeGroup` with `n = 0` (including `U(1)`)
    has an abelian Lie algebra and fails `GaugeGroup.IsSimple`. -/
theorem any_u1_not_isSimple (g : GaugeGroup) (hn : g.n = 0) : ¬ g.IsSimple := by
  rintro ⟨⟨X, _, Y, _, hne⟩, _⟩
  apply hne
  ext i j
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
  have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
  subst hi; subst hj
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.zero_apply]
  have hsum : ∀ (f : Fin (g.n + 1) → ℂ), (∑ k : Fin (g.n + 1), f k) = f ⟨0, by omega⟩ := by
    intro f
    have huniq : ∀ k : Fin (g.n + 1), k = ⟨0, by omega⟩ := fun k => Fin.ext (by have := k.isLt; omega)
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun k _ hk => absurd (huniq k) hk) (fun h => absurd (Finset.mem_univ _) h)]
  rw [hsum, hsum]
  ring

private lemma mat1_eq_diagonal (M : Matrix (Fin 1) (Fin 1) ℂ) :
    M = Matrix.diagonal (fun _ : Fin 1 => M 0 0) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Concrete `U(1)` gauge group instance (`UnitaryRepresentation 0`) with skew-Hermitian 1x1 Lie algebra. -/
def u1GaugeGroup : GaugeGroup where
  n := 0
  image := ⊤
  imageClosed := isClosed_univ
  lieAlgebra :=
    { carrier := {X : Matrix (Fin 1) (Fin 1) ℂ | star X = -X}
      add_mem' := fun {a b} ha hb => by
        change star (a + b) = -(a + b)
        change star a = -a at ha
        change star b = -b at hb
        rw [star_add, ha, hb, neg_add]
      zero_mem' := by simp
      smul_mem' := fun r {a} ha => by
        change star ((r : ℂ) • a) = -((r : ℂ) • a)
        change star a = -a at ha
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, ha, smul_neg] }
  generates := fun X => by
    have h_exp : ∀ t : ℝ, NormedSpace.exp (t • X) =
        Matrix.diagonal (fun _ : Fin 1 => Complex.exp ((t : ℂ) * X 0 0)) := by
      intro t
      have h_diag : t • X = Matrix.diagonal (fun _ : Fin 1 => (t : ℂ) * X 0 0) := by
        rw [mat1_eq_diagonal (t • X)]
        simp
      rw [h_diag, Matrix.exp_diagonal]
      congr 1
      funext _
      simp [Complex.exp_eq_exp_ℂ]
    constructor
    · intro hX t
      change star X = -X at hX
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hX
      simp only [Matrix.star_apply, Matrix.neg_apply] at h00
      have hre : ((t : ℂ) * X 0 0).re = 0 := by
        have hre0 : (X 0 0).re = 0 := by
          have := congrArg Complex.re h00
          simp at this
          linarith
        simp [hre0]
      have h_unit : NormedSpace.exp (t • X) ∈ UnitaryRepresentation 0 := by
        rw [Matrix.mem_unitaryGroup_iff', h_exp t]
        have hmul : star (Complex.exp ((t : ℂ) * X 0 0)) *
            Complex.exp ((t : ℂ) * X 0 0) = 1 := by
          rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp, hre, Real.exp_zero]
          norm_num
        ext i j; fin_cases i; fin_cases j
        simpa [Matrix.mul_apply] using hmul
      exact ⟨⟨⟨NormedSpace.exp (t • X), h_unit⟩, trivial⟩, rfl⟩
    · intro hgen
      rcases hgen 1 with ⟨⟨u1, _⟩, hu1⟩
      have hu1_unit : star u1.1 * u1.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp u1.2)
      have hu1_eq : u1.1 = NormedSpace.exp ((1 : ℝ) • X) := by
        simpa using hu1
      rw [hu1_eq, h_exp 1] at hu1_unit
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hu1_unit
      have h00' : star (Complex.exp (X 0 0)) * Complex.exp (X 0 0) = 1 := by
        simpa [Matrix.mul_apply] using h00
      have hnorm : Real.exp (X 0 0).re * Real.exp (X 0 0).re = 1 := by
        have hmul : (star (Complex.exp (X 0 0)) * Complex.exp (X 0 0)).re = 1 := by
          rw [h00']; simp
        rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp] at hmul
        norm_cast at hmul
        nlinarith [Real.exp_pos (X 0 0).re]
      have hre : (X 0 0).re = 0 := by
        have hsq : Real.exp (2 * (X 0 0).re) = Real.exp 0 := by
          rw [two_mul, Real.exp_add, Real.exp_zero]; exact hnorm
        have h2re : 2 * (X 0 0).re = 0 := Real.exp_injective hsq
        linarith
      change star X = -X
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.star_apply, Matrix.neg_apply]
      apply Complex.ext <;> simp [hre]

theorem u1_not_isSimple : ¬ u1GaugeGroup.IsSimple := any_u1_not_isSimple u1GaugeGroup rfl

/-- A free massive Wick-profile correlation (`traceTwo =ᶠ[𝓝[>] 0] wickProfile terms`)
    strictly violates `TraceTest.excludes`. -/
theorem wickProfile_fails_traceTest
    {g : GaugeGroup} {H : HilbertSpace} {L : FieldLabels}
    {theory : WightmanTheory H L} {centeredLabel : L.carrier} {traceTwo : ℝ → ℂ}
    (terms : List (ℂ × Track)) (hwick : traceTwo =ᶠ[𝓝[>] 0] wickProfile terms) :
    ¬ TraceTest g H L theory centeredLabel traceTwo := by
  intro ht
  exact ht.excludes terms hwick

/-- A pure `c / r^8` short-distance law (no `(log(1/r))^2` asymptotic-freedom factor)
    diverges to `+∞` when multiplied by `r^8 * (log r⁻¹)^2`, so it fails `TraceTest.shortDistance`. -/
theorem pure_power8_fails_shortDistance
    (g : GaugeGroup) (H : HilbertSpace) (L : FieldLabels)
    (theory : WightmanTheory H L) (centeredLabel : L.carrier)
    (c : ℝ) (hc : 0 < c) (traceTwo : ℝ → ℂ)
    (hpow : traceTwo =ᶠ[𝓝[>] 0] (fun r : ℝ => ((c / r ^ 8 : ℝ) : ℂ))) :
    ¬ TraceTest g H L theory centeredLabel traceTwo := by
  intro ht
  have h_prod : (fun r : ℝ => ((r ^ 8 * (Real.log r⁻¹) ^ 2 : ℝ) : ℂ) * traceTwo r)
      =ᶠ[𝓝[>] 0] (fun r : ℝ => ((c * (Real.log r⁻¹) ^ 2 : ℝ) : ℂ)) := by
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
    filter_upwards [hpos, hpow] with r hr htr
    rw [htr]
    norm_cast
    have hr8 : r ^ 8 ≠ 0 := pow_ne_zero 8 hr.ne'
    field_simp [hr8]
  have hlim := ht.shortDistance.congr' h_prod
  have hlim_re : Tendsto (fun r : ℝ => c * (Real.log r⁻¹) ^ 2)
      (𝓝[>] 0) (𝓝 (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4)) := by
    have hre := (Complex.continuous_re.tendsto _).comp hlim
    simpa only [Function.comp_def, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using hre
  have h_inv_atTop : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero
  have h_log_atTop : Tendsto (fun r : ℝ => Real.log r⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp h_inv_atTop
  have h_sq_atTop : Tendsto (fun r : ℝ => (Real.log r⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h_log_atTop
  have h_mul_atTop : Tendsto (fun r : ℝ => c * (Real.log r⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    h_sq_atTop.const_mul_atTop hc
  exact not_tendsto_nhds_of_tendsto_atTop h_mul_atTop _ hlim_re

/-- No witness can have a free-field (Wick-profile) trace two-point function. -/
theorem free_field_not_witness (g : GaugeGroup) (terms : List (ℂ × Track)) :
    ¬ (∃ w : YangMillsWitness g, w.traceTwo =ᶠ[𝓝[>] 0] wickProfile terms) := by
  rintro ⟨w, hwick⟩
  exact w.nonfree.excludes terms hwick

end

end GcyYm.Statement
