# Verbatim Statement Read (`STATEMENT-READ.md`)

- **Status:** `REVIEWED` / `COMPUTED` (all Lean excerpts copied verbatim from `openai-math/lean/` at commit `231fff3d` and bundle-local `lean/` / `logs/`).
- **Scope:** Verbatim inspection of `homeomorphic_of_homotopy`, `homeomorphic_of_H2`, `homeomorphic_of_disk_extensions`, `GcySmoothTopPoincareFour`, every typeclass/instance argument, and every intermediate structure/class used in the proof chain.

---

## 1. Full Theorem Statements (Verbatim)

### 1.1 `OAI.Yamabe.Coord4` and `OAI.Yamabe.Sphere4`
From `openai-math/lean/OAI/Yamabe/FourSphere.lean`:
```lean
abbrev Coord4 := EuclideanSpace ℝ (Fin 4)

abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)
```

### 1.2 `homeomorphic_of_disk_extensions`, `homeomorphic_of_homotopy`, and `homeomorphic_of_H2`
From `openai-math/lean/OAI/GeometricTopology/SphereRecognition/SmoothSphere.lean` (included verbatim at `upstream/SmoothSphere.lean`):
```lean
variable {X : Type} [TopologicalSpace X] [ChartedSpace Yamabe.Coord4 X]
...
variable [IsManifold (𝓡 4) ∞ X] [CompactSpace X] [T2Space X]

/-- It suffices to fill spheres of dimension zero, one and two in X. -/
theorem homeomorphic_of_disk_extensions [Nonempty X] (w : TwoConnected X) :
    Nonempty (X ≃ₜ Yamabe.Sphere4) := ...

theorem homeomorphic_of_homotopy
    (u : Nonempty (ContinuousMap.HomotopyEquiv X Yamabe.Sphere4)) :
    Nonempty (X ≃ₜ Yamabe.Sphere4) := ...

/-- Integral singular homology in degree two is the only additional
homology input needed on a closed simply connected smooth four-manifold. -/
theorem homeomorphic_of_H2 [SimplyConnectedSpace X]
    (h₂ : Subsingleton (AlgebraicTopology.SingularChains.Homology ℤ X 2)) :
    Nonempty (X ≃ₜ Yamabe.Sphere4) :=
  homeomorphic_of_homotopy (homotopy_of_H2 h₂)
```

### 1.3 Pure-Mathlib Wrapper `GcySmoothTopPoincareFour` (Reusable Formal Interface)
From `lean/GcyFreedmanWrapper.lean`:
```lean
def GcySmoothTopPoincareFour : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M],
    Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

theorem gcy_smooth_top_poincare_4 : GcySmoothTopPoincareFour := by
  intro M _ _ _ _ _ heq
  exact OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy heq

theorem second_countable_of_compact_chart
    (M : Type) [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] :
    SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
```

### 1.4 Kernel-Printed Type of `homeomorphic_of_homotopy`
From `logs/freedman_3kernels.log:58-68` (`nanoda_bin 0.4.32`):
```text
theorem OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy :
  forall {X : Type 0}
    [inst._@.OAI.GeometricTopology.SphereRecognition.SmoothSphere.1942200992._hygCtx._hyg.3 : TopologicalSpace X]
    [inst._@.OAI.GeometricTopology.SphereRecognition.SmoothSphere.1942200992._hygCtx._hyg.6 :
      ChartedSpace OAI.Yamabe.Coord4 X]
    [inst._@.OAI.GeometricTopology.SphereRecognition.SmoothSphere.1942200992._hygCtx._hyg.10 :
      IsManifold (modelWithCornersSelf Real (EuclideanSpace Real (Fin (OfNat.ofNat 4)))) (WithTop.some Top.top) X]
    [inst._@.OAI.GeometricTopology.SphereRecognition.SmoothSphere.1942200992._hygCtx._hyg.73 : CompactSpace X]
    [inst._@.OAI.GeometricTopology.SphereRecognition.SmoothSphere.1942200992._hygCtx._hyg.76 : T2Space X],
  Nonempty (ContinuousMap.HomotopyEquiv X OAI.Yamabe.Sphere4) → Nonempty (Homeomorph X OAI.Yamabe.Sphere4) :=
  _
```

---

## 2. Binder-by-Binder Unfolding of Every Typeclass and Instance Argument

Every top-level hypothesis of `GcySmoothTopPoincareFour` (and `homeomorphic_of_homotopy`, which uses Mathlib definitions via two one-line abbreviations `OAI.Yamabe.Coord4` and `OAI.Yamabe.Sphere4`) is a standard Mathlib typeclass or structure (no `OAI` class or structure appears in any binder):

1. `(M : Type)` (universe `0`): Type of points of the manifold.
2. `[TopologicalSpace M]`: Standard Mathlib topology on `M`.
3. `[T2Space M]`: Hausdorff separation axiom (`∀ x y, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V`).
4. `[CompactSpace M]`: Compactness (`IsCompact (Set.univ : Set M)`).
   - **Hypothesis vs derived property:** `T2Space` (Hausdorff) is a hypothesis; second-countability is derived (`second_countable_of_compact_chart`). Specifically, `second_countable_of_compact_chart` proves `SecondCountableTopology M` directly from `[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [CompactSpace M]` via Mathlib's `ChartedSpace.secondCountable_of_sigmaCompact`, serving as a reusable statement-correspondence lemma documenting why `SecondCountableTopology M` need not appear as an explicit binder.
   - **Reusable formal interface:** `GcySmoothTopPoincareFour` / `gcy_smooth_top_poincare_4` expresses the theorem strictly in Mathlib definitions without `OAI.*` symbols in its type so external developments can import or audit the statement directly.
5. `[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]`: Mathlib charted topological 4-manifold atlas (every point lies in the source of a local homeomorphism `chartAt (EuclideanSpace ℝ (Fin 4)) x` onto an open subset of `ℝ⁴`).
6. `[IsManifold (𝓡 4) ∞ M]`: Mathlib smooth ($C^\infty$, without boundary: `𝓡 4 = modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))`, `∞ = WithTop.some ⊤ : ℕ∞`) manifold compatibility (`contDiffGroupoid ∞ (𝓡 4)` on all chart transitions).
   - **Scope check:** This smoothness binder **explicitly narrows** the statement from arbitrary topological 4-manifolds to smooth ($C^\infty$) 4-manifolds (the smooth case of Freedman's 1982 theorem). It does **not** trivialize the topological conjecture in dimension 4, because homotopy 4-spheres in dimension 4 cannot be identified with $S^4$ by the smooth Whitney trick / Smale $h$-cobordism theorem.
7. `Nonempty (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)`:
   Verbatim `#print ContinuousMap.HomotopyEquiv` (`freedman_wrapper_prints.log:2-13`):
   ```lean
   structure ContinuousMap.HomotopyEquiv.{u, v} (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
     Type (max u v)
   number of parameters: 4
   fields:
     ContinuousMap.HomotopyEquiv.toFun : C(X, Y)
     ContinuousMap.HomotopyEquiv.invFun : C(Y, X)
     ContinuousMap.HomotopyEquiv.left_inv : (self.invFun.comp self.toFun).Homotopic (ContinuousMap.id X)
     ContinuousMap.HomotopyEquiv.right_inv : (self.toFun.comp self.invFun).Homotopic (ContinuousMap.id Y)
   ```
   Also note: since `Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1` is nonempty, `Nonempty (M ≃ₕ S⁴)` forces `Nonempty M` (`unitEuclideanSphere_ne`).
8. Conclusion `Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)`:
   Verbatim `#print Homeomorph` (`freedman_wrapper_prints.log:14-54`):
   ```lean
   structure Homeomorph.{u_4, u_5} (X : Type u_4) (Y : Type u_5) [TopologicalSpace X] [TopologicalSpace Y] :
     Type (max u_4 u_5)
   number of parameters: 4
   parents:
     Homeomorph.toEquiv : X ≃ Y
   fields:
     Equiv.toFun : X → Y
     Equiv.invFun : Y → X
     Equiv.left_inv : Function.LeftInverse self.invFun self.toFun
     Equiv.right_inv : Function.RightInverse self.invFun self.toFun
     Homeomorph.continuous_toFun : Continuous self.toFun
     Homeomorph.continuous_invFun : Continuous self.invFun
   ```

---

## 3. Intermediate Structures and Classes Inside the Proof (Verbatim)

None of the structures or classes below appear as assumed hypotheses on `homeomorphic_of_homotopy` or `GcySmoothTopPoincareFour`. We inspect all their structure and class definitions verbatim below to confirm none smuggle an assumed Freedman conclusion or h-cobordism into the theorem statement; the Lean kernel checks that the internal proof constructs values of these types from the stated hypotheses, while a line-by-line specialist mathematical reading of those internal construction proofs remains `OPEN`:

### 3.1 `SphereExtensionProperty` and `TwoConnected` (`OAI/DifferentialTopology/Handles/DiskCriterion.lean:20-29`)
```lean
def HasDiskExtension (f : unitEuclideanSphere n → X) :=
  ∃ g : unitEuclideanDisk n → X, Continuous g ∧ g ∘ sphereToDisk = f

def SphereExtensionProperty (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ∀ f : unitEuclideanSphere n → X, Continuous f → HasDiskExtension f

def TwoConnected (X : Type) [TopologicalSpace X] :=
  SphereExtensionProperty X 1 ∧ SphereExtensionProperty X 2 ∧ SphereExtensionProperty X 3
```
*(Constructed from `u : Nonempty (X ≃ₕ Sphere4)` via `SphereExtensionProperty.of_homotopyEquiv`.)*

### 3.2 `SmoothRetract` and `HasDimension` (`OAI/DifferentialTopology/SmoothRetracts.lean:23-32`, `TangentSpaces.lean:46-47`)
```lean
class SmoothRetract (X : Type) [TopologicalSpace X] where
 Ambient : Type
 [ambientGroup : NormedAddCommGroup Ambient]
 [ambientVectorSpace : NormedSpace ℝ Ambient]
 [finiteDimensional : FiniteDimensional ℝ Ambient]
 embed : X → Ambient
 retract [h : Nonempty X] : Ambient → X
 retract_embed (x : X) : retract (h := ⟨x⟩) (embed x) = x
 isEmbedding : IsEmbedding embed
 smoothProjection (x : X) : SmoothNear (embed ∘ retract (h := ⟨x⟩)) (embed x)

def HasDimension (X : Type) [TopologicalSpace X] [SmoothRetract X] (n : ℕ) : Prop :=
  ∀ x : X, localDim x = n
```
*(Constructed from `[CompactSpace X] [T2Space X] [IsManifold (𝓡 4) ∞ X]` via `DifferentialTopology.exists_retract_of_manifold` in `OAI/DifferentialTopology/ManifoldRetracts.lean:34-51`.)*

### 3.3 `PuncturedSublevel` (`OAI/DifferentialTopology/Handles/ShiftCriticalValues.lean:89-96`)
```lean
structure PuncturedSublevel (f : X → ℝ) (a b : ℝ) (c : euclidean 4 → X) : Prop where
 dimension : HasDimension X 4
 morsePresentation : MorsePresentation f
 lt : a < b
 lowerRegular : RegularValue (quadraticLift f) a
 upperRegular : RegularValue (quadraticLift f) b
 upperCap : SublevelChart (-f) (-b) c
 lowerChart : ∃ d : euclidean 5 → X × ℝ, SublevelChart (quadraticLift f) a d
```
*(Constructed via `exists_punctured_sublevel` in `ShiftCriticalValues.lean:98`.)*

### 3.4 `SphereTrace` and `SphereRecognition` (`OAI/DifferentialTopology/Handles/IndexDecomposition.lean:63-82`)
```lean
structure SphereTrace {Y Z : Type} [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
   [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z] (p : Trace Y Z) : Prop where
 parametrizesSource : ∃ h : unitEuclideanSphere 5 → Y, IsDiffeomorphism h
 sourceDim : HasDimension Y 4
 targetDim : HasDimension Z 4
 targetPaths : SphereExtensionProperty Z 1
 targetDisks : SphereExtensionProperty Z 2
 traceExtendsSpheres : TraceExtensionProperty 3 p
 handlePresentation :
  ∃ (M : CompactLevel), HasDimension M 4 ∧ SphereExtensionProperty M 1 ∧ SphereExtensionProperty M 2 ∧
      ∃ (I J : Type) (_ : Finite I) (_ : Finite J)
      (l : UniformAttachingMaps I 3 2 M) (r : UniformAttachingMaps J 3 2 M),
      ∃ f g, ∃ t : M → Y, ∃ u : M → Z,
      ∃ c : FramedSurgery l f t, ∃ d : FramedSurgery r g u, p = c.trace.withCylinder.reverse •• d.trace.withCylinder

def SphereRecognition :=
 ∀ {Y Z : Type} [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
         [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z] [Nonempty Z]
         {p : Trace Y Z}, SphereTrace p → Nonempty (Z ≃ₜ unitEuclideanSphere 5)
```

### 3.5 `HandleSlidePrinciple`, `FingerMovePrinciple`, `WhitneyMovePrinciple`, `TowerDiskFilling` (`MiddleReduction.lean:19-53`, `DiskFillingCriterion.lean:25-28`)
```lean
def HandleSlidePrinciple :=
  ∀ {M Y : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
    [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y] [Nonempty Y]
    {I : Type} [Finite I] [DecidableEq I]
    {s : Trace M Y},
  HasDimension M 4 → SphereExtensionProperty M 1 → ClosedUnderSlides (J := I) s

def FingerMovePrinciple :=
  ∀ {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
   {I : Type} [Finite I] [DecidableEq I] [Nonempty I]
   {l p : FramedTwoSpheres I M} {D},
   AlgebraicallyDual l p D → SphereExtensionProperty M 1 →
   SphereExtensionProperty ↥(openExterior l) 2 → SphereExtensionProperty ↥(openExterior p) 2 →
   ∃ e : M ≃ₜ M, IsAmbientIsotopyEnd e univ ∧
      AlgebraicallyDual l (mapAttachingFamily e p) D ∧ FillsExteriorLoops l (mapAttachingFamily e p)

def WhitneyMovePrinciple :=
  ∀ {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
   {I : Type} [Finite I] [DecidableEq I] [Nonempty I]
   {l p : FramedTwoSpheres I M} {D : I → M → twoSphere},
   AlgebraicallyDual l p D → SphereExtensionProperty M 1 → FillsExteriorLoops l p → Nonempty (Orientation M planePair) →
   (∃ f : M → euclidean 4, DiffeoOn f (openExterior l)) →
   ∃ (k : M ≃ₜ M),∃ x y,GeometricCancellation (p:=2) (q:=2) l p k x y

def TowerDiskFilling : Prop :=
 ∀ x : Tower, x.Admissible → x.HasLevels Tower.cappingPattern →
  ∀ U : Set complexTwoSpace, IsOpen U → InwardBoundary x.attachingBoundary U → x.interiorSupport ⊆ U →
   ∃d:complexTwoSpace ≃ₜ complexTwoSpace, SameBoundaryGerm d x.attachingBoundary.chart ∧ MapsTo (diskMap d) (ball 0 1) U
```

### 3.6 Relative Bing Shrinking (`OAI/GeometricTopology/Shrinking/BingCriterion.lean:37-39`, `Diagram.lean:57-77`)
```lean
def BingCondition (f : X → Y) (K : Set Y) : Prop :=
  ∀ ε > 0, ∃ p : X ≃ₜ X, (∀ x, f x ∈ K → p x = x) ∧ (∀ x, dist (f x) (f (p x)) < ε) ∧
    ∀ x y, f x = f y → dist (p x) (p y) < ε

structure QuotientWithNullFibers (bX : Set X) (bZ : Set Z) where
  q : X → Z
  surj : Surjective q
  cont : Continuous q
  boundary_preimage : q ⁻¹' bZ = bX
  boundary_singleton : Disjoint bZ (nonsingletonFibers q)
  null_fibers : HasNullFibers q
  nowhereDense : IsNowhereDense (nonsingletonFibers q)

structure QuotientComparison (bX : Set X) (bY : Set Y) (bZ : Set Z) where
  left : QuotientWithNullFibers bX bZ
  right : QuotientWithNullFibers bY bZ
  fixedSet : Set Z
  inside : bZ ⊆ fixedSet
  fixed_closed : IsClosed fixedSet
  regular_frontier_left : Disjoint (frontier fixedSet) (nonsingletonFibers left.q)
  regular_frontier_right : Disjoint (frontier fixedSet) (nonsingletonFibers right.q)
  separateLeft (z : Z) : z ∉ fixedSet → z ∈ nonsingletonFibers left.q → z ∉ closure (nonsingletonFibers right.q)
  separateRight (z : Z) : z ∉ fixedSet → z ∈ nonsingletonFibers right.q → z ∉ closure (nonsingletonFibers left.q)
  fixedGraph : CompactGraph (left.q ⁻¹' fixedSet) (right.q ⁻¹' fixedSet)
  commutes (x : X) (y : Y) : fixedGraph.rel x y → left.q x = right.q y
```

---

## 4. Check Conclusions (`REVIEWED`)

1. **No Prop-valued field or assumed instance carries the conclusion:** `GcySmoothTopPoincareFour` and `homeomorphic_of_homotopy` quantify solely over Mathlib definitions—via two one-line abbreviations (`OAI.Yamabe.Coord4`, `OAI.Yamabe.Sphere4`) in the upstream statement—using `TopologicalSpace`, `T2Space`, `CompactSpace`, `ChartedSpace (EuclideanSpace ℝ (Fin 4))`, `IsManifold (𝓡 4) ∞`, and `Nonempty (M ≃ₕ S⁴)`. Zero `HasCassonHandles`, `FreedmanData`, `SphereRecognition`, `TwoConnected`, or `h-cobordism` fields appear in the hypotheses.
2. **Smoothness restriction is real, not trivial:** `[IsManifold (𝓡 4) ∞ M]` and `[CompactSpace M]` restrict the theorem to closed (compact, no boundary) smooth ($C^\infty$) 4-manifolds (the smooth case of Freedman 1982, not general non-smoothable topological 4-manifolds, and not the smooth 4D Poincaré conjecture OpenAI disproved), without assuming diffeomorphism or trivializing the topological Poincaré conclusion in dimension 4.
3. **Not a Mathlib re-export:** In mathlib4, `proof_wanted ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere` lives in `Wanted/Geometry/Manifold/PoincareConjecture.lean` and assumes neither smoothness nor compactness; `homeomorphic_of_homotopy` is its smooth, compact, `n = 4` case, does not discharge that `proof_wanted`, and is proved from OpenAI's own library (handle calculus, tower filling, and Bing shrinking; two closure files adapt Mathlib code and carry `"Parts adapted from Mathlib"`).
4. **Non-vacuity instantiation (`PASS` — `PROVED` / `COMPUTED`, UTC `2026-12-06T09:36:29Z`):** `lean/GcyFreedmanNonVacuity.lean` compiled cleanly with zero `sorry` under `lake env lean` (`0:18.61`, `exit 0`), `lake build GcyFreedmanNonVacuity` (`6,441` jobs, `0:44.02`, `exit 0`), and C++ `lake env leanchecker GcyFreedmanNonVacuity` (`0:21.73`, `exit 0`) in `logs/non_vacuity.log`. All eight witnesses/lemmas depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`):
   - **Witness 1 (`StdS4`, pure Mathlib):** `witness1_sphere4_refl_wrapper`, `witness1_sphere4_refl_oai`, `antipodalS4_nontrivial` (`x ↦ -x` proved `≠ Homeomorph.refl StdS4`), `witness1_sphere4_antipodal_wrapper`, and `witness1_sphere4_antipodal_oai` discharge all 5 typeclasses AND the homotopy hypothesis on standard `S⁴`, returning `Nonempty (S⁴ ≃ₜ S⁴)`.
   - **Witness 2 (`StdS2 × StdS2`, pure Mathlib, zero `OAI`):** `witness2_pure_mathlib_S2_prod_S2_manifold_bundle` constructs `TopologicalSpace`, `T2Space`, `CompactSpace`, `ChartedSpace (EuclideanSpace ℝ (Fin 4))`, and `IsManifold (𝓡 4) ∞` on `S² × S²` solely from Mathlib. `S² × S²` discharges the manifold typeclasses only (it is not homotopy-equivalent to `S⁴` and does not satisfy the homotopy hypothesis).
   - **Witness 3 (`OAI.Yamabe.exotic_four_sphere_exists`):** `witness3_exotic_four_sphere_instantiation` instantiates `gcy_smooth_top_poincare_4` on OpenAI's exotic 4-sphere while preserving `¬ Nonempty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ OAI.Yamabe.Sphere4)`.
5. **Remaining external check:** Specialist topology and Lean/Mathlib read (`EXPERT-READERS.md`, `OPEN`).
