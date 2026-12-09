# Static Statement-Read & Trust-Hole Audit — Anonymous Lean 4 Resolution of Singularities (`gcy-resolution-statement-read-v1.0.9-rc`)

- **Bundle ID:** `gcy-resolution-statement-read-v1.0.9-rc` (version `1.0.9-rc`, `release_state: DRAFT`, `publication_authorized: false`)
- **Author:** Sonny (`Go Check Yourself`, `https://gocheckyourself.org`)
- **Historical Intake & Scan Timestamp (UTC):** `2026-12-07T12:28:03Z` (`8` split `.tar.gz` archives + `5` companion PDFs external to this deposit; not re-extracted or re-scanned offline by `verify.py`)
- **Explicit Scope Line:** This deposit reports a static reading of the statements and a trust-hole scan; it does not report a kernel replay.

---

## 1. Intake Integrity & Safe Extraction (Historical `COMPUTED`)

*Provenance scope (`RES-R13-04`):* The `8` split `.tar.gz` archives and `5` companion PDFs were hashed and extracted at intake (`2026-12-07T12:28:03Z`) outside this lightweight deposit and are not redistributed inside this bundle; offline `verify.py` validates the byte-pinned `data/INTAKE-MANIFEST.json` receipt and exact subtotals below.

All `13/13` fetched files (`8` split `.tar.gz` archives + `5` companion PDFs, totaling `65,237,561` bytes) matched their recorded `SHA-256` digests byte-for-byte. Safe pure-Python extraction yielded `38,412` regular files (`0` directory entries, `0` symlinks, `0` hardlinks, `0` path traversals, `0` cross-tarball collisions) under a single top-level directory `Resolution/`:

| Release Artifact | Size (bytes) | Verified SHA-256 | Extracted Regular Files | Status |
|---|---:|---|---:|---|
| `Resolution_part1of8.tar.gz` | 6,735,067 | `0630df91a482292e0b3256b2e2f8918236bc727d9082c3c0c80caab65b356689` | 4,329 | `OK` |
| `Resolution_part2of8.tar.gz` | 6,924,159 | `ac5ecf88d66ea21945f5cb007d5afea09ba87d2bb85688c07e271daec0eb04d1` | 4,151 | `OK` |
| `Resolution_part3of8.tar.gz` | 7,150,756 | `8fcb9f15e7a4a922e1d6ca13345cf37657799cf398e6ab9f3b9109fd2616ba72` | 4,806 | `OK` |
| `Resolution_part4of8.tar.gz` | 7,657,884 | `2fb9c566411cdf97834b25e45ea5800370ffc0e27121037824f550cab7ed979c` | 5,695 | `OK` |
| `Resolution_part5of8.tar.gz` | 6,920,376 | `afe224d154327502725afb7c3203bf86e93274b006aa57b6dd52464b52f1dd47` | 4,721 | `OK` |
| `Resolution_part6of8.tar.gz` | 7,927,690 | `fe515e20768032a7bc573df19fa3f96f2811d1bdc5f29ac51e5bf715247e9b9b` | 5,885 | `OK` |
| `Resolution_part7of8.tar.gz` | 8,630,586 | `ed596fbfdfc92c1bde6db15127dfdb59492fd4c7f0def67651a8cd0871550820` | 5,433 | `OK` |
| `Resolution_part8of8.tar.gz` | 8,286,435 | `357b239560323a23f5a705731541ea0e04aa8d109c70128a89d2fd986e04c8cb` | 3,392 | `OK` |
| `overview.pdf` | 974,630 | `4e1dd19a2ce5eab286dbed5aaf40ba3220b0e389c10ae1087ed776d5331ed74c` | 0 | `OK` |
| `res-local-uniformization.pdf` | 691,957 | `377fae97fa425d569c4577fd79fbf9fc3bcf8de42dd81bc8489a5128ed3511e2` | 0 | `OK` |
| `res-varieties.pdf` | 1,494,842 | `136f595e8f1f504c98f36b010a1ed87f1837bc6c75acb9635bd61f034adc8c2c` | 0 | `OK` |
| `res-quasi-excellent.pdf` | 618,144 | `771d2ed7694c13b9aa9ffe559155e627d1fd848f6f7329e1835ae1eb378c743c` | 0 | `OK` |
| `res-F-finite.pdf` | 1,225,035 | `f9bd255938fb63338a6c133aba31beba323e190b8088a56bd208b7e2122b86b9` | 0 | `OK` |
| **Total (`13` files)** | **65,237,561** | — | **38,412** | **13/13 OK** |

---

## 2. Codebase Census & Toolchain Configuration (Historical `COMPUTED`)

*Provenance scope (`RES-R13-04`):* Recorded historically at intake (`2026-12-07T12:28:03Z`) from the external extracted `Resolution/` tree (`verify.py` validates `data/SCAN-SUMMARY.json` and `data/INTAKE-MANIFEST.json` receipts offline):

- **Total extracted files:** `38,412` (`38,409` `.lean` files totaling `321,225,060` bytes, `4,534,001` raw lines, `4,097,757` non-empty stripped code lines + `3` Lake/toolchain files totaling `4,425` bytes: `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- **Toolchain & Lake configuration:**
  - `lean-toolchain` (`25` bytes): `leanprover/lean4:v4.33.1`.
  - `lakefile.toml` (`1,166` bytes): package `Desingularization` (`version = "0.1.0"`), `autoImplicit = false`, `9` `defaultTargets` (`Desingularization`, `LargeCharacteristic`, `Together`, `WeakFactorizationAndEmbedded`, `WeakFactorisation`, `FunctorialOverPerfectFields`, `FunctorialOverIntegers`, `Foliation`, `ResolutionCharZero`), single dependency `mathlib` at rev `0df444a360eaa60ab8c11dca51a86af692955474`, `0` custom build scripts or FFI targets.
  - `0` shell scripts, Python scripts, Makefiles, or native binaries in the extracted archive.

| Top-Level Directory / Root | `.lean` Files | Raw Lines | Bytes |
|---|---:|---:|---:|
| `<root>` (`Desingularization.lean`, `LargeCharacteristic.lean`, `Together.lean`) | 3 | 93 | 4,071 |
| `Desingularization/` | 33,763 | 3,614,412 | 269,152,454 |
| `Foliation/` | 3,334 | 469,663 | 28,875,641 |
| `LargeCharacteristic/` | 757 | 288,240 | 14,755,050 |
| `ResolutionCharZero/` | 481 | 145,082 | 7,539,653 |
| `Together/` | 68 | 14,322 | 777,565 |
| `WeakFactorisation/` | 3 | 2,189 | 120,626 |
| **Total `.lean`** | **38,409** | **4,534,001** | **321,225,060** |

---

## 3. Trust-Hole & Metaprogramming Scan (Historical `COMPUTED` + Fresh `COMPUTED` Fixtures)

*Provenance scope (`RES-R13-04`):* Using a comment- and string-stripping source scanner (`6/6` unit fixtures tested by `verify.py` via `gcy_claims.strip_lean_comments_and_strings` offline), the historical full-tree scan across all `38,409` `.lean` files (`4,534,001` lines; external to this deposit) reports **`0` matching source lines** (`0` occurrences) across all `20` trust-hole vectors (`verify.py` checks `data/SCAN-SUMMARY.json` and all `34` pinned `set_option_breakdown` entries offline):
`sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `decide +kernel`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `@[extern]`/`extern`, `unsafe`, `partial`, `#eval`, `run_cmd`/`run_tac`, `initialize`/`builtin_initialize`, `IO.`/`System.FilePath`, `csimp`, `skipKernelTC`, and custom `macro`/`elab`/`syntax` declarations.

- **Kernel-bound `decide := true` (`2` lines / `2` occurrences):**
  - `Desingularization/FunctorialResolution/NormalizedReesAlgebra/SmoothChart/MonomialGenerators.lean:85`: `simp (config := {decide := true}) only [if_false, if_true, Fin.reduceEq] at ha ⊢`
  - `Desingularization/FunctorialResolution/NormalizedReesAlgebra/SmoothChart/MonomialGenerators.lean:89`: `simp (config := {decide := true}) only [if_false, if_true, Fin.reduceEq] at ha ⊢`
- **Benign `set_option` directives (`2,992` lines / `2,992` occurrences across `34` exact option/value pairs):** `2,010` heartbeat budgets (`maxHeartbeats`, `synthInstance.maxHeartbeats`), `557` elaboration/typeclass options (`autoImplicit false`, `backward.isDefEq.respectTransparency*`, `synthInstance.checkSynthOrder false`, `genInjectivity false`, `genSizeOf false`, `maxSynthPendingDepth 1`), and `425` linter suppressions (`0` kernel-bypass or compiler trust options).

---

## 4. Predicate Grounding, Historical Source-Reading Main Theorem Signatures & Scope Notes (`CITED`; Semantic Equivalence & Kernel Closure `OPEN`)

### 4.1 Mathlib Grounding
Static source inspection across all `38,409` `.lean` files confirmed **zero shadowing** of core Mathlib scheme predicates (`IsRegularLocalRing` has `0` local `def`s; `AlgebraicGeometry.IsProper` has `0` scheme-level local `def`s — the sole `def IsProper` in `Desingularization/SemistableReduction/ValuedFields/ArtinSchreierDiscs/ProperFlowConditions.lean:26` is an unrelated valuation-flow predicate). Key definitions in `Desingularization/Statements.lean`:
- `IsEffectiveCartier I` (`Statements.lean:10-12`): locally generated by a non-zerodivisor on affine opens.
- `IsBlowup π I` (`Statements.lean:14-16`): defining categorical property of blowing up `I`: `IsEffectiveCartier (I.comap π) ∧ ∀ (T : Scheme.{u}) (g : T ⟶ X), IsEffectiveCartier (I.comap g) → ∃! h : T ⟶ X', h ≫ π = g`.
- `IsRegular X` (`Statements.lean:41-42`): `∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)`.
- `singularLocus X` (`Statements.lean:44-45`): `{x : X | ¬ IsRegularLocalRing (X.presheaf.stalk x)}`.
- `IsStrictNormalCrossings D` (`Statements.lean:50-57`): `IsRegularLocalRing` at every point `y` plus regular system of parameters cutting out `D` locally as a product of parameters.
- `IsQuasiExcellentRing A` (`Statements.lean:68-76`): `IsNoetherianRing A`, formal-fiber G-ring regularity, and finite-type J-2 openness (Grothendieck's quasi-excellent).
- `HasFFiniteResidueFieldAt X x` (`Statements.lean:81-82`): finite Frobenius on characteristic-`p` residue fields (vacuous in characteristic `0`).

### 4.2 Historical Source-Reading Main Theorem Signatures

1. **Strict Log Resolution (`Desingularization/Statements.lean:84-98`, source-level implementation in `Desingularization/Main.lean:45`, not replayed):**
```lean
def IsStrictLogResolution {X W : Scheme.{u}} (B : TopologicalSpace.Closeds X) (J : X.IdealSheafData)
    (π : W ⟶ X) : Prop :=
  (J.support : Set X) ⊆ B ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
      ⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩) ∧
    (∀ x : X, IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x →
      ∃ f ∈ nonZeroDivisors (X.presheaf.stalk x), idealAt J x = Ideal.span {f}) ∧
    ∃ U : X.Opens, (U : Set X) = {x : X | IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x} ∧
      IsIso (π ∣_ U)

def StrictLogResolutionTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsReduced X →
    ∀ B : TopologicalSpace.Closeds X, singularLocus X ⊆ B → interior (B : Set X) = ∅ →
      (∀ x ∈ (B : Set X), HasFFiniteResidueFieldAt X x) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), IsStrictLogResolution B J π
```
   *Audit note (`RES-R16-02` — transcription correction and isomorphism off the centre):* In `v1.0.5-rc`, `REPORT.md:86-92` mis-transcribed the final conjunct of `IsStrictLogResolution` as `(∀ y : W, ∀ U : X.Opens, π y ∈ U → (∀ x ∈ U, x ∉ J.support) → y ∈ π ⁻¹ᵁ U)`, whose conclusion `y ∈ π ⁻¹ᵁ U` already follows from its leading premise `π y ∈ U` by inverse-image membership (without referencing `J.support`) and therefore cannot itself establish an isomorphism off the centre. Re-inspection of the external source `Desingularization/Statements.lean:84-98` records the corrected historical source-reading final conjunct (transcription fidelity is classified as a historical source-reading receipt rather than an authenticated excerpt, since the external Lean source is not bundled here): `∃ U : X.Opens, (U : Set X) = {x : X | IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x} ∧ IsIso (π ∣_ U)` above. Independently of that conjunct (`resolutionTheorem_of` in `Desingularization/Theorems/SingularLocus.lean:125` discards the final two conjuncts via `-, -`), the isomorphism off the blowup centre `IsIso (π ∣_ U)` for any open `U : X.Opens` disjoint from `J.support` rests on the defining categorical property of `IsBlowup π J` (`Statements.lean:14-16`) via the lemma `Desingularization.isIso_morphismRestrict_of_isBlowup` (`Desingularization/Theorems/SingularLocus.lean:90-115`, using `comap_eq_top_of_notMem_support` at lines `83-88`, applied in `resolutionTheorem_of` at line `129` and in `principalizationTheorem_of` at `Desingularization/Theorems/Principalization.lean:229-233`; source-level formalization, not replayed).

2. **Resolution of Singularities (`Desingularization/Statements.lean:100-109`, source-level implementation in `Desingularization/Main.lean:48`, not replayed):**
```lean
def ResolutionTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsReduced X →
    (∀ x ∈ singularLocus X, HasFFiniteResidueFieldAt X x) →
    ∃ U : X.Opens, (U : Set X) = (singularLocus X)ᶜ ∧ Dense (U : Set X) ∧
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
        (J.support : Set X) ⊆ singularLocus X ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
        IsIso (π ∣_ U) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩)
```

3. **Principalization (`Desingularization/Statements.lean:121-132`, source-level implementation in `Desingularization/Main.lean:54`, not replayed):**
```lean
def PrincipalizationTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsReduced X →
    (∀ x : X, HasFFiniteResidueFieldAt X x) →
    ∀ I : X.IdealSheafData,
      ∃ (U : X.Opens) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData) (π₂ : W ⟶ X₁),
        (U : Set X) = ((I.support : Set X) ∪ singularLocus X)ᶜ ∧
        IsBlowup π₁ I ∧ IsBlowup π₂ J ∧ (∀ y ∈ J.support, π₁ y ∉ U) ∧
        IsProper (π₂ ≫ π₁) ∧ IsRegular W ∧ IsIso ((π₂ ≫ π₁) ∣_ U) ∧
        IsEffectiveCartier (I.comap (π₂ ≫ π₁)) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨(π₂ ≫ π₁).base ⁻¹' (U : Set X)ᶜ,
            IsClosed.preimage (π₂ ≫ π₁).base.hom.continuous U.isOpen.isClosed_compl⟩)
```

4. **Semistable Reduction (`Desingularization/Statements.lean:243-299`, source-level implementation in `Desingularization/SemistableReductionEveryDiscreteValuationRing.lean:9-13` and `Desingularization/Main.lean:126-143`, not replayed):**
```lean
abbrev NormalCrossingModel (O : Type u) [CommRing O] (r : ℕ) (ϖ : O) : Type u :=
  MvPolynomial (Fin (r + 1)) O ⧸
    Ideal.span {(∏ i : Fin (r + 1), (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) O)) - MvPolynomial.C ϖ}

abbrev StandardSemistableModel (O : Type u) [CommRing O] (r s : ℕ) (ϖ : O) : Type u :=
  MvPolynomial (Fin s) (NormalCrossingModel O r ϖ)

def IsRegularSemistable {W S : Scheme.{u}} (g : W ⟶ S) : Prop :=
  ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
    ∀ ϖ : S.presheaf.stalk (g w), Irreducible ϖ →
      ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (I : Finset (Fin m)) (e : (W.presheaf.stalk w)ˣ),
        I.Nonempty ∧ Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
        ringKrullDim (W.presheaf.stalk w) = m ∧
        (g.stalkMap w).hom ϖ = (e : W.presheaf.stalk w) * ∏ i ∈ I, z i

def IsLocallyStandardSemistable (O : Type u) [CommRing O] {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of O)) :
    Prop :=
  ∀ w : W, ∃ (V : W.Opens) (r s : ℕ) (ϖ : O)
    (h : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of (StandardSemistableModel O r s ϖ))),
    w ∈ V ∧ Irreducible ϖ ∧ Etale h ∧
    h ≫ Spec.map (CommRingCat.ofHom (algebraMap O (StandardSemistableModel O r s ϖ))) = V.ι ≫ g

def SemistableReduction (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
    Smooth (Limits.pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
    ∃ (E : Type u) (_ : Field E) (_ : Algebra O E) (_ : Algebra (FractionRing O) E)
      (_ : IsScalarTower O (FractionRing O) E) (_ : FiniteDimensional (FractionRing O) E)
      (M : Ideal (integralClosure O E)) (_ : M.IsMaximal)
      (_ : IsDiscreteValuationRing (Localization.AtPrime M))
      (J : (Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))).IdealSheafData)
      (W : Scheme.{u})
      (π : W ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))))
      (U : (Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))).Opens),
      (∀ x, x ∈ U ↔ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))) x ≠
          IsLocalRing.closedPoint (Localization.AtPrime M)) ∧
      IsBlowup π J ∧ (∀ x ∈ J.support, x ∉ U) ∧ IsProper π ∧ IsIso (π ∣_ U) ∧
      IsRegularSemistable (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))) ∧
      IsLocallyStandardSemistable (Localization.AtPrime M) (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))))

def SemistableReductionTheorem : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], SemistableReduction O
```
   *Scope caveat (`RES-R13-05`, see §4.3 note 4):* `SemistableReduction` chooses a maximal ideal `M` of `integralClosure O E` with `IsDiscreteValuationRing (Localization.AtPrime M)` without an excellence or completeness hypothesis on `O`, and pairs `IsRegularSemistable` with `IsLocallyStandardSemistable`. Whether this quantifier strength and predicate pairing match standard literature definitions remains `OPEN` for Phase 2 human mathematical refereeing.

5. **Char-0 Functorial Resolution (`ResolutionCharZero/MainTheorem.lean:70-85`, `ResolutionCharZero/StatementExtra.lean:152-164`):**
```lean
def StrongResolutionOfSingularitiesCharZeroRelDim : Prop :=
  ∃ R : ResolutionRule.{u},
    IsResolutionRule R ∧ IsSmoothOfRelDimFunctorial R ∧ IsFieldFunctorial R

def WeakResolutionOfSingularitiesCharZero : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧ AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))
```

### 4.3 Five Scope Notes (Disclosed in the Release's Own `overview.pdf` and Confirmed Against the Lean by Static Reading)
1. **Single arbitrary-ideal blowup (`IsBlowup π J`):** `StrictLogResolutionTheorem`, `ResolutionTheorem`, and `PrincipalizationTheorem` construct a single (or two-step) blowup along an arbitrary quasi-coherent ideal sheaf `J`, rather than a sequence of blowups along smooth/regular centers (disclosed in the release's own `overview.pdf` and confirmed against the Lean).
2. **F-finiteness stratification across residue fields (`singularLocus X` vs `B` vs global `X`):** `ResolutionTheorem` requires `HasFFiniteResidueFieldAt X x` only along the singular locus (`x ∈ singularLocus X`); `StrictLogResolutionTheorem` requires `HasFFiniteResidueFieldAt X x` on the chosen closed nowhere-dense subset `B ⊇ singularLocus X`; and `PrincipalizationTheorem`, `LogResolutionOfPairsTheorem`, and `LogResolutionOverQuasiExcellent` require `HasFFiniteResidueFieldAt X x` globally across all `x : X`, while `FiniteTypeQuasiExcellentGeneralTheorem` (`Desingularization/Theorems/Principalization.lean:254`, without F-finiteness) has no complete source-level implementation (`principalizationFFiniteBoundaryTheorem_of` at line `285` is a conditional implication) (disclosed in the release's own `overview.pdf` and confirmed against the Lean).
3. **`IsQuasiExcellentRing` vs Excellent:** Uses Grothendieck's quasi-excellent definition (omitting the universally catenary condition) (disclosed in the release's own `overview.pdf` and confirmed against the Lean).
4. **Semistable Reduction (`SemistableReductionTheorem`):** Picks one maximal ideal `M` of `integralClosure O E` where `Localization.AtPrime M` is a DVR, without requiring excellence or completeness on `O`; `SemistableReductionFamilies` (`Desingularization/Statements.lean:317-328`) yields `IsRegularSemistable` over a nonempty open subset `U ⊆ S'` (disclosed in the release's own `overview.pdf` and confirmed against the Lean).
5. **Char-0 Functoriality:** `Desingularization/Main.lean:160` and `ResolutionCharZero/MainTheorem.lean:70` state `StrongResolutionOfSingularitiesCharZeroRelDim` (functorial for fixed relative dimension `SmoothOfRelativeDimension r φ`; source-level formalization, not replayed), whereas unrestricted `StrongResolutionOfSingularitiesCharZero` (`ResolutionCharZero/Statement/Unrestricted.lean:23`) has no source-level implementation (disclosed in the release's own `overview.pdf` and confirmed against the Lean).

### 4.4 Source-Level Implementations Beyond the Printed Papers & Companion-PDF Citations (`CITED` / `OPEN`)
Kernel acceptance and transitive axiom dependencies for both source-level implementations below remain `OPEN` (not kernel-replayed in Phase 1):
- **Char-0 local log resolution (source-level formalization, not replayed):** `Desingularization/Main.lean` and `LogResolutionCharZero.lean` contain a source-level implementation of `LocalLogResolutionOfRationalAlgebra` (pending kernel replay). By contrast, `res-quasi-excellent.pdf` §5 (p. 17) derives its local char-0 input `LLR(A)` from two companion-PDF summaries `(T1)`–`(T2)` referencing Temkin (`CITED`, companion-PDF paraphrase only — **important `RES-R13-05` caveat:** the primary Temkin papers `[Tem12, Thm. 1.2.1]`, `[Tem-emb, Thm. 1.1.3]`, and `[Tem08]` were NOT inspected directly in Phase 1, and Remark 5.2, p. 17 of `res-quasi-excellent.pdf` explicitly states that the exact match between `(T1)`–`(T2)` as formulated and the original literature statements was not confirmed by its authors):
  - `(T1)` *Companion-PDF paraphrase (`res-quasi-excellent.pdf` §5, p. 17, unverified against primary text)* citing M. Temkin, *Functorial desingularization of quasi-excellent schemes in characteristic zero: the nonembedded case*, Duke Math. J. **161** (2012), no. 11, 2207–2254 (`[Tem12, Thm. 1.2.1]`): summarized in `res-quasi-excellent.pdf` as covering a reduced, possibly reducible scheme $S$ of finite type over a quasi-excellent local $\mathbb{Q}$-algebra via a finite sequence of blowups $S_n \to \dots \to S_0 = S$ along regular centres over $\operatorname{Sing} S$ reaching a regular $S_n$.
  - `(T2)` *Companion-PDF paraphrase (`res-quasi-excellent.pdf` §5, p. 17, unverified against primary text)* citing M. Temkin, *Functorial desingularization over $\mathbb{Q}$: boundaries and the embedded case*, Israel J. Math. **224** (2018), 455–504, `arXiv:0912.2570` (`[Tem-emb, Thm. 1.1.3]`): summarized in `res-quasi-excellent.pdf` as covering a regular scheme $S_0$ of finite type over a quasi-excellent local $\mathbb{Q}$-algebra and pure-codimension-one closed $E_0 \subseteq S_0$ via a finite sequence of blowups along regular centres over the non-snc locus $T \subseteq S_0$ making the reduced full preimage of $E_0$ an snc divisor.
  - Section 1.4 (p. 3) of `res-quasi-excellent.pdf` also cites M. Temkin, *Desingularization of quasi-excellent schemes in characteristic zero*, Adv. Math. **219** (2008), 488–522 (`[Tem08]`) for quasi-excellent schemes over $\mathbb{Q}$ (primary source unread in Phase 1).
- **Theorem PF (source-level implementation, pending kernel replay):** `AlgClosedValuedFields.HasPolynomialFamilyOfNotAbhyankar` contains a source-level implementation across `13` tower properties intended to discharge Thm A / Cor B (pending kernel replay; kernel acceptance and transitive axiom closure remain `OPEN`), whereas `res-local-uniformization.pdf` §8 treats Theorem PF as an external input `I`.

---

## 5. PDF-to-Lean Inventory Parity (Fresh `COMPUTED`) & Statement Correspondence (`CITED` / `OPEN`)

*Verification boundary (`RES-R12-07`, `RES-R13-04`, `RES-R13-07`, `B13-R9`, `B13-R10`, `B13-R11`, `B13-R12`, `RES-R16-03`):* Check the archive SHA-256 against the published value before running the sole authenticated entrypoint `python3 -B -O -I -S verify.py` (the archive digest is the trust root, not `SHA256SUMS.txt`; `PINNED_FILE_DIGESTS` inside `verify.py` authenticates every non-root file at Stage 0 before any package module loads). Startup hooks (`.pth`, `sitecustomize.py`, `usercustomize.py`) are excluded when `-S` is given; run `python3 -B -O -I -S verify.py` on a clean interpreter (omitting `-I` or `-S` exits `3` with the exact retry command; `verify.py` retains defense-in-depth `-I -S -B` re-exec and prints `INTERPRETER:` before Stage 0; obtain the archive SHA-256 from a trusted channel such as the Zenodo record or `.sha256` sidecar); success requires exit status `0` **and** the exact terminal receipt line `ALL CHECKS PASSED (EXIT=0)`. Authentication is by content pins. The path used to reach the package root, including any symlinked alias of the root or its parent folders, is not authenticated. The verifier checks that the package tree (paths, directories and file hashes) is identical before and after the run. This is an endpoint snapshot; it does not monitor transient writes during the run. The `5` companion PDFs are archived externally (`2026-12-07T12:28:03Z` intake) and are not inside this deposit; offline `verify.py` freshly verifies the byte-pinned JSON receipt parity (`data/CORRESPONDENCE.json`, `COMPUTED`), while the table prose reflects historical companion-PDF reading (`CITED`), and mathematical semantic equivalence plus transitive kernel axiom closure remain `OPEN`.

| PDF Document | Pages | Key Paper Claims | Target Lean Declarations / Files | Correspondence & Source-Level Additions (Not Replayed) |
|---|---:|---|---|---|
| `overview.pdf` | 105 | Master architecture map of all `6` libraries + `3` sub-targets | `Desingularization/Main.lean`, `Desingularization/SemistableReductionEveryDiscreteValuationRing.lean`, `Together/LastLinks/FFinite.lean`, `LargeCharacteristic/Resolution.lean`, `WeakFactorisation/Close.lean`, `ResolutionCharZero/MainTheorem.lean`, `Foliation/Theorems/*.lean` | Matches file layout and `9` `lakefile.toml` `defaultTargets`; candidly discloses unused/conditional files and all `5` scope notes. |
| `res-quasi-excellent.pdf` | 36 | Part 2a: Thm A (`StrictLogResolution`), Cor B–F (`Resolution`, `LogResolutionOfPairs`, `Principalization`, `LocalUniformization`, `LogResolutionOverQuasiExcellent`) | `Desingularization/Main.lean:38,42,46,50,54,58`, `Desingularization/Statements.lean:84–160`, `LogResolutionCharZero.lean` | Lean states all `6` theorems and contains a source-level implementation of `LocalLogResolutionOfRationalAlgebra` (not replayed) where §5 cites `[Tem12, Thm. 1.2.1]` and `[Tem-emb, Thm. 1.1.3]`. |
| `res-local-uniformization.pdf` | 52 | Part 1b: Thm A (Abhyankar monomialization), Cor B (`MonomialChartUniformization`, `strong_embedded_local_uniformization`), Thm PF (`§8`) | `localMonomializationOfTerminalPoints_of_abhyankar`, `MonomialChartUniformization`, `strong_embedded_local_uniformization`, `AlgClosedValuedFields.HasPolynomialFamilyOfNotAbhyankar` | Paper treats Thm PF as external input `I`; Lean contains a source-level implementation of `HasPolynomialFamilyOfNotAbhyankar` across `13` tower properties (pending kernel replay). |
| `res-varieties.pdf` | 158 | Part 1a: Thms 1.1–1.6 (resolution/principalization/embedded resolution over perfect fields, `localRefinementUpToDim`), LU + SC | `resolutionPerfectCharP` (`Main.lean:66`), `forall_logResolutionOfSeparatedFiniteTypeSchemes`, `Desingularization/IdealPrincipalization.lean:53`, `StableChartAdaptedToAxes.lean:6` | Source-level declaration `existsPrincipalization` invokes `localRefinementUpToDim` (`IdealPrincipalization.lean:53-57`), pending kernel replay; `resolutionByOneBlowup_of_existsStableChart` is a separate conditional wrapper. |
| `res-F-finite.pdf` | 116 | Part 2b: Thms 1.1–1.6 (`LogResolutionOfFiniteFrobenius`, `ReducedSncResolutionByOneBlowupOverFFiniteField`, `framesReturnOverFFiniteGround`, `LocalUniformizationThickAllDegrees`, `ChartsAlongAxesAfterGaussExtension`) | `logResolutionFFiniteField`, `resolutionFFiniteField` (`Main.lean:70,74`), `Together/LastLinks/FFinite.lean:45–64`, `ResolutionOverFFiniteField.lean:29` | Statements map cleanly to `Main.lean` + `Together/LastLinks/FFinite.lean` (pending kernel replay). |

---

## 6. Explicit `OPEN` Boundaries

1. **Kernel replay & transitive axiom closure (`OPEN`):** This deposit reports a static reading of the statements and a trust-hole scan; it does not report a kernel replay. Clean-room `lake build` on `leanprover/lean4:v4.33.1`, transitive `#print axioms` checks across the main targets, and multi-kernel replay (`leanchecker`, `nanoda_bin`, `lean4lean`) remain `OPEN` (Phase 2).
2. **Semantic equivalence between companion PDFs and Lean declarations (`OPEN`):** Offline `verify.py` verifies receipt parity (`data/CORRESPONDENCE.json`, `COMPUTED`); mathematical semantic equivalence between the `5` companion PDFs, primary cited literature (`[Tem12]`, `[Tem-emb]`, `[Tem08]`), and Lean declarations remains `OPEN`.
3. **Human mathematical refereeing (`OPEN`):** Line-by-line mathematical refereeing of the `4.53M`-line formalization and the `5` companion PDFs sits outside this static Phase 1 deposit.
