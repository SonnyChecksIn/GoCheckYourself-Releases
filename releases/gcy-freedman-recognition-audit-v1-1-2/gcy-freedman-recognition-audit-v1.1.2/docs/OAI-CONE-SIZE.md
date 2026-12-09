# OAI Cone Size Breakdown (`OAI-CONE-SIZE.md`)

- **Status:** `COMPUTED` (static transitive `import` closure on `openai-math/lean/` at commit `231fff3d` + kernel BFS receipt from `logs/freedman_audit.log`).

## 1. Summary: `OAI`-Authored Size vs Kernel BFS Cone

Contrary to any concern that `homeomorphic_of_homotopy` might be a small wrapper or Mathlib re-export, OpenAI's own library closure for `SmoothSphere.lean` spans **579 `OAI` `.lean` files and 70,009 non-comment, non-blank lines (~70,000 lines)** (all added in Family 381 commit `14ea6cac`). Dropping the two imports used only by `homotopy_of_H2` leaves the **565-file / 68,887-line reduced source-import closure** associated with `homeomorphic_of_homotopy` (`SmoothSphere.lean` itself is `105` non-comment lines of code in a `132`-line file; two closure files adapt Mathlib code and carry `"Parts adapted from Mathlib"`):

| Scope | `OAI` `.lean` files | Raw lines | Non-comment, non-blank LOC | Top-level `OAI` source decls |
|---|---:|---:|---:|---:|
| **Full `SmoothSphere.lean` `OAI` transitive closure** (includes `homotopy_of_H2` / `homeomorphic_of_H2`) | **579** | **85,259** | **70,009** | **8,704** |
| **Reduced source-import closure associated with `homeomorphic_of_homotopy`** (closure minus the two imports used only by `homotopy_of_H2`) | **565** | **83,943** | **68,887** | **8,442** |

- **Direct non-`OAI` imports (`Mathlib` / `Lean` / `Std` / `Init`):** `106` direct module imports across the `579`-file closure.
- **Runtime kernel BFS census (`freedman_audit.log:79`):**
  - `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy` (`SPHERE_HOMO_STATS`): **`71,376`** total reachable constants (`ax = 3`, `op = 41`, `thm = 54,294`, `def = 13,758`, `ind = 1,421`, `ctor = 1,536`, `rec = 319`, `quot = 4`), combining `OAI`-authored declarations (plus Lean-generated `._proof_*` / auxiliary terms) with Mathlib/Std/Init constants.
  - `GcyFreedmanAudit.gcy_smooth_top_poincare_4` (`GCY_FREEDMAN_STATS`): **`71,378`** total reachable constants (`+1 def`, `+1 thm`).
  - **`OAI.*` `opaqueInfo` constants in this cone:** **`0`** (all `41` `opaqueInfo` entries belong to Mathlib/Lean core).

*(Note: the static `OAI`-file import closure above separates OpenAI's own library 100% from Mathlib/Std/Init imports; two closure files—`OAI/AlgebraicTopology/SingularChains/Singular.lean` and `OAI/AlgebraicTopology/SimplexGeometry/Coordinates.lean`—carry `"Parts adapted from Mathlib"` headers.)*

---

## 2. Largest `OAI` Subsystems in the `SmoothSphere.lean` Closure

| `OAI` subsystem (`OAI.*`) | Files | Raw lines | Non-comment LOC | Top-level source decls | Role in proof |
|---|---:|---:|---:|---:|---|
| `OAI.DifferentialTopology.Handles` | 300 | 47,075 | 38,801 | 4,245 | Morse lift, handle decomposition, handle slides, finger moves, Whitney disk reduction, tower disk filling |
| `OAI.GeometricTopology.Shrinking` | 16 | 2,535 | 2,126 | 153 | Relative Bing shrinking (`BingCondition`, `QuotientWithNullFibers`, `QuotientComparison`, uniform limits) |
| `OAI.GeometricTopology.TorusSubdivision` | 16 | 2,090 | 1,723 | 308 | Grope / torus subdivision for tower construction |
| `OAI.AlgebraicTopology.SingularChains` | 15 | 1,684 | 1,443 | 358 | Singular homology (used by `homotopy_of_H2`) |
| `OAI.AlgebraicTopology.VanKampen` | 8 | 1,557 | 1,208 | 202 | Seifert–van Kampen / fundamental-group tools |
| `OAI.AlgebraicTopology.AugmentedSingular` | 10 | 1,184 | 958 | 201 | Augmented singular chains (used by `homotopy_of_H2` / Euler) |
| `OAI.AlgebraicTopology.SimplexHomotopy` | 13 | 1,142 | 924 | 177 | Simplicial homotopy infrastructure |
| `OAI.GeometricTopology.Schoenflies` | 7 | 1,035 | 913 | 128 | Topological Schoenflies / ball recognition |
| `OAI.GeometricTopology.TorusInsertion` | 6 | 1,050 | 859 | 147 | Torus insertion into neighborhoods |
| `OAI.GeometricTopology.InvarianceOfDomain` | 9 | 1,039 | 836 | 76 | Brouwer invariance of domain |
| `OAI.GeometricTopology.TorusEmbedding` | 9 | 986 | 833 | 123 | Torus coordinates & embeddings |
| `OAI.AlgebraicTopology.LocalHomology` | 9 | 833 | 710 | 172 | Local homology / orientation |
| `OAI.GeometricTopology.EmbeddedArc` | 8 | 835 | 697 | 74 | Embedded arcs & isotopy |
| `OAI.GeometricTopology.NestedDecomposition` | 6 | 830 | 680 | 60 | Nested compact decompositions |
| `OAI.GeometricTopology.TorusCompression` | 8 | 738 | 618 | 71 | Torus compression |
| `OAI.GeometricTopology.TorusReplacement` | 4 | 725 | 573 | 85 | Torus replacement / capping |
| Remaining ~60 `OAI` topology / calculus modules | 135 | 21,217 | 17,039 | 1,484 | Smooth retracts, Sard, ambient isotopies, ball pairs, compact graphs, sphere engulfing, `SmoothSphere.lean` |
| **Total (`SmoothSphere.lean` closure)** | **579** | **85,259** | **70,009** | **8,704** | **Independent of `OAI.Yamabe` gauge theory (uses only `FourSphere.lean`)** |

## 3. Why the Cone Has This Size
- Mathlib provides only general point-set topology, `ChartedSpace`/`IsManifold`, `HomotopyEquiv`, and `Homeomorph` — zero 4-manifold handle calculus, zero Morse decomposition, zero Bing shrinking, and zero topological Schoenflies / invariance of domain.
- Consequently, `OAI` built ~39k non-comment LOC of handle calculus (`OAI.DifferentialTopology.Handles`), ~11k+ non-comment LOC of geometric topology (Bing shrinking, torus subdivision/insertion/compression/replacement, Schoenflies, invariance of domain, compact graphs, smooth embeddings), and ~7k+ non-comment LOC of differential topology (smooth retracts, Sard, ambient transversality, isotopy extension) from scratch on top of Mathlib.
- None of `OAI.Yamabe`'s gauge-theory, Dirac/Seiberg–Witten, Sobolev, or Uhlenbeck compactness modules enter this closure (`OAI.Yamabe.FourSphere` is 13 non-comment LOC defining `Coord4` and `Sphere4` as `@[reducible]` Mathlib `abbrev`s).
