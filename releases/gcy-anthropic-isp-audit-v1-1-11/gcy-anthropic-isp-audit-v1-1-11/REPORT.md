# Clean-Room Technical Audit: Anthropic `isp-hilbert-spaces` (Invariant Subspace Problem on $\ell^2$)

- **Package slug:** `gcy-anthropic-isp-audit-v1.1.11` (version `1.1.11`, `release_state: DRAFT`, `publication_authorized: false`)
- **Version Note:** `v1.1.11: verification hardening.`
- **Author:** Sonny (`Go Check Yourself`, `https://gocheckyourself.org`)
- **Audit UTC timestamps:** `2026-12-06T03:56:16Z` (updated `2026-12-06T04:20:59Z` after live remote re-check and pure-Mathlib non-closed negation proof)
- **Upstream repository:** `https://github.com/anthropics/formal-math` (`isp-hilbert-spaces/`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, Apache License 2.0)
- **Upstream attribution (`CITED`):** `isp-hilbert-spaces` is authored by **Anthropic, PBC** (with Anthropic researchers reading, confirming, and improving presentation, and Mathlib4 contributions credited per `NOTICE.md`). Companion mathematical exposition by **Cătălin Badea** (`hexagon:2612.00458v1`, Dec 2026).
- **Headline verdict (`PROVED` / `COMPUTED` / `REVIEWED` / `CONDITIONAL` / `OPEN`):**
  - **`COMPUTED` (replay) / `PROVED` (formalization & Baire proof):** The Lean `4.34.1` formalization (`Solution.onL2`, `Solution.not_ISP`, `Solution.hilbert_space_form`) and our pure-Mathlib wrapper (`GcyAudit.gcy_onL2`, `GcyAudit.gcy_not_ISP`, `GcyAudit.gcy_hilbert_space_form`, whose target statements `GcyOnL2`, `GcyISP`, and `GcyHilbertSpaceForm` use zero upstream symbols and unify directly with `Solution.*`) build cleanly (`8,941` jobs, `exit 0`) on Anthropic's exact pinned Lean toolchain and Mathlib/dependency revisions, and pass **three distinct kernel implementations (Lean's own leanchecker, nanoda, lean4lean)**: official C++ `leanchecker` (`RC=0`), distinct Rust `nanoda_bin` (`56,579` exported cone declarations, `RC=0`, matching Anthropic's `.github/pins/isp-hilbert-spaces.env` commit `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`), and Lean-in-Lean `lean4lean --fresh` (`785,092` declarations across the full imported `GcyIspWrapper` + Mathlib environment, `RC=0`). Both `#print axioms` and a full `55,855`-constant `ConstantInfo` BFS cone census find strictly `[propext, Classical.choice, Quot.sound]`, `0` upstream axioms (`3` core Mathlib axioms), `0` upstream opaques (`43` Mathlib/core opaques), `0` `sorryAx`, `0` `Lean.ofReduceBool`, and `0` `Lean.trustCompiler`. Both planted negative controls fail with exit `1` (`COMPUTED`), a standalone pure-Mathlib file (`lean/GcyIspNonClosedNegation.lean`, compiled separately with `lake env lean`, `COMPUTED`) proves (`PROVED`) the general infinite-dimensional complex Banach-space lemma `GcyNegProof.span_range_not_top` and the $\ell^2$ non-closed refutation `GcyNegProof.not_GcyStrongerNoClosed` via the Baire Category Theorem (`RC=0`, strictly `[propext, Classical.choice, Quot.sound]`), and the offline verifier (`verify.py` + `scripts/gcy_claims.py` `v2.5` + `scripts/gcy_receipts.py` `v1.2` + `claims.json`, `gcy-claims-v2.5`) checks `26/26` sealed files (`0` AST `assert`s) and rejects all negative test cases.
  - **`REVIEWED` / `CONDITIONAL`:** Unfolding every binder confirms the theorem is about **separable infinite-dimensional complex Hilbert space** (`ℓ²(ℕ, ℂ)` and general `(H : Type)` with `InnerProductSpace ℂ H`, `CompleteSpace H`, `TopologicalSpace.SeparableSpace H`, `¬ FiniteDimensional ℂ H`), a **bounded linear operator** (`H →L[ℂ] H`), and **closed nontrivial invariant subspaces** (`IsClosed (M : Set H)`, `M ≠ ⊥`, `M ≠ ⊤`, `∀ x ∈ M, T x ∈ M`) — not merely a Banach space. Because Per H. Enflo (`arXiv:2305.15442v2`, `CITED`) and Charles W. Neville (`arXiv:2307.08176v2`, `CITED`) assert positive solutions for every bounded linear operator on separable Hilbert space over $\mathbb{C}$ (reconciled in §4), their propositions and Anthropic's theorem are logically incompatible over complex scalars $\mathbb{C}$, **conditional on** faithful statement correspondence, authentic replay evidence, and the soundness of the formal verification environment (Lean's type theory/axioms, the three kernel checkers, and Mathlib's definitions).
  - **`OPEN`:** Journal refereeing of Anthropic's companion manuscript (`paper.pdf`) remains pending; optional additional checkers `con-leche` and `con-ron` (reported as passing in `paper.tex`, `CITED`) were not installed on the local replay host, while three kernel checkers (`leanchecker`, `nanoda_bin`, `lean4lean`) already passed.

---

## 1. Source Pin, Toolchain Match & Static Quarantine Scan (`COMPUTED`)

All hashes and git metadata were recorded from a read-only checkout into `data/INTAKE-SUMMARY.json` (`scanned_utc = 2026-12-06T03:18:13Z`; live remote re-check `2026-12-06T04:18:58Z`):

| Field | Value |
|---|---|
| `HEAD` commit | `6bb031d7ecd6f25331359cd20e5d4333f389da9b` (`2026-12-02 10:16:55 -0800`, `Merge pull request #72 from anthropics/isp-hilbert-spaces`) |
| Live remote `HEAD` re-check (`2026-12-06T04:18:58Z`) | `git ls-remote https://github.com/anthropics/formal-math HEAD` -> `6bb031d7ecd6f25331359cd20e5d4333f389da9b` (no newer commits) |
| Underlying PR commit | `9d13dac5bac6f5906b044da4b0d7fb114271117b` (`2026-12-02 17:38:19 +0000`) |
| Root tree SHA (`HEAD^{tree}`) | `2855a2c756dd3a374c3056cd2355fe550c1045d7` |
| Subtree SHA (`HEAD:isp-hilbert-spaces`) | `44ffef49469941ade0c2606751868c3fbeee84c9` |
| Merge diff (`HEAD~1..HEAD`) | `29 files changed, 4486 insertions(+)` (`.github/pins/isp-hilbert-spaces.env`, `README.md`, and 27 files in `isp-hilbert-spaces/`) |
| Upstream `lean-toolchain` | `leanprover/lean4:v4.34.1` (exact match to replay) |
| Upstream `lake-manifest.json` Mathlib & deps | `mathlib` `d13f23b723b8a846827a245b89c10fc7d3f11612` (`inputRev: v4.34.1`), plus all 8 transitive deps (`plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`): **all 9 package commit SHAs match replay `MATCH_ALL_REVS = True`** |
| Upstream `.github/pins/isp-hilbert-spaces.env` | `COMPARATOR_COMMIT=d03acab154d269c06e60e4de7e4cc85deebff94b`, `NANODA_REPO=https://github.com/ammkrn/nanoda_lib.git`, `NANODA_COMMIT=0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` (local tools match these exact SHAs) |
| `isp-hilbert-spaces/` Lean files | `16` `.lean` files, `3,753` total lines (`27` files total in `isp-hilbert-spaces/`) |
| `paper.pdf` SHA-256 | `57bb73fb883701080af9beae9872bea6fed070ccf6ca69501d5713c4f51e0b5f` (`411,332` bytes) |
| `paper.tex` SHA-256 | `68309d3639d304c17cf2cd2f089fad299250f39ec47640c0ddeaa39bf6c626c` (`22,064` bytes, `166` lines) |
| `Statement.lean` SHA-256 | `d605c443484b76988378ffee38e144337673365b63bb1a11206dc29880e6bb11` (`38` lines) |
| `Solution.lean` SHA-256 | `b8e734951c9376337f3f45f4f8915156eaaa0abd9423c7206e52a2574f367674` (`35` lines) |
| `Challenge.lean` SHA-256 | `33d9e8ed15a5efa325147a9e8e42d66c3a18e37467851bf54d25232b8bcfb4fb` (`24` lines; contains Comparator `sorry` stubs only) |
| `DEVIATIONS.md` SHA-256 | `0f3e569a794b9c6c07934d9a58c06b04d78c3181ae728afc7fb80446bd601ac4` (`116` lines) |

**Clean-room lakefile deviation (`REVIEWED`):** Rather than executing Anthropic's `lakefile.toml`, CI scripts, or `Challenge.lean`, the clean-room replay wrote an independent declarative `lakefile.toml` importing the exact same pinned Mathlib commit (`d13f23b723b8a846827a245b89c10fc7d3f11612`), building `Statement`, `Minimal`, `Solution`, and `GcyIspWrapper` with `autoImplicit = false`.

**Static regex scan across the 15 non-`Challenge` `.lean` files (`COMPUTED`):**
- `sorry`: `0`, `axiom`: `0`, `opaque`: `0`, `partial`: `0`, `native_decide`: `0`, `unsafe`: `0`, `implemented_by`: `0`, `extern`: `0`, `set_option`: `0`, `Lean.ofReduceBool`: `0`, `Lean.trustCompiler`: `0`.

---

## 2. Exact Statement Check & Unfolding (`REVIEWED`)

### Verbatim Upstream Statements
- **Paper (`paper.tex`, lines 32–34):**
  > `\begin{theorem}[\texttt{IspMinimal.exists\_no\_invariant\_subspace}]\label{thm:main}`
  > `There is a bounded operator $T$ on $\ell^2$ whose only closed invariant subspaces are $\{0\}$ and $\ell^2$.`
  > `\end{theorem}`
- **Lean (`Statement.lean`, lines 17–37):**
  ```lean
  abbrev L2 : Type := ↥(lp (fun _ : ℕ => ℂ) 2)

  def OnL2 : Prop := ∃ T : L2 →L[ℂ] L2, ∀ M : Submodule ℂ L2,
      IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

  def ISP : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

  def HilbertSpaceForm : Prop :=
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
        ∃ T : H →L[ℂ] H, ∀ M : Submodule ℂ H,
          IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤
  ```

### Unfolded Binders & Mathematical Meaning
1. **Space — Hilbert vs. Banach:**
   - In `OnL2`, `L2` is `↥(lp (fun _ : ℕ => ℂ) 2)`, Mathlib's $\ell^2(\mathbb{N}, \mathbb{C})$ space (`p = 2` over $\mathbb{C}$), carrying Mathlib's `NormedAddCommGroup`, `InnerProductSpace ℂ`, and `CompleteSpace` instances. `Minimal/Main.lean` proves `IspMinimal.ℓ2_separable : TopologicalSpace.SeparableSpace ℓ2` and `IspMinimal.ℓ2_not_finiteDimensional : ¬ FiniteDimensional ℂ ℓ2`.
   - In `ISP` and `HilbertSpaceForm`, `H : Type` carries `[NormedAddCommGroup H]`, `[InnerProductSpace ℂ H]`, `[CompleteSpace H]`, `[TopologicalSpace.SeparableSpace H]`, and `¬ FiniteDimensional ℂ H`.
   - **Finding:** This is **separable, infinite-dimensional complex Hilbert space** ($\ell^2$), not merely a Banach space.
   - **Universe note (informal mathematical consequence, `REVIEWED`):** `(H : Type)` pins `H` to `Type 0`, so `Solution.not_ISP` directly refutes the `Type 0` quantification `Statement.ISP`. Because Lean 4 universes are non-cumulative, `L2 : Type 0` does not directly inhabit `Type u` for `u > 0`. Lifting via `ULift.{u, 0} L2` (together with the standard Hilbert-space isomorphism to $\ell^2(\mathbb{N}, \mathbb{C})$) transfers the counterexample to any higher universe `Type u` as an **informal mathematical consequence**; no separate universe-polymorphic Lean theorem is exported or compiled in `Statement.lean` or `GcyIspWrapper.lean`.
2. **Operator:** `T : H →L[ℂ] H` is Mathlib's `ContinuousLinearMap (RingHom.id ℂ) H H` (a bounded $\mathbb{C}$-linear operator; no explicit norm bound such as `‖T‖ ≤ 1` is exported in `Statement.OnL2`, though upstream `paper.tex` / `Minimal/*.lean` construct a contraction, `CITED`).
3. **Invariant subspace:** `M : Submodule ℂ H` with `IsClosed (M : Set H)` (norm-closed) and `∀ x ∈ M, T x ∈ M`, concluding `M = ⊥ ∨ M = ⊤`.
4. **Pure-Mathlib parity (`COMPUTED`):** `lean/GcyIspWrapper.lean` restates `GcyOnL2`, `GcyISP`, and `GcyHilbertSpaceForm` using zero symbols from `Statement`, `Solution`, or `IspMinimal`, and proves `gcy_onL2`, `gcy_not_ISP`, and `gcy_hilbert_space_form` directly by `Solution.onL2`, `Solution.not_ISP`, and `Solution.hilbert_space_form`.
5. **Proof-route vs. statement deviations (`CITED` / `REVIEWED`):** Upstream `DEVIATIONS.md` (inspected at intake, not redistributed here; `CITED`) notes internal proof-route differences between `paper.tex` and `Minimal/*.lean` (e.g. working via restrictions to $K_N$ rather than explicit $\hat{A}$ operators on $\ell^2$, giving $2\delta_N$ instead of $\delta_N$ in `Tower.limit_step`; finite open cover for $\mu$; packaging intermediate hypotheses in `Tower` instantiated by `Construction.tower`). Because `Statement.OnL2`, `Statement.ISP`, and `Statement.HilbertSpaceForm` unify directly with `GcyAudit.{GcyOnL2, GcyISP, GcyHilbertSpaceForm}` (`COMPUTED`), none alter or weaken the exported theorem statements.

---

## 3. Clean-Room Multi-Kernel Replay (`COMPUTED`), Controls & General Banach Lemma (`PROVED` / `COMPUTED`)

Executed in isolated WSL2 Ubuntu 24.04 using only `.lean` source files from `isp-hilbert-spaces/` (omitting `Challenge.lean` and author build/CI scripts), an independent declarative `lakefile.toml`, and pinned Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`MATCH_ALL_REVS = True` across all 9 packages). External reproduction steps: plain-text `REPRODUCE.md` (no executable shell script shipped); captured historical master log (Stages 1–8 from `2026-12-06`): `logs/wsl_replay.log`; structured stage manifest: `data/STAGE-RECEIPTS.json`. The standalone Baire file (`lean/GcyIspNonClosedNegation.lean`, zero upstream imports) was originally compiled separately (`2026-12-06`, historical executed proof hash `c82be5986b0342988df0f2b3078b6a68cf9be5c4f1007447fe8a3802655bf690` prior to the `v1.1.3` line-80 doc-comment clarification yielding current release hash `e7614ce0a77fb9c599ad4bd6d60473bae4ac7d83be3b901dbbed18518f132a65`, both preserved in `data/STAGE-RECEIPTS.json`; captured log: `logs/nonclosed_negation.log`). `REPRODUCE.md` documents external Stages 1–9 using a fresh external `mktemp -d` workspace and pre-build commit/hash verification against `data/INTAKE-SUMMARY.json`, while keeping the captured `2026-12-06` replay logs intact.

| Stage / Check | Scope | Result | Receipt Log |
|---|---|---|---|
| Clean `lake build` | `Statement`, `Minimal`, `Solution`, `GcyIspWrapper` (`8,941` jobs) | **`LAKE_BUILD_RC=0`** | `logs/lake_build.log` |
| `#print axioms` | `Solution.{onL2, not_ISP, hilbert_space_form}`, `IspMinimal.{exists_no_invariant_subspace, theorem}`, `GcyAudit.{gcy_onL2, gcy_not_ISP, gcy_hilbert_space_form}` | Strictly `[propext, Classical.choice, Quot.sound]` (`WRAPPER_RC=0`) | `logs/wrapper_census.log` |

*(Note — `ISP-R17-04`: In the `ConstantInfo` BFS census above, `upstream=0` vs `core_mathlib` counts follow `lean/GcyIspWrapper.lean`'s `isUpstreamName` namespace-prefix heuristic `IspMinimal`/`Statement`/`Solution` rather than source-module file provenance; module-file origin remains `OPEN`, while the exact `[propext, Classical.choice, Quot.sound]` kernel receipt stands independently.)*
| `ConstantInfo` BFS cone census | Full transitive cone of all `6` root theorems in `GcyIspWrapper` | `total=55855`: `ax=3` (`core_mathlib=3`, `upstream=0`), `op=43` (`core_mathlib=43`, `upstream=0`), `thm=42468`, `def=10981`, `ind=992`, `ctor=1088`, `rec=276`, `quot=4`, `sorryAx=0`, `Lean.ofReduceBool=0`, `Lean.trustCompiler=0` | `logs/wrapper_census.log` |
| Non-closed transfer guard (`COMPUTED`) | `lean/GcyIspNegControl.lean`: omits `IsClosed` (`GcyStrongerNoClosed`) | **`NEG_CONTROL_RC=1`** (`GcyIspNegControl.lean:15:2: error: Type mismatch`): confirms direct proof-term substitution fails, while the Baire theorem in `lean/GcyIspNonClosedNegation.lean` separately establishes falsity | `logs/neg_control.log` |
| Non-closed variant refutation (`PROVED`) & execution (`COMPUTED`) | `lean/GcyIspNonClosedNegation.lean` (zero upstream imports): compiles `GcyNegProof.span_range_not_top` (arbitrary infinite-dimensional complex Banach space `E`) and proves `GcyNegProof.not_GcyStrongerNoClosed` on $\ell^2$ via the Baire Category Theorem | **`NONCLOSED_NEGATION_RC=0`**, strictly `[propext, Classical.choice, Quot.sound]` | `logs/nonclosed_negation.log` |
| Kernel 1: Official C++ `leanchecker` | `Statement`, `Solution`, `GcyIspWrapper` | **`RC=0`** on all three modules | `logs/wsl_replay.log` |
| `lean4export` v3.1.0 | `GcyIspWrapper -- Solution.{onL2, not_ISP, hilbert_space_form} GcyAudit.{gcy_onL2, gcy_not_ISP, gcy_hilbert_space_form}` | **`LEAN4EXPORT_RC=0`**, `16s`, `394,382,141` bytes, `7,338,917` lines, SHA-256 `e1098eb87b5ae0dfd25e60d90da756dc67ecd53e1a7ae8e94adeb39a7a7ef7e3` | `logs/wsl_replay.log` |
| Kernel 2: Rust `nanoda_bin` (`0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`) | Export file above; permitted axioms `[propext, Classical.choice, Quot.sound]` | **`NANODA_RC=0`**, `27s`, `Checked 56579 declarations with no errors` | `logs/nanoda_clean.log` |
| Planted negative control (`nanoda_bin`) | Same export with `Classical.choice` omitted from `permitted_axioms` | **`NANODA_PLANTED_REJECT_RC=1`** (`Error: export file declares unpermitted axiom "Classical.choice"`) | `logs/nanoda_planted_control.log` |
| Kernel 3: Lean-in-Lean `lean4lean --fresh` | `lake env lean4lean --fresh GcyIspWrapper` | **`LEAN4LEAN_RC=0`**, `1,983s`, `checked 785092 declarations` | `logs/lean4lean_run.log` |
| Offline self-verification (`verify.py`) | `26/26` sealed SHA-256 files, `B13-R13` `-B -O -I -S` isolated entrypoint + trusted-start re-exec, `0` AST `assert`s, `claims.json`, `STAGE-RECEIPTS.json`, Lean source invariants, all-prose coverage (`NOTICE.md` + `REPRODUCE.md` + `REVIEW-ALLOWLIST.md` + `FINDINGS-CLOSURE.md`), hygiene, `8` logs, `5`-page root PDF page-tree check, automated + domain + R2 kill tests | **`PASS: gcy-anthropic-isp-audit-v1.1.11 verified (26/26 sealed files, 5/5 dirs, 5-page PDF)`**, `exit 0` (endpoint tree snapshot) | `verify.py` (sole entrypoint) |

### Compiled General Banach-Space Lemma (`GcyNegProof.span_range_not_top`, `PROVED` / `REVIEWED`)
- In `lean/GcyIspNonClosedNegation.lean` (lines 38–67), the compiled lemma
  ```lean
  lemma span_range_not_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (hInf : ¬ FiniteDimensional ℂ E) (f : ℕ → E) :
      Submodule.span ℂ (Set.range f) ≠ ⊤
  ```
  establishes that no countable sequence in an infinite-dimensional complex Banach space `E` spans `E` algebraically (each finite-prefix span is finite-dimensional, hence closed with empty interior by `submodule_interior_empty`, and the Baire Category Theorem `dense_iUnion_interior_of_closed` rules out exhausting `E`).
- **Classical algebraic invariant-subspace consequence (`REVIEWED`):** Taking `f n = (T ^ n) x₀` for any bounded operator `T : E →L[ℂ] E` and any nonzero `x₀ : E` yields a nonzero proper *algebraic* `T`-invariant subspace `Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x₀)`. The underlying argument is classical (Baire 1899); the contribution here is the standalone Mathlib formalization of `span_range_not_top` (compiled and checked as a dependency of `not_GcyStrongerNoClosed`, which depends strictly on `[propext, Classical.choice, Quot.sound]`). Only `span_range_not_top` and the $\ell^2$ specialization `not_GcyStrongerNoClosed` are compiled in `lean/GcyIspNonClosedNegation.lean` (no separate general-`E` operator theorem was added or separately compiled).

Note: Whereas the BFS census (`55,855` constants) and `nanoda_bin` (`56,579` exported declarations) inspect the transitive dependency cone of the `6` target/wrapper theorems, `lean4lean --fresh` re-checks the entire imported `GcyIspWrapper` + Mathlib environment (`785,092` declarations) from scratch. This audit verified the repository across **three distinct kernel implementations (Lean's own leanchecker, nanoda, lean4lean)**. Optional additional checkers `con-leche` and `con-ron` (reported as passing in Anthropic's `paper.tex`, `CITED`) were not installed on the local replay host (`OPEN`).

---

## 4. Primary Literature Context, Reconciliation & Conditional Incompatibility (`CITED` / `REVIEWED` / `CONDITIONAL`)

1. **Per Enflo (1987):** *"On the invariant subspace problem for Banach spaces"*, *Acta Math.* **158** (1987), 213–313 — constructs a Banach space and a bounded linear operator with no nontrivial closed invariant subspace.
2. **C. J. Read (1985):** *"A solution to the invariant subspace problem on the space $\ell_1$"*, *Bull. London Math. Soc.* **17** (1985), no. 4, 305–317 — constructs a bounded linear operator on $\ell^1$ with no nontrivial closed invariant subspace.
3. **Per H. Enflo (`arXiv:2305.15442v2`, 6 Apr 2024; v1 submitted 24 May 2023):** *"On the invariant subspace problem in Hilbert spaces"*.
   - **Verbatim claimed result (Abstract & Introduction, p. 1):** *"In this paper we show that every bounded linear operator $T$ on a Hilbert space $H$ has a closed non-trivial invariant subspace."*
   - **Scope in primary text:** Uses complex scalars $\mathbb{C}$ (e.g., p. 1 spectrum/translation $\lambda I + \mu T$, p. 2 $\langle r, \ell' \rangle = \sum r_j \overline{a_j}$, and p. 3 complex phase factor of modulus $1$ in Eq. `(7)`), separable infinite-dimensional Hilbert space $H$ (p. 4 orthonormal basis $(e_n)$), arbitrary bounded linear operator $T$, and norm-closed nontrivial invariant subspace (p. 3 $\overline{\operatorname{span}}\{T^j y' : j \ge 0\}$).
4. **Charles W. Neville (`arXiv:2307.08176v2`, 21 Jul 2023; v1 submitted 17 Jul 2023):** *"A Proof of the Invariant Subspace Conjecture for Separable Hilbert Spaces"*.
   - **Verbatim claimed result (Theorem 13.1, p. 14, and §1 definition, p. 1):** *"Theorem 13.1. The invariant subspace conjecture holds for separable Hilbert spaces."* Defined in §1 (p. 1) as: *"every bounded linear operator on a complex separable Hilbert space of dimension $= \infty$ sends some proper, closed, non-trivial subspace into itself"*, where a *"non-trivial"* invariant subspace is defined on p. 1 as *"a closed non-zero subspace $V$ of codimension $> 1$, such that $T$ sends $V$ into itself."*
5. **Reconciliation & conditional incompatibility (`REVIEWED` / `CONDITIONAL`):**

   | Axis | Anthropic (`Statement.OnL2` / `Statement.ISP`) | Enflo (`arXiv:2305.15442v2`) | Neville (`arXiv:2307.08176v2`) | Alignment |
   |---|---|---|---|---|
   | Scalar field | Complex ($\mathbb{C}$) | Complex ($\mathbb{C}$, pp. 1–3) | Complex ($\mathbb{C}$, p. 1 & $A^2(\mathbb{C}, D^1)$) | Exact match |
   | Space | Separable $\infty$-dim Hilbert space ($\ell^2(\mathbb{N}, \mathbb{C})$ / `H`) | Separable $\infty$-dim Hilbert space $H$ | Complex separable Hilbert space of dimension $= \infty$ | Exact match |
   | Operator class | Bounded $\mathbb{C}$-linear (`H →L[ℂ] H`) | Every bounded linear operator $T$ on $H$ | Every bounded linear operator on $H$ | Exact match |
   | Subspace hypothesis | Closed (`IsClosed`), `M ≠ ⊥`, `M ≠ ⊤` | Closed non-trivial invariant subspace | Closed non-zero invariant subspace (codim $> 1 \implies M \neq \top$) | Logically incompatible; Neville's condition is stronger. |

   - **Plain consequence (`REVIEWED` / `CONDITIONAL`):** Under this four-axis comparison over $\mathbb{C}$, Anthropic's formalized existence claim (`Solution.onL2` / `Solution.not_ISP`) and the all-operator positive claims of Enflo (`arXiv:2305.15442v2`) and Neville (`arXiv:2307.08176v2`) are **logically incompatible over complex scalars $\mathbb{C}$, conditional on** faithful statement correspondence, authentic replay evidence, and the soundness of the formal verification environment (Lean's type theory/axioms, the three kernel checkers, and Mathlib's definitions).
6. **Cătălin Badea (Dec 2026):** *"A Hilbert space operator without non-trivial closed invariant subspaces: The coupled-block construction explained"*, Hexagon (`hexagon:2612.00458v1`) — self-contained human-readable exposition of the coupled-block quasinilpotent (`CITED` from Badea) counterexample on $\ell^2$.
7. **René-Louis Baire (1899):** Baire Category Theorem — used in `lean/GcyIspNonClosedNegation.lean` (`GcyNegProof.span_range_not_top` / `not_GcyStrongerNoClosed`).

---

## 5. Scope & Open Boundaries (`OPEN`)

1. **Artifact scope (`REVIEWED`):** This deposit archives only the audit documentation, pure-Mathlib wrapper/controls, captured replay logs, structured receipt manifest, claim manifest, `FINDINGS-CLOSURE.md`, and offline verifier (`verify.py`); it does not redistribute `anthropics/formal-math`, `verify.py` checks sealed hashes, structured receipts, Lean source invariants, and captured logs offline rather than re-running Lean locally, and the audit did not perform a line-by-line human mathematical refereeing of `Minimal/*.lean` or `paper.pdf` (relying instead on the three-kernel machine checks and static quarantine scan).
2. **PDF rendering boundary (`REVIEWED`):** `paper/gcy-anthropic-isp-audit-v1.1.11.pdf` is a `5`-page compiled PDF presentation of `paper/gcy-anthropic-isp-audit-v1.1.11.tex`; `verify.py` checks file existence, `%PDF-`/`%%EOF` markers, root page-tree `/Count` (`5` pages), `SHA256SUMS.txt` digest, and automated `gcy-claims-v2.5` PDF pre-release stamp scanning, while full semantic verification of the rendered PDF sits outside `verify.py`'s automated boundary (requiring final human PDF inspection; `paper/gcy-anthropic-isp-audit-v1.1.11.tex` is verified directly against `claims.json`).
3. **Proof-assistant scope (`OPEN`):** This deposit does not port Anthropic's operator construction to another proof assistant (e.g., Rocq or Isabelle/HOL) (`OPEN`); however, the Lean `4.34.1` proof term has already been checked outside Lean's C++ kernel by distinct kernel implementations Rust `nanoda_bin` (`56,579` declarations) and Lean-in-Lean `lean4lean --fresh` (`785,092` declarations) against pure-Mathlib wrapper statements.
4. **Journal refereeing (`OPEN`):** Journal refereeing of Anthropic's companion manuscript (`paper.pdf`) remains pending (`OPEN`).
5. **Additional external checkers (`OPEN`):** Optional additional external checkers cited in Anthropic's `paper.tex` (`con-leche` and `con-ron`, `CITED`) were not installed on the local replay host (`OPEN`); three kernel checkers (`leanchecker`, `nanoda_bin`, `lean4lean`) already passed.
