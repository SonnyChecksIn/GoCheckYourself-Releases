# GCY Release-Gate Checklist (`gcy-p94-hodge-ym8-e220-nokang-v1`)

This bundle is constructed to satisfy all 13 GCY release-gate rules prior to any external deposit:

| Gate # | Rule | Bundle Implementation & Verification Path |
|---:|---|---|
| 1 | Self-contained directory & deterministic archive | All `22` files reside under `gcy-p94-hodge-ym8-e220-nokang-v1/` with LF line endings and fixed archive timestamps. |
| 2 | 1-to-1 `SHA256SUMS.txt` integrity | `SHA256SUMS.txt` covers all `21` payload files 1-to-1; checked by `sha256sum -c SHA256SUMS.txt` and `scripts/verify_bundle.py` Stage 0. |
| 3 | No symlinks & no duplicate manifest entries | `scripts/verify_bundle.py` walks without following symlinks and refuses any symlink file/directory or duplicate manifest path. |
| 4 | Pinned input digests (`inputs/MANIFEST.sha256`) | All `5` bundled JSONs (`alg1_all_certificates.json`, `certs_n8_nokang.json`, `exceptional_n8.json`, `hodge_nonabelian_certificates.json`, `w110_witnesses.json`) match `inputs/MANIFEST.sha256` and the SHA-256 constants pinned inside `scripts/verify_ym8_e220_bridge.py`. |
| 5 | Pure Python 3 stdlib, zero AST `assert`, zero float literals | `scripts/verify_bundle.py` and `scripts/verify_ym8_e220_bridge.py` pass AST inspection (`0` `ast.Assert`, `0` float literals) and run under `python3 -u -B -O -I`. |
| 6 | Stage 0 temporary-copy execution & `zero_write=True` | `scripts/verify_bundle.py` copies the verified tree into a temporary directory before executing `scripts/verify_ym8_e220_bridge.py` and verifies identical pre/post directory snapshots on both trees. |
| 7 | Planted Python negative controls | `scripts/verify_ym8_e220_bridge.py` Stage 6 runs `9/9` isolated `python3 -B -O -I` planted negative controls and requires each to exit `1`. |
| 8 | Standalone zero-Mathlib Lean `4.34.1` replay | `lean/` (`lean-toolchain = leanprover/lean4:v4.34.1`) builds cleanly under `lake build -- -DwarningAsError=true`, passes `lake env leanchecker VerifyAll`, passes `CheckReplay.lean` at `trustLevel = 0` (`0 Classical.choice`, `0 sorryAx`), and rejects `4/4` controls in `PlantedFault.lean` (`exit 1`). |
| 9 | Conditional headline & explicit label precision | Headline states *"conditional on H1–H4, H7, the cited theorems of Hironaka, Conte–Murre, and Deligne, and the unchecked geometric steps of `gcy-p83` ($Z'' \sim_{\mathrm{bir}} Z''_{\mathrm{mod}}$ and dominance/birationality of $\Psi$)"*; `conic_bundle_parametrization_identity` is labelled `PROVED (polynomial identity)` while dominance/birationality is labelled `CONDITIONAL (geometry)`. |
| 10 | Verbatim `[MMRV26]` deletion quotations | `MANUSCRIPT.md` §4 quotes `[MMRV26]` (`arXiv:2609.27301v2`) Def. 3.10, Def. 3.11, Rem. 3.12, and Prop. 3.8 verbatim for deletion of $\varepsilon_{220} = (110)$. |
| 11 | Zero banned words & zero hype | Enforced by `scripts/verify_bundle.py` across all public documents (all five prohibited hype words absent). |
| 12 | Zero local paths, zero PII, zero AI credit | Enforced by `scripts/verify_bundle.py`; author is `"Sonny"` only, AI-agnostic methodology boilerplate is included, and all local drive paths/emails/AI vendor names are absent. |
| 13 | Standard `LICENSE` & `CITATION.cff` + cross-file parity | `LICENSE` (`CC-BY-4.0`) and `CITATION.cff` (`1.2.0`) match `README.md` and `MANUSCRIPT.md` on slug, author, scope, and cited references. |
