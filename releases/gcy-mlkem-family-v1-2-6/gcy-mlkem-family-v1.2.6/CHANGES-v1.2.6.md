# Changelog from `gcy-mlkem-family-v1.2.5` to `gcy-mlkem-family-v1.2.6`

- **Prior unpublished baseline (`v1.2.5` archive SHA-256):** `919413d16701f4bc7bf3bc481bbce46ae8be13ee8d8800fa57365b93a0403d02`
- **Prior live Zenodo deposit (`v1.2.4`, `10.5281/zenodo.24900452`, archive SHA-256):** `5378651ae90c37bf3ff0e1fbb46abbbc8c53f2d0c0419daf914a9a7b0ac4d9ec` (preserved unchanged).
- **Earlier baseline (`v1.2.3` archive SHA-256):** `98189f310614d4960703743d3c3cb4cbac74d837c942d7c6aea5f32849482bf6` (preserved unchanged).
- **Public release note (`v1.2.6`):** Verification hardening; findings ledger added.
- **Unchanged payloads:** All mathematics, claims, bounds, `LICENSE-CC-BY-4.0.txt`, and all four inner bundle archives (`gcy-mlkem512-dt-proof-v1.2.zip`, `gcy-mlkem768-c10c-cert.zip`, `gcy-mlkem768-dt-replay.zip`, `gcy-mlkem1024-dt-replay.zip`) remain byte-for-byte identical to prior `v1.2.5`.

## File-by-File Status Summary (`v1.2.5` -> `v1.2.6`, see `SHA256SUMS.txt` for final `v1.2.6` digests)

| File | Status (`v1.2.5` -> `v1.2.6`) | Prior SHA-256 (`v1.2.5`) | Unchanged Digest Verification |
|---|---|---|---|
| `CHANGES-v1.2.5.md` | REMOVED (`v1.2.5` -> `v1.2.6`) | `3d64e37f5e724d9b997fbdbf0469b709f5ba32cd4732bc3d96965141e1526680` | Replaced by `CHANGES-v1.2.6.md` |
| `CHANGES-v1.2.6.md` | ADDED (`v1.2.5` -> `v1.2.6`) | `(absent)` | Pinned in `SHA256SUMS.txt` and `verify_mlkem_family.py` |
| `CITATION.cff` | UPDATED (`v1.2.5` -> `v1.2.6`) | `cb63b6458ea1b99ad89ecf9c15307ae900485de023f2e1c79677729b3ecd20eb` | Version `1.2.6`, release note updated |
| `FINDINGS-CLOSURE.md` | ADDED (`v1.2.5` -> `v1.2.6`) | `(absent)` | Findings ledger added |
| `LICENSE-CC-BY-4.0.txt` | UNCHANGED (`v1.2.5` -> `v1.2.6`) | `485c9569f88b1f893356db62d1f13c8a5f9e01b8c56b10d75ff7846bc202ff46` | Byte-identical (`485c9569...202ff46`) |
| `README.md` | UPDATED (`v1.2.5` -> `v1.2.6`) | `03a505499f25d56efbcc71dbb69a616cc811764bd0c35b10e9beffec701efb8f` | Supported `-B -O -I -S` invocation, exit `3`, trusted-channel digest, findings ledger |
| `RELEASE-CHECKLIST.md` | UPDATED (`v1.2.5` -> `v1.2.6`) | `b8c3b508efb5822194953fc137ff72b1aba6369e5e91471056e42c5973f423e0` | Supported `-B -O -I -S` invocation, `v1.2.6` gate rows |
| `SOURCES-AND-HASHES-PUBLIC.json` | UPDATED (`v1.2.5` -> `v1.2.6`) | `c69214fc7f25a256a89aea738b38ffbc6e1e6c9e90847fbdfb0b78392b2788eb` | Version `1.2.6`, prior `v1.2.5` SHA-256 recorded |
| `THIRD-PARTY-NOTICES.md` | UPDATED (`v1.2.5` -> `v1.2.6`) | `aee3e9d07253e2b95123501c50e0c0e60f1ade34e838e35b569604aea96cc494` | Version `1.2.6`; all four V8 MIT blocks unchanged |
| `claims.json` | UPDATED (`v1.2.5` -> `v1.2.6`) | `5c04f364d7a555ca8a7a7e5c8e06bf3aae455c1516237f2635ad9eb045dffb8b` | Version `1.2.6`, synced allowlist and `approved_text_digests` |
| `gcy-mlkem1024-dt-replay.zip` | UNCHANGED (`v1.2.5` -> `v1.2.6`) | `c767af305bd2e2b52b6c6281f98c9f4b4dff234a0d4b513f7fb701a0e3db34ac` | Byte-identical (`c767af30...db34ac`) |
| `gcy-mlkem512-dt-proof-v1.2.zip` | UNCHANGED (`v1.2.5` -> `v1.2.6`) | `a48ac1da04f6bf69af7fc858a18194c2e583eb47c78aec40ed3af3b8068d7446` | Byte-identical (`a48ac1da...8d7446`) |
| `gcy-mlkem768-c10c-cert.zip` | UNCHANGED (`v1.2.5` -> `v1.2.6`) | `9c4a840107c38ebc92ff792427e946932053d00323ece37872e374f23d6c7921` | Byte-identical (`9c4a8401...6c7921`) |
| `gcy-mlkem768-dt-replay.zip` | UNCHANGED (`v1.2.5` -> `v1.2.6`) | `f2345cffa1275259fe1612a76a712cef7e4b3ffb6eae8050576fd97993bea08f` | Byte-identical (`f2345cff...bea08f`) |
| `mlkem-family-public.pdf` | UPDATED (`v1.2.5` -> `v1.2.6`) | `64a36b03d7fa81c03306c0cb7b4a62a42ee348e5f59c481b385da1b88f66202c` | Recompiled from updated `mlkem-family-public.tex` |
| `mlkem-family-public.tex` | UPDATED (`v1.2.5` -> `v1.2.6`) | `4bdd8c60d27c3092d463c1253f117f09eb7799fa8efb47bbf932d6dc537e45a8` | Version `1.2.6`, Section 6 verification hardening notes |
| `scripts/gcy_claims.py` | UPDATED (`v1.2.5` -> `v1.2.6`) | `fa30f215ba391b99e453f81152caccb1cc6dbc77befba5a99eb0511964ca45de` | Library-only direct-execution exit-`2` guard |
| `verify_mlkem_family.py` | UPDATED (`v1.2.5` -> `v1.2.6`) | `45c8f071868f2b954cc3b31afc8f7b0fa1d4d714eea367bec6fb99acdb543ec8` | Verification hardening (`B13-R13`, Stage-0 pins, startup/shadow controls, ledger check) |
