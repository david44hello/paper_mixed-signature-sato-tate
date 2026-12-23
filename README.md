# Sato–Tate Breaks the Totally Real Barrier, Up to Sign

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v2
**Permanent record:** https://mathpreprints.org/MPMKU.TXBFR
**Zenodo DOI (v2):** https://doi.org/10.5281/zenodo.25548876
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25317936
**Hexagon preprint:** https://hexagonmath.org/2612.03305
**Timestamp proofs:** https://github.com/david44hello/paper_mixed-signature-sato-tate/tree/main/timestamps

[Read the v2 paper](paper/mixed_signature_sato_tate_v2.pdf) · [v2 LaTeX source](paper/mixed_signature_sato_tate_v2.tex)

## Abstract

Over a mixed-signature number field, one with both real and nonreal embeddings, the automorphy of elliptic curves and of their symmetric powers remains largely open. For non-CM elliptic curves over a totally real field F, without modularity assumptions or excluded j-invariants, we nevertheless prove the folded Sato–Tate law for the absolute normalized trace in every Frobenius conjugacy class, over every intermediate field E of a finite Galois extension L/F that is solvable over a totally real or CM Galois subextension, mixed-signature E included, and over every cyclic tower above E. We pinpoint the exact 2-primary subnormal centralizer obstruction to isolating classes by our signed descent method; when it vanishes, the signed Sato–Tate law for one curve and the joint law for two geometrically nonisogenous curves hold in every class. We further characterize cyclic-tower induction via prime-power centralizers for solvable groups and central covers of A₄, S₄, A₅, S₅, derive exact all-place completed functional equations for all symmetric powers twisted by arbitrary native GL₂ cusps over mixed fields, construct realizations for every finite solvable intrinsic group at arbitrary Fitting height, and establish local and zero-counting criteria for strong automorphic base change.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mixed-signature-sato-tate/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 20 checked statements (the group partition into parts B_g in Theorem A.2 and stable-closure properties in Sections 3.5 and 4.1, accessible and subnormal subgroups and Wielandt's join theorem in Sections 1.3 and 4.1, normal two-groups in Section 3.7, semicircle moments of C_j in Section 1.2, and identities (3.5) and (4.2)) are proved unconditionally using only Lean's three standard axioms. Theorems A–E themselves, which rest on automorphic representations, base change, completed L-functions, and character-theoretic arguments, are not formalized in Lean as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:02:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
