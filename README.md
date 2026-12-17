# Sato–Tate Breaks the Totally Real Barrier, Up to Sign

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25317936](https://doi.org/10.5281/zenodo.25317936)  
**Hexagon:** [hexagon:2612.03305](https://hexagonmath.org/2612.03305)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Sato–Tate Breaks the Totally Real Barrier, Up to Sign*.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/mixed_signature_sato_tate_v201.pdf` | Frozen `v201` manuscript PDF (99 pages) |
| `paper/mixed_signature_sato_tate.tex` | Public LaTeX source for `v201` (with `paper/figs/`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`MixedSatoTate`, `20` unconditional `PROVED` declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`20` unconditional `PROVED`, `0` conditional, `9` rows kept in paper, `0` custom axioms):** Key finite-group steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check (`nanoda 0.4.32`), see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
