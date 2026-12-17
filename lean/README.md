# Lean proofs: finite-group and Chebyshev steps of symmetric powers over fields of mixed signature

This folder proves in Lean 4 selected steps of the paper, stated with Lean's mathematical library: the finite-group facts behind the partition of Theorem A.2 (stable closures of elements, their behaviour under subgroups and surjections, the parts B_g = g A_y' and the fact that they partition the group), the equivalence of accessible and subnormal subgroups in a finite solvable group, the join of two subnormal subgroups of a finite solvable group, the case of a normal p-group, the Chebyshev polynomials C_j with their semicircle moments, the identity (3.5) on traces, and the group-ring identity (4.2). Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. Theorems A–E themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 20 distinct declarations across 16 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
