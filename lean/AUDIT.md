# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 16 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MixedSatoTate.formula_3_5` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.formula_4_2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec1_2_C_two_cos` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec1_2_even_mean_zero_plus` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec1_2_iteration` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec1_2_mean_zero` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec1_2_measures` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec1_3_accessible` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec3_5_conj` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec3_5_lines_constant` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec3_5_orbit_fills_part` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec3_5_p_part` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec3_5_partition` | 3, 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec3_7_p_group` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec4_1_closure` | 13, 15, 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec4_1_join` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec4_1_map` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec4_1_normal_generator` | 15, 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec4_1_subgroup` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.sec4_1_subnormal_normal_generator` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
