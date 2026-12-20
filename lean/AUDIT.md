# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `QuantumStorageAreaLaw.cor_3_4_symm_diff_and_contour` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_4_10_cmi_transfer` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_4_2_exact_pin` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_4_3_padding` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_4_4_checkerboard_separation` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_4_8_approx_pin` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_4_9_approx_spectral` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_5_10_isoperimetry` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_5_3_packing` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_5_4_near_diag` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_5_5_pins_all` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_5_6_pinned_spectrum` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.lem_5_8_frame` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.rem_4_11_pure_state_fidelity` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.thm_1_1_const_degeneracy` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.thm_1_1_exact_storage` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.thm_1_1_hamming_tradeoff` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.thm_1_1_sharpness` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.thm_1_2_approx_storage` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.thm_1_3_all_states_area` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.thm_2_2_step1_compression` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumStorageAreaLaw.thm_3_3_variable_padding` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
