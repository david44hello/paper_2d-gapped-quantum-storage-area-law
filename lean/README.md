# Lean 4 Formalization (`QuantumStorageAreaLaw`)

Lean `v4.35.0` + Mathlib formalization of the finite-dimensional operator algebra, geometric combinatorics, sharpness construction, and theorem assemblies from *Gapped 2D Systems Cannot Hide Growing Memory from Macroscopic Squares, and Bounded Degeneracy Forces an Area Law*.

**Scope at a glance:** 22 verified declarations with 0 custom axioms (`propext`, `Classical.choice`, `Quot.sound` only): **14 unconditional** proofs from Mathlib alone, plus **8 conditional** theorems parameterized by up to four explicit named hypothesis interfaces in `QuantumStorageAreaLaw/Defs/Entropy.lean` (`QuantumEntropyLaws`, `AngularDecouplingInput`, `AFWContinuityInput`, `AllStatesAnalyticInput`). See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the auditor guide and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the claim-by-claim map.

## How to verify

From `lean/`:

```bash
bash scripts/check.sh
```

This single command verifies the nine frozen statement/build files against `FROZEN_STATEMENTS_SHA256SUMS`, scans the source tree and `CLAIM_MAP.tsv`, builds `QuantumStorageAreaLaw`, and runs `scripts/audit.py` (which generates independent axiom probes for all 22 mapped declarations and confirms they match `AUDIT.md`). On success, the final output line is:

PASS Build, source scan and mapped declaration audit.

To inspect the `#check` types and `#print axioms` output directly for all 22 declarations, run:

```bash
lake env lean PrintAxioms.lean
```

## Formalization scope (22 verified theorems, 0 custom axioms)

The package verifies **22** declarations in `QuantumStorageAreaLaw/Paper/Statements.lean` (matched in type against `comparator/Challenge.lean`):

- **14 unconditional `PROVED` theorems** (pure Mathlib, zero supplementary analytic or entropy hypotheses):
  - `thm_2_2_step1_compression` (Theorem 2.2 Step 1: exterior spectral energy compression)
  - `thm_3_3_variable_padding` (Theorem 3.3 core engine: variable-padding width and dyadic induction closure on natural base scales)
  - `lem_4_2_exact_pin` (Lemma 4.2: exact exterior pin)
  - `lem_4_3_padding` (Lemma 4.3: open-boundary padding with explicit product projection)
  - `lem_4_4_checkerboard_separation` (Lemma 4.4: checkerboard partition and same-color separation on open grids and periodic tori)
  - `thm_1_1_sharpness` (Theorem 1.1(3) / Proposition 4.12: range-2 commuting-projector planar surface-code patches with exact gap 1 and $\log D \ge (\log 2 / 100)(L / R)^2$)
  - `lem_4_8_approx_pin` (Lemma 4.8: Heisenberg-dual approximate exterior pin)
  - `lem_4_9_approx_spectral` (Lemma 4.9: pinned Hamiltonian spectral stability)
  - `rem_4_11_pure_state_fidelity` (Remark 4.11 / Theorem 1.2(3): unconditional 4-state CPTP channel proof of $F_e(\mathcal{N}) \ge 1 - 2\eta$ plus Nielsen deduction)
  - `lem_5_3_packing` (Lemma 5.3: bad-box volume-packing bound)
  - `lem_5_4_near_diag` (Lemma 5.4: almost-commuting Hermitian contractions are almost diagonal)
  - `lem_5_5_pins_all` (Lemma 5.5: Powers–Størmer inequality and exterior pins)
  - `lem_5_6_pinned_spectrum` (Lemma 5.6: pinned spectrum and band/complement Rayleigh separation on the original subspaces)
  - `lem_5_10_isoperimetry` (Lemma 5.10: elementary 2D isoperimetry and open-grid padding edge bound)
- **2 theorems `PROVED GIVEN QuantumEntropyLaws`**:
  - `cor_3_4_symm_diff_and_contour` (Corollary 3.4: symmetric-difference subadditivity and even dual-vertex parity)
  - `lem_5_8_frame` (Lemma 5.8: operator frame lower bound and entropy transfer)
- **6 headline / transfer theorems `PROVED GIVEN` explicit named hypothesis interfaces**:
  - `thm_1_1_exact_storage`, `thm_1_1_const_degeneracy`, `thm_1_1_hamming_tradeoff` (given `AngularDecouplingInput` and `QuantumEntropyLaws`)
  - `lem_4_10_cmi_transfer` (given `AFWContinuityInput` and `QuantumEntropyLaws`)
  - `thm_1_2_approx_storage` (given `AngularDecouplingInput`, `AFWContinuityInput`, and `QuantumEntropyLaws`)
  - `thm_1_3_all_states_area` (given `AllStatesAnalyticInput` and `QuantumEntropyLaws`; proves Corollary 5.9 inline in `GoodBoxes.lean`)

Only these four explicit named structures (`QuantumEntropyLaws`, `AngularDecouplingInput`, `AFWContinuityInput`, `AllStatesAnalyticInput`) appear as hypotheses of the conditional Lean theorems (never as axioms). Upstream analytic results in the paper (Theorem 2.1, Theorem 2.2 Steps 2–3, Theorem 3.1, Proposition 3.2, full Theorem 3.3, Lemmas 5.2, 5.7, and A.1) are unformalized upstream derivations rather than separate assumptions of the Lean types; see [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

---

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [../LICENSE](../LICENSE).
