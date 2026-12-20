# Gapped 2D Systems Cannot Hide Growing Memory from Macroscopic Squares, and Bounded Degeneracy Forces an Area Law

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 17, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448978](https://doi.org/10.5281/zenodo.25448978) · [Zenodo (`v1`): 10.5281/zenodo.25342342](https://doi.org/10.5281/zenodo.25342342) · [Latest version (Zenodo): 10.5281/zenodo.25342341](https://doi.org/10.5281/zenodo.25342341)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_2d-gapped-quantum-storage-area-law/tree/v2) · [`v1`](https://github.com/david44hello/paper_2d-gapped-quantum-storage-area-law/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_2d-gapped-quantum-storage-area-law/tree/main/timestamps)

[Read the v2 paper](paper/2d_gapped_quantum_storage_area_law_v2.pdf) · [v2 LaTeX source](paper/2d_gapped_quantum_storage_area_law_v2.tex)

## Summary

We consider finite-range, bounded-strength quantum spin Hamiltonians on an `L × L` square grid or torus with a spectral gap `Δ > 0` above the ground space (or above an isolated lowest energy band), without assuming commuting terms, frustration-freeness or local gaps. First, if the `D`-dimensional ground space is exactly erasure-correctable on every `R × R` square, then `log D ≤ C (L / R)²`, with `C` independent of `D`, `L` and `R`; for `R ≤ L / 10` this geometric bound is attained up to a constant factor by planar surface-code patches. Thus ground spaces that are correctable on macroscopic squares (`R ≥ c L`) have degeneracy bounded independently of the system size, and a ground space of code distance `d` satisfies `(log D) · d ≤ C′ L²`. Second, the bound extends to an isolated lowest band of fixed width when each square admits only an approximate decoder with entanglement fidelity at least `1 − ε`, with `ε` below a fixed threshold: then `log D ≤ C (L / R)² · [1 + √ε · min{R², log D}]`, so a fixed small infidelity still gives bounded degeneracy on macroscopic squares. Third, if the ground space, or a sufficiently narrow lowest band, has dimension at most `g`, then every pure state `ψ` in it obeys the area law `S_ψ(A) ≤ C · |∂A|` for every set of sites `A`, with `C` depending only on the local parameters, `Δ` and `g`. This extends the recent two-dimensional area law for unique gapped ground states to degenerate ground spaces. The proofs combine local collar estimates that are uniform in the dimension of an exterior bath with an angular decoupling bound that holds down to a constant radius. To the extent permitted by Mathlib, these results are verified in Lean.

## Contents

- `paper/2d_gapped_quantum_storage_area_law_v2.pdf` — Version v2 preprint (27 pages, US Letter)
- `paper/2d_gapped_quantum_storage_area_law_v2.tex` — Standalone LaTeX source for version v2
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/2d_gapped_quantum_storage_area_law_v2.pdf` and `paper/2d_gapped_quantum_storage_area_law_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (71 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:49:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980921** (`2026-12-20 11:52:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
