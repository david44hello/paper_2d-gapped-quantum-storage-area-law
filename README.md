# 2D Energy Gaps Cap Hidden Quantum Memory and Extend the Entanglement Area Law

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Master record & proofs:** [mathpreprints.org/LIAVY.KBZBV](https://mathpreprints.org/LIAVY.KBZBV)  
**Version:** `v3` (First version: December 17, 2026, 20:57 UTC; v3 posted December 22, 2026, 10:42 UTC — editorial revision adding figures, discussion conjectures, and a clarified Lean 4 scope note)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25522791](https://doi.org/10.5281/zenodo.25522791) · [Zenodo (`v2`): 10.5281/zenodo.25448978](https://doi.org/10.5281/zenodo.25448978) · [Zenodo (`v1`): 10.5281/zenodo.25342342](https://doi.org/10.5281/zenodo.25342342) · [Latest version (Zenodo): 10.5281/zenodo.25342341](https://doi.org/10.5281/zenodo.25342341) · [Hexagon: 2612.03656](https://hexagonmath.org/2612.03656)  
**GitHub release tags:** [`v3`](https://github.com/david44hello/paper_2d-gapped-quantum-storage-area-law/tree/v3) · [`v2`](https://github.com/david44hello/paper_2d-gapped-quantum-storage-area-law/tree/v2) · [`v1`](https://github.com/david44hello/paper_2d-gapped-quantum-storage-area-law/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/README.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_2d-gapped-quantum-storage-area-law/tree/main/timestamps)

[Read the v3 paper](paper/2d_gapped_quantum_storage_area_law_v3.pdf) · [v3 LaTeX source](paper/2d_gapped_quantum_storage_area_law_v3.tex)

## Abstract

We study finite-range, bounded-strength quantum spin Hamiltonians on an $L \times L$ square grid or torus with spectral gap $\Delta > 0$ above the ground space, or above an isolated lowest band, without commuting terms, frustration-freeness, or local gaps. When every $R \times R$ square is exactly erasure-correctable in a $D$-dimensional ground space, we prove $\log D \le C(L/R)^2$ for a constant $C$ depending only on the local parameters and $\Delta$, matched up to constants by planar surface-code patches for $R \le L/10$. Macroscopic squares ($R \ge cL$, fixed $c > 0$) thus force bounded topological degeneracy, and code distance $d \ge 1$ implies $(\log D)\,d \le C'L^2$ for a similar constant $C'$. The bound extends to arbitrary fixed band width under approximate exterior decoders of fidelity at least $1 - \varepsilon$, where small constant infidelity still caps degeneracy for $R \ge cL$. Every pure state in any bounded-dimensional ground space or narrow lowest band obeys the entanglement area law: every region's entropy grows at most linearly with its boundary.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_2d-gapped-quantum-storage-area-law/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 14 of 22 checked statements (Theorem 1.1(3) / sharpness part of Proposition 4.12, Theorem 2.2 Step 1, Theorem 3.3 variable-padding closure, Lemmas 4.2–4.4, 4.8–4.9, Remark 4.11 / Theorem 1.2(3), and Lemmas 5.3–5.6 and 5.10) are proved unconditionally, and 8 (Theorem 1.1 upper bound and parts (1)–(2), Theorem 1.2 upper bound and parts (1)–(2), Theorem 1.3, Corollary 3.4 symmetric-difference and dual-parity parts, Lemma 4.10, and Lemma 5.8) are proved from explicit named hypotheses (standard von Neumann entropy laws, Winter's conditional-entropy continuity bound, angular decoupling from Theorem 3.3, and the Section 5 analytic inputs of Lemmas 5.2 and 5.7 and Corollary 3.4) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 2.1 and 2.2 (Steps 2–3) with Lemma A.1, Theorem 3.1, Proposition 3.2, the full entropic Theorem 3.3, the full Corollary 3.4, and Lemmas 5.2 and 5.7 are not formalized in Lean.

## Contents

- `paper/2d_gapped_quantum_storage_area_law_v3.pdf` — Version v3 preprint (33 pages, US Letter)
- `paper/2d_gapped_quantum_storage_area_law_v3.tex` — LaTeX source for version v3 (with figures in `paper/figures/`)
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/README.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/2d_gapped_quantum_storage_area_law_v3.pdf` and `paper/2d_gapped_quantum_storage_area_law_v3.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (71 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 10:38:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
