# Gapped 2D Systems Cannot Hide Growing Memory from Macroscopic Squares, and Bounded Degeneracy Forces an Area Law

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/2d_gapped_quantum_storage_area_law_v1.pdf`](paper/2d_gapped_quantum_storage_area_law_v1.pdf), `v1`) and public LaTeX source ([`paper/2d_gapped_quantum_storage_area_law.tex`](paper/2d_gapped_quantum_storage_area_law.tex)) for *Gapped 2D Systems Cannot Hide Growing Memory from Macroscopic Squares, and Bounded Degeneracy Forces an Area Law*.

## Summary

We consider finite-range, bounded-strength quantum spin Hamiltonians on an `L × L` square grid or torus with a spectral gap `Δ > 0` above the ground space (or above an isolated lowest energy band), without assuming commuting terms, frustration-freeness or local gaps. First, if the `D`-dimensional ground space is exactly erasure-correctable on every `R × R` square, then `log D ≤ C (L / R)²`, with `C` independent of `D`, `L` and `R`; for `R ≤ L / 10` this geometric bound is attained up to a constant factor by planar surface-code patches. Thus ground spaces that are correctable on macroscopic squares (`R ≥ c L`) have degeneracy bounded independently of the system size, and a ground space of code distance `d` satisfies `(log D) · d ≤ C′ L²`. Second, the bound extends to an isolated lowest band of fixed width when each square admits only an approximate decoder with entanglement fidelity at least `1 − ε`, with `ε` below a fixed threshold: then `log D ≤ C (L / R)² · [1 + √ε · min{R², log D}]`, so a fixed small infidelity still gives bounded degeneracy on macroscopic squares. Third, if the ground space, or a sufficiently narrow lowest band, has dimension at most `g`, then every pure state `ψ` in it obeys the area law `S_ψ(A) ≤ C · |∂A|` for every set of sites `A`, with `C` depending only on the local parameters, `Δ` and `g`. This extends the recent two-dimensional area law for unique gapped ground states to degenerate ground spaces. The proofs combine local collar estimates that are uniform in the dimension of an exterior bath with an angular decoupling bound that holds down to a constant radius.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/2d_gapped_quantum_storage_area_law_v1.pdf` | Frozen `v1` manuscript PDF (28 pages) |
| `paper/2d_gapped_quantum_storage_area_law.tex` | Public LaTeX source for `v1` |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, and repository metadata |

## Rights

Manuscript (`paper/`) and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.
