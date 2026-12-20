# What to Read First (Auditor Guide)

A short reading path for independently auditing `QuantumStorageAreaLaw` against the paper.

## 1. Definitions and explicit input interfaces (`QuantumStorageAreaLaw/Defs/`)

1. [Defs/Lattice.lean](QuantumStorageAreaLaw/Defs/Lattice.lean): `Geometry` (`openGrid` and `torus`), graph distance `distL1`, sup-norm distance `distInf`, `edgeBoundaryCard`, `openGridPaddingEdges`, `ambBoundaryCard`, `IsInterval`, `IsSquare`, `IsRectBounded`, and `IntervalPartition`.
2. [Defs/QuantumSpin.lean](QuantumStorageAreaLaw/Defs/QuantumSpin.lean): `Config`, `SpinOp`, `vecInner`, `vecNormSq`, `OpNormLe`, `MatrixLe`, `IsOrthProj`, `ketBra`, `embedOp`, `embedExtOp`, `AdmissibleHam`, `HasGappedBand`, `HasUniqueGroundState`, `RangeIsometry`, `IsCorrectable`, `CPTPMap`, `entFidelity`, `pureTraceDist`, and `IsDeltaCommuting` / `IsDeltaBad`. Note: the docstring on `approxPinOp` refers to "Lemma 4.7" for the approximate exterior pin; the corresponding lemma in the paper is Lemma 4.8 (the definition file is kept untouched to preserve exact hash identity with `FROZEN_STATEMENTS_SHA256SUMS`).
3. [Defs/Entropy.lean](QuantumStorageAreaLaw/Defs/Entropy.lean): The four explicit named hypothesis structures entering the 8 conditional theorems (zero custom axioms):
   - `QuantumEntropyLaws`: standard finite-dimensional von Neumann entropy laws (nonnegativity, dimension bound, purity, strong subadditivity, maximally mixed reference, frame concavity) passed as a parameter, not an axiom.
   - `AngularDecouplingInput`: cell-level angular decoupling consequence of Theorem 3.3 entering Theorems 1.1–1.2.
   - `AFWContinuityInput`: Winter (2016) Lemma 2 pure-state conditional-entropy continuity entering Lemma 4.10 and Theorem 1.2.
   - `AllStatesAnalyticInput`: Section 5 analytic estimates (Lemmas 5.2, 5.7, and local area consequence of Corollary 3.4) entering Theorem 1.3.

## 2. Locked theorem statements and claim map

- [Paper/Statements.lean](QuantumStorageAreaLaw/Paper/Statements.lean): All 22 verified theorem statements, with theorem types compared against `comparator/Challenge.lean` (identical elaborated types; proof imports and bodies live in `Statements.lean` and `Proofs/`).
- [CLAIM_MAP.tsv](CLAIM_MAP.tsv): Row-by-row map between paper claims/lines and Lean declarations, including explicit scope notes.
- [FROZEN_STATEMENTS_SHA256SUMS](FROZEN_STATEMENTS_SHA256SUMS): Frozen SHA-256 digest of the 9 statement/build/comparator definition files.

## 3. Proof architecture (`QuantumStorageAreaLaw/Proofs/`)

- **Core spectral & compression algebra:** `MatrixCore.lean`, `Compression.lean` (Theorem 2.2 Step 1), `AngularEngine.lean` (Theorem 3.3 variable-padding engine and Corollary 3.4).
- **Exact and approximate pins, padding, checkerboard, and sharpness:** `ExactPin.lean` (Lemma 4.2), `Padding.lean` (Lemma 4.3), `Checkerboard.lean` (Lemma 4.4), `ApproxPins.lean` (Lemmas 4.8–4.9), `SurfaceCodeSharpness.lean` (Theorem 1.1(3) / Proposition 4.12).
- **Storage assemblies and consequences:** `Operators.lean`, `Fidelity.lean` (Remark 4.11), `Transfer.lean` (Lemma 4.10), `Consequences.lean`, `Board.lean`, `EntropyChain.lean`, `Purification.lean`, `StorageGeometry.lean`, `Storage.lean`, `PinAssembly.lean`, `ExactStorage.lean`, `Hamming.lean`, `ApproxStorage.lean`, `StorageLink.lean` (linking Theorems 1.1–1.2 to `ExactPin` and `ApproxPins`).
- **Section 5 all-states area law:** `Packing.lean` (Lemma 5.3), `NearDiagonal.lean` (Lemma 5.4), `Frame.lean` (Lemma 5.8), `Isoperimetry.lean` (Lemma 5.10), `PowersStormer.lean` / `Matricize.lean` / `PolarFamily.lean` / `GramTest.lean` / `Discrimination.lean` / `ExteriorPins.lean` (Lemma 5.5, via explicit polar factors of rectangular amplitude matrices testing each exterior marginal against the unnormalized sum of the others by positive spectral subspaces), `PinResidual.lean` / `PinEnergy.lean` / `PinControl.lean` / `PhaseAlignment.lean` / `PinnedSpectrum.lean` (Lemma 5.6, bounding the residual at $-t$ and centering at the lowest eigenvalue), and the tiling/refinement assembly (`LocalInput.lean`, `GoodBoxes.lean` [which proves Corollary 5.9 inline], `BadCount.lean`, `Tiles.lean`, `TileGeometry.lean`, `GridCuts.lean`, `Seams.lean`, `BandCompression.lean`, `Refine.lean`, `AreaBound.lean`, `AllStates.lean`, `Area.lean`). Note that the dyadic recursion in `AreaBound.lean` uses translated grids per scale together with the `8 b` open-grid padding edge bound proved in `Isoperimetry.lean`.

## 4. Axiom, comparator, and independent kernel checks

- [PrintAxioms.lean](PrintAxioms.lean): Checks all 22 theorem types and prints their exact axiom dependencies (strictly within `[propext, Classical.choice, Quot.sound]`).
- [AUDIT.md](AUDIT.md): Generated audit summary from `python3 scripts/audit.py --markdown`, verified by `bash scripts/check.sh`.
- [../comparator/README.md](../comparator/README.md): Instructions for assembling the standalone `Challenge` vs `QuantumStorageAreaLaw` project and running `lake comparator` (standard and `--paranoid` with `nanoda`).

### Independent verification record

A clean build with Lean 4.35.0 and the pinned Mathlib passed. All 22 declarations reported exactly the three standard kernel axioms. The claim map separately identifies the eight declarations with additional entropy or analytic hypotheses.

Lean replayed the safe declarations of 53 modules. The root module only imports them. Replay and export both exclude one compiler-generated recursion helper for `rowPrefixXor`. The full export contained all 1,687 distinct requested safe names and 57,703 declaration records including dependencies. All seven checks of this export passed. We used `leanchecker` in default and paranoid modes, Lean4Lean, `con-leche`, `con-ron`, the bundled NanoDa and standalone NanoDa 0.4.32. Both NanoDa versions reported zero typechecking errors and a display error while printing the axiom list. We verified the list directly from Lean and the export.

The standard and paranoid modes of `lake comparator` both accepted all 22 target statements using standalone NanoDa 0.4.32. The paranoid run reused the same statement and proof exports. These checks compare the Lean proofs with the stated Lean types. The claim map explains which parts of the paper those types cover.

---

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [../LICENSE](../LICENSE).
