# Comparator Harness (`Challenge` vs `QuantumStorageAreaLaw`)

This directory holds the standalone `Challenge.lean`, `comparator.json`, and `lakefile.toml` manifest locking all 22 theorem statements of `QuantumStorageAreaLaw` for independent verification with `lake comparator`.

## Contents

- `Challenge.lean`: Self-contained statement file defining all 22 target signatures over `QuantumStorageAreaLaw.Defs.*`.
- `comparator.json`: Exact list of the 22 qualified theorem names, permitted axioms (`propext`, `Classical.choice`, `Quot.sound`), and `"enable_nanoda": true`.
- `lakefile.toml`: Standalone Lake package declaring both `QuantumStorageAreaLaw` and `Challenge` libraries in a single assembled workspace.

## How to run `lake comparator`

Assemble a fresh working directory combining the library sources and toolchain files from `lean/` with the three harness files from `comparator/`, then run standard and paranoid checks:

```bash
WORKDIR="$(mktemp -d)"
cp -r lean/QuantumStorageAreaLaw lean/QuantumStorageAreaLaw.lean lean/lake-manifest.json lean/lean-toolchain "$WORKDIR/"
cp comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$WORKDIR/"
cd "$WORKDIR"
lake exe cache get
lake comparator
lake comparator --paranoid
```

For default reproducible runs, `comparator.json` sets `"enable_nanoda": true`, which selects the `nanoda` checker bundled with the Lean comparator toolchain. To reproduce verification with a standalone `nanoda` executable (such as `nanoda 0.4.32`), set `NANODA_BIN` to the absolute path of the installed standalone binary and run:

```bash
jq --arg binary "$NANODA_BIN" 'del(.enable_nanoda) | .external_kernels = {"nanoda":[$binary]}' comparator.json > comparator-nanoda.json
lake comparator --config=comparator-nanoda.json
lake comparator --config=comparator-nanoda.json --paranoid
```

---

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [../LICENSE](../LICENSE).
