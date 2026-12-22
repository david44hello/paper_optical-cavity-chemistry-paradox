# Audit notes

- `CLAIM_MAP.tsv` maps 104 Lean theorems to the paper, one per row. 4 further rows name parts of the paper that are not formalized, with the reason. The last column says which 24 theorems are compared with `RegistryChallenge.lean`.
- `AUDIT.md` is made by `scripts/audit.py` from Lean's own `#print axioms` reports. Permitted are `propext`, `Classical.choice` and `Quot.sound`.
- `FROZEN_STATEMENTS_SHA256SUMS` locks the files in `Defs/`, `Paper/Statements.lean`, `RegistryChallenge.lean`, `RegistrySolution.lean` and `comparator.json`.
- `PrintAxioms.lean` prints the statement and the axioms of every mapped theorem.
- The source scan allows open goals only in `RegistryChallenge.lean`, exactly one for each theorem named in `comparator.json`.

From `lean/`:

```bash
./scripts/check.sh --test
./scripts/check.sh
lake env lean PrintAxioms.lean
lake comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
