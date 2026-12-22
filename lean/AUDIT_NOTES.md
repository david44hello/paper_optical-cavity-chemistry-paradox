# Audit notes

- `CLAIM_MAP.tsv` maps 102 Lean theorems to the paper, one per row. 4 further rows name parts of the paper that are not formalized, with the reason.
- `AUDIT.md` is made by `scripts/audit.py` from Lean's own `#print axioms` reports. Permitted are `propext`, `Classical.choice` and `Quot.sound`.
- `FROZEN_STATEMENTS_SHA256SUMS` locks the files in `Defs/`, `Paper/Statements.lean` and `../comparator/Challenge.lean`.
- `PrintAxioms.lean` prints the statement and the axioms of every mapped theorem.

From `lean/`:

```bash
./scripts/check.sh --test
./scripts/check.sh
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
