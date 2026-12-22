# Lake Comparator configuration

This folder holds the statement-only `Challenge.lean` target, `comparator.json`, and `lakefile.toml` for checking the Lean formalization of the paper with `lake comparator` (standard and `--paranoid`).

Copy `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml` into a clean working copy of `lean/` and run:

```bash
lake comparator
lake comparator --paranoid
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
