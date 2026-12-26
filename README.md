# Optical-Cavity Chemistry Paradox

Lean 4 formalization of Theorem 3.1, Theorem 3.3 and Proposition 3.4 of [*Optical-Cavity Chemistry Paradox Resolved: Bulk Shifts Dilute Away, Leaving Three Escape Routes*](https://doi.org/10.5281/zenodo.25519898) (version 2, also [Hexagon 2612.05924](https://hexagonmath.org/2612.05924)).

What is in this repository:
- `lean/`: the proof library with 106 theorems, most of them on the multimode Pauli–Fierz model of the paper, and the scripts that check it. Start with [lean/README.md](lean/README.md).
- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): 24 main statements with all their definitions in one file. It imports only Mathlib and contains no proofs of these statements.
- [lean/RegistrySolution.lean](lean/RegistrySolution.lean) and [lean/comparator.json](lean/comparator.json): the proofs from the library, and the configuration with which `lake comparator` checks them against the 24 statements.

No result from the literature is assumed. The physical hypotheses are written out in each statement or in the structures that it names. Scope limits include: for `loop_quartic_cumulant_bound`, a uniform `K/N` bound requires a common positive lower bound `p_0` on the probabilities of the chosen windows (fixed before `K` and `N_0`) as well as a uniform `J` — positive probability at each `N` alone is insufficient for shrinking windows; `gle_kernel` (Theorem 3.3(a), Eq. (12)) at fixed `z` with `Re z > 0` requires differentiable `Q`, `C²` cavity trajectories, and absolute integrability (`L¹`) of all eight Laplace integrands; explicit baths are finite oscillator sums; planar scaling statements in Proposition 3.4(i) apply to finite cutoff subsets of one longitudinal branch; and `single_donor_bound` treats the scalar harmonic case. The numerical parts of the paper, Eq. (21), and the remarks on frequency disorder and anharmonic coupling in Theorem 3.3(b) are not formalized.

Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see `LICENSE`.
