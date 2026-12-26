# Optical-Cavity Chemistry Paradox — Lean 4 Formalization

Paper: [*Optical-Cavity Chemistry Paradox Resolved: Bulk Shifts Dilute Away, Leaving Three Escape Routes*](https://doi.org/10.5281/zenodo.25519898), version 2 ([Hexagon 2612.05924](https://hexagonmath.org/2612.05924), [source and PDF](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v2)).

This folder contains the Lean 4 formalization of Theorem 3.1, Theorem 3.3 and Proposition 3.4 and of two deductions of Section 4.3. The 24 compared theorems and most of the others are stated for the objects of the paper: the multimode Pauli–Fierz Hamiltonian with explicit baths, its ring-polymer path integral and its loops in continuous imaginary time, the equations of motion behind the memory kernel, thermal averages in harmonic clusters, and the modes of a planar cavity. The 19 supporting theorems in `Paper/Statements.lean` are mostly about abstract probability spaces and matrices.

The library proves 106 theorems, and all of them use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No result from the literature is assumed. Scope limits include: for `loop_quartic_cumulant_bound`, a uniform `K/N` bound requires a common positive lower bound `p_0` on the probabilities of the chosen windows (fixed before `K` and `N_0`) as well as a uniform `J` — positive probability at each `N` alone is insufficient for shrinking windows; `gle_kernel` requires differentiable `Q`, `C²` cavity trajectories, and absolute integrability (`L¹`) of all eight Laplace integrands at fixed `z` (`Re z > 0`); explicit baths are finite oscillator sums (other damping kernels are supplied as data); planar scaling statements in Proposition 3.4(i) apply to finite cutoff subsets of one longitudinal branch; and `single_donor_bound` treats the scalar harmonic case. Simulations, numerical quadratures, the benchmark tables (Sections 3.4, 4 and 5) and the open questions of Section 7 are not part of the formalization. Eq. (21) and the remarks on frequency disorder and anharmonic coupling in Theorem 3.3(b) are not formalized either.

`RegistryChallenge.lean` states 24 of these theorems, the principal conclusions of the three results, together with all their definitions. It imports only Mathlib. `RegistrySolution.lean` imports the library, which proves them.

For a theorem-by-theorem reading guide, exact scope boundaries, and verification details, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install [elan](https://github.com/leanprover/elan) (which automatically selects the Lean toolchain pinned in `lean-toolchain`).
2. From this `lean/` directory, run:

```bash
./scripts/check.sh
```

A full build from empty needs up to about 4 GiB of memory per module and prints the following final lines on success:

```text
Audited 106 distinct declarations across 106 mapped rows (4 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

3. To compare the proofs with the 24 statements of `RegistryChallenge.lean`, which `check.sh` does not build, run:

```bash
lake comparator --config=comparator.json
```

To inspect every mapped theorem signature and its kernel axiom dependencies directly after building, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
