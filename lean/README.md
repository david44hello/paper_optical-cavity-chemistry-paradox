<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000096](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000096&version=1).**

The formalized statements are proved using only Lean's three standard axioms, with no literature results assumed, under their stated hypotheses and scope limits (including a common positive window-probability lower bound `p_0` fixed before `K` and `N_0` for the uniform quartic-well `K/N` bound, and `Q`-differentiability / `C^2` cavity trajectories / `L^1` Laplace integrands in `gle_kernel`; details below and in `WHAT_TO_READ.md`).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_optical-cavity-chemistry-paradox/
<!-- LIVE-LINKS-END -->

# Optical-Cavity Chemistry Paradox — Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox).

This folder contains the Lean 4 formalization of Theorem 3.1, Theorem 3.3 and Proposition 3.4 and of two deductions of Section 4.3. Most of the theorems are stated for the objects of the paper: the multimode Pauli–Fierz Hamiltonian with explicit baths, its ring-polymer path integral and its loops in continuous imaginary time, the equations of motion behind the memory kernel, thermal averages in harmonic clusters, and the modes of a planar cavity. The 19 supporting theorems in `Paper/Statements.lean` are mostly about abstract probability spaces and matrices.

All 106 theorems, each of them compared with `../comparator/Challenge.lean` (24 of which are registered in `PALOMAR-2026-12-23-000096` version 1), use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No result from the literature is assumed. Scope limits include: for `loop_quartic_cumulant_bound`, a uniform `K/N` bound requires a common positive lower bound `p_0` on the probabilities of the chosen windows (fixed before `K` and `N_0`) as well as a uniform `J` — positive probability at each `N` alone is insufficient for shrinking windows; `gle_kernel` requires differentiable `Q`, `C^2` cavity trajectories, and absolute integrability of all eight Laplace integrands at fixed `z` (`Re z > 0`); explicit baths are finite oscillator sums (other kernels are supplied as data); planar scaling statements in Proposition 3.4(i) apply to finite cutoff subsets of one longitudinal branch; and `single_donor_bound` treats the scalar harmonic case. Simulations, numerical quadratures, the benchmark tables (Sections 3.4, 4 and 5) and the open questions of Section 7 are not part of the formalization. Eq. (21) and the remarks on frequency disorder and anharmonic coupling in Theorem 3.3(b) are not formalized either.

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

To inspect every mapped theorem signature and its kernel axiom dependencies directly after building, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
