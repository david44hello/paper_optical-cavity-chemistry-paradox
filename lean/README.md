<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000096](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000096&version=1).**

Partial formalization only. Some statements assume steps of the paper's own proof, with the cases proved separately listed below. The uniform quartic-well bound needs a common positive lower bound on the window probabilities. The kernel derivation needs differentiable motion of the reacting coordinate, twice continuously differentiable cavity trajectories and absolute convergence of eight Laplace integrals. See the scope limits below.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_optical-cavity-chemistry-paradox/
<!-- LIVE-LINKS-END -->

# Optical-Cavity Chemistry Paradox — Lean 4 Formalization

Theorem numbers as in version 4 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox).

The library formalizes results from Theorems 3.1 and 3.3, Proposition 3.4 and two analytical deductions in Section 4.3. In [paper version 4](https://doi.org/10.5281/zenodo.25584333), the orthogonal and equal mode cases of Theorem 3.3(a) appear in Proposition B.1. Lean proves the bounds on the off-diagonal terms and their convergence in probability in B.1(a), and the equal mode formula and scaling bound in B.1(b). The relative-error conclusion in B.1(a) is outside the proof. The 19 supporting theorems in `Paper/Statements.lean` are mostly about abstract probability spaces and matrices.

**Which statements are compared?** The [full comparison](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/blob/v3/comparator/comparator.json) linked through the version 3 proof in the footnote of version 4 lists all 106 mapped theorems. The registry comparison selects 24 of them. Both use the same library of proofs.

**Limits of the formalization.** Propositions 3.5 and 3.6 in Section 3.4 of version 4 are proved in the paper and are not formalized in Lean. The library also omits the sharper constant 4 in the bound (†) after Theorem 3.3, the model-dependent guide (21), the remarks on frequency disorder and anharmonic coupling in Appendix B.4, the numerical estimates, simulations, quadratures and experimental benchmarks, and the open problems in Section 6. The [reading guide](WHAT_TO_READ.md) gives the hypotheses of the component results and explains the earlier numbering.

**Hypotheses in the proofs.** The three continuous-time results on partition ratios and barriers assume independence of the two groups of paths. The library proves it for a product reference law and a split potential. In Section 4.3 it proves the required convexity and derivative for a finite partition function at every nonnegative parameter, and the shifted centroid moment in full bead equilibrium. The latter result does not cover a trapped polarized state. Other statements also have explicit premises, including invertibility in the kernel calculation and energy balances in the abstract heating bounds. See the [guide](WHAT_TO_READ.md) for the precise cases proved separately.

All 106 theorems, each of them compared with `../comparator/Challenge.lean` (24 of which are registered in [Palomar version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000096&version=1)), use only Lean's three standard axioms. No result from the literature is assumed. Scope limits include: for `loop_quartic_cumulant_bound`, a uniform `K/N` bound requires a common positive lower bound `p_0` on the probabilities of the chosen windows (fixed before `K` and `N_0`) as well as a uniform `J` — positive probability at each `N` alone is insufficient for shrinking windows; `gle_kernel` requires differentiable `Q`, `C^2` cavity trajectories, and absolute integrability of all eight Laplace integrands at fixed `z` (`Re z > 0`); explicit baths are finite oscillator sums (other kernels are supplied as data); planar scaling statements in Proposition 3.4(i) apply to finite cutoff subsets of one longitudinal branch; and `single_donor_bound` treats the scalar harmonic case.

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
