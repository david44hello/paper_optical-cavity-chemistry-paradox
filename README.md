# Optical-Cavity Chemistry Paradox Resolved: Bulk Shifts Dilute Away, Leaving Three Escape Routes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/WBSHX.TVBPW  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25663433  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25446898  
**Hexagon Math:** https://hexagonmath.org/2612.05924

## Abstract

Some experiments report that two mirrors tuned to a molecular vibration change reaction rates in the dark by factors of 1.5 to 10 or more, and others find no effect. How large can the effect be? In the Pauli–Fierz model for the atomic nuclei, with many light modes and full dipole self-energy, we prove that a cavity with few modes per molecule cannot noticeably polarize an unpolarized liquid. Under stated conditions, the shift of a quantum barrier is at most of the order of the number of modes per molecule, times the number of molecules reacting together. For a single molecule that feels the others only through the light, Grote–Hynes theory gives a number: all modes of a typical cavity with low losses, up to a hundred times the frequency of the vibration, together slow its reaction by less than one part in 10^9. In simulations, the effect of one mode fades as molecules are added. Three possible routes to a large effect are nanometer-sized cavities, molecules crossing the barrier together, and light that excites a finite fraction of them.

## Lean 4 Verification

Partial formalization only. Some statements assume steps of the paper's own proof, with the cases proved separately listed below. The uniform quartic-well bound needs a common positive lower bound on the window probabilities. The kernel derivation needs differentiable motion of the reacting coordinate, twice continuously differentiable cavity trajectories and absolute convergence of eight Laplace integrals. See the scope limits below.

Lean 4 source: https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v3/lean (checked with lake comparator and nanoda 0.4.32; Palomar entry for a 24-statement subset of the 106 statements in main/comparator/Challenge.lean: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000096&version=1 ). All 106 compared statements (Theorems 3.1 and 3.3, Propositions 3.4 and B.1, and both Section 4.3 analytical deductions) are proved under their stated hypotheses using only Lean's three standard axioms, with no literature results assumed. The three results on continuous-time partition ratios and barriers assume path independence, proved separately for the product-reference Feynman–Kac model with split potential. Section 4.3 uses convexity and the derivative of the log partition function, proved for a finite partition function at all nonnegative parameters, and a first absolute moment proved in full bead equilibrium. The trapped polarized case remains outside Lean. The [guide](lean/WHAT_TO_READ.md) also details the invertibility, measurability and energy balance assumptions and the settings in which the library establishes them. Not formalized in Lean: Propositions 3.5 and 3.6, the relative error in Proposition B.1(a), the numerical cavity values (including the 10^(-9) figure in the abstract), the constant 4 in the explicit bound after Theorem 3.3 (the pointwise estimate gives 16 at profile bound 2), Equation (21), the remarks in Appendix B on frequency disorder and anharmonic coupling, and all simulations and 18 experimental benchmarks (including order-one attainment in channels A and B). Statement conventions and scope limits: continuous imaginary time defines the partition function directly by the path integral (Feynman–Kac as background) with continuous dipoles and reaction coordinate and positive-probability conditioning windows; for the quartic-well exponential-moment bound after Theorem 3.1 (`loop_quartic_cumulant_bound`), a uniform K/N bound requires a common positive lower bound p_0 on the probabilities of the chosen windows (fixed before K and N_0), as well as a uniform bound J on the half-potential partition ratio (positive probability at each N alone is insufficient for shrinking windows); `gle_kernel` (Theorem 3.3(a), Eq. (12)) at fixed z with Re z > 0 requires differentiable Q, C^2 cavity trajectories, and absolute integrability of all eight Laplace integrands; explicit baths are finite oscillator sums (general damping kernels are supplied as data); Proposition 3.4(i) scaling theorems apply to finite cutoff subsets of one planar longitudinal branch; the single-donor bound is the scalar harmonic case assuming a uniform-in-N positive-definiteness margin; Equation (22) assumes the stated second-moment growth; the uncoupled quantum second moment is averaged over imaginary time; and steady-state balance assumes a C^2 potential with bounded sublevel sets and a stationary law of finite kinetic energy.

**Version 4 and the Lean files.** The Lean files are those of version 3 and did not change. In version 4, the special cases of Theorem 3.3 that Lean also proves are in Proposition B.1, those of Theorem 3.1 are in the text after it, and Equation (16) shows the factor q̃₀². Propositions 3.5 and 3.6 are new. They are proved in the paper by hand and are not in Lean. The open problems are now numbered 6.1 to 6.4, and Proposition 3.5 answers Conjecture 7.2 of version 3 for liquids whose total dipole has a variance of order $N$.

Theorem numbers as in version 5 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_optical-cavity-chemistry-paradox/

## Contents

- `paper/optical_cavity_chemistry_paradox_v5.pdf`: the paper (v5, 40 pages).
- `paper/optical_cavity_chemistry_paradox_v5.tex`: its LaTeX source.
- `paper/figures/fig1_known_and_new.pdf, paper/figures/fig2_classical.pdf, paper/figures/fig3_quantum.pdf, paper/figures/fig4_condensation.pdf, paper/figures/fig5_three_channels.pdf, paper/figures/fig6_experiments.pdf, paper/figures/fig7_self_energy_details.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 10:28:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980916** (`2026-12-20 11:30:40 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v2/SHA256SUMS.txt) (77 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 09:27:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981153** (`2026-12-22 09:30:20 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v3/SHA256SUMS.txt) (83 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-23 10:56:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 00:20:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981366** (`2026-12-24 00:32:14 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:41:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981721** (`2026-12-26 19:09:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
