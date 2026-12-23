# Optical-Cavity Chemistry Paradox Resolved: Bulk Shifts Dilute Away, Leaving Three Escape Routes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/WBSHX.TVBPW  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25556454  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25446898  
**Hexagon Math:** https://hexagonmath.org/2612.05924

## Abstract

A decade-long paradox divides polaritonic chemistry: optical microcavity experiments have reported large modifications of ground-state chemical reaction rates under vibrational strong coupling (VSC) in the dark, whereas independent high-precision replications find null effects and single-molecule coupling vanishes as 1/sqrt(N) at fixed collective Rabi splitting Omega_R ~ g sqrt(N). Starting from the untruncated, gauge-invariant N-molecule, M-mode dispersive Pauli-Fierz Hamiltonian with full dipole self-energy (DSE), anharmonic reaction potentials, disorder, and explicit thermal baths, we establish a unified mathematical and computational framework clarifying this paradox within the nuclear Pauli-Fierz model. First, we prove exact multimode classical equilibrium invariance, derive the non-negative nuclear Matsubara effective action enforcing 0 <= Delta F_PF <= O(M) -- ruling out extensive centroid-polarization condensation at any fixed nonzero m when M = o(N) (and for |m| > sqrt(C_mat * alpha_bar * eta / (2 c_0)) at fixed intensive eta = M/N, under uniform bare-basin stability) without extra conditioned fluctuation assumptions -- and establish a non-perturbative two-sided O(M N_TS / N) bound on quantum centroid barrier shifts for cavity-coupled reacting units (V_int(x_C, x_env) = 0, under explicit reacting-unit fluctuation and dressed-environment sub-Gaussian/exponential-moment hypotheses) even in polar, non-centrosymmetric liquids. Second, under cavity-only reaction-spectator coupling and independent passive linear-response spectators with Markovian cavity damping, we derive an exact M x M matrix Dyson equation, prove global (arbitrary-Omega_R) Grote-Hynes upper bounds (by Loewner monotonicity) and an exact-constant global bound on the bare-separatrix Pollak-Grabert-Hanggi (PGH) dissipation functional (by frequency-domain matrix accretivity), yielding explicit omega_k^{-2}-weighted mode-density factors alongside idealized 3D Fabry-Perot continuum integrals (eta_FP^box ~ 5.6e-13 to 2.6e-11), analyze rank-1 uniform-coupling mutual screening versus full-rank orthogonal modes, and prove why stiffening difference-squared static dipolar alignment (Kirkwood g_K) leaves collective oscillator strength invariant in identical harmonic clusters. Third, we formulate escape criteria and demonstrate three constructive Theta(1) channels: sub-wavelength nanophotonic confinement, concerted multi-dipole transition states (N_TS >> 1), and macroscopic non-equilibrium polariton excitation (f_exc = Theta(1)). Double-precision classical and explicit-photon ring-polymer cavity molecular dynamics test these scaling laws across 4.8 decades of direct simulation (N = 1 to 65,536 molecules, M = 1 to 1,024 modes, P = 1 to 32 beads), corroborated by an independent implementation, two-start condensation checks, Boltzmann-equilibrated fixed-window non-equilibrium controls, and eighteen published experimental and design benchmarks mapped across twelve orders of magnitude in M_eff / N.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v3/lean (checked with lake comparator using nanoda; Palomar entry for 24 of the statements: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000096&version=1). The 106 compared statements (Theorem 3.1, Theorem 3.3, Proposition 3.4, and both Section 4.3 analytical deductions) are proved under their stated hypotheses using only Lean's three standard axioms. No result from the literature is assumed. Five statements take a step of the paper as a hypothesis, and other statements among the 106 prove these steps: the independence of the paths of the reacting unit and of its environment in Theorem 3.1(c), for a Feynman–Kac law whose reference measure is a product; the convexity and the derivative of ln Z_t in Section 4.3, if Z_t is finite for all t ≥ 0; and the first absolute moment of the centroid of the shifted cavity coordinate in Section 4.3, in the full equilibrium with any number of beads. The same value of this moment for a trapped polarized state is not proved in Lean. The numerical Fabry–Pérot ranges in the abstract and Theorem 3.3(c), Equation (21), two remarks in Theorem 3.3(b) (frequency disorder and anharmonic coupling), and all simulations and 18 experimental benchmarks (including order-one attainment in channels A and B) are not formalized in Lean. Statement conventions: in continuous imaginary time the partition function is defined directly by the path integral (Feynman–Kac as background), the dipoles and the reaction coordinate are continuous functions there, conditioning uses positive-probability windows, the quartic-well remark in Theorem 3.1(c) assumes, in continuous imaginary time, that the isolated reacting unit has a finite partition function at half its potential, the single-donor bound assumes a uniform-in-N positive-definiteness margin, Equation (22) takes the stated second-moment growth as a hypothesis, the quantum second moment of an uncoupled mode is averaged over imaginary time, and steady-state balance assumes a C² potential with bounded sublevel sets and a stationary law with finite kinetic energy.

## Contents

- `paper/optical_cavity_chemistry_paradox_v3.pdf`: the paper (v3, 28 pages).
- `paper/optical_cavity_chemistry_paradox_v3.tex`: its LaTeX source.
- `paper/figures/fig1_master_scaling_and_orthogonality.pdf, paper/figures/fig2_quantum_rpcmd_matsubara.pdf, paper/figures/fig3_full_dse_vs_zero_dse_condensation.pdf, paper/figures/fig4_three_escape_channels.pdf, paper/figures/fig5_experimental_phase_diagram.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 10:28:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980916** (`2026-12-20 11:30:40 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v2/SHA256SUMS.txt) (77 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 09:27:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981153** (`2026-12-22 09:30:20 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v3/SHA256SUMS.txt) (83 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-23 10:56:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
