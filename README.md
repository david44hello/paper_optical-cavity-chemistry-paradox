# Optical-Cavity Chemistry Paradox Resolved: Bulk Shifts Dilute Away, Leaving Three Escape Routes

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

- **Master record & proofs (MathPreprints):** https://mathpreprints.org/WBSHX.TVBPW
- **Current public version:** v2 (December 22, 2026; original v1: December 20, 2026)
- **Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25446898
- **Zenodo v2 DOI:** https://doi.org/10.5281/zenodo.25519898
- **Cryptographic timestamp proofs:** https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps

[Read the `v2` paper](paper/optical_cavity_chemistry_paradox_v2.pdf) · [`v2` LaTeX source](paper/optical_cavity_chemistry_paradox_v2.tex)

## Abstract

A decade-long paradox divides polaritonic chemistry: optical microcavity experiments have reported large modifications of ground-state chemical reaction rates under vibrational strong coupling (VSC) in the dark, whereas independent high-precision replications find null effects and single-molecule coupling vanishes as 1/sqrt(N) at fixed collective Rabi splitting Omega_R ~ g sqrt(N). Starting from the untruncated, gauge-invariant N-molecule, M-mode dispersive Pauli-Fierz Hamiltonian with full dipole self-energy (DSE), anharmonic reaction potentials, disorder, and explicit thermal baths, we establish a unified mathematical and computational framework clarifying this paradox within the nuclear Pauli-Fierz model. First, we prove exact multimode classical equilibrium invariance, derive the non-negative nuclear Matsubara effective action enforcing 0 <= Delta F_PF <= O(M) — ruling out extensive centroid-polarization condensation at any fixed nonzero m when M = o(N) (and for |m| > sqrt(C_mat * alpha_bar * eta / (2 c_0)) at fixed intensive eta = M/N, under uniform bare-basin stability) without extra conditioned fluctuation assumptions — and establish a non-perturbative two-sided O(M N_TS / N) bound on quantum centroid barrier shifts for cavity-coupled reacting units (V_int(x_C, x_env) = 0, under explicit reacting-unit fluctuation and dressed-environment sub-Gaussian/exponential-moment hypotheses) even in polar, non-centrosymmetric liquids. Second, under cavity-only reaction-spectator coupling and independent passive linear-response spectators with Markovian cavity damping, we derive an exact M x M matrix Dyson equation, prove global (arbitrary-Omega_R) Grote-Hynes upper bounds (by Loewner monotonicity) and an exact-constant global bound on the bare-separatrix Pollak-Grabert-Hanggi (PGH) dissipation functional (by frequency-domain matrix accretivity), yielding explicit omega_k^{-2}-weighted mode-density factors alongside idealized 3D Fabry-Perot continuum integrals (eta_FP^box ~ 5.6e-13 to 2.6e-11), analyze rank-1 uniform-coupling mutual screening versus full-rank orthogonal modes, and prove why stiffening difference-squared static dipolar alignment (Kirkwood g_K) leaves collective oscillator strength invariant in identical harmonic clusters. Third, we formulate escape criteria and demonstrate three constructive Theta(1) channels: sub-wavelength nanophotonic confinement, concerted multi-dipole transition states (N_TS >> 1), and macroscopic non-equilibrium polariton excitation (f_exc = Theta(1)). Double-precision classical and explicit-photon ring-polymer cavity molecular dynamics test these scaling laws across 4.8 decades of direct simulation (N = 1 to 65,536 molecules, M = 1 to 1,024 modes, P = 1 to 32 beads), corroborated by an independent implementation, two-start condensation checks, Boltzmann-equilibrated fixed-window non-equilibrium controls, and eighteen published experimental and design benchmarks mapped across twelve orders of magnitude in M_eff / N.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v2/lean (checked with `lake comparator` using `nanoda`). All 102 checked statements (Theorem 3.1, Theorem 3.3, Proposition 3.4, and both Section 4.3 analytical deductions) are proved under their stated hypotheses using only Lean's three standard axioms. No result from the literature is assumed. [The reading guide](lean/WHAT_TO_READ.md) names every step of the paper that a statement takes as a hypothesis. The numerical Fabry–Pérot ranges in the abstract and Theorem 3.3(c), Equation (21), two remarks in Theorem 3.3(b) (frequency disorder and anharmonic coupling), and all simulations and 18 experimental benchmarks (including order-one attainment in channels A and B) are not formalized in Lean. Statement conventions: in continuous imaginary time the partition function is defined directly by the path integral (Feynman–Kac as background), conditioning uses positive-probability windows, the single-donor bound assumes a uniform-in-N positive-definiteness margin, Equation (22) takes the stated second-moment growth as a hypothesis, and steady-state balance assumes a stationary law with finite kinetic energy.

## Contents

- `paper/optical_cavity_chemistry_paradox_v2.pdf` — Preprint PDF (`v2`, 28 pages, 5 figures; MD5 `52c6bcafe1a07f25e81c1c1f518326ea`)
- `paper/optical_cavity_chemistry_paradox_v2.tex`, `paper/refs.bib`, `paper/optical_cavity_chemistry_paradox_v2.bbl`, `paper/figures/` — Complete LaTeX source and figures (`v2`; TeX MD5 `f20d364ac22e9f3180ca81a581f2b60c`)
- `lean/` — Lean 4 formalization (`102` compared statements, all `102` proved under their stated hypotheses using only Lean's three standard axioms)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide
- Simulation replay archive from `v1` — preserved at [`tag v1`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/v1/replay)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/`): All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 10:28:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980916** (`2026-12-20 11:30:40 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps/v2/SHA256SUMS.txt) (77 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 09:27:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981153** (`2026-12-22 09:30:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
