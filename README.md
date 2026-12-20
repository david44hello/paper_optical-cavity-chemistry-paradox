# Optical-Cavity Chemistry Paradox Resolved: Bulk Shifts Dilute Away, Leaving Three Escape Routes

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (First version: December 20, 2026 UTC; Lean formalization forthcoming; polished version of paper forthcoming)  
**Preprint:** [Zenodo (`v1`): 10.5281/zenodo.25446899](https://doi.org/10.5281/zenodo.25446899) · [Latest version (Zenodo): 10.5281/zenodo.25446898](https://doi.org/10.5281/zenodo.25446898)  
**GitHub release tag:** `v1` · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_optical-cavity-chemistry-paradox/tree/main/timestamps)

[Read the v1 paper](paper/optical_cavity_chemistry_paradox_v1.pdf) · [v1 LaTeX source](paper/optical_cavity_chemistry_paradox_v1.tex)

## Overview

Starting from the untruncated, gauge-invariant $`N`$-molecule, $`M`$-mode dispersive Pauli–Fierz Hamiltonian with full dipole self-energy (DSE), this paper establishes a unified mathematical and computational resolution of the large-$`N`$ thermodynamic-limit paradox of vibrational strong coupling (VSC) within the nuclear Pauli–Fierz model:

1. **Equilibrium invariance, condensation no-go, and quantum barrier bounds (Theorem 3.1):** Exact multimode classical equilibrium invariance; non-negative nuclear Matsubara effective action enforcing $`0 \le \Delta F_{\mathrm{PF}} \le O(M)`$ (ruling out extensive centroid-polarization condensation whenever $`M = o(N)`$); and non-perturbative two-sided $`O(M N_{\mathrm{TS}}/N)`$ bounds on quantum centroid barrier shifts even in polar, non-centrosymmetric liquids.
2. **Matrix Dyson kernel, global rate-theory bounds, static-$`g_K`$ invariance, and 3D Fabry–Pérot mode-density integrals (Theorem 3.3):** Exact $`M \times M`$ matrix Dyson kernel yielding global (arbitrary-$`\Omega_{\mathrm{R}}`$) Grote–Hynes upper bounds (by Loewner monotonicity) and an exact-constant global bound on the bare-separatrix Pollak–Grabert–Hänggi (PGH) dissipation functional (by frequency-domain matrix accretivity), alongside $`\omega_k^{-2}`$-weighted 3D Fabry–Pérot continuum integrals ($`\eta_{\mathrm{FP}}^{\mathrm{box}} \sim 5.6\times 10^{-13}`$ to $`2.6\times 10^{-11}`$), rank-1 mutual screening vs. orthogonal Sylvester–Hadamard modes, and static-$`g_K`$ center-of-mass oscillator-strength invariance in identical harmonic clusters.
3. **Constructive escape pathways and large-scale verification (Proposition 3.4 & Sections 4–5):** Multi-decade double-precision classical and explicit-photon ring-polymer cavity molecular dynamics ($`N = 1`$ to $`65{,}536`$, $`M = 1`$ to $`1{,}024`$, $`P = 1`$ to $`32`$), independent verification, and eighteen published experimental and design benchmarks pinpointing three constructive $`\Theta(1)`$ frontiers: sub-wavelength mid-IR nanocavities, concerted multi-dipole transition states ($`N_{\mathrm{TS}} \gg 1`$), and macroscopic non-equilibrium polariton excitation ($`f_{\mathrm{exc}} = \Theta(1)`$).

## Repository Contents

- `paper/optical_cavity_chemistry_paradox_v1.pdf` — Compiled preprint PDF (`v1`, 28 pages, US Letter).
- `paper/optical_cavity_chemistry_paradox_v1.tex`, `paper/refs.bib`, `paper/optical_cavity_chemistry_paradox_v1.bbl`, `paper/figures/fig1`–`fig5.pdf` — LaTeX source and publication figures.
- `replay/` — Self-contained replay archive (`code/`, `data/`, `figures/`, `theory/`, `verify/`, `README_REPLAY.md`, `SHA256SUMS`).
- `timestamps/` — Cryptographic RFC 3161 and OpenTimestamps proofs.

## Quick Verification

From the `replay/` directory:

```bash
sha256sum -c SHA256SUMS
python3 -B -O theory/verify_analytic_bounds.py --check-only
python3 -B -O theory/verify_manuscript_consistency.py --root . --tex ../paper/optical_cavity_chemistry_paradox_v1.tex
```

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 10:19:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980911** (`2026-12-20 10:29:34 UTC`)

The tag-time `SHA256SUMS` manifest certified by each proof is preserved verbatim at its release tag.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
