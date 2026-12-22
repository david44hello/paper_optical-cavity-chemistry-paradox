# Reading guide

This guide says which Lean statement stands for which part of the paper, what the statements assume, and what is not in Lean.

Every compared theorem is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No result from the literature is assumed. Every hypothesis of a theorem is visible in its statement.

## Where to start

1. `Defs/System.lean`. The Pauli–Fierz system of Section 2 with the Hamiltonian (1)–(2), the classical Gibbs measure, and the ring-polymer path integral with `P` beads.
2. `Defs/Loops.lean` and `Defs/LoopBath.lean`. Closed paths in continuous imaginary time, for the matter, the cavity modes and the explicit bath oscillators.
3. `Defs/Dynamics.lean`. Laplace transforms, the barrier trajectory, thermal averages in clusters, harmonic Pauli–Fierz dynamics and the Langevin generator.
4. `Defs/Conditions.lean`. The hypotheses that several theorems share, such as a sequence of systems along the thermodynamic limit, disordered spectators and log-concave laws, and the planar mode count.
5. `../comparator/Challenge.lean`. All compared statements in one file, without proofs.

`Defs/Core.lean` holds the scalar formulas of the paper. `Phys/` holds the theorems about the system itself with their proofs. `Paper/Statements.lean` and `Proofs/` hold 19 supporting theorems, most of them for abstract probability spaces and matrices.

## Theorem 3.1

| Printed claim | Lean |
| --- | --- |
| (a) Eq. (4): matter law, free energy and every barrier unchanged | `classical_marginal`, `classical_invariance`, `classical_cavity_partition` |
| (b) Eqs. (5)–(6), `P` beads | `bead_matsubara_identity`, `cavityExponent_complete_square`, `bead_effectiveAction_nonneg`, `ZcavFree_ne_zero_ne_top` |
| (b) explicit baths give the damping kernel, `P` beads | `bead_bath_identity`, `ZbathFree_ne_zero_ne_top` |
| (b) Eqs. (5)–(6), continuous time | `loop_matsubara_identity`, `loop_partition_identity`, `cavityLoops_nonempty`, `loop_parseval` |
| (b) explicit baths give the damping kernel, continuous time | `loop_bath_identity`, `loop_bath_partition_identity`, `bathLoops_nonempty` |
| (b) the fluctuation hypothesis follows from equal-time fluctuations | `bead_parseval_bound`, `loop_parseval_bound` |
| (b) Eq. (7) | `bead_free_energy_bound`, `loop_free_energy_bound` |
| (b) the shifted displacement has mean zero | `bead_shifted_displacement_mean`, `loop_shifted_displacement_mean` |
| (b) conditioned bound and Eq. (8) | `bead_conditioned_bound`, `bead_condensation_inequality`, `loop_condensation_inequality` |
| (b) no condensation for `M = o(N)` | `bead_condensation_nogo`, `loop_condensation_nogo` |
| (b) exclusion at fixed `M/N` | `bead_condensation_fixed_density`, `loop_condensation_fixed_density` |
| (c) Eq. (11) and its reference system | `bead_partition_ratio`, `bead_decoupled_reference`, `dressed_integrable`, `loop_partition_ratio` |
| (c) mean zero of the environment variables, inner average at least 1 | `bead_environment_mean`, `loop_environment_mean` |
| (c) Eqs. (9)–(10) | `bead_barrier_bound`, `bead_barrier_bound_general`, `loop_barrier_bound` |
| (c) `O(M N_TS/N)` | `bead_action_average_bound`, `bead_barrier_scaling`, `loop_barrier_scaling` |
| (c) Gaussian environments and the screening matrix | `gaussian_screening`, `subGaussian_of_gaussian`, `loop_subGaussian_of_gaussian` |
| (c) symmetric log-concave environments | `anderson_gaussian_weight`, `subGaussian_of_logConcave`, `loop_subGaussian_of_logConcave` |
| (c) quartic wells satisfy the exponential-moment hypothesis | `quartic_cumulant_bound`, `loop_quartic_cumulant_bound` |

Remark 3.2 states a limit of the theorem. It has nothing to prove.

How the statements read the text:

- **Free energy at a given polarization or reaction coordinate.** The paper writes `F(m)` and conditions on a value of a centroid. Lean conditions on a window, or on any event of paths, of positive probability. The conditioned bound holds for every event, so it orders the two measures and hence their densities at almost every value.
- **Continuous imaginary time.** The bare matter path measure is any probability law on continuous closed paths that is invariant under rotation of imaginary time. That `Tr e^{-βH}` has such a representation (Feynman–Kac) is background, and it enters through this definition. Cavity-only coupling is the hypothesis that the paths of the reacting unit and of the environment are independent under this law. `Z_PF` is defined by the path integral. The free cavity measure is the Gaussian measure with variances `1/(β(ν² + |ν|γ̂ + ω²))`. Its existence is proved. The dipoles are continuous functions there.
- **Baths.** The baths are explicit oscillators with counterterms, finitely many for each mode. Integrating them out is a theorem, for `P` beads and in continuous time. For a damping kernel that is not such a finite sum, for example a continuous bath spectrum, the kernel `γ̂` is given data, and the damped free measure is a definition. The other theorems of part (b) and (c) hold for every kernel `γ̂ ≥ 0`.
- **Weights.** `w_k` lies in `(0,1)` for `n ≠ 0` and equals 0 at `n = 0`.
- **Thermodynamic limit.** The condensation theorems are about sequences of systems with uniform constants. The temperature may change along the sequence, so the limit `T → 0` is included.
- **Environment hypothesis.** The sub-Gaussian bound is asked for almost every path of the reacting unit.
- **Log-concave laws** are defined by Borell's inequality for compact sets. The inequality that the paper takes from Anderson's theorem is proved from it. A law with an even log-concave density satisfies the definition by the Prékopa–Leindler theorem, which is not part of this development.
- **Quartic wells.** For `P` beads the constant depends on the reacting unit, `β`, `P`, `M`, `α_max` and the exponent, and not on the environment or on `N`. In continuous time the matter law has the form `c e^{-β∫V_C} dW` with a reference measure `W` on loops. The constant then depends on `β`, `ħ`, `M`, `α_max`, the exponent, the growth constants of the potential and the dipoles, and two given numbers: `J`, a bound for `c ∫ e^{-(β/2)∫V_C} dW`, and `p₀`, a lower bound for the probability of the centroid window. If `W` is the product of the free loops of the reacting unit and the law of the environment, and the potential and the reaction coordinate depend on the reacting unit only, both numbers can be taken from the reacting unit alone.

## Theorem 3.3

| Printed claim | Lean |
| --- | --- |
| (a) Eq. (12) from the equations of motion | `gle_kernel`, `thm_3_3a_matrix_dyson_and_screening` |
| (a) the matrix `1 + DΛ` is invertible | `dyson_isUnit_half_plane`, `dyson_isUnit_real_axis` |
| (a) damped oscillators satisfy the response hypotheses | `damped_oscillator_passive`, `damped_oscillator_passive_half_plane` |
| (a) scalar form (13) | `thm_3_3a_matrix_dyson_and_screening` |
| (a) Hadamard rows, norm bounds, convergence in probability | `hadamard_deletion`, `offdiagonal_bounds`, `offdiagonal_tendsto_in_probability` |
| (a) `O(M N_TS/N)` for every spatial profile, and two-sided for well-conditioned Gram matrices | `kernel_half_plane_bound`, `gram_scaling` |
| (a) rank-1 collapse | `rank_one_collapse_general`, `rank_one_collapse` |
| (a) Eq. (14) | `thm_3_3a_global_grote_hynes` |
| (a) Eq. (15) | `thm_3_3a_pgh_accretivity_bound` |
| (a) barrier trajectory and its velocity transform | `separatrix_solves`, `fourier_sech`, `separatrix_velocity_transform` |
| (a) Eq. (16) | `separatrix_dissipation_bound`, `dissipative_kernel_measurable`, `thm_3_3a_pgh_accretivity_bound` |
| (b) variances, `g_K`, oscillator strength, softening | `aligned_cluster_averages`, `kirkwood_factor_monotone`, `aligned_cluster_response`, `softened_cluster_averages`, `single_molecule_numerator` |
| (c) Eq. (17) | `modeCount_tendsto`, `thm_3_3c_lattice_sum_limit` |
| (c) Eqs. (18)–(20) and the fourth weight | `closed_form_limits`, `thm_3_3c_closed_form_integrals` |

- `gle_kernel` holds at a fixed `z` at which the Laplace transforms converge. Noise sources and initial values are collected in an explicit extra term. The invertibility of `1 + DΛ` is a hypothesis there and is proved for every `z ≠ 0` with `Re z ≥ 0` when the spectators are passive.
- `kernel_half_plane_bound` gives the upper bound at every `z ≠ 0` with `Re z ≥ 0` and needs no condition on the Gram matrix. `gram_scaling` adds the lower bound on the positive real axis. "Well-conditioned" means there that the largest Gram eigenvalue is at most `κN`.
- The printed bound (16) is the case `q₀ = 1` of the unit-mass coordinate.

## Proposition 3.4

| Printed claim | Lean |
| --- | --- |
| (i) the rate bounds scale with `N_TS η_FB` | `dark_grote_hynes_scaling`, `dark_dissipation_scaling`, `planar_mode_bounds`, `closed_form_limits` |
| (i) the finite Matsubara sum decays as `ω_k⁻²` | `prop_3_4i_dark_escape_scaling` |
| (i) the fluctuation hypothesis gives no such tail in continuous time | `no_uniform_matsubara_tail` |
| (ii) classical and quantum second moments | `classical_equipartition`, `quantum_second_moment` |
| (ii) Eq. (22) | `prop_3_4ii_nonequilibrium_escape` |
| (ii) single donor in an isolated harmonic system | `harmonic_flow`, `single_donor_bound` |
| (ii) block-Hadamard example | `block_hadamard_pairing` |
| (ii) steady-state balance and both heating bounds | `steady_state_balance` |

- `quantum_second_moment` gives the second moment averaged over imaginary time.
- `single_donor_bound` asks for positive definiteness with a margin `1 - κ` that does not depend on `N`. The bound is `W_inj/((1-κ)(N-1))`. Without a uniform margin the constant could grow with `N`.
- `block_hadamard_pairing` uses equal mode frequencies.
- In `steady_state_balance` the energy balance is derived from stationarity against compactly supported test functions. That a stationary law with finite kinetic energy exists is assumed.
- In Eq. (22) the relation `⟨q̃²⟩ ∝ f_exc N` is the paper's own hypothesis.

## Section 4.3

`sec4_3_zero_dse_condensation_lower_bound` and `sec4_3_shifted_field_reverse_triangle` cover the two deductions of Section 4.3 at the scope stated in their text.

## Not in Lean

1. Eq. (21). The paper calls it an illustrative guide, and its constant is not defined.
2. The benchmark numbers after Eq. (20) and in Table 1. They depend on refractive indices that the paper does not print.
3. The remarks in Theorem 3.3(b) on frequency disorder and anharmonic coupling.
4. All simulations and quadratures of Sections 3.4, 4 and 5, and the open questions of Section 7.

## Checking

`./scripts/check.sh` verifies the hashes of the statement files, scans the sources, builds the library and compares `AUDIT.md` with Lean's own axiom reports. `../comparator/` checks every compared statement against `Challenge.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
