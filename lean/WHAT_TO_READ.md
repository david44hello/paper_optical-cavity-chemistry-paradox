# Reading guide

This guide says which Lean statement stands for which part of the paper, what the statements assume, and what is not in Lean. The comments on the printed unit distance in the Lean source refer to Eq. (16) of version 2. The differences in version 4 are given below.

Every theorem named in this guide is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No result from the literature is assumed. Every hypothesis of a theorem is visible in its statement or in the structures that the statement names.

## Where to start

1. `RegistryChallenge.lean`. The 24 main statements with all their definitions in one file, without proofs. It imports only Mathlib. The list is in the section on the compared statements below.
2. `Defs/System.lean`. The Pauli–Fierz system of Section 2 with the Hamiltonian (1)–(2), the classical Gibbs measure, and the ring-polymer path integral with `P` beads.
3. `Defs/Loops.lean` and `Defs/LoopBath.lean`. Closed paths in continuous imaginary time, for the matter, the cavity modes and the explicit bath oscillators.
4. `Defs/Dynamics.lean`. Laplace transforms, the barrier trajectory, thermal averages in clusters, harmonic Pauli–Fierz dynamics and the Langevin generator.
5. `Defs/Conditions.lean`. The hypotheses that several theorems share, such as a sequence of systems along the thermodynamic limit, disordered spectators and log-concave laws, and the planar mode count.

The folders are in `OpticalCavityChemistryParadox/`. `Defs/Core.lean` holds the scalar formulas of the paper. `Phys/` holds the theorems about the system itself with their proofs. `Paper/Statements.lean` and `Proofs/` hold 19 supporting theorems, most of them for abstract probability spaces and matrices.

## Theorem 3.1

| Printed claim | Lean |
| --- | --- |
| (a) Eq. (4): matter law and barriers unchanged, no free-energy shift beyond the free cavity contribution | `classical_marginal`, `classical_invariance`, `classical_cavity_partition` |
| (b) Eqs. (5)–(6), `P` beads | `bead_matsubara_identity`, `cavityExponent_complete_square`, `bead_effectiveAction_nonneg`, `ZcavFree_ne_zero_ne_top` |
| (b) explicit baths give the damping kernel, `P` beads | `bead_bath_identity`, `ZbathFree_ne_zero_ne_top` |
| (b) Eqs. (5)–(6), continuous time | `loop_matsubara_identity`, `loop_partition_identity`, `cavityLoops_nonempty`, `loop_parseval` |
| (b) explicit baths give the damping kernel, continuous time | `loop_bath_identity`, `loop_bath_partition_identity`, `bathLoops_nonempty` |
| (b) the fluctuation hypothesis follows from equal-time fluctuations | `bead_parseval_bound`, `loop_parseval_bound` |
| (b) Eq. (7) | `bead_free_energy_bound`, `loop_free_energy_bound` |
| (b) the shifted displacement has mean zero | `bead_shifted_displacement_mean`, `loop_shifted_displacement_mean` |
| (b) conditioned bound and Eq. (8) | `bead_conditioned_bound`, `bead_condensation_inequality`, `loop_condensation_inequality` |
| (b) no condensation for `M = o(N)`, in the sense given below under "Thermodynamic limit" | `bead_condensation_nogo`, `loop_condensation_nogo` |
| (b) exclusion at fixed `M/N`, in the same sense | `bead_condensation_fixed_density`, `loop_condensation_fixed_density` |
| (c) Eq. (11) and its reference system | `bead_partition_ratio`, `bead_decoupled_reference`, `dressed_integrable`, `loop_partition_ratio` |
| (c) cavity-only coupling gives independent paths, continuous time | `cavityOnlyCoupling_of_feynmanKac` |
| (c) mean zero of the environment variables, inner average at least 1 | `bead_environment_mean`, `loop_environment_mean` |
| (c) Eqs. (9)–(10) | `bead_barrier_bound`, `bead_barrier_bound_general`, `loop_barrier_bound` |
| (c) `O(M N_TS/N)` | `bead_action_average_bound`, `bead_barrier_scaling`, `loop_barrier_scaling` |
| (c) Gaussian environments and the screening matrix | `gaussian_screening`, `subGaussian_of_gaussian`, `loop_subGaussian_of_gaussian` |
| (c) symmetric log-concave environments | `anderson_gaussian_weight`, `subGaussian_of_logConcave`, `loop_subGaussian_of_logConcave` |
| (c) quartic wells satisfy the exponential-moment hypothesis | `quartic_cumulant_bound`, `loop_quartic_cumulant_bound` |

Remark 3.2 states a limit of the theorem. It has nothing to prove.

How the statements read the text:

- **Free energy at a given polarization or reaction coordinate.** The paper writes `F(m)` and conditions on a value of a centroid. Lean conditions on a window, or on any event of paths, of positive probability. For `P` beads the inequality `Z_PF(E) ≤ Z_{cav,free} Z_mat(E)` holds for every measurable event `E` of paths. So the unnormalized measure `E ↦ Z_PF(E)/Z_{cav,free}` is at most the bare measure `E ↦ Z_mat(E)`. If the centroid has densities for these two measures with respect to one common reference measure, the first density is at most the second at almost every value for that measure. The two normalized laws need not be ordered, because the division by the total weight can raise the probability of an event. Lean neither assumes nor proves that such densities exist, and it gives no bound at a single value of probability zero.
- **Continuous imaginary time.** The bare matter path measure is given by `MatterLoops`: a probability space of continuous closed paths, together with measure-preserving maps of that space that rotate imaginary time. A rotation-invariant law on the space of closed paths itself is of this kind. That `Tr e^{-βH}` has such a representation (Feynman–Kac) is background, and it enters through this definition. Cavity-only coupling is the hypothesis that the paths of the reacting unit and of the environment are independent under this law. For a law of the Feynman–Kac form `c e^{-β∫V} dW`, `cavityOnlyCoupling_of_feynmanKac` proves this independence, if the paths of the two groups have a product measure under the reference measure `W`, and if `V = V_C + V_env` with continuous parts that depend on one group each. Here and below, `∫V` along a path is the average over the imaginary-time circle, `(βħ)⁻¹∫_0^{βħ} V(x(τ)) dτ`. `Z_PF` is defined by the path integral. The free cavity measure is the Gaussian measure with variances `1/(β(ν² + |ν|γ̂ + ω²))`. `CavityLoops` states this for the smeared coordinates `∫ q_k f` with continuous `f`: they are centered Gaussians, and those of different modes are independent. The paths are square-integrable, and their values on a null set of times are not constrained. The existence of this measure is proved. Where the theorems in continuous time need it, they assume that the collective dipoles are continuous functions of the coordinates: those of the whole system, or those of the reacting unit and of the environment.
- **Baths.** The baths are explicit oscillators with counterterms, finitely many for each mode. Integrating them out is a theorem, for `P` beads and in continuous time. For a damping kernel that is not such a finite sum, for example a continuous bath spectrum, the kernel `γ̂` is given data, and the damped free measure is a definition. The explicit-bath theorems `bead_bath_identity`, `loop_bath_identity` and `loop_bath_partition_identity` ask that `γ̂` is the kernel `bathKernel` of the given baths. The theorems of parts (b) and (c) that take the kernel as given, on the effective action, the free energy, condensation and the barrier, hold for every kernel with `γ̂(ν) ≥ 0` for `ν ≥ 0`.
- **Weights.** `w_k` lies in `(0,1)` for `n ≠ 0` and equals 0 at `n = 0`.
- **Thermodynamic limit.** The condensation theorems are about sequences of systems with uniform constants. Along the whole sequence they assume `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, the bound `C_mat N` on the weighted bare dipole fluctuations of every mode, and the bare basin `[F_mat(m) - F_mat]/N ≥ c₀ m² - ε_n` with one `c₀ > 0`, one set of polarizations and `ε_n → 0`. The temperature may change along the sequence, so the limit `T → 0` is included. "No condensation" and "exclusion" mean here: for large `N`, if the centroid window at `m` has positive bare weight, the gap `[F_PF(m) - F_PF]/N` has the lower bound of Eq. (8), and this lower bound is positive. For `M = o(N)` it is `c₀ m² - ½ C_mat α_max M/N - ε_n`, uniformly over all `m` of the set, which must satisfy `|m| ≥ m₀ > 0`. At fixed mode density, `M/N → η > 0`, it is `c₀ m² - C_mat ∑_k α_k/(2N) - ε_n` for one `m` with `|m| > √(C_mat ᾱ η/(2c₀))`, where `ᾱ` is the limit of the average `α_k`.
- **Environment hypothesis.** The sub-Gaussian bound is asked for almost every path of the reacting unit.
- **Barrier.** `loop_barrier_scaling` also assumes `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, cavity-only coupling, a reaction coordinate that depends on the reacting unit only, two windows of positive probability, and the bound `C_C N_TS` on the weighted fluctuations of the reacting unit, conditioned on each of the two windows. For `2 C_env > 1` it needs one more hypothesis in both windows: `e^{(2 C_env - 1)𝒜}` is integrable and `Λ_Q(2 C_env - 1) ≤ C_Λ M N_TS/N`. The sub-Gaussian bound does not give this.
- **Log-concave laws** are defined by Borell's inequality for compact sets. Total mass one and finite dimension are not part of the definition `IsSymmLogConcave`. Both hold separately where it is used. The inequality that the paper takes from Anderson's theorem is proved from it. A law with an even log-concave density satisfies the definition by the Prékopa–Leindler theorem, which is not part of this development.
- **Quartic wells.** The bound is `Λ_Q(a₀) ≤ K/N` for large `N`, for dipoles of the reacting unit that grow at most linearly. For `P` beads the constant `K` depends on the reacting unit, `β`, `ħ`, `P`, `M`, `α_max` and the exponent, and not on the environment or on `N`. The matter potential must split as `V = V_C + V_env`: `V_C` and the reaction coordinate depend on the reacting unit only, and `V_env` depends on the environment only. In continuous time the matter law has the form `c e^{-β∫V_C} dW` with a reference measure `W` on loops. The constant then depends on `β`, `ħ`, `M`, `α_max`, the exponent, the growth constants of the potential and the dipoles, and two given numbers: `J`, a bound for `c ∫ e^{-(β/2)∫V_C} dW`, and `p₀`, a lower bound for the probability of the centroid window. For a uniform `K/N` bound this proof requires a common positive lower bound `p₀` on the probabilities of the chosen windows (fixed before `K` and `N₀`), as well as uniform `J`; positive probability at each `N` alone is insufficient for shrinking windows.

## Theorem 3.3

| Printed claim | Lean |
| --- | --- |
| (a) Eq. (12) from the equations of motion | `gle_kernel`, `thm_3_3a_matrix_dyson_and_screening` |
| (a) the matrix `1 + DΛ` is invertible | `dyson_isUnit_half_plane`, `dyson_isUnit_real_axis` |
| (a) damped oscillators satisfy the response hypotheses | `damped_oscillator_passive`, `damped_oscillator_passive_half_plane` |
| (a) scalar form (13) for homogeneous susceptibility, orthogonal spectator rows and nonzero denominators | `thm_3_3a_matrix_dyson_and_screening` |
| (a) Hadamard rows, norm bounds, convergence in probability | `hadamard_deletion`, `offdiagonal_bounds`, `offdiagonal_tendsto_in_probability` |
| (a) `O(M N_TS/N)` for every spectator profile, and two-sided for well-conditioned Gram matrices | `kernel_half_plane_bound`, `gram_scaling` |
| (a) rank-1 collapse | `rank_one_collapse_general`, `rank_one_collapse` |
| (a) Eq. (14) | `thm_3_3a_global_grote_hynes` |
| (a) Eq. (15) | `thm_3_3a_pgh_accretivity_bound` |
| (a) barrier trajectory and its velocity transform | `separatrix_solves`, `fourier_sech`, `separatrix_velocity_transform` |
| (a) Eq. (16) | `separatrix_dissipation_bound`, `dissipative_kernel_measurable`, `thm_3_3a_pgh_accretivity_bound` |
| (b) variances, `g_K`, oscillator strength, softening | `aligned_cluster_averages`, `kirkwood_factor_monotone`, `aligned_cluster_response`, `softened_cluster_averages`, `single_molecule_numerator` |
| (c) Eq. (17) | `modeCount_tendsto`, `thm_3_3c_lattice_sum_limit` |
| (c) Eqs. (18)–(20) and the fourth weight | `closed_form_limits`, `thm_3_3c_closed_form_integrals` |

- `gle_kernel` holds at a fixed `z` with `Re z > 0` for differentiable `Q`, `C²` cavity trajectories, and absolute integrability (`L¹`) of all eight Laplace integrands at which the Laplace transforms converge and `z² + zγ_k + ω_k² ≠ 0` for every mode. Noise sources and initial values are collected in an explicit extra term. The invertibility of `1 + DΛ` is a hypothesis there and is proved for every `z ≠ 0` with `Re z ≥ 0` when the modes are damped, `γ_k > 0`, and the spectators are passive at `z`, `Re (z χ_j(z)) ≥ 0`.
- For spectators that are passive at `z`, `kernel_half_plane_bound` gives the upper bound at every `z ≠ 0` with `Re z ≥ 0`. It assumes `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, a bound on the profile at the reacting unit, `ω_k ≥ ω_min > 0` and damping rates between `γ_min > 0` and `γ_max`. It needs no condition on the Gram matrix. `gram_scaling` adds a lower bound on the positive real axis, if the largest Gram eigenvalue is at most `κN` ("well-conditioned") and the couplings, frequencies, dampings and responses obey `0 < α_min ≤ α_k ≤ α_max`, `ω_k ≤ ω_max`, `γ_k ≥ 0` and `0 ≤ χ_j ≤ χ_max`. In both theorems the reacting unit consists of `N_TS` concerted dipoles. The constant of the lower bound is positive if also `u_min > 0` and `μ₀ ≠ 0`. Only then is the scaling two-sided.
- Equation (16) in versions 2 and 3 sets the well distance `q₀` in the unit-mass coordinate to one. In version 4 the same equation shows the factor `q̃₀²` explicitly. Lean's `q₀` is this `q̃₀`. The energy of the trajectory in `separatrix_solves` is `E_b q₀⁴`. The integrated estimate in `thm_3_3a_pgh_accretivity_bound` uses the unit distance and assumes measurability of the dissipative kernel. The general result `separatrix_dissipation_bound` derives that measurability from measurable spectator responses and includes the factor `q₀²`.
- The first identity in `thm_3_3a_matrix_dyson_and_screening` assumes invertibility for an arbitrary matrix. For the spectator matrix, `dyson_isUnit_half_plane` proves invertibility under the damping and passivity hypotheses above. The positive real axis has a separate result `dyson_isUnit_real_axis`.
- **Proposition B.1 of version 4.** In part (a), `offdiagonal_bounds` and `offdiagonal_tendsto_in_probability` bound the off-diagonal terms and give convergence in probability for a fixed spectral argument. The further relative-error estimate for the scalar kernel is outside Lean. For the uniform profile in part (b), see the equal-mode formula in `thm_3_3a_matrix_dyson_and_screening` and the bounds in `rank_one_collapse` and `rank_one_collapse_general`.

## Proposition 3.4

| Printed claim | Lean |
| --- | --- |
| (i) the rate bounds scale with `N_TS η_FB` | `dark_grote_hynes_scaling`, `dark_dissipation_scaling`, `planar_mode_bounds`, `closed_form_limits` |
| (i) the finite Matsubara sum has an upper bound of order `ω_k⁻²` at fixed `P`, `β` and `ħ`, for bounded damping | `prop_3_4i_dark_escape_scaling` |
| (i) the fluctuation hypothesis gives no such tail in continuous time | `no_uniform_matsubara_tail` |
| (ii) classical and quantum second moments | `classical_equipartition`, `quantum_second_moment` |
| (ii) Eq. (22) | `prop_3_4ii_nonequilibrium_escape` |
| (ii) single donor in an isolated harmonic system | `harmonic_flow`, `single_donor_bound` |
| (ii) block-Hadamard example | `block_hadamard_pairing` |
| (ii) steady-state balance and both heating bounds | `steady_state_balance` |

- `quantum_second_moment` is about an uncoupled mode without losses, `γ̂_k = 0`, and gives the second moment averaged over imaginary time.
- `single_donor_bound` is about one system that is positive definite with a margin `1 - κ`. The bound is `W_inj/((1-κ)(N-1))`. For a positive semidefinite interaction `κ` may be chosen as `0`. A family of systems with one common `κ` and bounded work has the rate `O(1/N)`. Without a common margin the constant could grow with `N`.
- `block_hadamard_pairing` uses equal molecular frequencies, equal mode frequencies, `λ² = α/N`, no direct interaction, and a momentum kick of the donor in a system at rest.
- In `steady_state_balance` the energy balance is derived from stationarity against compactly supported test functions. That a stationary law with finite kinetic energy exists is assumed.
- `prop_3_4ii_nonequilibrium_escape` includes two conditional estimates. Its work-allocation bound assumes nonnegative shares and a nonnegative residual adding up to the injected work. Its heating bounds assume the thermostat energy balance. The separate harmonic donor theorem above gives the bound with the margin `1 − κ`. The separate steady-state theorem derives the balance for a twice continuously differentiable potential with bounded sublevel sets and a stationary law of finite kinetic energy.
- For Eq. (22) the driven second moment is an input. Lean writes it as `c_exc f_exc N`. At a fixed positive excited fraction this agrees with `c(f_exc) N` in version 4 by taking `c_exc = c(f_exc)/f_exc`. The proof gives the scaling under its stated bounds and does not construct a driven state.

## Section 4.3

`sec4_3_zero_dse_condensation_lower_bound` and `sec4_3_shifted_field_reverse_triangle` cover the two deductions of Section 4.3 at the scope stated in their text. The second one proves the first absolute moment for a Gaussian density, and its inequality takes the first absolute moment on the joint law as a hypothesis. `bead_shifted_centroid_first_moment` proves it for the full equilibrium of `P` beads, for every `P`, and `bead_shifted_field_reverse_triangle` is the inequality there. Both are in `Phys/ShiftedCentroid.lean`. In the first one, the convexity of `t ↦ ln Z_t` and its derivative `χ_D ≥ 0` at `t = Ω_R²/2` are hypotheses. `zero_dse_susceptibility_bound` proves both for the `Z_t` of the paper, if it is finite for all `t ≥ 0`.

## Not in Lean

1. Equation (21) is a guide to the size of an effect. Its constant depends on the model.
2. The numerical estimates, including the figure in the abstract of version 4, the quadratures, simulations and 18 benchmarks. Section 3.4 of versions 2 and 3 contains numerical checks. Section 3.4 of version 4 contains theorems. The planar-cavity refractive indices appear in Appendix E, Table 15 of version 4.
3. The remarks on frequency disorder and anharmonic coupling in Theorem 3.3(b) of versions 2 and 3, now in Appendix B.4. The harmonic alignment and softening calculations have their own Lean results.
4. Version 4 adds Propositions 3.5 and 3.6 on electrons and nuclei and on rates at a fixed time. Both are proved in the paper only. The relative error in Proposition B.1(a) and the constant 4 in (†) after Theorem 3.3 are also outside Lean. The pointwise profile estimate in `dark_grote_hynes_scaling` uses `u_max²`. With `u_max = 2` the resulting coefficient in the large-area formula is 16. The paper improves it by averaging the polarizations and phases.
5. The open questions on quantum rates, barriers with electrons and kinetics in nanocavities (6.1, 6.3 and 6.4), and the conjecture on classical rate constants (6.2). Versions 2 and 3 place the open problems in Section 7 and have a different conjecture, on condensation with electrons.

## The compared statements

`RegistryChallenge.lean` states these 24 theorems, and `comparator.json` lists them.

| Result | Compared theorems |
| --- | --- |
| Theorem 3.1(a) | `classical_invariance` |
| Theorem 3.1(b), `P` beads | `bead_matsubara_identity`, `bead_bath_identity` |
| Theorem 3.1(b), continuous time | `loop_matsubara_identity`, `loop_bath_identity`, `loop_free_energy_bound`, `loop_condensation_inequality`, `loop_condensation_nogo`, `loop_condensation_fixed_density` |
| Theorem 3.1(c), continuous time | `loop_barrier_scaling`, `loop_subGaussian_of_gaussian`, `loop_subGaussian_of_logConcave`, `loop_quartic_cumulant_bound` |
| Theorem 3.3(a) | `gle_kernel`, `kernel_half_plane_bound`, `separatrix_dissipation_bound` |
| Theorem 3.3(b) | `aligned_cluster_averages`, `kirkwood_factor_monotone`, `aligned_cluster_response` |
| Theorem 3.3(c) | `closed_form_limits` |
| Proposition 3.4(i) | `dark_grote_hynes_scaling`, `dark_dissipation_scaling` |
| Proposition 3.4(ii) | `single_donor_bound`, `steady_state_balance` |

The other theorems in the tables above are proved in the library in the same way, but they are not part of this comparison. `RegistryChallenge.lean` is meant to be read on its own, so it is kept concise and under 1,000 lines. It has 999. Four omissions matter most:

1. **The general Grote–Hynes bounds, Eq. (14).** They stay in the library as `thm_3_3a_global_grote_hynes`, and their statement alone takes about 30 lines. The statement file has their application to the modes of a planar cavity instead, `dark_grote_hynes_scaling` (Proposition 3.4(i)), and the closed form of the mode count in it, `closed_form_limits` (Theorem 3.3(c)). The proof of `dark_grote_hynes_scaling` uses (14).
2. **The pointwise bound, Eq. (15).** It stays in the library as the first part of `thm_3_3a_pgh_accretivity_bound`. The compared theorem `separatrix_dissipation_bound` is the integrated bound (16), and its proof uses (15).
3. **The driven channel, Eq. (22).** It stays in the library as a part of `prop_3_4ii_nonequilibrium_escape`. It is a conditional scaling, as explained above.
4. **The rank-1 collapse.** For equal modes and uniform coupling, `rank_one_kernel` in `Phys/Dyson.lean` gives the formula when the denominator is nonzero. With `|∑_j χ_j| ≥ c_χ N` for `c_χ > 0`, `rank_one_collapse_general` gives the `O(N_TS/N)` bound at fixed nonzero `z` when the denominator stays bounded away from zero. `rank_one_collapse` covers the positive real axis with nonnegative responses and the case `|M λ² 𝒟(z) ∑_j χ_j| ≥ 2`.

The definitions in `RegistryChallenge.lean` are copies of those in `Defs/`, in the same order of files, and the comparator checks that both agree term by term. Five lines `local instance ..._proof_1` serve only this purpose. Each one is the instance `Nat.AtLeastTwo (1 + 1)` behind the numeral `2`, under the name that Lean gives it in the corresponding file of the library.

## Checking

`./scripts/check.sh` verifies the hashes of the statement files, scans the sources, builds the library and `RegistrySolution.lean`, and compares `AUDIT.md` with Lean's own axiom reports. `lake comparator --config=comparator.json` checks the 24 theorems of the library against `RegistryChallenge.lean`.

Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
