-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ## Section 2 & Theorem 3.1(a): Classical Multimode Pauli--Fierz Hamiltonian -/

/-- A finite linear Caldeira--Leggett dissipation bath coupled to one cavity mode,
carrying exact static counterterms as in Eq. (1) of the paper. -/
structure CavityBathMode where
  /-- Number of harmonic bath oscillators coupled to this cavity mode. -/
  B : ℕ
  /-- Bath oscillator masses `m_{k,α}`. -/
  m : Fin B → ℝ
  /-- Bath oscillator frequencies `ω_{k,α}`. -/
  ω : Fin B → ℝ
  /-- Linear bath--cavity coupling coefficients `c_{k,α}`. -/
  c : Fin B → ℝ

/-- Positivity condition for a cavity bath's masses and frequencies. -/
def CavityBathMode.IsPhysical (b : CavityBathMode) : Prop :=
  (∀ α : Fin b.B, 0 < b.m α) ∧ (∀ α : Fin b.B, 0 < b.ω α)

/-- Caldeira--Leggett bath Hamiltonian with exact static counterterm for one mode. -/
noncomputable def bathHamiltonian (b : CavityBathMode) (qc : ℝ) (y py : Fin b.B → ℝ) : ℝ :=
  ∑ α : Fin b.B,
    (py α ^ 2 / (2 * b.m α) +
      (1 / 2 : ℝ) * b.m α * b.ω α ^ 2 * (y α - b.c α / (b.m α * b.ω α ^ 2) * qc) ^ 2)

/-- Uncoupled cavity-bath Hamiltonian (`qc = 0`). -/
noncomputable def freeBathHamiltonian (b : CavityBathMode) (y py : Fin b.B → ℝ) : ℝ :=
  bathHamiltonian b 0 y py

/-- Single-mode Pauli--Fierz dipole-gauge cavity Hamiltonian with full dipole self-energy. -/
noncomputable def cavityModeHamiltonian (ω lam M_k qc pc : ℝ) : ℝ :=
  pc ^ 2 / 2 + ω ^ 2 / 2 * (qc + (lam / ω) * M_k) ^ 2

/-- Uncoupled single-mode cavity Hamiltonian (`lam = 0`). -/
noncomputable def freeCavityModeHamiltonian (ω qc pc : ℝ) : ℝ :=
  pc ^ 2 / 2 + ω ^ 2 / 2 * qc ^ 2

/-- Classical phase-space integral over one cavity mode `(qc, pc)` and its bath `(y, py)`
at fixed matter dipole projection `M_k`. -/
noncomputable def modeBoltzmann (β ω lam M_k : ℝ) (b : CavityBathMode) : ℝ :=
  ∫ qc : ℝ, ∫ pc : ℝ, ∫ y : Fin b.B → ℝ, ∫ py : Fin b.B → ℝ,
    Real.exp (-β * (cavityModeHamiltonian ω lam M_k qc pc + bathHamiltonian b qc y py))

/-- Uncoupled single-mode cavity + bath partition factor (`lam = 0`). -/
noncomputable def freeModeBoltzmann (β ω : ℝ) (b : CavityBathMode) : ℝ :=
  modeBoltzmann β ω 0 0 b

/-- Classical marginal Boltzmann weight on matter configuration `x` after integrating out
all `M` cavity modes and their Caldeira--Leggett baths. -/
noncomputable def pfMarginalWeight {α : Type*} (β : ℝ) (H_mat : α → ℝ) {M : ℕ}
    (ω lam : Fin M → ℝ) (M_dip : Fin M → α → ℝ) (bath : Fin M → CavityBathMode) (x : α) : ℝ :=
  Real.exp (-β * H_mat x) * ∏ k : Fin M, modeBoltzmann β (ω k) (lam k) (M_dip k x) (bath k)

/-- Uncoupled classical cavity + bath partition function `Z_{cav,free}`. -/
noncomputable def zCavFree (β : ℝ) {M : ℕ} (ω : Fin M → ℝ) (bath : Fin M → CavityBathMode) : ℝ :=
  ∏ k : Fin M, freeModeBoltzmann β (ω k) (bath k)

/-! ## Theorem 3.1(b)--(c): Nuclear Matsubara Action and Quantum Barrier Shifts -/

/-- Matsubara cavity-screening weight `w_k(ν)` of Eq. (6). -/
noncomputable def matsubaraWeight (ω γ ν : ℝ) : ℝ :=
  (ν ^ 2 + |ν| * γ) / (ω ^ 2 + ν ^ 2 + |ν| * γ)

/-- Finite-`P` ring-polymer Matsubara frequency `ν̃_n = (2P/(βℏ)) sin(π n / P)`. -/
noncomputable def ringPolymerFreq (P : ℕ) (β hbar : ℝ) (n : ℕ) : ℝ :=
  (2 * (P : ℝ) / (β * hbar)) * Real.sin (Real.pi * (n : ℝ) / (P : ℝ))

/-- Quadratic Matsubara cavity action `S_{cav}^{(k,n)}(q, M)` after integrating out the
harmonic cavity bath. -/
noncomputable def cavityMatsubaraAction (β hbar ω γ lam ν : ℝ) (q M : ℂ) : ℝ :=
  (β * hbar / 2) *
    ((ν ^ 2 + |ν| * γ + ω ^ 2) * ‖q‖ ^ 2 + 2 * ω * lam * (star q * M).re + lam ^ 2 * ‖M‖ ^ 2)

/-- Discrete Fourier coefficient `M^{(n)} = P⁻¹ ∑_s e^{2π i n s / P} f(s)` for a `P`-bead
ring-polymer path. -/
noncomputable def dftCoeff {P : ℕ} (f : Fin P → ℝ) (n : Fin P) : ℂ :=
  ((P : ℂ)⁻¹) * ∑ s : Fin P,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (P : ℂ)) * (f s : ℂ)

/-- Non-negative nuclear Matsubara effective action `ΔS_eff[x]` of Eq. (6) over an arbitrary
index set `ι` of nonzero Matsubara modes. -/
noncomputable def matsubaraEffectiveAction {Ω ι : Type*} (β hbar : ℝ) {M : ℕ}
    (ω lam : Fin M → ℝ) (γ : Fin M → ι → ℝ) (ν : ι → ℝ)
    (M_dip : Fin M → ι → Ω → ℂ) (x : Ω) : ℝ :=
  (β * hbar / 2) * ∑ k : Fin M, (lam k) ^ 2 *
    ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n x‖ ^ 2

/-- Cavity-induced free-energy shift `ΔF_PF = -β⁻¹ ln ∫ exp(-ΔS_eff / ℏ) dP`. -/
noncomputable def freeEnergyShift {Ω : Type*} [MeasurableSpace Ω] (β hbar : ℝ) (μ : Measure Ω) (ΔS : Ω → ℝ) : ℝ :=
  -(1 / β) * Real.log (∫ x, Real.exp (-(ΔS x) / hbar) ∂μ)

/-- Reacting-unit quadratic Matsubara functional `𝒜[x_C] = ∑_{k,n} |A_k^{(n)}|²`. -/
noncomputable def reactingAction {Ω_C ι : Type*} {M : ℕ}
    (A : Fin M → ι → Ω_C → ℂ) (xC : Ω_C) : ℝ :=
  ∑ k : Fin M, ∑' n : ι, ‖A k n xC‖ ^ 2

/-- Environment quadratic Matsubara functional `ℬ[x_env] = ∑_{k,n} |B_k^{(n)}|²`. -/
noncomputable def envAction {Ω_env ι : Type*} {M : ℕ}
    (B : Fin M → ι → Ω_env → ℂ) (xE : Ω_env) : ℝ :=
  ∑ k : Fin M, ∑' n : ι, ‖B k n xE‖ ^ 2

/-- Cross-term `Re ∑_{k,n} (A_k^{(n)})^* B_k^{(n)}`. -/
noncomputable def crossAction {Ω_C Ω_env ι : Type*} {M : ℕ}
    (A : Fin M → ι → Ω_C → ℂ) (B : Fin M → ι → Ω_env → ℂ) (xC : Ω_C) (xE : Ω_env) : ℝ :=
  ∑ k : Fin M, ∑' n : ι, (star (A k n xC) * B k n xE).re

/-- Dressed environment expectation `E_{P̃_env}[f]` with weight `exp(-ℬ)`. -/
noncomputable def dressedEnvExpect {Ω_env ι : Type*} [MeasurableSpace Ω_env] {M : ℕ}
    (μ_env : Measure Ω_env) (B : Fin M → ι → Ω_env → ℂ) (f : Ω_env → ℝ) : ℝ :=
  (∫ xE, Real.exp (-(envAction B xE)) ∂μ_env)⁻¹ *
    ∫ xE, Real.exp (-(envAction B xE)) * f xE ∂μ_env

/-- Partition-function ratio `Z_PF(Q) / Z_PF^{(\C)}(Q)` of Eq. (11). -/
noncomputable def barrierZRatio {Ω_C Ω_env ι : Type*} [MeasurableSpace Ω_C] [MeasurableSpace Ω_env] {M : ℕ}
    (μ_C : Measure Ω_C) (μ_env : Measure Ω_env)
    (A : Fin M → ι → Ω_C → ℂ) (B : Fin M → ι → Ω_env → ℂ) : ℝ :=
  ∫ xC, Real.exp (-(reactingAction A xC)) *
    dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE)) ∂μ_C

/-- Conditional cumulant generating function `Λ_Q(α) = β⁻¹ ln ⟨e^{α 𝒜}⟩_{mat|Q}`. -/
noncomputable def cumulantGenFun {Ω_C ι : Type*} [MeasurableSpace Ω_C] {M : ℕ}
    (β α : ℝ) (μ_C : Measure Ω_C) (A : Fin M → ι → Ω_C → ℂ) : ℝ :=
  (1 / β) * Real.log (∫ xC, Real.exp (α * reactingAction A xC) ∂μ_C)

/-! ## Theorem 3.3(a): Matrix Dyson Reaction-Field Theory, Grote--Hynes, and PGH Accretivity -/

/-- Scalar cavity propagator `𝒟_k(z) = (z² + z γ_{c,k}) / (z² + z γ_{c,k} + ω_k²)` in ℂ. -/
noncomputable def cavityDysonScalar (ω γ : ℝ) (z : ℂ) : ℂ :=
  (z ^ 2 + z * (γ : ℂ)) / (z ^ 2 + z * (γ : ℂ) + (ω : ℂ) ^ 2)

/-- Diagonal cavity propagator matrix `D(z) = diag(𝒟_k(z))`. -/
noncomputable def cavityDysonDiag {M : ℕ} (ω γ : Fin M → ℝ) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (fun k => cavityDysonScalar (ω k) (γ k) z)

/-- Spectator susceptibility matrix `Λ_{k k'}(z) = λ_k λ_{k'} ∑_{j ∉ C} u_k(r_j) u_{k'}(r_j) χ_j(z)`. -/
noncomputable def spectatorLambda {M Nspec : ℕ} (lam : Fin M → ℝ)
    (u : Fin M → Fin Nspec → ℝ) (χ : Fin Nspec → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k k' =>
    (lam k : ℂ) * (lam k' : ℂ) * ∑ j : Fin Nspec, (u k j : ℂ) * (u k' j : ℂ) * χ j

/-- Exact `M × M` Matrix Dyson dressed cavity memory kernel `K̂_{cav,eff}^{(C)}(z)` of Eq. (12). -/
noncomputable def matrixDysonKernel {M : ℕ} (MC : ℝ) (v : Fin M → ℝ)
    (D Λ : Matrix (Fin M) (Fin M) ℂ) (z : ℂ) : ℂ :=
  (z * (MC : ℂ))⁻¹ *
    ((fun k => (v k : ℂ)) ⬝ᵥ ((1 + D * Λ)⁻¹ * D).mulVec (fun k => (v k : ℂ)))

/-- Positive real-axis cavity propagator `𝒟_k(λ)` for Grote--Hynes analysis. -/
noncomputable def cavityDysonScalarReal (ω γ l : ℝ) : ℝ :=
  (l ^ 2 + l * γ) / (l ^ 2 + l * γ + ω ^ 2)

/-- Positive real-axis diagonal propagator matrix `D(λ)`. -/
noncomputable def cavityDysonDiagReal {M : ℕ} (ω γ : Fin M → ℝ) (l : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun k => cavityDysonScalarReal (ω k) (γ k) l)

/-- Positive real-axis spectator susceptibility matrix `Λ(λ)`. -/
noncomputable def spectatorLambdaReal {M Nspec : ℕ} (lam : Fin M → ℝ)
    (u : Fin M → Fin Nspec → ℝ) (χ : Fin Nspec → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k k' =>
    lam k * lam k' * ∑ j : Fin Nspec, u k j * u k' j * χ j

/-- Positive real-axis Matrix Dyson cavity memory kernel `K̂_{cav,eff}^{(C)}(λ)`. -/
noncomputable def matrixDysonKernelReal {M : ℕ} (MC : ℝ) (v : Fin M → ℝ)
    (D Λ : Matrix (Fin M) (Fin M) ℝ) (l : ℝ) : ℝ :=
  (l * MC)⁻¹ * (v ⬝ᵥ ((1 + D * Λ)⁻¹ * D).mulVec v)

/-- Squared Fourier transform of the uncoupled unit-mass quartic separatrix velocity
`|ṽ_{sep,0}(ω)|² = 2 π² ω² / (ω_b² cosh²(π ω / (2 ω_b)))`. -/
noncomputable def separatrixVelSq (ω_b ω : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * ω ^ 2 / (ω_b ^ 2 * (Real.cosh (Real.pi * ω / (2 * ω_b))) ^ 2)

/-- Squared Frobenius norm of a complex `M × M` matrix. -/
noncomputable def frobeniusNormSq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ k : Fin M, ∑ k' : Fin M, ‖A k k'‖ ^ 2

/-- Euclidean operator norm bound via vector ratios: `OpNormLe A C` means `0 ≤ C` and
`‖A v‖_2 ≤ C ‖v‖_2` for all `v : Fin M → ℂ`. -/
def OpNormLe {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : Fin M → ℂ, (∑ k : Fin M, ‖A.mulVec v k‖ ^ 2) ≤ C ^ 2 * (∑ k : Fin M, ‖v k‖ ^ 2)

/-! ## Theorem 3.3(b): Stiffening Static Kirkwood `g_K` Cluster -/

/-- Difference-squared ferromagnetic alignment potential
`V_align = (K_dom / (2 N_corr)) ∑_{i < j} (x_i - x_j)² = (K_dom / (4 N_corr)) ∑_{i,j} (x_i - x_j)²`. -/
noncomputable def kirkwoodAlignPotential {Ncorr : ℕ} (K_dom : ℝ) (x : Fin Ncorr → ℝ) : ℝ :=
  (K_dom / (4 * (Ncorr : ℝ))) * ∑ i : Fin Ncorr, ∑ j : Fin Ncorr, (x i - x j) ^ 2

/-- Cluster potential Hessian `H_cl = ω_mol² I + K_dom (I - N_corr⁻¹ 1 1ᵀ)`. -/
noncomputable def kirkwoodHessian (Ncorr : ℕ) (ω_mol K_dom : ℝ) :
    Matrix (Fin Ncorr) (Fin Ncorr) ℝ :=
  Matrix.of fun i j => (if i = j then ω_mol ^ 2 + K_dom else 0) - K_dom / (Ncorr : ℝ)

/-- Explicit inverse of `kirkwoodHessian`. -/
noncomputable def kirkwoodHessianInv (Ncorr : ℕ) (ω_mol K_dom : ℝ) :
    Matrix (Fin Ncorr) (Fin Ncorr) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (ω_mol ^ 2 + K_dom)⁻¹ else 0) +
      ((ω_mol ^ 2)⁻¹ - (ω_mol ^ 2 + K_dom)⁻¹) / (Ncorr : ℝ)

/-- Static Kirkwood alignment factor `g_K(K_dom)` for an identical harmonic cluster. -/
noncomputable def kirkwoodGFactor (Ncorr : ℕ) (ω_mol K_dom : ℝ) : ℝ :=
  (Ncorr : ℝ) * (ω_mol ^ 2 + K_dom) / ((Ncorr : ℝ) * ω_mol ^ 2 + K_dom)

/-! ## Theorem 3.3(c): Area-Cancelling 3D Fabry--Pérot Mode-Density Integrals -/

/-- Planar 3D Fabry--Pérot dispersion `ω(k_∥) = √(ω_0² + (c / n_r)² k_∥²)`. -/
noncomputable def fpDispersion (ω0 c_light nr k_sq : ℝ) : ℝ :=
  Real.sqrt (ω0 ^ 2 + (c_light / nr) ^ 2 * k_sq)

/-- Continuum single-branch Fabry--Pérot mode-density integral `η_FP[W]` of Eq. (17). -/
noncomputable def fpModeDensityIntegral (nr I_pol ρ Lz c_light ω0 : ℝ) (W : ℝ → ℝ) : ℝ :=
  (nr ^ 2 * I_pol / (Real.pi * ρ * Lz * c_light ^ 2)) * ∫ ω in Set.Ioi ω0, ω * W ω

/-- Resonant top-hat window `W_box(ω) = 1_{[ω_0, ω_0 + Δω]}`. -/
noncomputable def fpWeightBox (ω0 Δω ω : ℝ) : ℝ :=
  if ω0 ≤ ω ∧ ω ≤ ω0 + Δω then 1 else 0

/-- UV-cutoff Lorentzian window `W_Lor(ω) = Γ² / ((ω - ω_0)² + Γ²) · 1_{[ω_0, ω_max]}`. -/
noncomputable def fpWeightLor (ω0 Γ ωmax ω : ℝ) : ℝ :=
  if ω0 ≤ ω ∧ ω ≤ ωmax then Γ ^ 2 / ((ω - ω0) ^ 2 + Γ ^ 2) else 0

/-- Full-band `ω^{-2}` window `W_FB(ω) = (ω_0 / ω)² · 1_{[ω_0, ω_UV]}`. -/
noncomputable def fpWeightFB (ω0 ωUV ω : ℝ) : ℝ :=
  if ω0 ≤ ω ∧ ω ≤ ωUV then (ω0 / ω) ^ 2 else 0

/-- Grote--Hynes full-band window `W_GH(ω) = a² / (ω² + a²) · 1_{[ω_0, ω_UV]}`. -/
noncomputable def fpWeightGH (ω0 a ωUV ω : ℝ) : ℝ :=
  if ω0 ≤ ω ∧ ω ≤ ωUV then a ^ 2 / (ω ^ 2 + a ^ 2) else 0

/-- Classical Riemann integrability on a compact interval `[a, b]` characterized by
continuous Darboux bracketing. -/
def IsRiemannIntegrableOn (W : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ g_lo g_hi : ℝ → ℝ,
      ContinuousOn g_lo (Set.Icc a b) ∧
      ContinuousOn g_hi (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, g_lo x ≤ W x ∧ W x ≤ g_hi x) ∧
      (∫ x in a..b, (g_hi x - g_lo x)) < ε

end OpticalCavityChemistryParadox
