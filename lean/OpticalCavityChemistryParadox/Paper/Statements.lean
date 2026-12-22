-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Core
public import OpticalCavityChemistryParadox.Defs.Dynamics
public import OpticalCavityChemistryParadox.Defs.Loops
public import OpticalCavityChemistryParadox.Defs.System
import OpticalCavityChemistryParadox.Proofs.Equilibrium
import OpticalCavityChemistryParadox.Proofs.EquilibriumCompanion
import OpticalCavityChemistryParadox.Proofs.MatrixDyson
import OpticalCavityChemistryParadox.Proofs.PGHAccretivity
import OpticalCavityChemistryParadox.Proofs.Kirkwood
import OpticalCavityChemistryParadox.Proofs.FabryPerot
import OpticalCavityChemistryParadox.Proofs.Escape

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ## Theorem 3.1: Equilibrium Statistical Mechanics and Full-DSE Condensation No-Go -/

/-- Theorem 3.1(a): Exact classical equilibrium invariance under the untruncated multimode
Pauli--Fierz Hamiltonian with counterterm-complete Caldeira--Leggett cavity baths (Eq. (4)). -/
theorem thm_3_1a_classical_invariance
    {α : Type*} [MeasurableSpace α] (μ_mat : Measure α)
    (β : ℝ) (hβ : 0 < β) (H_mat : α → ℝ)
    {M : ℕ} (ω lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (M_dip : Fin M → α → ℝ) (bath : Fin M → CavityBathMode)
    (hbath : ∀ k, (bath k).IsPhysical) :
    0 < zCavFree β ω bath ∧
    (∀ x : α, pfMarginalWeight β H_mat ω lam M_dip bath x =
      Real.exp (-β * H_mat x) * zCavFree β ω bath) ∧
    (∀ A : Set α, ∫ x in A, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat =
      (∫ x in A, Real.exp (-β * H_mat x) ∂μ_mat) * zCavFree β ω bath) ∧
    (0 < ∫ x, Real.exp (-β * H_mat x) ∂μ_mat →
      (∀ A : Set α,
        (∫ x in A, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat) /
          (∫ x, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat) =
        (∫ x in A, Real.exp (-β * H_mat x) ∂μ_mat) /
          (∫ x, Real.exp (-β * H_mat x) ∂μ_mat)) ∧
      (-(1 / β) * Real.log
        ((∫ x, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat) /
          ((∫ x, Real.exp (-β * H_mat x) ∂μ_mat) * zCavFree β ω bath)) = 0)) ∧
    (∀ Q_ts Q_R : Set α,
      0 < ∫ x in Q_ts, Real.exp (-β * H_mat x) ∂μ_mat →
      0 < ∫ x in Q_R, Real.exp (-β * H_mat x) ∂μ_mat →
      (-(1 / β) * Real.log
        ((∫ x in Q_ts, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat) /
          (∫ x in Q_R, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat))) -
      (-(1 / β) * Real.log
        ((∫ x in Q_ts, Real.exp (-β * H_mat x) ∂μ_mat) /
          (∫ x in Q_R, Real.exp (-β * H_mat x) ∂μ_mat))) = 0) :=
  Proofs.thm_3_1a_classical_invariance μ_mat β hβ H_mat ω lam hω M_dip bath hbath

/-- Theorem 3.1(b) (Part 1): Nuclear Matsubara effective action weights `w_k(0) = 0`,
`0 < w_k(ν) < 1` for `ν ≠ 0`, exact quadratic completion and Gaussian cavity integration (Eqs.
(5)--(6)), zero mean `⟨q_{c,k} + (λ_k/ω_k) M_k⟩ = 0` of the shifted field at a fixed dipole value,
and finite-`P` Parseval sufficiency bound. -/
theorem thm_3_1b_matsubara_action :
    (∀ ω γ : ℝ, 0 < ω → 0 ≤ γ →
      matsubaraWeight ω γ 0 = 0 ∧
      ∀ ν : ℝ, ν ≠ 0 → 0 < matsubaraWeight ω γ ν ∧ matsubaraWeight ω γ ν < 1) ∧
    (∀ β hbar ω γ lam ν : ℝ, 0 < ω → 0 ≤ γ → ∀ q M : ℂ,
      let A : ℝ := ν ^ 2 + |ν| * γ + ω ^ 2
      0 < A ∧
      cavityMatsubaraAction β hbar ω γ lam ν q M =
        (β * hbar / 2) *
          (A * ‖q + ((ω * lam / A : ℝ) : ℂ) * M‖ ^ 2 +
            lam ^ 2 * matsubaraWeight ω γ ν * ‖M‖ ^ 2)) ∧
    (∀ β hbar ω γ lam ν : ℝ, 0 < β → 0 < hbar → 0 < ω → 0 ≤ γ → ∀ M : ℂ,
      (∫ qr : ℝ, ∫ qi : ℝ,
        Real.exp (-(cavityMatsubaraAction β hbar ω γ lam ν ((qr : ℂ) + (qi : ℂ) * Complex.I) M) / hbar)) =
      (∫ qr : ℝ, ∫ qi : ℝ,
        Real.exp (-(cavityMatsubaraAction β hbar ω γ 0 ν ((qr : ℂ) + (qi : ℂ) * Complex.I) 0) / hbar)) *
        Real.exp (-(β / 2) * lam ^ 2 * matsubaraWeight ω γ ν * ‖M‖ ^ 2)) ∧
    (∀ β ω lam M0 : ℝ, 0 < β → 0 < ω →
      (∫ q : ℝ, (q + (lam / ω) * M0) *
        Real.exp (-(β * ω ^ 2 / 2) * (q + (lam / ω) * M0) ^ 2)) = 0) ∧
    (∀ (P : ℕ) (f : Fin (P + 1) → ℝ) (ω : ℝ) (γ ν : Fin (P + 1) → ℝ),
      0 < ω → (∀ n, 0 ≤ γ n) →
      (∑ n : Fin (P + 1),
        if n = 0 then (0 : ℝ) else matsubaraWeight ω (γ n) (ν n) * ‖dftCoeff f n‖ ^ 2) ≤
      ((P + 1 : ℕ) : ℝ)⁻¹ * (∑ s : Fin (P + 1), (f s) ^ 2) - ‖dftCoeff f 0‖ ^ 2) :=
  Proofs.thm_3_1b_matsubara_action

/-- Theorem 3.1(b) (Part 2): For `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max` and weighted bare
fluctuations of every mode at most `C_mat N`: cavity free-energy shift bound `0 ≤ ΔF_PF ≤ O(M)` (Eq.
(7)) and full-DSE centroid-condensation bound (Eq. (8)), with explicit pathwise and expectation
summability (excluding divergent-series artifacts) and minimal measurability for the conditioned
bound. Given the bare basin `c₀ m² - eps`, the gap `[F_PF(m) - F_PF]/N` is at least
`c₀ m² - C_mat (∑_k α_k)/(2N) - eps`. For `c₀ > 0` and `M > 0` it is positive if this lower bound
is. For `M = o(N)` the last part is about numbers only: for `c₀ > 0`, `m ≠ 0` and `eps_n → 0`, the
lower bound `c₀ m² - (C_mat α_max/2) M_n/n - eps_n` is positive for large `n`. -/
theorem thm_3_1b_free_energy_and_condensation_nogo
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β hbar : ℝ) (hβ : 0 < β) (hhbar : 0 < hbar)
    {M N : ℕ} (hN : 0 < N)
    (ω α lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (hα_nn : ∀ k, 0 ≤ α k) (α_max : ℝ) (hα_le : ∀ k, α k ≤ α_max)
    (hlam_sq : ∀ k, (lam k) ^ 2 = α k / (N : ℝ))
    (γ : Fin M → ι → ℝ) (hγ : ∀ k n, 0 ≤ γ k n) (ν : ι → ℝ)
    (M_dip : Fin M → ι → Ω → ℂ)
    (hint_term : ∀ k n, Integrable (fun x => ‖M_dip k n x‖ ^ 2) μ)
    (hsum_x : ∀ k x, Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n x‖ ^ 2))
    (hsum_int : ∀ k,
      Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ))
    (hint_ΔS : Integrable (matsubaraEffectiveAction β hbar ω lam γ ν M_dip) μ)
    (C_mat : ℝ) (hC_nn : 0 ≤ C_mat)
    (hfluct : ∀ k : Fin M,
      (∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ) ≤
        C_mat * (N : ℝ)) :
    let ΔS := matsubaraEffectiveAction β hbar ω lam γ ν M_dip
    let ΔF := freeEnergyShift β hbar μ ΔS
    0 ≤ ΔF ∧
    ΔF ≤ (1 / 2 : ℝ) * ∑ k : Fin M, (lam k) ^ 2 *
      ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ ∧
    ΔF ≤ (C_mat / 2) * ∑ k : Fin M, α k ∧
    ΔF ≤ (C_mat * α_max / 2) * (M : ℝ) ∧
    (∀ (μ_m : Measure Ω) [IsProbabilityMeasure μ_m],
      AEMeasurable ΔS μ_m → 0 ≤ freeEnergyShift β hbar μ_m ΔS) ∧
    (∀ (μ_m : Measure Ω) [IsProbabilityMeasure μ_m],
      AEMeasurable ΔS μ_m →
      ∀ (F_mat_m F_mat c0 eps m : ℝ),
        c0 * m ^ 2 - eps ≤ (F_mat_m - F_mat) / (N : ℝ) →
        c0 * m ^ 2 - (C_mat * (∑ k : Fin M, α k)) / (2 * (N : ℝ)) - eps ≤
          ((F_mat_m + freeEnergyShift β hbar μ_m ΔS) - (F_mat + ΔF)) / (N : ℝ)) ∧
    (∀ (μ_m : Measure Ω) [IsProbabilityMeasure μ_m],
      AEMeasurable ΔS μ_m →
      ∀ (F_mat_m F_mat c0 eps m : ℝ),
        0 < c0 → 0 < M →
        c0 * m ^ 2 - eps ≤ (F_mat_m - F_mat) / (N : ℝ) →
        (C_mat * ((∑ k : Fin M, α k) / (M : ℝ)) * ((M : ℝ) / (N : ℝ)) / 2 + eps < c0 * m ^ 2 →
          0 < ((F_mat_m + freeEnergyShift β hbar μ_m ΔS) - (F_mat + ΔF)) / (N : ℝ)) ∧
        (eps ≤ 0 →
          Real.sqrt (C_mat * ((∑ k : Fin M, α k) / (M : ℝ)) * ((M : ℝ) / (N : ℝ)) / (2 * c0)) < |m| →
          0 < ((F_mat_m + freeEnergyShift β hbar μ_m ΔS) - (F_mat + ΔF)) / (N : ℝ))) ∧
    (∀ (M_seq : ℕ → ℕ) (eps_seq : ℕ → ℝ) (c0 m : ℝ),
      0 < c0 → m ≠ 0 →
      Tendsto (fun n : ℕ => (M_seq n : ℝ) / (n : ℝ)) atTop (nhds 0) →
      Tendsto eps_seq atTop (nhds 0) →
      ∀ᶠ n : ℕ in atTop,
        0 < c0 * m ^ 2 - (C_mat * α_max / 2) * ((M_seq n : ℝ) / (n : ℝ)) - eps_seq n) :=
  Proofs.thm_3_1b_free_energy_and_condensation_nogo
    μ β hbar hβ hhbar hN ω α lam hω hα_nn α_max hα_le hlam_sq γ hγ ν M_dip
    hint_term hsum_x hsum_int hint_ΔS C_mat hC_nn hfluct

/-- Theorem 3.1(c): Non-perturbative two-sided quantum centroid barrier-shift bound (Eqs. (9)--(11))
for cavity-only reaction--environment coupling (`V_int(x_C, x_env) = 0`) and a sub-Gaussian dressed
environment with constant `C_env`, deriving `E_{P̃_env}[B_k^{(n)}] = 0` from an explicit
measure-preserving imaginary-time shift leaving `envAction` invariant and rotating `B_k^{(n)}` by a
nontrivial phase, proving both `2 C_env ≤ 1` and `2 C_env > 1` regimes, and deducing the explicit
`O(M N_TS / N)` bound from mean-action bounds of this order. If `2 C_env > 1`, the bound also
contains the larger of the two cumulants `Λ_R(2 C_env - 1)` and `Λ_TS(2 C_env - 1)`. -/
theorem thm_3_1c_quantum_barrier_bound
    {Ω_C Ω_env ι : Type*} [MeasurableSpace Ω_C] [MeasurableSpace Ω_env] [Countable ι]
    (μ_R μ_TS : Measure Ω_C) [IsProbabilityMeasure μ_R] [IsProbabilityMeasure μ_TS]
    (μ_env : Measure Ω_env) [IsProbabilityMeasure μ_env]
    (β : ℝ) (hβ : 0 < β) {M : ℕ}
    (A : Fin M → ι → Ω_C → ℂ) (B : Fin M → ι → Ω_env → ℂ)
    (hZ_env_pos : 0 < ∫ xE, Real.exp (-(envAction B xE)) ∂μ_env)
    (hint_env_B : ∀ k n, Integrable (fun xE => (Real.exp (-(envAction B xE)) : ℂ) * B k n xE) μ_env)
    (hint_cross_tsum : ∀ xC,
      Integrable (fun xE => Real.exp (-(envAction B xE)) * crossAction A B xC xE) μ_env ∧
      ∫ xE, Real.exp (-(envAction B xE)) * crossAction A B xC xE ∂μ_env =
        ∑ k : Fin M, ∑' n : ι,
          (star (A k n xC) * ∫ xE, (Real.exp (-(envAction B xE)) : ℂ) * B k n xE ∂μ_env).re)
    (hshift_inv : ∀ k n, ∃ (T : Ω_env → Ω_env) (θ : ℝ),
      MeasurePreserving T μ_env μ_env ∧
      (∀ xE, envAction B (T xE) = envAction B xE) ∧
      Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 ∧
      ∀ xE, B k n (T xE) = Complex.exp (Complex.I * (θ : ℂ)) * B k n xE)
    (hint_exp_cross : ∀ xC,
      Integrable (fun xE => Real.exp (-(envAction B xE)) * Real.exp (-2 * crossAction A B xC xE)) μ_env)
    (hint_A_R : Integrable (reactingAction A) μ_R)
    (hint_A_TS : Integrable (reactingAction A) μ_TS)
    (hint_ratio_R : Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μ_R)
    (hint_ratio_TS : Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μ_TS)
    (C_env : ℝ)
    (hsubG : ∀ xC : Ω_C,
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE)) ≤
        Real.exp (2 * C_env * reactingAction A xC)) :
    let ΔF_R := -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B)
    let ΔF_TS := -(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B)
    let ΔΔF := ΔF_TS - ΔF_R
    (∀ k n, ∫ xE, (Real.exp (-(envAction B xE)) : ℂ) * B k n xE ∂μ_env = 0) ∧
    (∀ xC, 1 ≤ dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) ∧
    ΔF_R ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μ_R ∧
    ΔF_TS ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS ∧
    (2 * C_env ≤ 1 →
      -(1 / β) * ∫ xC, reactingAction A xC ∂μ_R ≤ ΔΔF ∧
      ΔΔF ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS) ∧
    (1 < 2 * C_env →
      Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_R →
      Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_TS →
      0 ≤ cumulantGenFun β (2 * C_env - 1) μ_R A ∧
      0 ≤ cumulantGenFun β (2 * C_env - 1) μ_TS A ∧
      -(1 / β) * ∫ xC, reactingAction A xC ∂μ_R - cumulantGenFun β (2 * C_env - 1) μ_TS A ≤ ΔΔF ∧
      ΔΔF ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS + cumulantGenFun β (2 * C_env - 1) μ_R A) ∧
    (∀ (N N_TS : ℕ) (α_max C_C : ℝ),
      0 < N → 0 ≤ α_max → 0 ≤ C_C →
      (∫ xC, reactingAction A xC ∂μ_R) ≤ (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) →
      (∫ xC, reactingAction A xC ∂μ_TS) ≤ (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) →
      (2 * C_env ≤ 1 → |ΔΔF| ≤ (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ))) ∧
      (1 < 2 * C_env →
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_R →
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_TS →
        |ΔΔF| ≤ (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) +
          max (cumulantGenFun β (2 * C_env - 1) μ_R A)
              (cumulantGenFun β (2 * C_env - 1) μ_TS A))) :=
  Proofs.thm_3_1c_quantum_barrier_bound
    μ_R μ_TS μ_env β hβ A B hZ_env_pos hint_env_B hint_cross_tsum hshift_inv hint_exp_cross
    hint_A_R hint_A_TS hint_ratio_R hint_ratio_TS C_env hsubG

/-- Theorem 3.1(c) (Gaussian/RPA screening matrix bound): For any Hermitian PSD Matsubara
covariance matrix `G ≽ 0` with largest eigenvalue bound `λ_max ≥ 0`, `I + G` is positive
definite and `G (I + G)⁻¹` obeys the strict sub-unity bound `λ_max / (1 + λ_max) < 1`. -/
theorem thm_3_1c_gaussian_rpa_norm {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (hG : G.PosSemidef)
    (lam_max : ℝ) (hlam_nn : 0 ≤ lam_max)
    (hspec : ∀ v : Fin M → ℂ, (star v ⬝ᵥ G.mulVec v).re ≤ lam_max * (star v ⬝ᵥ v).re) :
    (1 + G).PosDef ∧
    lam_max / (1 + lam_max) < 1 ∧
    ∀ v : Fin M → ℂ,
      0 ≤ (star v ⬝ᵥ (G * (1 + G)⁻¹).mulVec v).re ∧
      (star v ⬝ᵥ (G * (1 + G)⁻¹).mulVec v).re ≤
        (lam_max / (1 + lam_max)) * (star v ⬝ᵥ v).re :=
  Proofs.thm_3_1c_gaussian_rpa_norm G hG lam_max hlam_nn hspec

/-! ## Theorem 3.3: Matrix Dyson Theory, Global GH & PGH Bounds, Static `g_K`, and 3D FP Integrals -/

/-- Theorem 3.3(a) (Part 1): Exact `M × M` Matrix Dyson equation and projected kernel (Eq. (12))
where `1 + D Λ` is invertible and no mode denominator vanishes, diagonal homogeneous spectator Gram
reduction to Eq. (13), orthogonal-row deletion/centering decomposition with Frobenius/operator-norm
bounds for bounded profiles and `λ_k² = α_k/N`, `0 ≤ α_k ≤ α_max`, and a Markov tail bound for
pairwise uncorrelated fluctuations of bounded variance, and rank-1 uniform-coupling
Sherman--Morrison formula with uniform-in-`M` `O(N_TS / N)` collapse for `N_TS` concerted dipoles
and `λ² = α/N` if `|χ_tot| ≥ c_χ N` with `c_χ > 0` and `|1 + M λ² 𝒟(z) χ_tot| ≥ δ > 0`. -/
theorem thm_3_3a_matrix_dyson_and_screening :
    (∀ {M : ℕ} (MC : ℝ) (ω γ lam μ'_C : Fin M → ℝ) (z Q_C : ℂ) (Λ : Matrix (Fin M) (Fin M) ℂ)
      (q Penv E : Fin M → ℂ),
      (∀ k, z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2 ≠ 0) →
      (∀ k, (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) * q k =
        -(ω k : ℂ) * (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k)) →
      (∀ k, E k = (ω k : ℂ) * q k + (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k)) →
      (∀ k, (lam k : ℂ) * Penv k = -(Λ.mulVec E k)) →
      IsUnit (1 + cavityDysonDiag ω γ z * Λ) →
      E = ((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * cavityDysonDiag ω γ z).mulVec
        (fun k => ((lam k * μ'_C k : ℝ) : ℂ) * Q_C) ∧
      (z * (MC : ℂ))⁻¹ * (∑ k : Fin M, ((lam k * μ'_C k : ℝ) : ℂ) * E k) =
        matrixDysonKernel MC (fun k => lam k * μ'_C k) (cavityDysonDiag ω γ z) Λ z * Q_C) ∧
    (∀ {M Nspec : ℕ} (MC : ℝ) (ω γ lam v : Fin M → ℝ) (u : Fin M → Fin Nspec → ℝ)
      (z χ_env : ℂ),
      (∀ k k' : Fin M, k ≠ k' → ∑ j : Fin Nspec, u k j * u k' j = 0) →
      let χ_tot : Fin M → ℂ := fun k => ∑ j : Fin Nspec, ((u k j : ℝ) : ℂ) ^ 2 * χ_env
      (∀ k, 1 + cavityDysonScalar (ω k) (γ k) z * ((lam k : ℂ) ^ 2 * χ_tot k) ≠ 0) →
      spectatorLambda lam u (fun _ => χ_env) =
        Matrix.diagonal (fun k => (lam k : ℂ) ^ 2 * χ_tot k) ∧
      matrixDysonKernel MC v (cavityDysonDiag ω γ z) (spectatorLambda lam u (fun _ => χ_env)) z =
        (z * (MC : ℂ))⁻¹ * ∑ k : Fin M,
          ((v k : ℂ) ^ 2 * cavityDysonScalar (ω k) (γ k) z) /
            (1 + (lam k : ℂ) ^ 2 * cavityDysonScalar (ω k) (γ k) z * χ_tot k)) ∧
    (∀ {M N : ℕ} (α lam : Fin M → ℝ) (u : Fin M → Fin N → ℝ)
      (α_max u_max : ℝ) (S_C : Finset (Fin N)) (χ_bar : ℂ) (δχ : Fin N → ℂ),
      0 < N →
      (∀ k k' : Fin M, k ≠ k' → ∑ j : Fin N, u k j * u k' j = 0) →
      (∀ k, 0 ≤ α k ∧ α k ≤ α_max) →
      (∀ k, (lam k) ^ 2 = α k / (N : ℝ)) →
      (∀ k j, |u k j| ≤ u_max) → 0 ≤ u_max →
      let Λ_off : Matrix (Fin M) (Fin M) ℂ :=
        Matrix.of fun k k' =>
          if k = k' then 0
          else ((lam k * lam k' : ℝ) : ℂ) *
            ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) * (χ_bar + δχ j)
      let Λ_del : Matrix (Fin M) (Fin M) ℂ :=
        Matrix.of fun k k' =>
          if k = k' then 0
          else -((lam k * lam k' : ℝ) : ℂ) * χ_bar * ∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)
      let Λ_rand : Matrix (Fin M) (Fin M) ℂ :=
        Matrix.of fun k k' =>
          if k = k' then 0
          else ((lam k * lam k' : ℝ) : ℂ) *
            ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) * δχ j
      let B_del : ℝ := α_max * u_max ^ 2 * ‖χ_bar‖ * ((M : ℝ) * (S_C.card : ℝ) / (N : ℝ))
      Λ_off = Λ_del + Λ_rand ∧
      frobeniusNormSq Λ_del ≤ B_del ^ 2 ∧
      OpNormLe Λ_del B_del) ∧
    (∀ {M N Nspec : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (α lam : Fin M → ℝ) (u : Fin M → Fin Nspec → ℝ)
      (α_max u_max v_max : ℝ) (δχ : Fin Nspec → Ω → ℂ),
      0 < N → Nspec ≤ N →
      (∀ k, 0 ≤ α k ∧ α k ≤ α_max) →
      (∀ k, (lam k) ^ 2 = α k / (N : ℝ)) →
      (∀ k j, |u k j| ≤ u_max) → 0 ≤ u_max → 0 ≤ v_max →
      (∀ j j', Integrable (fun ω => (star (δχ j ω) * δχ j' ω).re) μ) →
      (∀ j j', j ≠ j' → ∫ ω, (star (δχ j ω) * δχ j' ω).re ∂μ = 0) →
      (∀ j, ∫ ω, ‖δχ j ω‖ ^ 2 ∂μ ≤ v_max) →
      let Λ_rand : Ω → Matrix (Fin M) (Fin M) ℂ := fun ω =>
        Matrix.of fun k k' =>
          if k = k' then 0
          else ((lam k * lam k' : ℝ) : ℂ) * ∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω
      (∫ ω, frobeniusNormSq (Λ_rand ω) ∂μ ≤
        (α_max * u_max ^ 2) ^ 2 * v_max * ((M : ℝ) ^ 2 / (N : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε →
        (μ {ω | ε ^ 2 ≤ frobeniusNormSq (Λ_rand ω)}).toReal ≤
          ((α_max * u_max ^ 2) ^ 2 * v_max * ((M : ℝ) ^ 2 / (N : ℝ))) / ε ^ 2)) ∧
    (∀ {M : ℕ} (MC ω_c γ_c lam v0 : ℝ) (z χ_tot : ℂ),
      let D : Matrix (Fin M) (Fin M) ℂ := cavityDysonDiag (fun _ => ω_c) (fun _ => γ_c) z
      let Λ : Matrix (Fin M) (Fin M) ℂ :=
        Matrix.of fun _ _ => (lam : ℂ) ^ 2 * χ_tot
      let d0 : ℂ := cavityDysonScalar ω_c γ_c z
      1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot ≠ 0 →
      matrixDysonKernel MC (fun _ => v0) D Λ z =
        (z * (MC : ℂ))⁻¹ * ((M : ℂ) * (v0 : ℂ) ^ 2 * d0) /
          (1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot) ∧
      (∀ (N : ℕ) (N_TS m0 μ0' α c_chi δ : ℝ),
        0 < N → 0 < MC → 0 < m0 → 0 < α → 0 < c_chi → 0 < δ → 0 < ‖z‖ →
        lam ^ 2 = α / (N : ℝ) →
        v0 ^ 2 / MC = (N_TS * μ0' ^ 2 / m0) * (α / (N : ℝ)) →
        c_chi * (N : ℝ) ≤ ‖χ_tot‖ →
        δ ≤ ‖1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot‖ →
        ‖matrixDysonKernel MC (fun _ => v0) D Λ z‖ ≤
          ((1 + 1 / δ) * (N_TS * μ0' ^ 2 / (‖z‖ * m0 * c_chi))) / (N : ℝ))) :=
  Proofs.thm_3_3a_matrix_dyson_and_screening

/-- Theorem 3.3(a) (Part 2): Global (arbitrary-`Ω_R`) Grote--Hynes upper bounds (Eq. (14)) for
damped modes, given positive roots `l0` and `lGH` of the root equations without and with the cavity,
for arbitrary non-diagonal `M`-mode spatial profiles and passive linear-response spectators
(`χ_j(λ) ≥ 0` and non-increasing for `λ > 0`), for both general passive matter baths (`λ K_mat(λ)`
non-decreasing) and Markovian matter baths via Loewner monotonicity. -/
theorem thm_3_3a_global_grote_hynes
    {M Nspec : ℕ} (MC ω_ts : ℝ) (hMC : 0 < MC) (hω_ts : 0 < ω_ts)
    (ω γ lam v : Fin M → ℝ) (hω : ∀ k, 0 < ω k) (hγ : ∀ k, 0 < γ k)
    (u : Fin M → Fin Nspec → ℝ)
    (χ : Fin Nspec → ℝ → ℝ)
    (hχ_pos : ∀ j l, 0 < l → 0 ≤ χ j l)
    (hχ_anti : ∀ j l1 l2, 0 < l1 → l1 ≤ l2 → χ j l2 ≤ χ j l1)
    (K_mat : ℝ → ℝ)
    (l0 lGH : ℝ) (hl0 : 0 < l0) (hlGH : 0 < lGH)
    (hroot0 : l0 ^ 2 + l0 * K_mat l0 = ω_ts ^ 2)
    (hrootGH : lGH ^ 2 + lGH * K_mat lGH +
      lGH * matrixDysonKernelReal MC v
        (cavityDysonDiagReal ω γ lGH)
        (spectatorLambdaReal lam u (fun j => χ j lGH)) lGH = ω_ts ^ 2) :
    let K_cav0 := matrixDysonKernelReal MC v
      (cavityDysonDiagReal ω γ l0) (spectatorLambdaReal lam u (fun j => χ j l0)) l0
    let κ0 := l0 / ω_ts
    let κGH := lGH / ω_ts
    ((∀ l1 l2, 0 < l1 → l1 ≤ l2 → l1 * K_mat l1 ≤ l2 * K_mat l2) →
      lGH ≤ l0 ∧
      0 ≤ (κ0 - κGH) / κ0 ∧
      (κ0 - κGH) / κ0 ≤ K_cav0 / l0 ∧
      K_cav0 / l0 ≤ (MC * l0 ^ 2)⁻¹ *
        ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2))) ∧
    ((∃ γ_m : ℝ, 0 ≤ γ_m ∧ ∀ l, K_mat l = γ_m) →
      0 ≤ (κ0 - κGH) / κ0 ∧
      (κ0 - κGH) / κ0 ≤ l0 * K_cav0 / ω_ts ^ 2 ∧
      l0 * K_cav0 / ω_ts ^ 2 ≤ (MC * ω_ts ^ 2)⁻¹ *
        ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2))) :=
  Proofs.thm_3_3a_global_grote_hynes
    MC ω_ts hMC hω_ts ω γ lam v hω hγ u χ hχ_pos hχ_anti K_mat l0 lGH hl0 hlGH hroot0 hrootGH

/-- Theorem 3.3(a) (Part 3): For damped modes and passive spectators: pointwise frequency-domain
matrix accretivity bound (Eq. (15)) and exact-constant global upper bound on the bare-separatrix PGH
dissipation functional (Eq. (16)) if the dissipative kernel is measurable, including exact
hyperbolic integrals `∫_0^∞ x² sech² x dx = π²/12` and `∫_0^∞ x⁴ sech² x dx = 7π⁴/240`. -/
theorem thm_3_3a_pgh_accretivity_bound
    {M Nspec : ℕ} (MC ω_b : ℝ) (hMC : 0 < MC) (hω_b : 0 < ω_b)
    (ω γ lam v : Fin M → ℝ) (hω : ∀ k, 0 < ω k) (hγ : ∀ k, 0 < γ k)
    (u : Fin M → Fin Nspec → ℝ)
    (χ : Fin Nspec → ℝ → ℂ)
    (hpassive : ∀ j w, 0 < w → 0 ≤ w * (χ j w).im) :
    let K_re : ℝ → ℝ := fun w =>
      (matrixDysonKernel MC v
        (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u (fun j => χ j w))
        (-Complex.I * (w : ℂ))).re
    (∀ w : ℝ, 0 < w →
      IsUnit (1 + cavityDysonDiag ω γ (-Complex.I * (w : ℂ)) *
        spectatorLambda lam u (fun j => χ j w)) ∧
      0 ≤ K_re w ∧
      K_re w ≤ MC⁻¹ * ∑ k : Fin M, (v k) ^ 2 * ((γ k ^ 2 + w ^ 2) / (γ k * ω k ^ 2))) ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 / (Real.cosh x) ^ 2 = Real.pi ^ 2 / 12) ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (Real.cosh x) ^ 2 = 7 * Real.pi ^ 4 / 240) ∧
    (AEStronglyMeasurable K_re (volume.restrict (Set.Ioi (0 : ℝ))) →
      0 ≤ (1 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w * K_re w ∧
      (1 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w * K_re w ≤
        ∑ k : Fin M, ((v k) ^ 2 / (MC * ω k ^ 2)) *
          ((4 / 3 : ℝ) * ω_b * γ k + (28 / 15 : ℝ) * ω_b ^ 3 / γ k)) :=
  Proofs.thm_3_3a_pgh_accretivity_bound MC ω_b hMC hω_b ω γ lam v hω hγ u χ hpassive

/-- Theorem 3.3(b): Stiffening static Kirkwood `g_K` no-amplification in identical harmonic
clusters: exact center-of-mass eigenvalue and oscillator-strength invariance under
difference-squared ferromagnetic alignment `V_align`, while `g_K` increases solely by suppressing
single-molecule variance (strictly for `Ncorr ≥ 2`), plus the parenthetical softening mean-field
comparison. -/
theorem thm_3_3b_kirkwood_no_amplification
    (Ncorr : ℕ) (hN : 0 < Ncorr) (ω_mol K_dom β : ℝ)
    (hω : 0 < ω_mol) (hK : 0 ≤ K_dom) (hβ : 0 < β) :
    (∀ x : Fin Ncorr → ℝ,
      (1 / 2 : ℝ) * (x ⬝ᵥ (kirkwoodHessian Ncorr ω_mol K_dom).mulVec x) =
        (ω_mol ^ 2 / 2) * ∑ i : Fin Ncorr, (x i) ^ 2 + kirkwoodAlignPotential K_dom x) ∧
    (kirkwoodHessian Ncorr ω_mol K_dom).mulVec (fun _ => 1) = (ω_mol ^ 2) • (fun _ => 1) ∧
    (∀ v : Fin Ncorr → ℝ, ∑ i : Fin Ncorr, v i = 0 →
      (kirkwoodHessian Ncorr ω_mol K_dom).mulVec v = (ω_mol ^ 2 + K_dom) • v) ∧
    (kirkwoodHessian Ncorr ω_mol K_dom).PosDef ∧
    kirkwoodHessian Ncorr ω_mol K_dom * kirkwoodHessianInv Ncorr ω_mol K_dom = 1 ∧
    β⁻¹ * ((fun _ => 1) ⬝ᵥ (kirkwoodHessianInv Ncorr ω_mol K_dom).mulVec (fun _ => 1)) =
      (Ncorr : ℝ) / (β * ω_mol ^ 2) ∧
    (∀ i : Fin Ncorr,
      β⁻¹ * kirkwoodHessianInv Ncorr ω_mol K_dom i i =
        (β * (Ncorr : ℝ))⁻¹ *
          ((ω_mol ^ 2)⁻¹ + ((Ncorr : ℝ) - 1) * (ω_mol ^ 2 + K_dom)⁻¹) ∧
      ((fun _ => 1) ⬝ᵥ (kirkwoodHessianInv Ncorr ω_mol K_dom).mulVec (fun _ => 1)) /
        ((Ncorr : ℝ) * kirkwoodHessianInv Ncorr ω_mol K_dom i i) =
        kirkwoodGFactor Ncorr ω_mol K_dom) ∧
    kirkwoodGFactor Ncorr ω_mol 0 = 1 ∧
    (2 ≤ Ncorr → ∀ K1 K2 : ℝ, 0 ≤ K1 → K1 < K2 →
      kirkwoodGFactor Ncorr ω_mol K1 < kirkwoodGFactor Ncorr ω_mol K2) ∧
    (∀ (z γ : ℂ) (y : Fin Ncorr → ℂ),
      z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2 ≠ 0 →
      (((z ^ 2 + z * γ) • (1 : Matrix (Fin Ncorr) (Fin Ncorr) ℂ) +
        (kirkwoodHessian Ncorr ω_mol K_dom).map Complex.ofReal).mulVec y = fun _ => 1) →
      ((Ncorr : ℂ)⁻¹ * ∑ i : Fin Ncorr, y i) = (z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2)⁻¹) ∧
    (∀ a J1 J2 : ℝ, 0 < J1 → J1 < J2 → J2 < a →
      let H_soft : ℝ → Matrix (Fin Ncorr) (Fin Ncorr) ℝ := fun J =>
        Matrix.of fun i j => (if i = j then a else 0) - J / (Ncorr : ℝ)
      (H_soft J1).mulVec (fun _ => 1) = (a - J1) • (fun _ => 1) ∧
      (β * (Ncorr : ℝ))⁻¹ * ((a - J1)⁻¹ + ((Ncorr : ℝ) - 1) * a⁻¹) <
        (β * (Ncorr : ℝ))⁻¹ * ((a - J2)⁻¹ + ((Ncorr : ℝ) - 1) * a⁻¹)) :=
  Proofs.thm_3_3b_kirkwood_no_amplification Ncorr hN ω_mol K_dom β hω hK hβ

/-- Theorem 3.3(c) (Part 1): Area-cancelling 3D Fabry--Pérot 2D lattice-sum convergence to the
continuum weighted mode-density integral (Eq. (17)), for `W ≥ 0` that is Riemann integrable on
bounded intervals and lies below a non-increasing `W̄` with `∫_{ω₀}^∞ ω W̄(ω) dω < ∞`. -/
theorem thm_3_3c_lattice_sum_limit
    (nr I_pol ρ Lz c_light ω0 : ℝ)
    (hnr : 0 < nr) (hI : 0 ≤ I_pol) (hρ : 0 < ρ) (hLz : 0 < Lz)
    (hc : 0 < c_light) (hω0 : 0 < ω0)
    (W Wbar : ℝ → ℝ)
    (hW_bounds : ∀ ω : ℝ, ω0 ≤ ω → 0 ≤ W ω ∧ W ω ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0))
    (hW_riem : ∀ Λ : ℝ, ω0 < Λ → IsRiemannIntegrableOn W ω0 Λ) :
    Tendsto
      (fun Lxy : ℝ =>
        (2 * I_pol / (ρ * Lxy ^ 2 * Lz)) *
          ∑' n : ℤ × ℤ,
            W (fpDispersion ω0 c_light nr
              ((2 * Real.pi / Lxy) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))))
      atTop
      (nhds (fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 W)) :=
  Proofs.thm_3_3c_lattice_sum_limit
    nr I_pol ρ Lz c_light ω0 hnr hI hρ hLz hc hω0 W Wbar hW_bounds hWbar_anti hWbar_int hW_riem

/-- Theorem 3.3(c) (Part 2): Exact closed-form single-branch 3D Fabry--Pérot mode-density integrals
for the resonant box (Eq. (18)), UV-cutoff Lorentzian (Eq. (19)), full-band `ω^{-2}` (Eq. (20)), and
adjacent Grote--Hynes `a² / (ω² + a²)` weights, for cutoffs at or above `ω₀`. -/
theorem thm_3_3c_closed_form_integrals
    (nr I_pol ρ Lz c_light lam_IR : ℝ)
    (hnr : 0 < nr) (hρ : 0 < ρ) (hLz : 0 < Lz) (hc : 0 < c_light) (hlam_IR : 0 < lam_IR) :
    let ω0 : ℝ := 2 * Real.pi * c_light / lam_IR
    let prefactor : ℝ := 4 * Real.pi * nr ^ 2 * I_pol / (ρ * Lz * lam_IR ^ 2)
    (∀ Δω : ℝ, 0 ≤ Δω →
      fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 (fpWeightBox ω0 Δω) =
        prefactor * (Δω / ω0 + (1 / 2 : ℝ) * (Δω / ω0) ^ 2)) ∧
    (∀ Γ ωmax : ℝ, 0 < Γ → ω0 ≤ ωmax →
      fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 (fpWeightLor ω0 Γ ωmax) =
        prefactor *
          ((Γ / ω0) * Real.arctan ((ωmax - ω0) / Γ) +
            (Γ ^ 2 / (2 * ω0 ^ 2)) * Real.log (1 + ((ωmax - ω0) / Γ) ^ 2))) ∧
    (∀ ωUV : ℝ, ω0 ≤ ωUV →
      fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 (fpWeightFB ω0 ωUV) =
        prefactor * Real.log (ωUV / ω0)) ∧
    (∀ a ωUV : ℝ, 0 < a → ω0 ≤ ωUV →
      fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 (fpWeightGH ω0 a ωUV) =
        (prefactor / 2) * (a ^ 2 / ω0 ^ 2) * Real.log ((ωUV ^ 2 + a ^ 2) / (ω0 ^ 2 + a ^ 2))) :=
  Proofs.thm_3_3c_closed_form_integrals nr I_pol ρ Lz c_light lam_IR hnr hρ hLz hc hlam_IR

/-! ## Proposition 3.4: Escape Scaling Criteria and Constructive Pathways -/

/-- Proposition 3.4(i): Dark equilibrium scaling criteria (Channels A & B): upper bounds of order
`ω_k^{-2}`, at fixed `P`, `β` and `ħ`, for the finite-`P` Matsubara weight sum and the multimode
weighted sum under uniformly bounded cavity damping and, for the multimode sum, unweighted
fluctuation sums of at most `C_C N_TS` per mode (the constant grows with `P`), explicit `N_TS`
scaling factor entering planar linear-response bounds, fixed-`(M, N_TS)` large-`N` dilution, and the
continuous-time non-implication (`w_k(ω_k) = 1/2` at `γ = 0`). -/
theorem prop_3_4i_dark_escape_scaling :
    (∀ (P : ℕ) (β hbar ω γ_max : ℝ) (γ f : Fin P → ℝ),
      0 < β → 0 < hbar → 0 < ω → 0 ≤ γ_max →
      (∀ n, 0 ≤ γ n ∧ γ n ≤ γ_max) → (∀ n, 0 ≤ f n) →
      let ν_max : ℝ := 2 * (P : ℝ) / (β * hbar)
      (∑ n : Fin P, matsubaraWeight ω (γ n) (ringPolymerFreq P β hbar n.1) * f n) ≤
        ((ν_max ^ 2 + ν_max * γ_max) / ω ^ 2) * ∑ n : Fin P, f n) ∧
    (∀ {M : ℕ} (P N : ℕ) (β hbar γ_max C_C N_TS : ℝ) (ω α : Fin M → ℝ)
      (γ f : Fin M → Fin P → ℝ),
      0 < N → 0 < β → 0 < hbar → 0 ≤ γ_max → 0 ≤ C_C → 0 ≤ N_TS →
      (∀ k, 0 < ω k) → (∀ k, 0 ≤ α k) →
      (∀ k n, 0 ≤ γ k n ∧ γ k n ≤ γ_max) →
      (∀ k n, 0 ≤ f k n) →
      (∀ k, (∑ n : Fin P, f k n) ≤ C_C * N_TS) →
      let ν_max : ℝ := 2 * (P : ℝ) / (β * hbar)
      (∑ k : Fin M, (α k / (N : ℝ)) *
        ∑ n : Fin P, matsubaraWeight (ω k) (γ k n) (ringPolymerFreq P β hbar n.1) * f k n) ≤
      (ν_max ^ 2 + ν_max * γ_max) * C_C * (N_TS / (N : ℝ)) *
        ∑ k : Fin M, α k / (ω k) ^ 2) ∧
    (∀ (N_TS m0 μ0' lam u ω_k : ℝ),
      0 < N_TS → 0 < m0 →
      let MC : ℝ := N_TS * m0
      let v_k : ℝ := lam * (u * N_TS * μ0')
      (v_k ^ 2) / (MC * ω_k ^ 2) = (N_TS * μ0' ^ 2 / m0) * (u ^ 2 * lam ^ 2 / ω_k ^ 2)) ∧
    (∀ (M N_TS : ℕ), Tendsto (fun N : ℕ => ((M : ℝ) * (N_TS : ℝ)) / (N : ℝ)) atTop (nhds 0)) ∧
    (∀ ω : ℝ, 0 < ω → matsubaraWeight ω 0 ω = 1 / 2) :=
  Proofs.prop_3_4i_dark_escape_scaling

/-- Proposition 3.4(ii): Non-equilibrium macroscopic polariton excitation (Channel C, Eq. (22)):
classical equilibrium shifted-displacement equipartition `⟨q̃_{c,k}²⟩ = (β ω_k²)⁻¹`, for a driven
second moment `c_exc f_exc N` (a hypothesis) the value `α c_exc f_exc` of `λ²` times it, with a
positive lower bound if `α`, `c_exc` and `f_exc` have positive lower bounds, isolated single-donor
bound `W_inj/(N-1)` on the mean energy per acceptor, given exact energy balance with a nonnegative
residual energy, and `O(M/N)` upper bounds on the mean molecular heating for two continuous
thermostats (the one in `T_cav - T_mol` if all `T_{c,k} ≥ T_mol`), given their steady-state energy
balance as a hypothesis (`steady_state_balance` derives it). -/
theorem prop_3_4ii_nonequilibrium_escape :
    (∀ β ω M_shift : ℝ, 0 < β → 0 < ω →
      (∫ q : ℝ, (q + M_shift) ^ 2 * Real.exp (-(β * ω ^ 2 / 2) * (q + M_shift) ^ 2)) /
        (∫ q : ℝ, Real.exp (-(β * ω ^ 2 / 2) * (q + M_shift) ^ 2)) =
      (β * ω ^ 2)⁻¹) ∧
    (∀ (N : ℕ) (lam_sq α c_exc f_exc q_neq_sq : ℝ),
      0 < N → lam_sq = α / (N : ℝ) → q_neq_sq = c_exc * f_exc * (N : ℝ) →
      lam_sq * q_neq_sq = α * c_exc * f_exc ∧
      ∀ α_min c_min f_min : ℝ,
        0 < α_min → α_min ≤ α → 0 < c_min → c_min ≤ c_exc → 0 < f_min → f_min ≤ f_exc →
        0 < α_min * c_min * f_min ∧ α_min * c_min * f_min ≤ lam_sq * q_neq_sq) ∧
    (∀ (N : ℕ) (ΔE : Fin (N - 1) → ℝ) (E_res W_inj : ℝ),
      2 ≤ N → (∀ j, 0 ≤ ΔE j) → 0 ≤ E_res →
      (∑ j : Fin (N - 1), ΔE j) + E_res = W_inj →
      0 ≤ ((N - 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (N - 1), ΔE j) ∧
      ((N - 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (N - 1), ΔE j) ≤ W_inj / ((N - 1 : ℕ) : ℝ)) ∧
    (∀ (N M : ℕ) (γ_m γ_c kB T_mol T_cav : ℝ) (T_i : Fin N → ℝ) (T_c : Fin M → ℝ),
      0 < N → 0 < γ_m → 0 ≤ γ_c → 0 < kB →
      (∑ i : Fin N, γ_m * kB * (T_i i - T_mol)) = (∑ k : Fin M, γ_c * kB * (T_cav - T_c k)) →
      ((∀ k, 0 ≤ T_c k) →
        (N : ℝ)⁻¹ * (∑ i : Fin N, (T_i i - T_mol)) ≤
          ((M : ℝ) * γ_c / ((N : ℝ) * γ_m)) * T_cav) ∧
      ((∀ k, T_mol ≤ T_c k) →
        (N : ℝ)⁻¹ * (∑ i : Fin N, (T_i i - T_mol)) ≤
          ((M : ℝ) * γ_c / ((N : ℝ) * γ_m)) * (T_cav - T_mol))) :=
  Proofs.prop_3_4ii_nonequilibrium_escape

/-! ## Section 4.3: Companion Analytical Deductions -/

/-- Section 4.3 (Zero-DSE classical condensation lower bound): Let the single-molecule law have
`μ₀(0,∞) = 1/2` and `∫_{q>0} q dμ₀ = a/2`. Restricting the i.i.d. classical partition function
`Z_t = E_0[exp(t D² / N)]`, if it is finite, to the all-positive-well event `{q_i > 0 ∀ i}` yields
`ln Z_t ≥ N (t a² - ln 2)` for `t ≥ 0`. The second part is about any functions `Z` and `χ_D`: if
`Z_0 = 1`, `Z_t > 0`, `ln Z_t` is convex on `t ≥ 0`, its derivative at `t = Ω_R²/2` is
`χ_D(Ω_R²/2) ≥ 0`, and the first bound holds there, then
`χ_D(Ω_R²/2) ≥ max(0, N (a² - 2 ln 2 / Ω_R²))`. The convexity and the derivative are hypotheses. -/
theorem sec4_3_zero_dse_condensation_lower_bound :
    (∀ (N : ℕ) (μ0 : Measure ℝ) [IsProbabilityMeasure μ0] (t a : ℝ),
      0 < N → 0 ≤ t →
      μ0 (Set.Ioi (0 : ℝ)) = ENNReal.ofReal (1 / 2 : ℝ) →
      (∫ q in Set.Ioi (0 : ℝ), q ∂μ0) = a / 2 →
      IntegrableOn (fun q : ℝ => q) (Set.Ioi (0 : ℝ)) μ0 →
      Integrable (fun x : Fin N → ℝ => Real.exp (t * (∑ i : Fin N, x i) ^ 2 / (N : ℝ)))
        (Measure.pi fun _ : Fin N => μ0) →
      (N : ℝ) * (t * a ^ 2 - Real.log 2) ≤
        Real.log (∫ x : Fin N → ℝ, Real.exp (t * (∑ i : Fin N, x i) ^ 2 / (N : ℝ))
          ∂(Measure.pi fun _ : Fin N => μ0))) ∧
    (∀ (N : ℕ) (a ΩR : ℝ) (Z χ_D : ℝ → ℝ),
      0 < N → 0 < ΩR →
      Z 0 = 1 →
      (∀ t : ℝ, 0 ≤ t → 0 < Z t) →
      0 ≤ χ_D (ΩR ^ 2 / 2) →
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => Real.log (Z t)) →
      HasDerivAt (fun t => Real.log (Z t)) (χ_D (ΩR ^ 2 / 2)) (ΩR ^ 2 / 2) →
      (N : ℝ) * ((ΩR ^ 2 / 2) * a ^ 2 - Real.log 2) ≤ Real.log (Z (ΩR ^ 2 / 2)) →
      max 0 ((N : ℝ) * (a ^ 2 - 2 * Real.log 2 / ΩR ^ 2)) ≤ χ_D (ΩR ^ 2 / 2)) :=
  Proofs.sec4_3_zero_dse_condensation_lower_bound

/-- Section 4.3 (Shifted-field reverse-triangle equilibrium consistency bound): Under conditional
Gaussian equipartition of the shifted cavity coordinate `q̃_c = q_c + (Ω_R / (ω_c √N)) D`, the exact
Gaussian first absolute moment is `√(2 / π) / (ω_c √β)`, and the reverse triangle inequality yields
`|m_c - (Ω_R / ω_c) m_D| ≤ √(2 / π) / (ω_c √(β N))`. The second part assumes that the first absolute
moment of `q̃_c` on the joint law has the Gaussian value of the first part. -/
theorem sec4_3_shifted_field_reverse_triangle :
    (∀ β ω_c : ℝ, 0 < β → 0 < ω_c →
      (∫ q : ℝ, |q| * Real.exp (-(β * ω_c ^ 2 / 2) * q ^ 2)) /
        (∫ q : ℝ, Real.exp (-(β * ω_c ^ 2 / 2) * q ^ 2)) =
      Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt β)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (N : ℕ) (β ω_c Ω_R : ℝ) (q_c D : Ω → ℝ),
      0 < N → 0 < β → 0 < ω_c → 0 ≤ Ω_R →
      Integrable (fun x => |q_c x|) μ →
      Integrable (fun x => |D x|) μ →
      Integrable (fun x => |q_c x + (Ω_R / (ω_c * Real.sqrt (N : ℝ))) * D x|) μ →
      (∫ x, |q_c x + (Ω_R / (ω_c * Real.sqrt (N : ℝ))) * D x| ∂μ) =
        Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt β) →
      let m_c : ℝ := (∫ x, |q_c x| ∂μ) / Real.sqrt (N : ℝ)
      let m_D : ℝ := (∫ x, |D x| ∂μ) / (N : ℝ)
      |m_c - (Ω_R / ω_c) * m_D| ≤ Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt (β * (N : ℝ)))) :=
  Proofs.sec4_3_shifted_field_reverse_triangle

/-! ## Section 3.1 Bridges: Multimode Finite-P Integration, Product Factorization, Per-Mode Scaling, and Uniform RPA Screening -/

/-- Theorem 3.1(b) companion (multimode finite-`P` complex Gaussian integration):
Integrates `M × P` independent complex Gaussian cavity coordinates at fixed dipoles via
Fubini product integration, yielding the multimode finite-`P` effective-action factor of
Eqs. (5)--(6) (real centroid and conjugate pairing remain separate). -/
theorem thm_3_1b_multimode_finiteP_gaussian_integral
    {M P : ℕ} (β hbar : ℝ) (hβ : 0 < β) (hhbar : 0 < hbar)
    (ω lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (γ : Fin M → Fin P → ℝ) (hγ : ∀ k n, 0 ≤ γ k n)
    (ν : Fin P → ℝ) (M_dip : Fin M → Fin P → ℂ) :
    (∫ qr : Fin M × Fin P → ℝ, ∫ qi : Fin M × Fin P → ℝ,
      ∏ p : Fin M × Fin P,
        Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam p.1) (ν p.2)
          ((qr p : ℂ) + (qi p : ℂ) * Complex.I) (M_dip p.1 p.2)) / hbar)) =
    (∫ qr : Fin M × Fin P → ℝ, ∫ qi : Fin M × Fin P → ℝ,
      ∏ p : Fin M × Fin P,
        Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) 0 (ν p.2)
          ((qr p : ℂ) + (qi p : ℂ) * Complex.I) 0) / hbar)) *
      Real.exp (-(β / 2) * ∑ k : Fin M, (lam k) ^ 2 *
        ∑ n : Fin P, matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n‖ ^ 2) :=
  Proofs.thm_3_1b_multimode_finiteP_gaussian_integral β hbar hβ hhbar ω lam hω γ hγ ν M_dip

/-- Theorem 3.1(c) companion (Eq. (11) product-law factorization): Starting from a product
probability law `μ_C ⊗ μ_env` (`V_int(x_C, x_env) = 0`) with summability and integrability,
integrating `exp(-∑_{k,n} ‖A_k^{(n)} + B_k^{(n)}‖²)` and multiplying by `(∫ exp(-ℬ) dμ_env)⁻¹`
yields `barrierZRatio` (physical partition interpretation retains the positive environment
denominator in the barrier theorem). -/
theorem thm_3_1c_product_factorization
    {Ω_C Ω_env ι : Type*} [MeasurableSpace Ω_C] [MeasurableSpace Ω_env]
    (μ_C : Measure Ω_C) [IsProbabilityMeasure μ_C]
    (μ_env : Measure Ω_env) [IsProbabilityMeasure μ_env]
    {M : ℕ} (A : Fin M → ι → Ω_C → ℂ) (B : Fin M → ι → Ω_env → ℂ)
    (hsumA : ∀ k xC, Summable (fun n : ι => ‖A k n xC‖ ^ 2))
    (hsumB : ∀ k xE, Summable (fun n : ι => ‖B k n xE‖ ^ 2))
    (hsumAB : ∀ k xC xE, Summable (fun n : ι => (star (A k n xC) * B k n xE).re))
    (hint_prod : Integrable
      (fun p : Ω_C × Ω_env =>
        Real.exp (-(∑ k : Fin M, ∑' n : ι, ‖A k n p.1 + B k n p.2‖ ^ 2)))
      (μ_C.prod μ_env)) :
    (∀ xC xE,
      (∑ k : Fin M, ∑' n : ι, ‖A k n xC + B k n xE‖ ^ 2) =
        reactingAction A xC + envAction B xE + 2 * crossAction A B xC xE) ∧
    (∫ xE, Real.exp (-(envAction B xE)) ∂μ_env)⁻¹ *
      (∫ p : Ω_C × Ω_env,
        Real.exp (-(∑ k : Fin M, ∑' n : ι, ‖A k n p.1 + B k n p.2‖ ^ 2))
        ∂(μ_C.prod μ_env)) =
      barrierZRatio μ_C μ_env A B :=
  Proofs.thm_3_1c_product_factorization μ_C μ_env A B hsumA hsumB hsumAB hint_prod

/-- Theorem 3.1(c) companion (per-mode reacting-fluctuation summation and common cumulant bound):
From the per-mode conditional reacting-unit Matsubara fluctuation bound
`∑_n w_k(ν_n) ⟨‖M_{k,C}^{(n)}‖²⟩_{mat|Q} ≤ C_C N_TS` with `λ_k² = α_k / N`, `0 ≤ α_k ≤ α_max`,
derives integrability and the aggregate mean-action bound
`⟨𝒜⟩_{mat|Q} ≤ (β/2) α_max C_C (M N_TS / N)`, then deduces the explicit two-regime barrier-shift
bound in `M N_TS / N` for a sub-Gaussian dressed environment whose law is invariant under
imaginary-time shifts that rotate each `B_k^{(n)}` by a nontrivial phase, using a common cumulant
bound in the upper-tail regime (uniform constants needed for the asymptotic order statement). -/
theorem thm_3_1c_per_mode_scaling
    {Ω_C Ω_env ι : Type*} [MeasurableSpace Ω_C] [MeasurableSpace Ω_env] [Countable ι]
    (μ_R μ_TS : Measure Ω_C) [IsProbabilityMeasure μ_R] [IsProbabilityMeasure μ_TS]
    (μ_env : Measure Ω_env) [IsProbabilityMeasure μ_env]
    (β : ℝ) (hβ : 0 < β) {M N N_TS : ℕ} (hN : 0 < N)
    (ω α lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (hα_nn : ∀ k, 0 ≤ α k) (α_max : ℝ) (hα_le : ∀ k, α k ≤ α_max)
    (hlam_sq : ∀ k, (lam k) ^ 2 = α k / (N : ℝ))
    (γ : Fin M → ι → ℝ) (hγ : ∀ k n, 0 ≤ γ k n) (ν : ι → ℝ)
    (M_C : Fin M → ι → Ω_C → ℂ) (B : Fin M → ι → Ω_env → ℂ)
    (hint_MC_R : ∀ k n, Integrable (fun xC => ‖M_C k n xC‖ ^ 2) μ_R)
    (hsum_MC_R : ∀ k, Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μ_R))
    (hint_MC_TS : ∀ k n, Integrable (fun xC => ‖M_C k n xC‖ ^ 2) μ_TS)
    (hsum_MC_TS : ∀ k, Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μ_TS))
    (C_C : ℝ) (hCC_nn : 0 ≤ C_C)
    (hfluct_R : ∀ k : Fin M,
      (∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μ_R) ≤
        C_C * (N_TS : ℝ))
    (hfluct_TS : ∀ k : Fin M,
      (∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μ_TS) ≤
        C_C * (N_TS : ℝ))
    (hZ_env_pos : 0 < ∫ xE, Real.exp (-(envAction B xE)) ∂μ_env)
    (hint_env_B : ∀ k n, Integrable (fun xE => (Real.exp (-(envAction B xE)) : ℂ) * B k n xE) μ_env)
    (hshift_inv : ∀ k n, ∃ (T : Ω_env → Ω_env) (θ : ℝ),
      MeasurePreserving T μ_env μ_env ∧
      (∀ xE, envAction B (T xE) = envAction B xE) ∧
      Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 ∧
      ∀ xE, B k n (T xE) = Complex.exp (Complex.I * (θ : ℂ)) * B k n xE)
    (C_env : ℝ) :
    let A : Fin M → ι → Ω_C → ℂ := fun k n xC =>
      ((Real.sqrt ((β / 2) * (lam k) ^ 2 * matsubaraWeight (ω k) (γ k n) (ν n)) : ℝ) : ℂ) * M_C k n xC
    (∀ xC,
      Integrable (fun xE => Real.exp (-(envAction B xE)) * crossAction A B xC xE) μ_env ∧
      ∫ xE, Real.exp (-(envAction B xE)) * crossAction A B xC xE ∂μ_env =
        ∑ k : Fin M, ∑' n : ι,
          (star (A k n xC) * ∫ xE, (Real.exp (-(envAction B xE)) : ℂ) * B k n xE ∂μ_env).re) →
    (∀ xC,
      Integrable (fun xE => Real.exp (-(envAction B xE)) * Real.exp (-2 * crossAction A B xC xE)) μ_env) →
    Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μ_R →
    Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μ_TS →
    (∀ xC : Ω_C,
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE)) ≤
        Real.exp (2 * C_env * reactingAction A xC)) →
    let ΔF_R := -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B)
    let ΔF_TS := -(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B)
    let ΔΔF := ΔF_TS - ΔF_R
    Integrable (reactingAction A) μ_R ∧
    Integrable (reactingAction A) μ_TS ∧
    (∫ xC, reactingAction A xC ∂μ_R) ≤
      (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) ∧
    (∫ xC, reactingAction A xC ∂μ_TS) ≤
      (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) ∧
    (2 * C_env ≤ 1 →
      |ΔΔF| ≤ (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ))) ∧
    (1 < 2 * C_env →
      ∀ C_Λ : ℝ,
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_R →
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_TS →
        cumulantGenFun β (2 * C_env - 1) μ_R A ≤ C_Λ * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) →
        cumulantGenFun β (2 * C_env - 1) μ_TS A ≤ C_Λ * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) →
        |ΔΔF| ≤ ((1 / 2 : ℝ) * α_max * C_C + C_Λ) * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ))) :=
  Proofs.thm_3_1c_per_mode_scaling μ_R μ_TS μ_env β hβ hN ω α lam hω hα_nn α_max hα_le
    hlam_sq γ hγ ν M_C B hint_MC_R hsum_MC_R hint_MC_TS hsum_MC_TS C_C hCC_nn hfluct_R hfluct_TS
    hZ_env_pos hint_env_B hshift_inv C_env

/-- Theorem 3.1(c) companion (uniform Gaussian/RPA screening upper bound across all
Matsubara modes): given a finite common spectral cap `0 ≼ G_n ≼ λ_max I` uniformly in `n`,
proves the uniform strict sub-unity upper bound `G_n (I + G_n)⁻¹ ≼ (λ_max / (1 + λ_max)) I < I`
across every mode `n` (the cap need not be attained; Gaussian-law identification is separate). -/
theorem thm_3_1c_gaussian_rpa_uniform_sup
    {ι : Type*} {M : ℕ}
    (G : ι → Matrix (Fin M) (Fin M) ℂ) (hG : ∀ n, (G n).PosSemidef)
    (lam_max : ℝ) (hlam_nn : 0 ≤ lam_max)
    (hspec : ∀ n (v : Fin M → ℂ), (star v ⬝ᵥ (G n).mulVec v).re ≤ lam_max * (star v ⬝ᵥ v).re) :
    lam_max / (1 + lam_max) < 1 ∧
    (∀ n : ι, (1 + G n).PosDef) ∧
    ∀ (n : ι) (v : Fin M → ℂ),
      0 ≤ (star v ⬝ᵥ (G n * (1 + G n)⁻¹).mulVec v).re ∧
      (star v ⬝ᵥ (G n * (1 + G n)⁻¹).mulVec v).re ≤
        (lam_max / (1 + lam_max)) * (star v ⬝ᵥ v).re :=
  Proofs.thm_3_1c_gaussian_rpa_uniform_sup G hG lam_max hlam_nn hspec

end OpticalCavityChemistryParadox
