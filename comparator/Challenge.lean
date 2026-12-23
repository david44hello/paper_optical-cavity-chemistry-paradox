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
public import OpticalCavityChemistryParadox.Defs.LoopBath
public import OpticalCavityChemistryParadox.Defs.Loops
public import OpticalCavityChemistryParadox.Defs.System

@[expose] public section

namespace OpticalCavityChemistryParadox

section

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
          (∫ x in Q_R, Real.exp (-β * H_mat x) ∂μ_mat))) = 0) := by
  sorry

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
      ((P + 1 : ℕ) : ℝ)⁻¹ * (∑ s : Fin (P + 1), (f s) ^ 2) - ‖dftCoeff f 0‖ ^ 2) := by
  sorry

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
        0 < c0 * m ^ 2 - (C_mat * α_max / 2) * ((M_seq n : ℝ) / (n : ℝ)) - eps_seq n) := by
  sorry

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
              (cumulantGenFun β (2 * C_env - 1) μ_TS A))) := by
  sorry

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
        (lam_max / (1 + lam_max)) * (star v ⬝ᵥ v).re := by
  sorry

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
          ((1 + 1 / δ) * (N_TS * μ0' ^ 2 / (‖z‖ * m0 * c_chi))) / (N : ℝ))) := by
  sorry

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
        ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2))) := by
  sorry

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
          ((4 / 3 : ℝ) * ω_b * γ k + (28 / 15 : ℝ) * ω_b ^ 3 / γ k)) := by
  sorry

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
        (β * (Ncorr : ℝ))⁻¹ * ((a - J2)⁻¹ + ((Ncorr : ℝ) - 1) * a⁻¹)) := by
  sorry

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
      (nhds (fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 W)) := by
  sorry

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
        (prefactor / 2) * (a ^ 2 / ω0 ^ 2) * Real.log ((ωUV ^ 2 + a ^ 2) / (ω0 ^ 2 + a ^ 2))) := by
  sorry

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
    (∀ ω : ℝ, 0 < ω → matsubaraWeight ω 0 ω = 1 / 2) := by
  sorry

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
          ((M : ℝ) * γ_c / ((N : ℝ) * γ_m)) * (T_cav - T_mol))) := by
  sorry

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
      max 0 ((N : ℝ) * (a ^ 2 - 2 * Real.log 2 / ΩR ^ 2)) ≤ χ_D (ΩR ^ 2 / 2)) := by
  sorry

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
      |m_c - (Ω_R / ω_c) * m_D| ≤ Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt (β * (N : ℝ)))) := by
  sorry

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
        ∑ n : Fin P, matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n‖ ^ 2) := by
  sorry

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
      barrierZRatio μ_C μ_env A B := by
  sorry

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
        |ΔΔF| ≤ ((1 / 2 : ℝ) * α_max * C_C + C_Λ) * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ))) := by
  sorry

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
        (lam_max / (1 + lam_max)) * (star v ⬝ᵥ v).re := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory

/-- The free cavity partition function, baths included, is positive and finite. -/
theorem classical_cavity_partition (S : PFSystem) (hω : ∀ k, 0 < S.ω k)
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical) (β : ℝ) (hβ : 0 < β) :
    gibbsMeasure β (S.classicalHcav bath 0) Set.univ ≠ 0 ∧
      gibbsMeasure β (S.classicalHcav bath 0) Set.univ ≠ ∞ := by
  sorry

/-- **Theorem 3.1(a), Eq. (4), measure form.** The matter marginal of the classical Gibbs measure of
the full Hamiltonian (1) is the bare matter Gibbs measure times the free cavity partition function,
for arbitrary molecular Hamiltonians, interactions, dipoles and couplings. -/
theorem classical_marginal (S : PFSystem) (hω : ∀ k, 0 < S.ω k)
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (hH : Measurable (S.classicalHmat Hmol)) (hdip : ∀ k, Measurable (S.dip k))
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical) (β : ℝ) (hβ : 0 < β) :
    (gibbsMeasure β (S.classicalHPF Hmol bath)).map Prod.fst =
      gibbsMeasure β (S.classicalHcav bath 0) Set.univ • gibbsMeasure β (S.classicalHmat Hmol) := by
  sorry

/-- **Theorem 3.1(a), Eq. (4).** Let the bare matter partition function be finite and positive. Then
the normalized matter marginal is unchanged, and `F_PF = F_mat + F_{cav,free}`: the cavity shift of
the free energy vanishes after subtracting the free cavity contribution. The free-energy difference
between any two measurable events of positive bare weight is unchanged, and so is every barrier
between such events. -/
theorem classical_invariance (S : PFSystem) (hω : ∀ k, 0 < S.ω k)
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (hH : Measurable (S.classicalHmat Hmol)) (hdip : ∀ k, Measurable (S.dip k))
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical) (β : ℝ) (hβ : 0 < β)
    (hZ0 : gibbsMeasure β (S.classicalHmat Hmol) Set.univ ≠ 0)
    (hZ : gibbsMeasure β (S.classicalHmat Hmol) Set.univ ≠ ∞) :
    let ZPF := gibbsMeasure β (S.classicalHPF Hmol bath) Set.univ
    let Zmat := gibbsMeasure β (S.classicalHmat Hmol) Set.univ
    let Zcav := gibbsMeasure β (S.classicalHcav bath 0) Set.univ
    (ZPF⁻¹ • gibbsMeasure β (S.classicalHPF Hmol bath)).map Prod.fst =
        Zmat⁻¹ • gibbsMeasure β (S.classicalHmat Hmol) ∧
      freeEnergy β ZPF - (freeEnergy β Zmat + freeEnergy β Zcav) = 0 ∧
      ∀ A B : Set S.MatterPhase, MeasurableSet A → MeasurableSet B →
        gibbsMeasure β (S.classicalHmat Hmol) A ≠ 0 → gibbsMeasure β (S.classicalHmat Hmol) B ≠ 0 →
        (freeEnergy β (gibbsMeasure β (S.classicalHPF Hmol bath) (Prod.fst ⁻¹' B)) -
            freeEnergy β (gibbsMeasure β (S.classicalHPF Hmol bath) (Prod.fst ⁻¹' A))) -
          (freeEnergy β (gibbsMeasure β (S.classicalHmat Hmol) B) -
            freeEnergy β (gibbsMeasure β (S.classicalHmat Hmol) A)) = 0 := by
  sorry

/-- Classical equipartition of the shifted displacement `q̃_k = q_k + (λ_k/ω_k) M_k(x)` in the full
Pauli--Fierz equilibrium: `⟨q̃_k²⟩ = 1/(β ω_k²)`, for every matter system with a finite and positive
bare partition function (Proposition 3.4(ii)). -/
theorem classical_equipartition (S : PFSystem) (hω : ∀ k, 0 < S.ω k)
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (hH : Measurable (S.classicalHmat Hmol)) (hdip : ∀ k, Measurable (S.dip k))
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical) (β : ℝ) (hβ : 0 < β)
    (hZ0 : gibbsMeasure β (S.classicalHmat Hmol) Set.univ ≠ 0)
    (hZ : gibbsMeasure β (S.classicalHmat Hmol) Set.univ ≠ ∞) (k : Fin S.M) :
    let G := gibbsMeasure β (S.classicalHPF Hmol bath)
    Integrable (fun z => (z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1) ^ 2) ((G Set.univ)⁻¹ • G) ∧
      ∫ z, (z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1) ^ 2 ∂((G Set.univ)⁻¹ • G) =
        1 / (β * S.ω k ^ 2) := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- Completing the square in the cavity beads. There is one real matrix per mode that turns the
dipole path into a shift of the cavity path, and what remains is the effective action of Eq. (6). The
centroid of the shift is `(λ_k/ω_k) M_k^{(0)}`. -/
theorem cavityExponent_complete_square (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) :
    ∃ A : Fin S.M → Matrix (Fin P) (Fin P) ℝ,
      (∀ D q : Fin P → Fin S.M → ℝ, S.cavityExponent β hbar P D q =
        S.cavityExponent β hbar P 0 (fun s k => q s k + ∑ t, A k s t * D t k) +
          β / 2 * ∑ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P),
            S.beadWeight β hbar P k n * ‖dftCoeff (fun s => D s k) n‖ ^ 2) ∧
      ∀ k t, ∑ s, A k s t = S.lam k / S.ω k := by
  sorry

/-- The free cavity bead partition function is positive and finite. -/
theorem ZcavFree_ne_zero_ne_top (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    S.ZcavFree β hbar P ≠ 0 ∧ S.ZcavFree β hbar P ≠ ∞ := by
  sorry

/-- **Theorem 3.1(b), Eqs. (5)--(6), for `P` beads.** Integrating out all cavity modes of the full
ring polymer leaves the bare matter path measure weighted by `e^{-ΔS_eff/ħ}`, times
`Z_{cav,free}`. The identity holds between measures on matter paths, so it contains (5) and its
restriction to every event. -/
theorem bead_matsubara_identity (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    (S.pfMeasure β hbar P).map Prod.fst =
      S.ZcavFree β hbar P • (S.matterMeasure β hbar P).withDensity
        fun x => ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar)) := by
  sorry

/-- The free bath bead partition function is positive and finite. -/
theorem ZbathFree_ne_zero_ne_top {M : ℕ} (bath : Fin M → CavityBathMode)
    (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    PFSystem.ZbathFree β hbar P bath ≠ 0 ∧ PFSystem.ZbathFree β hbar P bath ≠ ∞ := by
  sorry

/-- Integrating out explicit Caldeira--Leggett baths, one per cavity mode, from the ring polymer of
the full Hamiltonian (1). The result is the ring polymer of matter and cavity with the damping kernel
`γ̂(ν) = ∑_α c_α² ν/(m_α ω_α² (ω_α² + ν²))`, times a constant that depends only on the baths, `β`,
`ħ` and `P`. -/
theorem bead_bath_identity (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν) :
    (S.pfBathMeasure β hbar P bath).map Prod.fst =
      PFSystem.ZbathFree β hbar P bath • S.pfMeasure β hbar P := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- `ΔS_eff ≥ 0`, and every weight with `n ≠ 0` lies strictly between 0 and 1, while `w_k(0) = 0`. -/
theorem bead_effectiveAction_nonneg (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) :
    (∀ x, 0 ≤ S.effectiveAction β hbar P x) ∧
      (∀ k, S.beadWeight β hbar P k 0 = 0) ∧
      ∀ k (n : Fin P), n ≠ 0 → 0 < S.beadWeight β hbar P k n ∧ S.beadWeight β hbar P k n < 1 := by
  sorry

/-- The bare fluctuation hypothesis follows from a bound on equal-time dipole fluctuations. If the
dipole has a finite second moment, then
`∑_{n≠0} w_k ⟨|M_k^{(n)}|²⟩ ≤ ⟨M_k²⟩ - ⟨(M_k^{(0)})²⟩ ≤ ⟨M_k²⟩` at any bead `s`. The invariance of
the bare path law under cyclic relabeling of the beads is proved, not assumed. -/
theorem bead_parseval_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M) (s : Fin P)
    (hint : Integrable (fun x => S.dip k (x s) ^ 2) (S.matterLaw β hbar P)) :
    (∀ n, Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P)) ∧
      ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
          ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ≤
        (∫ x, S.dip k (x s) ^ 2 ∂S.matterLaw β hbar P) -
          ∫ x, ((P : ℝ)⁻¹ * ∑ t, S.dip k (x t)) ^ 2 ∂S.matterLaw β hbar P ∧
      (∫ x, S.dip k (x s) ^ 2 ∂S.matterLaw β hbar P) -
          ∫ x, ((P : ℝ)⁻¹ * ∑ t, S.dip k (x t)) ^ 2 ∂S.matterLaw β hbar P ≤
        ∫ x, S.dip k (x s) ^ 2 ∂S.matterLaw β hbar P := by
  sorry

/-- **Theorem 3.1(b), Eq. (7), for `P` beads.** Let `Z_mat` be finite and positive, let
`λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, and let the weighted sum of the bare dipole fluctuations over
`n ≠ 0` be at most `C_mat N` for every mode. Then the free-energy shift obeys
`0 ≤ ΔF_PF ≤ ½ C_mat ∑_k α_k ≤ ½ C_mat α_max M`. -/
theorem bead_free_energy_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P))
    (hfluct : ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
      ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ≤ C_mat * S.N) :
    S.ZPF β hbar P ≠ 0 ∧ S.ZPF β hbar P ≠ ∞ ∧
      0 ≤ S.ΔFPF β hbar P ∧
      S.ΔFPF β hbar P ≤ 1 / 2 * ∑ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P),
        S.beadWeight β hbar P k n * ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ∧
      1 / 2 * ∑ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P),
          S.beadWeight β hbar P k n * ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ≤
        C_mat / 2 * ∑ k, α k ∧
      C_mat / 2 * ∑ k, α k ≤ C_mat * α_max / 2 * S.M := by
  sorry

/-- **Theorem 3.1(b).** For integrable dipoles, the shifted cavity displacement has mean zero in the
full equilibrium, at every bead and for every mode: `⟨q_k + (λ_k/ω_k) M_k⟩_PF = 0`. -/
theorem bead_shifted_displacement_mean (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M)
    (hint : ∀ s, Integrable (fun x => S.dip k (x s)) (S.matterLaw β hbar P)) (s : Fin P) :
    Integrable (fun z => z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s)) (S.pfLaw β hbar P) ∧
      ∫ z, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s)) ∂S.pfLaw β hbar P = 0 := by
  sorry

/-- **Theorem 3.1(b).** Conditioned on any measurable event of matter paths with positive bare weight,
in particular on such a window of centroid polarizations, the cavity raises the free energy:
`F_PF(E) ≥ F_mat(E) + F_{cav,free}`. The first inequality holds for every measurable event. So the
unnormalized measure `E ↦ Z_PF(E) / Z_{cav,free}` is at most the bare measure `E ↦ Z_mat(E)`. If the
centroid polarization has densities for these two measures with respect to one common reference
measure, the first density is at most the second at almost every value `m` for that measure. That
such densities exist is neither assumed nor proved here. The two normalized laws need not be
ordered, because the division by the total weight can raise the probability of an event. -/
theorem bead_conditioned_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ : S.Zmat β hbar P ≠ ∞) (E : Set (Fin P → S.Conf)) (hE : MeasurableSet E) :
    S.ZPFOn β hbar P E ≤ S.ZcavFree β hbar P * S.ZmatOn β hbar P E ∧
      (S.ZmatOn β hbar P E ≠ 0 → S.ZPFOn β hbar P E ≠ 0 ∧
        freeEnergy β (S.ZmatOn β hbar P E) + freeEnergy β (S.ZcavFree β hbar P) ≤
          freeEnergy β (S.ZPFOn β hbar P E)) := by
  sorry

/-- **Theorem 3.1(b), first inequality of Eq. (8), for `P` beads.** The unconditioned free energy
`F_PF` is compared with the free energy of an event `E` of positive bare weight, for example a
window of the centroid polarization. The hypotheses are those of `bead_free_energy_bound`:
`λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, and the bound `C_mat N` on the weighted bare dipole
fluctuations of every mode. No fluctuation bound for the conditioned ensemble is used. -/
theorem bead_condensation_inequality (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P))
    (hfluct : ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
      ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ≤ C_mat * S.N)
    (E : Set (Fin P → S.Conf)) (hE : MeasurableSet E) (hE0 : S.ZmatOn β hbar P E ≠ 0) :
    (freeEnergy β (S.ZmatOn β hbar P E) - freeEnergy β (S.Zmat β hbar P)) / S.N -
        C_mat * (∑ k, α k) / (2 * S.N) ≤
      (freeEnergy β (S.ZmatOn β hbar P E) - freeEnergy β (S.Zmat β hbar P)) / S.N -
        S.ΔFPF β hbar P / S.N ∧
    (freeEnergy β (S.ZmatOn β hbar P E) - freeEnergy β (S.Zmat β hbar P)) / S.N -
        S.ΔFPF β hbar P / S.N ≤
      (freeEnergy β (S.ZPFOn β hbar P E) - freeEnergy β (S.ZPF β hbar P)) / S.N := by
  sorry

/-- **Theorem 3.1(b), Eq. (8): condensation no-go for `M = o(N)`, `P` beads.** Three hypotheses are
fields of `F`, with the same constants along the whole sequence: `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`, the bound `C_mat N` on the weighted bare dipole fluctuations of every mode, and
the bare basin over `𝓜` with an error `ε_n → 0`. Let `c₀ > 0` and `|m| ≥ m₀ > 0` for all `m ∈ 𝓜`.
Then for large `N` and every `m ∈ 𝓜` whose centroid window has positive bare weight,
`[F_PF(m) - F_PF]/N ≥ c₀ m² - ½ C_mat α_max M/N - ε_n > 0`. This is uniform over `𝓜`, so it covers
moving minima, and the temperature may change along the sequence. For a fixed `m ≠ 0` take
`𝓜 = {m}`. -/
theorem bead_condensation_nogo {C_mat α_max c0 m0 : ℝ} {𝓜 : Set ℝ}
    (F : BeadCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm0 : 0 < m0)
    (h𝓜 : ∀ m ∈ 𝓜, m0 ≤ |m|)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds 0)) :
    ∀ᶠ n in atTop, ∀ m ∈ 𝓜, (F.S n).ZmatOn (F.β n) (F.hbar n) (F.P n)
      ((F.S n).polWindow (F.P n) (F.K n) m (F.δ n)) ≠ 0 →
        c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n := by
  sorry

/-- **Theorem 3.1(b): fixed mode density, `P` beads.** Three hypotheses are fields of `F`, with the
same constants along the whole sequence: `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, the bound `C_mat N`
on the weighted bare dipole fluctuations of every mode, and the bare basin over `𝓜` with an error
`ε_n → 0`. Let `c₀ > 0`, `M/N → η > 0` and `(∑_k α_k)/M → ᾱ`, and let `m ∈ 𝓜` with
`|m| > √(C_mat ᾱ η / (2 c₀))`. For large `N`, if the centroid window at `m` has positive bare
weight, `[F_PF(m) - F_PF]/N ≥ c₀ m² - C_mat ∑_k α_k/(2N) - ε_n > 0`. By the hypotheses this lower
bound tends to `c₀ m² - ½ C_mat ᾱ η > 0`. -/
theorem bead_condensation_fixed_density {C_mat α_max c0 η αbar m : ℝ} {𝓜 : Set ℝ}
    (F : BeadCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm𝓜 : m ∈ 𝓜) (hη : 0 < η)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds η))
    (hα : Tendsto (fun n => (∑ k, F.α n k) / ((F.S n).M : ℝ)) atTop (nhds αbar))
    (hm : Real.sqrt (C_mat * αbar * η / (2 * c0)) < |m|) :
    ∀ᶠ n in atTop, (F.S n).ZmatOn (F.β n) (F.hbar n) (F.P n)
      ((F.S n).polWindow (F.P n) (F.K n) m (F.δ n)) ≠ 0 →
        c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- `e^{-ℬ} e^{-2 Re ∑ A* B}` is bounded by `e^{𝒜}`, so the dressed environment average exists for
every reacting-unit path, and the normalization is positive. -/
theorem dressed_integrable (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    0 < ∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P ∧
      ∀ x, Integrable (fun x' => Real.exp (-S.quadAction β hbar P Cᶜ x') *
        Real.exp (-2 * S.crossTerm β hbar P C x x')) (S.matterLaw β hbar P) := by
  sorry

/-- **Theorem 3.1(c), Eq. (11).** Under cavity-only coupling the ratio of the partition function of
the full system to that with the reacting unit decoupled, both restricted to a window of positive
bare weight for the centroid of a reaction coordinate of the reacting unit, is
`⟨e^{-𝒜} E_{P̃_env}[e^{-2 Re ∑ A* B}]⟩_{mat|Q}`. -/
theorem bead_partition_ratio (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (I : Set ℝ) (hI : MeasurableSet I)
    (hI0 : S.ZmatOn β hbar P (S.centroidEvent P Q I) ≠ 0) :
    (S.ZPFOn β hbar P (S.centroidEvent P Q I)).toReal /
        ((S.decouple C).ZPFOn β hbar P (S.centroidEvent P Q I)).toReal =
      S.condAvg β hbar P Q I fun x => Real.exp (-S.quadAction β hbar P C x) *
        S.dressedEnv β hbar P C fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x') := by
  sorry

/-- Under cavity-only coupling, and for a window of positive bare weight for the centroid of a
reaction coordinate of the reacting unit, the reference with the reacting unit decoupled differs
from bare matter by a constant that does not depend on the reaction coordinate:
`F_PF^{(∖C)}(Q) = F_mat(Q) + ΔF_env^PF + F_{cav,free}`. -/
theorem bead_decoupled_reference (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (I : Set ℝ) (hI : MeasurableSet I)
    (hI0 : S.ZmatOn β hbar P (S.centroidEvent P Q I) ≠ 0) :
    freeEnergy β ((S.decouple C).ZPFOn β hbar P (S.centroidEvent P Q I)) =
      S.FmatAt β hbar P Q I + (S.decouple C).ΔFPF β hbar P + freeEnergy β (S.ZcavFree β hbar P) := by
  sorry

/-- Imaginary-time translation invariance of the dressed environment gives `E_{P̃_env}[B_k^{(n)}] = 0`
for every `n ≠ 0`, also in polar and non-centrosymmetric liquids, and hence by Jensen
`E_{P̃_env}[e^{-2 Re ∑ A* B}] ≥ 1`. -/
theorem bead_environment_mean (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    (∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => (Real.exp (-S.quadAction β hbar P Cᶜ x) : ℂ) *
        S.scaledMode β hbar P Cᶜ k n x) (S.matterLaw β hbar P) ∧
      ∫ x, (Real.exp (-S.quadAction β hbar P Cᶜ x) : ℂ) * S.scaledMode β hbar P Cᶜ k n x
        ∂S.matterLaw β hbar P = 0) ∧
    ∀ x, 1 ≤ S.dressedEnv β hbar P C fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x') := by
  sorry

/-- **Theorem 3.1(c), Eq. (9), for `P` beads.** Two-sided barrier-shift bound for `2 C_env ≤ 1`.
Assumed are cavity-only coupling, a reaction coordinate that depends on the reacting unit only, two
centroid windows of positive bare weight, a sub-Gaussian environment with constant `C_env`, and a
finite average of the action `𝒜` in both windows. -/
theorem bead_barrier_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ) (hIR : MeasurableSet IR)
    (hITS : MeasurableSet ITS) (hIR0 : S.ZmatOn β hbar P (S.centroidEvent P Q IR) ≠ 0)
    (hITS0 : S.ZmatOn β hbar P (S.centroidEvent P Q ITS) ≠ 0)
    (hAR : Integrable (S.quadAction β hbar P C)
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q IR)))
    (hATS : Integrable (S.quadAction β hbar P C)
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q ITS)))
    {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv) (hCenv : 2 * Cenv ≤ 1) :
    -(1 / β) * S.condAvg β hbar P Q IR (S.quadAction β hbar P C) ≤
        S.barrierShift β hbar P Q IR ITS ∧
      S.barrierShift β hbar P Q IR ITS ≤
        1 / β * S.condAvg β hbar P Q ITS (S.quadAction β hbar P C) := by
  sorry

/-- **Theorem 3.1(c), Eq. (10), for `P` beads.** Two-sided barrier-shift bound for `2 C_env > 1`,
with the cumulant generating function `Λ_Q(2 C_env - 1)`. Assumed are cavity-only coupling, a
reaction coordinate that depends on the reacting unit only, two centroid windows of positive bare
weight, a sub-Gaussian environment with constant `C_env`, and that `e^{(2 C_env - 1) 𝒜}` is
integrable in both windows. -/
theorem bead_barrier_bound_general (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ) (hIR : MeasurableSet IR)
    (hITS : MeasurableSet ITS) (hIR0 : S.ZmatOn β hbar P (S.centroidEvent P Q IR) ≠ 0)
    (hITS0 : S.ZmatOn β hbar P (S.centroidEvent P Q ITS) ≠ 0)
    {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv) (hCenv : 1 < 2 * Cenv)
    (hER : Integrable (fun x => Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x))
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q IR)))
    (hETS : Integrable (fun x => Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x))
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q ITS))) :
    0 ≤ S.condCumulant β hbar P C Q IR (2 * Cenv - 1) ∧
      0 ≤ S.condCumulant β hbar P C Q ITS (2 * Cenv - 1) ∧
      -(1 / β) * S.condAvg β hbar P Q IR (S.quadAction β hbar P C) -
          S.condCumulant β hbar P C Q ITS (2 * Cenv - 1) ≤ S.barrierShift β hbar P Q IR ITS ∧
      S.barrierShift β hbar P Q IR ITS ≤
        1 / β * S.condAvg β hbar P Q ITS (S.quadAction β hbar P C) +
          S.condCumulant β hbar P C Q IR (2 * Cenv - 1) := by
  sorry

/-- **Theorem 3.1(c).** `β⁻¹ ⟨𝒜⟩_{mat|Q} ≤ ½ α_max C_C M N_TS / N` for `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`, from the reacting-unit fluctuation bound
`∑_{n≠0} w_k ⟨|M_{k,C}^{(n)}|²⟩_{mat|Q} ≤ C_C N_TS`, where `N_TS = |C|`. -/
theorem bead_action_average_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) {α : Fin S.M → ℝ} {α_max : ℝ}
    (hscal : S.HasScaling α α_max) (Q : S.Conf → ℝ) (I : Set ℝ) {C_C : ℝ}
    (hint : ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2)
        (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)))
    (hfluct : ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
      S.condAvg β hbar P Q I (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2) ≤
        C_C * C.card) :
    Integrable (S.quadAction β hbar P C)
        (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) ∧
      1 / β * S.condAvg β hbar P Q I (S.quadAction β hbar P C) ≤
        1 / 2 * α_max * C_C * (S.M * C.card / S.N) := by
  sorry

/-- **Theorem 3.1(c), conclusion.** Assume `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, cavity-only
coupling, a reaction coordinate that depends on the reacting unit only, two centroid windows of
positive bare weight, a sub-Gaussian environment with constant `C_env`, and the bound `C_C N_TS`, for
every mode, on the weighted dipole fluctuations of the reacting unit conditioned on each window. If `2 C_env ≤ 1`,
then `|ΔΔF‡| ≤ ½ α_max C_C M N_TS / N`. If `2 C_env > 1`, assume also in both windows that
`e^{(2 C_env - 1) 𝒜}` is integrable and `Λ_Q(2 C_env - 1) ≤ C_Λ M N_TS / N`. Then
`|ΔΔF‡| ≤ (½ α_max C_C + C_Λ) M N_TS / N`. The theorem is about one system. For a family of systems
the bound has the order `M N_TS / N` if `α_max`, `C_C` and `C_Λ` are the same for all of them. -/
theorem bead_barrier_scaling (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max)
    (Q : S.Conf → ℝ) (hQm : Measurable Q) (hQ : DependsOn Q (C : Set (Fin S.N)))
    (IR ITS : Set ℝ) (hIR : MeasurableSet IR) (hITS : MeasurableSet ITS)
    (hIR0 : S.ZmatOn β hbar P (S.centroidEvent P Q IR) ≠ 0)
    (hITS0 : S.ZmatOn β hbar P (S.centroidEvent P Q ITS) ≠ 0) {C_C : ℝ}
    (hint : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2)
        (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)))
    (hfluct : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P),
      S.beadWeight β hbar P k n * S.condAvg β hbar P Q I
        (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2) ≤ C_C * C.card)
    {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv) :
    (2 * Cenv ≤ 1 → |S.barrierShift β hbar P Q IR ITS| ≤
      1 / 2 * α_max * C_C * (S.M * C.card / S.N)) ∧
    ∀ CΛ : ℝ, 1 < 2 * Cenv →
      (∀ I ∈ ({IR, ITS} : Set (Set ℝ)),
        Integrable (fun x => Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x))
          (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) ∧
        S.condCumulant β hbar P C Q I (2 * Cenv - 1) ≤ CΛ * (S.M * C.card / S.N)) →
      |S.barrierShift β hbar P Q IR ITS| ≤
        (1 / 2 * α_max * C_C + CΛ) * (S.M * C.card / S.N) := by
  sorry

end

section

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

/-- Anderson's inequality for the Gaussian weight: a shift does not raise `E[e^{-|B|²}]` for a
symmetric log-concave law. Here `|·|²` is any continuous nonnegative quadratic form. -/
theorem anderson_gaussian_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E)
    [IsProbabilityMeasure ρ] (hρ : IsSymmLogConcave ρ) (q : QuadraticMap ℝ E ℝ)
    (hq : ∀ v, 0 ≤ q v) (a : E) :
    ∫ v, Real.exp (-q (a + v)) ∂ρ ≤ ∫ v, Real.exp (-q v) ∂ρ := by
  sorry

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- **Theorem 3.1(c), log-concave environments.** If the Matsubara variables `{B_k^{(n)}}_{n ≠ 0}` of
the environment have a jointly symmetric log-concave law, the sub-Gaussian bound holds with
`2 C_env = 1`. -/
theorem subGaussian_of_logConcave (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hlc : IsSymmLogConcave ((S.matterLaw β hbar P).map (S.envModes β hbar P C))) :
    S.SubGaussianEnv β hbar P C (1 / 2) := by
  sorry

end

section

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- **Theorem 3.1(c), Gaussian/RPA environments, exact screening formula.** For an environment with
jointly Gaussian dipole paths, correlated in any way between modes and with any mean, the covariance
matrices satisfy `G_n ≽ 0`, and
`E_{P̃_env}[e^{-2 Re ∑ A* B}] = exp(∑_{n≠0} A_n† G_n (1 + G_n)⁻¹ A_n)`. -/
theorem gaussian_screening (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hG : ProbabilityTheory.IsGaussian ((S.matterLaw β hbar P).map (S.envDipPath P C))) :
    (∀ n, (S.envCov β hbar P C n).PosSemidef) ∧
    ∀ x, S.dressedEnv β hbar P C (fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x')) =
      Real.exp (∑ n ∈ Finset.univ.erase (0 : Fin P),
        (star (fun k => S.scaledMode β hbar P C k n x) ⬝ᵥ
          (S.envCov β hbar P C n * (1 + S.envCov β hbar P C n)⁻¹).mulVec
            fun k => S.scaledMode β hbar P C k n x).re) := by
  sorry

/-- **Theorem 3.1(c), Gaussian/RPA environments.** With `g` an upper bound for all eigenvalues of all
`G_n`, `n ≠ 0`, the sub-Gaussian bound holds with `2 C_env = g/(1+g) < 1`. Such a `g` always
exists, and taking the largest eigenvalue gives the printed supremum. -/
theorem subGaussian_of_gaussian (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hG : ProbabilityTheory.IsGaussian ((S.matterLaw β hbar P).map (S.envDipPath P C))) :
    (∀ g : ℝ, 0 ≤ g →
      (∀ n : Fin P, n ≠ 0 → ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) -
        S.envCov β hbar P C n).PosSemidef) →
      g / (1 + g) < 1 ∧ S.SubGaussianEnv β hbar P C (g / (1 + g) / 2)) ∧
    ∃ g : ℝ, 0 ≤ g ∧ ∀ n : Fin P, n ≠ 0 → ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) -
        S.envCov β hbar P C n).PosSemidef := by
  sorry

end

section

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- **Theorem 3.1(c), exponential-moment hypothesis for quartic wells.** Let the reacting unit `C`
have a potential that confines at least like a quartic, `V_C(x) ≥ a |x_C|⁴ - b`, as a sum of double
wells `E_b (q² - 1)²` with any interaction bounded below does, and dipoles that grow at most
linearly. Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`. Then for fixed mode number `M`, fixed size of
the reacting unit and any fixed exponent `a₀ > 0`, the exponential moment is finite for large `N`
and `Λ_Q(a₀) ≤ K/N`. The number `P` of beads, `β`, `ħ` and `α_max` are fixed. The reacting unit
enters `K` only through `a`, `b`, `c₁`, `c₀`, its number `D` of coordinates and a lower bound `z₀`
for its weight on the centroid window. The matter potential must split as `V = V_C + V_env`, where
`V_C` and the reaction coordinate depend on `x_C` only and `V_env` depends on the other coordinates
only. Apart from this the environment is arbitrary, and `K` does not depend on it or on `N`. -/
theorem quartic_cumulant_bound (hβ : 0 < β) (hħ : 0 < hbar) (M D : ℕ) {a b c1 c0 α_max z0 a0 : ℝ}
    (ha : 0 < a) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0) (hz0 : 0 < z0) (ha0 : 0 < a0) :
    ∃ (K : ℝ) (N0 : ℕ), ∀ (S : PFSystem) (C : Finset (Fin S.N)), S.IsPhysical → S.M = M →
      ∑ i ∈ C, S.d i = D → N0 ≤ S.N → ∀ α : Fin S.M → ℝ, S.HasScaling α α_max →
      S.Zmat β hbar P ≠ 0 → S.Zmat β hbar P ≠ ∞ → (∀ k, Measurable (S.dipOn C k)) →
      ∀ VC VE Q : S.Conf → ℝ, Measurable VC → Measurable VE → Measurable Q →
      DependsOn VC (C : Set (Fin S.N)) → DependsOn VE ((C : Set (Fin S.N))ᶜ) →
      DependsOn Q (C : Set (Fin S.N)) → (∀ x, S.V x = VC x + VE x) →
      (∀ x : S.Conf, a * (∑ i ∈ C, ∑ j, x i j ^ 2) ^ 2 - b ≤ VC x) →
      (∀ k (x : S.Conf), |S.dipOn C k x| ≤ c1 * Real.sqrt (∑ i ∈ C, ∑ j, x i j ^ 2) + c0) →
      ∀ I : Set ℝ, MeasurableSet I → ENNReal.ofReal z0 ≤ S.unitWeight β hbar P C VC Q I →
      Integrable (fun x => Real.exp (a0 * S.quadAction β hbar P C x))
          (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) ∧
        S.condCumulant β hbar P C Q I a0 ≤ K / S.N := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

variable {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- The free cavity loop measure exists. It is built as a random Fourier series in the real orthonormal
basis `cos (ν_n t) + sin (ν_n t)`, `n ∈ ℤ`, whose real coefficients are independent Gaussians with the
stated variances. -/
theorem cavityLoops_nonempty (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    Nonempty (S.CavityLoops β hbar) := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- Parseval on the imaginary-time circle for a continuous dipole path. -/
theorem loop_parseval (f : AddCircle (β * hbar) → ℝ) (hf : Continuous f) :
    HasSum (fun n : ℤ => ‖matsubaraCoeff f n‖ ^ 2) (∫ t, f t ^ 2 ∂AddCircle.haarAddCircle) := by
  sorry

/-- **Theorem 3.1(b), Eqs. (5)--(6), continuous imaginary time.** For every matter loop, averaging
the light--matter weight over the free cavity loops gives `exp(-ΔS_eff / ħ)`. -/
theorem loop_matsubara_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    (w : X.Ω) :
    Integrable (fun v => Real.exp (-couplingExponent X Q (w, v))) Q.law ∧
      ∫ v, Real.exp (-couplingExponent X Q (w, v)) ∂Q.law =
        Real.exp (-(loopEffectiveAction X w) / hbar) := by
  sorry

/-- **Theorem 3.1(b), Eq. (5), continuous imaginary time.** `Z_PF/(Z_mat Z_{cav,free})`, restricted to
any event of matter paths, is the bare matter average of `e^{-ΔS_eff/ħ}` over that event. -/
theorem loop_partition_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) :
    (∀ w, 0 ≤ loopEffectiveAction X w) ∧
      loopZRatio X Q = ∫ w, Real.exp (-(loopEffectiveAction X w) / hbar) ∂X.law ∧
      ∀ E, MeasurableSet E →
        loopZRatioOn X Q E = ∫ w in E, Real.exp (-(loopEffectiveAction X w) / hbar) ∂X.law := by
  sorry

section

variable {bath : Fin S.M → CavityBathMode}

/-- The free loop measure of the bath oscillators exists. -/
theorem bathLoops_nonempty (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    Nonempty (S.BathLoops β hbar bath) := by
  sorry

/-- **Theorem 3.1(b), baths, continuous imaginary time.** Integrating explicit Caldeira--Leggett
baths out of the undamped cavity loops leaves the free loops of the damped cavity, with
`γ̂_k = bathKernel (bath k)`. -/
theorem loop_bath_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hbath : ∀ k, (bath k).IsPhysical) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    let W := fun z : Q₀.Ω × Y.Ω => Real.exp (-bathCouplingExponent Q₀ Y z)
    let Z := ∫ z, W z ∂(Q₀.law.prod Y.law)
    Integrable W (Q₀.law.prod Y.law) ∧ 0 < Z ∧
      ∃ (Q : S.CavityLoops β hbar) (r : Q₀.Ω → Q.Ω), Measurable r ∧
        (∀ (k : Fin S.M) w t, Q.path k (r w) t = Q₀.path k w t) ∧
        Q.law = (ENNReal.ofReal Z)⁻¹ • ((Q₀.law.prod Y.law).withDensity fun z =>
          ENNReal.ofReal (W z)).map fun z => r z.1 := by
  sorry

/-- **Theorem 3.1(b), Eqs. (5)--(6), continuous imaginary time with explicit baths.** Let
`γ̂_k = bathKernel (bath k)` be the damping kernels of the given baths. Averaging the light--matter
and the cavity--bath weight over the undamped cavity loops and the bath loops gives `e^{-ΔS_eff/ħ}`,
up to a factor `Z` that depends neither on the matter nor on the couplings `λ_k`. -/
theorem loop_bath_partition_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hbath : ∀ k, (bath k).IsPhysical) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) :
    ∃ Z : ℝ, 0 < Z ∧ Z = ∫ z, Real.exp (-bathCouplingExponent Q₀ Y z) ∂(Q₀.law.prod Y.law) ∧
      ∀ E, MeasurableSet E →
        ∫ z in E ×ˢ Set.univ, Real.exp (-(undampedCouplingExponent X Q₀ (z.1, z.2.1) +
            bathCouplingExponent Q₀ Y z.2)) ∂(X.law.prod (Q₀.law.prod Y.law)) =
          Z * ∫ w in E, Real.exp (-(loopEffectiveAction X w) / hbar) ∂X.law := by
  sorry

end

/-- The fluctuation hypothesis from equal-time fluctuations with a finite second moment, continuous
imaginary time. -/
theorem loop_parseval_bound (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (k : Fin S.M)
    (t : AddCircle (β * hbar)) (hint : Integrable (fun w => X.dipPath k w t ^ 2) X.law) :
    (∀ n, Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law) ∧
      Summable (fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
        ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law) ∧
      ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤
        (∫ w, X.dipPath k w t ^ 2 ∂X.law) -
          ∫ w, (∫ t', X.dipPath k w t' ∂AddCircle.haarAddCircle) ^ 2 ∂X.law := by
  sorry

/-- **Theorem 3.1(b), Eq. (7), continuous imaginary time.** Let `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`, and let the weighted Matsubara sum of the bare dipole fluctuations be at most
`C_mat N` for every mode. Then the free-energy shift obeys
`0 ≤ ΔF_PF ≤ ½ C_mat ∑_k α_k ≤ ½ C_mat α_max M`. The middle steps are part of the statement. -/
theorem loop_free_energy_bound (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : ℤ), n ≠ 0 → Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law)
    (hsum : ∀ k, Summable (fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law))
    (hfluct : ∀ k, ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤ C_mat * S.N) :
    0 < loopZRatio X Q ∧ 0 ≤ loopΔF X Q ∧
      loopΔF X Q ≤ 1 / 2 * ∑ k, S.lam k ^ 2 * ∑' n : {n : ℤ // n ≠ 0},
        S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ∧
      1 / 2 * ∑ k, S.lam k ^ 2 * ∑' n : {n : ℤ // n ≠ 0},
        S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤ C_mat / 2 * ∑ k, α k ∧
      C_mat / 2 * ∑ k, α k ≤ C_mat * α_max / 2 * S.M := by
  sorry

/-- **Theorem 3.1(b), continuous imaginary time.** For integrable dipoles, the shifted displacement
has mean zero in the full equilibrium. It is stated for every smeared displacement
`∫ q̃_k(τ) f(τ) dτ` with continuous `f`. That the mean is then zero at almost every imaginary time
is a remark and not part of the statement. -/
theorem loop_shifted_displacement_mean (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    (k : Fin S.M) (hint : ∀ t, Integrable (fun w => X.dipPath k w t) X.law)
    (f : C(AddCircle (β * hbar), ℝ)) :
    Integrable (fun z => (∫ t, (Q.path k z.2 t + S.lam k / S.ω k * X.dipPath k z.1 t) * f t
        ∂AddCircle.haarAddCircle) * Real.exp (-couplingExponent X Q z)) (X.law.prod Q.law) ∧
      ∫ z, (∫ t, (Q.path k z.2 t + S.lam k / S.ω k * X.dipPath k z.1 t) * f t
        ∂AddCircle.haarAddCircle) * Real.exp (-couplingExponent X Q z) ∂(X.law.prod Q.law) = 0 := by
  sorry

/-- **Theorem 3.1(b), conditioned bound and first inequality of Eq. (8), continuous imaginary
time.** In the last inequality the bound `½ C_mat ∑_k α_k` of Eq. (7) stands in place of `ΔF_PF`.
The hypotheses are those of `loop_free_energy_bound`: `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`,
and the bound `C_mat N` on the weighted bare dipole fluctuations of every mode. For an event `E` of
matter paths with positive probability, `-β⁻¹ ln P_mat(E) = F_mat(E) - F_mat`, and
`-β⁻¹ ln (loopZRatioOn E / loopZRatio) = F_PF(E) - F_PF`. -/
theorem loop_condensation_inequality (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : ℤ), n ≠ 0 → Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law)
    (hsum : ∀ k, Summable (fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law))
    (hfluct : ∀ k, ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤ C_mat * S.N)
    (E : Set X.Ω) (hE : MeasurableSet E) (hE0 : X.law E ≠ 0) :
    0 < loopZRatioOn X Q E ∧
      -(1 / β) * Real.log (X.law.real E) ≤ -(1 / β) * Real.log (loopZRatioOn X Q E) ∧
      (-(1 / β) * Real.log (X.law.real E)) / S.N - C_mat * (∑ k, α k) / (2 * S.N) ≤
        (-(1 / β) * Real.log (loopZRatioOn X Q E / loopZRatio X Q)) / S.N := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

/-- **Theorem 3.1(b), Eq. (8): condensation no-go for `M = o(N)`, continuous imaginary time.** Three
hypotheses are fields of `F`, with the same constants along the whole sequence: `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`, the bound `C_mat N` on the weighted bare dipole fluctuations of every mode, and
the bare basin over `𝓜` with an error `ε_n → 0`. Let `c₀ > 0` and `|m| ≥ m₀ > 0` for all `m ∈ 𝓜`.
Then for large `N` and every centroid window at `m ∈ 𝓜` of positive probability,
`[F_PF(m) - F_PF]/N ≥ c₀ m² - ½ C_mat α_max M/N - ε_n > 0`. -/
theorem loop_condensation_nogo {C_mat α_max c0 m0 : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm0 : 0 < m0)
    (h𝓜 : ∀ m ∈ 𝓜, m0 ≤ |m|)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds 0)) :
    ∀ᶠ n in atTop, ∀ m ∈ 𝓜,
      (F.X n).law {w | ∀ k ∈ F.K n, |(F.X n).centroidPolarization k w - m| ≤ F.δ n} ≠ 0 →
        c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n := by
  sorry

/-- **Theorem 3.1(b): fixed mode density, continuous imaginary time.** Three hypotheses are fields
of `F`, with the same constants along the whole sequence: `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, the
bound `C_mat N` on the weighted bare dipole fluctuations of every mode, and the bare basin over `𝓜`
with an error `ε_n → 0`. Let `c₀ > 0`, `M/N → η > 0` and `(∑_k α_k)/M → ᾱ`, and let `m ∈ 𝓜` with
`|m| > √(C_mat ᾱ η / (2 c₀))`. For large `N`, if the centroid window at `m` has positive bare
weight, `[F_PF(m) - F_PF]/N ≥ c₀ m² - C_mat ∑_k α_k/(2N) - ε_n > 0`. By the hypotheses this lower
bound tends to `c₀ m² - ½ C_mat ᾱ η > 0`. -/
theorem loop_condensation_fixed_density {C_mat α_max c0 η αbar m : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm𝓜 : m ∈ 𝓜) (hη : 0 < η)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds η))
    (hα : Tendsto (fun n => (∑ k, F.α n k) / ((F.S n).M : ℝ)) atTop (nhds αbar))
    (hm : Real.sqrt (C_mat * αbar * η / (2 * c0)) < |m|) :
    ∀ᶠ n in atTop,
      (F.X n).law {w | ∀ k ∈ F.K n, |(F.X n).centroidPolarization k w - m| ≤ F.δ n} ≠ 0 →
        c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- **Theorem 3.1(c), Eq. (11), continuous imaginary time.** Under cavity-only coupling, and for a
window `I` of positive probability for the centroid of a reaction coordinate `Q` of the reacting
unit, the full partition function at the window, divided by `Z_mat Z_{cav,free}`, is
`P_mat(I) ∫ e^{-ℬ}` times `⟨e^{-𝒜} E_{P̃_env}[e^{-2 Re ∑ A* B}]⟩_{mat|Q}`. The integral `∫ e^{-ℬ}`
does not depend on `Q`. That `P_mat(I) ∫ e^{-ℬ}` is the partition function with the reacting unit
decoupled from the cavity, divided by the same factor, is a remark and not part of the statement. -/
theorem loop_partition_ratio (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (Y : S.CavityLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hC : X.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Continuous Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (I : Set ℝ) (hI : MeasurableSet I)
    (hI0 : X.law (loopCentroidEvent X Q I) ≠ 0) :
    0 < ∫ w, Real.exp (-loopQuadAction X Cᶜ w) ∂X.law ∧
    loopZRatioOn X Y (loopCentroidEvent X Q I) =
      X.law.real (loopCentroidEvent X Q I) *
        (∫ w, Real.exp (-loopQuadAction X Cᶜ w) ∂X.law) *
        loopCondAvg X Q I fun w => Real.exp (-loopQuadAction X C w) *
          loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w') := by
  sorry

/-- Rotation invariance gives `E_{P̃_env}[B_k^{(n)}] = 0` for `n ≠ 0`, and by Jensen
`E_{P̃_env}[e^{-2 Re ∑ A* B}] ≥ 1`. -/
theorem loop_environment_mean (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) :
    (∀ k (n : ℤ), n ≠ 0 →
      Integrable (fun w => (Real.exp (-loopQuadAction X Cᶜ w) : ℂ) *
        loopScaledMode X Cᶜ k n w) X.law ∧
      ∫ w, (Real.exp (-loopQuadAction X Cᶜ w) : ℂ) * loopScaledMode X Cᶜ k n w ∂X.law = 0) ∧
    ∀ w, 1 ≤ loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w') := by
  sorry

/-- **Theorem 3.1(c), Eqs. (9)--(10), continuous imaginary time.** Two-sided barrier-shift bounds.
Assumed are cavity-only coupling, a reaction coordinate that depends on the reacting unit only, two
centroid windows of positive probability, a sub-Gaussian environment with constant `C_env`, and in
both windows a finite average of the action `𝒜` if `2 C_env ≤ 1`, or an integrable
`e^{(2 C_env - 1) 𝒜}` if `2 C_env > 1`. -/
theorem loop_barrier_bound (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (Y : S.CavityLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hC : X.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Continuous Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ) (hIR : MeasurableSet IR)
    (hITS : MeasurableSet ITS) (hIR0 : X.law (loopCentroidEvent X Q IR) ≠ 0)
    (hITS0 : X.law (loopCentroidEvent X Q ITS) ≠ 0)
    {Cenv : ℝ} (hsub : LoopSubGaussianEnv X C Cenv) :
    (2 * Cenv ≤ 1 →
      Integrable (loopQuadAction X C) (ProbabilityTheory.cond X.law (loopCentroidEvent X Q IR)) →
      Integrable (loopQuadAction X C) (ProbabilityTheory.cond X.law (loopCentroidEvent X Q ITS)) →
      -(1 / β) * loopCondAvg X Q IR (loopQuadAction X C) ≤ loopBarrierShift X Y Q IR ITS ∧
        loopBarrierShift X Y Q IR ITS ≤ 1 / β * loopCondAvg X Q ITS (loopQuadAction X C)) ∧
    (1 < 2 * Cenv →
      Integrable (fun w => Real.exp ((2 * Cenv - 1) * loopQuadAction X C w))
        (ProbabilityTheory.cond X.law (loopCentroidEvent X Q IR)) →
      Integrable (fun w => Real.exp ((2 * Cenv - 1) * loopQuadAction X C w))
        (ProbabilityTheory.cond X.law (loopCentroidEvent X Q ITS)) →
      0 ≤ loopCondCumulant X C Q IR (2 * Cenv - 1) ∧
        0 ≤ loopCondCumulant X C Q ITS (2 * Cenv - 1) ∧
        -(1 / β) * loopCondAvg X Q IR (loopQuadAction X C) -
            loopCondCumulant X C Q ITS (2 * Cenv - 1) ≤ loopBarrierShift X Y Q IR ITS ∧
        loopBarrierShift X Y Q IR ITS ≤
          1 / β * loopCondAvg X Q ITS (loopQuadAction X C) +
            loopCondCumulant X C Q IR (2 * Cenv - 1)) := by
  sorry

/-- **Theorem 3.1(c), conclusion, continuous imaginary time.** Let `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`. The paths of `C` and of the environment are independent, the reaction coordinate
`Q` depends on `C` only, both centroid windows have positive probability, `C_env` is a sub-Gaussian
constant of the dressed environment, and `C_C N_TS` bounds, for every mode, the weighted dipole
fluctuations of `C` conditioned on each of the two windows. If `2 C_env ≤ 1`, then `|ΔΔF‡| ≤ ½ α_max C_C M N_TS / N`. If
`2 C_env > 1`, one more hypothesis is used in both windows: `e^{(2 C_env - 1) 𝒜}` is integrable and
`Λ_Q(2 C_env - 1) ≤ C_Λ M N_TS / N`. Then `|ΔΔF‡| ≤ (½ α_max C_C + C_Λ) M N_TS / N`. -/
theorem loop_barrier_scaling (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (Y : S.CavityLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hC : X.CavityOnlyCoupling C) {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max)
    (Q : S.Conf → ℝ) (hQm : Continuous Q) (hQ : DependsOn Q (C : Set (Fin S.N)))
    (IR ITS : Set ℝ) (hIR : MeasurableSet IR) (hITS : MeasurableSet ITS)
    (hIR0 : X.law (loopCentroidEvent X Q IR) ≠ 0)
    (hITS0 : X.law (loopCentroidEvent X Q ITS) ≠ 0) {C_C : ℝ}
    (hint : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k (n : ℤ), n ≠ 0 →
      Integrable (fun w => ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2)
        (ProbabilityTheory.cond X.law (loopCentroidEvent X Q I)))
    (hsum : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k, Summable fun n : {n : ℤ // n ≠ 0} =>
      S.loopWeight β hbar k n * loopCondAvg X Q I
        (fun w => ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2))
    (hfluct : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k, ∑' n : {n : ℤ // n ≠ 0},
      S.loopWeight β hbar k n * loopCondAvg X Q I
        (fun w => ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2) ≤ C_C * C.card)
    {Cenv : ℝ} (hsub : LoopSubGaussianEnv X C Cenv) :
    (2 * Cenv ≤ 1 → |loopBarrierShift X Y Q IR ITS| ≤
      1 / 2 * α_max * C_C * (S.M * C.card / S.N)) ∧
    ∀ CΛ : ℝ, 1 < 2 * Cenv →
      (∀ I ∈ ({IR, ITS} : Set (Set ℝ)),
        Integrable (fun w => Real.exp ((2 * Cenv - 1) * loopQuadAction X C w))
          (ProbabilityTheory.cond X.law (loopCentroidEvent X Q I)) ∧
        loopCondCumulant X C Q I (2 * Cenv - 1) ≤ CΛ * (S.M * C.card / S.N)) →
      |loopBarrierShift X Y Q IR ITS| ≤
        (1 / 2 * α_max * C_C + CΛ) * (S.M * C.card / S.N) := by
  sorry

end

section

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Filter PFSystem

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- **Theorem 3.1(c), log-concave environments, continuous imaginary time.** If every finite family
of the environment variables `B_k^{(n)}`, `n ≠ 0`, has a symmetric log-concave law, the sub-Gaussian
bound holds with `2 C_env = 1`. -/
theorem loop_subGaussian_of_logConcave (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hlc : ∀ F, IsSymmLogConcave (X.law.map (loopEnvModes X C F))) :
    LoopSubGaussianEnv X C (1 / 2) := by
  sorry

/-- **Theorem 3.1(c), Gaussian/RPA environments, continuous imaginary time.** For jointly Gaussian
environment modes with finite equal-time dipole fluctuations, the covariances `G_n` are positive
semidefinite and have a common finite bound `g`, and every such bound gives the sub-Gaussian estimate
with `2 C_env = g/(1+g) < 1`. -/
theorem loop_subGaussian_of_gaussian (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hG : ∀ F, ProbabilityTheory.IsGaussian (X.law.map (loopEnvModes X C F)))
    (hfl : ∀ k t, Integrable (fun w => S.dipOn Cᶜ k (X.path w t) ^ 2) X.law) :
    (∀ n, n ≠ 0 → (loopEnvCov X C n).PosSemidef) ∧
    (∃ g : ℝ, 0 ≤ g ∧ ∀ n : ℤ, n ≠ 0 →
      ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) - loopEnvCov X C n).PosSemidef) ∧
    ∀ g : ℝ, 0 ≤ g →
      (∀ n : ℤ, n ≠ 0 →
        ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) - loopEnvCov X C n).PosSemidef) →
      g / (1 + g) < 1 ∧ LoopSubGaussianEnv X C (g / (1 + g) / 2) := by
  sorry

/-- **Theorem 3.1(c), exponential-moment hypothesis for quartic wells, continuous imaginary time.**
The bare matter law has the Feynman--Kac form `dμ = c e^{-β ∫ V_C(x(t)) dt} dW` with a continuous
potential `V_C`, a number `c` and a reference measure `W` on loops. Here `∫ … dt` is the average
`(βħ)⁻¹ ∫_0^{βħ}` over the imaginary-time circle. Two more numbers are given:
`J ≥ c ∫ e^{-(β/2) ∫ V_C} dW`, and a lower bound `p₀ > 0` for the probability of the centroid
window. Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`. If `V_C(x) ≥ a |x_C|⁴ - b` with `a > 0`, and the
dipoles grow at most linearly, then `Λ_Q(a₀) ≤ K/N` for large `N`, where `K` depends only on `β`, `ħ`, `M`,
`α_max`, `a₀`, `a`, `b`, `c₁`, `c₀`, `J` and `p₀`. The theorem does not ask that `W` is a product or
that `V_C` depends on `x_C` only. In the physical case `W` is the product of the free loops of the
reacting unit and the law of the environment, and `V_C` and `Q` depend on `x_C` only. Then `J` can
be the ratio of the partition functions of the isolated unit at half and at full potential, and `J`
and `p₀` do not depend on the environment or on `N`. -/
theorem loop_quartic_cumulant_bound (hβ : 0 < β) (hħ : 0 < hbar) (M : ℕ)
    {a b c1 c0 α_max J p0 a0 : ℝ} (ha : 0 < a) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0) (hp0 : 0 < p0)
    (ha0 : 0 < a0) :
    ∃ (K : ℝ) (N0 : ℕ), ∀ (S : PFSystem) (C : Finset (Fin S.N)) (X : S.MatterLoops β hbar),
      S.IsPhysical → S.M = M → N0 ≤ S.N → ∀ α : Fin S.M → ℝ, S.HasScaling α α_max →
      (∀ k, Continuous (S.dipOn C k)) → ∀ VC Q : S.Conf → ℝ, Continuous VC → Continuous Q →
      (∀ x : S.Conf, a * (∑ i ∈ C, ∑ j, x i j ^ 2) ^ 2 - b ≤ VC x) →
      (∀ k (x : S.Conf), |S.dipOn C k x| ≤ c1 * Real.sqrt (∑ i ∈ C, ∑ j, x i j ^ 2) + c0) →
      ∀ (W : Measure X.Ω) (c : ℝ≥0∞),
      X.law = c • W.withDensity (fun w => ENNReal.ofReal
        (Real.exp (-β * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle))) →
      c * ∫⁻ w, ENNReal.ofReal
        (Real.exp (-(β / 2) * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) ∂W ≤
          ENNReal.ofReal J →
      ∀ I : Set ℝ, MeasurableSet I → ENNReal.ofReal p0 ≤ X.law (loopCentroidEvent X Q I) →
      Integrable (fun w => Real.exp (a0 * loopQuadAction X C w))
          (ProbabilityTheory.cond X.law (loopCentroidEvent X Q I)) ∧
        loopCondCumulant X C Q I a0 ≤ K / S.N := by
  sorry

end

section

open scoped BigOperators Matrix
open MeasureTheory Filter

/-- **Theorem 3.3(a), Eq. (12), from the equations of motion**, at a fixed `z` with `Re z > 0` where
the Laplace transforms converge, `z² + z γ_k + ω_k² ≠ 0` for every mode, and `1 + D Λ` is
invertible. The cavity modes obey `q̈_k + γ_k q̇_k + ω_k² q_k = -ω_k λ_k (μ'_k Q + P_k) + ξ_k(t)`,
and the `J` spectators respond linearly in Laplace space, `μ̂_j = -χ_j ∑_k λ_k u_{kj} Ê_k + η̂_j`,
to the field `E_k = ω_k q_k + λ_k (μ'_k Q + P_k)` with `P_k = ∑_j u_{kj} μ_j`. The force of the
cavity on the reacting unit is `-∑_k λ_k μ'_k E_k`. Its Laplace transform is `-M_C K̂(z) L[Q̇](z)`
with the matrix Dyson kernel (12), plus a term that contains only the noise sources and the initial
values. -/
theorem gle_kernel {M J : ℕ} (MC : ℝ) (hMC : 0 < MC) (ω γ lam μ' : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℂ) (z : ℂ) (hz : 0 < z.re)
    (hres : ∀ k, z ^ 2 + z * γ k + (ω k : ℂ) ^ 2 ≠ 0)
    (hdet : IsUnit (1 + cavityDysonDiag ω γ z * spectatorLambda lam u χ))
    (Q : ℝ → ℝ) (q ξ : Fin M → ℝ → ℝ) (μs η : Fin J → ℝ → ℝ)
    (hQ : Differentiable ℝ Q) (hq : ∀ k, ContDiff ℝ 2 (q k))
    (hQc : LaplaceConv (fun t => Q t) z) (hQ'c : LaplaceConv (fun t => ((deriv Q t : ℝ) : ℂ)) z)
    (hqc : ∀ k, LaplaceConv (fun t => q k t) z)
    (hq'c : ∀ k, LaplaceConv (fun t => ((deriv (q k) t : ℝ) : ℂ)) z)
    (hq''c : ∀ k, LaplaceConv (fun t => ((deriv (deriv (q k)) t : ℝ) : ℂ)) z)
    (hξc : ∀ k, LaplaceConv (fun t => ξ k t) z) (hμc : ∀ j, LaplaceConv (fun t => μs j t) z)
    (hηc : ∀ j, LaplaceConv (fun t => η j t) z)
    (heom : ∀ k, ∀ t > 0, deriv (deriv (q k)) t + γ k * deriv (q k) t + ω k ^ 2 * q k t =
      -(ω k * lam k * (μ' k * Q t + ∑ j, u k j * μs j t)) + ξ k t)
    (hresp : ∀ j, laplaceT (fun t => μs j t) z =
      -(χ j) * ∑ k, (lam k * u k j : ℂ) * laplaceT (fun t =>
        ((ω k * q k t + lam k * (μ' k * Q t + ∑ j', u k j' * μs j' t) : ℝ) : ℂ)) z +
        laplaceT (fun t => η j t) z) :
    laplaceT (fun t => ((-∑ k, lam k * μ' k *
        (ω k * q k t + lam k * (μ' k * Q t + ∑ j, u k j * μs j t)) : ℝ) : ℂ)) z =
      -(MC * matrixDysonKernel MC (fun k => lam k * μ' k) (cavityDysonDiag ω γ z)
          (spectatorLambda lam u χ) z) * laplaceT (fun t => ((deriv Q t : ℝ) : ℂ)) z -
        ((fun k => ((lam k * μ' k : ℝ) : ℂ)) ⬝ᵥ
          (1 + cavityDysonDiag ω γ z * spectatorLambda lam u χ)⁻¹.mulVec fun k =>
            cavityDysonScalar (ω k) (γ k) z * (lam k * μ' k) * Q 0 / z +
            ω k * (laplaceT (fun t => ξ k t) z + (z + γ k) * q k 0 + ((deriv (q k) 0 : ℝ) : ℂ)) /
              (z ^ 2 + z * γ k + (ω k : ℂ) ^ 2) +
            cavityDysonScalar (ω k) (γ k) z * lam k * ∑ j, u k j * laplaceT (fun t => η j t) z) := by
  sorry

/-- The matrix `1 + D Λ` is invertible at every `z = λ > 0`, for modes with damping `γ_k ≥ 0` and
spectators with `χ_j(λ) ≥ 0`. -/
theorem dyson_isUnit_real_axis {M J : ℕ} (ω γ lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (hγ : ∀ k, 0 ≤ γ k) (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ) (hχ : ∀ j, 0 ≤ χ j) (l : ℝ)
    (hl : 0 < l) :
    IsUnit (1 + cavityDysonDiagReal ω γ l * spectatorLambdaReal lam u χ) := by
  sorry

/-- Damped harmonic spectators `χ(z) = f/(z² + z g + Ω²)` with positive strength and damping satisfy
the sign and monotonicity hypotheses of Theorem 3.3 on the spectator response: `χ(λ) > 0` and `χ`
non-increasing on `λ > 0`, and `ω Im χ(-iω) ≥ 0` for `ω > 0`. -/
theorem damped_oscillator_passive (f g Ω : ℝ) (hf : 0 < f) (hg : 0 < g) (hΩ : 0 < Ω) :
    (∀ l : ℝ, 0 < l → 0 < f / (l ^ 2 + l * g + Ω ^ 2)) ∧
      AntitoneOn (fun l : ℝ => f / (l ^ 2 + l * g + Ω ^ 2)) (Set.Ioi 0) ∧
      ∀ w : ℝ, 0 < w → 0 ≤ w * ((f : ℂ) / ((-Complex.I * w) ^ 2 + (-Complex.I * w) * g + Ω ^ 2)).im := by
  sorry

/-- **Rank-1 collapse.** For the uniform profile `u ≡ 1`, `N_TS`-fold concerted dipoles, equal modes
with damping `γ ≥ 0` and `λ² = α/N`, and a total susceptibility with `|∑ χ_j| ≥ c_χ N`, `c_χ > 0`,
one has `|K̂(z)| ≤ C N_TS / N` with `C` independent of `M`. This lower bound on the susceptibility
is assumed in both cases that are covered: the positive real axis with real `χ_j ≥ 0`, where the
denominator needs no separate margin, and any `z ≠ 0` with `|M λ² 𝒟(z) χ_tot(z)| ≥ 2`. -/
theorem rank_one_collapse {M J N : ℕ} (hN : 0 < N) (ω_c γ_c α m0 μ0 c_χ : ℝ) (N_TS : ℕ)
    (hω : 0 < ω_c) (hγ : 0 ≤ γ_c) (hα : 0 < α) (hm0 : 0 < m0) (hc : 0 < c_χ) (hTS : 0 < N_TS)
    (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0) (hfloor : c_χ * N ≤ ‖∑ j, χ j‖)
    (hside : (∃ l : ℝ, 0 < l ∧ z = l ∧ ∀ j, (χ j).im = 0 ∧ 0 ≤ (χ j).re) ∨
      2 ≤ ‖(M : ℂ) * (α / N : ℝ) * cavityDysonScalar ω_c γ_c z * ∑ j, χ j‖) :
    ‖matrixDysonKernel (M := M) (N_TS * m0) (fun _ => Real.sqrt (α / N) * (N_TS * μ0))
        (cavityDysonDiag (fun _ => ω_c) (fun _ => γ_c) z)
        (spectatorLambda (fun _ => Real.sqrt (α / N)) (fun _ _ => 1) χ) z‖ ≤
      2 * μ0 ^ 2 / (‖z‖ * m0 * c_χ) * (N_TS / N) := by
  sorry

end

section

open scoped BigOperators Matrix

/-- **Rank-1 collapse, Theorem 3.3(a).** For the uniform profile `u ≡ 1`, equal modes with damping
`γ ≥ 0` and `λ² = α/N`, and `N_TS` concerted dipoles, `|K̂(z)| ≤ C N_TS / N` with `C` independent of
`M`, at any `z ≠ 0` where `|∑ χ_j| ≥ c_χ N` with `c_χ > 0`, and `1 + M λ² 𝒟(z) χ_tot(z)` stays away
from zero. -/
theorem rank_one_collapse_general {M J N : ℕ} (hN : 0 < N) (ω_c γ_c α m0 μ0 c_χ δ : ℝ) (N_TS : ℕ)
    (hω : 0 < ω_c) (hγ : 0 ≤ γ_c) (hα : 0 < α) (hm0 : 0 < m0) (hc : 0 < c_χ) (hTS : 0 < N_TS)
    (hδ : 0 < δ) (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0) (hfloor : c_χ * N ≤ ‖∑ j, χ j‖)
    (hside : δ ≤ ‖1 + (M : ℂ) * (α / N : ℝ) * cavityDysonScalar ω_c γ_c z * ∑ j, χ j‖) :
    ‖matrixDysonKernel (M := M) (N_TS * m0) (fun _ => Real.sqrt (α / N) * (N_TS * μ0))
        (cavityDysonDiag (fun _ => ω_c) (fun _ => γ_c) z)
        (spectatorLambda (fun _ => Real.sqrt (α / N)) (fun _ _ => 1) χ) z‖ ≤
      (1 + 1 / δ) * μ0 ^ 2 / (‖z‖ * m0 * c_χ) * (N_TS / N) := by
  sorry

/-- The matrix `1 + D(z) Λ(z)` of Eq. (12) is invertible at every `z ≠ 0` with `Re z ≥ 0`, if the modes
are damped and the spectators are passive there, `Re (z χ_j(z)) ≥ 0`. This covers `z = λ > 0` and
`z = -iω`. -/
theorem dyson_isUnit_half_plane {M J : ℕ} (ω γ lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (hγ : ∀ k, 0 < γ k) (u : Fin M → Fin J → ℝ) (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hre : 0 ≤ z.re) (hχ : ∀ j, 0 ≤ (z * χ j).re) :
    IsUnit (1 + cavityDysonDiag ω γ z * spectatorLambda lam u χ) := by
  sorry

/-- Damped harmonic spectators with strength `f > 0` and damping `g > 0` are passive on the whole
closed right half-plane: `Re (z f/(z² + z g + Ω²)) ≥ 0` for `Re z ≥ 0`. -/
theorem damped_oscillator_passive_half_plane (f g Ω : ℝ) (hf : 0 < f) (hg : 0 < g) (hΩ : 0 < Ω)
    (z : ℂ) (hre : 0 ≤ z.re) : 0 ≤ (z * ((f : ℂ) / (z ^ 2 + z * g + (Ω : ℂ) ^ 2))).re := by
  sorry

end

section

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory Filter

/-- **Theorem 3.3(a), finite-`N` bounds.** Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max` and
`|u_kj| ≤ u_max`. Let the full rows `u_k` be orthogonal, and let the spectator susceptibilities have
a common mean `χ̄`, pairwise uncorrelated fluctuations and variance at most `v`. Then `Λ_del` is the
mean of `Λ_off`, and in operator norm `‖Λ_del‖ ≤ α_max u_max² |χ̄| M N_TS/N` and
`(E‖Λ_off - Λ_del‖²)^{1/2} ≤ α_max u_max² √v M/√N`. -/
theorem offdiagonal_bounds {α_max u_max : ℝ} (D : DisorderedSpectators α_max u_max) :
    (∀ k k', ∫ w, D.Loff w k k' ∂D.law = D.Ldel k k') ∧
      ‖D.Ldel‖ ≤ α_max * u_max ^ 2 * ‖D.χbar‖ * (D.M * D.C.card / D.N) ∧
      Integrable (fun w => ‖D.Loff w - D.Ldel‖ ^ 2) D.law ∧
      Real.sqrt (∫ w, ‖D.Loff w - D.Ldel‖ ^ 2 ∂D.law) ≤
        α_max * u_max ^ 2 * Real.sqrt D.v * (D.M / Real.sqrt D.N) := by
  sorry

/-- **Theorem 3.3(a), convergence in probability at fixed spectral argument**, for a sequence of
systems with `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, `|u_kj| ≤ u_max`, orthogonal full rows, and
spectators with a common mean `χ̄_N`, pairwise uncorrelated fluctuations and variance at most
`v_max`. If `α_max u_max² |χ̄_N| M N_TS/N → 0` and `α_max² u_max⁴ v_max M²/N → 0`, then
`‖Λ_off‖ → 0` in probability. The constants `α_max`, `u_max` may depend on the member of the
sequence. -/
theorem offdiagonal_tendsto_in_probability (α_max u_max : ℕ → ℝ)
    (D : ∀ n, DisorderedSpectators (α_max n) (u_max n))
    (h1 : Tendsto (fun n => α_max n * u_max n ^ 2 * ‖(D n).χbar‖ *
      ((D n).M * (D n).C.card / (D n).N)) atTop (nhds 0))
    (h2 : Tendsto (fun n => α_max n ^ 2 * u_max n ^ 4 * (D n).v * ((D n).M ^ 2 / (D n).N))
      atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (D n).law {w | ε ≤ ‖(D n).Loff w‖}) atTop (nhds 0) := by
  sorry

/-- **Theorem 3.3(a), Sylvester--Hadamard rows.** For `U Uᵀ = N 1` with entries `±1`, deleting the
reacting unit leaves the Gram matrix `N 1 - U_C U_Cᵀ`, and the off-diagonal part of the homogeneous
`Λ = (α/N) χ̄ G_spec` has operator norm at most `α |χ̄| M N_TS/N`. -/
theorem hadamard_deletion {M N : ℕ} (hN : 0 < N) (U : Matrix (Fin M) (Fin N) ℝ)
    (hU : U * Uᵀ = (N : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)) (hU1 : ∀ k j, U k j = 1 ∨ U k j = -1)
    (C : Finset (Fin N)) (α : ℝ) (hα : 0 ≤ α) (χbar : ℂ) :
    (Matrix.of fun k k' => ∑ j ∈ Cᶜ, U k j * U k' j) =
        (N : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) -
          Matrix.of (fun k k' => ∑ j ∈ C, U k j * U k' j) ∧
      ‖(Matrix.of fun k k' => if k = k' then 0 else
          ((α / N : ℝ) : ℂ) * χbar * ((∑ j ∈ Cᶜ, U k j * U k' j : ℝ) : ℂ) :
            Matrix (Fin M) (Fin M) ℂ)‖ ≤ α * ‖χbar‖ * (M * C.card / N) := by
  sorry

end

section

open scoped BigOperators Matrix

/-- **Theorem 3.3(a), `M N_TS/N` scaling for well-conditioned Gram matrices.** On the positive real
axis, let the largest eigenvalue of the spectator Gram matrix be at most `κ N`, let the couplings
obey `0 < α_min ≤ α_k ≤ α_max` and `λ_k² = α_k/N`, let the reacting unit consist of `N_TS` concerted
dipoles with slope `μ₀` and mass `m₀` each and a profile `u_min ≤ |u_k(r_C)| ≤ u_max`, and let the
frequencies, the dampings and the spectator responses obey `ω_k ≤ ω_max`, `γ_k ≥ 0` and
`0 ≤ χ_j ≤ χ_max`. Then the dressed kernel is at least `c M N_TS/N` and at most `C M N_TS/N`. The
numbers `c` and `C` do not depend on `M`, `N` or `N_TS`. Here `c > 0` if also `u_min > 0` and
`μ₀ ≠ 0`, and otherwise `c = 0`. The upper bound uses no condition on the Gram matrix. -/
theorem gram_scaling {M J N : ℕ} (hN : 0 < N) (N_TS : ℕ) (hTS : 0 < N_TS)
    (α_min α_max u_min u_max κ χ_max ω_max m0 μ0 l : ℝ) (hαm : 0 < α_min) (hum : 0 ≤ u_min)
    (hκ : 0 ≤ κ) (hm0 : 0 < m0) (hl : 0 < l) (α ω γ uC : Fin M → ℝ) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℝ) (hα : ∀ k, α_min ≤ α k ∧ α k ≤ α_max) (hω : ∀ k, 0 < ω k ∧ ω k ≤ ω_max)
    (hγ : ∀ k, 0 ≤ γ k) (huC : ∀ k, u_min ≤ |uC k| ∧ |uC k| ≤ u_max)
    (hχ : ∀ j, 0 ≤ χ j ∧ χ j ≤ χ_max) (hχm : 0 ≤ χ_max) :
    let lam : Fin M → ℝ := fun k => Real.sqrt (α k / N)
    let K := matrixDysonKernelReal (N_TS * m0) (fun k => lam k * (uC k * (N_TS * μ0)))
      (cavityDysonDiagReal ω γ l) (spectatorLambdaReal lam u χ) l
    K ≤ α_max * u_max ^ 2 * μ0 ^ 2 / (m0 * l) * (M * N_TS / N) ∧
      ((∀ w : Fin M → ℝ, ∑ j, (∑ k, w k * u k j) ^ 2 ≤ κ * N * ∑ k, w k ^ 2) →
        α_min * u_min ^ 2 * μ0 ^ 2 / (m0 * l * (1 + ω_max ^ 2 / l ^ 2 + α_max * κ * χ_max)) *
          (M * N_TS / N) ≤ K) := by
  sorry

end

section

open scoped BigOperators Matrix

/-- **Theorem 3.3(a), `O(M N_TS/N)` for every spectator profile on the closed right half-plane.**
Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, let the reacting unit consist of `N_TS` concerted dipoles
with a profile `|u_k(r_C)| ≤ u_max`, and let `ω_k ≥ ω_min > 0` and `γ_min ≤ γ_k ≤ γ_max` with
`γ_min > 0`. For spectators that are passive at `z`, `Re (z χ_j(z)) ≥ 0`, the dressed kernel obeys
`|K̂(z)| ≤ C(z) M N_TS/N` at every `z ≠ 0` with `Re z ≥ 0`, whatever the spectator Gram matrix is.
The constant depends on `z`, on these bounds, and on the dipole slope `μ₀` and the mass `m₀` per
molecule of the reacting unit. It does not depend on `M`, `N` or `N_TS`. This includes `z = λ > 0`
and `z = -iω`. -/
theorem kernel_half_plane_bound {M J N : ℕ} (hN : 0 < N) (N_TS : ℕ) (hTS : 0 < N_TS)
    (α_max u_max ω_min γ_min γ_max m0 μ0 : ℝ) (hωm : 0 < ω_min) (hγm : 0 < γ_min) (hm0 : 0 < m0)
    (α ω γ uC : Fin M → ℝ) (u : Fin M → Fin J → ℝ) (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hre : 0 ≤ z.re) (hα : ∀ k, 0 ≤ α k ∧ α k ≤ α_max) (hω : ∀ k, ω_min ≤ ω k)
    (hγ : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (huC : ∀ k, |uC k| ≤ u_max)
    (hχ : ∀ j, 0 ≤ (z * χ j).re) :
    ‖matrixDysonKernel (N_TS * m0) (fun k => Real.sqrt (α k / N) * (uC k * (N_TS * μ0)))
        (cavityDysonDiag ω γ z) (spectatorLambda (fun k => Real.sqrt (α k / N)) u χ) z‖ ≤
      α_max * u_max ^ 2 * μ0 ^ 2 * (‖z‖ + γ_max) ^ 2 / (m0 * ω_min ^ 2 * γ_min) *
        (M * N_TS / N) := by
  sorry

end

section

open scoped BigOperators
open MeasureTheory Filter

/-- `Q_sep(t) = √2 q₀ sech(ω_b t)` with `ω_b² = 4 E_b q₀²` is the homoclinic trajectory of the unit-mass
quartic barrier `V(Q) = E_b (Q² - q₀²)²`: it solves Newton's equation, has energy `V(0) = E_b q₀⁴` and
starts and ends at the barrier top. At `q₀ = 1` the energy is `E_b`, as printed. -/
theorem separatrix_solves (E_b q0 ω_b : ℝ) (hE : 0 < E_b) (hq : 0 < q0) (hω : 0 < ω_b)
    (hfreq : ω_b ^ 2 = 4 * E_b * q0 ^ 2) :
    (∀ t, HasDerivAt (deriv (separatrix q0 ω_b))
      (-deriv (fun x => E_b * (x ^ 2 - q0 ^ 2) ^ 2) (separatrix q0 ω_b t)) t) ∧
    (∀ t, deriv (separatrix q0 ω_b) t ^ 2 / 2 + E_b * (separatrix q0 ω_b t ^ 2 - q0 ^ 2) ^ 2 =
      E_b * q0 ^ 4) ∧
    Tendsto (separatrix q0 ω_b) atTop (nhds 0) ∧ Tendsto (separatrix q0 ω_b) atBot (nhds 0) := by
  sorry

/-- Fourier transform of the hyperbolic secant: `∫ e^{iωt} sech t dt = π sech(πω/2)`. -/
theorem fourier_sech (w : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (Complex.I * w * t) * ((1 / Real.cosh t : ℝ) : ℂ)) ∧
      ∫ t : ℝ, Complex.exp (Complex.I * w * t) * ((1 / Real.cosh t : ℝ) : ℂ) =
        ((Real.pi / Real.cosh (Real.pi * w / 2) : ℝ) : ℂ) := by
  sorry

/-- **Theorem 3.3(a), velocity transform.** `|ṽ_sep(ω)|² = q₀² · 2π²ω²/(ω_b² cosh²(πω/(2ω_b)))`. -/
theorem separatrix_velocity_transform (q0 ω_b : ℝ) (hω : 0 < ω_b) (w : ℝ) :
    Integrable (fun t : ℝ => ((deriv (separatrix q0 ω_b) t : ℝ) : ℂ)) ∧
      ‖separatrixVelFT q0 ω_b w‖ ^ 2 = q0 ^ 2 * separatrixVelSq ω_b w := by
  sorry

/-- The dissipative kernel `ω ↦ Re K̂(-iω)` is measurable when the spectator responses are. -/
theorem dissipative_kernel_measurable {M J : ℕ} (MC : ℝ) (ω γ lam v : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ → ℂ) (hχ : ∀ j, Measurable (χ j)) :
    Measurable fun w : ℝ => (matrixDysonKernel MC v (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
      (spectatorLambda lam u fun j => χ j w) (-Complex.I * (w : ℂ))).re := by
  sorry

end

section

open scoped BigOperators
open MeasureTheory Filter

/-- **Theorem 3.3(a), Eq. (16), for the separatrix itself.** For damped modes, `γ_k > 0`, and
passive spectators with measurable response, the integrand of the dissipation functional is
integrable, and `0 ≤ δE ≤ q₀² ∑_k v_k²/(M_C ω_k²) (4/3 ω_b γ_k + 28/15 ω_b³/γ_k)`. The printed bound
is the case `q₀ = 1` of the unit-mass coordinate. The proof uses the pointwise bound (15) from
`thm_3_3a_pgh_accretivity_bound`, which is not part of this statement. -/
theorem separatrix_dissipation_bound {M J : ℕ} (q0 ω_b MC : ℝ) (hω_b : 0 < ω_b) (hMC : 0 < MC)
    (ω γ lam v : Fin M → ℝ) (hω : ∀ k, 0 < ω k) (hγ : ∀ k, 0 < γ k) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℝ → ℂ) (hχ : ∀ j, Measurable (χ j)) (hpassive : ∀ j w, 0 < w → 0 ≤ w * (χ j w).im) :
    IntegrableOn (fun w : ℝ => ‖separatrixVelFT q0 ω_b w‖ ^ 2 *
      (matrixDysonKernel MC v (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u fun j => χ j w) (-Complex.I * (w : ℂ))).re) (Set.Ioi 0) ∧
      0 ≤ separatrixDissipation q0 ω_b MC ω γ lam v u χ ∧
      separatrixDissipation q0 ω_b MC ω γ lam v u χ ≤
        q0 ^ 2 * ∑ k, v k ^ 2 / (MC * ω k ^ 2) *
          (4 / 3 * ω_b * γ k + 28 / 15 * ω_b ^ 3 / γ k) := by
  sorry

end

section

open scoped BigOperators
open MeasureTheory

/-- **Theorem 3.3(b), thermal averages in the aligned cluster.** For identical harmonic oscillators
with difference-squared alignment of strength `K ≥ 0`, the collective fluctuation
`⟨(∑ x_i)²⟩ = n/(β ω²)` does not depend on `K`, while
`⟨x_i²⟩ = (1/(β n)) (1/ω² + (n-1)/(ω² + K))`. -/
theorem aligned_cluster_averages (n : ℕ) (hn : 0 < n) (β ω_mol K : ℝ) (hβ : 0 < β)
    (hω : 0 < ω_mol) (hK : 0 ≤ K) :
    Integrable (fun x => Real.exp (-β * alignedCluster n ω_mol K x)) ∧
      0 < ∫ x, Real.exp (-β * alignedCluster n ω_mol K x) ∧
      thermalAvg β (alignedCluster n ω_mol K) (fun x => (∑ i, x i) ^ 2) = n / (β * ω_mol ^ 2) ∧
      ∀ i, thermalAvg β (alignedCluster n ω_mol K) (fun x => x i ^ 2) =
        1 / (β * n) * (1 / ω_mol ^ 2 + (n - 1) / (ω_mol ^ 2 + K)) := by
  sorry

/-- **Theorem 3.3(b), `g_K` grows only through the single-molecule variance.** For `n ≥ 2` the static
factor `g_K` strictly increases and `⟨x_i²⟩` strictly decreases with the alignment strength, with
`g_K = 1` at `K = 0`, while `⟨(∑ x_i)²⟩` stays fixed. -/
theorem kirkwood_factor_monotone (n : ℕ) (hn : 2 ≤ n) (β ω_mol : ℝ) (hβ : 0 < β) (hω : 0 < ω_mol)
    (i : Fin n) :
    kirkwoodFactor n β (alignedCluster n ω_mol 0) i = 1 ∧
      ∀ K1 K2 : ℝ, 0 ≤ K1 → K1 < K2 →
        kirkwoodFactor n β (alignedCluster n ω_mol K1) i <
            kirkwoodFactor n β (alignedCluster n ω_mol K2) i ∧
          thermalAvg β (alignedCluster n ω_mol K2) (fun x => x i ^ 2) <
            thermalAvg β (alignedCluster n ω_mol K1) (fun x => x i ^ 2) ∧
          thermalAvg β (alignedCluster n ω_mol K2) (fun x => (∑ j, x j) ^ 2) =
            thermalAvg β (alignedCluster n ω_mol K1) (fun x => (∑ j, x j) ^ 2) := by
  sorry

/-- **Theorem 3.3(b), softening interaction.** For `0 ≤ J < a` the collective variance is
`n/(β (a - J))`, so it diverges as `J → a⁻`, and the single-molecule variance strictly increases with
`J` on `0 < J < a`. -/
theorem softened_cluster_averages (n : ℕ) (hn : 0 < n) (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) :
    (∀ J, 0 ≤ J → J < a →
      Integrable (fun x => Real.exp (-β * softenedCluster n a J x)) ∧
      0 < ∫ x, Real.exp (-β * softenedCluster n a J x) ∧
      thermalAvg β (softenedCluster n a J) (fun x => (∑ i, x i) ^ 2) = n / (β * (a - J)) ∧
      ∀ i, thermalAvg β (softenedCluster n a J) (fun x => x i ^ 2) =
        1 / (β * n) * (1 / (a - J) + (n - 1) / a)) ∧
    ∀ J1 J2, 0 < J1 → J1 < J2 → J2 < a → ∀ i,
      thermalAvg β (softenedCluster n a J1) (fun x => x i ^ 2) <
        thermalAvg β (softenedCluster n a J2) (fun x => x i ^ 2) := by
  sorry

/-- **Theorem 3.3(b), collective response.** The alignment does not change the restoring frequency
`ω_mol` of the center of mass. If the displacements `y_i(z)` solve the damped linear response
equations of the aligned cluster under a uniform unit force, at a `z` with `z² + zγ + ω_mol² ≠ 0`,
their mean is `1/(z² + zγ + ω_mol²)`. So the mean response does not depend on the alignment
strength. -/
theorem aligned_cluster_response (n : ℕ) (hn : 0 < n) (ω_mol K : ℝ) (z g : ℂ)
    (hres : z ^ 2 + z * g + (ω_mol : ℂ) ^ 2 ≠ 0) (y : Fin n → ℂ)
    (hy : ∀ i, (z ^ 2 + z * g + (ω_mol : ℂ) ^ 2) * y i + K / n * ∑ j, (y i - y j) = 1) :
    (∀ (x : Fin n → ℝ) i, HasDerivAt (fun s => alignedCluster n ω_mol K (Function.update x i s))
      (ω_mol ^ 2 * x i + K / n * ∑ j, (x i - x j)) (x i)) ∧
    (n : ℂ)⁻¹ * ∑ i, y i = (z ^ 2 + z * g + (ω_mol : ℂ) ^ 2)⁻¹ := by
  sorry

/-- The single-molecule numerator of Eq. (13). If all molecules contribute equally to Eq. (3), then
`λ_k² u_k(r_1)² (μ')²/m = Ω_{R,k}²/N`. -/
theorem single_molecule_numerator (N : ℕ) (hN : 0 < N) (lam ΩR s : ℝ) (strength : Fin N → ℝ)
    (heq : ∀ i, strength i = s) (hΩ : ΩR ^ 2 = lam ^ 2 * ∑ i, strength i) :
    lam ^ 2 * s = ΩR ^ 2 / N := by
  sorry

end

section

open scoped BigOperators
open MeasureTheory Filter

/-- **Proposition 3.4(i), Channels A and B.** Take any finite set of modes of one longitudinal
branch of the planar cavity, with lower edge `ω₀`, below a cutoff `ω_UV`, with
`λ_k² = ρ/(ε₀ n_r² N)`, `N = ρ L² L_z`, damping rates between `γ_min > 0` and `γ_max`, profiles
bounded by `u_max`, and a reacting unit of `N_TS` concerted dipoles. The mode-weighted right-hand
sides of the Grote--Hynes bound (14) and of the dissipation bound (16) are at most
`N_TS · C · M_eff[W_FB]/N`, with explicit constants that do not depend on `L`, on `M` or on `N_TS`.
-/
theorem planar_mode_bounds {M : ℕ} (ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max l0 ω_b : ℝ)
    (N_TS : ℕ) (hω0 : 0 < ω0) (hc : 0 < c) (hnr : 0 < nr) (hL : 0 < L) (hLz : 0 < Lz) (hρ : 0 < ρ)
    (hε : 0 < ε0) (hm0 : 0 < m0) (hγ : 0 < γ_min) (hγ' : γ_min ≤ γ_max) (hl0 : 0 < l0) (hωb : 0 < ω_b) (hTS : 0 < N_TS)
    (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e)
    (hUV : ∀ k, planarFreq ω0 c nr L (e k).1 ≤ ωUV) (γ uC : Fin M → ℝ)
    (hγk : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (hu : ∀ k, |uC k| ≤ u_max) :
    let ω : Fin M → ℝ := fun k => planarFreq ω0 c nr L (e k).1
    let N : ℝ := ρ * L ^ 2 * Lz
    let v : Fin M → ℝ := fun k => Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (uC k * (N_TS * μ0))
    let MC : ℝ := N_TS * m0
    let B : ℝ := μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)
    1 / MC * ∑ k, v k ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2)) ≤
        N_TS * (B * (l0 ^ 2 + l0 * γ_max)) * (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) ∧
      ∑ k, v k ^ 2 / (MC * ω k ^ 2) * (4 / 3 * ω_b * γ k + 28 / 15 * ω_b ^ 3 / γ k) ≤
        N_TS * (B * (4 / 3 * ω_b * γ_max + 28 / 15 * ω_b ^ 3 / γ_min)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) := by
  sorry

/-- **Theorem 3.3(c), Eq. (17), for the mode count itself, over one longitudinal branch with lower
edge `ω₀`.** Let `W ≥ 0` be Riemann integrable on every bounded interval `[ω₀, Λ]`, and let `W ≤ W̄`
with a non-increasing `W̄` that has `∫_{ω₀}^∞ ω W̄(ω) dω < ∞`. Then `M_eff[W]/N` tends to
`n_r²/(π ρ L_z c²) ∫_{ω₀}^∞ ω W(ω) dω` as the mirror area grows (`I_pol = 1`). -/
theorem modeCount_tendsto (nr ρ Lz c ω0 : ℝ) (hnr : 0 < nr) (hρ : 0 < ρ) (hLz : 0 < Lz)
    (hc : 0 < c) (hω0 : 0 < ω0) (W Wbar : ℝ → ℝ)
    (hW : ∀ ω : ℝ, ω0 ≤ ω → 0 ≤ W ω ∧ W ω ≤ Wbar ω) (hWbar : AntitoneOn Wbar (Set.Ici ω0))
    (hint : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0))
    (hRiem : ∀ Λ : ℝ, ω0 < Λ → IsRiemannIntegrableOn W ω0 Λ) :
    Tendsto (fun L : ℝ => modeCount ω0 c nr L W / (ρ * L ^ 2 * Lz)) atTop
      (nhds (fpModeDensityIntegral nr 1 ρ Lz c ω0 W)) := by
  sorry

end

section

open scoped BigOperators
open MeasureTheory Filter

/-- **Theorem 3.3(c), Eqs. (18)--(20), as limits of the mode count.** One longitudinal branch is
counted, with lower edge `ω₀ = 2πc/λ_IR`. Let the side `L` of the planar cavity grow at fixed `ρ`
and `L_z`. Then `M_eff[W]/N` tends to the printed closed form for the resonant box (18), the
Lorentzian with cutoff (19), the full-band weight `(ω₀/ω)²` (20) and the Grote--Hynes weight
`a²/(ω²+a²)`, all with `I_pol = 1` and for cutoffs `ω_max` and `ω_UV` at or above `ω₀`. -/
theorem closed_form_limits (nr ρ Lz c lam_IR : ℝ) (hnr : 0 < nr) (hρ : 0 < ρ) (hLz : 0 < Lz)
    (hc : 0 < c) (hlam : 0 < lam_IR) :
    let ω0 : ℝ := 2 * Real.pi * c / lam_IR
    let A : ℝ := 4 * Real.pi * nr ^ 2 / (ρ * Lz * lam_IR ^ 2)
    let ratio : (ℝ → ℝ) → ℝ → ℝ := fun W L => modeCount ω0 c nr L W / (ρ * L ^ 2 * Lz)
    (∀ Δω : ℝ, 0 ≤ Δω → Tendsto (ratio (fpWeightBox ω0 Δω)) atTop
      (nhds (A * (Δω / ω0 + 1 / 2 * (Δω / ω0) ^ 2)))) ∧
    (∀ Γ ωmax : ℝ, 0 < Γ → ω0 ≤ ωmax → Tendsto (ratio (fpWeightLor ω0 Γ ωmax)) atTop
      (nhds (A * (Γ / ω0 * Real.arctan ((ωmax - ω0) / Γ) +
        Γ ^ 2 / (2 * ω0 ^ 2) * Real.log (1 + (ωmax - ω0) ^ 2 / Γ ^ 2))))) ∧
    (∀ ωUV : ℝ, ω0 ≤ ωUV → Tendsto (ratio (fpWeightFB ω0 ωUV)) atTop
      (nhds (A * Real.log (ωUV / ω0)))) ∧
    ∀ a ωUV : ℝ, 0 < a → ω0 ≤ ωUV → Tendsto (ratio (fpWeightGH ω0 a ωUV)) atTop
      (nhds (A / 2 * (a ^ 2 / ω0 ^ 2) * Real.log ((ωUV ^ 2 + a ^ 2) / (ω0 ^ 2 + a ^ 2)))) := by
  sorry

/-- **Proposition 3.4(i), Channels A and B, Grote--Hynes rates.** For any finite set of modes of one
longitudinal branch of the planar cavity, with lower edge `ω₀`, below the cutoff, with
`λ_k² = ρ/(ε₀ n_r² N)`, `N = ρ L² L_z`, damping rates between `γ_min > 0` and `γ_max`, a reacting
unit of `N_TS` concerted dipoles with a profile `|u_k(r_C)| ≤ u_max`, any passive spectators and any
passive matter bath, and given positive roots `l₀` and `l_GH` of the root equations without and with
the cavity, the relative reduction of the transmission coefficient is at most
`N_TS · C · M_eff[W_FB]/N` with `C = (1 + γ_max/l₀) μ₀² ρ u_max² / (m₀ ε₀ n_r² ω₀²)`. Here `l₀` is
the root of the bare problem without the cavity. So `C` is the same for every mirror area, every `M`
and every `N_TS` as long as these parameters are fixed. By `closed_form_limits` the last factor
tends to `η_FB(ω_UV)` as the mirror area grows, for `ω_UV ≥ ω₀`. Passive means here: `χ_j(λ) ≥ 0`
and non-increasing, and `λ K_mat(λ)` non-decreasing, for `λ > 0`. -/
theorem dark_grote_hynes_scaling {M J : ℕ}
    (ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max ω_ts l0 lGH : ℝ) (N_TS : ℕ)
    (hω0 : 0 < ω0) (hc : 0 < c) (hnr : 0 < nr) (hL : 0 < L) (hLz : 0 < Lz) (hρ : 0 < ρ)
    (hε : 0 < ε0) (hm0 : 0 < m0) (hγ : 0 < γ_min) (hγ' : γ_min ≤ γ_max) (hTS : 0 < N_TS)
    (hω_ts : 0 < ω_ts) (hl0 : 0 < l0) (hlGH : 0 < lGH)
    (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e)
    (hUV : ∀ k, planarFreq ω0 c nr L (e k).1 ≤ ωUV) (γ uC lam : Fin M → ℝ)
    (hγk : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (hu : ∀ k, |uC k| ≤ u_max)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ → ℝ) (hχ : ∀ j l, 0 < l → 0 ≤ χ j l)
    (hχ' : ∀ j l1 l2, 0 < l1 → l1 ≤ l2 → χ j l2 ≤ χ j l1) (K_mat : ℝ → ℝ)
    (hK : ∀ l1 l2, 0 < l1 → l1 ≤ l2 → l1 * K_mat l1 ≤ l2 * K_mat l2)
    (hroot0 : l0 ^ 2 + l0 * K_mat l0 = ω_ts ^ 2) :
    let ω : Fin M → ℝ := fun k => planarFreq ω0 c nr L (e k).1
    let N : ℝ := ρ * L ^ 2 * Lz
    let v : Fin M → ℝ := fun k => Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (uC k * (N_TS * μ0))
    let MC : ℝ := N_TS * m0
    let B : ℝ := μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)
    let κ0 := l0 / ω_ts
    let κGH := lGH / ω_ts
    lGH ^ 2 + lGH * K_mat lGH + lGH * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ lGH)
        (spectatorLambdaReal lam u fun j => χ j lGH) lGH = ω_ts ^ 2 →
      0 ≤ (κ0 - κGH) / κ0 ∧
        (κ0 - κGH) / κ0 ≤ N_TS * (B * (1 + γ_max / l0)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) := by
  sorry

/-- **Proposition 3.4(i), Channels A and B, bare-separatrix dissipation.** The same scaling for the
dissipation functional of Eq. (16), for modes, couplings and a reacting unit as there, damping rates
between `γ_min > 0` and `γ_max`, any passive spectators with measurable response, and a fixed
distance `q0` from the barrier top to either well, in the unit-mass coordinate. The wells are at
`±q0`, so their separation is `2 q0`. If this distance is fixed in the unscaled coordinate instead,
`q0²` carries another factor `N_TS`. -/
theorem dark_dissipation_scaling {M J : ℕ}
    (ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max q0 ω_b : ℝ) (N_TS : ℕ)
    (hω0 : 0 < ω0) (hc : 0 < c) (hnr : 0 < nr) (hL : 0 < L) (hLz : 0 < Lz) (hρ : 0 < ρ)
    (hε : 0 < ε0) (hm0 : 0 < m0) (hγ : 0 < γ_min) (hγ' : γ_min ≤ γ_max) (hTS : 0 < N_TS)
    (hωb : 0 < ω_b)
    (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e)
    (hUV : ∀ k, planarFreq ω0 c nr L (e k).1 ≤ ωUV) (γ uC lam : Fin M → ℝ)
    (hγk : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (hu : ∀ k, |uC k| ≤ u_max)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ → ℂ) (hχ : ∀ j, Measurable (χ j))
    (hpassive : ∀ j w, 0 < w → 0 ≤ w * (χ j w).im) :
    let ω : Fin M → ℝ := fun k => planarFreq ω0 c nr L (e k).1
    let N : ℝ := ρ * L ^ 2 * Lz
    let v : Fin M → ℝ := fun k => Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (uC k * (N_TS * μ0))
    let B : ℝ := μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)
    0 ≤ separatrixDissipation q0 ω_b (N_TS * m0) ω γ lam v u χ ∧
      separatrixDissipation q0 ω_b (N_TS * m0) ω γ lam v u χ ≤
        q0 ^ 2 * (N_TS * (B * (4 / 3 * ω_b * γ_max + 28 / 15 * ω_b ^ 3 / γ_min)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N)) := by
  sorry

end

section

open scoped BigOperators
open MeasureTheory Filter

/-- **Proposition 3.4(i), continuous imaginary time.** The fluctuation hypothesis alone gives no
`O(ω_k⁻²)` tail. For every `C > 0` and every constant `K` there is a system of one molecule with a
linear dipole (one mode in the proof) and a rotation-invariant matter loop law whose equal-time
dipole fluctuation equals `C` and whose weighted Matsubara sum exceeds `K/ω²`. -/
theorem no_uniform_matsubara_tail (β hbar : ℝ) (hβ : 0 < β) (hħ : 0 < hbar)
    [Fact (0 < β * hbar)] (C : ℝ) (hC : 0 < C) (K : ℝ) :
    ∃ (S : PFSystem) (_ : S.IsPhysical) (k : Fin S.M) (X : S.MatterLoops β hbar), S.N = 1 ∧
      (∀ x x' : S.Conf, S.dip k (x + x') = S.dip k x + S.dip k x') ∧
      (∀ t, Integrable (fun w => X.dipPath k w t ^ 2) X.law ∧
        ∫ w, X.dipPath k w t ^ 2 ∂X.law = C) ∧
      K / S.ω k ^ 2 < ∑' n : {n : ℤ // n ≠ 0},
        S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law := by
  sorry

/-- **Proposition 3.4(ii), quantum second moment of an uncoupled mode.** For a lossless mode, the
average of `q²` over the free cavity loop measure and over imaginary time is `ħ/(2ω) coth(βħω/2)`. -/
theorem quantum_second_moment (S : PFSystem) (hS : S.IsPhysical) (β hbar : ℝ) (hβ : 0 < β)
    (hħ : 0 < hbar) [Fact (0 < β * hbar)] (Y : S.CavityLoops β hbar) (k : Fin S.M)
    (hγ : ∀ ν, S.γhat k ν = 0) :
    ∫ w, (∫ t, Y.path k w t ^ 2 ∂AddCircle.haarAddCircle) ∂Y.law =
      hbar / (2 * S.ω k) *
        (Real.cosh (β * hbar * S.ω k / 2) / Real.sinh (β * hbar * S.ω k / 2)) := by
  sorry

end

section

open scoped BigOperators Matrix
open MeasureTheory

/-- For a symmetric interaction `K_int`, every initial condition has exactly one trajectory, and the
full energy is conserved. -/
theorem harmonic_flow (H : HarmonicPF) (hK : H.Kint.IsSymm) :
    (∀ z0 : H.Phase, ∃! z : ℝ → H.Phase, H.IsTrajectory z ∧ z 0 = z0) ∧
      ∀ z : ℝ → H.Phase, H.IsTrajectory z → ∀ t, H.energy (z t) = H.energy (z 0) := by
  sorry

/-- **Proposition 3.4(ii), single-donor bound in the isolated harmonic system.** All frequencies are
positive, and the symmetric interaction obeys `xᵀ K_int x ≥ -κ ∑_i Ω_i² x_i²` with `0 ≤ κ < 1`. The
system starts in thermal equilibrium at inverse temperature `β` (first statement) or at rest at zero
temperature (second statement). A displacement `d` of the coordinate and momentum of the donor alone
injects the work `W_inj`. In the first statement `W_inj` and all energies are thermal averages. At
every later time the excess of the bare energy `p_i²/2 + Ω_i² x_i²/2` of each acceptor is
nonnegative and the excesses of all acceptors sum to at most `W_inj/(1-κ)`. Their average is
therefore at most `W_inj/((1-κ)(N-1))`. For a positive semidefinite interaction `κ` may be chosen as
`0`, and the bound is then `W_inj/(N-1)`. -/
theorem single_donor_bound (H : HarmonicPF) {κ : ℝ} (hH : H.IsPhysical κ) (hN : 2 ≤ H.N) (donor : Fin H.N)
    (a b : ℝ) (Φ : ℝ → H.Phase → H.Phase)
    (hΦ : ∀ z0, H.IsTrajectory (fun t => Φ t z0) ∧ Φ 0 z0 = z0) :
    let d : H.Phase := ((Pi.single donor a, Pi.single donor b), (0, 0))
    (∀ β : ℝ, 0 < β →
      let G := gibbsMeasure β H.energy
      let ρ := (G Set.univ)⁻¹ • G
      let avg : (H.Phase → ℝ) → ℝ := fun f => ∫ z, f z ∂ρ
      let W := avg (fun z => H.energy (z + d)) - avg H.energy
      IsProbabilityMeasure ρ ∧ Integrable H.energy ρ ∧
        ∀ t, (∀ i, Integrable (fun z => H.molEnergy i (Φ t (z + d))) ρ ∧
            0 ≤ avg (fun z => H.molEnergy i (Φ t (z + d))) - avg (H.molEnergy i)) ∧
          1 / ((H.N : ℝ) - 1) * ∑ i ∈ Finset.univ.erase donor,
            (avg (fun z => H.molEnergy i (Φ t (z + d))) - avg (H.molEnergy i)) ≤
              W / ((1 - κ) * ((H.N : ℝ) - 1))) ∧
      ∀ t, 1 / ((H.N : ℝ) - 1) * ∑ i ∈ Finset.univ.erase donor, H.molEnergy i (Φ t d) ≤
        H.energy d / ((1 - κ) * ((H.N : ℝ) - 1)) := by
  sorry

/-- **Proposition 3.4(ii), block-Hadamard example.** Let `U = [H, H]` with `H Hᵀ = M 1`, equal
molecular frequencies, equal mode frequencies, `λ² = α/N` with `α > 0` and no direct interaction,
and let the system start at rest. Then a momentum kick of the donor concentrates energy in its
single paired acceptor. That acceptor reaches an energy `e > 0` at a time `t₀`, where `e` and `t₀`
do not depend on `M`, while all other acceptors stay at zero energy forever. The average over the
acceptors is nevertheless `O(1/N)` by the bound above. -/
theorem block_hadamard_pairing (Ω ω α p0 : ℝ) (hΩ : 0 < Ω) (hω : 0 < ω) (hα : 0 < α) (hp : p0 ≠ 0) :
    ∃ e > 0, ∃ t0 > 0, ∀ (M : ℕ) (Had : Matrix (Fin M) (Fin M) ℝ),
      Had * Hadᵀ = (M : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) →
      ∀ (i : Fin M) (z : ℝ → (blockHadamard M Had Ω ω α).Phase),
        (blockHadamard M Had Ω ω α).IsTrajectory z →
        z 0 = ((0, Pi.single (Fin.castAdd M i) p0), (0, 0)) →
        (blockHadamard M Had Ω ω α).molEnergy (Fin.natAdd M i) (z t0) = e ∧
          ∀ t j, j ≠ Fin.castAdd M i → j ≠ Fin.natAdd M i →
            (blockHadamard M Had Ω ω α).molEnergy j (z t) = 0 := by
  sorry

end

section

open scoped BigOperators
open MeasureTheory

/-- **Proposition 3.4(ii), steady-state energy balance and heating bounds.** `n` molecular coordinates
with friction `γ_m` at temperature `T_mol` and `M` cavity modes with friction `γ_c` at `T_cav` move in
a `C²` potential `U` with bounded sublevel sets. Let `ρ` be a stationary
probability law, meaning `∫ L f dρ = 0` for every compactly supported `C²` test function `f`, with
finite kinetic second moments. With the kinetic temperatures `k_B T_i = ⟨p_i²/m_i⟩` and
`k_B T_{c,k} = ⟨p_{c,k}²⟩`, the exact energy balance holds, and the average heating of the `n` coordinates is at most
`(M γ_c)/(n γ_m) T_cav`, and at most `(M γ_c)/(n γ_m) (T_cav - T_mol)` when all `T_{c,k} ≥ T_mol`. -/
theorem steady_state_balance {n M : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (U : (Fin n ⊕ Fin M → ℝ) → ℝ) (hU : ContDiff ℝ 2 U)
    (hcoer : ∀ R : ℝ, Bornology.IsBounded {x | U x ≤ R})
    (γ_m γ_c kB T_mol T_cav : ℝ) (hγm : 0 < γ_m) (hγc : 0 ≤ γ_c) (hkB : 0 < kB)
    (hTm : 0 ≤ T_mol) (hTc : 0 ≤ T_cav)
    (ρ : Measure ((Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ))) [IsProbabilityMeasure ρ]
    (hstat : ∀ f : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ, ContDiff ℝ 2 f →
      HasCompactSupport f → ∫ z, langevinGenerator m U γ_m γ_c kB T_mol T_cav f z ∂ρ = 0)
    (hmom : ∀ a, Integrable (fun z => z.2 a ^ 2) ρ) :
    let T : Fin n → ℝ := fun i => (∫ z, z.2 (Sum.inl i) ^ 2 / m i ∂ρ) / kB
    let Tc : Fin M → ℝ := fun k => (∫ z, z.2 (Sum.inr k) ^ 2 ∂ρ) / kB
    ∑ i, γ_m * kB * (T i - T_mol) = ∑ k, γ_c * kB * (T_cav - Tc k) ∧
      (1 / (n : ℝ)) * ∑ i, (T i - T_mol) ≤ M * γ_c / (n * γ_m) * T_cav ∧
      ((∀ k, T_mol ≤ Tc k) →
        (1 / (n : ℝ)) * ∑ i, (T i - T_mol) ≤ M * γ_c / (n * γ_m) * (T_cav - T_mol)) := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory PFSystem

/-- **Theorem 3.1(c), cavity-only coupling in continuous imaginary time.** Let the bare matter law
have the Feynman--Kac form `dμ = c e^{-β ∫ V(x(t)) dt} dW`, where under the reference measure `W`
the pair of the paths of `C` and of the environment has a product measure. If `V = V_C + V_env` with
continuous `V_C`, `V_env` that depend on the coordinates of `C` and of the environment only, then
both paths are independent under `μ`. -/
theorem cavityOnlyCoupling_of_feynmanKac {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N)) {VC VE : S.Conf → ℝ} (hVC : Continuous VC)
    (hVE : Continuous VE) (hC : DependsOn VC (C : Set (Fin S.N)))
    (hE : DependsOn VE ((C : Set (Fin S.N))ᶜ)) (hV : ∀ x, S.V x = VC x + VE x) (W : Measure X.Ω)
    (WC : Measure ((i : {i : Fin S.N // i ∈ C}) → AddCircle (β * hbar) → Fin (S.d i) → ℝ))
    (WE : Measure ((i : {i : Fin S.N // i ∈ Cᶜ}) → AddCircle (β * hbar) → Fin (S.d i) → ℝ))
    [SFinite WC] [SFinite WE]
    (hW : W.map (fun w => (X.pathOn C w, X.pathOn Cᶜ w)) = WC.prod WE)
    (c : ℝ≥0∞) (hlaw : X.law = c • W.withDensity fun w =>
      ENNReal.ofReal (Real.exp (-β * ∫ t, S.V (X.path w t) ∂AddCircle.haarAddCircle))) :
    X.CavityOnlyCoupling C := by
  sorry

end

section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

-- `ℝ` has its norm structure on two equal paths. In this section Lean takes the same one as in the library.
attribute [-instance] InnerProductSpace.toNormedSpace

/-- **Section 4.3, zero-DSE lower bound for the susceptibility.** Let `μ₀(0,∞) = 1/2`,
`∫_{q>0} q dμ₀ = a/2`, and let `Z_t = E_0[exp(t D²/N)]` with `D = ∑ q_i` be finite for all `t ≥ 0`.
Then `ln Z_t` is convex on `t ≥ 0`, its derivative at `t > 0` is `χ_D(t) = E_t[D²]/N`, and
`χ_D(Ω_R²/2) ≥ max(0, N (a² - 2 ln 2 / Ω_R²))`. -/
theorem zero_dse_susceptibility_bound (N : ℕ) (hN : 0 < N) (μ0 : Measure ℝ)
    [IsProbabilityMeasure μ0] (a ΩR : ℝ) (hΩ : 0 < ΩR)
    (hhalf : μ0 (Set.Ioi (0 : ℝ)) = ENNReal.ofReal (1 / 2 : ℝ))
    (ha : (∫ q in Set.Ioi (0 : ℝ), q ∂μ0) = a / 2)
    (hq : IntegrableOn (fun q : ℝ => q) (Set.Ioi (0 : ℝ)) μ0)
    (hZ : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x : Fin N → ℝ => Real.exp (t * (∑ i, x i) ^ 2 / (N : ℝ)))
        (Measure.pi fun _ : Fin N => μ0)) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ => μ0
    let Z : ℝ → ℝ := fun t => ∫ x, Real.exp (t * (∑ i, x i) ^ 2 / (N : ℝ)) ∂P
    let χ : ℝ → ℝ := fun t =>
      (∫ x, (∑ i, x i) ^ 2 / (N : ℝ) * Real.exp (t * (∑ i, x i) ^ 2 / (N : ℝ)) ∂P) / Z t
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => Real.log (Z t)) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun s => Real.log (Z s)) (χ t) t) ∧
      max 0 ((N : ℝ) * (a ^ 2 - 2 * Real.log 2 / ΩR ^ 2)) ≤ χ (ΩR ^ 2 / 2) := by
  sorry

end

section

open scoped BigOperators ENNReal
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- **Section 4.3, first absolute moment.** In the full equilibrium of `P` beads the centroid of the shifted cavity displacement
`q_k + (λ_k/ω_k) M_k` has the first absolute moment `√(2/π) / (ω_k √β)` of its Gaussian law. -/
theorem bead_shifted_centroid_first_moment (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M) :
    Integrable (fun z => |(P : ℝ)⁻¹ * ∑ s, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s))|) (S.pfLaw β hbar P) ∧
      ∫ z, |(P : ℝ)⁻¹ * ∑ s, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s))| ∂S.pfLaw β hbar P =
        Real.sqrt (2 / Real.pi) / (S.ω k * Real.sqrt β) := by
  sorry

/-- **Section 4.3, reverse triangle bound in equilibrium.** Let `λ_k = Ω_R/√N`, let `m_c` be the mean of `|q̄_k|/√N` and `m_D` the
mean of the absolute centroid polarization per molecule, both in the full equilibrium of `P` beads. If the dipoles are integrable,
then `|m_c - (Ω_R/ω_k) m_D| ≤ √(2/π) / (ω_k √(β N))`. Without dipole self-energy, `hZ` and `hint` refer to the changed potential,
not to the bare matter. -/
theorem bead_shifted_field_reverse_triangle (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M)
    (hint : ∀ s, Integrable (fun x => S.dip k (x s)) (S.matterLaw β hbar P))
    (hN : 0 < S.N) {ΩR : ℝ} (hΩ : 0 ≤ ΩR) (hlam : S.lam k = ΩR / Real.sqrt (S.N : ℝ)) :
    |(∫ z, |(P : ℝ)⁻¹ * ∑ s, z.2 s k| ∂S.pfLaw β hbar P) / Real.sqrt (S.N : ℝ) -
        ΩR / S.ω k * ∫ z, |S.centroidPolarization P k z.1| ∂S.pfLaw β hbar P| ≤
      Real.sqrt (2 / Real.pi) / (S.ω k * Real.sqrt (β * (S.N : ℝ))) := by
  sorry

end

end OpticalCavityChemistryParadox
