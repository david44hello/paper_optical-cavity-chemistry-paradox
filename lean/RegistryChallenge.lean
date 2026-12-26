-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-! # Optical-cavity chemistry: definitions and compared statements

Principal conclusions of Theorem 3.1, Theorem 3.3 and Proposition 3.4 of *Optical-Cavity Chemistry Paradox
Resolved* (doi:10.5281/zenodo.25519898) for the multimode Pauli--Fierz Hamiltonian with explicit baths, its
ring polymer and its loops in continuous imaginary time, the equations of motion behind the memory kernel,
harmonic clusters and the modes of a planar cavity. Every hypothesis is visible in the statement or in the
structures that it names. The proofs are in the library, which `RegistrySolution.lean` imports. -/

@[expose] public section
namespace OpticalCavityChemistryParadox
open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Scalar formulas (`Defs/Core.lean`) -/
/-- A finite linear Caldeira--Leggett bath coupled to one cavity mode, as in Eq. (1). -/
structure CavityBathMode where
  /-- Number of harmonic bath oscillators coupled to this cavity mode. -/ B : ℕ
  /-- Bath oscillator masses `m_{k,α}`. -/ m : Fin B → ℝ
  /-- Bath oscillator frequencies `ω_{k,α}`. -/ ω : Fin B → ℝ
  /-- Linear bath--cavity coupling coefficients `c_{k,α}`. -/ c : Fin B → ℝ
/-- Positive bath masses and frequencies. -/
def CavityBathMode.IsPhysical (b : CavityBathMode) : Prop :=
  (∀ α : Fin b.B, 0 < b.m α) ∧ (∀ α : Fin b.B, 0 < b.ω α)
/-- Caldeira--Leggett bath Hamiltonian with exact static counterterm for one mode. -/
noncomputable def bathHamiltonian (b : CavityBathMode) (qc : ℝ) (y py : Fin b.B → ℝ) : ℝ :=
  ∑ α : Fin b.B, (py α ^ 2 / (2 * b.m α) +
      (1 / 2 : ℝ) * b.m α * b.ω α ^ 2 * (y α - b.c α / (b.m α * b.ω α ^ 2) * qc) ^ 2)
/-- Single-mode Pauli--Fierz dipole-gauge cavity Hamiltonian with full dipole self-energy. -/
noncomputable def cavityModeHamiltonian (ω lam M_k qc pc : ℝ) : ℝ :=
  pc ^ 2 / 2 + ω ^ 2 / 2 * (qc + (lam / ω) * M_k) ^ 2
/-- Matsubara cavity-screening weight `w_k(ν)` of Eq. (6). -/
noncomputable def matsubaraWeight (ω γ ν : ℝ) : ℝ := (ν ^ 2 + |ν| * γ) / (ω ^ 2 + ν ^ 2 + |ν| * γ)
/-- Finite-`P` ring-polymer Matsubara frequency `ν̃_n = (2P/(βℏ)) sin(π n / P)`. -/
noncomputable def ringPolymerFreq (P : ℕ) (β hbar : ℝ) (n : ℕ) : ℝ :=
  (2 * (P : ℝ) / (β * hbar)) * Real.sin (Real.pi * (n : ℝ) / (P : ℝ))
/-- Quadratic Matsubara cavity action `S_{cav}^{(k,n)}(q, M)` with the bath integrated out. -/
noncomputable def cavityMatsubaraAction (β hbar ω γ lam ν : ℝ) (q M : ℂ) : ℝ :=
  (β * hbar / 2) *
    ((ν ^ 2 + |ν| * γ + ω ^ 2) * ‖q‖ ^ 2 + 2 * ω * lam * (star q * M).re + lam ^ 2 * ‖M‖ ^ 2)
/-- Discrete Fourier coefficient `M^{(n)} = P⁻¹ ∑_s e^{2π i n s / P} f(s)` of a path of `P` beads. -/
noncomputable def dftCoeff {P : ℕ} (f : Fin P → ℝ) (n : Fin P) : ℂ :=
  ((P : ℂ)⁻¹) * ∑ s : Fin P,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (P : ℂ)) * (f s : ℂ)
/-- Scalar cavity propagator `𝒟_k(z) = (z² + z γ_{c,k}) / (z² + z γ_{c,k} + ω_k²)` in ℂ. -/
noncomputable def cavityDysonScalar (ω γ : ℝ) (z : ℂ) : ℂ :=
  (z ^ 2 + z * (γ : ℂ)) / (z ^ 2 + z * (γ : ℂ) + (ω : ℂ) ^ 2)
/-- Diagonal cavity propagator matrix `D(z) = diag(𝒟_k(z))`. -/
noncomputable def cavityDysonDiag {M : ℕ} (ω γ : Fin M → ℝ) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (fun k => cavityDysonScalar (ω k) (γ k) z)
/-- Susceptibility matrix `Λ_{k k'}(z) = λ_k λ_{k'} ∑_{j ∉ C} u_k(r_j) u_{k'}(r_j) χ_j(z)`. -/
noncomputable def spectatorLambda {M Nspec : ℕ} (lam : Fin M → ℝ)
    (u : Fin M → Fin Nspec → ℝ) (χ : Fin Nspec → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun k k' =>
    (lam k : ℂ) * (lam k' : ℂ) * ∑ j : Fin Nspec, (u k j : ℂ) * (u k' j : ℂ) * χ j
/-- Exact `M × M` Matrix Dyson dressed cavity memory kernel `K̂_{cav,eff}^{(C)}(z)` of Eq. (12). -/
noncomputable def matrixDysonKernel {M : ℕ} (MC : ℝ) (v : Fin M → ℝ)
    (D Λ : Matrix (Fin M) (Fin M) ℂ) (z : ℂ) : ℂ :=
  (z * (MC : ℂ))⁻¹ * ((fun k => (v k : ℂ)) ⬝ᵥ ((1 + D * Λ)⁻¹ * D).mulVec (fun k => (v k : ℂ)))
/-- Positive real-axis cavity propagator `𝒟_k(λ)` for Grote--Hynes analysis. -/
noncomputable def cavityDysonScalarReal (ω γ l : ℝ) : ℝ :=
  (l ^ 2 + l * γ) / (l ^ 2 + l * γ + ω ^ 2)
/-- `D(λ)` on the positive real axis. -/
noncomputable def cavityDysonDiagReal {M : ℕ} (ω γ : Fin M → ℝ) (l : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun k => cavityDysonScalarReal (ω k) (γ k) l)
/-- Positive real-axis spectator susceptibility matrix `Λ(λ)`. -/
noncomputable def spectatorLambdaReal {M Nspec : ℕ} (lam : Fin M → ℝ)
    (u : Fin M → Fin Nspec → ℝ) (χ : Fin Nspec → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun k k' => lam k * lam k' * ∑ j : Fin Nspec, u k j * u k' j * χ j
/-- Positive real-axis Matrix Dyson cavity memory kernel `K̂_{cav,eff}^{(C)}(λ)`. -/
noncomputable def matrixDysonKernelReal {M : ℕ} (MC : ℝ) (v : Fin M → ℝ)
    (D Λ : Matrix (Fin M) (Fin M) ℝ) (l : ℝ) : ℝ :=
  (l * MC)⁻¹ * (v ⬝ᵥ ((1 + D * Λ)⁻¹ * D).mulVec v)
/-- Planar 3D Fabry--Pérot dispersion `ω(k_∥) = √(ω_0² + (c / n_r)² k_∥²)`. -/
noncomputable def fpDispersion (ω0 c_light nr k_sq : ℝ) : ℝ :=
  Real.sqrt (ω0 ^ 2 + (c_light / nr) ^ 2 * k_sq)
/-- Resonant top-hat window `W_box(ω) = 1_{[ω_0, ω_0 + Δω]}`. -/
noncomputable def fpWeightBox (ω0 Δω ω : ℝ) : ℝ := if ω0 ≤ ω ∧ ω ≤ ω0 + Δω then 1 else 0
/-- UV-cutoff Lorentzian window `W_Lor(ω) = Γ² / ((ω - ω_0)² + Γ²) · 1_{[ω_0, ω_max]}`. -/
noncomputable def fpWeightLor (ω0 Γ ωmax ω : ℝ) : ℝ :=
  if ω0 ≤ ω ∧ ω ≤ ωmax then Γ ^ 2 / ((ω - ω0) ^ 2 + Γ ^ 2) else 0
/-- Full-band `ω^{-2}` window `W_FB(ω) = (ω_0 / ω)² · 1_{[ω_0, ω_UV]}`. -/
noncomputable def fpWeightFB (ω0 ωUV ω : ℝ) : ℝ := if ω0 ≤ ω ∧ ω ≤ ωUV then (ω0 / ω) ^ 2 else 0
/-- Grote--Hynes full-band window `W_GH(ω) = a² / (ω² + a²) · 1_{[ω_0, ω_UV]}`. -/
noncomputable def fpWeightGH (ω0 a ωUV ω : ℝ) : ℝ :=
  if ω0 ≤ ω ∧ ω ≤ ωUV then a ^ 2 / (ω ^ 2 + a ^ 2) else 0

/-! ## The Pauli--Fierz system of Section 2 and its ring polymer (`Defs/System.lean`) -/
/-- Unnormalized Gibbs measure `e^{-β H} dz` on a phase space. -/
noncomputable def gibbsMeasure {E : Type*} [MeasureSpace E] (β : ℝ) (H : E → ℝ) : Measure E :=
  volume.withDensity fun z => ENNReal.ofReal (Real.exp (-β * H z))
/-- Free energy `F = -β⁻¹ ln Z`. -/
noncomputable def freeEnergy (β : ℝ) (Z : ℝ≥0∞) : ℝ := -(1 / β) * Real.log Z.toReal
/-- The data of the untruncated nuclear Pauli--Fierz model, Eqs. (1)--(2): `N` molecules, where `i` has `d i`
nuclear coordinates, and `M` cavity modes. Positions `r_i` enter only through `u k i = u_k(r_i)`. -/
structure PFSystem where
  /-- Number of molecules. -/ N : ℕ
  /-- Number of cavity modes. -/ M : ℕ
  /-- Number of nuclear coordinates of molecule `i`. -/ d : Fin N → ℕ
  /-- Nuclear masses. -/ mass : (i : Fin N) → Fin (d i) → ℝ
  /-- Potential energy of molecule `i` (arbitrary, molecules may differ). -/
  Vmol : (i : Fin N) → (Fin (d i) → ℝ) → ℝ
  /-- Intermolecular interaction `V_int(x_1, …, x_N)`. -/ Vint : ((i : Fin N) → Fin (d i) → ℝ) → ℝ
  /-- Mode profile `u_k(r_i)`. -/ u : Fin M → Fin N → ℝ
  /-- Projected molecular dipole `μ_{i,k}(x_i)`. -/
  dipole : (i : Fin N) → Fin M → (Fin (d i) → ℝ) → ℝ
  /-- Cavity frequencies `ω_k`. -/ ω : Fin M → ℝ
  /-- Mode-volume couplings `λ_k`. -/ lam : Fin M → ℝ
  /-- Matsubara damping kernel `γ̂_{c,k}(ν)` of the bath of mode `k`. -/ γhat : Fin M → ℝ → ℝ
namespace PFSystem
variable (S : PFSystem)
/-- Nuclear configurations `x = (x_1, …, x_N)`. -/
abbrev Conf : Type := (i : Fin S.N) → Fin (S.d i) → ℝ
/-- Potential part of `H_mat`, Eq. (2): `∑ V_{mol,i}(x_i) + V_int(x)`. -/
noncomputable def V (x : S.Conf) : ℝ := (∑ i, S.Vmol i (x i)) + S.Vint x
/-- Collective dipole `M_k(x) = ∑_i u_k(r_i) μ_{i,k}(x_i)`, Eq. (2). -/
noncomputable def dip (k : Fin S.M) (x : S.Conf) : ℝ := ∑ i, S.u k i * S.dipole i k (x i)
/-- Section 2: positive masses and frequencies, nonnegative couplings and damping, measurability. -/
structure IsPhysical : Prop where
  mass_pos : ∀ i a, 0 < S.mass i a
  ω_pos : ∀ k, 0 < S.ω k
  lam_nonneg : ∀ k, 0 ≤ S.lam k
  γhat_nonneg : ∀ k ν, 0 ≤ ν → 0 ≤ S.γhat k ν
  measurable_V : Measurable S.V
  measurable_dip : ∀ k, Measurable (S.dip k)
/-- Collective scaling, Eq. (3): `λ_k² = α_k / N` with `0 ≤ α_k ≤ α_max`. -/
structure HasScaling (α : Fin S.M → ℝ) (α_max : ℝ) : Prop where
  N_pos : 0 < S.N
  α_nonneg : ∀ k, 0 ≤ α k
  α_le : ∀ k, α k ≤ α_max
  lam_sq : ∀ k, S.lam k ^ 2 = α k / S.N
/-- Coordinates of explicit Caldeira--Leggett baths, one finite bath per cavity mode. -/
abbrev BathConf {M : ℕ} (bath : Fin M → CavityBathMode) : Type := (k : Fin M) → Fin (bath k).B → ℝ
/-- Matter phase space `(x, p)`. -/
abbrev MatterPhase : Type := S.Conf × S.Conf
/-- Cavity and bath phase space `((q_c, p_c), (y, p_y))`. -/
abbrev CavityPhase (bath : Fin S.M → CavityBathMode) : Type :=
  ((Fin S.M → ℝ) × (Fin S.M → ℝ)) × (BathConf bath × BathConf bath)
/-- `H_mat(x, p) = ∑_i H_{mol,i}(x_i, p_i) + V_int(x)`, Eq. (2), for arbitrary `H_{mol,i}`. -/
noncomputable def classicalHmat
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ) (z : S.MatterPhase) : ℝ :=
  (∑ i, Hmol i (z.1 i) (z.2 i)) + S.Vint z.1
/-- Cavity and bath energy at given dipoles `D_k`: the last two sums of Eq. (1). -/
noncomputable def classicalHcav (bath : Fin S.M → CavityBathMode) (D : Fin S.M → ℝ)
    (c : S.CavityPhase bath) : ℝ :=
  ∑ k, (cavityModeHamiltonian (S.ω k) (S.lam k) (D k) (c.1.1 k) (c.1.2 k) +
    bathHamiltonian (bath k) (c.1.1 k) (c.2.1 k) (c.2.2 k))
/-- The full classical Pauli--Fierz Hamiltonian, Eq. (1). -/
noncomputable def classicalHPF (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (bath : Fin S.M → CavityBathMode) (z : S.MatterPhase × S.CavityPhase bath) : ℝ :=
  S.classicalHmat Hmol z.1 + S.classicalHcav bath (fun k => S.dip k z.1.1) z.2
end PFSystem
section Beads
variable (β hbar : ℝ) (P : ℕ) [NeZero P]
/-- The instance behind the numeral `2`. Lean names it after the first definition that needs it in a
library file. Those names are repeated here, so that the definitions agree term by term. -/
local instance springExponent._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Spring exponent `(m P / (2 β ħ²)) ∑_s (z_{s+1} - z_s)²` of one coordinate, cyclic in `s`. -/
noncomputable def springExponent (m : ℝ) (z : Fin P → ℝ) : ℝ :=
  m * P / (2 * β * hbar ^ 2) * ∑ s, (z (s + 1) - z s) ^ 2
/-- Trotter prefactor `(m P / (2 π β ħ²))^{P/2}` of one coordinate of mass `m`. -/
noncomputable def beadPrefactor (m : ℝ) : ℝ :=
  (m * P / (2 * Real.pi * β * hbar ^ 2)) ^ ((P : ℝ) / 2)
/-- Matsubara damping kernel `γ̂(ν) = ∑_α c_α² ν / (m_α ω_α² (ω_α² + ν²))` of a finite bath. -/
noncomputable def bathKernel (b : CavityBathMode) (ν : ℝ) : ℝ :=
  ∑ a, b.c a ^ 2 * ν / (b.m a * b.ω a ^ 2 * (b.ω a ^ 2 + ν ^ 2))
namespace PFSystem
variable (S : PFSystem)
/-- Exponent `S_mat[x] / ħ` of the bare matter ring polymer. -/
noncomputable def matterExponent (x : Fin P → S.Conf) : ℝ :=
  (∑ i, ∑ a, springExponent β hbar P (S.mass i a) fun s => x s i a) + β / P * ∑ s, S.V (x s)
/-- Exponent `S_cav[q; D] / ħ` of the cavity beads at a given dipole path `D`, summed over modes and
Matsubara indices, with the baths integrated out into the damping kernels `γ̂_{c,k}`. -/
noncomputable def cavityExponent (D : Fin P → Fin S.M → ℝ) (q : Fin P → Fin S.M → ℝ) : ℝ :=
  ∑ k, ∑ n : Fin P, cavityMatsubaraAction β hbar (S.ω k)
    (S.γhat k (ringPolymerFreq P β hbar n)) (S.lam k) (ringPolymerFreq P β hbar n)
    (dftCoeff (fun s => q s k) n) (dftCoeff (fun s => D s k) n) / hbar
/-- Exponent of the cavity and explicit bath beads, read off directly from Eq. (1): all springs, the
potential `ω_k²/2 (q_k + (λ_k/ω_k) D_k)²` and the baths with counterterms. -/
noncomputable def cavityBathExponent (bath : Fin S.M → CavityBathMode)
    (D : Fin P → Fin S.M → ℝ) (q : Fin P → Fin S.M → ℝ) (y : Fin P → BathConf bath) : ℝ :=
  (∑ k, springExponent β hbar P 1 fun s => q s k) +
  (∑ k, ∑ a, springExponent β hbar P ((bath k).m a) fun s => y s k a) +
  β / P * ∑ s, ∑ k, (S.ω k ^ 2 / 2 * (q s k + S.lam k / S.ω k * D s k) ^ 2 +
    ∑ a, (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 *
      (y s k a - (bath k).c a / ((bath k).m a * (bath k).ω a ^ 2) * q s k) ^ 2)
/-- The dipole path `s ↦ M_k(x_s)` of a matter path. -/
noncomputable def dipPath (x : Fin P → S.Conf) : Fin P → Fin S.M → ℝ := fun s k => S.dip k (x s)
/-- Bare matter path measure (positive, unnormalized, with its Trotter prefactor). -/
noncomputable def matterMeasure : Measure (Fin P → S.Conf) :=
  ENNReal.ofReal (∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a)) •
    volume.withDensity fun x => ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x))
/-- Path measure of the full Pauli--Fierz ring polymer in the coordinates `(x, q_c)`. -/
noncomputable def pfMeasure : Measure ((Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) :=
  ENNReal.ofReal ((∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a)) *
      ∏ _k : Fin S.M, beadPrefactor β hbar P 1) •
    volume.withDensity fun z => ENNReal.ofReal
      (Real.exp (-(S.matterExponent β hbar P z.1 + S.cavityExponent β hbar P (S.dipPath P z.1) z.2)))
/-- Path measure of the free cavity beads (`D = 0`). -/
noncomputable def cavityFreeMeasure : Measure (Fin P → Fin S.M → ℝ) :=
  ENNReal.ofReal (∏ _k : Fin S.M, beadPrefactor β hbar P 1) •
    volume.withDensity fun q => ENNReal.ofReal (Real.exp (-S.cavityExponent β hbar P 0 q))
/-- Path measure of the full ring polymer with explicit bath beads, coordinates `((x, q_c), y)`. -/
noncomputable def pfBathMeasure (bath : Fin S.M → CavityBathMode) :
    Measure (((Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) × (Fin P → BathConf bath)) :=
  ENNReal.ofReal (((∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a)) *
      ∏ _k : Fin S.M, beadPrefactor β hbar P 1) *
      ∏ k, ∏ a, beadPrefactor β hbar P ((bath k).m a)) •
    volume.withDensity fun z => ENNReal.ofReal (Real.exp (-(S.matterExponent β hbar P z.1.1 +
        S.cavityBathExponent β hbar P bath (S.dipPath P z.1.1) z.1.2 z.2)))
/-- Partition function of the bare bath beads, independent of the matter, the cavity and `λ_k`. -/
noncomputable def ZbathFree {M : ℕ} (bath : Fin M → CavityBathMode) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ k, ∏ a, beadPrefactor β hbar P ((bath k).m a)) *
    ∫⁻ y : Fin P → BathConf bath, ENNReal.ofReal (Real.exp (-((∑ k, ∑ a,
      springExponent β hbar P ((bath k).m a) fun s => y s k a) +
        β / P * ∑ s, ∑ k, ∑ a, (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 * y s k a ^ 2)))
/-- `Z_{cav,free}` for `P` beads. -/
noncomputable def ZcavFree : ℝ≥0∞ := S.cavityFreeMeasure β hbar P Set.univ
/-- Matsubara component `M_k^{(n)}[x]` of a bead path. -/
noncomputable def dipMode (k : Fin S.M) (n : Fin P) (x : Fin P → S.Conf) : ℂ :=
  dftCoeff (fun s => S.dip k (x s)) n
/-- Matsubara weight `w_k(ν̃_n)` at bead index `n`. -/
noncomputable def beadWeight (k : Fin S.M) (n : Fin P) : ℝ :=
  matsubaraWeight (S.ω k) (S.γhat k (ringPolymerFreq P β hbar n)) (ringPolymerFreq P β hbar n)
/-- Effective action `ΔS_eff[x]` of Eq. (6) for `P` beads. The sum runs over `n ≠ 0`. -/
noncomputable def effectiveAction (x : Fin P → S.Conf) : ℝ :=
  β * hbar / 2 * ∑ k, S.lam k ^ 2 *
    ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n * ‖S.dipMode P k n x‖ ^ 2
/-- Dipole of the molecules in `C`: `M_{k,C}(x) = ∑_{i ∈ C} u_k(r_i) μ_{i,k}(x_i)`. -/
noncomputable def dipOn (C : Finset (Fin S.N)) (k : Fin S.M) (x : S.Conf) : ℝ :=
  ∑ i ∈ C, S.u k i * S.dipole i k (x i)
end PFSystem
end Beads

/-! ## Closed paths in continuous imaginary time (`Defs/Loops.lean`)

Averages over the circle of length `β ħ` use the normalized Haar measure. -/
section Loops
local instance matsubaraFreq._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Matsubara frequency `ν_n = 2 π n / (β ħ)` for `n ∈ ℤ`. -/
noncomputable def matsubaraFreq (β hbar : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / (β * hbar)
variable {T : ℝ} [Fact (0 < T)] in
/-- Matsubara coefficient `f^{(n)} = (β ħ)⁻¹ ∫_0^{βħ} e^{i ν_n τ} f(τ) dτ`. -/
noncomputable def matsubaraCoeff (f : AddCircle T → ℝ) (n : ℤ) : ℂ :=
  ∫ t : AddCircle T, (fourier n t : ℂ) * (f t : ℂ) ∂AddCircle.haarAddCircle
namespace PFSystem
variable (S : PFSystem) (β hbar : ℝ) [Fact (0 < β * hbar)]
/-- A realization of the bare matter Euclidean path measure: a probability space of continuous
closed paths `x(τ)`, with measure-preserving maps `rot a` that rotate imaginary time. The positive
path measure of `Tr e^{-β H_mat}` (Feynman--Kac) is of this kind. No other property is used. -/
structure MatterLoops where
  /-- Sample space of closed paths. -/ Ω : Type
  /-- Its σ-algebra. -/ mΩ : MeasurableSpace Ω
  /-- The normalized path measure. -/ law : @Measure Ω mΩ
  /-- It is a probability measure. -/ prob : @IsProbabilityMeasure Ω mΩ law
  /-- The path `τ ↦ x(τ)`. -/ path : Ω → AddCircle (β * hbar) → S.Conf
  continuous_path : ∀ w, Continuous (path w)
  measurable_path : ∀ t, @Measurable Ω S.Conf mΩ _ fun w => path w t
  /-- Rotation of imaginary time by `a`. -/ rot : AddCircle (β * hbar) → Ω → Ω
  measurePreserving_rot : ∀ a, @MeasurePreserving Ω Ω mΩ mΩ (rot a) law law
  path_rot : ∀ a w t, path (rot a w) t = path w (t + a)
attribute [instance] MatterLoops.mΩ MatterLoops.prob
attribute [-instance] matsubaraFreq._proof_1 in
/-- A realization of the free path measure of the damped cavity modes by random square-integrable closed paths
`q_k(τ)`. The laws are those of the smeared coordinates `∫ q_k f` with continuous `f`. For a physical system and
`β > 0`, each of them is a centered Gaussian with variance
`∑_n |f^{(n)}|² / (β (ν_n² + |ν_n| γ̂_k(|ν_n|) + ω_k²))`, and those of different modes are independent. Values on
a null set of times are not constrained. `loop_bath_identity` derives this law from explicit baths. -/
structure CavityLoops where
  /-- Sample space. -/ Ω : Type
  /-- Its σ-algebra. -/ mΩ : MeasurableSpace Ω
  /-- The normalized free cavity path measure. -/ law : @Measure Ω mΩ
  /-- It is a probability measure. -/ prob : @IsProbabilityMeasure Ω mΩ law
  /-- The path `τ ↦ q_k(τ)`. -/ path : Fin S.M → Ω → AddCircle (β * hbar) → ℝ
  measurable_path : ∀ k, @Measurable (Ω × AddCircle (β * hbar)) ℝ
    (@Prod.instMeasurableSpace _ _ mΩ _) _ fun z => path k z.1 z.2
  memLp_path : ∀ k w, MemLp (path k w) 2 AddCircle.haarAddCircle
  /-- Every smeared coordinate is a centered Gaussian with the free cavity covariance. -/
  gaussian : ∀ (k : Fin S.M) (f : C(AddCircle (β * hbar), ℝ)),
    @Measure.map Ω ℝ mΩ _ (fun w => ∫ t, path k w t * f t ∂AddCircle.haarAddCircle) law =
      gaussianReal 0 (Real.toNNReal (∑' n : ℤ, ‖matsubaraCoeff f n‖ ^ 2 /
        (β * (matsubaraFreq β hbar n ^ 2 +
          |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| + S.ω k ^ 2))))
  /-- The smeared coordinates of different cavity modes are independent. -/
  indep : ∀ f : Fin S.M → C(AddCircle (β * hbar), ℝ),
    @iIndepFun Ω (Fin S.M) mΩ (fun _ => ℝ) (fun _ => inferInstance)
      (fun k w => ∫ t, path k w t * f k t ∂AddCircle.haarAddCircle) law
attribute [instance] CavityLoops.mΩ CavityLoops.prob
variable {S β hbar}
/-- The dipole path `τ ↦ M_k(x(τ))`. -/
noncomputable def MatterLoops.dipPath (X : S.MatterLoops β hbar) (k : Fin S.M) (w : X.Ω)
    (t : AddCircle (β * hbar)) : ℝ := S.dip k (X.path w t)
/-- Exponent of the light--matter coupling along a pair of paths: `ω²/2 (q + (λ/ω) M)²` minus the
free potential `ω²/2 q²`, integrated over imaginary time and divided by `ħ`. -/
noncomputable def couplingExponent (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    (z : X.Ω × Q.Ω) : ℝ :=
  β * ∑ k, ∫ t, (S.ω k ^ 2 / 2 * (Q.path k z.2 t + S.lam k / S.ω k * X.dipPath k z.1 t) ^ 2 -
    S.ω k ^ 2 / 2 * Q.path k z.2 t ^ 2) ∂AddCircle.haarAddCircle
/-- Ratio `Z_PF / (Z_mat Z_{cav,free})` as a path integral over matter and cavity loops. -/
noncomputable def loopZRatio (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) : ℝ :=
  ∫ z, Real.exp (-couplingExponent X Q z) ∂(X.law.prod Q.law)
/-- The same ratio restricted to an event `E` of matter paths. -/
noncomputable def loopZRatioOn (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    (E : Set X.Ω) : ℝ :=
  ∫ z in E ×ˢ Set.univ, Real.exp (-couplingExponent X Q z) ∂(X.law.prod Q.law)
/-- Matsubara component `M_k^{(n)}[x]` of a matter loop. -/
noncomputable def MatterLoops.dipMode (X : S.MatterLoops β hbar) (k : Fin S.M) (n : ℤ)
    (w : X.Ω) : ℂ := matsubaraCoeff (X.dipPath k w) n
variable (S β hbar) in
/-- Matsubara weight `w_k(ν_n)`. -/
noncomputable def loopWeight (k : Fin S.M) (n : ℤ) : ℝ :=
  matsubaraWeight (S.ω k) (S.γhat k |matsubaraFreq β hbar n|) (matsubaraFreq β hbar n)
/-- Effective action `ΔS_eff[x]` of Eq. (6), summed over `n ≠ 0`. -/
noncomputable def loopEffectiveAction (X : S.MatterLoops β hbar) (w : X.Ω) : ℝ :=
  β * hbar / 2 * ∑ k, S.lam k ^ 2 *
    ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2
/-- Free-energy shift `ΔF_PF = -β⁻¹ ln (Z_PF / (Z_mat Z_{cav,free}))`. -/
noncomputable def loopΔF (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) : ℝ :=
  -(1 / β) * Real.log (loopZRatio X Q)
/-- Centroid polarization per molecule `M_k^{(0)}[x] / N` of a matter loop. -/
noncomputable def MatterLoops.centroidPolarization (X : S.MatterLoops β hbar) (k : Fin S.M)
    (w : X.Ω) : ℝ := (∫ t, X.dipPath k w t ∂AddCircle.haarAddCircle) / S.N
variable (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
/-- The paths of the molecules in `C`. -/
def MatterLoops.pathOn (w : X.Ω) :
    (i : {i : Fin S.N // i ∈ C}) → AddCircle (β * hbar) → Fin (S.d i) → ℝ :=
  fun i t => X.path w t i
/-- Cavity-only coupling: the paths of `C` and of the environment are independent under `X.law`. This is a
hypothesis, not derived from `S.Vint`. In the model it expresses `V_int(x_C, x_env) = 0`. -/
def MatterLoops.CavityOnlyCoupling : Prop := IndepFun (X.pathOn C) (X.pathOn Cᶜ) X.law
/-- `A_k^{(n)}` for the molecules in `C`, and `B_k^{(n)}` with `Cᶜ` in place of `C`. -/
noncomputable def loopScaledMode (k : Fin S.M) (n : ℤ) (w : X.Ω) : ℂ :=
  (Real.sqrt (β / 2 * S.lam k ^ 2 * S.loopWeight β hbar k n) : ℂ) *
    matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n
/-- `𝒜[x_C] = ∑_k ∑_{n ≠ 0} |A_k^{(n)}|²`. -/
noncomputable def loopQuadAction (w : X.Ω) : ℝ :=
  ∑ k, ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2
/-- `Re ∑_k ∑_{n ≠ 0} A_k^{(n)*} B_k^{(n)}`, with `A` from the loop `w` and `B` from `w'`. -/
noncomputable def loopCrossTerm (w w' : X.Ω) : ℝ :=
  ∑ k, ∑' n : {n : ℤ // n ≠ 0}, (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re
/-- Cavity-dressed environment average. -/
noncomputable def loopDressedEnv (f : X.Ω → ℝ) : ℝ :=
  (∫ w, Real.exp (-loopQuadAction X Cᶜ w) ∂X.law)⁻¹ *
    ∫ w, Real.exp (-loopQuadAction X Cᶜ w) * f w ∂X.law
/-- Sub-Gaussian tail bound for almost every reacting-unit loop. -/
def LoopSubGaussianEnv (Cenv : ℝ) : Prop :=
  ∀ᵐ w ∂X.law, loopDressedEnv X C (fun w' => Real.exp (-2 * loopCrossTerm X C w w')) ≤
    Real.exp (2 * Cenv * loopQuadAction X C w)
/-- The event that the centroid of the reaction coordinate `Q` lies in `I`. -/
def loopCentroidEvent (Q : S.Conf → ℝ) (I : Set ℝ) : Set X.Ω :=
  {w | ∫ t, Q (X.path w t) ∂AddCircle.haarAddCircle ∈ I}
/-- Conditional average `⟨f⟩_{mat | Q ∈ I}`. -/
noncomputable def loopCondAvg (Q : S.Conf → ℝ) (I : Set ℝ) (f : X.Ω → ℝ) : ℝ :=
  ∫ w, f w ∂(ProbabilityTheory.cond X.law (loopCentroidEvent X Q I))
/-- `Λ_Q(a) = β⁻¹ ln ⟨e^{a 𝒜}⟩_{mat | Q}`. -/
noncomputable def loopCondCumulant (Q : S.Conf → ℝ) (I : Set ℝ) (a : ℝ) : ℝ :=
  1 / β * Real.log (loopCondAvg X Q I fun w => Real.exp (a * loopQuadAction X C w))
/-- Barrier shift `ΔΔF‡`. Here `-β⁻¹ ln (loopZRatioOn E)` is `F_PF(E) - F_mat - F_{cav,free}` and
`-β⁻¹ ln (law E)` is `F_mat(E) - F_mat`. -/
noncomputable def loopBarrierShift (Y : S.CavityLoops β hbar) (Q : S.Conf → ℝ) (IR ITS : Set ℝ) :
    ℝ :=
  (-(1 / β) * Real.log (loopZRatioOn X Y (loopCentroidEvent X Q ITS)) -
      -(1 / β) * Real.log (loopZRatioOn X Y (loopCentroidEvent X Q IR))) -
    (-(1 / β) * Real.log (X.law.real (loopCentroidEvent X Q ITS)) -
      -(1 / β) * Real.log (X.law.real (loopCentroidEvent X Q IR)))
end PFSystem
end Loops

/-! ## Explicit baths in continuous imaginary time (`Defs/LoopBath.lean`) -/
namespace PFSystem
variable (S : PFSystem)
/-- The same system without damping. -/
abbrev undamped : PFSystem := { S with γhat := fun _ _ => 0 }
variable (β hbar : ℝ) [Fact (0 < β * hbar)] (bath : Fin S.M → CavityBathMode)
/-- A realization of the free path measure of the bath oscillators by random square-integrable closed paths
`y_{k,α}(τ)`. As in `CavityLoops`, the laws are those of the smeared coordinates `∫ y_{k,α} f`. For a physical
bath and `β > 0`, each of them is a centered Gaussian with variance `∑_n |f^{(n)}|² / (β m_α (ν_n² + ω_α²))`, and
those of different oscillators are independent. Values on a null set of times are not constrained. -/
structure BathLoops where
  /-- Sample space. -/ Ω : Type
  /-- Its σ-algebra. -/ mΩ : MeasurableSpace Ω
  /-- The normalized free bath path measure. -/ law : @Measure Ω mΩ
  /-- It is a probability measure. -/ prob : @IsProbabilityMeasure Ω mΩ law
  /-- The path `τ ↦ y_{k,α}(τ)`. -/
  path : (k : Fin S.M) → Fin (bath k).B → Ω → AddCircle (β * hbar) → ℝ
  measurable_path : ∀ k a, @Measurable (Ω × AddCircle (β * hbar)) ℝ
    (@Prod.instMeasurableSpace _ _ mΩ _) _ fun z => path k a z.1 z.2
  memLp_path : ∀ k a w, MemLp (path k a w) 2 AddCircle.haarAddCircle
  /-- Every smeared coordinate is a centered Gaussian with the free oscillator covariance. -/
  gaussian : ∀ (k : Fin S.M) (a : Fin (bath k).B) (f : C(AddCircle (β * hbar), ℝ)),
    @Measure.map Ω ℝ mΩ _ (fun w => ∫ t, path k a w t * f t ∂AddCircle.haarAddCircle) law =
      gaussianReal 0 (Real.toNNReal (∑' n : ℤ, ‖matsubaraCoeff f n‖ ^ 2 /
        (β * ((bath k).m a * (matsubaraFreq β hbar n ^ 2 + (bath k).ω a ^ 2)))))
  /-- The smeared coordinates of different bath oscillators are independent. -/
  indep : ∀ f : ((k : Fin S.M) × Fin (bath k).B) → C(AddCircle (β * hbar), ℝ),
    @iIndepFun Ω ((k : Fin S.M) × Fin (bath k).B) mΩ (fun _ => ℝ) (fun _ => inferInstance)
      (fun p w => ∫ t, path p.1 p.2 w t * f p t ∂AddCircle.haarAddCircle) law
attribute [instance] BathLoops.mΩ BathLoops.prob
variable {S β hbar bath}
local instance bathCouplingExponent._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Exponent of the cavity--bath coupling of Eq. (1) along a pair of paths: the bath potential
`m_α ω_α²/2 (y_α - c_α/(m_α ω_α²) q_k)²` minus the free one, integrated and divided by `ħ`. -/
noncomputable def bathCouplingExponent (Q₀ : S.undamped.CavityLoops β hbar)
    (Y : S.BathLoops β hbar bath) (z : Q₀.Ω × Y.Ω) : ℝ :=
  β * ∑ k : Fin S.M, ∑ a : Fin (bath k).B, ∫ t, ((1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 *
        (Y.path k a z.2 t -
          (bath k).c a / ((bath k).m a * (bath k).ω a ^ 2) * Q₀.path k z.1 t) ^ 2 -
      (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 * Y.path k a z.2 t ^ 2) ∂AddCircle.haarAddCircle
end PFSystem
open PFSystem
/-! ## Dynamics, clusters and thermostats (`Defs/Dynamics.lean`) -/
section Dynamics
local instance separatrix._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- Laplace transform `f̂(z) = ∫_0^∞ e^{-zt} f(t) dt`. -/
noncomputable def laplaceT (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * t) * f t
attribute [-instance] CommCStarAlgebra.toNormedCommRing in
/-- `e^{-zt} f(t)` is integrable on `t > 0`. -/
def LaplaceConv (f : ℝ → ℂ) (z : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * f t) (Set.Ioi 0)
/-- The function `√2 q₀ sech(ω_b t)`. If `ω_b² = 4 E_b q₀²` with `E_b, q₀, ω_b > 0`, it is the
trajectory `Q_sep(t)` of a unit mass from and to the barrier top of `V(Q) = E_b (Q² - q₀²)²`. -/
noncomputable def separatrix (q0 ω_b t : ℝ) : ℝ := Real.sqrt 2 * q0 / Real.cosh (ω_b * t)
/-- Fourier transform `ṽ(ω) = ∫ e^{iωt} v(t) dt` of the separatrix velocity. -/
noncomputable def separatrixVelFT (q0 ω_b ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * ω * t) * ((deriv (separatrix q0 ω_b) t : ℝ) : ℂ)
/-- Classical thermal average `⟨f⟩ = ∫ f e^{-βU} / ∫ e^{-βU}` on configuration space. -/
noncomputable def thermalAvg {n : ℕ} (β : ℝ) (U f : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ x, f x * Real.exp (-β * U x)) / ∫ x, Real.exp (-β * U x)
/-- Identical oscillators with alignment `V_align = K/(2 n) ∑_{i<j} (x_i - x_j)²`. -/
noncomputable def alignedCluster (n : ℕ) (ω_mol K : ℝ) (x : Fin n → ℝ) : ℝ :=
  ω_mol ^ 2 / 2 * ∑ i, x i ^ 2 +
    K / (2 * n) * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (x i - x j) ^ 2
/-- Static Kirkwood factor `g_K = ⟨(∑ x_i)²⟩ / (n ⟨x_i²⟩)`. -/
noncomputable def kirkwoodFactor (n : ℕ) (β : ℝ) (U : (Fin n → ℝ) → ℝ) (i : Fin n) : ℝ :=
  thermalAvg β U (fun x => (∑ j, x j) ^ 2) / (n * thermalAvg β U fun x => x i ^ 2)
/-- `N` harmonic molecules with unit mass, frequencies `Ω_i`, dipole `μ_i(x) = x` and interaction
`½ xᵀ K_int x`, coupled to `M` modes. Coordinates are `(x, q)`. -/
structure HarmonicPF where
  N : ℕ
  M : ℕ
  Ω : Fin N → ℝ
  ω : Fin M → ℝ
  lam : Fin M → ℝ
  u : Fin M → Fin N → ℝ
  Kint : Matrix (Fin N) (Fin N) ℝ
namespace HarmonicPF
variable (H : HarmonicPF)
/-- Phase space `((x, p), (q, p_c))`. -/
abbrev Phase : Type := ((Fin H.N → ℝ) × (Fin H.N → ℝ)) × ((Fin H.M → ℝ) × (Fin H.M → ℝ))
/-- Field variable `ω_k q_k + λ_k ∑_i u_{ki} x_i`. -/
noncomputable def field (z : H.Phase) (k : Fin H.M) : ℝ :=
  H.ω k * z.2.1 k + H.lam k * ∑ i, H.u k i * z.1.1 i
/-- Bare energy of molecule `i`. -/
noncomputable def molEnergy (i : Fin H.N) (z : H.Phase) : ℝ :=
  z.1.2 i ^ 2 / 2 + H.Ω i ^ 2 / 2 * z.1.1 i ^ 2
/-- Full energy with intermolecular interaction and dipole self-energy. -/
noncomputable def energy (z : H.Phase) : ℝ :=
  (∑ i, H.molEnergy i z) + 1 / 2 * ∑ i, ∑ j, H.Kint i j * z.1.1 i * z.1.1 j +
    ∑ k, (z.2.2 k ^ 2 / 2 + H.field z k ^ 2 / 2)
/-- Equations of motion for a trajectory `z(t)`. They are Hamilton's equations of `energy` if `Kint`
is symmetric, as `HarmonicPF.IsPhysical` asks. -/
def IsTrajectory (z : ℝ → H.Phase) : Prop :=
  ∀ t, (∀ i, HasDerivAt (fun s => (z s).1.1 i) ((z t).1.2 i) t) ∧
    (∀ i, HasDerivAt (fun s => (z s).1.2 i)
      (-(H.Ω i ^ 2 * (z t).1.1 i) - ∑ j, H.Kint i j * (z t).1.1 j - ∑ k, H.lam k * H.u k i * H.field (z t) k) t) ∧
    (∀ k, HasDerivAt (fun s => (z s).2.1 k) ((z t).2.2 k) t) ∧
    ∀ k, HasDerivAt (fun s => (z s).2.2 k) (-(H.ω k * H.field (z t) k)) t
end HarmonicPF
/-- Langevin generator for `n` molecular coordinates with masses `m` and `M` unit-mass cavity
coordinates in a potential `U`, with friction and temperature `(γ_m, T_mol)` on the molecules and
`(γ_c, T_cav)` on the modes, applied to a test function of `(x, p)`. -/
noncomputable def langevinGenerator {n M : ℕ} (m : Fin n → ℝ)
    (U : (Fin n ⊕ Fin M → ℝ) → ℝ) (γ_m γ_c kB T_mol T_cav : ℝ)
    (f : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ)
    (z : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ)) : ℝ :=
  let mass : Fin n ⊕ Fin M → ℝ := Sum.elim m fun _ => 1
  let γ : Fin n ⊕ Fin M → ℝ := Sum.elim (fun _ => γ_m) fun _ => γ_c
  let T : Fin n ⊕ Fin M → ℝ := Sum.elim (fun _ => T_mol) fun _ => T_cav
  let dx : Fin n ⊕ Fin M → ℝ := fun a => fderiv ℝ f z (Pi.single a 1, 0)
  let dp : Fin n ⊕ Fin M → ℝ := fun a => fderiv ℝ f z (0, Pi.single a 1)
  let dpp : Fin n ⊕ Fin M → ℝ := fun a =>
    fderiv ℝ (fun z' => fderiv ℝ f z' (0, Pi.single a 1)) z (0, Pi.single a 1)
  ∑ a, (z.2 a / mass a * dx a - fderiv ℝ U z.1 (Pi.single a 1) * dp a -
    γ a * z.2 a * dp a + γ a * kB * T a * mass a * dpp a)
end Dynamics

/-! ## Conditions of the theorems (`Defs/Conditions.lean`) -/
section Conditions
local instance loopEnvCov._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
open scoped Pointwise in
/-- A symmetric log-concave measure in Borell's sense: `ρ(-A) = ρ(A)` and
`ρ(tA + (1-t)B) ≥ ρ(A)^t ρ(B)^{1-t}` for compact `A`, `B`. Neither total mass one nor a
finite-dimensional `E` is part of the definition. Both hold separately where it is used. -/
structure IsSymmLogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] (ρ : Measure E) : Prop where
  symm : ρ.map (fun v => -v) = ρ
  logConcave : ∀ A B : Set E, IsCompact A → IsCompact B → ∀ t : ℝ, 0 < t → t < 1 →
    ρ A ^ t * ρ B ^ (1 - t) ≤ ρ (t • A + (1 - t) • B)
/-- A sequence of Pauli--Fierz systems along the thermodynamic limit, with the hypotheses of Theorem
3.1(b) and constants that do not depend on the member. -/
structure LoopCondensationFamily (C_mat α_max c0 : ℝ) (𝓜 : Set ℝ) where
  S : ℕ → PFSystem
  β : ℕ → ℝ
  hbar : ℕ → ℝ
  β_pos : ∀ n, 0 < β n
  hbar_pos : ∀ n, 0 < hbar n
  fact : ∀ n, Fact (0 < β n * hbar n)
  physical : ∀ n, (S n).IsPhysical
  dip_continuous : ∀ n k, Continuous ((S n).dip k)
  X : ∀ n, (S n).MatterLoops (β n) (hbar n)
  Y : ∀ n, (S n).CavityLoops (β n) (hbar n)
  α : ∀ n, Fin (S n).M → ℝ
  scaling : ∀ n, (S n).HasScaling (α n) α_max
  tendsto_N : Tendsto (fun n => ((S n).N : ℝ)) atTop atTop
  integrable : ∀ n k (j : ℤ), j ≠ 0 → Integrable (fun w => ‖(X n).dipMode k j w‖ ^ 2) (X n).law
  summable : ∀ n k, Summable fun j : {j : ℤ // j ≠ 0} =>
    (S n).loopWeight (β n) (hbar n) k j * ∫ w, ‖(X n).dipMode k j w‖ ^ 2 ∂(X n).law
  fluct : ∀ n k, ∑' j : {j : ℤ // j ≠ 0},
    (S n).loopWeight (β n) (hbar n) k j * ∫ w, ‖(X n).dipMode k j w‖ ^ 2 ∂(X n).law ≤
      C_mat * (S n).N
  /-- Modes whose centroid polarization is constrained. -/ K : ∀ n, Finset (Fin (S n).M)
  /-- Half-width of the centroid window. -/ δ : ℕ → ℝ
  ε : ℕ → ℝ
  tendsto_ε : Tendsto ε atTop (nhds 0)
  /-- Bare basin `[F_mat(m) - F_mat]/N ≥ c₀ m² - ε_n`, as a bound on the bare probability of the
  polarization window. -/
  basin : ∀ n, ∀ m ∈ 𝓜,
    (X n).law {w | ∀ k ∈ K n, |(X n).centroidPolarization k w - m| ≤ δ n} ≠ 0 →
    c0 * m ^ 2 - ε n ≤ (-(1 / β n) * Real.log
      ((X n).law.real {w | ∀ k ∈ K n, |(X n).centroidPolarization k w - m| ≤ δ n})) / (S n).N
attribute [instance] LoopCondensationFamily.fact
/-- `[F_PF(m) - F_PF]/N` along the sequence. -/
noncomputable def LoopCondensationFamily.excess {C_mat α_max c0 : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (n : ℕ) (m : ℝ) : ℝ :=
  (-(1 / F.β n) * Real.log (loopZRatioOn (F.X n) (F.Y n)
    {w | ∀ k ∈ F.K n, |(F.X n).centroidPolarization k w - m| ≤ F.δ n} /
      loopZRatio (F.X n) (F.Y n))) / (F.S n).N
variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]
/-- The environment variables `B_k^{(n)}` for `n` in a finite set `F` of nonzero indices. -/
noncomputable def loopEnvModes (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (F : Finset {n : ℤ // n ≠ 0}) (w : X.Ω) : F × Fin S.M → ℂ :=
  fun nk => loopScaledMode X Cᶜ nk.2 nk.1.1 w
/-- Dimensionless Matsubara covariance `(G_n)_{kk'}` of the environment. -/
noncomputable def loopEnvCov (X : S.MatterLoops β hbar) (C : Finset (Fin S.N)) (n : ℤ) :
    Matrix (Fin S.M) (Fin S.M) ℂ :=
  Matrix.of fun k k' => 2 * ∫ w, loopScaledMode X Cᶜ k n w * star (loopScaledMode X Cᶜ k' n w) ∂X.law
/-- Energy dissipated along the bare separatrix, Eq. (16): `δE = (1/π) ∫_0^∞ |ṽ_sep(ω)|² Re K̂(-iω) dω`. -/
noncomputable def separatrixDissipation {M J : ℕ} (q0 ω_b MC : ℝ) (ω γ lam v : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ → ℂ) : ℝ :=
  1 / Real.pi * ∫ w in Set.Ioi (0 : ℝ), ‖separatrixVelFT q0 ω_b w‖ ^ 2 *
    (matrixDysonKernel MC v (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
      (spectatorLambda lam u fun j => χ j w) (-Complex.I * (w : ℂ))).re
/-- Frequency of the planar mode with index `n ∈ ℤ²` on a square of side `L`, lower edge `ω0`. -/
noncomputable def planarFreq (ω0 c nr L : ℝ) (n : ℤ × ℤ) : ℝ :=
  fpDispersion ω0 c nr ((2 * Real.pi / L) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
/-- Weighted mode count `M_eff[W] = ∑_k W(ω_k)` over the single longitudinal branch, with two
transverse polarizations per lattice point. -/
noncomputable def modeCount (ω0 c nr L : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∑' n : (ℤ × ℤ) × Fin 2, W (planarFreq ω0 c nr L n.1)
/-- Positive definiteness with margin `1 - κ`: positive frequencies and a symmetric interaction with
`xᵀ K_int x ≥ -κ ∑ Ω_i² x_i²`, `0 ≤ κ < 1`. The number `κ` is not unique. For a positive semidefinite
interaction it may be chosen as `0`. -/
structure HarmonicPF.IsPhysical (H : HarmonicPF) (κ : ℝ) : Prop where
  Ω_pos : ∀ i, 0 < H.Ω i
  ω_pos : ∀ k, 0 < H.ω k
  κ_nonneg : 0 ≤ κ
  κ_lt : κ < 1
  Kint_symm : H.Kint.IsSymm
  Kint_lower : ∀ x : Fin H.N → ℝ,
    -κ * ∑ i, H.Ω i ^ 2 * x i ^ 2 ≤ ∑ i, ∑ j, H.Kint i j * x i * x j
end Conditions

/-! ## Theorem 3.1 -/
/-- **Theorem 3.1(a), Eq. (4).** Let the bare matter partition function be finite and positive. Then the
normalized matter marginal is unchanged, and `F_PF = F_mat + F_{cav,free}`: the cavity shift of the free
energy vanishes after subtracting the free cavity contribution. The free-energy difference between any two
measurable events of positive bare weight is unchanged, and so is every barrier between such events. -/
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
            freeEnergy β (gibbsMeasure β (S.classicalHmat Hmol) A)) = 0 := by sorry

section
variable {β hbar : ℝ} {P : ℕ} [NeZero P]
/-- **Theorem 3.1(b), Eqs. (5)--(6), for `P` beads.** Integrating out all cavity modes leaves the bare matter path
measure weighted by `e^{-ΔS_eff/ħ}`, times `Z_{cav,free}`. As an identity of measures on matter paths it contains
(5) and its restriction to every event. -/
theorem bead_matsubara_identity (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    (S.pfMeasure β hbar P).map Prod.fst =
      S.ZcavFree β hbar P • (S.matterMeasure β hbar P).withDensity
        fun x => ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar)) := by sorry

/-- **Theorem 3.1(b), baths, for `P` beads.** Integrating explicit baths out of the ring polymer of the full
Hamiltonian (1) leaves the ring polymer of `(x, q_c)` with the damping kernel `γ̂_k = bathKernel (bath k)`, times a
constant that depends only on the baths, `β`, `ħ` and `P`. -/
theorem bead_bath_identity (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν) :
    (S.pfBathMeasure β hbar P bath).map Prod.fst =
      PFSystem.ZbathFree β hbar P bath • S.pfMeasure β hbar P := by sorry
end
section
variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)] {bath : Fin S.M → CavityBathMode}
/-- **Theorem 3.1(b), Eqs. (5)--(6), continuous imaginary time.** For every matter loop, averaging the
light--matter weight over the free cavity loops gives `exp(-ΔS_eff / ħ)`. -/
theorem loop_matsubara_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    (w : X.Ω) :
    Integrable (fun v => Real.exp (-couplingExponent X Q (w, v))) Q.law ∧
      ∫ v, Real.exp (-couplingExponent X Q (w, v)) ∂Q.law =
        Real.exp (-(loopEffectiveAction X w) / hbar) := by sorry

/-- **Theorem 3.1(b), baths, continuous imaginary time.** Integrating explicit baths out of the undamped cavity
loops leaves the free loops of the damped cavity, `γ̂_k = bathKernel (bath k)`. -/
theorem loop_bath_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hbath : ∀ k, (bath k).IsPhysical) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    let W := fun z : Q₀.Ω × Y.Ω => Real.exp (-bathCouplingExponent Q₀ Y z)
    let Z := ∫ z, W z ∂(Q₀.law.prod Y.law)
    Integrable W (Q₀.law.prod Y.law) ∧ 0 < Z ∧
      ∃ (Q : S.CavityLoops β hbar) (r : Q₀.Ω → Q.Ω), Measurable r ∧
        (∀ (k : Fin S.M) w t, Q.path k (r w) t = Q₀.path k w t) ∧
        Q.law = (ENNReal.ofReal Z)⁻¹ • ((Q₀.law.prod Y.law).withDensity fun z =>
          ENNReal.ofReal (W z)).map fun z => r z.1 := by sorry

/-- **Theorem 3.1(b), Eq. (7), continuous imaginary time.** Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, and let the
weighted Matsubara sum of the bare dipole fluctuations be at most `C_mat N` for every mode. Then the free-energy
shift obeys `0 ≤ ΔF_PF ≤ ½ C_mat ∑_k α_k ≤ ½ C_mat α_max M`. The middle steps are part of the statement. -/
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
      C_mat / 2 * ∑ k, α k ≤ C_mat * α_max / 2 * S.M := by sorry

/-- **Theorem 3.1(b), conditioned bound and first inequality of Eq. (8), there with the bound `½ C_mat ∑_k α_k` of
Eq. (7) in place of `ΔF_PF`, continuous imaginary time.** Hypotheses as in `loop_free_energy_bound`. If `P_mat(E) > 0`,
`-β⁻¹ ln P_mat(E)` is `F_mat(E) - F_mat`, and `-β⁻¹ ln (loopZRatioOn E / loopZRatio)` is `F_PF(E) - F_PF`. -/
theorem loop_condensation_inequality (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : ℤ), n ≠ 0 → Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law)
    (hsum : ∀ k, Summable (fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law))
    (hfluct : ∀ k, ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤ C_mat * S.N) (E : Set X.Ω) (hE : MeasurableSet E)
    (hE0 : X.law E ≠ 0) :
    0 < loopZRatioOn X Q E ∧
      -(1 / β) * Real.log (X.law.real E) ≤ -(1 / β) * Real.log (loopZRatioOn X Q E) ∧
      (-(1 / β) * Real.log (X.law.real E)) / S.N - C_mat * (∑ k, α k) / (2 * S.N) ≤
        (-(1 / β) * Real.log (loopZRatioOn X Q E / loopZRatio X Q)) / S.N := by sorry

/-- **Theorem 3.1(b), Eq. (8): condensation no-go for `M = o(N)`, continuous imaginary time.** `F` contains the
hypotheses of `loop_free_energy_bound` and the bare basin over `𝓜` with an error `ε_n → 0`, with the same
constants along the whole sequence. Let `c₀ > 0`, and `|m| ≥ m₀ > 0` on `𝓜`. For large `N`,
`[F_PF(m) - F_PF]/N ≥ c₀ m² - ½ C_mat α_max M/N - ε_n > 0` for every window at `m ∈ 𝓜` of positive probability. -/
theorem loop_condensation_nogo {C_mat α_max c0 m0 : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm0 : 0 < m0)
    (h𝓜 : ∀ m ∈ 𝓜, m0 ≤ |m|) (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds 0)) :
    ∀ᶠ n in atTop, ∀ m ∈ 𝓜,
      (F.X n).law {w | ∀ k ∈ F.K n, |(F.X n).centroidPolarization k w - m| ≤ F.δ n} ≠ 0 →
        c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n := by sorry

/-- **Theorem 3.1(b), fixed mode density, continuous time.** Given are the hypotheses in `F`, as above, `c₀ > 0`,
`M/N → η > 0`, `(∑_k α_k)/M → ᾱ` and `m ∈ 𝓜` with `|m| > √(C_mat ᾱ η / (2 c₀))`. For large `N`,
`[F_PF(m) - F_PF]/N ≥ c₀ m² - C_mat ∑_k α_k/(2N) - ε_n > 0` if the window at `m` has positive probability. -/
theorem loop_condensation_fixed_density {C_mat α_max c0 η αbar m : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm𝓜 : m ∈ 𝓜) (hη : 0 < η)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds η))
    (hα : Tendsto (fun n => (∑ k, F.α n k) / ((F.S n).M : ℝ)) atTop (nhds αbar))
    (hm : Real.sqrt (C_mat * αbar * η / (2 * c0)) < |m|) :
    ∀ᶠ n in atTop,
      (F.X n).law {w | ∀ k ∈ F.K n, |(F.X n).centroidPolarization k w - m| ≤ F.δ n} ≠ 0 →
        c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n := by sorry

/-- **Theorem 3.1(c), conclusion, continuous imaginary time.** Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`. The
paths of `C` and of the environment are independent, `Q` is continuous and depends on `C` only, both windows have
positive probability, `C_env` is a sub-Gaussian constant of the dressed environment, and `C_C N_TS` bounds, for every
mode, the weighted dipole fluctuations of `C` on each window. If `2 C_env ≤ 1`, then `|ΔΔF‡| ≤ ½ α_max C_C M N_TS / N`.
If `2 C_env > 1`, one more hypothesis is used in both windows: `e^{(2 C_env - 1) 𝒜}` is integrable and
`Λ_Q(2 C_env - 1) ≤ C_Λ M N_TS / N`. Then `|ΔΔF‡| ≤ (½ α_max C_C + C_Λ) M N_TS / N`. -/
theorem loop_barrier_scaling (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (Y : S.CavityLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hC : X.CavityOnlyCoupling C) {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max)
    (Q : S.Conf → ℝ) (hQm : Continuous Q) (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ)
    (hIR : MeasurableSet IR) (hITS : MeasurableSet ITS)
    (hIR0 : X.law (loopCentroidEvent X Q IR) ≠ 0) (hITS0 : X.law (loopCentroidEvent X Q ITS) ≠ 0)
    {C_C : ℝ} (hint : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k (n : ℤ), n ≠ 0 →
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
    ∀ CΛ : ℝ, 1 < 2 * Cenv → (∀ I ∈ ({IR, ITS} : Set (Set ℝ)),
        Integrable (fun w => Real.exp ((2 * Cenv - 1) * loopQuadAction X C w))
          (ProbabilityTheory.cond X.law (loopCentroidEvent X Q I)) ∧
        loopCondCumulant X C Q I (2 * Cenv - 1) ≤ CΛ * (S.M * C.card / S.N)) →
      |loopBarrierShift X Y Q IR ITS| ≤ (1 / 2 * α_max * C_C + CΛ) * (S.M * C.card / S.N) := by
  sorry

/-- **Theorem 3.1(c), log-concave environments.** If every finite family of environment modes has a symmetric
log-concave law, the sub-Gaussian bound holds with `2 C_env = 1`. -/
theorem loop_subGaussian_of_logConcave (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N)) (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hlc : ∀ F, IsSymmLogConcave (X.law.map (loopEnvModes X C F))) :
    LoopSubGaussianEnv X C (1 / 2) := by sorry

/-- **Theorem 3.1(c), Gaussian/RPA environments.** For jointly Gaussian environment modes with finite equal-time
dipole fluctuations, the covariances `G_n` are positive semidefinite with a common bound `g`, and every such bound
gives the sub-Gaussian estimate with `2 C_env = g/(1+g) < 1`. -/
theorem loop_subGaussian_of_gaussian (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N)) (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hG : ∀ F, ProbabilityTheory.IsGaussian (X.law.map (loopEnvModes X C F)))
    (hfl : ∀ k t, Integrable (fun w => S.dipOn Cᶜ k (X.path w t) ^ 2) X.law) :
    (∀ n, n ≠ 0 → (loopEnvCov X C n).PosSemidef) ∧
    (∃ g : ℝ, 0 ≤ g ∧ ∀ n : ℤ, n ≠ 0 →
      ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) - loopEnvCov X C n).PosSemidef) ∧
    ∀ g : ℝ, 0 ≤ g → (∀ n : ℤ, n ≠ 0 →
        ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) - loopEnvCov X C n).PosSemidef) →
      g / (1 + g) < 1 ∧ LoopSubGaussianEnv X C (g / (1 + g) / 2) := by sorry

/-- **Theorem 3.1(c), exponential-moment hypothesis for quartic wells.** The bare matter law has the Feynman--Kac
form `dμ = c e^{-β ∫ V_C} dW`, `∫ V_C` the average along the loop, with a number `c` and a reference measure `W` on
loops. Given are also `J ≥ c ∫ e^{-(β/2) ∫ V_C} dW` and a lower bound `p₀ > 0` for the probability of the window. If
`λ_k² = α_k/N`, `0 ≤ α_k ≤ α_max`, `V_C(x) ≥ a |x_C|⁴ - b` with `a > 0`, and the dipoles grow at most linearly, then
`Λ_Q(a₀) ≤ K/N` for large `N`, where `K` depends only on the parameters before the first `∃`. -/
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
        loopCondCumulant X C Q I a0 ≤ K / S.N := by sorry
end

/-! ## Theorem 3.3 -/
/-- **Theorem 3.3(a), Eq. (12), from the equations of motion**, at a `z` with `Re z > 0` where the
transforms converge, `z² + z γ_k + ω_k² ≠ 0` and `1 + D Λ` is invertible. The modes obey
`q̈_k + γ_k q̇_k + ω_k² q_k = -ω_k λ_k (μ'_k Q + P_k) + ξ_k(t)`, and the `J` spectators respond linearly in
Laplace space, `μ̂_j = -χ_j ∑_k λ_k u_{kj} Ê_k + η̂_j`, to the field `E_k = ω_k q_k + λ_k (μ'_k Q + P_k)`
with `P_k = ∑_j u_{kj} μ_j`. The Laplace transform of the force `-∑_k λ_k μ'_k E_k` on the reacting unit is
`-M_C K̂(z) L[Q̇](z)` with the kernel (12), plus a term with only the noise sources and initial values. -/
theorem gle_kernel {M J : ℕ} (MC : ℝ) (hMC : 0 < MC) (ω γ lam μ' : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℂ) (z : ℂ) (hz : 0 < z.re)
    (hres : ∀ k, z ^ 2 + z * γ k + (ω k : ℂ) ^ 2 ≠ 0)
    (hdet : IsUnit (1 + cavityDysonDiag ω γ z * spectatorLambda lam u χ)) (Q : ℝ → ℝ)
    (q ξ : Fin M → ℝ → ℝ) (μs η : Fin J → ℝ → ℝ) (hQ : Differentiable ℝ Q)
    (hq : ∀ k, ContDiff ℝ 2 (q k)) (hQc : LaplaceConv (fun t => Q t) z)
    (hQ'c : LaplaceConv (fun t => ((deriv Q t : ℝ) : ℂ)) z)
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

/-- **Theorem 3.3(a), `O(M N_TS/N)` on the closed right half-plane, for every spectator profile.** Let
`λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, `|u_k(r_C)| ≤ u_max` for `N_TS` concerted dipoles, `ω_k ≥ ω_min > 0`,
`γ_min ≤ γ_k ≤ γ_max` with `γ_min > 0`, and `Re (z χ_j(z)) ≥ 0`. Then `|K̂(z)| ≤ C(z) M N_TS/N` at `z ≠ 0` with
`Re z ≥ 0`. The constant depends on these bounds, `z`, `μ₀` and `m₀`, and not on `M`, `N` or `N_TS`. -/
theorem kernel_half_plane_bound {M J N : ℕ} (hN : 0 < N) (N_TS : ℕ) (hTS : 0 < N_TS)
    (α_max u_max ω_min γ_min γ_max m0 μ0 : ℝ) (hωm : 0 < ω_min) (hγm : 0 < γ_min) (hm0 : 0 < m0)
    (α ω γ uC : Fin M → ℝ) (u : Fin M → Fin J → ℝ) (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hre : 0 ≤ z.re) (hα : ∀ k, 0 ≤ α k ∧ α k ≤ α_max) (hω : ∀ k, ω_min ≤ ω k)
    (hγ : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (huC : ∀ k, |uC k| ≤ u_max) (hχ : ∀ j, 0 ≤ (z * χ j).re) :
    ‖matrixDysonKernel (N_TS * m0) (fun k => Real.sqrt (α k / N) * (uC k * (N_TS * μ0)))
        (cavityDysonDiag ω γ z) (spectatorLambda (fun k => Real.sqrt (α k / N)) u χ) z‖ ≤
      α_max * u_max ^ 2 * μ0 ^ 2 * (‖z‖ + γ_max) ^ 2 / (m0 * ω_min ^ 2 * γ_min) *
        (M * N_TS / N) := by sorry

/-- **Theorem 3.3(a), Eq. (16), for the separatrix itself.** For damped modes, `γ_k > 0`, and passive spectators
with measurable response, `0 ≤ δE ≤ q₀² ∑_k v_k²/(M_C ω_k²) (4/3 ω_b γ_k + 28/15 ω_b³/γ_k)`, with an integrable
integrand. The printed bound is the case `q₀ = 1`. The proof uses the pointwise bound (15), which is proved in the
library and is not part of this statement. -/
theorem separatrix_dissipation_bound {M J : ℕ} (q0 ω_b MC : ℝ) (hω_b : 0 < ω_b) (hMC : 0 < MC)
    (ω γ lam v : Fin M → ℝ) (hω : ∀ k, 0 < ω k) (hγ : ∀ k, 0 < γ k) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℝ → ℂ) (hχ : ∀ j, Measurable (χ j))
    (hpassive : ∀ j w, 0 < w → 0 ≤ w * (χ j w).im) :
    IntegrableOn (fun w : ℝ => ‖separatrixVelFT q0 ω_b w‖ ^ 2 *
      (matrixDysonKernel MC v (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u fun j => χ j w) (-Complex.I * (w : ℂ))).re) (Set.Ioi 0) ∧
      0 ≤ separatrixDissipation q0 ω_b MC ω γ lam v u χ ∧
      separatrixDissipation q0 ω_b MC ω γ lam v u χ ≤ q0 ^ 2 * ∑ k, v k ^ 2 / (MC * ω k ^ 2) *
          (4 / 3 * ω_b * γ k + 28 / 15 * ω_b ^ 3 / γ k) := by sorry

/-- **Theorem 3.3(b), thermal averages in the aligned cluster.** `⟨(∑ x_i)²⟩ = n/(β ω²)` does not depend on the
alignment strength `K ≥ 0`, while `⟨x_i²⟩ = (1/(β n)) (1/ω² + (n-1)/(ω² + K))`. -/
theorem aligned_cluster_averages (n : ℕ) (hn : 0 < n) (β ω_mol K : ℝ) (hβ : 0 < β)
    (hω : 0 < ω_mol) (hK : 0 ≤ K) :
    Integrable (fun x => Real.exp (-β * alignedCluster n ω_mol K x)) ∧
      0 < ∫ x, Real.exp (-β * alignedCluster n ω_mol K x) ∧
      thermalAvg β (alignedCluster n ω_mol K) (fun x => (∑ i, x i) ^ 2) = n / (β * ω_mol ^ 2) ∧
      ∀ i, thermalAvg β (alignedCluster n ω_mol K) (fun x => x i ^ 2) =
        1 / (β * n) * (1 / ω_mol ^ 2 + (n - 1) / (ω_mol ^ 2 + K)) := by sorry

/-- **Theorem 3.3(b), `g_K` grows only through the single-molecule variance.** For `n ≥ 2`, `g_K` increases
from 1 at `K = 0` and `⟨x_i²⟩` decreases, both strictly, while `⟨(∑ x_i)²⟩` stays fixed. -/
theorem kirkwood_factor_monotone (n : ℕ) (hn : 2 ≤ n) (β ω_mol : ℝ) (hβ : 0 < β) (hω : 0 < ω_mol)
    (i : Fin n) :
    kirkwoodFactor n β (alignedCluster n ω_mol 0) i = 1 ∧ ∀ K1 K2 : ℝ, 0 ≤ K1 → K1 < K2 →
        kirkwoodFactor n β (alignedCluster n ω_mol K1) i <
            kirkwoodFactor n β (alignedCluster n ω_mol K2) i ∧
          thermalAvg β (alignedCluster n ω_mol K2) (fun x => x i ^ 2) <
            thermalAvg β (alignedCluster n ω_mol K1) (fun x => x i ^ 2) ∧
          thermalAvg β (alignedCluster n ω_mol K2) (fun x => (∑ j, x j) ^ 2) =
            thermalAvg β (alignedCluster n ω_mol K1) (fun x => (∑ j, x j) ^ 2) := by sorry

/-- **Theorem 3.3(b), collective response.** If the displacements `y_i(z)` solve the damped linear response
equations of the aligned cluster under a uniform unit force, and `z² + zγ + ω_mol² ≠ 0`, their mean is
`1/(z² + zγ + ω_mol²)`, whatever the alignment strength. -/
theorem aligned_cluster_response (n : ℕ) (hn : 0 < n) (ω_mol K : ℝ) (z g : ℂ)
    (hres : z ^ 2 + z * g + (ω_mol : ℂ) ^ 2 ≠ 0) (y : Fin n → ℂ)
    (hy : ∀ i, (z ^ 2 + z * g + (ω_mol : ℂ) ^ 2) * y i + K / n * ∑ j, (y i - y j) = 1) :
    (∀ (x : Fin n → ℝ) i, HasDerivAt (fun s => alignedCluster n ω_mol K (Function.update x i s))
      (ω_mol ^ 2 * x i + K / n * ∑ j, (x i - x j)) (x i)) ∧
    (n : ℂ)⁻¹ * ∑ i, y i = (z ^ 2 + z * g + (ω_mol : ℂ) ^ 2)⁻¹ := by sorry

/-- **Theorem 3.3(c), Eqs. (18)--(20), as limits of the mode count.** One longitudinal branch is counted, with
lower edge `ω₀ = 2πc/λ_IR`. Let the side `L` of the planar cavity grow at fixed `ρ` and `L_z`. Then `M_eff[W]/N`
tends to the closed form for the resonant box (18), the Lorentzian with cutoff (19), the full-band weight
`(ω₀/ω)²` (20) and the Grote--Hynes weight `a²/(ω²+a²)`, all with `I_pol = 1`, for cutoffs at or above `ω₀`. -/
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

/-! ## Proposition 3.4 -/
/-- **Proposition 3.4(i), Channels A and B, Grote--Hynes rates.** For finitely many modes, below the cutoff, of
one planar branch with lower edge `ω0`, `λ_k² = ρ/(ε₀ n_r² N)`, `γ_k` in `[γ_min, γ_max]`, `γ_min > 0`, `N_TS`
concerted dipoles with `|u_k(r_C)| ≤ u_max`, passive spectators and matter bath, and positive roots `l0`, `lGH` of
both root equations, the relative reduction of the transmission coefficient is at most `N_TS · C · M_eff[W_FB]/N`.
`C = B (1 + γ_max/l0)` does not contain `L`, `M` or `N_TS`, and `M_eff[W_FB]/N` tends to `η_FB(ω_UV)` if `ω_UV ≥ ω0`. -/
theorem dark_grote_hynes_scaling {M J : ℕ}
    (ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max ω_ts l0 lGH : ℝ) (N_TS : ℕ) (hω0 : 0 < ω0)
    (hc : 0 < c) (hnr : 0 < nr) (hL : 0 < L) (hLz : 0 < Lz) (hρ : 0 < ρ) (hε : 0 < ε0)
    (hm0 : 0 < m0) (hγ : 0 < γ_min) (hγ' : γ_min ≤ γ_max) (hTS : 0 < N_TS) (hω_ts : 0 < ω_ts)
    (hl0 : 0 < l0) (hlGH : 0 < lGH) (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e)
    (hUV : ∀ k, planarFreq ω0 c nr L (e k).1 ≤ ωUV) (γ uC lam : Fin M → ℝ)
    (hγk : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (hu : ∀ k, |uC k| ≤ u_max) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℝ → ℝ) (hχ : ∀ j l, 0 < l → 0 ≤ χ j l)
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
      0 ≤ (κ0 - κGH) / κ0 ∧ (κ0 - κGH) / κ0 ≤ N_TS * (B * (1 + γ_max / l0)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) := by sorry

/-- **Proposition 3.4(i), Channels A and B, bare-separatrix dissipation.** The same scaling for the dissipation
functional of Eq. (16), for modes, `λ_k`, `γ_k` and a reacting unit as above, any passive spectators with
measurable response, and a fixed distance `q0` from the barrier top to either well, in the unit-mass coordinate. -/
theorem dark_dissipation_scaling {M J : ℕ}
    (ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max q0 ω_b : ℝ) (N_TS : ℕ) (hω0 : 0 < ω0)
    (hc : 0 < c) (hnr : 0 < nr) (hL : 0 < L) (hLz : 0 < Lz) (hρ : 0 < ρ) (hε : 0 < ε0)
    (hm0 : 0 < m0) (hγ : 0 < γ_min) (hγ' : γ_min ≤ γ_max) (hTS : 0 < N_TS) (hωb : 0 < ω_b)
    (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e)
    (hUV : ∀ k, planarFreq ω0 c nr L (e k).1 ≤ ωUV) (γ uC lam : Fin M → ℝ)
    (hγk : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (hu : ∀ k, |uC k| ≤ u_max) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℝ → ℂ) (hχ : ∀ j, Measurable (χ j))
    (hpassive : ∀ j w, 0 < w → 0 ≤ w * (χ j w).im) :
    let ω : Fin M → ℝ := fun k => planarFreq ω0 c nr L (e k).1
    let N : ℝ := ρ * L ^ 2 * Lz
    let v : Fin M → ℝ := fun k => Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (uC k * (N_TS * μ0))
    let B : ℝ := μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)
    0 ≤ separatrixDissipation q0 ω_b (N_TS * m0) ω γ lam v u χ ∧
      separatrixDissipation q0 ω_b (N_TS * m0) ω γ lam v u χ ≤
        q0 ^ 2 * (N_TS * (B * (4 / 3 * ω_b * γ_max + 28 / 15 * ω_b ^ 3 / γ_min)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N)) := by sorry

/-- **Proposition 3.4(ii), single-donor bound in the isolated harmonic system.** The system starts in thermal
equilibrium (first part, `W` and the energies are thermal averages) or at rest at zero temperature (second part).
A displacement `d` of the donor's coordinate and momentum injects the work `W`. At every time the excess of the
bare energy `molEnergy`, averaged over the acceptors, is at most `W/((1-κ)(N-1))`, `κ` from `IsPhysical`. -/
theorem single_donor_bound (H : HarmonicPF) {κ : ℝ} (hH : H.IsPhysical κ) (hN : 2 ≤ H.N)
    (donor : Fin H.N) (a b : ℝ) (Φ : ℝ → H.Phase → H.Phase)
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
        H.energy d / ((1 - κ) * ((H.N : ℝ) - 1)) := by sorry

/-- **Proposition 3.4(ii), steady-state energy balance and heating bounds.** Let `ρ` be a stationary law of
the Langevin dynamics, `∫ L f dρ = 0` for compactly supported `C²` functions `f`, with finite kinetic second
moments, in a `C²` potential with bounded sublevel sets. The balance of the kinetic temperatures
`k_B T_i = ⟨p_i²/m_i⟩`, `k_B T_{c,k} = ⟨p_{c,k}²⟩` is exact, and the average heating of the `n` coordinates is at most
`(M γ_c)/(n γ_m) T_cav`, and at most `(M γ_c)/(n γ_m) (T_cav - T_mol)` when all `T_{c,k} ≥ T_mol`. -/
theorem steady_state_balance {n M : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (U : (Fin n ⊕ Fin M → ℝ) → ℝ) (hU : ContDiff ℝ 2 U)
    (hcoer : ∀ R : ℝ, Bornology.IsBounded {x | U x ≤ R}) (γ_m γ_c kB T_mol T_cav : ℝ)
    (hγm : 0 < γ_m) (hγc : 0 ≤ γ_c) (hkB : 0 < kB) (hTm : 0 ≤ T_mol) (hTc : 0 ≤ T_cav)
    (ρ : Measure ((Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ))) [IsProbabilityMeasure ρ]
    (hstat : ∀ f : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ, ContDiff ℝ 2 f →
      HasCompactSupport f → ∫ z, langevinGenerator m U γ_m γ_c kB T_mol T_cav f z ∂ρ = 0)
    (hmom : ∀ a, Integrable (fun z => z.2 a ^ 2) ρ) :
    let T : Fin n → ℝ := fun i => (∫ z, z.2 (Sum.inl i) ^ 2 / m i ∂ρ) / kB
    let Tc : Fin M → ℝ := fun k => (∫ z, z.2 (Sum.inr k) ^ 2 ∂ρ) / kB
    ∑ i, γ_m * kB * (T i - T_mol) = ∑ k, γ_c * kB * (T_cav - Tc k) ∧
      (1 / (n : ℝ)) * ∑ i, (T i - T_mol) ≤ M * γ_c / (n * γ_m) * T_cav ∧
      ((∀ k, T_mol ≤ Tc k) →
        (1 / (n : ℝ)) * ∑ i, (T i - T_mol) ≤ M * γ_c / (n * γ_m) * (T_cav - T_mol)) := by sorry

end OpticalCavityChemistryParadox
