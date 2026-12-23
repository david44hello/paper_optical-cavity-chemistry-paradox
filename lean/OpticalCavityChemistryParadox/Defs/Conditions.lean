-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import OpticalCavityChemistryParadox.Defs.Dynamics
public import OpticalCavityChemistryParadox.Defs.Loops
public import OpticalCavityChemistryParadox.Defs.System

@[expose] public section

namespace OpticalCavityChemistryParadox

section

open scoped BigOperators ENNReal
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- A sequence of Pauli--Fierz ring polymers along the thermodynamic limit, with the hypotheses of
Theorem 3.1(b) and constants `C_mat`, `α_max`, `c₀` that do not depend on the member. Temperature,
bead number, mode number and all molecular data may change along the sequence. The basin hypothesis
`[F_mat(m) - F_mat]/N ≥ c₀ m² - ε_n` is asked for polarizations `m` in a given set `𝓜`. -/
structure BeadCondensationFamily (C_mat α_max c0 : ℝ) (𝓜 : Set ℝ) where
  S : ℕ → PFSystem
  β : ℕ → ℝ
  hbar : ℕ → ℝ
  P : ℕ → ℕ
  neZero : ∀ n, NeZero (P n)
  physical : ∀ n, (S n).IsPhysical
  β_pos : ∀ n, 0 < β n
  hbar_pos : ∀ n, 0 < hbar n
  α : ∀ n, Fin (S n).M → ℝ
  scaling : ∀ n, (S n).HasScaling (α n) α_max
  tendsto_N : Tendsto (fun n => ((S n).N : ℝ)) atTop atTop
  Zmat_ne_zero : ∀ n, (S n).Zmat (β n) (hbar n) (P n) ≠ 0
  Zmat_ne_top : ∀ n, (S n).Zmat (β n) (hbar n) (P n) ≠ ∞
  integrable : ∀ n k (j : Fin (P n)), j ≠ 0 →
    Integrable (fun x => ‖(S n).dipMode (P n) k j x‖ ^ 2) ((S n).matterLaw (β n) (hbar n) (P n))
  fluct : ∀ n k, ∑ j ∈ Finset.univ.erase (0 : Fin (P n)), (S n).beadWeight (β n) (hbar n) (P n) k j *
    ∫ x, ‖(S n).dipMode (P n) k j x‖ ^ 2 ∂(S n).matterLaw (β n) (hbar n) (P n) ≤ C_mat * (S n).N
  /-- Modes whose centroid polarization is constrained. -/
  K : ∀ n, Finset (Fin (S n).M)
  /-- Half-width of the centroid window. -/
  δ : ℕ → ℝ
  ε : ℕ → ℝ
  tendsto_ε : Tendsto ε atTop (nhds 0)
  basin : ∀ n, ∀ m ∈ 𝓜, (S n).ZmatOn (β n) (hbar n) (P n) ((S n).polWindow (P n) (K n) m (δ n)) ≠ 0 →
    c0 * m ^ 2 - ε n ≤ (freeEnergy (β n) ((S n).ZmatOn (β n) (hbar n) (P n)
      ((S n).polWindow (P n) (K n) m (δ n))) - freeEnergy (β n) ((S n).Zmat (β n) (hbar n) (P n))) /
        (S n).N

attribute [instance] BeadCondensationFamily.neZero

/-- `[F_PF(m) - F_PF]/N` along the sequence. -/
noncomputable def BeadCondensationFamily.excess {C_mat α_max c0 : ℝ} {𝓜 : Set ℝ}
    (F : BeadCondensationFamily C_mat α_max c0 𝓜) (n : ℕ) (m : ℝ) : ℝ :=
  (freeEnergy (F.β n) ((F.S n).ZPFOn (F.β n) (F.hbar n) (F.P n)
      ((F.S n).polWindow (F.P n) (F.K n) m (F.δ n))) -
    freeEnergy (F.β n) ((F.S n).ZPF (F.β n) (F.hbar n) (F.P n))) / (F.S n).N

end

section

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

/-- A symmetric log-concave measure in Borell's sense: `ρ(-A) = ρ(A)` and
`ρ(tA + (1-t)B) ≥ ρ(A)^t ρ(B)^{1-t}` for compact `A`, `B`. Neither total mass one nor a
finite-dimensional `E` is part of the definition. Both hold separately where it is used. On a
finite-dimensional space, a law with an even log-concave density has this property, and so do all its
linear images. -/
structure IsSymmLogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] (ρ : Measure E) : Prop where
  symm : ρ.map (fun v => -v) = ρ
  logConcave : ∀ A B : Set E, IsCompact A → IsCompact B → ∀ t : ℝ, 0 < t → t < 1 →
    ρ A ^ t * ρ B ^ (1 - t) ≤ ρ (t • A + (1 - t) • B)

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

namespace PFSystem

/-- The nonzero Matsubara variables `B_k^{(n)}` of the environment, `n ≠ 0`. -/
noncomputable def envModes (S : PFSystem) (β hbar : ℝ) (P : ℕ) [NeZero P] (C : Finset (Fin S.N))
    (x : Fin P → S.Conf) : {n : Fin P // n ≠ 0} × Fin S.M → ℂ :=
  fun nk => S.scaledMode β hbar P Cᶜ nk.2 nk.1 x

end PFSystem

end

section

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

namespace PFSystem

/-- The environment dipole path `(s, k) ↦ M_{k,env}(x_s)`. -/
noncomputable def envDipPath (S : PFSystem) (P : ℕ) (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    Fin P × Fin S.M → ℝ := fun sk => S.dipOn Cᶜ sk.2 (x sk.1)

/-- Dimensionless Matsubara covariance
`(G_n)_{kk'} = β λ_k λ_k' √(w_k w_k') ⟨M_{k,env}^{(n)} M_{k',env}^{(-n)}⟩_mat`. -/
noncomputable def envCov (S : PFSystem) (β hbar : ℝ) (P : ℕ) [NeZero P] (C : Finset (Fin S.N))
    (n : Fin P) : Matrix (Fin S.M) (Fin S.M) ℂ :=
  Matrix.of fun k k' => ((β * S.lam k * S.lam k' *
      Real.sqrt (S.beadWeight β hbar P k n * S.beadWeight β hbar P k' n) : ℝ) : ℂ) *
    ∫ x, dftCoeff (fun s => S.dipOn Cᶜ k (x s)) n *
      star (dftCoeff (fun s => S.dipOn Cᶜ k' (x s)) n) ∂S.matterLaw β hbar P

end PFSystem

end

section

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

namespace PFSystem

/-- Extend a configuration of the molecules in `C` by zero to all molecules. -/
def extendConf (S : PFSystem) (C : Finset (Fin S.N))
    (xC : (i : {i : Fin S.N // i ∈ C}) → Fin (S.d i) → ℝ) : S.Conf :=
  fun i => if h : i ∈ C then xC ⟨i, h⟩ else 0

/-- Path weight of the isolated reacting unit, with potential `VC`, on a window of its reaction
coordinate: `∫ 1[Q ∈ I] e^{-S_C[x_C]/ħ} dx_C` over the bead paths of the molecules in `C`. It depends on
the reacting unit alone. -/
noncomputable def unitWeight (S : PFSystem) (β hbar : ℝ) (P : ℕ) [NeZero P] (C : Finset (Fin S.N))
    (VC Q : S.Conf → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ xC in {xC : Fin P → (i : {i : Fin S.N // i ∈ C}) → Fin (S.d i) → ℝ |
      (P : ℝ)⁻¹ * ∑ s, Q (S.extendConf C (xC s)) ∈ I},
    ENNReal.ofReal (Real.exp (-((∑ i, ∑ a, springExponent β hbar P (S.mass i.1 a) fun s => xC s i a) +
      β / P * ∑ s, VC (S.extendConf C (xC s)))))

end PFSystem

end

section

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

/-- A sequence of Pauli--Fierz systems in continuous imaginary time along the thermodynamic limit,
with the hypotheses of Theorem 3.1(b) and constants that do not depend on the member. -/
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
  /-- Modes whose centroid polarization is constrained. -/
  K : ∀ n, Finset (Fin (S n).M)
  /-- Half-width of the centroid window. -/
  δ : ℕ → ℝ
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

end

section

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Filter PFSystem

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- The environment variables `B_k^{(n)}` for `n` in a finite set `F` of nonzero Matsubara indices. -/
noncomputable def loopEnvModes (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (F : Finset {n : ℤ // n ≠ 0}) (w : X.Ω) : F × Fin S.M → ℂ :=
  fun nk => loopScaledMode X Cᶜ nk.2 nk.1.1 w

/-- Dimensionless Matsubara covariance `(G_n)_{kk'}` of the environment, continuous imaginary time. -/
noncomputable def loopEnvCov (X : S.MatterLoops β hbar) (C : Finset (Fin S.N)) (n : ℤ) :
    Matrix (Fin S.M) (Fin S.M) ℂ :=
  Matrix.of fun k k' => 2 * ∫ w, loopScaledMode X Cᶜ k n w * star (loopScaledMode X Cᶜ k' n w) ∂X.law

end

section

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory Filter

/-- Data of Theorem 3.3(a), spatial diagonalization: `N` molecules, `M` modes with
`λ_k² = α_k/N`, orthogonal full molecular rows, a reacting unit `C`, and random spectator
susceptibilities `χ_j = χ̄ + δχ_j`, `j ∉ C`, with common mean `χ̄`, pairwise uncorrelated fluctuations and
variance at most `v`. -/
structure DisorderedSpectators (α_max u_max : ℝ) where
  N : ℕ
  M : ℕ
  C : Finset (Fin N)
  α : Fin M → ℝ
  u : Fin M → Fin N → ℝ
  Ω : Type
  mΩ : MeasurableSpace Ω
  law : @Measure Ω mΩ
  prob : @IsProbabilityMeasure Ω mΩ law
  χ : Fin N → Ω → ℂ
  χbar : ℂ
  v : ℝ
  N_pos : 0 < N
  α_nonneg : ∀ k, 0 ≤ α k
  α_le : ∀ k, α k ≤ α_max
  u_le : ∀ k j, |u k j| ≤ u_max
  orthogonal : ∀ k k', k ≠ k' → ∑ j, u k j * u k' j = 0
  memLp : ∀ j, j ∉ C → @MemLp Ω ℂ mΩ _ _ (χ j) 2 law
  mean : ∀ j, j ∉ C → ∫ w, χ j w ∂law = χbar
  uncorrelated : ∀ j j', j ∉ C → j' ∉ C → j ≠ j' → ∫ w, (χ j w - χbar) * star (χ j' w - χbar) ∂law = 0
  v_nonneg : 0 ≤ v
  variance : ∀ j, j ∉ C → ∫ w, ‖χ j w - χbar‖ ^ 2 ∂law ≤ v

attribute [instance] DisorderedSpectators.mΩ DisorderedSpectators.prob

namespace DisorderedSpectators

variable {α_max u_max : ℝ} (D : DisorderedSpectators α_max u_max)

/-- Off-diagonal part of `Λ`, summed over the spectators `j ∉ C`. -/
noncomputable def Loff (w : D.Ω) : Matrix (Fin D.M) (Fin D.M) ℂ :=
  Matrix.of fun k k' => if k = k' then 0 else
    ((Real.sqrt (D.α k / D.N) * Real.sqrt (D.α k' / D.N) : ℝ) : ℂ) *
      ∑ j ∈ D.Cᶜ, ((D.u k j * D.u k' j : ℝ) : ℂ) * D.χ j w

/-- Deterministic deletion mean `-N⁻¹ √(α_k α_k') χ̄ ∑_{j ∈ C} u_{kj} u_{k'j}`. -/
noncomputable def Ldel : Matrix (Fin D.M) (Fin D.M) ℂ :=
  Matrix.of fun k k' => if k = k' then 0 else
    -((D.N : ℂ)⁻¹ * (Real.sqrt (D.α k * D.α k') : ℝ) * D.χbar *
      ∑ j ∈ D.C, ((D.u k j * D.u k' j : ℝ) : ℂ))

end DisorderedSpectators

end

section

open scoped BigOperators
open MeasureTheory Filter

/-- The energy dissipated along the bare separatrix, Eq. (16):
`δE = (1/π) ∫_0^∞ |ṽ_sep(ω)|² Re K̂(-iω) dω`, with `ṽ_sep` the Fourier transform of the velocity of
`Q_sep(t) = √2 q₀ sech(ω_b t)`. -/
noncomputable def separatrixDissipation {M J : ℕ} (q0 ω_b MC : ℝ) (ω γ lam v : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ → ℂ) : ℝ :=
  1 / Real.pi * ∫ w in Set.Ioi (0 : ℝ), ‖separatrixVelFT q0 ω_b w‖ ^ 2 *
    (matrixDysonKernel MC v (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
      (spectatorLambda lam u fun j => χ j w) (-Complex.I * (w : ℂ))).re

end

section

open scoped BigOperators
open MeasureTheory Filter

/-- Frequency of the planar cavity mode with transverse index `n ∈ ℤ²` on a square of side `L`, on the
branch with lower edge `ω0`. -/
noncomputable def planarFreq (ω0 c nr L : ℝ) (n : ℤ × ℤ) : ℝ :=
  fpDispersion ω0 c nr ((2 * Real.pi / L) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))

/-- Weighted mode count `M_eff[W] = ∑_k W(ω_k)` over the single longitudinal branch, with two
transverse polarizations per lattice point. -/
noncomputable def modeCount (ω0 c nr L : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∑' n : (ℤ × ℤ) × Fin 2, W (planarFreq ω0 c nr L n.1)

end

section

open scoped BigOperators Matrix
open MeasureTheory

/-- The strictly harmonic Pauli--Fierz system is positive definite with margin `1 - κ`: molecular
and cavity frequencies are positive, and the symmetric intermolecular interaction satisfies
`xᵀ K_int x ≥ -κ ∑ Ω_i² x_i²` with `0 ≤ κ < 1`. The number `κ` is not unique. For a positive
semidefinite interaction it may be chosen as `0`. The theorem `single_donor_bound` is about one
system. It gives `O(1/N)` along a family of systems with one common `κ` and bounded work. With
positive definiteness alone the constant could grow with `N`. -/
structure HarmonicPF.IsPhysical (H : HarmonicPF) (κ : ℝ) : Prop where
  Ω_pos : ∀ i, 0 < H.Ω i
  ω_pos : ∀ k, 0 < H.ω k
  κ_nonneg : 0 ≤ κ
  κ_lt : κ < 1
  Kint_symm : H.Kint.IsSymm
  Kint_lower : ∀ x : Fin H.N → ℝ,
    -κ * ∑ i, H.Ω i ^ 2 * x i ^ 2 ≤ ∑ i, ∑ j, H.Kint i j * x i * x j

/-- The block-Hadamard system `U = [H, H]` with `M` modes and `N = 2M` molecules, equal molecular
frequencies `Ω`, equal mode frequencies `ω` and `λ² = α/N`. -/
noncomputable def blockHadamard (M : ℕ) (Had : Matrix (Fin M) (Fin M) ℝ) (Ω ω α : ℝ) : HarmonicPF where
  N := M + M
  M := M
  Ω := fun _ => Ω
  ω := fun _ => ω
  lam := fun _ => Real.sqrt (α / (2 * M))
  u := fun k => Fin.append (Had k) (Had k)
  Kint := 0

end

end OpticalCavityChemistryParadox
