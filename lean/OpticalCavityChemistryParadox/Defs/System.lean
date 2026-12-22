-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Core
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Logic.Function.DependsOn

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory

/-! ## The Pauli--Fierz system of Section 2, Eqs. (1)--(3) -/

/-- The data of the untruncated nuclear Pauli--Fierz model, Eqs. (1)--(2): `N` molecules, where
molecule `i` has `d i` nuclear coordinates, and `M` cavity modes. The position `r_i` of a molecule
enters only through the real mode profile `u k i = u_k(r_i)`. -/
structure PFSystem where
  /-- Number of molecules. -/
  N : ℕ
  /-- Number of cavity modes. -/
  M : ℕ
  /-- Number of nuclear coordinates of molecule `i`. -/
  d : Fin N → ℕ
  /-- Nuclear masses. -/
  mass : (i : Fin N) → Fin (d i) → ℝ
  /-- Potential energy of molecule `i` (arbitrary, molecules may differ). -/
  Vmol : (i : Fin N) → (Fin (d i) → ℝ) → ℝ
  /-- Intermolecular interaction `V_int(x_1, …, x_N)`. -/
  Vint : ((i : Fin N) → Fin (d i) → ℝ) → ℝ
  /-- Mode profile `u_k(r_i)`. -/
  u : Fin M → Fin N → ℝ
  /-- Projected molecular dipole `μ_{i,k}(x_i)`. -/
  dipole : (i : Fin N) → Fin M → (Fin (d i) → ℝ) → ℝ
  /-- Cavity frequencies `ω_k`. -/
  ω : Fin M → ℝ
  /-- Mode-volume couplings `λ_k`. -/
  lam : Fin M → ℝ
  /-- Matsubara damping kernel `γ̂_{c,k}(ν)` of the bath of mode `k`. -/
  γhat : Fin M → ℝ → ℝ

namespace PFSystem

variable (S : PFSystem)

/-- Nuclear configurations `x = (x_1, …, x_N)`. -/
abbrev Conf : Type := (i : Fin S.N) → Fin (S.d i) → ℝ

/-- Potential part of `H_mat`, Eq. (2): `∑ V_{mol,i}(x_i) + V_int(x)`. -/
noncomputable def V (x : S.Conf) : ℝ := (∑ i, S.Vmol i (x i)) + S.Vint x

/-- Collective dipole `M_k(x) = ∑_i u_k(r_i) μ_{i,k}(x_i)`, Eq. (2). -/
noncomputable def dip (k : Fin S.M) (x : S.Conf) : ℝ := ∑ i, S.u k i * S.dipole i k (x i)

/-- Standing assumptions of Section 2: positive masses and frequencies, nonnegative couplings and
damping kernels, measurable potential and dipoles. -/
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

end PFSystem

/-! ## Classical statistical mechanics, Theorem 3.1(a) -/

/-- Unnormalized Gibbs measure `e^{-β H} dz` on a phase space. -/
noncomputable def gibbsMeasure {E : Type*} [MeasureSpace E] (β : ℝ) (H : E → ℝ) : Measure E :=
  volume.withDensity fun z => ENNReal.ofReal (Real.exp (-β * H z))

/-- Free energy `F = -β⁻¹ ln Z`. -/
noncomputable def freeEnergy (β : ℝ) (Z : ℝ≥0∞) : ℝ := -(1 / β) * Real.log Z.toReal

namespace PFSystem

variable (S : PFSystem)

/-- Coordinates of explicit Caldeira--Leggett baths, one finite bath per cavity mode. -/
abbrev BathConf {M : ℕ} (bath : Fin M → CavityBathMode) : Type := (k : Fin M) → Fin (bath k).B → ℝ

/-- Matter phase space `(x, p)`. -/
abbrev MatterPhase : Type := S.Conf × S.Conf

/-- Cavity and bath phase space `((q_c, p_c), (y, p_y))`. -/
abbrev CavityPhase (bath : Fin S.M → CavityBathMode) : Type :=
  ((Fin S.M → ℝ) × (Fin S.M → ℝ)) × (BathConf bath × BathConf bath)

/-- `H_mat(x, p) = ∑_i H_{mol,i}(x_i, p_i) + V_int(x)`, Eq. (2), for arbitrary molecular
Hamiltonians `H_{mol,i}`. -/
noncomputable def classicalHmat
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ) (z : S.MatterPhase) : ℝ :=
  (∑ i, Hmol i (z.1 i) (z.2 i)) + S.Vint z.1

/-- Cavity and bath energy at given dipoles `D_k`: the last two sums of Eq. (1), with exact static
counterterms in the baths. -/
noncomputable def classicalHcav (bath : Fin S.M → CavityBathMode) (D : Fin S.M → ℝ)
    (c : S.CavityPhase bath) : ℝ :=
  ∑ k, (cavityModeHamiltonian (S.ω k) (S.lam k) (D k) (c.1.1 k) (c.1.2 k) +
    bathHamiltonian (bath k) (c.1.1 k) (c.2.1 k) (c.2.2 k))

/-- The full classical Pauli--Fierz Hamiltonian, Eq. (1). -/
noncomputable def classicalHPF
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (bath : Fin S.M → CavityBathMode) (z : S.MatterPhase × S.CavityPhase bath) : ℝ :=
  S.classicalHmat Hmol z.1 + S.classicalHcav bath (fun k => S.dip k z.1.1) z.2

end PFSystem

/-! ## Finite-`P` ring-polymer path integrals, Theorem 3.1(b)--(c) -/

section Beads

variable (β hbar : ℝ) (P : ℕ) [NeZero P]

/-- Spring exponent of one coordinate of mass `m` on a closed path of `P` beads:
`(m P / (2 β ħ²)) ∑_s (z_{s+1} - z_s)²`, with cyclic indices. -/
noncomputable def springExponent (m : ℝ) (z : Fin P → ℝ) : ℝ :=
  m * P / (2 * β * hbar ^ 2) * ∑ s, (z (s + 1) - z s) ^ 2

/-- Trotter prefactor `(m P / (2 π β ħ²))^{P/2}` of one coordinate of mass `m`. -/
noncomputable def beadPrefactor (m : ℝ) : ℝ :=
  (m * P / (2 * Real.pi * β * hbar ^ 2)) ^ ((P : ℝ) / 2)

/-- Matsubara damping kernel of a finite Caldeira--Leggett bath with counterterm:
`γ̂(ν) = ∑_α c_α² ν / (m_α ω_α² (ω_α² + ν²))`. -/
noncomputable def bathKernel (b : CavityBathMode) (ν : ℝ) : ℝ :=
  ∑ a, b.c a ^ 2 * ν / (b.m a * b.ω a ^ 2 * (b.ω a ^ 2 + ν ^ 2))

namespace PFSystem

variable (S : PFSystem)

/-- Exponent `S_mat[x] / ħ` of the bare matter ring polymer. -/
noncomputable def matterExponent (x : Fin P → S.Conf) : ℝ :=
  (∑ i, ∑ a, springExponent β hbar P (S.mass i a) fun s => x s i a) + β / P * ∑ s, S.V (x s)

/-- Exponent `S_cav[q; D] / ħ` of the cavity beads at a given dipole path `D`, after the baths have
been integrated out into the damping kernels `γ̂_{c,k}`: the sum over modes and Matsubara indices of
the quadratic action in the proof of Theorem 3.1(b). -/
noncomputable def cavityExponent (D : Fin P → Fin S.M → ℝ) (q : Fin P → Fin S.M → ℝ) : ℝ :=
  ∑ k, ∑ n : Fin P, cavityMatsubaraAction β hbar (S.ω k)
    (S.γhat k (ringPolymerFreq P β hbar n)) (S.lam k) (ringPolymerFreq P β hbar n)
    (dftCoeff (fun s => q s k) n) (dftCoeff (fun s => D s k) n) / hbar

/-- Exponent of the cavity and explicit bath beads, read off directly from Eq. (1): springs of all
cavity and bath coordinates and the potential `ω_k²/2 (q_k + (λ_k/ω_k) D_k)²` plus the baths with
counterterms. -/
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

/-- Path measure of the full ring polymer with explicit bath beads, in the coordinates
`((x, q_c), y)`. -/
noncomputable def pfBathMeasure (bath : Fin S.M → CavityBathMode) :
    Measure (((Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) × (Fin P → BathConf bath)) :=
  ENNReal.ofReal (((∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a)) *
      ∏ _k : Fin S.M, beadPrefactor β hbar P 1) *
      ∏ k, ∏ a, beadPrefactor β hbar P ((bath k).m a)) •
    volume.withDensity fun z => ENNReal.ofReal
      (Real.exp (-(S.matterExponent β hbar P z.1.1 +
        S.cavityBathExponent β hbar P bath (S.dipPath P z.1.1) z.1.2 z.2)))

/-- Trotter partition function of the bare bath oscillators for `P` beads. It does not depend on the
matter, on the cavity or on the couplings `λ_k`. -/
noncomputable def ZbathFree {M : ℕ} (bath : Fin M → CavityBathMode) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ k, ∏ a, beadPrefactor β hbar P ((bath k).m a)) *
    ∫⁻ y : Fin P → BathConf bath, ENNReal.ofReal (Real.exp (-((∑ k, ∑ a,
      springExponent β hbar P ((bath k).m a) fun s => y s k a) +
        β / P * ∑ s, ∑ k, ∑ a, (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 * y s k a ^ 2)))

/-- `Z_mat` for `P` beads. -/
noncomputable def Zmat : ℝ≥0∞ := S.matterMeasure β hbar P Set.univ

/-- `Z_PF` for `P` beads. -/
noncomputable def ZPF : ℝ≥0∞ := S.pfMeasure β hbar P Set.univ

/-- `Z_{cav,free}` for `P` beads. -/
noncomputable def ZcavFree : ℝ≥0∞ := S.cavityFreeMeasure β hbar P Set.univ

/-- Matter path partition function restricted to an event `E` of matter paths, for example a window
of centroid polarizations. -/
noncomputable def ZmatOn (E : Set (Fin P → S.Conf)) : ℝ≥0∞ := S.matterMeasure β hbar P E

/-- Pauli--Fierz partition function restricted to an event `E` of matter paths. -/
noncomputable def ZPFOn (E : Set (Fin P → S.Conf)) : ℝ≥0∞ :=
  S.pfMeasure β hbar P (Prod.fst ⁻¹' E)

/-- Total cavity free-energy shift `ΔF_PF = F_PF - (F_mat + F_{cav,free})`. -/
noncomputable def ΔFPF : ℝ :=
  freeEnergy β (S.ZPF β hbar P) -
    (freeEnergy β (S.Zmat β hbar P) + freeEnergy β (S.ZcavFree β hbar P))

/-- Normalized bare matter path law `⟨·⟩_mat`. -/
noncomputable def matterLaw : Measure (Fin P → S.Conf) :=
  (S.Zmat β hbar P)⁻¹ • S.matterMeasure β hbar P

/-- Normalized Pauli--Fierz path law `⟨·⟩_PF`. -/
noncomputable def pfLaw : Measure ((Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) :=
  (S.ZPF β hbar P)⁻¹ • S.pfMeasure β hbar P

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

/-- Centroid polarization per molecule of mode `k`: `M_k^{(0)}[x] / N`. -/
noncomputable def centroidPolarization (k : Fin S.M) (x : Fin P → S.Conf) : ℝ :=
  (P : ℝ)⁻¹ * (∑ s, S.dip k (x s)) / S.N

/-- Window of matter paths whose centroid polarization is within `δ` of `m` for all modes in `K`. -/
def polWindow (K : Finset (Fin S.M)) (m δ : ℝ) : Set (Fin P → S.Conf) :=
  {x | ∀ k ∈ K, |S.centroidPolarization P k x - m| ≤ δ}

/-! ### Reacting unit and environment, Theorem 3.1(c) -/

/-- Dipole of the molecules in `C`: `M_{k,C}(x) = ∑_{i ∈ C} u_k(r_i) μ_{i,k}(x_i)`. -/
noncomputable def dipOn (C : Finset (Fin S.N)) (k : Fin S.M) (x : S.Conf) : ℝ :=
  ∑ i ∈ C, S.u k i * S.dipole i k (x i)

/-- Cavity-only coupling between the reacting unit `C` and the environment `Cᶜ`:
the matter potential splits as `V = V_C + V_env` with `V_C` a function of the coordinates of `C` only
and `V_env` a function of the remaining coordinates only. -/
def CavityOnlyCoupling (C : Finset (Fin S.N)) : Prop :=
  ∃ VC VE : S.Conf → ℝ, Measurable VC ∧ Measurable VE ∧ DependsOn VC (C : Set (Fin S.N)) ∧
    DependsOn VE ((C : Set (Fin S.N))ᶜ) ∧ ∀ x, S.V x = VC x + VE x

/-- `A_k^{(n)}[x] = (β/2 λ_k² w_k(ν̃_n))^{1/2} M_{k,C}^{(n)}` for the molecules in `C`. With `Cᶜ` in
place of `C` this is `B_k^{(n)}`. -/
noncomputable def scaledMode (C : Finset (Fin S.N)) (k : Fin S.M) (n : Fin P)
    (x : Fin P → S.Conf) : ℂ :=
  (Real.sqrt (β / 2 * S.lam k ^ 2 * S.beadWeight β hbar P k n) : ℂ) *
    dftCoeff (fun s => S.dipOn C k (x s)) n

/-- `𝒜[x_C] = ∑_k ∑_{n ≠ 0} |A_k^{(n)}|²`. -/
noncomputable def quadAction (C : Finset (Fin S.N)) (x : Fin P → S.Conf) : ℝ :=
  ∑ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), ‖S.scaledMode β hbar P C k n x‖ ^ 2

/-- `Re ∑_k ∑_{n ≠ 0} A_k^{(n)*} B_k^{(n)}`, with `A` read off the path `x` and `B` off the path
`x'`. -/
noncomputable def crossTerm (C : Finset (Fin S.N)) (x x' : Fin P → S.Conf) : ℝ :=
  ∑ k, ∑ n ∈ Finset.univ.erase (0 : Fin P),
    (star (S.scaledMode β hbar P C k n x) * S.scaledMode β hbar P Cᶜ k n x').re

/-- Cavity-dressed environment average `E_{P̃_env}[f]`, with `dP̃_env ∝ e^{-∑|B|²} dP_{mat,env}`. -/
noncomputable def dressedEnv (C : Finset (Fin S.N)) (f : (Fin P → S.Conf) → ℝ) : ℝ :=
  (∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P)⁻¹ *
    ∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) * f x ∂S.matterLaw β hbar P

/-- The sub-Gaussian tail bound of Theorem 3.1(c), for almost every reacting-unit path. -/
def SubGaussianEnv (C : Finset (Fin S.N)) (Cenv : ℝ) : Prop :=
  ∀ᵐ x ∂S.matterLaw β hbar P,
    S.dressedEnv β hbar P C (fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x')) ≤
      Real.exp (2 * Cenv * S.quadAction β hbar P C x)

/-- The event that the centroid of the reaction coordinate `Q` lies in `I`. -/
def centroidEvent (Q : S.Conf → ℝ) (I : Set ℝ) : Set (Fin P → S.Conf) :=
  {x | (P : ℝ)⁻¹ * ∑ s, Q (x s) ∈ I}

/-- Conditional matter average `⟨f⟩_{mat | Q ∈ I}`. -/
noncomputable def condAvg (Q : S.Conf → ℝ) (I : Set ℝ) (f : (Fin P → S.Conf) → ℝ) : ℝ :=
  ∫ x, f x ∂(ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I))

/-- `Λ_Q(a) = β⁻¹ ln ⟨e^{a 𝒜}⟩_{mat | Q}`. -/
noncomputable def condCumulant (C : Finset (Fin S.N)) (Q : S.Conf → ℝ) (I : Set ℝ) (a : ℝ) : ℝ :=
  1 / β * Real.log (S.condAvg β hbar P Q I fun x => Real.exp (a * S.quadAction β hbar P C x))

/-- Free energy at centroid value `Q ∈ I`, bare matter. -/
noncomputable def FmatAt (Q : S.Conf → ℝ) (I : Set ℝ) : ℝ :=
  freeEnergy β (S.ZmatOn β hbar P (S.centroidEvent P Q I))

/-- Free energy at centroid value `Q ∈ I`, full Pauli--Fierz system. -/
noncomputable def FPFAt (Q : S.Conf → ℝ) (I : Set ℝ) : ℝ :=
  freeEnergy β (S.ZPFOn β hbar P (S.centroidEvent P Q I))

/-- Quantum centroid barrier shift `ΔΔF‡ = ΔF‡_PF - ΔF‡_mat` between a reactant window `IR` and a
barrier window `ITS` of the reaction coordinate. -/
noncomputable def barrierShift (Q : S.Conf → ℝ) (IR ITS : Set ℝ) : ℝ :=
  (S.FPFAt β hbar P Q ITS - S.FPFAt β hbar P Q IR) -
    (S.FmatAt β hbar P Q ITS - S.FmatAt β hbar P Q IR)

omit [NeZero P] in
/-- The same system with the molecules in `C` decoupled from the cavity. -/
def decouple (C : Finset (Fin S.N)) : PFSystem :=
  { S with u := fun k i => if i ∈ C then 0 else S.u k i }

end PFSystem

end Beads

end OpticalCavityChemistryParadox
