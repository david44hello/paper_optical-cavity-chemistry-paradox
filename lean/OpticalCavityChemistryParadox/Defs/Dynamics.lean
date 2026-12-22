-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.System
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory

/-! ## Equations of motion behind Theorem 3.3(a) -/

/-- Laplace transform `f̂(z) = ∫_0^∞ e^{-zt} f(t) dt`. -/
noncomputable def laplaceT (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * t) * f t

/-- `e^{-zt} f(t)` is integrable on `t > 0`. -/
def LaplaceConv (f : ℝ → ℂ) (z : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * f t) (Set.Ioi 0)

/-- The function `√2 q₀ sech(ω_b t)`. If `ω_b² = 4 E_b q₀²` with `E_b, q₀, ω_b > 0`, it is the
homoclinic trajectory `Q_sep(t)` of a unit mass in the quartic barrier `V(Q) = E_b (Q² - q₀²)²`
(`separatrix_solves`). -/
noncomputable def separatrix (q0 ω_b t : ℝ) : ℝ := Real.sqrt 2 * q0 / Real.cosh (ω_b * t)

/-- Fourier transform `ṽ(ω) = ∫ e^{iωt} v(t) dt` of the separatrix velocity. -/
noncomputable def separatrixVelFT (q0 ω_b ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * ω * t) * ((deriv (separatrix q0 ω_b) t : ℝ) : ℂ)

/-! ## Thermal averages in harmonic clusters, Theorem 3.3(b) -/

/-- Classical thermal average `⟨f⟩ = ∫ f e^{-βU} / ∫ e^{-βU}` on configuration space. -/
noncomputable def thermalAvg {n : ℕ} (β : ℝ) (U f : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ x, f x * Real.exp (-β * U x)) / ∫ x, Real.exp (-β * U x)

/-- Cluster of identical oscillators with difference-squared alignment
`V_align = K/(2 n) ∑_{i<j} (x_i - x_j)²`. -/
noncomputable def alignedCluster (n : ℕ) (ω_mol K : ℝ) (x : Fin n → ℝ) : ℝ :=
  ω_mol ^ 2 / 2 * ∑ i, x i ^ 2 +
    K / (2 * n) * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (x i - x j) ^ 2

/-- Softening mean-field cluster `a/2 ∑ x_i² - J/(2n) (∑ x_i)²`. -/
noncomputable def softenedCluster (n : ℕ) (a J : ℝ) (x : Fin n → ℝ) : ℝ :=
  a / 2 * ∑ i, x i ^ 2 - J / (2 * n) * (∑ i, x i) ^ 2

/-- Static Kirkwood factor `g_K = ⟨(∑ x_i)²⟩ / (n ⟨x_i²⟩)`. -/
noncomputable def kirkwoodFactor (n : ℕ) (β : ℝ) (U : (Fin n → ℝ) → ℝ) (i : Fin n) : ℝ :=
  thermalAvg β U (fun x => (∑ j, x j) ^ 2) / (n * thermalAvg β U fun x => x i ^ 2)

/-! ## Harmonic Pauli--Fierz dynamics and thermostats, Proposition 3.4(ii) -/

/-- `N` harmonic molecules with unit mass, frequencies `Ω_i`, dipole `μ_i(x) = x` and harmonic
intermolecular interaction `½ xᵀ K_int x`, coupled to `M` modes. Coordinates are `(x, q)`. -/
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
coordinates in a smooth potential `U`, with friction and temperature `(γ_m, T_mol)` on the molecules
and `(γ_c, T_cav)` on the modes, applied to a test function of `(x, p)`. The index set is
`Fin n ⊕ Fin M`. -/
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

end OpticalCavityChemistryParadox
