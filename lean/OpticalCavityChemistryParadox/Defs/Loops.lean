-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.System
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ## Continuous imaginary time, Theorem 3.1(b)--(c)

Imaginary time runs over the circle of length `β ħ`. Averages over the circle use the normalized
Haar measure, so `∫ f = (β ħ)⁻¹ ∫_0^{βħ} f(τ) dτ`. -/

/-- Matsubara frequency `ν_n = 2 π n / (β ħ)` for `n ∈ ℤ`. -/
noncomputable def matsubaraFreq (β hbar : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / (β * hbar)

section Circle

variable {T : ℝ} [Fact (0 < T)]

/-- Matsubara coefficient `f^{(n)} = (β ħ)⁻¹ ∫_0^{βħ} e^{i ν_n τ} f(τ) dτ`. -/
noncomputable def matsubaraCoeff (f : AddCircle T → ℝ) (n : ℤ) : ℂ :=
  ∫ t : AddCircle T, (fourier n t : ℂ) * (f t : ℂ) ∂AddCircle.haarAddCircle

end Circle

namespace PFSystem

variable (S : PFSystem) (β hbar : ℝ) [Fact (0 < β * hbar)]

/-- A realization of the bare matter Euclidean path measure: a probability space of continuous
closed paths `x(τ)` in configuration space, with measure-preserving maps `rot a` that rotate imaginary
time. The positive path measure of `Tr e^{-β H_mat}` for distinguishable nuclei (Feynman--Kac) is of
this kind. No other property of it is used. -/
structure MatterLoops where
  /-- Sample space of closed paths. -/
  Ω : Type
  /-- Its σ-algebra. -/
  mΩ : MeasurableSpace Ω
  /-- The normalized path measure. -/
  law : @Measure Ω mΩ
  /-- It is a probability measure. -/
  prob : @IsProbabilityMeasure Ω mΩ law
  /-- The path `τ ↦ x(τ)`. -/
  path : Ω → AddCircle (β * hbar) → S.Conf
  continuous_path : ∀ w, Continuous (path w)
  measurable_path : ∀ t, @Measurable Ω S.Conf mΩ _ fun w => path w t
  /-- Rotation of imaginary time by `a`. -/
  rot : AddCircle (β * hbar) → Ω → Ω
  measurePreserving_rot : ∀ a, @MeasurePreserving Ω Ω mΩ mΩ (rot a) law law
  path_rot : ∀ a w t, path (rot a w) t = path w (t + a)

attribute [instance] MatterLoops.mΩ MatterLoops.prob

/-- A realization of the free path measure of the damped cavity modes by random square-integrable
closed paths `q_k(τ)`. The laws are those of the smeared coordinates `∫ q_k f` with continuous `f`.
For a physical system and `β > 0`, each of them is a centered Gaussian with variance
`∑_n |f^{(n)}|² / (β (ν_n² + |ν_n| γ̂_k(|ν_n|) + ω_k²))`, and those of different modes are
independent. Values on a null set of times are not constrained, so neither is the law of `q_k(τ)` at a
single time. `loop_bath_identity` proves that this law is what remains of an undamped mode and its
explicit bath after the bath has been integrated out. -/
structure CavityLoops where
  /-- Sample space. -/
  Ω : Type
  /-- Its σ-algebra. -/
  mΩ : MeasurableSpace Ω
  /-- The normalized free cavity path measure. -/
  law : @Measure Ω mΩ
  /-- It is a probability measure. -/
  prob : @IsProbabilityMeasure Ω mΩ law
  /-- The path `τ ↦ q_k(τ)`. -/
  path : Fin S.M → Ω → AddCircle (β * hbar) → ℝ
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

/-- Exponent of the light--matter coupling along a pair of paths. It is the difference between the
Pauli--Fierz cavity potential `ω²/2 (q + (λ/ω) M)²` and the free one `ω²/2 q²`, integrated over
imaginary time and divided by `ħ`. -/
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

/-- Effective action `ΔS_eff[x]` of Eq. (6) in continuous imaginary time, summed over `n ≠ 0`. -/
noncomputable def loopEffectiveAction (X : S.MatterLoops β hbar) (w : X.Ω) : ℝ :=
  β * hbar / 2 * ∑ k, S.lam k ^ 2 *
    ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2

/-- Free-energy shift `ΔF_PF = -β⁻¹ ln (Z_PF / (Z_mat Z_{cav,free}))` in continuous imaginary
time. -/
noncomputable def loopΔF (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) : ℝ :=
  -(1 / β) * Real.log (loopZRatio X Q)

/-- Centroid polarization per molecule `M_k^{(0)}[x] / N` of a matter loop. -/
noncomputable def MatterLoops.centroidPolarization (X : S.MatterLoops β hbar) (k : Fin S.M)
    (w : X.Ω) : ℝ := (∫ t, X.dipPath k w t ∂AddCircle.haarAddCircle) / S.N

/-! ### Reacting unit and environment in continuous imaginary time, Theorem 3.1(c) -/

variable (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))

/-- The paths of the molecules in `C`. -/
def MatterLoops.pathOn (w : X.Ω) :
    (i : {i : Fin S.N // i ∈ C}) → AddCircle (β * hbar) → Fin (S.d i) → ℝ :=
  fun i t => X.path w t i

/-- Cavity-only coupling for loops: the paths of `C` and of the environment are independent under the
bare matter law. This is a hypothesis on `X.law`. `MatterLoops` takes that law as given and does not
derive it from `S.Vint`. In the physical model it expresses `V_int(x_C, x_env) = 0`, because the bare
path measure is then a product. -/
def MatterLoops.CavityOnlyCoupling : Prop :=
  IndepFun (X.pathOn C) (X.pathOn Cᶜ) X.law

/-- `A_k^{(n)}` for the molecules in `C`, and `B_k^{(n)}` with `Cᶜ` in place of `C`. -/
noncomputable def loopScaledMode (k : Fin S.M) (n : ℤ) (w : X.Ω) : ℂ :=
  (Real.sqrt (β / 2 * S.lam k ^ 2 * S.loopWeight β hbar k n) : ℂ) *
    matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n

/-- `𝒜[x_C] = ∑_k ∑_{n ≠ 0} |A_k^{(n)}|²`. -/
noncomputable def loopQuadAction (w : X.Ω) : ℝ :=
  ∑ k, ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2

/-- `Re ∑_k ∑_{n ≠ 0} A_k^{(n)*} B_k^{(n)}`, with `A` from the loop `w` and `B` from `w'`. -/
noncomputable def loopCrossTerm (w w' : X.Ω) : ℝ :=
  ∑ k, ∑' n : {n : ℤ // n ≠ 0},
    (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re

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

/-- Barrier shift `ΔΔF‡` in continuous imaginary time. `-β⁻¹ ln (loopZRatioOn E)` is
`F_PF(E) - F_mat - F_{cav,free}` and `-β⁻¹ ln (law E)` is `F_mat(E) - F_mat`. -/
noncomputable def loopBarrierShift (Y : S.CavityLoops β hbar) (Q : S.Conf → ℝ) (IR ITS : Set ℝ) :
    ℝ :=
  (-(1 / β) * Real.log (loopZRatioOn X Y (loopCentroidEvent X Q ITS)) -
      -(1 / β) * Real.log (loopZRatioOn X Y (loopCentroidEvent X Q IR))) -
    (-(1 / β) * Real.log (X.law.real (loopCentroidEvent X Q ITS)) -
      -(1 / β) * Real.log (X.law.real (loopCentroidEvent X Q IR)))

end PFSystem

end OpticalCavityChemistryParadox
