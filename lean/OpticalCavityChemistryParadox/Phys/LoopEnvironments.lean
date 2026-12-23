-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.LoopBarrier
public import OpticalCavityChemistryParadox.Phys.LogConcaveEnvironment
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Matrix.PosDef

import OpticalCavityChemistryParadox.Phys.LoopEnvironments.Gaussian
import OpticalCavityChemistryParadox.Phys.LoopEnvironments.Quartic
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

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
  refine LoopEnv.subGaussian_of_finite hS hβ hdip hdip' 1 fun w F₀ => ⟨F₀, le_rfl, ?_⟩
  refine LoopEnv.finite_of_anderson hdip' F₀ (fun a => ?_) w
  have : IsProbabilityMeasure (X.law.map (loopEnvModes X C F₀)) :=
    (Measure.isProbabilityMeasure_map_iff
      (LoopEnv.measurable_modeVec hdip' F₀).aemeasurable).2 inferInstance
  exact anderson_gaussian_weight _ (hlc F₀) (LoopEnv.normSqForm _)
    (fun v => by rw [LoopEnv.normSqForm_apply]; positivity) a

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
  have hcov : ∀ n, loopEnvCov X C n = LoopEnv.modeCov X Cᶜ n := fun _ => rfl
  simp only [hcov]
  refine ⟨fun n _ => LoopEnv.posSemidef_modeCov hS hβ hdip' hfl n,
    ⟨∑ k, β * S.lam k ^ 2 * LoopEnv.dipVar X Cᶜ k, ?_, fun n _ => ?_⟩, fun g hg0 hg => ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (LoopEnv.dipVar_nonneg k)
  · exact (LoopEnv.posSemidef_sub_iff hS hβ hdip' hfl _ n).2
      (LoopEnv.modeComb_sq_le hS hβ hdip' hfl n)
  · exact (div_lt_one (by linarith)).2 (by linarith)
  · refine LoopEnv.subGaussian_of_finite hS hβ hdip hdip' _ fun w F₀ => ?_
    obtain ⟨F, hF₀, hF⟩ := LoopEnv.exists_symm_superset F₀
    exact ⟨F, hF₀, LoopEnv.finite_of_gaussian hS hβ hdip' hfl hg0
      (fun n hn => (LoopEnv.posSemidef_sub_iff hS hβ hdip' hfl g n).1 (hg n hn)) hF (hG F) w⟩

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
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = β * max α_max 0 * M * (c1 ^ 2 + c0 ^ 2) := ⟨_, rfl⟩
  refine ⟨a0 / β * (Real.exp (A + β * b / 2 + A ^ 2 / (2 * β * a)) * max J 0 / p0), ⌈a0⌉₊, ?_⟩
  intro S C X hS hM hN α hscal hdip VC Q hVC _ hquart hgrow W c hlaw hJ I _ hE
  exact LoopEnv.quartic_cumulant hS hβ ha hp0 ha0 (Nat.ceil_le.1 hN) hscal hdip hVC hquart hgrow
    W c hlaw hJ _ hE (by rw [hA, hM])

end OpticalCavityChemistryParadox
