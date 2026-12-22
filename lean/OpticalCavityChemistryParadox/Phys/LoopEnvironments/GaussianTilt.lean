-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib

@[expose] public section

/-! # Exponential tilt of a Gaussian law with quadratic damping

For a centered Gaussian vector `X` on a finite-dimensional Euclidean space whose covariance is at most
`g/2`, the law with density proportional to `e^{-|X|²}` has covariance at most `g/(2(1+g))`. In terms of
moment generating functions, `E[e^{-|X|²-2⟨a,X⟩}] ≤ e^{g/(1+g) |a|²} E[e^{-|X|²}]`. -/

namespace OpticalCavityChemistryParadox.LoopEnv

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

/-- Completing the square in one dimension. -/
lemma gaussian_tilt_one_eq {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ x, Real.exp (-x ^ 2 - 2 * a * x) ∂gaussianReal 0 v =
      Real.exp (2 * v / (1 + 2 * v) * a ^ 2) * ∫ x, Real.exp (-x ^ 2) ∂gaussianReal 0 v := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv,
    ← integral_const_mul,
    ← integral_add_right_eq_self (μ := volume) (fun x : ℝ =>
      Real.exp (2 * v / (1 + 2 * v) * a ^ 2) * (gaussianPDFReal 0 v x • Real.exp (-x ^ 2)))
      (2 * a * v / (1 + 2 * v))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal, smul_eq_mul, sub_zero]
  have h1 : (0 : ℝ) < 1 + 2 * v := by linarith
  have key : Real.exp (-x ^ 2 / (2 * v)) * Real.exp (-x ^ 2 - 2 * a * x) =
      Real.exp (2 * v / (1 + 2 * v) * a ^ 2) *
        (Real.exp (-(x + 2 * a * v / (1 + 2 * v)) ^ 2 / (2 * v)) *
          Real.exp (-(x + 2 * a * v / (1 + 2 * v)) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  linear_combination (√(2 * Real.pi * v))⁻¹ * key

/-- The one-dimensional case. -/
lemma gaussian_tilt_one {v : ℝ≥0} {g : ℝ} (hg : 0 ≤ g) (hvg : (v : ℝ) ≤ g / 2) (a : ℝ) :
    ∫ x, Real.exp (-x ^ 2 - 2 * a * x) ∂gaussianReal 0 v ≤
      Real.exp (g / (1 + g) * a ^ 2) * ∫ x, Real.exp (-x ^ 2) ∂gaussianReal 0 v := by
  have hv0 : (0 : ℝ) ≤ v := v.2
  by_cases hv : v = 0
  · subst hv
    simp only [gaussianReal_zero_var, integral_dirac]
    have : 0 ≤ g / (1 + g) * a ^ 2 := by positivity
    simpa using this
  · rw [gaussian_tilt_one_eq hv]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => (Real.exp_pos _).le)
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg a))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Coordinates in an orthonormal basis that diagonalizes the covariance factor the integral. -/
lemma gaussian_tilt_factor (ρ : Measure E) {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    (hind : iIndepFun (fun i x => ⟪e i, x⟫) ρ) (a : E) :
    ∫ x, Real.exp (-‖x‖ ^ 2 - 2 * ⟪a, x⟫) ∂ρ =
      ∏ i, ∫ y, Real.exp (-y ^ 2 - 2 * ⟪e i, a⟫ * y) ∂(ρ.map fun x => ⟪e i, x⟫) := by
  have hm : ∀ i, Measurable fun x : E => ⟪e i, x⟫ := fun i => by fun_prop
  have hexp : ∀ x : E, Real.exp (-‖x‖ ^ 2 - 2 * ⟪a, x⟫) =
      ∏ i, Real.exp (-⟪e i, x⟫ ^ 2 - 2 * ⟪e i, a⟫ * ⟪e i, x⟫) := by
    intro x
    rw [← Real.exp_sum]
    congr 1
    have h1 : ‖x‖ ^ 2 = ∑ i, ⟪e i, x⟫ ^ 2 := (e.sum_sq_inner_right x).symm
    have h2 : ⟪a, x⟫ = ∑ i, ⟪e i, a⟫ * ⟪e i, x⟫ := by
      rw [← e.sum_inner_mul_inner a x]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hexp]
  rw [hind.integral_fun_prod_comp (f := fun i y => Real.exp (-y ^ 2 - 2 * ⟪e i, a⟫ * y))
    (fun i => (hm i).aemeasurable)
    (fun i => (by fun_prop : Continuous fun y : ℝ =>
      Real.exp (-y ^ 2 - 2 * ⟪e i, a⟫ * y)).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_map (hm i).aemeasurable (by fun_prop : Continuous fun y : ℝ =>
      Real.exp (-y ^ 2 - 2 * ⟪e i, a⟫ * y)).aestronglyMeasurable]

/-- **Gaussian screening bound.** For a centered Gaussian law with covariance at most `g/2`,
`E[e^{-|X|²-2⟨a,X⟩}] ≤ e^{g/(1+g) |a|²} E[e^{-|X|²}]`. -/
theorem gaussian_tilt (ρ : Measure E) [IsGaussian ρ] (hmean : ∀ a : E, ∫ x, ⟪a, x⟫ ∂ρ = 0)
    {g : ℝ} (hg : 0 ≤ g) (hvar : ∀ a : E, ∫ x, ⟪a, x⟫ ^ 2 ∂ρ ≤ g / 2 * ‖a‖ ^ 2) (a : E) :
    ∫ x, Real.exp (-‖x‖ ^ 2 - 2 * ⟪a, x⟫) ∂ρ ≤
      Real.exp (g / (1 + g) * ‖a‖ ^ 2) * ∫ x, Real.exp (-‖x‖ ^ 2) ∂ρ := by
  have hL2 : MemLp id 2 ρ := IsGaussian.memLp_two_id
  have hT : (covarianceOperator ρ).toLinearMap.IsSymmetric :=
    isPositive_covarianceOperator.isSymmetric
  let e := hT.eigenvectorBasis rfl
  have hG : HasGaussianLaw (fun (x : E) i => ⟪e i, x⟫) ρ :=
    IsGaussian.hasGaussianLaw_id.map_fun (ContinuousLinearMap.pi fun i => innerSL ℝ (e i))
  have hind : iIndepFun (fun i x => ⟪e i, x⟫) ρ := by
    refine hG.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
    simp only [covariance, hmean, sub_zero]
    rw [← covarianceOperator_inner hL2]
    have : covarianceOperator ρ (e i) = (hT.eigenvalues rfl i) • e i :=
      hT.apply_eigenvectorBasis rfl i
    rw [this, real_inner_smul_left, e.orthonormal.2 hij, mul_zero]
  have hlaw : ∀ i, ρ.map (fun x => ⟪e i, x⟫) =
      gaussianReal 0 (Var[fun x => ⟪e i, x⟫; ρ]).toNNReal := by
    intro i
    have := (hG.eval i).map_eq_gaussianReal
    rwa [hmean] at this
  have hv : ∀ i, ((Var[fun x => ⟪e i, x⟫; ρ]).toNNReal : ℝ) ≤ g / 2 := by
    intro i
    rw [Real.coe_toNNReal _ (variance_nonneg _ _),
      variance_of_integral_eq_zero (by fun_prop) (hmean _)]
    simpa [e.orthonormal.1 i] using hvar (e i)
  have h0 : ∫ x, Real.exp (-‖x‖ ^ 2) ∂ρ = ∫ x, Real.exp (-‖x‖ ^ 2 - 2 * ⟪(0 : E), x⟫) ∂ρ := by simp
  rw [h0, gaussian_tilt_factor ρ e hind, gaussian_tilt_factor ρ e hind, ← e.sum_sq_inner_right a,
    Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun x => (Real.exp_pos _).le)
    fun i _ => ?_
  rw [hlaw i]
  simpa using gaussian_tilt_one hg (hv i) ⟪e i, a⟫

end OpticalCavityChemistryParadox.LoopEnv
