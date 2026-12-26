-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.Complex.Basic

import Mathlib

@[expose] public section

/-! # Exponential tilts of centered Gaussian laws

A centered Gaussian law weighted with `e^{L}` is the same law translated by the covariance vector of
`L`. Applied to a Gaussian weight `e^{-∑|b|²}` this evaluates `E[e^{-∑|b|² - 2 Re ∑ a* b}]` without
diagonalizing the covariance. -/

namespace OpticalCavityChemistryParadox.GaussianEnv

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section Tilt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_exp_dual (μ : Measure E) [IsGaussian μ] (L : StrongDual ℝ E) :
    Integrable (fun z => Real.exp (L z)) μ := by
  have h := integrable_exp_mul_gaussianReal (μ := μ[L]) (v := Var[L; μ].toNNReal) 1
  rw [← IsGaussian.map_eq_gaussianReal L, integrable_map_measure (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def] using h

lemma integral_exp_dual (μ : Measure E) [IsGaussian μ] (L : StrongDual ℝ E)
    (h0 : ∫ z, L z ∂μ = 0) :
    ∫ z, Real.exp (L z) ∂μ = Real.exp ((∫ z, L z * L z ∂μ) / 2) := by
  have h := mgf_gaussianReal (p := μ) (X := L) (μ := μ[L]) (v := Var[L; μ].toNNReal)
    ⟨by fun_prop, IsGaussian.map_eq_gaussianReal L⟩ 1
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), h0,
    variance_of_integral_eq_zero (by fun_prop) h0] at h
  simpa [mgf, pow_two] using h

lemma integrable_dual_mul (μ : Measure E) [IsGaussian μ] (L L' : StrongDual ℝ E) :
    Integrable (fun z => L z * L' z) μ :=
  (IsGaussian.memLp_dual μ L 2 (by simp)).integrable_mul (IsGaussian.memLp_dual μ L' 2 (by simp))

/-- The second moment of `t L' + L`. -/
lemma integral_comb_sq (μ : Measure E) [IsGaussian μ] (L L' : StrongDual ℝ E) (t : ℝ) :
    ∫ z, (t • L' + L) z * (t • L' + L) z ∂μ =
      t ^ 2 * ∫ z, L' z * L' z ∂μ + 2 * t * ∫ z, L' z * L z ∂μ + ∫ z, L z * L z ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add, ← integral_add]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  · exact ((integrable_dual_mul μ L' L').const_mul _).add ((integrable_dual_mul μ L' L).const_mul _)
  · exact integrable_dual_mul μ L L
  · exact (integrable_dual_mul μ L' L').const_mul _
  · exact (integrable_dual_mul μ L' L).const_mul _

/-- A centered Gaussian law tilted by `e^{L}` is its translate by the covariance vector of `L`. -/
theorem tilted_eq_translate [CompleteSpace E] [SecondCountableTopology E] (μ : Measure E)
    [IsGaussian μ] (h0 : ∀ L : StrongDual ℝ E, ∫ z, L z ∂μ = 0) (L : StrongDual ℝ E) (v : E)
    (hv : ∀ L' : StrongDual ℝ E, L' v = ∫ z, L' z * L z ∂μ) :
    μ.tilted L = μ.map (fun z => z + v) := by
  have hprob : IsProbabilityMeasure (μ.tilted L) :=
    isProbabilityMeasure_tilted (integrable_exp_dual μ L)
  have hprob' : IsProbabilityMeasure (μ.map fun z => z + v) :=
    IsGaussian.toIsProbabilityMeasure _
  apply Measure.ext_of_charFunDual
  ext L'
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  congr 1
  have hexp : ∀ t : ℝ, ∫ z, Real.exp ((t • L' + L) z) ∂μ =
      Real.exp ((t ^ 2 * ∫ z, L' z * L' z ∂μ + 2 * t * ∫ z, L' z * L z ∂μ +
        ∫ z, L z * L z ∂μ) / 2) := fun t => by
    rw [integral_exp_dual μ _ (h0 _), integral_comb_sq]
  have hmgf : mgf L' (μ.tilted L) = mgf L' (μ.map fun z => z + v) := by
    ext t
    have h1 : mgf L' (μ.tilted L) t =
        (∫ z, Real.exp ((t • L' + L) z) ∂μ) / ∫ z, Real.exp (L z) ∂μ := by
      rw [mgf, integral_exp_tilted]
      congr 1
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp [add_comm]
    have h2 : mgf L' (μ.map fun z => z + v) t =
        Real.exp (t * L' v) * ∫ z, Real.exp ((t • L' + (0 : StrongDual ℝ E)) z) ∂μ := by
      rw [mgf, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [map_add, _root_.smul_apply, smul_eq_mul, add_zero, ← Real.exp_add]
      congr 1
      ring
    rw [h1, h2, hexp, integral_exp_dual μ L (h0 L), integral_exp_dual μ _ (h0 _), integral_comb_sq,
      ← Real.exp_sub, ← Real.exp_add, hv L']
    congr 1
    simp
    ring
  have hset : integrableExpSet L' (μ.tilted L) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    change Integrable (fun z => Real.exp (t * L' z)) (μ.tilted L)
    rw [integrable_tilted_iff (integrable_exp_dual μ L)]
    refine (integrable_exp_dual μ (t • L' + L)).congr (.of_forall fun z => ?_)
    simp [← Real.exp_add, add_comm]
  apply Measure.ext_of_complexMGF_eq (by fun_prop) (by fun_prop)
  ext z
  exact eqOn_complexMGF_of_mgf hmgf (by simp [hset])

end Tilt

section Pairing

variable {ι : Type*} [Fintype ι]

/-- The real pairing `b ↦ Re ∑ a* b`. -/
noncomputable def pair (a : ι → ℂ) : StrongDual ℝ (ι → ℂ) :=
  ∑ i, (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star (a i)))).comp
    (ContinuousLinearMap.proj i)

lemma pair_apply (a b : ι → ℂ) : pair a b = ∑ i, (star (a i) * b i).re := by
  simp [pair, _root_.sum_apply]

/-- `∑ |b|²`. -/
noncomputable def nsq (b : ι → ℂ) : ℝ := ∑ i, ‖b i‖ ^ 2

lemma nsq_nonneg (b : ι → ℂ) : 0 ≤ nsq b := Finset.sum_nonneg fun _ _ => by positivity

lemma pair_self (a : ι → ℂ) : pair a a = nsq a := by
  rw [pair_apply, nsq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

lemma nsq_add (b s : ι → ℂ) : nsq (b + s) = nsq b + 2 * pair s b + nsq s := by
  simp only [nsq, pair_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma continuous_nsq : Continuous (nsq : (ι → ℂ) → ℝ) := by
  unfold nsq
  fun_prop

/-- **Gaussian integration in the presence of a source.** For a centered Gaussian law on `ι → ℂ`, let
`ℓ` solve `ℓ + 2 s = -2 a`, where `s = E[⟨ℓ, b⟩ b]`. Then
`E[e^{-∑|b|² - 2 Re ∑ a* b}] = e^{-Re ∑ a* s} E[e^{-∑|b|²}]`. -/
theorem gauss_ratio (ν : Measure (ι → ℂ)) [IsGaussian ν] (h0 : ∀ i, ∫ b, b i ∂ν = 0)
    (a l s : ι → ℂ) (hs : ∀ i, ∫ b, ((pair l b : ℝ) : ℂ) * b i ∂ν = s i)
    (hl : ∀ i, l i + 2 * s i = -2 * a i) :
    ∫ b, Real.exp (-nsq b - 2 * pair a b) ∂ν =
      Real.exp (-pair a s) * ∫ b, Real.exp (-nsq b) ∂ν := by
  have hint : ∀ i, Integrable (fun b : ι → ℂ => b i) ν := fun i =>
    (IsGaussian.integrable_id (μ := ν)).eval i
  have hmean : ∀ L : StrongDual ℝ (ι → ℂ), ∫ z, L z ∂ν = 0 := fun L => by
    rw [IsGaussian.integral_dual]
    convert map_zero L
    ext i
    rw [eval_integral hint, h0]
    rfl
  have hmem : MemLp (fun b : ι → ℂ => b) 2 ν := IsGaussian.memLp_two_id
  have hsm : Integrable (fun b : ι → ℂ => pair l b • b) ν :=
    memLp_one_iff_integrable.mp ((IsGaussian.memLp_dual ν (pair l) 2 (by simp)).smul hmem)
  have hsv : ∫ b, pair l b • b ∂ν = s := by
    ext i
    rw [eval_integral fun i => hsm.eval i, ← hs i]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp
  have hv : ∀ L' : StrongDual ℝ (ι → ℂ), L' s = ∫ z, L' z * pair l z ∂ν := fun L' => by
    rw [← hsv, ← L'.integral_comp_comm hsm]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp [mul_comm]
  have hpair : ∀ b, pair l b + 2 * pair s b = -2 * pair a b := fun b => by
    simp only [pair_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congrArg (fun z : ℂ => (star z * b i).re) (hl i)
    simp at h1 ⊢
    linarith
  have htilt := tilted_eq_translate ν hmean (pair l) s hv
  have key := congrArg (fun m => ∫ b, Real.exp (-nsq b + 2 * pair s b) ∂m) htilt
  rw [integral_exp_tilted, integral_exp_dual ν _ (hmean _), ← hv,
    integral_map (by fun_prop) ((by
      have := continuous_nsq (ι := ι)
      fun_prop : Continuous fun b : ι → ℂ =>
        Real.exp (-nsq b + 2 * pair s b)).aestronglyMeasurable)] at key
  have e1 : ∀ b, (pair l + fun b => -nsq b + 2 * pair s b) b = -nsq b - 2 * pair a b := fun b => by
    simp only [Pi.add_apply]
    linarith [hpair b]
  have e2 : ∀ b, Real.exp (-nsq (b + s) + 2 * pair s (b + s)) =
      Real.exp (nsq s) * Real.exp (-nsq b) := fun b => by
    rw [← Real.exp_add, nsq_add, map_add, pair_self]
    congr 1
    ring
  simp_rw [e1, e2] at key
  rw [integral_const_mul, div_eq_iff (Real.exp_pos _).ne'] at key
  rw [key, mul_right_comm, ← Real.exp_add]
  congr 2
  linarith [hpair s, pair_self s]

end Pairing

end OpticalCavityChemistryParadox.GaussianEnv
