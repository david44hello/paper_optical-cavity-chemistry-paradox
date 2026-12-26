-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Loops

import Mathlib

@[expose] public section

/-! # Matsubara modes of matter loops

Parseval on the imaginary-time circle, measurability of the modes, absolute convergence of the mode sums
of the quadratic action, and the action of rotations of imaginary time on the modes. -/

set_option linter.unusedSectionVars false

namespace OpticalCavityChemistryParadox.LoopEnv

open scoped BigOperators ENNReal ComplexConjugate Topology
open MeasureTheory Filter PFSystem

section Circle

variable {T : ℝ} [Fact (0 < T)]

lemma matsubaraCoeff_eq_fourierCoeff (f : AddCircle T → ℝ) (n : ℤ) :
    matsubaraCoeff f n = fourierCoeff (fun t => (f t : ℂ)) (-n) := by
  simp [matsubaraCoeff, fourierCoeff]

/-- Parseval for a continuous real function on the circle. -/
lemma hasSum_sq_matsubaraCoeff {f : AddCircle T → ℝ} (hf : Continuous f) :
    HasSum (fun n : ℤ => ‖matsubaraCoeff f n‖ ^ 2) (∫ t, f t ^ 2 ∂AddCircle.haarAddCircle) := by
  let fc : C(AddCircle T, ℂ) := ⟨fun t => (f t : ℂ), by fun_prop⟩
  have h := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ fc)
  have h2 : ∫ t : AddCircle T, ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ fc) t‖ ^ 2
      ∂AddCircle.haarAddCircle = ∫ t, f t ^ 2 ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
      (AddCircle.haarAddCircle : Measure (AddCircle T)) fc] with t ht
    rw [ht]
    simp [fc]
  rw [h2] at h
  have h3 := (Equiv.neg ℤ).hasSum_iff.2 h
  convert h3 using 2 with n
  simp only [Function.comp_apply, Equiv.neg_apply, fourierCoeff_toLp, matsubaraCoeff_eq_fourierCoeff]
  rfl

lemma fourier_neg_half (n : ℤ) (hn : n ≠ 0) :
    fourier n (-(-((T / 2 / n : ℝ) : AddCircle T))) = (-1 : ℂ) := by
  have := fourier_add_half_inv_index (T := T) hn Fact.out 0
  rw [zero_add, fourier_eval_zero] at this
  rw [neg_neg, this]

lemma fourier_apply_add (n : ℤ) (x y : AddCircle T) :
    (fourier n (x + y) : ℂ) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

end Circle

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-! ### Weights -/

lemma loopWeight_nonneg (hS : S.IsPhysical) (k : Fin S.M) (n : ℤ) : 0 ≤ S.loopWeight β hbar k n := by
  have h1 := hS.γhat_nonneg k _ (abs_nonneg (matsubaraFreq β hbar n))
  have h2 := hS.ω_pos k
  unfold loopWeight matsubaraWeight
  positivity

lemma loopWeight_le_one (hS : S.IsPhysical) (k : Fin S.M) (n : ℤ) : S.loopWeight β hbar k n ≤ 1 := by
  have h1 := hS.γhat_nonneg k _ (abs_nonneg (matsubaraFreq β hbar n))
  have h2 := hS.ω_pos k
  unfold loopWeight matsubaraWeight
  refine div_le_one_of_le₀ ?_ (by positivity)
  nlinarith [sq_nonneg (S.ω k)]

variable (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))

/-- The dipole loop of the molecules in `C`. -/
noncomputable def dipLoop (k : Fin S.M) (w : X.Ω) (t : AddCircle (β * hbar)) : ℝ :=
  S.dipOn C k (X.path w t)

/-- Mean square of the dipole loop over imaginary time. -/
noncomputable def meanSq (k : Fin S.M) (w : X.Ω) : ℝ :=
  ∫ t, dipLoop X C k w t ^ 2 ∂AddCircle.haarAddCircle

variable {X C}

lemma continuous_dipLoop {k : Fin S.M} (h : Continuous (S.dipOn C k)) (w : X.Ω) :
    Continuous (dipLoop X C k w) := h.comp (X.continuous_path w)

lemma meanSq_nonneg (k : Fin S.M) (w : X.Ω) : 0 ≤ meanSq X C k w :=
  integral_nonneg fun _ => sq_nonneg _

/-- A continuous function of the path is jointly measurable in the loop and the time. -/
lemma measurable_path_comp {f : S.Conf → ℝ} (hf : Continuous f) :
    StronglyMeasurable fun z : X.Ω × AddCircle (β * hbar) => f (X.path z.1 z.2) := by
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (t : AddCircle (β * hbar)) (w : X.Ω) => f (X.path w t))
    (fun w => hf.comp (X.continuous_path w))
    (fun t => (hf.measurable.comp (X.measurable_path t)).stronglyMeasurable)
  exact h.comp_measurable measurable_swap

lemma measurable_circle_integral {f : S.Conf → ℝ} (hf : Continuous f) :
    Measurable fun w : X.Ω => ∫ t, f (X.path w t) ∂AddCircle.haarAddCircle :=
  (measurable_path_comp (X := X) hf).integral_prod_right'.measurable

lemma measurable_coeff {k : Fin S.M} (h : Continuous (S.dipOn C k)) (n : ℤ) :
    Measurable fun w : X.Ω => matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n := by
  have h1 : StronglyMeasurable fun z : X.Ω × AddCircle (β * hbar) =>
      (fourier n z.2 : ℂ) * (S.dipOn C k (X.path z.1 z.2) : ℂ) := by
    refine StronglyMeasurable.mul ?_ ?_
    · exact (((fourier n).continuous.measurable).comp measurable_snd).stronglyMeasurable
    · exact Complex.continuous_ofReal.comp_stronglyMeasurable (measurable_path_comp (X := X) h)
  exact h1.integral_prod_right'.measurable

lemma measurable_scaledMode {k : Fin S.M} (h : Continuous (S.dipOn C k)) (n : ℤ) :
    Measurable fun w : X.Ω => loopScaledMode X C k n w :=
  (measurable_coeff h n).const_mul _

/-! ### Absolute convergence -/

lemma coeff_factor_nonneg (hS : S.IsPhysical) (hβ : 0 < β) (k : Fin S.M) (n : ℤ) :
    0 ≤ β / 2 * S.lam k ^ 2 * S.loopWeight β hbar k n :=
  mul_nonneg (by positivity) (loopWeight_nonneg hS k n)

lemma norm_scaledMode_sq (hS : S.IsPhysical) (hβ : 0 < β) (k : Fin S.M) (n : ℤ) (w : X.Ω) :
    ‖loopScaledMode X C k n w‖ ^ 2 = β / 2 * S.lam k ^ 2 * S.loopWeight β hbar k n *
      ‖matsubaraCoeff (dipLoop X C k w) n‖ ^ 2 := by
  rw [loopScaledMode, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (coeff_factor_nonneg hS hβ k n)]
  rfl

lemma norm_scaledMode_sq_le (hS : S.IsPhysical) (hβ : 0 < β) (k : Fin S.M) (n : ℤ) (w : X.Ω) :
    ‖loopScaledMode X C k n w‖ ^ 2 ≤
      β / 2 * S.lam k ^ 2 * ‖matsubaraCoeff (dipLoop X C k w) n‖ ^ 2 := by
  rw [norm_scaledMode_sq hS hβ]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_of_le_one_right (by positivity) (loopWeight_le_one hS k n)

lemma summable_coeff_sq {k : Fin S.M} (h : Continuous (S.dipOn C k)) (w : X.Ω) :
    Summable fun n : {n : ℤ // n ≠ 0} => ‖matsubaraCoeff (dipLoop X C k w) n‖ ^ 2 :=
  (hasSum_sq_matsubaraCoeff (continuous_dipLoop h w)).summable.subtype _

lemma summable_scaledMode_sq (hS : S.IsPhysical) (hβ : 0 < β) {k : Fin S.M}
    (h : Continuous (S.dipOn C k)) (w : X.Ω) :
    Summable fun n : {n : ℤ // n ≠ 0} => ‖loopScaledMode X C k n w‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => norm_scaledMode_sq_le hS hβ k n w)
    ((summable_coeff_sq h w).mul_left _)

lemma norm_scaledMode_sq_le_meanSq (hS : S.IsPhysical) (hβ : 0 < β) {k : Fin S.M}
    (h : Continuous (S.dipOn C k)) (n : ℤ) (w : X.Ω) :
    ‖loopScaledMode X C k n w‖ ^ 2 ≤ β / 2 * S.lam k ^ 2 * meanSq X C k w := by
  refine (norm_scaledMode_sq_le hS hβ k n w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_hasSum (hasSum_sq_matsubaraCoeff (continuous_dipLoop h w)) n fun _ _ => sq_nonneg _

/-- The quadratic action is at most the equal-time mean square, by Parseval and `w ≤ 1`. -/
lemma quadAction_le (hS : S.IsPhysical) (hβ : 0 < β) (h : ∀ k, Continuous (S.dipOn C k)) (w : X.Ω) :
    loopQuadAction X C w ≤ ∑ k, β / 2 * S.lam k ^ 2 * meanSq X C k w := by
  refine Finset.sum_le_sum fun k _ => ?_
  have hs := hasSum_sq_matsubaraCoeff (continuous_dipLoop (h k) w)
  refine (Summable.tsum_le_tsum (fun n : {n : ℤ // n ≠ 0} => norm_scaledMode_sq_le hS hβ k n w)
    (summable_scaledMode_sq hS hβ (h k) w) ((summable_coeff_sq (h k) w).mul_left _)).trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑' n : {n : ℤ // n ≠ 0}, ‖matsubaraCoeff (dipLoop X C k w) n‖ ^ 2
      ≤ ∑' n : ℤ, ‖matsubaraCoeff (dipLoop X C k w) n‖ ^ 2 :=
        hs.summable.tsum_subtype_le _ _ fun _ => sq_nonneg _
    _ = _ := hs.tsum_eq

lemma loopQuadAction_nonneg (w : X.Ω) : 0 ≤ loopQuadAction X C w :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => sq_nonneg _

/-- Partial sums of the quadratic action. -/
noncomputable def quadF (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (F : Finset {n : ℤ // n ≠ 0}) (w : X.Ω) : ℝ :=
  ∑ n ∈ F, ∑ k, ‖loopScaledMode X C k n w‖ ^ 2

/-- Partial sums of the cross term. -/
noncomputable def crossF (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (F : Finset {n : ℤ // n ≠ 0}) (w w' : X.Ω) : ℝ :=
  ∑ n ∈ F, ∑ k, (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re

lemma tendsto_quadF (hS : S.IsPhysical) (hβ : 0 < β) (h : ∀ k, Continuous (S.dipOn C k)) (w : X.Ω) :
    Tendsto (fun F => quadF X C F w) atTop (𝓝 (loopQuadAction X C w)) :=
  hasSum_sum fun k _ => (summable_scaledMode_sq hS hβ (h k) w).hasSum

lemma summable_cross (hS : S.IsPhysical) (hβ : 0 < β) {k : Fin S.M} (h : Continuous (S.dipOn C k))
    (h' : Continuous (S.dipOn Cᶜ k)) (w w' : X.Ω) :
    Summable fun n : {n : ℤ // n ≠ 0} =>
      (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re := by
  refine Summable.of_norm_bounded
    ((summable_scaledMode_sq hS hβ h w).add (summable_scaledMode_sq hS hβ h' w')) fun n => ?_
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖loopScaledMode X C k n w‖ - ‖loopScaledMode X Cᶜ k n w'‖),
    sq_nonneg ‖loopScaledMode X C k n w‖, sq_nonneg ‖loopScaledMode X Cᶜ k n w'‖]

lemma tendsto_crossF (hS : S.IsPhysical) (hβ : 0 < β) (h : ∀ k, Continuous (S.dipOn C k))
    (h' : ∀ k, Continuous (S.dipOn Cᶜ k)) (w w' : X.Ω) :
    Tendsto (fun F => crossF X C F w w') atTop (𝓝 (loopCrossTerm X C w w')) :=
  hasSum_sum fun k _ => (summable_cross hS hβ (h k) (h' k) w w').hasSum

lemma quadF_nonneg (F : Finset {n : ℤ // n ≠ 0}) (w : X.Ω) : 0 ≤ quadF X C F w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma quadF_le (hS : S.IsPhysical) (hβ : 0 < β) (h : ∀ k, Continuous (S.dipOn C k))
    (F : Finset {n : ℤ // n ≠ 0}) (w : X.Ω) : quadF X C F w ≤ loopQuadAction X C w := by
  unfold quadF
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ =>
    (summable_scaledMode_sq hS hβ (h k) w).sum_le_tsum F fun _ _ => sq_nonneg _

lemma measurable_quadF (h : ∀ k, Continuous (S.dipOn C k)) (F : Finset {n : ℤ // n ≠ 0}) :
    Measurable (quadF X C F) :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun k _ =>
    (measurable_scaledMode (h k) _).norm.pow_const 2

lemma measurable_crossF (h : ∀ k, Continuous (S.dipOn Cᶜ k)) (F : Finset {n : ℤ // n ≠ 0})
    (w : X.Ω) : Measurable (crossF X C F w) :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun k _ =>
    Complex.measurable_re.comp ((measurable_scaledMode (h k) _).const_mul _)

lemma measurable_loopQuadAction (hS : S.IsPhysical) (hβ : 0 < β)
    (h : ∀ k, Continuous (S.dipOn C k)) : Measurable (loopQuadAction X C) :=
  measurable_of_tendsto_metrizable' atTop (measurable_quadF h)
    (tendsto_pi_nhds.2 fun w => tendsto_quadF hS hβ h w)

/-- Completing the square: `-|B|² - 2 Re A*B ≤ |A|²`, for partial sums. -/
lemma exponent_le (F : Finset {n : ℤ // n ≠ 0}) (w w' : X.Ω) :
    -quadF X Cᶜ F w' - 2 * crossF X C F w w' ≤ quadF X C F w := by
  have : 0 ≤ quadF X C F w + quadF X Cᶜ F w' + 2 * crossF X C F w w' := by
    unfold quadF crossF
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun n _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    have h1 := Complex.abs_re_le_norm (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w')
    rw [norm_mul, norm_star] at h1
    have h2 := neg_abs_le (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re
    nlinarith [sq_nonneg (‖loopScaledMode X C k n w‖ - ‖loopScaledMode X Cᶜ k n w'‖)]
  linarith

/-! ### Passage to infinitely many modes -/

/-- A sub-Gaussian estimate for a cofinal family of finite sets of modes gives the estimate for all
modes. -/
theorem subGaussian_of_finite (hS : S.IsPhysical) (hβ : 0 < β)
    (h : ∀ k, Continuous (S.dipOn C k)) (h' : ∀ k, Continuous (S.dipOn Cᶜ k)) (κ : ℝ)
    (hfin : ∀ (w : X.Ω) (F₀ : Finset {n : ℤ // n ≠ 0}), ∃ F ≥ F₀,
      ∫ w', Real.exp (-quadF X Cᶜ F w' - 2 * crossF X C F w w') ∂X.law ≤
        Real.exp (κ * quadF X C F w) * ∫ w', Real.exp (-quadF X Cᶜ F w') ∂X.law) :
    LoopSubGaussianEnv X C (κ / 2) := by
  refine Filter.Eventually.of_forall fun w => ?_
  have hBm : Measurable (loopQuadAction X Cᶜ) := measurable_loopQuadAction hS hβ h'
  have hZint : Integrable (fun w' => Real.exp (-loopQuadAction X Cᶜ w')) X.law := by
    refine Integrable.of_bound hBm.neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun w' => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (loopQuadAction_nonneg w'))
  have hZ : 0 < ∫ w', Real.exp (-loopQuadAction X Cᶜ w') ∂X.law := integral_exp_pos hZint
  have hlim1 : Tendsto (fun F => ∫ w', Real.exp (-quadF X Cᶜ F w') ∂X.law) atTop
      (𝓝 (∫ w', Real.exp (-loopQuadAction X Cᶜ w') ∂X.law)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun F => (measurable_quadF h' F).neg.exp.aestronglyMeasurable)
      (Eventually.of_forall fun F => ae_of_all _ fun w' => ?_) (integrable_const _)
      (ae_of_all _ fun w' => ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (quadF_nonneg F w'))
    · exact (Real.continuous_exp.tendsto _).comp (tendsto_quadF hS hβ h' w').neg
  have hlim2 : Tendsto (fun F => ∫ w', Real.exp (-quadF X Cᶜ F w' - 2 * crossF X C F w w') ∂X.law)
      atTop (𝓝 (∫ w', Real.exp (-loopQuadAction X Cᶜ w' - 2 * loopCrossTerm X C w w') ∂X.law)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.exp (loopQuadAction X C w))
      (Eventually.of_forall fun F => ((measurable_quadF h' F).neg.sub
        ((measurable_crossF h' F w).const_mul 2)).exp.aestronglyMeasurable)
      (Eventually.of_forall fun F => ae_of_all _ fun w' => ?_) (integrable_const _)
      (ae_of_all _ fun w' => ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((exponent_le F w w').trans (quadF_le hS hβ h F w))
    · exact (Real.continuous_exp.tendsto _).comp
        ((tendsto_quadF hS hβ h' w').neg.sub ((tendsto_crossF hS hβ h h' w w').const_mul 2))
  have hlim3 : Tendsto (fun F => Real.exp (κ * quadF X C F w)) atTop
      (𝓝 (Real.exp (κ * loopQuadAction X C w))) :=
    (Real.continuous_exp.tendsto _).comp ((tendsto_quadF hS hβ h w).const_mul κ)
  have hkey : ∫ w', Real.exp (-loopQuadAction X Cᶜ w' - 2 * loopCrossTerm X C w w') ∂X.law ≤
      Real.exp (κ * loopQuadAction X C w) * ∫ w', Real.exp (-loopQuadAction X Cᶜ w') ∂X.law := by
    refine sub_nonpos.1 (le_of_tendsto_of_frequently (hlim2.sub (hlim3.mul hlim1)) ?_)
    exact frequently_atTop.2 fun F₀ => (hfin w F₀).imp fun F hF => ⟨hF.1, sub_nonpos.2 hF.2⟩
  have hprod : ∀ w', Real.exp (-loopQuadAction X Cᶜ w') * Real.exp (-2 * loopCrossTerm X C w w') =
      Real.exp (-loopQuadAction X Cᶜ w' - 2 * loopCrossTerm X C w w') := fun w' => by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold loopDressedEnv
  simp_rw [hprod]
  rw [inv_mul_le_iff₀ hZ, mul_comm]
  refine hkey.trans (le_of_eq ?_)
  congr 2
  ring

/-! ### Rotation of imaginary time -/

lemma integral_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X.Ω → E}
    (hf : StronglyMeasurable f) (a : AddCircle (β * hbar)) :
    ∫ w, f (X.rot a w) ∂X.law = ∫ w, f w ∂X.law := by
  have h := X.measurePreserving_rot a
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

lemma coeff_rot (k : Fin S.M) (n : ℤ) (a : AddCircle (β * hbar)) (w : X.Ω) :
    matsubaraCoeff (fun t => S.dipOn C k (X.path (X.rot a w) t)) n =
      fourier n (-a) * matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n := by
  unfold matsubaraCoeff
  rw [← integral_const_mul, ← integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
    (fun t => fourier n (-a) * ((fourier n t : ℂ) * (S.dipOn C k (X.path w t) : ℂ))) a]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [X.path_rot]
  rw [← mul_assoc, ← fourier_apply_add]
  congr 2
  abel_nf

lemma scaledMode_rot (k : Fin S.M) (n : ℤ) (a : AddCircle (β * hbar)) (w : X.Ω) :
    loopScaledMode X C k n (X.rot a w) = fourier n (-a) * loopScaledMode X C k n w := by
  unfold loopScaledMode
  rw [coeff_rot, mul_left_comm]

/-- Nonzero Matsubara modes have mean zero. -/
lemma integral_scaledMode {k : Fin S.M} (h : Continuous (S.dipOn C k)) {n : ℤ} (hn : n ≠ 0) :
    ∫ w, loopScaledMode X C k n w ∂X.law = 0 := by
  have h1 := integral_rot (X := X) (measurable_scaledMode h n).stronglyMeasurable
    (-(((β * hbar) / 2 / n : ℝ) : AddCircle (β * hbar)))
  simp_rw [scaledMode_rot, fourier_neg_half n hn] at h1
  rw [integral_const_mul, neg_one_mul] at h1
  exact self_eq_neg.1 h1.symm

/-- Different Matsubara indices are uncorrelated. -/
lemma integral_scaledMode_mul_star {k k' : Fin S.M} (h : Continuous (S.dipOn C k))
    (h' : Continuous (S.dipOn C k')) {n m : ℤ} (hnm : n ≠ m) :
    ∫ w, loopScaledMode X C k n w * star (loopScaledMode X C k' m w) ∂X.law = 0 := by
  have h0 : n - m ≠ 0 := sub_ne_zero.2 hnm
  have h1 := integral_rot (X := X)
    (f := fun w => loopScaledMode X C k n w * star (loopScaledMode X C k' m w))
    ((measurable_scaledMode h n).mul
      (continuous_star.measurable.comp (measurable_scaledMode h' m))).stronglyMeasurable
    (-(((β * hbar) / 2 / (n - m : ℤ) : ℝ) : AddCircle (β * hbar)))
  have h2 : ∀ w, loopScaledMode X C k n (X.rot (-(((β * hbar) / 2 / (n - m : ℤ) : ℝ) :
        AddCircle (β * hbar))) w) * star (loopScaledMode X C k' m
        (X.rot (-(((β * hbar) / 2 / (n - m : ℤ) : ℝ) : AddCircle (β * hbar))) w)) =
      -1 * (loopScaledMode X C k n w * star (loopScaledMode X C k' m w)) := by
    intro w
    rw [scaledMode_rot, scaledMode_rot, ← fourier_neg_half (T := β * hbar) (n - m) h0,
      sub_eq_add_neg n m,
      fourier_add, fourier_neg, star_mul']
    simp only [starRingEnd_apply]
    ring
  simp only [h2] at h1
  rw [integral_const_mul, neg_one_mul] at h1
  exact self_eq_neg.1 h1.symm

end OpticalCavityChemistryParadox.LoopEnv
