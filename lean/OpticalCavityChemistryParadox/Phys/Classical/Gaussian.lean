-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox.ClassicalGibbs

open scoped BigOperators
open MeasureTheory

/-! ### One-dimensional Gaussian moments -/

lemma integrable_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simpa using h

/-- `∫ x² e^{-b x²} dx = (2b)⁻¹ ∫ e^{-b x²} dx`, by integrating the derivative of `x e^{-b x²}`. -/
lemma integral_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (2 * b)⁻¹ * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t * Real.exp (-b * t ^ 2))
      (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    convert (hasDerivAt_id' x).mul h1.exp using 1
    ring
  have hexp : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hsq := (integrable_sq_mul_gaussian hb).const_mul (2 * b)
  have hx : Integrable (fun t : ℝ => t * Real.exp (-b * t ^ 2)) := integrable_mul_exp_neg_mul_sq hb
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hexp.sub hsq) hx
  rw [integral_sub hexp hsq, integral_const_mul] at h0
  have hb2 : 2 * b ≠ 0 := by positivity
  rw [eq_inv_mul_iff_mul_eq₀ hb2]
  linarith

/-! ### Gaussian weights on finite products -/

/-- The diagonal Gaussian weight `e^{-∑ b_i x_i²}` is integrable. -/
lemma integrable_gaussian_pi {ι : Type*} [Fintype ι] (b : ι → ℝ) (hb : ∀ i, 0 < b i) :
    Integrable (fun x : ι → ℝ => Real.exp (-∑ i, b i * x i ^ 2)) := by
  have h : Integrable (fun x : ι → ℝ => ∏ i, Real.exp (-b i * x i ^ 2)) :=
    Integrable.fintype_prod (f := fun i t => Real.exp (-b i * t ^ 2))
      fun i => integrable_exp_neg_mul_sq (hb i)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [← Real.exp_sum, neg_mul, Finset.sum_neg_distrib]

/-- The same for a family of blocks of coordinates. -/
lemma integrable_gaussian_pi_pi {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (b : (i : ι) → κ i → ℝ) (hb : ∀ i a, 0 < b i a) :
    Integrable (fun x : (i : ι) → κ i → ℝ => Real.exp (-∑ i, ∑ a, b i a * x i a ^ 2)) := by
  have h : Integrable (fun x : (i : ι) → κ i → ℝ => ∏ i, Real.exp (-∑ a, b i a * x i a ^ 2)) :=
    Integrable.fintype_prod_dep (f := fun i (t : κ i → ℝ) => Real.exp (-∑ a, b i a * t a ^ 2))
      fun i => integrable_gaussian_pi (b i) (hb i)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [← Real.exp_sum, Finset.sum_neg_distrib]

/-- Second moment of one coordinate under a diagonal Gaussian weight. -/
lemma second_moment_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (k : ι) :
    Integrable (fun x : ι → ℝ => x k ^ 2 * Real.exp (-∑ i, b i * x i ^ 2)) ∧
      ∫ x : ι → ℝ, x k ^ 2 * Real.exp (-∑ i, b i * x i ^ 2) =
        (2 * b k)⁻¹ * ∫ x : ι → ℝ, Real.exp (-∑ i, b i * x i ^ 2) := by
  let g : ι → ℝ → ℝ := fun i t => (if i = k then t ^ 2 else 1) * Real.exp (-b i * t ^ 2)
  have hexp : ∀ x : ι → ℝ, Real.exp (-∑ i, b i * x i ^ 2) = ∏ i, Real.exp (-b i * x i ^ 2) := by
    intro x
    simp only [← Real.exp_sum, neg_mul, Finset.sum_neg_distrib]
  have hfun : (fun x : ι → ℝ => x k ^ 2 * Real.exp (-∑ i, b i * x i ^ 2)) =
      fun x => ∏ i, g i (x i) := by
    funext x
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, hexp]
  have hgi : ∀ i, Integrable (g i) := by
    intro i
    by_cases hik : i = k
    · simpa only [g, hik, ite_true] using integrable_sq_mul_gaussian (hb k)
    · simpa only [g, hik, ite_false, one_mul] using integrable_exp_neg_mul_sq (hb i)
  have hgint : ∀ i, ∫ t, g i t =
      (if i = k then (2 * b k)⁻¹ else 1) * ∫ t : ℝ, Real.exp (-b i * t ^ 2) := by
    intro i
    by_cases hik : i = k
    · subst hik
      simpa only [g, ite_true] using integral_sq_mul_gaussian (hb i)
    · simp only [g, hik, ite_false, one_mul]
  constructor
  · rw [hfun]
    exact Integrable.fintype_prod (f := g) hgi
  · rw [hfun, integral_fintype_prod_volume_eq_prod g]
    simp only [hexp]
    rw [integral_fintype_prod_volume_eq_prod fun i (t : ℝ) => Real.exp (-b i * t ^ 2)]
    simp only [hgint, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

end OpticalCavityChemistryParadox.ClassicalGibbs
