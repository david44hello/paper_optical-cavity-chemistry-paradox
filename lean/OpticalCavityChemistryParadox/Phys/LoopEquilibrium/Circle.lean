-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Loops
import Mathlib

@[expose] public section

/-! # Fourier analysis on the imaginary-time circle

Matsubara coefficients of real continuous functions: Parseval, rotation, and the kernel that
represents a diagonal quadratic form in the Matsubara coefficients. -/

namespace OpticalCavityChemistryParadox

namespace LoopAux

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory Filter

variable {T : ℝ} [hT : Fact (0 < T)]

theorem integrable_circle {E : Type*} [NormedAddCommGroup E] {f : AddCircle T → E}
    (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit hT in
theorem norm_fourier_apply (n : ℤ) (t : AddCircle T) : ‖(fourier n t : ℂ)‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

theorem matsubaraCoeff_eq_fourierCoeff (f : AddCircle T → ℝ) (n : ℤ) :
    matsubaraCoeff f n = fourierCoeff (fun t => (f t : ℂ)) (-n) := by
  simp only [matsubaraCoeff, fourierCoeff, neg_neg, smul_eq_mul]

theorem parseval (f : AddCircle T → ℝ) (hf : Continuous f) :
    HasSum (fun n : ℤ => ‖matsubaraCoeff f n‖ ^ 2) (∫ t, f t ^ 2 ∂AddCircle.haarAddCircle) := by
  let F : C(AddCircle T, ℂ) := ⟨fun t => (f t : ℂ), by fun_prop⟩
  have h := hasSum_sq_fourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F)
  have h2 : ∫ t, ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F) t‖ ^ 2
      ∂AddCircle.haarAddCircle = ∫ t, f t ^ 2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle F]
      with t ht
    rw [ht]
    simp [F]
  rw [h2] at h
  have h3 := (Equiv.neg ℤ).hasSum_iff.mpr h
  refine h3.congr_fun ?_
  intro n
  simp only [Function.comp, Equiv.neg_apply]
  rw [fourierCoeff_toLp, matsubaraCoeff_eq_fourierCoeff]
  rfl

theorem matsubaraCoeff_add_mul {f g : AddCircle T → ℝ} (hf : Continuous f) (hg : Continuous g)
    (s : ℝ) (n : ℤ) :
    matsubaraCoeff (fun t => f t + s * g t) n = matsubaraCoeff f n + s * matsubaraCoeff g n := by
  unfold matsubaraCoeff
  rw [← integral_const_mul, ← integral_add]
  · congr 1
    ext t
    push_cast
    ring
  · exact integrable_circle (by fun_prop)
  · exact integrable_circle (by fun_prop)

theorem matsubaraCoeff_const_mul (g : AddCircle T → ℝ) (s : ℝ) (n : ℤ) :
    matsubaraCoeff (fun t => s * g t) n = s * matsubaraCoeff g n := by
  unfold matsubaraCoeff
  rw [← integral_const_mul]
  congr 1
  ext t
  push_cast
  ring

theorem norm_matsubaraCoeff_le (f : AddCircle T → ℝ) (n : ℤ) :
    ‖matsubaraCoeff f n‖ ≤ ∫ t, |f t| ∂AddCircle.haarAddCircle := by
  unfold matsubaraCoeff
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  ext t
  rw [norm_mul, norm_fourier_apply, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem matsubaraCoeff_zero (f : AddCircle T → ℝ) :
    matsubaraCoeff f 0 = ((∫ t, f t ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
  unfold matsubaraCoeff
  rw [← integral_complex_ofReal]
  congr 1
  ext t
  rw [fourier_zero, one_mul]

theorem matsubaraCoeff_one_of_ne {n : ℤ} (hn : n ≠ 0) :
    matsubaraCoeff (fun _ : AddCircle T => (1 : ℝ)) n = 0 := by
  unfold matsubaraCoeff
  simp only [Complex.ofReal_one, mul_one]
  exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (fourier_add_half_inv_index hn hT.out)

omit hT in
theorem fourier_point_add (n : ℤ) (t a : AddCircle T) :
    (fourier n (t + a) : ℂ) = fourier n t * fourier n a := by
  rw [fourier_apply, fourier_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- Rotation multiplies a Matsubara coefficient by a phase. -/
theorem norm_matsubaraCoeff_rotate (f : AddCircle T → ℝ) (a : AddCircle T) (n : ℤ) :
    ‖matsubaraCoeff (fun t => f (t + a)) n‖ = ‖matsubaraCoeff f n‖ := by
  have h : matsubaraCoeff f n = fourier n a * matsubaraCoeff (fun t => f (t + a)) n := by
    unfold matsubaraCoeff
    rw [← integral_const_mul,
      ← integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
        (fun t => (fourier n t : ℂ) * (f t : ℂ)) a]
    congr 1
    ext t
    rw [fourier_point_add]
    ring
  rw [h, norm_mul, norm_fourier_apply, one_mul]

theorem norm_add_real_mul_sq (z u : ℂ) (s : ℝ) :
    ‖z + s * u‖ ^ 2 = ‖z‖ ^ 2 + 2 * s * (conj u * z).re + s ^ 2 * ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- Kernel of the bilinear form `∑_n b_n Re(conj f^{(n)} g^{(n)})` in its second argument. -/
noncomputable def kern (b : ℤ → ℝ) (f : AddCircle T → ℝ) (t : AddCircle T) : ℝ :=
  ∑' n : ℤ, b n * (conj (matsubaraCoeff f n) * (fourier n t : ℂ)).re

theorem kern_term_bound {b : ℤ → ℝ} (hb0 : ∀ n, 0 ≤ b n) (f : AddCircle T → ℝ) (n : ℤ)
    (t : AddCircle T) :
    ‖b n * (conj (matsubaraCoeff f n) * (fourier n t : ℂ)).re‖ ≤
      b n * ∫ t, |f t| ∂AddCircle.haarAddCircle := by
  rw [norm_mul, Real.norm_of_nonneg (hb0 n)]
  refine mul_le_mul_of_nonneg_left ?_ (hb0 n)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_fourier_apply, mul_one, RCLike.norm_conj]
  exact norm_matsubaraCoeff_le f n

theorem continuous_kern {b : ℤ → ℝ} (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (f : AddCircle T → ℝ) : Continuous (kern b f) := by
  unfold kern
  refine continuous_tsum (fun n => ?_) (hb.mul_right (∫ t, |f t| ∂AddCircle.haarAddCircle))
    (fun n t => kern_term_bound hb0 f n t)
  have : Continuous fun t : AddCircle T => (fourier n t : ℂ) := (fourier n).continuous
  exact continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul this))

theorem kern_pairing {b : ℤ → ℝ} (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (f : AddCircle T → ℝ) {g : AddCircle T → ℝ} (hg : Continuous g) :
    HasSum (fun n => b n * (conj (matsubaraCoeff f n) * matsubaraCoeff g n).re)
      (∫ t, g t * kern b f t ∂AddCircle.haarAddCircle) := by
  have hfou : ∀ n : ℤ, Continuous fun t : AddCircle T => (fourier n t : ℂ) :=
    fun n => (fourier n).continuous
  have hF : ∀ n : ℤ, Continuous fun t : AddCircle T =>
      g t * (b n * (conj (matsubaraCoeff f n) * (fourier n t : ℂ)).re) := fun n =>
    hg.mul (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (hfou n))))
  have hbd : ∀ n : ℤ, ∫ t, ‖g t * (b n * (conj (matsubaraCoeff f n) * (fourier n t : ℂ)).re)‖
      ∂AddCircle.haarAddCircle ≤ b n * ((∫ t, |f t| ∂AddCircle.haarAddCircle) *
        ∫ t, |g t| ∂AddCircle.haarAddCircle) := by
    intro n
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_mono (integrable_circle (hF n).norm)
      (integrable_circle (by fun_prop)) fun t => ?_
    show ‖_‖ ≤ _
    rw [norm_mul, mul_comm, Real.norm_eq_abs (g t)]
    exact mul_le_mul_of_nonneg_right (kern_term_bound hb0 f n t) (abs_nonneg _)
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun (n : ℤ) (t : AddCircle T) =>
      g t * (b n * (conj (matsubaraCoeff f n) * (fourier n t : ℂ)).re))
    (μ := AddCircle.haarAddCircle) (fun n => integrable_circle (hF n))
    (Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hbd
      (hb.mul_right _))
  have h2 : (∫ t, ∑' n : ℤ, g t * (b n * (conj (matsubaraCoeff f n) * (fourier n t : ℂ)).re)
      ∂AddCircle.haarAddCircle) = ∫ t, g t * kern b f t ∂AddCircle.haarAddCircle := by
    congr 1
    ext t
    rw [tsum_mul_left]
    rfl
  rw [h2] at h
  refine h.congr_fun fun n => ?_
  have h3 : conj (matsubaraCoeff f n) * matsubaraCoeff g n =
      ∫ t, conj (matsubaraCoeff f n) * ((fourier n t : ℂ) * (g t : ℂ))
        ∂AddCircle.haarAddCircle := by
    rw [integral_const_mul]
    rfl
  have h4 := integral_re (𝕜 := ℂ) (μ := (AddCircle.haarAddCircle : Measure (AddCircle T)))
    (f := fun t => conj (matsubaraCoeff f n) * ((fourier n t : ℂ) * (g t : ℂ)))
    (integrable_circle (continuous_const.mul ((hfou n).mul (by fun_prop))))
  rw [h3]
  simp only [RCLike.re_to_complex] at h4
  rw [← h4, ← integral_const_mul]
  congr 1
  ext t
  rw [← mul_assoc (conj (matsubaraCoeff f n)), Complex.re_mul_ofReal]
  ring

theorem integral_kern {b : ℤ → ℝ} (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (f : AddCircle T → ℝ) :
    ∫ t, kern b f t ∂AddCircle.haarAddCircle = b 0 * ∫ t, f t ∂AddCircle.haarAddCircle := by
  have h := kern_pairing hb hb0 f (g := fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at h
  refine h.unique ?_
  have h0 := hasSum_single (f := fun n : ℤ =>
    b n * (conj (matsubaraCoeff f n) * matsubaraCoeff (fun _ : AddCircle T => (1 : ℝ)) n).re) 0
    (fun n hn => by rw [matsubaraCoeff_one_of_ne hn]; simp)
  convert h0 using 1
  rw [matsubaraCoeff_zero, matsubaraCoeff_zero]
  simp

/-- Summability of the diagonal quadratic form with bounded weights. -/
theorem summable_quad {b : ℤ → ℝ} (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (f : AddCircle T → ℝ) : Summable fun n => b n * ‖matsubaraCoeff f n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hb0 n) (sq_nonneg _)) (fun n => ?_)
    (hb.mul_right ((∫ t, |f t| ∂AddCircle.haarAddCircle) ^ 2))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_matsubaraCoeff_le f n) 2) (hb0 n)

/-- Polarization of the diagonal quadratic form. -/
theorem quad_add {b : ℤ → ℝ} (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    {f g : AddCircle T → ℝ} (hf : Continuous f) (hg : Continuous g) (s : ℝ) :
    ∑' n, b n * ‖matsubaraCoeff (fun t => g t + s * f t) n‖ ^ 2 =
      ∑' n, b n * ‖matsubaraCoeff g n‖ ^ 2 +
        2 * s * (∫ t, g t * kern b f t ∂AddCircle.haarAddCircle) +
        s ^ 2 * ∑' n, b n * ‖matsubaraCoeff f n‖ ^ 2 := by
  have h1 := (summable_quad hb hb0 g).hasSum
  have h2 := (kern_pairing hb hb0 f hg).mul_left (2 * s)
  have h3 := (summable_quad hb hb0 f).hasSum.mul_left (s ^ 2)
  refine HasSum.tsum_eq (((h1.add h2).add h3).congr_fun fun n => ?_)
  rw [matsubaraCoeff_add_mul hg hf, norm_add_real_mul_sq]
  ring

end LoopAux

end OpticalCavityChemistryParadox
