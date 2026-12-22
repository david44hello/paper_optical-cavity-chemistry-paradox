-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators
open MeasureTheory Filter

/-! ### The trajectory -/

private lemma separatrix_hasDerivAt (q0 ω_b t : ℝ) :
    HasDerivAt (separatrix q0 ω_b)
      (-(Real.sqrt 2 * q0 * ω_b * Real.sinh (ω_b * t) / Real.cosh (ω_b * t) ^ 2)) t := by
  have hlin : HasDerivAt (fun s : ℝ => ω_b * s) ω_b t := by
    simpa using (hasDerivAt_id t).const_mul ω_b
  have hne : Real.cosh (ω_b * t) ≠ 0 := (Real.cosh_pos _).ne'
  have h : HasDerivAt (separatrix q0 ω_b)
      ((0 * Real.cosh (ω_b * t) - Real.sqrt 2 * q0 * (Real.sinh (ω_b * t) * ω_b)) /
        Real.cosh (ω_b * t) ^ 2) t :=
    (hasDerivAt_const t (Real.sqrt 2 * q0)).div hlin.cosh hne
  refine h.congr_deriv ?_
  ring

private lemma deriv_separatrix (q0 ω_b : ℝ) :
    deriv (separatrix q0 ω_b) = fun t =>
      -(Real.sqrt 2 * q0 * ω_b * Real.sinh (ω_b * t) / Real.cosh (ω_b * t) ^ 2) :=
  funext fun t => (separatrix_hasDerivAt q0 ω_b t).deriv

private lemma deriv_separatrix_hasDerivAt (q0 ω_b t : ℝ) :
    HasDerivAt (deriv (separatrix q0 ω_b))
      (Real.sqrt 2 * q0 * ω_b ^ 2 *
        (Real.cosh (ω_b * t) ^ 2 - 2) / Real.cosh (ω_b * t) ^ 3) t := by
  rw [deriv_separatrix]
  have hlin : HasDerivAt (fun s : ℝ => ω_b * s) ω_b t := by
    simpa using (hasDerivAt_id t).const_mul ω_b
  have hne : Real.cosh (ω_b * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hsq : HasDerivAt (fun s : ℝ => Real.cosh (ω_b * s) ^ 2)
      (2 * Real.cosh (ω_b * t) * (Real.sinh (ω_b * t) * ω_b)) t :=
    (hlin.cosh.pow 2).congr_deriv (by simp)
  have h : HasDerivAt (fun s : ℝ =>
      -(Real.sqrt 2 * q0 * ω_b * Real.sinh (ω_b * s) / Real.cosh (ω_b * s) ^ 2))
      (-((Real.sqrt 2 * q0 * ω_b * (Real.cosh (ω_b * t) * ω_b) * Real.cosh (ω_b * t) ^ 2 -
        Real.sqrt 2 * q0 * ω_b * Real.sinh (ω_b * t) *
          (2 * Real.cosh (ω_b * t) * (Real.sinh (ω_b * t) * ω_b))) /
            (Real.cosh (ω_b * t) ^ 2) ^ 2)) t :=
    ((hlin.sinh.const_mul (Real.sqrt 2 * q0 * ω_b)).div hsq (pow_ne_zero 2 hne)).neg
  refine h.congr_deriv ?_
  have hs : Real.sinh (ω_b * t) ^ 2 = Real.cosh (ω_b * t) ^ 2 - 1 := by
    have := Real.cosh_sq (ω_b * t); linarith
  rw [← pow_mul, ← neg_div, div_eq_div_iff (pow_ne_zero _ hne) (pow_ne_zero _ hne)]
  linear_combination (2 * Real.sqrt 2 * q0 * ω_b ^ 2 * Real.cosh (ω_b * t) ^ 4) * hs

private lemma deriv_barrier (E_b q0 x : ℝ) :
    deriv (fun x => E_b * (x ^ 2 - q0 ^ 2) ^ 2) x = 4 * E_b * x * (x ^ 2 - q0 ^ 2) := by
  have h : HasDerivAt (fun x : ℝ => E_b * (x ^ 2 - q0 ^ 2) ^ 2)
      (E_b * (((2 : ℕ) : ℝ) * (x ^ 2 - q0 ^ 2) ^ (2 - 1) * (((2 : ℕ) : ℝ) * x ^ (2 - 1)))) x :=
    (((hasDerivAt_pow 2 x).sub_const (q0 ^ 2)).pow 2).const_mul E_b
  rw [h.deriv]
  push_cast
  ring

private lemma tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  refine tendsto_atTop_mono (f := fun x => Real.exp x / 2) (fun x => ?_)
    (Real.tendsto_exp_atTop.atTop_div_const two_pos)
  rw [Real.cosh_eq]
  have := Real.exp_pos (-x)
  linarith

private lemma tendsto_cosh_atBot : Tendsto Real.cosh atBot atTop := by
  have h := tendsto_cosh_atTop.comp tendsto_neg_atBot_atTop
  refine h.congr fun x => ?_
  simp [Real.cosh_neg]

/-- `Q_sep(t) = √2 q₀ sech(ω_b t)` with `ω_b² = 4 E_b q₀²` is the homoclinic trajectory of the unit-mass
quartic barrier `V(Q) = E_b (Q² - q₀²)²`: it solves Newton's equation, has energy `V(0) = E_b q₀⁴` and
starts and ends at the barrier top. At `q₀ = 1` the energy is `E_b`, as printed. -/
theorem separatrix_solves (E_b q0 ω_b : ℝ) (hE : 0 < E_b) (hq : 0 < q0) (hω : 0 < ω_b)
    (hfreq : ω_b ^ 2 = 4 * E_b * q0 ^ 2) :
    (∀ t, HasDerivAt (deriv (separatrix q0 ω_b))
      (-deriv (fun x => E_b * (x ^ 2 - q0 ^ 2) ^ 2) (separatrix q0 ω_b t)) t) ∧
    (∀ t, deriv (separatrix q0 ω_b) t ^ 2 / 2 + E_b * (separatrix q0 ω_b t ^ 2 - q0 ^ 2) ^ 2 =
      E_b * q0 ^ 4) ∧
    Tendsto (separatrix q0 ω_b) atTop (nhds 0) ∧ Tendsto (separatrix q0 ω_b) atBot (nhds 0) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_⟩
  · convert deriv_separatrix_hasDerivAt q0 ω_b t using 1
    rw [deriv_barrier, separatrix, hfreq]
    have hne : Real.cosh (ω_b * t) ≠ 0 := (Real.cosh_pos _).ne'
    rw [div_pow, mul_pow, h2]
    field_simp
    ring
  · have hne : Real.cosh (ω_b * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hs : Real.sinh (ω_b * t) ^ 2 = Real.cosh (ω_b * t) ^ 2 - 1 := by
      have := Real.cosh_sq (ω_b * t); linarith
    have hv : deriv (separatrix q0 ω_b) t ^ 2 =
        2 * q0 ^ 2 * (4 * E_b * q0 ^ 2) * (Real.cosh (ω_b * t) ^ 2 - 1) /
          Real.cosh (ω_b * t) ^ 4 := by
      simp only [deriv_separatrix]
      rw [← hs, ← hfreq, neg_sq, div_pow, mul_pow, mul_pow, mul_pow, h2]
      ring
    rw [hv, separatrix, div_pow, mul_pow, h2]
    field_simp
    ring
  · exact (tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop hω)).const_div_atTop _
  · exact (tendsto_cosh_atBot.comp (tendsto_id.const_mul_atBot hω)).const_div_atTop _

/-! ### The transform of the hyperbolic secant -/

private lemma sigmoid_two_mul (t : ℝ) :
    Real.sigmoid (2 * t) = Real.exp (t - Real.log (2 * Real.cosh t)) := by
  have hc : 0 < 2 * Real.cosh t := mul_pos two_pos (Real.cosh_pos t)
  rw [Real.exp_sub, Real.exp_log hc, Real.sigmoid_def, Real.cosh_eq]
  have h1 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos t
  have hn := Real.exp_pos (-t)
  rw [h1, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-Real.exp (-t)) * h2

private lemma one_sub_sigmoid_two_mul (t : ℝ) :
    1 - Real.sigmoid (2 * t) = Real.exp (-t - Real.log (2 * Real.cosh t)) := by
  rw [← Real.sigmoid_neg, show -(2 * t) = 2 * -t by ring, sigmoid_two_mul, Real.cosh_neg]

private lemma hasDerivAt_sigmoid_two_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sigmoid (2 * s))
      (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact (Real.hasDerivAt_sigmoid (2 * t)).comp t hlin

private lemma image_sigmoid_two_mul :
    (fun s : ℝ => Real.sigmoid (2 * s)) '' Set.univ = Set.Ioo 0 1 := by
  rw [Set.image_univ, ← Real.range_sigmoid]
  exact (mul_left_surjective₀ (two_ne_zero' ℝ)).range_comp Real.sigmoid

/-- The Beta integrand with `u = ½ + iw/2`, `v = ½ - iw/2`. -/
private noncomputable def betaKernel (w x : ℝ) : ℂ :=
  (x : ℂ) ^ ((1 / 2 + Complex.I * w / 2 : ℂ) - 1) *
    (1 - (x : ℂ)) ^ ((1 / 2 - Complex.I * w / 2 : ℂ) - 1)

private lemma ofReal_exp_cpow (y : ℝ) (s : ℂ) :
    ((Real.exp y : ℝ) : ℂ) ^ s = Complex.exp (y * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos y).ne'), ← Complex.ofReal_log
    (Real.exp_pos y).le, Real.log_exp]

private lemma betaKernel_subst (w t : ℝ) :
    |Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2| •
        betaKernel w (Real.sigmoid (2 * t)) =
      Complex.exp (Complex.I * w * t) * ((1 / Real.cosh t : ℝ) : ℂ) := by
  have hc : 0 < 2 * Real.cosh t := mul_pos two_pos (Real.cosh_pos t)
  have hcne : (Real.cosh t : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos t).ne'
  have hone : (1 : ℂ) - ((Real.sigmoid (2 * t) : ℝ) : ℂ) =
      ((Real.exp (-t - Real.log (2 * Real.cosh t)) : ℝ) : ℂ) := by
    rw [← one_sub_sigmoid_two_mul]; push_cast; ring
  rw [betaKernel, hone, one_sub_sigmoid_two_mul, sigmoid_two_mul, ofReal_exp_cpow, ofReal_exp_cpow,
    abs_of_pos (by positivity), Complex.real_smul]
  have hL : Complex.exp (-(Real.log (2 * Real.cosh t) : ℝ) : ℂ) =
      (((2 * Real.cosh t)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hc]
  set L := Real.log (2 * Real.cosh t) with hLdef
  have key : Complex.exp ((t - L : ℝ) : ℂ) * Complex.exp ((-t - L : ℝ) : ℂ) *
      (Complex.exp (((t - L : ℝ) : ℂ) * ((1 / 2 + Complex.I * w / 2 : ℂ) - 1)) *
        Complex.exp (((-t - L : ℝ) : ℂ) * ((1 / 2 - Complex.I * w / 2 : ℂ) - 1))) =
      Complex.exp (Complex.I * w * t) * Complex.exp (-(L : ℝ) : ℂ) := by
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hL] at key
  calc _ = 2 * (Complex.exp ((t - L : ℝ) : ℂ) * Complex.exp ((-t - L : ℝ) : ℂ) *
      (Complex.exp (((t - L : ℝ) : ℂ) * ((1 / 2 + Complex.I * w / 2 : ℂ) - 1)) *
        Complex.exp (((-t - L : ℝ) : ℂ) * ((1 / 2 - Complex.I * w / 2 : ℂ) - 1)))) := by
        push_cast; ring
    _ = _ := by
        rw [key]; push_cast; field_simp

private lemma re_half_add (w : ℝ) : 0 < (1 / 2 + Complex.I * w / 2 : ℂ).re := by simp

private lemma re_half_sub (w : ℝ) : 0 < (1 / 2 - Complex.I * w / 2 : ℂ).re := by simp

private lemma betaKernel_integrableOn (w : ℝ) :
    IntegrableOn (betaKernel w) (Set.Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (re_half_add w) (re_half_sub w)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  exact h

private lemma betaKernel_integral (w : ℝ) :
    ∫ x in Set.Ioo 0 1, betaKernel w x = ((Real.pi / Real.cosh (Real.pi * w / 2) : ℝ) : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (re_half_add w) (re_half_sub w)
  have hsum : (1 / 2 + Complex.I * w / 2 : ℂ) + (1 / 2 - Complex.I * w / 2) = 1 := by ring
  have hsub : (1 / 2 - Complex.I * w / 2 : ℂ) = 1 - (1 / 2 + Complex.I * w / 2) := by ring
  rw [hsum, Complex.Gamma_one, one_mul] at h
  have hbeta : ∫ x in Set.Ioo 0 1, betaKernel w x =
      Complex.betaIntegral (1 / 2 + Complex.I * w / 2) (1 / 2 - Complex.I * w / 2) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    rfl
  rw [hbeta, ← h, hsub, Complex.Gamma_mul_Gamma_one_sub]
  have harg : (Real.pi : ℂ) * (1 / 2 + Complex.I * w / 2) =
      (Real.pi * w / 2 : ℂ) * Complex.I + Real.pi / 2 := by ring
  rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I]
  push_cast
  rfl

/-- Fourier transform of the hyperbolic secant: `∫ e^{iωt} sech t dt = π sech(πω/2)`. -/
theorem fourier_sech (w : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (Complex.I * w * t) * ((1 / Real.cosh t : ℝ) : ℂ)) ∧
      ∫ t : ℝ, Complex.exp (Complex.I * w * t) * ((1 / Real.cosh t : ℝ) : ℂ) =
        ((Real.pi / Real.cosh (Real.pi * w / 2) : ℝ) : ℂ) := by
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun s : ℝ => Real.sigmoid (2 * s))
      (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) Set.univ t :=
    fun t _ => (hasDerivAt_sigmoid_two_mul t).hasDerivWithinAt
  have hinj : Set.InjOn (fun s : ℝ => Real.sigmoid (2 * s)) Set.univ := by
    intro a _ b _ hab
    have := Real.sigmoid_injective hab
    linarith
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv hinj
      (betaKernel w)).1 (by rw [image_sigmoid_two_mul]; exact betaKernel_integrableOn w)
    rw [integrableOn_univ] at h
    exact h.congr (Eventually.of_forall fun t => betaKernel_subst w t)
  · have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj
      (betaKernel w)
    rw [image_sigmoid_two_mul, betaKernel_integral, setIntegral_univ] at h
    rw [h]
    exact integral_congr_ae (Eventually.of_forall fun t => (betaKernel_subst w t).symm)

/-! ### The velocity transform -/

private lemma exp_mul_separatrix (q0 ω_b : ℝ) (hω : 0 < ω_b) (w t : ℝ) :
    Complex.exp (Complex.I * w * t) * ((separatrix q0 ω_b t : ℝ) : ℂ) =
      ((Real.sqrt 2 * q0 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((w / ω_b : ℝ) : ℂ) * ((ω_b * t : ℝ) : ℂ)) *
          ((1 / Real.cosh (ω_b * t) : ℝ) : ℂ)) := by
  have hne : (ω_b : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have harg : Complex.I * ((w / ω_b : ℝ) : ℂ) * ((ω_b * t : ℝ) : ℂ) = Complex.I * w * t := by
    push_cast; field_simp
  rw [harg, separatrix]
  push_cast
  ring

private lemma separatrix_transform (q0 ω_b : ℝ) (hω : 0 < ω_b) (w : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (Complex.I * w * t) * ((separatrix q0 ω_b t : ℝ) : ℂ)) ∧
      ∫ t : ℝ, Complex.exp (Complex.I * w * t) * ((separatrix q0 ω_b t : ℝ) : ℂ) =
        ((Real.sqrt 2 * q0 * (ω_b⁻¹ * (Real.pi / Real.cosh (Real.pi * w / (2 * ω_b)))) : ℝ) : ℂ) := by
  obtain ⟨hint, hval⟩ := fourier_sech (w / ω_b)
  simp only [exp_mul_separatrix q0 ω_b hω w]
  constructor
  · exact (hint.comp_mul_left' hω.ne').const_mul _
  · rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun s : ℝ => Complex.exp (Complex.I * ((w / ω_b : ℝ) : ℂ) * (s : ℂ)) *
        ((1 / Real.cosh s : ℝ) : ℂ)) ω_b, hval, abs_of_pos (inv_pos.2 hω), Complex.real_smul,
      show Real.pi * (w / ω_b) / 2 = Real.pi * w / (2 * ω_b) by field_simp]
    push_cast
    ring

private lemma abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.sinh_eq, Real.cosh_eq, abs_le]
  have h1 := Real.exp_pos x
  have h2 := Real.exp_pos (-x)
  constructor <;> linarith

private lemma continuous_deriv_separatrix (q0 ω_b : ℝ) :
    Continuous (deriv (separatrix q0 ω_b)) :=
  continuous_iff_continuousAt.2 fun t => (deriv_separatrix_hasDerivAt q0 ω_b t).continuousAt

private lemma norm_deriv_separatrix_le (q0 ω_b t : ℝ) :
    |deriv (separatrix q0 ω_b) t| ≤ |ω_b| * |separatrix q0 ω_b t| := by
  have hc := Real.cosh_pos (ω_b * t)
  rw [deriv_separatrix, separatrix, abs_neg, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hc,
    abs_of_pos (pow_pos hc 2), mul_div_assoc', div_le_div_iff₀ (pow_pos hc 2) hc]
  have h := abs_sinh_le_cosh (ω_b * t)
  have hnn : 0 ≤ |Real.sqrt 2 * q0| * |ω_b| * Real.cosh (ω_b * t) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hnn]

private lemma separatrix_integrable (q0 ω_b : ℝ) (hω : 0 < ω_b) :
    Integrable (fun t : ℝ => ((separatrix q0 ω_b t : ℝ) : ℂ)) := by
  simpa using (separatrix_transform q0 ω_b hω 0).1

private lemma deriv_separatrix_integrable (q0 ω_b : ℝ) (hω : 0 < ω_b) :
    Integrable (fun t : ℝ => ((deriv (separatrix q0 ω_b) t : ℝ) : ℂ)) := by
  refine ((separatrix_integrable q0 ω_b hω).norm.const_mul |ω_b|).mono'
    (Complex.continuous_ofReal.comp (continuous_deriv_separatrix q0 ω_b)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simpa using norm_deriv_separatrix_le q0 ω_b t

private lemma norm_exp_I_mul (w t : ℝ) : ‖Complex.exp (Complex.I * w * t)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma separatrixVelFT_eq (q0 ω_b : ℝ) (hω : 0 < ω_b) (w : ℝ) :
    separatrixVelFT q0 ω_b w = -(Complex.I * w *
      ((Real.sqrt 2 * q0 * (ω_b⁻¹ * (Real.pi / Real.cosh (Real.pi * w / (2 * ω_b)))) : ℝ) : ℂ)) := by
  obtain ⟨hint, hval⟩ := separatrix_transform q0 ω_b hω w
  have hu : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * w * s))
      (Complex.I * w * Complex.exp (Complex.I * w * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * w * (s : ℂ)) (Complex.I * w) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * w)
    simpa [mul_comm] using hlin.cexp
  have hv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((separatrix q0 ω_b s : ℝ) : ℂ))
      ((deriv (separatrix q0 ω_b) t : ℝ) : ℂ) t := fun t =>
    ((separatrix_hasDerivAt q0 ω_b t).differentiableAt.hasDerivAt).ofReal_comp
  have huv' : Integrable (fun t : ℝ => Complex.exp (Complex.I * w * t) *
      ((deriv (separatrix q0 ω_b) t : ℝ) : ℂ)) := by
    refine (deriv_separatrix_integrable q0 ω_b hω).bdd_mul (c := 1)
      (by fun_prop) (Eventually.of_forall fun t => (norm_exp_I_mul w t).le)
  have hu'v : Integrable (fun t : ℝ => Complex.I * w * Complex.exp (Complex.I * w * t) *
      ((separatrix q0 ω_b t : ℝ) : ℂ)) := by
    simpa only [mul_assoc] using hint.const_mul (Complex.I * w)
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => hu t) (fun t _ => hv t) huv' hu'v hint
  rw [separatrixVelFT, hparts, ← hval, ← integral_const_mul]
  simp only [mul_assoc]

/-- **Theorem 3.3(a), velocity transform.** `|ṽ_sep(ω)|² = q₀² · 2π²ω²/(ω_b² cosh²(πω/(2ω_b)))`. -/
theorem separatrix_velocity_transform (q0 ω_b : ℝ) (hω : 0 < ω_b) (w : ℝ) :
    Integrable (fun t : ℝ => ((deriv (separatrix q0 ω_b) t : ℝ) : ℂ)) ∧
      ‖separatrixVelFT q0 ω_b w‖ ^ 2 = q0 ^ 2 * separatrixVelSq ω_b w := by
  refine ⟨deriv_separatrix_integrable q0 ω_b hω, ?_⟩
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.cosh (Real.pi * w / (2 * ω_b)) ≠ 0 := (Real.cosh_pos _).ne'
  rw [separatrixVelFT_eq q0 ω_b hω w, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs,
    sq_abs, separatrixVelSq, mul_pow, mul_pow, h2]
  field_simp

/-! ### Measurability of the dissipative kernel -/

private lemma measurable_det_of_entries {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, Measurable fun w => A w i j) : Measurable fun w => (A w).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_fun_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => hA _ _)

private lemma measurable_inv_of_entries {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, Measurable fun w => A w i j) (i j : Fin n) :
    Measurable fun w => (A w)⁻¹ i j := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (measurable_det_of_entries hA).inv.mul (measurable_det_of_entries fun a b => ?_)
  by_cases hab : a = j
  · subst hab
    simp only [Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_ne hab]
    exact hA a b

private lemma measurable_mul_of_entries {n : ℕ} {A B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, Measurable fun w => A w i j) (hB : ∀ i j, Measurable fun w => B w i j)
    (i j : Fin n) : Measurable fun w => (A w * B w) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ => (hA i k).mul (hB k j)

/-- The dissipative kernel `ω ↦ Re K̂(-iω)` is measurable when the spectator responses are. -/
theorem dissipative_kernel_measurable {M J : ℕ} (MC : ℝ) (ω γ lam v : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ → ℂ) (hχ : ∀ j, Measurable (χ j)) :
    Measurable fun w : ℝ => (matrixDysonKernel MC v (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
      (spectatorLambda lam u fun j => χ j w) (-Complex.I * (w : ℂ))).re := by
  have hz : Measurable fun w : ℝ => -Complex.I * (w : ℂ) := by fun_prop
  have hD : ∀ i j, Measurable fun w : ℝ => cavityDysonDiag ω γ (-Complex.I * (w : ℂ)) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [cavityDysonDiag, Matrix.diagonal_apply_eq, cavityDysonScalar]
      fun_prop
    · simp only [cavityDysonDiag, Matrix.diagonal_apply_ne _ hij]
      exact measurable_const
  have hΛ : ∀ i j, Measurable fun w : ℝ => spectatorLambda lam u (fun l => χ l w) i j := by
    intro i j
    simp only [spectatorLambda, Matrix.of_apply]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun l _ => measurable_const.mul (hχ l))
  have hA : ∀ i j, Measurable fun w : ℝ => ((1 : Matrix (Fin M) (Fin M) ℂ) +
      cavityDysonDiag ω γ (-Complex.I * (w : ℂ)) * spectatorLambda lam u fun l => χ l w) i j := by
    intro i j
    simp only [Matrix.add_apply]
    exact measurable_const.add (measurable_mul_of_entries hD hΛ i j)
  have hR := measurable_mul_of_entries (measurable_inv_of_entries hA) hD
  refine Complex.measurable_re.comp ?_
  simp only [matrixDysonKernel, dotProduct, Matrix.mulVec]
  refine (hz.mul measurable_const).inv.mul (Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (Finset.measurable_fun_sum _ fun j _ => (hR i j).mul measurable_const))

end OpticalCavityChemistryParadox
