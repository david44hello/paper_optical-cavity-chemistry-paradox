-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Loops
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter PFSystem ProbabilityTheory

/-! ### Real Fourier basis of the circle

The functions `cos (ν_n t) + sin (ν_n t)`, `n ∈ ℤ`, are a real orthonormal family. -/

section Hartley

variable {T : ℝ} [Fact (0 < T)]

/-- `cos (2πnt/T) + sin (2πnt/T)`. -/
private noncomputable def cas (n : ℤ) (t : AddCircle T) : ℝ :=
  (fourier n t : ℂ).re + (fourier n t : ℂ).im

omit [Fact (0 < T)] in
private lemma continuous_cas (n : ℤ) : Continuous (cas (T := T) n) :=
  (Complex.continuous_re.comp (fourier n).continuous).add
    (Complex.continuous_im.comp (fourier n).continuous)

private lemma integrable_haar {E : Type*} [NormedAddCommGroup E] {f : AddCircle T → E}
    (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [Fact (0 < T)] in
private lemma norm_fourier_apply (n : ℤ) (t : AddCircle T) : ‖(fourier n t : ℂ)‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma integral_im_fourier (m : ℤ) :
    ∫ t : AddCircle T, (fourier m t : ℂ).im ∂AddCircle.haarAddCircle = 0 := by
  have h := integral_neg_eq_self (fun t : AddCircle T => (fourier m t : ℂ).im)
    AddCircle.haarAddCircle
  have h2 : ∀ t : AddCircle T, (fourier m (-t) : ℂ).im = -(fourier m t : ℂ).im := by
    intro t
    have : (fourier m (-t) : ℂ) = (fourier (-m) t : ℂ) := by
      simp only [fourier_apply, smul_neg, neg_smul]
    rw [this, fourier_neg, Complex.conj_im]
  simp only [h2, integral_neg] at h
  linarith

omit [Fact (0 < T)] in
private lemma cas_sq (n : ℤ) (t : AddCircle T) :
    cas n t * cas n t = 1 + (fourier (n + n) t : ℂ).im := by
  have h1 : (fourier n t : ℂ).re ^ 2 + (fourier n t : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (fourier n t : ℂ)
    rw [norm_fourier_apply, Complex.normSq_apply] at this
    linarith
  rw [fourier_add, Complex.mul_im, cas]
  linarith

private lemma integral_cas_sq (n : ℤ) :
    ∫ t : AddCircle T, cas n t * cas n t ∂AddCircle.haarAddCircle = 1 := by
  have h1 : Integrable (fun t : AddCircle T => (fourier (n + n) t : ℂ).im)
      AddCircle.haarAddCircle :=
    integrable_haar (Complex.continuous_im.comp (fourier (n + n)).continuous)
  simp_rw [cas_sq]
  rw [integral_add (integrable_const _) h1, integral_im_fourier]
  simp

private lemma integrable_fourier_mul (f : C(AddCircle T, ℝ)) (n : ℤ) :
    Integrable (fun t : AddCircle T => (fourier n t : ℂ) * (f t : ℂ)) AddCircle.haarAddCircle :=
  integrable_haar ((fourier n).continuous.mul (Complex.continuous_ofReal.comp f.continuous))

private lemma integral_cas_mul (f : C(AddCircle T, ℝ)) (n : ℤ) :
    ∫ t : AddCircle T, cas n t * f t ∂AddCircle.haarAddCircle =
      (matsubaraCoeff f n).re + (matsubaraCoeff f n).im := by
  have hre := Complex.reCLM.integral_comp_comm (integrable_fourier_mul f n)
  have him := Complex.imCLM.integral_comp_comm (integrable_fourier_mul f n)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  rw [matsubaraCoeff, ← hre, ← him, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [cas, add_mul]
  · exact (integrable_fourier_mul f n).re
  · exact (integrable_fourier_mul f n).im

private lemma matsubaraCoeff_neg (f : C(AddCircle T, ℝ)) (n : ℤ) :
    matsubaraCoeff f (-n) = (starRingEnd ℂ) (matsubaraCoeff f n) := by
  rw [matsubaraCoeff, matsubaraCoeff, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [fourier_neg, map_mul, Complex.conj_ofReal]

private lemma norm_matsubaraCoeff_le (f : C(AddCircle T, ℝ)) (n : ℤ) :
    ‖matsubaraCoeff f n‖ ≤ ‖f‖ := by
  have := norm_integral_le_of_norm_le_const (μ := (AddCircle.haarAddCircle : Measure (AddCircle T)))
    (f := fun t => (fourier n t : ℂ) * (f t : ℂ)) (C := ‖f‖)
    (Eventually.of_forall fun t => by
      rw [norm_mul, norm_fourier_apply, one_mul, Complex.norm_real]
      exact f.norm_coe_le_norm t)
  simpa [matsubaraCoeff] using this

/-- The variance of a smeared coordinate in the real basis agrees with the one in the Matsubara
basis, because the variances are even in `n`. -/
private lemma hasSum_variance {v : ℤ → ℝ} (hv0 : ∀ n, 0 ≤ v n) (hvs : Summable v)
    (hsymm : ∀ n, v (-n) = v n) (f : C(AddCircle T, ℝ)) :
    HasSum (fun n => v n * (∫ t : AddCircle T, cas n t * f t ∂AddCircle.haarAddCircle) ^ 2)
      (∑' n, ‖matsubaraCoeff f n‖ ^ 2 * v n) := by
  have hsq : ∀ n, ‖matsubaraCoeff f n‖ ^ 2 =
      (matsubaraCoeff f n).re ^ 2 + (matsubaraCoeff f n).im ^ 2 := by
    intro n; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hle : ∀ n, ‖matsubaraCoeff f n‖ ^ 2 ≤ ‖f‖ ^ 2 := fun n =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_matsubaraCoeff_le f n) 2
  have h1 : Summable fun n => ‖matsubaraCoeff f n‖ ^ 2 * v n := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (hv0 n))
      (fun n => mul_le_mul_of_nonneg_right (hle n) (hv0 n)) (hvs.mul_left _)
  have h2 : Summable fun n =>
      2 * (matsubaraCoeff f n).re * (matsubaraCoeff f n).im * v n := by
    refine Summable.of_norm_bounded h1 fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv0 n)]
    refine mul_le_mul_of_nonneg_right ?_ (hv0 n)
    rw [hsq, abs_le]
    constructor <;> nlinarith [sq_nonneg ((matsubaraCoeff f n).re + (matsubaraCoeff f n).im),
      sq_nonneg ((matsubaraCoeff f n).re - (matsubaraCoeff f n).im)]
  have h3 : ∑' n, 2 * (matsubaraCoeff f n).re * (matsubaraCoeff f n).im * v n = 0 := by
    have h := (Equiv.neg ℤ).tsum_eq
      (fun n => 2 * (matsubaraCoeff f n).re * (matsubaraCoeff f n).im * v n)
    simp only [Equiv.neg_apply, matsubaraCoeff_neg, Complex.conj_re, Complex.conj_im, hsymm,
      mul_neg, neg_mul, tsum_neg] at h
    linarith
  have h4 := h1.hasSum.add h2.hasSum
  rw [h3, add_zero] at h4
  refine h4.congr_fun fun n => ?_
  rw [integral_cas_mul, hsq]; ring

end Hartley

/-! ### Independent standard Gaussians -/

/-- Law of a sequence of independent standard Gaussians. -/
private noncomputable abbrev seqLaw : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ => gaussianReal 0 1

private lemma mp_coord (n : ℤ) :
    MeasurePreserving (fun w : ℤ → ℝ => w n) seqLaw (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ : ℤ => gaussianReal 0 1) n

private lemma memLp_coord (n : ℤ) : MemLp (fun w : ℤ → ℝ => w n) 2 seqLaw :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (mp_coord n)

private lemma iIndepFun_coord (b : ℤ → ℝ) :
    iIndepFun (fun (n : ℤ) (w : ℤ → ℝ) => b n * w n) seqLaw :=
  iIndepFun_infinitePi (P := fun _ : ℤ => gaussianReal 0 1) (X := fun n x => b n * x)
    (fun n => by fun_prop)

private lemma integral_coord (n : ℤ) : ∫ w, w n ∂seqLaw = 0 := by
  have := (mp_coord n).map_eq
  calc ∫ w, w n ∂seqLaw = ∫ x, x ∂(seqLaw.map fun w : ℤ → ℝ => w n) := by
        rw [integral_map (measurable_pi_apply n).aemeasurable (by fun_prop)]
    _ = 0 := by rw [this, integral_id_gaussianReal]

private lemma integral_coord_mul (n m : ℤ) :
    ∫ w, w n * w m ∂seqLaw = if n = m then 1 else 0 := by
  split_ifs with h
  · subst h
    calc ∫ w, w n * w n ∂seqLaw = ∫ x, x * x ∂(seqLaw.map fun w : ℤ → ℝ => w n) := by
          rw [integral_map (measurable_pi_apply n).aemeasurable (by fun_prop)]
      _ = ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
          rw [(mp_coord n).map_eq]; simp only [sq]
      _ = 1 := by
          have := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x)
            (by fun_prop) (by simp)
          rw [variance_fun_id_gaussianReal] at this
          simpa using this.symm
  · have hind : IndepFun (fun w : ℤ → ℝ => w n) (fun w : ℤ → ℝ => w m) seqLaw := by
      simpa using (iIndepFun_coord fun _ => 1).indepFun h
    have := hind.integral_mul_eq_mul_integral
      (measurable_pi_apply n).aestronglyMeasurable (measurable_pi_apply m).aestronglyMeasurable
    simpa [integral_coord] using this

/-- Characteristic function of a finite linear combination of independent standard Gaussians. -/
private lemma charFun_finsetSum (b : ℤ → ℝ) (s : Finset ℤ) (u : ℝ) :
    charFun (seqLaw.map fun w => ∑ n ∈ s, b n * w n) u =
      Complex.exp (-(((∑ n ∈ s, b n ^ 2 : ℝ) : ℂ) * u ^ 2 / 2)) := by
  have h1 : ∀ n, charFun (seqLaw.map fun w : ℤ → ℝ => b n * w n) u =
      Complex.exp (-(((b n ^ 2 : ℝ) : ℂ) * u ^ 2 / 2)) := by
    intro n
    have : (seqLaw.map fun w : ℤ → ℝ => b n * w n) =
        (gaussianReal 0 1).map (fun x => b n * x) := by
      rw [← (mp_coord n).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [this, gaussianReal_map_const_mul, charFun_gaussianReal]
    congr 1
    simp
  have hm : ∀ n ∈ s, AEMeasurable (fun w : ℤ → ℝ => b n * w n) seqLaw := fun n _ =>
    Measurable.aemeasurable (measurable_const.mul (measurable_pi_apply n))
  rw [iIndepFun.charFun_map_fun_finsetSum_eq_prod hm ((iIndepFun_coord b).restrict _)]
  rw [Finset.prod_apply]
  simp_rw [h1]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]

/-- Characteristic functions are Lipschitz for the `L¹` distance. -/
private lemma norm_charFun_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : Integrable (fun w => X w - Y w) μ) (u : ℝ) :
    ‖charFun (μ.map Y) u - charFun (μ.map X) u‖ ≤ |u| * ∫ w, |X w - Y w| ∂μ := by
  have hb : ∀ Z : Ω → ℝ, Measurable Z →
      Integrable (fun w => Complex.exp (u * Z w * Complex.I)) μ := by
    intro Z hZ
    refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun w => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (hb Y hY) (hb X hX),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hXY.abs.const_mul _) (Eventually.of_forall fun w => ?_)
  have h1 : Complex.exp (u * Y w * Complex.I) - Complex.exp (u * X w * Complex.I) =
      -(Complex.exp (((u * Y w : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((u * (X w - Y w) : ℝ) : ℂ)) - 1)) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, neg_sub]
    congr 2 <;> (push_cast; ring_nf)
  rw [h1, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul]

/-- An `L¹` limit of finite linear combinations of independent standard Gaussians is Gaussian. -/
private lemma map_eq_gaussian_of_tendsto {b : ℤ → ℝ} {σ : ℝ} (hb : HasSum (fun n => b n ^ 2) σ)
    {X : (ℤ → ℝ) → ℝ} (hX : Measurable X)
    (hint : ∀ s : Finset ℤ, Integrable (fun w => X w - ∑ n ∈ s, b n * w n) seqLaw)
    (hlim : Tendsto (fun s : Finset ℤ => ∫ w, |X w - ∑ n ∈ s, b n * w n| ∂seqLaw) atTop (𝓝 0)) :
    seqLaw.map X = gaussianReal 0 (Real.toNNReal σ) := by
  have hσ : 0 ≤ σ := hb.nonneg fun n => sq_nonneg _
  have : IsProbabilityMeasure (seqLaw.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have h1 : Tendsto (fun s : Finset ℤ => charFun (seqLaw.map fun w => ∑ n ∈ s, b n * w n) u) atTop
      (𝓝 (charFun (seqLaw.map X) u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun s => norm_nonneg _)
      (fun s => norm_charFun_sub_le hX (by fun_prop) (hint s) u) ?_
    simpa using hlim.const_mul |u|
  have h2 : Tendsto (fun s : Finset ℤ => charFun (seqLaw.map fun w => ∑ n ∈ s, b n * w n) u) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal σ)) u)) := by
    simp_rw [charFun_finsetSum]
    rw [charFun_gaussianReal]
    have h3 : Tendsto (fun s : Finset ℤ => ((∑ n ∈ s, b n ^ 2 : ℝ) : ℂ)) atTop (𝓝 (σ : ℂ)) :=
      (Complex.continuous_ofReal.tendsto σ).comp hb
    have h4 := (Complex.continuous_exp.tendsto _).comp
      (((h3.mul_const ((u : ℂ) ^ 2)).div_const 2).neg)
    have h5 : Complex.exp ((u : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
        ((Real.toNNReal σ : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2) =
        Complex.exp (-((σ : ℂ) * (u : ℂ) ^ 2 / 2)) := by
      rw [Real.coe_toNNReal σ hσ]; congr 1; simp
    rw [h5]
    exact h4
  exact tendsto_nhds_unique h1 h2

/-! ### One damped mode -/

section OneMode

variable {T : ℝ} [Fact (0 < T)]

/-- `g_n(w) (cos (ν_n t) + sin (ν_n t))`. -/
private noncomputable def modeTerm (n : ℤ) (z : (ℤ → ℝ) × AddCircle T) : ℝ := z.1 n * cas n z.2

omit [Fact (0 < T)] in
private lemma measurable_modeTerm (n : ℤ) : Measurable (modeTerm (T := T) n) :=
  ((measurable_pi_apply n).comp measurable_fst).mul
    ((continuous_cas n).measurable.comp measurable_snd)

private lemma memLp_modeTerm (n : ℤ) :
    MemLp (modeTerm (T := T) n) 2 (seqLaw.prod AddCircle.haarAddCircle) := by
  rw [memLp_two_iff_integrable_sq (measurable_modeTerm n).aestronglyMeasurable]
  have h1 : Integrable (fun w : ℤ → ℝ => w n ^ 2) seqLaw := (memLp_coord n).integrable_sq
  have h2 : Integrable (fun t : AddCircle T => cas n t ^ 2) AddCircle.haarAddCircle :=
    integrable_haar ((continuous_cas n).pow 2)
  refine (h1.mul_prod h2).congr (Eventually.of_forall fun z => ?_)
  simp [modeTerm, mul_pow]

private noncomputable def modeVec (n : ℤ) :
    Lp ℝ 2 (seqLaw.prod (AddCircle.haarAddCircle : Measure (AddCircle T))) :=
  (memLp_modeTerm n).toLp

private lemma orthonormal_modeVec : Orthonormal ℝ (modeVec (T := T)) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [L2.inner_def]
  have h : ∫ z, inner ℝ (modeVec (T := T) n z) (modeVec m z)
        ∂(seqLaw.prod (AddCircle.haarAddCircle : Measure (AddCircle T))) =
      ∫ z, (z.1 n * z.1 m) * (cas n z.2 * cas m z.2)
        ∂(seqLaw.prod (AddCircle.haarAddCircle : Measure (AddCircle T))) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_modeTerm (T := T) n).coeFn_toLp,
      (memLp_modeTerm (T := T) m).coeFn_toLp] with z hn hm
    simp only [modeVec, hn, hm, modeTerm, RCLike.inner_apply, conj_trivial]
    ring
  rw [h, integral_prod_mul (fun w : ℤ → ℝ => w n * w m) (fun t : AddCircle T => cas n t * cas m t),
    integral_coord_mul]
  split_ifs with hnm
  · subst hnm; rw [integral_cas_sq, one_mul]
  · rw [zero_mul]

/-- The random Fourier series converges in `L²` of the product of the sample space and the
circle. -/
private lemma exists_limit {v : ℤ → ℝ} (hv0 : ∀ n, 0 ≤ v n) (hvs : Summable v) :
    ∃ F : (ℤ → ℝ) × AddCircle T → ℝ, StronglyMeasurable F ∧
      MemLp F 2 (seqLaw.prod AddCircle.haarAddCircle) ∧
      Tendsto (fun s : Finset ℤ => ∫ z, |F z - ∑ n ∈ s, Real.sqrt (v n) * modeTerm n z|
        ∂(seqLaw.prod AddCircle.haarAddCircle)) atTop (𝓝 0) := by
  have hsum : Summable fun n => Real.sqrt (v n) • modeVec (T := T) n := by
    have := (orthonormal_modeVec (T := T)).orthogonalFamily.summable_iff_norm_sq_summable
      (fun n => Real.sqrt (v n))
    simp only [LinearIsometry.toSpanSingleton_apply] at this
    rw [this]
    refine hvs.congr fun n => ?_
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hv0 n)]
  obtain ⟨F, hF⟩ := hsum
  refine ⟨F, Lp.stronglyMeasurable F, Lp.memLp F, ?_⟩
  have hF' : Tendsto (fun s : Finset ℤ => ‖(∑ n ∈ s, Real.sqrt (v n) • modeVec (T := T) n) - F‖)
      atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hF
  refine squeeze_zero (fun s => integral_nonneg fun z => abs_nonneg _) (fun s => ?_) hF'
  rw [norm_sub_rev]
  set H := F - ∑ n ∈ s, Real.sqrt (v n) • modeVec (T := T) n with hH
  have h1 : ∀ᵐ z ∂(seqLaw.prod (AddCircle.haarAddCircle : Measure (AddCircle T))),
      ∀ n, (modeVec (T := T) n) z = modeTerm n z :=
    ae_all_iff.2 fun n => (memLp_modeTerm (T := T) n).coeFn_toLp
  have h2 : ∀ᵐ z ∂(seqLaw.prod (AddCircle.haarAddCircle : Measure (AddCircle T))),
      ∀ n, (Real.sqrt (v n) • modeVec (T := T) n : Lp ℝ 2 _) z =
        Real.sqrt (v n) * modeVec (T := T) n z :=
    ae_all_iff.2 fun n => Lp.coeFn_smul _ _
  have h3 : (fun z => |F z - ∑ n ∈ s, Real.sqrt (v n) * modeTerm n z|)
      =ᵐ[seqLaw.prod (AddCircle.haarAddCircle : Measure (AddCircle T))] fun z => ‖H z‖ := by
    filter_upwards [h1, h2, Lp.coeFn_sub F (∑ n ∈ s, Real.sqrt (v n) • modeVec (T := T) n),
      Lp.coeFn_fun_finsetSum s (fun n => Real.sqrt (v n) • modeVec (T := T) n)]
      with z hz1 hz2 hz3 hz4
    rw [hH, hz3, Pi.sub_apply, hz4, Real.norm_eq_abs]
    simp only [hz2, hz1]
  rw [integral_congr_ae h3,
    integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable H),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable H),
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top H)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- Existence of the path of one mode with prescribed even summable Matsubara variances. -/
private lemma exists_modePath {v : ℤ → ℝ} (hv0 : ∀ n, 0 ≤ v n) (hvs : Summable v)
    (hsymm : ∀ n, v (-n) = v n) :
    ∃ path : (ℤ → ℝ) → AddCircle T → ℝ,
      (Measurable fun z : (ℤ → ℝ) × AddCircle T => path z.1 z.2) ∧
      (∀ w, MemLp (path w) 2 AddCircle.haarAddCircle) ∧
      ∀ f : C(AddCircle T, ℝ),
        seqLaw.map (fun w => ∫ t, path w t * f t ∂AddCircle.haarAddCircle) =
          gaussianReal 0 (Real.toNNReal (∑' n, ‖matsubaraCoeff f n‖ ^ 2 * v n)) := by
  classical
  obtain ⟨F, hFm, hF2, hFlim⟩ := exists_limit (T := T) hv0 hvs
  set A : Set (ℤ → ℝ) :=
    {w | ∫⁻ t, ‖F (w, t)‖ₑ ^ (2 : ℝ) ∂(AddCircle.haarAddCircle : Measure (AddCircle T)) < ∞} with hA
  have hAm : MeasurableSet A := by
    refine measurableSet_lt ?_ measurable_const
    exact Measurable.lintegral_prod_right' (f := fun z => ‖F z‖ₑ ^ (2 : ℝ))
      (hFm.measurable.enorm.pow_const _)
  have hAae : ∀ᵐ w ∂seqLaw, w ∈ A := by
    have h1 : ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂(seqLaw.prod (AddCircle.haarAddCircle :
        Measure (AddCircle T))) < ∞ := by
      have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
        ENNReal.ofNat_ne_top hFm.aestronglyMeasurable).1 hF2
      simpa using this
    rw [lintegral_prod _ (hFm.measurable.enorm.pow_const _).aemeasurable] at h1
    exact ae_lt_top (Measurable.lintegral_prod_right' (f := fun z => ‖F z‖ₑ ^ (2 : ℝ))
      (hFm.measurable.enorm.pow_const _)) h1.ne
  have hpm : Measurable fun z : (ℤ → ℝ) × AddCircle T => if z.1 ∈ A then F (z.1, z.2) else 0 :=
    Measurable.ite (measurable_fst hAm) hFm.measurable measurable_const
  refine ⟨fun w t => if w ∈ A then F (w, t) else 0, hpm, fun w => ?_, fun f => ?_⟩
  · by_cases hw : w ∈ A
    · simp only [hw, ite_true]
      refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        (hFm.measurable.comp measurable_prodMk_left).aestronglyMeasurable).2 ?_
      simpa [hA] using hw
    · simp only [hw, ite_false]
      exact MemLp.zero'
  · set μ := seqLaw.prod (AddCircle.haarAddCircle : Measure (AddCircle T)) with hμ
    set b : ℤ → ℝ := fun n =>
      Real.sqrt (v n) * ∫ t : AddCircle T, cas n t * f t ∂AddCircle.haarAddCircle with hbdef
    have hb : HasSum (fun n => b n ^ 2) (∑' n, ‖matsubaraCoeff f n‖ ^ 2 * v n) := by
      refine (hasSum_variance hv0 hvs hsymm f).congr_fun fun n => ?_
      rw [hbdef]; simp only []; rw [mul_pow, Real.sq_sqrt (hv0 n)]
    have hXm : Measurable fun w : ℤ → ℝ =>
        ∫ t, (if w ∈ A then F (w, t) else 0) * f t ∂AddCircle.haarAddCircle := by
      have : StronglyMeasurable fun z : (ℤ → ℝ) × AddCircle T =>
          (if z.1 ∈ A then F (z.1, z.2) else 0) * f z.2 :=
        (hpm.mul (f.continuous.measurable.comp measurable_snd)).stronglyMeasurable
      exact this.integral_prod_right'.measurable
    -- the difference between the path and a partial sum
    let D : Finset ℤ → (ℤ → ℝ) × AddCircle T → ℝ := fun s z =>
      F z - ∑ n ∈ s, Real.sqrt (v n) * modeTerm n z
    have hDint : ∀ s, Integrable (D s) μ := fun s =>
      (hF2.integrable (by norm_num)).sub (integrable_finsetSum _ fun n _ =>
        ((memLp_modeTerm n).integrable (by norm_num)).const_mul _)
    have hfb : ∀ z : (ℤ → ℝ) × AddCircle T, ‖f z.2‖ ≤ ‖f‖ := fun z => f.norm_coe_le_norm _
    have hDfint : ∀ s, Integrable (fun z => D s z * f z.2) μ := fun s =>
      (hDint s).mul_bdd (c := ‖f‖)
        (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall hfb)
    have hpartial : ∀ (s : Finset ℤ) (w : ℤ → ℝ),
        ∫ t : AddCircle T, (∑ n ∈ s, Real.sqrt (v n) * modeTerm n (w, t)) * f t
          ∂AddCircle.haarAddCircle = ∑ n ∈ s, b n * w n := by
      intro s w
      have h1 : ∀ t : AddCircle T, (∑ n ∈ s, Real.sqrt (v n) * modeTerm n (w, t)) * f t =
          ∑ n ∈ s, (Real.sqrt (v n) * w n) * (cas n t * f t) := by
        intro t
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [modeTerm]; ring
      have h2 : ∀ n, Integrable (fun t : AddCircle T => (Real.sqrt (v n) * w n) *
          (cas n t * f t)) AddCircle.haarAddCircle := fun n =>
        integrable_haar (continuous_const.mul ((continuous_cas n).mul f.continuous))
      simp_rw [h1]
      rw [integral_finsetSum _ fun n _ => h2 n]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, hbdef]; ring
    have hpartint : ∀ (s : Finset ℤ) (w : ℤ → ℝ), Integrable (fun t : AddCircle T =>
        (∑ n ∈ s, Real.sqrt (v n) * modeTerm n (w, t)) * f t) AddCircle.haarAddCircle := by
      intro s w
      refine integrable_haar (Continuous.mul ?_ f.continuous)
      refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
      exact continuous_const.mul (continuous_cas n)
    have hdiff : ∀ s : Finset ℤ, (fun w =>
        (∫ t, (if w ∈ A then F (w, t) else 0) * f t ∂AddCircle.haarAddCircle) -
          ∑ n ∈ s, b n * w n) =ᵐ[seqLaw]
        fun w => ∫ t, D s (w, t) * f t ∂AddCircle.haarAddCircle := by
      intro s
      filter_upwards [hAae, (hDfint s).prod_right_ae] with w hw hi
      rw [← hpartial s w]
      simp only [hw, ite_true]
      have h1 : Integrable (fun t : AddCircle T => F (w, t) * f t) AddCircle.haarAddCircle := by
        refine (hi.add (hpartint s w)).congr (Eventually.of_forall fun t => ?_)
        simp only [D, Pi.add_apply]; ring
      rw [← integral_sub h1 (hpartint s w)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [D]; ring
    refine map_eq_gaussian_of_tendsto hb hXm (fun s => ?_) ?_
    · exact ((hDfint s).integral_prod_left).congr (hdiff s).symm
    · have hlim := hFlim.const_mul ‖f‖
      rw [mul_zero] at hlim
      refine squeeze_zero (fun s => integral_nonneg fun w => abs_nonneg _) (fun s => ?_) hlim
      calc ∫ w, |(∫ t, (if w ∈ A then F (w, t) else 0) * f t ∂AddCircle.haarAddCircle) -
              ∑ n ∈ s, b n * w n| ∂seqLaw
          = ∫ w, |∫ t, D s (w, t) * f t ∂AddCircle.haarAddCircle| ∂seqLaw := by
            refine integral_congr_ae ?_
            filter_upwards [hdiff s] with w hw
            rw [hw]
        _ ≤ ∫ w, ∫ t, |D s (w, t) * f t| ∂AddCircle.haarAddCircle ∂seqLaw := by
            refine integral_mono ((hDfint s).integral_prod_left).abs
              ((hDfint s).abs.integral_prod_left) fun w => ?_
            exact abs_integral_le_integral_abs
        _ = ∫ z, |D s z * f z.2| ∂μ := (integral_prod _ (hDfint s).abs).symm
        _ ≤ ∫ z, ‖f‖ * |D s z| ∂μ := by
            refine integral_mono (hDfint s).abs ((hDint s).abs.const_mul _) fun z => ?_
            simp only [abs_mul]
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hfb z) (abs_nonneg _)
        _ = ‖f‖ * ∫ z, |D s z| ∂μ := integral_const_mul _ _

end OneMode

/-! ### The variances of the damped cavity -/

private lemma summable_cavityVariance {β hbar ω : ℝ} {γ : ℝ → ℝ} (hβ : 0 < β) (hħ : 0 < hbar)
    (hω : 0 < ω) (hγ : ∀ ν, 0 ≤ ν → 0 ≤ γ ν) :
    Summable fun n : ℤ => (β * (matsubaraFreq β hbar n ^ 2 +
      |matsubaraFreq β hbar n| * γ |matsubaraFreq β hbar n| + ω ^ 2))⁻¹ := by
  have hs : Summable fun n : ℤ =>
      (β * (2 * Real.pi / (β * hbar)) ^ 2)⁻¹ * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.2 one_lt_two).mul_left _
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
  by_contra h0
  refine hn ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast h0
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  have hg := mul_nonneg (abs_nonneg (matsubaraFreq β hbar n))
    (hγ _ (abs_nonneg (matsubaraFreq β hbar n)))
  have hfreq : matsubaraFreq β hbar n ^ 2 = (2 * Real.pi / (β * hbar)) ^ 2 * (n : ℝ) ^ 2 := by
    rw [matsubaraFreq]; ring
  have hpos : 0 < (2 * Real.pi / (β * hbar)) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  rw [mul_assoc, ← hfreq]
  refine mul_le_mul_of_nonneg_left ?_ hβ.le
  nlinarith [sq_nonneg ω]

variable {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- The free cavity loop measure exists. It is built as a random Fourier series in the real orthonormal
basis `cos (ν_n t) + sin (ν_n t)`, `n ∈ ℤ`, whose real coefficients are independent Gaussians with the
stated variances. -/
theorem cavityLoops_nonempty (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    Nonempty (S.CavityLoops β hbar) := by
  classical
  let v : Fin S.M → ℤ → ℝ := fun k n => (β * (matsubaraFreq β hbar n ^ 2 +
      |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| + S.ω k ^ 2))⁻¹
  have hv0 : ∀ k n, 0 ≤ v k n := by
    intro k n
    have := mul_nonneg (abs_nonneg (matsubaraFreq β hbar n))
      (hS.γhat_nonneg k _ (abs_nonneg (matsubaraFreq β hbar n)))
    simp only [v]; positivity
  have hvs : ∀ k, Summable (v k) := fun k =>
    summable_cavityVariance hβ hħ (hS.ω_pos k) (hS.γhat_nonneg k)
  have hsymm : ∀ k n, v k (-n) = v k n := by
    intro k n
    have h : matsubaraFreq β hbar (-n) = -matsubaraFreq β hbar n := by
      simp only [matsubaraFreq]; push_cast; ring
    simp only [v, h, abs_neg, neg_sq]
  choose path hpm hpL hpG using fun k =>
    exists_modePath (T := β * hbar) (hv0 k) (hvs k) (hsymm k)
  have hsm : ∀ k (f : C(AddCircle (β * hbar), ℝ)),
      Measurable fun w : ℤ → ℝ => ∫ t, path k w t * f t ∂AddCircle.haarAddCircle := by
    intro k f
    have : StronglyMeasurable fun z : (ℤ → ℝ) × AddCircle (β * hbar) =>
        path k z.1 z.2 * f z.2 :=
      ((hpm k).mul (f.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hpk : ∀ k, Measurable fun z : (Fin S.M → ℤ → ℝ) × AddCircle (β * hbar) =>
      path k (z.1 k) z.2 := by
    intro k
    have h : Measurable fun z : (Fin S.M → ℤ → ℝ) × AddCircle (β * hbar) => (z.1 k, z.2) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd
    exact (hpm k).comp h
  exact ⟨{
    Ω := Fin S.M → ℤ → ℝ
    mΩ := inferInstance
    law := Measure.pi fun _ => seqLaw
    prob := inferInstance
    path := fun k w t => path k (w k) t
    measurable_path := hpk
    memLp_path := fun k w => hpL k (w k)
    gaussian := fun k f => by
      have h1 : (Measure.pi fun _ : Fin S.M => seqLaw).map (fun w => w k) = seqLaw :=
        (measurePreserving_eval (fun _ : Fin S.M => seqLaw) k).map_eq
      have h2 := Measure.map_map (μ := Measure.pi fun _ : Fin S.M => seqLaw) (hsm k f)
        (measurable_pi_apply k)
      rw [h1, hpG k f] at h2
      simp only [div_eq_mul_inv]
      exact h2.symm
    indep := fun f => iIndepFun_pi (μ := fun _ : Fin S.M => seqLaw)
      (X := fun k w => ∫ t, path k w t * f k t ∂AddCircle.haarAddCircle)
      fun k => (hsm k (f k)).aemeasurable }⟩

end OpticalCavityChemistryParadox
