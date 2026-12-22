-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.LoopEnvironments.Fourier

import Mathlib

@[expose] public section

/-! # Exponential moments of the quadratic action in a quartic well

The action `𝒜` is at most `(A/N)(1 + ∫|x_C|²)`. A quartic lower bound on the potential absorbs
`A(1 + ∫|x_C|²)` into half of the potential up to a constant, and convexity of the exponential gives
`e^{a₀𝒜} ≤ 1 + (a₀/N) e^{A(1 + ∫|x_C|²)}`. -/

set_option linter.unusedSectionVars false

namespace OpticalCavityChemistryParadox.LoopEnv

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

/-- Convexity of the exponential between `0` and `x`. -/
lemma exp_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ) :
    Real.exp (t * x) ≤ 1 + t * Real.exp x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) (sub_nonneg.2 ht1) ht0
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  linarith

/-- Half of a quartic potential absorbs a quadratic term. -/
lemma quartic_absorb {β a b A : ℝ} (hβ : 0 < β) (ha : 0 < a) (r v : ℝ) (hv : a * r ^ 2 - b ≤ v) :
    A * (1 + r) ≤ (A + β * b / 2 + A ^ 2 / (2 * β * a)) + β / 2 * v := by
  have h1 : A * r ≤ A ^ 2 / (2 * β * a) + β / 2 * (a * r ^ 2) := by
    have h2 : A ^ 2 / (2 * β * a) + β / 2 * (a * r ^ 2) - A * r =
        (A - β * a * r) ^ 2 / (2 * β * a) := by
      field_simp
      ring
    have h3 : 0 ≤ (A - β * a * r) ^ 2 / (2 * β * a) := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ β / 2)]

variable {β hbar : ℝ} [Fact (0 < β * hbar)] {S : PFSystem}

variable (S) in
/-- Squared size `|x_C|²` of the coordinates of the molecules in `C`. -/
def sizeSq (C : Finset (Fin S.N)) (x : S.Conf) : ℝ := ∑ i ∈ C, ∑ j, x i j ^ 2

lemma continuous_sizeSq (C : Finset (Fin S.N)) : Continuous (sizeSq S C) := by
  unfold sizeSq
  fun_prop

lemma sizeSq_nonneg (C : Finset (Fin S.N)) (x : S.Conf) : 0 ≤ sizeSq S C x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {X : S.MatterLoops β hbar} {C : Finset (Fin S.N)}

lemma integrable_circle {f : AddCircle (β * hbar) → ℝ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Linear growth of the dipoles bounds the mean square by the size of the loop. -/
lemma meanSq_le_size {c1 c0 : ℝ} {k : Fin S.M}
    (h : Continuous (S.dipOn C k))
    (hgrow : ∀ x : S.Conf, |S.dipOn C k x| ≤ c1 * Real.sqrt (sizeSq S C x) + c0) (w : X.Ω) :
    meanSq X C k w ≤ 2 * (c1 ^ 2 + c0 ^ 2) *
      (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle) := by
  have hr : Continuous fun t => sizeSq S C (X.path w t) :=
    (continuous_sizeSq C).comp (X.continuous_path w)
  have h1 : 2 * (c1 ^ 2 + c0 ^ 2) * (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle) =
      ∫ t, 2 * (c1 ^ 2 + c0 ^ 2) * (1 + sizeSq S C (X.path w t)) ∂AddCircle.haarAddCircle := by
    rw [integral_const_mul, integral_add (integrable_const _) (integrable_circle hr)]
    simp
  rw [h1]
  refine integral_mono (integrable_circle ((continuous_dipLoop h w).pow 2))
    (integrable_circle (by fun_prop)) fun t => ?_
  have h2 := hgrow (X.path w t)
  have h3 := sizeSq_nonneg C (X.path w t)
  have h4 := Real.sq_sqrt h3
  have h5 := Real.sqrt_nonneg (sizeSq S C (X.path w t))
  change S.dipOn C k (X.path w t) ^ 2 ≤ 2 * (c1 ^ 2 + c0 ^ 2) * (1 + sizeSq S C (X.path w t))
  have h6 : S.dipOn C k (X.path w t) ^ 2 ≤
      (c1 * Real.sqrt (sizeSq S C (X.path w t)) + c0) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h7 : (c1 * Real.sqrt (sizeSq S C (X.path w t)) + c0) ^ 2 ≤
      2 * (c1 ^ 2 * sizeSq S C (X.path w t) + c0 ^ 2) := by
    nlinarith [sq_nonneg (c1 * Real.sqrt (sizeSq S C (X.path w t)) - c0)]
  nlinarith [mul_nonneg (sq_nonneg c0) h3, sq_nonneg c1]

/-- Collective scaling bounds the action by `1/N` times the size of the loop. -/
lemma quadAction_le_size (hS : S.IsPhysical) (hβ : 0 < β) {c1 c0 α_max : ℝ}
    {α : Fin S.M → ℝ} (hscal : S.HasScaling α α_max)
    (h : ∀ k, Continuous (S.dipOn C k))
    (hgrow : ∀ k (x : S.Conf), |S.dipOn C k x| ≤ c1 * Real.sqrt (sizeSq S C x) + c0) (w : X.Ω) :
    loopQuadAction X C w ≤ β * max α_max 0 * S.M * (c1 ^ 2 + c0 ^ 2) *
      (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle) / S.N := by
  have hN : (0 : ℝ) < S.N := by exact_mod_cast hscal.N_pos
  have hr : 0 ≤ ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle :=
    integral_nonneg fun t => sizeSq_nonneg C _
  refine (quadAction_le hS hβ h w).trans ?_
  have hk : ∀ k, β / 2 * S.lam k ^ 2 * meanSq X C k w ≤
      β / 2 * (max α_max 0 / S.N) * (2 * (c1 ^ 2 + c0 ^ 2) *
        (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle)) := by
    intro k
    rw [hscal.lam_sq k]
    refine mul_le_mul ?_ (meanSq_le_size (h k) (hgrow k) w) (meanSq_nonneg k w)
      (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right ((hscal.α_le k).trans (le_max_left _ _)) hN.le
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exponential moment of the size under the bare matter law. -/
lemma lintegral_exp_size_le (hβ : 0 < β) {a b A J : ℝ} (ha : 0 < a) {VC : S.Conf → ℝ}
    (hVC : Continuous VC) (hquart : ∀ x : S.Conf, a * sizeSq S C x ^ 2 - b ≤ VC x)
    (W : Measure X.Ω) (c : ℝ≥0∞)
    (hlaw : X.law = c • W.withDensity (fun w => ENNReal.ofReal
      (Real.exp (-β * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle))))
    (hJ : c * ∫⁻ w, ENNReal.ofReal
      (Real.exp (-(β / 2) * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) ∂W ≤ ENNReal.ofReal J) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (A *
        (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle))) ∂X.law ≤
      ENNReal.ofReal (Real.exp (A + β * b / 2 + A ^ 2 / (2 * β * a))) * ENNReal.ofReal J := by
  have hVm : Measurable fun w : X.Ω => ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle :=
    measurable_circle_integral hVC
  have hrm : Measurable fun w : X.Ω => ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle :=
    measurable_circle_integral (continuous_sizeSq C)
  have hexp : ∀ w : X.Ω, A * (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle) ≤
      (A + β * b / 2 + A ^ 2 / (2 * β * a)) +
        β / 2 * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle := by
    intro w
    have h1 : Continuous fun t => sizeSq S C (X.path w t) :=
      (continuous_sizeSq C).comp (X.continuous_path w)
    have h2 : Continuous fun t => VC (X.path w t) := hVC.comp (X.continuous_path w)
    have h3 : ∫ t, A * (1 + sizeSq S C (X.path w t)) ∂AddCircle.haarAddCircle ≤
        ∫ t, ((A + β * b / 2 + A ^ 2 / (2 * β * a)) + β / 2 * VC (X.path w t))
          ∂AddCircle.haarAddCircle :=
      integral_mono (integrable_circle (by fun_prop))
        (integrable_circle (continuous_const.add (continuous_const.mul h2)))
        fun t => quartic_absorb hβ ha _ _ (hquart (X.path w t))
    rw [integral_const_mul, integral_add (integrable_const _) (integrable_circle h1),
      integral_add (integrable_const _) ((integrable_circle h2).const_mul _),
      integral_const_mul] at h3
    simpa using h3
  have hfm : Measurable fun w : X.Ω => ENNReal.ofReal
      (Real.exp (-β * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) :=
    (hVm.const_mul _).exp.ennreal_ofReal
  have hgm : Measurable fun w : X.Ω => ENNReal.ofReal (Real.exp (A *
      (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle))) :=
    ((hrm.const_add 1).const_mul A).exp.ennreal_ofReal
  have hhm : Measurable fun w : X.Ω => ENNReal.ofReal
      (Real.exp (-(β / 2) * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) :=
    (hVm.const_mul _).exp.ennreal_ofReal
  have hstep : ∫⁻ w, ENNReal.ofReal (Real.exp (A *
        (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle))) ∂X.law =
      c * ∫⁻ w, ENNReal.ofReal (Real.exp (-β * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) *
        ENNReal.ofReal (Real.exp (A *
          (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle))) ∂W := by
    rw [hlaw, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hfm hgm]
    rfl
  rw [hstep]
  calc c * ∫⁻ w, ENNReal.ofReal (Real.exp (-β * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) *
        ENNReal.ofReal (Real.exp (A *
          (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle))) ∂W
      ≤ c * ∫⁻ w, ENNReal.ofReal (Real.exp (A + β * b / 2 + A ^ 2 / (2 * β * a))) *
          ENNReal.ofReal
            (Real.exp (-(β / 2) * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) ∂W := by
        refine mul_le_mul' le_rfl (lintegral_mono fun w => ?_)
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        linarith [hexp w]
    _ = ENNReal.ofReal (Real.exp (A + β * b / 2 + A ^ 2 / (2 * β * a))) *
          (c * ∫⁻ w, ENNReal.ofReal
            (Real.exp (-(β / 2) * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) ∂W) := by
        rw [lintegral_const_mul _ hhm, mul_left_comm]
    _ ≤ _ := by gcongr

/-- A bound on a `lintegral` under the law passes to the conditional law at the cost of `1/p₀`. -/
lemma lintegral_cond_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) {p0 : ℝ}
    (hp : ENNReal.ofReal p0 ≤ μ E) (f : Ω → ℝ≥0∞) {L : ℝ≥0∞} (hL : ∫⁻ w, f w ∂μ ≤ L) :
    ∫⁻ w, f w ∂(ProbabilityTheory.cond μ E) ≤ (ENNReal.ofReal p0)⁻¹ * L := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 hp) ((setLIntegral_le_lintegral _ _).trans hL)

/-- **Exponential moments in a quartic well**, conditional law. -/
theorem quartic_cumulant (hS : S.IsPhysical) (hβ : 0 < β) {a b c1 c0 α_max J p0 a0 : ℝ}
    (ha : 0 < a) (hp0 : 0 < p0) (ha0 : 0 < a0) (haN : a0 ≤ S.N)
    {α : Fin S.M → ℝ} (hscal : S.HasScaling α α_max) (h : ∀ k, Continuous (S.dipOn C k))
    {VC : S.Conf → ℝ} (hVC : Continuous VC)
    (hquart : ∀ x : S.Conf, a * sizeSq S C x ^ 2 - b ≤ VC x)
    (hgrow : ∀ k (x : S.Conf), |S.dipOn C k x| ≤ c1 * Real.sqrt (sizeSq S C x) + c0)
    (W : Measure X.Ω) (c : ℝ≥0∞)
    (hlaw : X.law = c • W.withDensity (fun w => ENNReal.ofReal
      (Real.exp (-β * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle))))
    (hJ : c * ∫⁻ w, ENNReal.ofReal
      (Real.exp (-(β / 2) * ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle)) ∂W ≤ ENNReal.ofReal J)
    (E : Set X.Ω) (hE : ENNReal.ofReal p0 ≤ X.law E) {A : ℝ}
    (hA : A = β * max α_max 0 * S.M * (c1 ^ 2 + c0 ^ 2)) :
    Integrable (fun w => Real.exp (a0 * loopQuadAction X C w)) (ProbabilityTheory.cond X.law E) ∧
      1 / β * Real.log (∫ w, Real.exp (a0 * loopQuadAction X C w)
        ∂(ProbabilityTheory.cond X.law E)) ≤
        a0 / β * (Real.exp (A + β * b / 2 + A ^ 2 / (2 * β * a)) * max J 0 / p0) / S.N := by
  have hN : (0 : ℝ) < S.N := by exact_mod_cast hscal.N_pos
  have hE0 : X.law E ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hp0) hE).ne'
  have : IsProbabilityMeasure (ProbabilityTheory.cond X.law E) :=
    ProbabilityTheory.cond_isProbabilityMeasure hE0
  set D : ℝ := A + β * b / 2 + A ^ 2 / (2 * β * a) with hD
  let R : X.Ω → ℝ := fun w => A * (1 + ∫ t, sizeSq S C (X.path w t) ∂AddCircle.haarAddCircle)
  have hRm : Measurable R :=
    ((measurable_circle_integral (continuous_sizeSq C)).const_add 1).const_mul A
  have hlin : ∫⁻ w, ENNReal.ofReal (Real.exp (R w)) ∂(ProbabilityTheory.cond X.law E) ≤
      ENNReal.ofReal (Real.exp D * max J 0 / p0) := by
    refine (lintegral_cond_le X.law E hE _
      (lintegral_exp_size_le hβ ha hVC hquart W c hlaw hJ)).trans (le_of_eq ?_)
    have hJ' : ENNReal.ofReal J = ENNReal.ofReal (max J 0) := by
      rcases le_total J 0 with hJ0 | hJ0
      · rw [max_eq_right hJ0, ENNReal.ofReal_of_nonpos hJ0, ENNReal.ofReal_zero]
      · rw [max_eq_left hJ0]
    rw [hJ', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_mul (inv_pos.2 hp0).le]
    congr 1
    ring
  have hRint : Integrable (fun w => Real.exp (R w)) (ProbabilityTheory.cond X.law E) :=
    (lintegral_ofReal_ne_top_iff_integrable hRm.exp.aestronglyMeasurable
      (ae_of_all _ fun w => (Real.exp_pos _).le)).1 (hlin.trans_lt ENNReal.ofReal_lt_top).ne
  have hRle : ∫ w, Real.exp (R w) ∂(ProbabilityTheory.cond X.law E) ≤
      Real.exp D * max J 0 / p0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => (Real.exp_pos _).le)
      hRm.exp.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  have hpt : ∀ w, Real.exp (a0 * loopQuadAction X C w) ≤ 1 + a0 / S.N * Real.exp (R w) := by
    intro w
    refine le_trans (Real.exp_le_exp.2 ?_)
      (exp_mul_le (by positivity) ((div_le_one hN).2 haN) (R w))
    have h1 := quadAction_le_size hS hβ hscal h hgrow w
    rw [← hA] at h1
    calc a0 * loopQuadAction X C w ≤ a0 * (R w / S.N) := mul_le_mul_of_nonneg_left h1 ha0.le
      _ = a0 / S.N * R w := by ring
  have hbd : Integrable (fun w => 1 + a0 / S.N * Real.exp (R w))
      (ProbabilityTheory.cond X.law E) := (integrable_const _).add (hRint.const_mul _)
  have hint : Integrable (fun w => Real.exp (a0 * loopQuadAction X C w))
      (ProbabilityTheory.cond X.law E) := by
    refine hbd.mono' ((measurable_loopQuadAction hS hβ h).const_mul a0).exp.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpt w
  refine ⟨hint, ?_⟩
  have hle : ∫ w, Real.exp (a0 * loopQuadAction X C w) ∂(ProbabilityTheory.cond X.law E) ≤
      1 + a0 / S.N * (Real.exp D * max J 0 / p0) := by
    calc ∫ w, Real.exp (a0 * loopQuadAction X C w) ∂(ProbabilityTheory.cond X.law E)
        ≤ ∫ w, (1 + a0 / S.N * Real.exp (R w)) ∂(ProbabilityTheory.cond X.law E) :=
          integral_mono hint hbd hpt
      _ = 1 + a0 / S.N * ∫ w, Real.exp (R w) ∂(ProbabilityTheory.cond X.law E) := by
          rw [integral_add (integrable_const _) (hRint.const_mul _), integral_const_mul]
          simp
      _ ≤ _ := by gcongr
  have hlog := Real.log_le_sub_one_of_pos (integral_exp_pos hint)
  calc 1 / β * Real.log (∫ w, Real.exp (a0 * loopQuadAction X C w)
        ∂(ProbabilityTheory.cond X.law E))
      ≤ 1 / β * (a0 / S.N * (Real.exp D * max J 0 / p0)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end OpticalCavityChemistryParadox.LoopEnv
