-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.LoopEquilibrium.Gauss
import Mathlib

@[expose] public section

/-! # Averages over the matter loops

Rotation invariance, three integration lemmas (sum of nonnegative terms, Jensen's inequality for the
exponential, first moment from an exponential moment), and the linear functional of the matter loop
that gives the smeared mean displacement. -/

namespace OpticalCavityChemistryParadox

namespace LoopAux

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory Filter ProbabilityTheory PFSystem

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A series of nonnegative functions with summable integrals has an integrable sum. -/
theorem integrable_tsum_of_nonneg {ι : Type*} [Countable ι] {F : ι → Ω → ℝ}
    (hF0 : ∀ i x, 0 ≤ F i x) (hF : ∀ i, Integrable (F i) μ)
    (hsum : Summable fun i => ∫ x, F i x ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ ∧
      ∫ x, ∑' i, F i x ∂μ = ∑' i, ∫ x, F i x ∂μ := by
  have hnorm : ∀ i, ∫ x, ‖F i x‖ ∂μ = ∫ x, F i x ∂μ := fun i =>
    integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (hF0 i x))
  have h := hasSum_integral_of_summable_integral_norm hF (by simpa only [hnorm] using hsum)
  refine ⟨?_, h.tsum_eq.symm⟩
  by_cases h0 : ∫ x, ∑' i, F i x ∂μ = 0
  · rw [h0, hasSum_zero_iff_of_nonneg fun i => integral_nonneg (hF0 i)] at h
    have h1 : ∀ i, F i =ᵐ[μ] 0 := fun i =>
      (integral_eq_zero_iff_of_nonneg (hF0 i) (hF i)).mp (congrFun h i)
    refine (integrable_zero Ω ℝ μ).congr ?_
    filter_upwards [ae_all_iff.mpr h1] with x hx
    simp [hx]
  · by_contra hn
    exact h0 (integral_undef hn)

/-- Jensen's inequality for the exponential. -/
theorem exp_neg_integral_le [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Integrable A μ)
    (hE : Integrable (fun x => Real.exp (-A x)) μ) :
    Real.exp (-∫ x, A x ∂μ) ≤ ∫ x, Real.exp (-A x) ∂μ := by
  set m := ∫ x, A x ∂μ with hm
  have h1 : ∀ x, Real.exp (-m) * (1 + m - A x) ≤ Real.exp (-A x) := by
    intro x
    have h2 := Real.add_one_le_exp (m - A x)
    have h3 : Real.exp (-A x) = Real.exp (-m) * Real.exp (m - A x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hi : Integrable (fun x => Real.exp (-m) * (1 + m - A x)) μ :=
    ((integrable_const _).sub hA).const_mul _
  have h4 := integral_mono hi hE h1
  rw [integral_const_mul, integral_sub (integrable_const _) hA] at h4
  simpa [← hm] using h4

/-- First moment of `F` with weight `e^W` from its Gaussian exponential moments. -/
theorem first_moment {F W : Ω → ℝ} (hF : AEStronglyMeasurable F μ)
    (hW : AEStronglyMeasurable W μ) (L V K : ℝ)
    (h : ∀ s : ℝ, Integrable (fun v => Real.exp (s * F v + W v)) μ ∧
      ∫ v, Real.exp (s * F v + W v) ∂μ = Real.exp (s * L + s ^ 2 * V / 2 + K)) :
    Integrable (fun v => F v * Real.exp (W v)) μ ∧
      ∫ v, F v * Real.exp (W v) ∂μ = L * Real.exp K ∧
      ∫ v, ‖F v * Real.exp (W v)‖ ∂μ ≤ (|L| + 2 * Real.exp (V / 2)) * Real.exp K := by
  have hmeas : AEStronglyMeasurable (fun v => F v * Real.exp (W v)) μ :=
    hF.mul (Real.continuous_exp.comp_aestronglyMeasurable hW)
  have h0 := h 0
  simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h0
  have h1 := h 1
  have h2 := h (-1)
  have habs : ∀ (x : ℝ), |x| ≤ Real.exp x + Real.exp (-x) := by
    intro x
    have h3 := Real.add_one_le_exp x
    have h4 := Real.add_one_le_exp (-x)
    have h5 := Real.exp_pos x
    have h6 := Real.exp_pos (-x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- pointwise bound around the mean
  have hpt : ∀ v, ‖F v * Real.exp (W v)‖ ≤ |L| * Real.exp (W v) +
      (Real.exp (-L) * Real.exp (1 * F v + W v) + Real.exp L * Real.exp (-1 * F v + W v)) := by
    intro v
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 : |F v| ≤ |L| + (Real.exp (F v - L) + Real.exp (-(F v - L))) := by
      have h4 := habs (F v - L)
      have h5 := abs_sub_abs_le_abs_sub (F v) L
      linarith
    have h6 : Real.exp (-L) * Real.exp (1 * F v + W v) =
        Real.exp (F v - L) * Real.exp (W v) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h7 : Real.exp L * Real.exp (-1 * F v + W v) =
        Real.exp (-(F v - L)) * Real.exp (W v) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h6, h7]
    calc |F v| * Real.exp (W v)
        ≤ (|L| + (Real.exp (F v - L) + Real.exp (-(F v - L)))) * Real.exp (W v) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = _ := by ring
  have hbi : Integrable (fun v => |L| * Real.exp (W v) +
      (Real.exp (-L) * Real.exp (1 * F v + W v) + Real.exp L * Real.exp (-1 * F v + W v))) μ :=
    (h0.1.const_mul _).add ((h1.1.const_mul _).add (h2.1.const_mul _))
  have hint : Integrable (fun v => F v * Real.exp (W v)) μ :=
    hbi.mono' hmeas (ae_of_all _ hpt)
  refine ⟨hint, ?_, ?_⟩
  · -- the function below is nonnegative and vanishes at `s = 0`
    set I := ∫ v, F v * Real.exp (W v) ∂μ with hI
    have hpos : ∀ s : ℝ, 0 ≤ Real.exp (s * L + s ^ 2 * V / 2 + K) - Real.exp K - s * I := by
      intro s
      have h3 : 0 ≤ ∫ v, (Real.exp (s * F v + W v) - Real.exp (W v) -
          s * (F v * Real.exp (W v))) ∂μ := by
        refine integral_nonneg fun v => ?_
        show 0 ≤ _
        have h4 := Real.add_one_le_exp (s * F v)
        rw [Real.exp_add]
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (W v)).le
        linarith
      have hs1 : Integrable (fun v => Real.exp (s * F v + W v) - Real.exp (W v)) μ :=
        (h s).1.sub h0.1
      rw [integral_sub hs1 (hint.const_mul _), integral_sub (h s).1 h0.1,
        integral_const_mul, (h s).2, h0.2] at h3
      exact h3
    have hder : HasDerivAt
        (fun s : ℝ => Real.exp (s * L + s ^ 2 * V / 2 + K) - Real.exp K - s * I)
        (L * Real.exp K - I) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => s * L + s ^ 2 * V / 2 + K) L 0 := by
        have h4 := (((hasDerivAt_id (0 : ℝ)).mul_const L).add
          ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const V).div_const 2)).add_const K
        refine h4.congr_deriv ?_
        simp
      have h5 := (h3.exp.sub_const (Real.exp K)).sub ((hasDerivAt_id (0 : ℝ)).mul_const I)
      refine h5.congr_deriv ?_
      simp [mul_comm]
    have hmin : IsLocalMin
        (fun s : ℝ => Real.exp (s * L + s ^ 2 * V / 2 + K) - Real.exp K - s * I) 0 := by
      refine Eventually.of_forall fun s => ?_
      have h3 := hpos s
      simpa using h3
    have h6 := hmin.hasDerivAt_eq_zero hder
    linarith
  · refine (integral_mono hint.norm hbi hpt).trans (le_of_eq ?_)
    have h12 : Integrable (fun v => Real.exp (-L) * Real.exp (1 * F v + W v) +
        Real.exp L * Real.exp (-1 * F v + W v)) μ := (h1.1.const_mul _).add (h2.1.const_mul _)
    rw [integral_add (h0.1.const_mul _) h12,
      integral_add (h1.1.const_mul _) (h2.1.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, h0.2, h1.2, h2.2, ← Real.exp_add, ← Real.exp_add,
      add_mul, mul_assoc, ← Real.exp_add]
    have h3 : -L + (1 * L + 1 ^ 2 * V / 2 + K) = V / 2 + K := by ring
    have h4 : L + (-1 * L + (-1) ^ 2 * V / 2 + K) = V / 2 + K := by ring
    rw [h3, h4]
    ring

end Abstract

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-! ### Rotation of imaginary time -/

omit [Fact (0 < β * hbar)] in
theorem integral_rot (X : S.MatterLoops β hbar) (a : AddCircle (β * hbar)) {F : X.Ω → ℝ}
    (hF : AEStronglyMeasurable F X.law) :
    ∫ w, F (X.rot a w) ∂X.law = ∫ w, F w ∂X.law := by
  have hmp := X.measurePreserving_rot a
  have h := integral_map (μ := X.law) hmp.measurable.aemeasurable (f := F)
    (by rw [hmp.map_eq]; exact hF)
  rw [hmp.map_eq] at h
  exact h.symm

omit [Fact (0 < β * hbar)] in
theorem dipPath_eq_rot (X : S.MatterLoops β hbar) (k : Fin S.M) (t t' : AddCircle (β * hbar))
    (w : X.Ω) : X.dipPath k w t' = X.dipPath k (X.rot (t' - t) w) t := by
  rw [dipPath_rot, add_sub_cancel]

theorem effectiveAction_rot (X : S.MatterLoops β hbar) (a : AddCircle (β * hbar)) (w : X.Ω) :
    loopEffectiveAction X (X.rot a w) = loopEffectiveAction X w := by
  have h : ∀ k n, ‖X.dipMode k n (X.rot a w)‖ = ‖X.dipMode k n w‖ := by
    intro k n
    unfold MatterLoops.dipMode
    rw [← norm_matsubaraCoeff_rotate (X.dipPath k w) a n]
    congr 2
    ext t
    exact dipPath_rot X k a w t
  unfold loopEffectiveAction
  simp only [h]

/-- If `φ(M_k(x(t)))` is integrable at one time, it is integrable on the product of the path space
with the circle, and its mean does not depend on time. -/
theorem integrable_prod_of_time (hS : S.IsPhysical) (hdip : ∀ k, Continuous (S.dip k))
    (X : S.MatterLoops β hbar) (k : Fin S.M) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (t : AddCircle (β * hbar)) (hint : Integrable (fun w => φ (X.dipPath k w t)) X.law) :
    Integrable (fun z : X.Ω × AddCircle (β * hbar) => φ (X.dipPath k z.1 z.2))
        (X.law.prod AddCircle.haarAddCircle) ∧
      ∀ t', ∫ w, φ (X.dipPath k w t') ∂X.law = ∫ w, φ (X.dipPath k w t) ∂X.law := by
  have hm := hφ.measurable.comp (measurable_dipPath hS hdip X k)
  have hmt : ∀ t, Measurable fun w => φ (X.dipPath k w t) := fun t =>
    hφ.measurable.comp ((hS.measurable_dip k).comp (X.measurable_path t))
  have hcongr : ∀ t', (fun w => φ (X.dipPath k w t')) =
      (fun w => φ (X.dipPath k w t)) ∘ X.rot (t' - t) := by
    intro t'
    ext w
    rw [dipPath_eq_rot X k t t' w]
    rfl
  constructor
  · refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t' => ?_, ?_⟩
    · show Integrable (fun w => φ (X.dipPath k w t')) X.law
      rw [hcongr t']
      exact ((X.measurePreserving_rot _).integrable_comp hint.aestronglyMeasurable).mpr hint
    · have hc : ∀ t', ∫ w, ‖φ (X.dipPath k w t')‖ ∂X.law =
          ∫ w, ‖φ (X.dipPath k w t)‖ ∂X.law := by
        intro t'
        rw [← integral_rot X (t' - t) (F := fun w => ‖φ (X.dipPath k w t)‖)
          hint.norm.aestronglyMeasurable]
        congr 1
        ext w
        rw [dipPath_eq_rot X k t t' w]
      show Integrable (fun t' => ∫ w, ‖φ (X.dipPath k w t')‖ ∂X.law) _
      simp only [hc]
      exact integrable_const _
  · intro t'
    rw [← integral_rot X (t' - t) (F := fun w => φ (X.dipPath k w t))
      hint.aestronglyMeasurable]
    congr 1
    ext w
    rw [dipPath_eq_rot X k t t' w]

theorem stronglyMeasurable_dipMode (hS : S.IsPhysical) (hdip : ∀ k, Continuous (S.dip k))
    (X : S.MatterLoops β hbar) (k : Fin S.M) (n : ℤ) :
    StronglyMeasurable (X.dipMode k n) := by
  have h1 : Measurable fun z : X.Ω × AddCircle (β * hbar) => (fourier n z.2 : ℂ) :=
    (fourier n).continuous.measurable.comp measurable_snd
  have h2 : Measurable fun z : X.Ω × AddCircle (β * hbar) =>
      (fourier n z.2 : ℂ) * (X.dipPath k z.1 z.2 : ℂ) :=
    h1.mul (Complex.measurable_ofReal.comp (measurable_dipPath hS hdip X k))
  exact h2.stronglyMeasurable.integral_prod_right' (ν := AddCircle.haarAddCircle)

/-! ### The mean of a smeared displacement -/

/-- The profile `f - ω_k² ∑_n (β cavVar_n) f^{(n)} e_n`, whose Matsubara components are
`w_k(ν_n) f^{(n)}`. -/
noncomputable def screened (S : PFSystem) (β hbar : ℝ) [Fact (0 < β * hbar)] (k : Fin S.M)
    (f : AddCircle (β * hbar) → ℝ) (t : AddCircle (β * hbar)) : ℝ :=
  f t - β * S.ω k ^ 2 * kern (cavVar S β hbar k) f t

theorem continuous_screened (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) (k : Fin S.M)
    {f : AddCircle (β * hbar) → ℝ} (hf : Continuous f) :
    Continuous (screened S β hbar k f) :=
  hf.sub (continuous_const.mul
    (continuous_kern (summable_cavVar hS hβ hħ k) (cavVar_nonneg hS hβ k) f))

theorem integral_screened (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) (k : Fin S.M)
    {f : AddCircle (β * hbar) → ℝ} (hf : Continuous f) :
    ∫ t, screened S β hbar k f t ∂AddCircle.haarAddCircle = 0 := by
  unfold screened
  have hk := continuous_kern (summable_cavVar (β := β) (hbar := hbar) hS hβ hħ k)
    (cavVar_nonneg hS hβ k) f
  have hk' : Continuous fun t => β * S.ω k ^ 2 * kern (cavVar S β hbar k) f t :=
    continuous_const.mul hk
  rw [integral_sub (integrable_circle hf) (integrable_circle hk'),
    integral_const_mul, integral_kern (summable_cavVar hS hβ hħ k) (cavVar_nonneg hS hβ k) f,
    cavVar_zero, ← mul_assoc, mul_inv_cancel₀ (mul_pos hβ (pow_pos (hS.ω_pos k) 2)).ne', one_mul,
    sub_self]

/-- Smeared mean displacement at a fixed matter loop. -/
noncomputable def meanDisp (X : S.MatterLoops β hbar) (k : Fin S.M)
    (f : AddCircle (β * hbar) → ℝ) (w : X.Ω) : ℝ :=
  S.lam k / S.ω k * ∫ t, X.dipPath k w t * screened S β hbar k f t ∂AddCircle.haarAddCircle

/-- Exponential moments of the smeared shifted displacement at a fixed matter loop. -/
theorem exp_shifted (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    (k : Fin S.M) (f : C(AddCircle (β * hbar), ℝ)) (w : X.Ω) (s : ℝ) :
    Integrable (fun v => Real.exp (s * (∫ t, (Q.path k v t + S.lam k / S.ω k * X.dipPath k w t) *
        f t ∂AddCircle.haarAddCircle) + -couplingExponent X Q (w, v))) Q.law ∧
      ∫ v, Real.exp (s * (∫ t, (Q.path k v t + S.lam k / S.ω k * X.dipPath k w t) *
        f t ∂AddCircle.haarAddCircle) + -couplingExponent X Q (w, v)) ∂Q.law =
      Real.exp (s * meanDisp X k f w +
        s ^ 2 * (∑' n, cavVar S β hbar k n * ‖matsubaraCoeff f n‖ ^ 2) / 2 +
        -(loopEffectiveAction X w) / hbar) := by
  have hcD : ∀ j, Continuous (X.dipPath j w) := fun j => continuous_dipPath hdip X j w
  have hb := summable_cavVar (β := β) (hbar := hbar) hS hβ hħ k
  have hb0 := cavVar_nonneg (β := β) (hbar := hbar) hS hβ k
  set g : Fin S.M → AddCircle (β * hbar) → ℝ :=
    fun j t => -(β * S.ω j * S.lam j) * X.dipPath j w t with hg
  have hgc : ∀ j, Continuous (g j) := fun j => continuous_const.mul (hcD j)
  set σ : Fin S.M → ℝ := fun j => if j = k then s else 0 with hσ
  let G : Fin S.M → C(AddCircle (β * hbar), ℝ) := fun j =>
    ⟨fun t => g j t + σ j * f t, (hgc j).add (continuous_const.mul f.continuous)⟩
  obtain ⟨h1, h2⟩ := exp_linear hS hβ Q G
  set c := β / 2 * ∑ j, S.lam j ^ 2 * ∫ t, X.dipPath j w t ^ 2 ∂AddCircle.haarAddCircle with hc
  set d := S.lam k / S.ω k * ∫ t, X.dipPath k w t * f t ∂AddCircle.haarAddCircle with hd
  have hsplit : ∀ v, s * (∫ t, (Q.path k v t + S.lam k / S.ω k * X.dipPath k w t) *
        f t ∂AddCircle.haarAddCircle) + -couplingExponent X Q (w, v) =
      (∑ j, ∫ t, Q.path j v t * G j t ∂AddCircle.haarAddCircle) + (s * d - c) := by
    intro v
    have h3 : ∫ t, (Q.path k v t + S.lam k / S.ω k * X.dipPath k w t) * f t
        ∂AddCircle.haarAddCircle =
        (∫ t, Q.path k v t * f t ∂AddCircle.haarAddCircle) + d := by
      have hDf : Continuous fun t => S.lam k / S.ω k * (X.dipPath k w t * f t) :=
        continuous_const.mul ((hcD k).mul f.continuous)
      rw [hd, ← integral_const_mul, ← integral_add (integrable_path_mul Q k v f.continuous)
        (integrable_circle hDf)]
      congr 1
      ext t
      ring
    have h4 : ∀ j, ∫ t, Q.path j v t * G j t ∂AddCircle.haarAddCircle =
        (∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle) +
          σ j * ∫ t, Q.path j v t * f t ∂AddCircle.haarAddCircle := by
      intro j
      rw [← integral_const_mul, ← integral_add (integrable_path_mul Q j v (hgc j))
        ((integrable_path_mul Q j v f.continuous).const_mul _)]
      congr 1
      ext t
      show Q.path j v t * (g j t + σ j * f t) = _
      ring
    rw [couplingExponent_eq hS hdip, h3]
    simp only [h4]
    rw [Finset.sum_add_distrib]
    simp only [hσ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hquad : (∑ j, (∑' n, cavVar S β hbar j n * ‖matsubaraCoeff (G j) n‖ ^ 2) / 2) =
      (∑ j, (∑' n, cavVar S β hbar j n * ‖matsubaraCoeff (g j) n‖ ^ 2) / 2) +
        s * (∫ t, g k t * kern (cavVar S β hbar k) f t ∂AddCircle.haarAddCircle) +
        s ^ 2 * (∑' n, cavVar S β hbar k n * ‖matsubaraCoeff f n‖ ^ 2) / 2 := by
    have h5 : ∀ j, (∑' n, cavVar S β hbar j n * ‖matsubaraCoeff (G j) n‖ ^ 2) / 2 =
        (∑' n, cavVar S β hbar j n * ‖matsubaraCoeff (g j) n‖ ^ 2) / 2 +
        (if j = k then
          (s * (∫ t, g k t * kern (cavVar S β hbar k) f t ∂AddCircle.haarAddCircle) +
          s ^ 2 * (∑' n, cavVar S β hbar k n * ‖matsubaraCoeff f n‖ ^ 2) / 2) else 0) := by
      intro j
      have h6 := quad_add (summable_cavVar (β := β) (hbar := hbar) hS hβ hħ j)
        (cavVar_nonneg hS hβ j) f.continuous (hgc j) (σ j)
      have h7 : (∑' n, cavVar S β hbar j n * ‖matsubaraCoeff (G j) n‖ ^ 2) =
        ∑' n, cavVar S β hbar j n * ‖matsubaraCoeff (fun t => g j t + σ j * f t) n‖ ^ 2 := rfl
      rw [h7, h6]
      by_cases hj : j = k
      · subst hj
        simp only [hσ, ite_true]
        ring
      · simp only [hσ, ite_eq_right hj]
        ring
    simp only [h5]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hmean : meanDisp X k f w = d +
      ∫ t, g k t * kern (cavVar S β hbar k) f t ∂AddCircle.haarAddCircle := by
    have hkc := continuous_kern hb hb0 f
    have h8 : ∫ t, X.dipPath k w t * screened S β hbar k f t ∂AddCircle.haarAddCircle =
        (∫ t, X.dipPath k w t * f t ∂AddCircle.haarAddCircle) - β * S.ω k ^ 2 *
          ∫ t, X.dipPath k w t * kern (cavVar S β hbar k) f t ∂AddCircle.haarAddCircle := by
      have hc1 : Continuous fun t => X.dipPath k w t * f t := (hcD k).mul f.continuous
      have hc2 : Continuous fun t =>
          β * S.ω k ^ 2 * (X.dipPath k w t * kern (cavVar S β hbar k) f t) :=
        continuous_const.mul ((hcD k).mul hkc)
      rw [← integral_const_mul, ← integral_sub (integrable_circle hc1) (integrable_circle hc2)]
      congr 1
      ext t
      unfold screened
      ring
    have h9 : ∫ t, g k t * kern (cavVar S β hbar k) f t ∂AddCircle.haarAddCircle =
        -(β * S.ω k * S.lam k) *
          ∫ t, X.dipPath k w t * kern (cavVar S β hbar k) f t ∂AddCircle.haarAddCircle := by
      rw [← integral_const_mul]
      congr 1
      ext t
      simp only [hg]
      ring
    unfold meanDisp
    rw [h8, h9, hd]
    have hω := (hS.ω_pos k).ne'
    field_simp
    ring
  simp only [hsplit, Real.exp_add _ (s * d - c)]
  refine ⟨h1.mul_const _, ?_⟩
  rw [integral_mul_const, h2, ← Real.exp_add]
  congr 1
  rw [hquad, hmean, effectiveAction_eq hS hβ hħ hdip X w]
  ring

end LoopAux

end OpticalCavityChemistryParadox
