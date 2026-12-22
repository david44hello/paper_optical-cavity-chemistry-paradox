-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.System
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib

@[expose] public section

/-! # Thermal averages of quadratic functions

Let `U` be a positive definite quadratic function on a finite-dimensional space and `ρ ∝ e^{-βU}`.
A linear map that preserves `U` preserves `ρ`: it scales the volume by a constant, and the constant is
one because the total mass of `e^{-βU}` is finite and positive. The parallelogram identity then gives
`⟨f(L z + w)⟩ = ⟨f⟩ + f(w)` for every quadratic `f`, every shift `w` and every such map `L`. -/

namespace OpticalCavityChemistryParadox.DonorThermal

open scoped BigOperators ENNReal
open MeasureTheory

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}

/-- Continuous homogeneous quadratic functions, characterized by the parallelogram identity. -/
structure IsQuad (f : E → ℝ) : Prop where
  cont : Continuous f
  para : ∀ u w, f (u + w) + f (-u + w) = 2 * f u + 2 * f w
  homog : ∀ (r : ℝ) z, f (r • z) = r ^ 2 * f z

lemma IsQuad.linMul (l m : E →L[ℝ] ℝ) : IsQuad fun z => l z * m z where
  cont := by fun_prop
  para u w := by simp only [map_add, map_neg]; ring
  homog r z := by simp only [map_smul, smul_eq_mul]; ring

lemma IsQuad.add (hf : IsQuad f) (hg : IsQuad g) : IsQuad fun z => f z + g z where
  cont := hf.cont.add hg.cont
  para u w := by linear_combination hf.para u w + hg.para u w
  homog r z := by rw [hf.homog, hg.homog]; ring

lemma IsQuad.const_mul (hf : IsQuad f) (a : ℝ) : IsQuad fun z => a * f z where
  cont := continuous_const.mul hf.cont
  para u w := by linear_combination a * hf.para u w
  homog r z := by rw [hf.homog]; ring

lemma IsQuad.sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} (hF : ∀ i, IsQuad (F i)) :
    IsQuad fun z => ∑ i ∈ s, F i z where
  cont := continuous_finsetSum s fun i _ => (hF i).cont
  para u w := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hF i).para u w
  homog r z := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hF i).homog r z

lemma IsQuad.map_zero (hf : IsQuad f) : f 0 = 0 := by
  simpa using hf.homog 0 0

lemma IsQuad.map_neg (hf : IsQuad f) (z : E) : f (-z) = f z := by
  simpa using hf.homog (-1) z

lemma IsQuad.normalize (hf : IsQuad f) {z : E} (hz : z ≠ 0) :
    f z = ‖z‖ ^ 2 * f (‖z‖⁻¹ • z) := by
  rw [← hf.homog, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]

lemma IsQuad.upper [FiniteDimensional ℝ E] (hf : IsQuad f) :
    ∃ C, 0 ≤ C ∧ ∀ z, |f z| ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.cont.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz, hf.map_zero]
  · have h := hC (‖z‖⁻¹ • z) (by simp [norm_smul, hz])
    rw [hf.normalize hz, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right h (by positivity)

lemma IsQuad.lower [FiniteDimensional ℝ E] (hf : IsQuad f) (hpos : ∀ z, z ≠ 0 → 0 < f z) :
    ∃ c, 0 < c ∧ ∀ z, c * ‖z‖ ^ 2 ≤ f z := by
  have hmem : ∀ z : E, z ≠ 0 → ‖z‖⁻¹ • z ∈ Metric.sphere (0 : E) 1 := fun z hz => by
    simp [norm_smul, hz]
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z => ?_⟩
    have hz : z = 0 := by
      by_contra hz
      have := hmem z hz
      simp [he] at this
    simp [hz, hf.map_zero]
  · obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hf.cont.continuousOn
    refine ⟨f x, hpos x (by rintro rfl; simp at hx), fun z => ?_⟩
    by_cases hz : z = 0
    · simp [hz, hf.map_zero]
    · have h : f x ≤ f (‖z‖⁻¹ • z) := hmin (hmem z hz)
      rw [hf.normalize hz, mul_comm]
      exact mul_le_mul_of_nonneg_left h (by positivity)

end Quadratic

lemma poly_exp_bound (m : ℕ) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-(s * r ^ 2)) ≤ m.factorial * Real.exp (1 + 1 / (4 * s)) := by
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 := Real.pow_div_factorial_le_exp (1 + r) (by positivity) m
  rw [div_le_iff₀ hfac] at h1
  have h2 : 1 + r + -(s * r ^ 2) ≤ 1 + 1 / (4 * s) := by
    have : 1 / (4 * s) - (r - s * r ^ 2) = (2 * s * r - 1) ^ 2 / (4 * s) := by
      field_simp
      ring
    have h3 : 0 ≤ (2 * s * r - 1) ^ 2 / (4 * s) := by positivity
    linarith
  calc (1 + r) ^ m * Real.exp (-(s * r ^ 2))
      ≤ Real.exp (1 + r) * m.factorial * Real.exp (-(s * r ^ 2)) := by gcongr
    _ = m.factorial * Real.exp (1 + r + -(s * r ^ 2)) := by rw [Real.exp_add (1 + r)]; ring
    _ ≤ m.factorial * Real.exp (1 + 1 / (4 * s)) := by gcongr

section Gibbs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {U f : E → ℝ} {β : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
lemma density_measurable (hU : Continuous U) (β : ℝ) :
    Measurable fun z => ENNReal.ofReal (Real.exp (-β * U z)) :=
  (Real.continuous_exp.comp (continuous_const.mul hU)).measurable.ennreal_ofReal

/-- Functions of at most quadratic growth are integrable against `e^{-βU}`. -/
lemma integrable_gibbs (hU : IsQuad U) (hpos : ∀ z, z ≠ 0 → 0 < U z) (hβ : 0 < β)
    (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ z, |f z| ≤ C * (1 + ‖z‖) ^ 2) :
    Integrable f (gibbsMeasure β U) := by
  obtain ⟨b, hb, hbU⟩ := hU.lower hpos
  have hs : 0 < β * b := mul_pos hβ hb
  unfold gibbsMeasure
  rw [integrable_withDensity_iff (density_measurable hU.cont β)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  set n := Module.finrank ℝ E with hn
  have hint := (integrable_one_add_norm (E := E) (μ := volume) (r := ((n + 1 : ℕ) : ℝ))
    (by push_cast; linarith)).const_mul
      (C * ((n + 3).factorial * Real.exp (1 + 1 / (4 * (β * b)))))
  refine hint.mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (hf.measurable.mul (density_measurable hU.cont β).ennreal_toReal).aestronglyMeasurable
  · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hr := norm_nonneg z
    have h1 : Real.exp (-β * U z) ≤ Real.exp (-(β * b * ‖z‖ ^ 2)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left (hbU z) hβ.le]
    have h2 := poly_exp_bound (n + 3) hs hr
    have h3 : (1 + ‖z‖) ^ (-((n + 1 : ℕ) : ℝ)) = ((1 + ‖z‖) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [h3]
    calc |f z| * Real.exp (-β * U z)
        ≤ C * (1 + ‖z‖) ^ 2 * Real.exp (-(β * b * ‖z‖ ^ 2)) := by
          gcongr
          exact hfC z
      _ = C * ((1 + ‖z‖) ^ (n + 3) * Real.exp (-(β * b * ‖z‖ ^ 2))) *
            ((1 + ‖z‖) ^ (n + 1))⁻¹ := by
          have : (1 + ‖z‖) ^ (n + 1) ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ _ := by gcongr

lemma gibbs_isFinite (hU : IsQuad U) (hpos : ∀ z, z ≠ 0 → 0 < U z) (hβ : 0 < β) :
    IsFiniteMeasure (gibbsMeasure β U) := by
  have h : Integrable (fun _ : E => (1 : ℝ)) (gibbsMeasure β U) :=
    integrable_gibbs hU hpos hβ continuous_const zero_le_one fun z => by
      have := norm_nonneg z
      rw [abs_one, one_mul]
      nlinarith
  exact (integrable_const_iff.1 h).resolve_left one_ne_zero

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma gibbs_neZero (hU : Continuous U) : NeZero (gibbsMeasure β U) := by
  refine ⟨fun h => ?_⟩
  have hac : (volume : Measure E) ≪ gibbsMeasure β U :=
    withDensity_absolutelyContinuous' (density_measurable hU β).aemeasurable
      (ae_of_all _ fun z => by simp [Real.exp_pos])
  rw [h, Measure.absolutelyContinuous_zero_iff] at hac
  exact NeZero.ne _ hac

/-- A linear map that preserves a positive definite `U` preserves the measure `e^{-βU} dz`. -/
lemma gibbs_preserving (hU : IsQuad U) (hpos : ∀ z, z ≠ 0 → 0 < U z) (hβ : 0 < β)
    (L : E →L[ℝ] E) (hL : ∀ z, U (L z) = U z) :
    MeasurePreserving L (gibbsMeasure β U) (gibbsMeasure β U) := by
  have := gibbs_isFinite hU hpos hβ
  have := gibbs_neZero (β := β) hU.cont
  have hLm : Measurable L := L.continuous.measurable
  have hw := density_measurable hU.cont β
  have hdet : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 := by
    intro h0
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hz' : L z = 0 := hz
    have := hpos z hz0
    rw [← hL z, hz', hU.map_zero] at this
    exact lt_irrefl _ this
  set c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (L : E →ₗ[ℝ] E))⁻¹|
  have hvol : (volume : Measure E).map L = c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hmap : (gibbsMeasure β U).map L = c • gibbsMeasure β U := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    rw [lintegral_map hφ hLm, lintegral_smul_measure]
    unfold gibbsMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hw hφ,
      lintegral_withDensity_eq_lintegral_mul _ hw (g := fun z => φ (L z)) (hφ.comp hLm),
      ← lintegral_smul_measure, ← hvol, lintegral_map (hw.mul hφ) hLm]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, hL]
  have huniv := congrArg (fun μ : Measure E => μ Set.univ) hmap
  simp only [Measure.map_apply hLm MeasurableSet.univ, Set.preimage_univ, Measure.smul_apply,
    smul_eq_mul] at huniv
  have hc : c = 1 := by
    refine (ENNReal.mul_left_inj (c := gibbsMeasure β U Set.univ) ?_ (measure_ne_top _ _)).1 ?_
    · exact NeZero.ne _
    · rw [one_mul, ← huniv]
  exact ⟨hLm, by rw [hmap, hc, one_smul]⟩

/-- The normalized Gibbs measure. -/
noncomputable def law (β : ℝ) (U : E → ℝ) : Measure E :=
  (gibbsMeasure β U Set.univ)⁻¹ • gibbsMeasure β U

lemma law_isProbability (hU : IsQuad U) (hpos : ∀ z, z ≠ 0 → 0 < U z) (hβ : 0 < β) :
    IsProbabilityMeasure (law β U) := by
  have := gibbs_isFinite hU hpos hβ
  have := gibbs_neZero (β := β) hU.cont
  exact isProbabilityMeasureSMul

lemma law_integrable (hU : IsQuad U) (hpos : ∀ z, z ≠ 0 → 0 < U z) (hβ : 0 < β) (hf : IsQuad f)
    (w : E) : Integrable (fun z => f (z + w)) (law β U) := by
  have := gibbs_neZero (β := β) hU.cont
  obtain ⟨C, hC, hfC⟩ := hf.upper
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (NeZero.ne _))
  refine integrable_gibbs hU hpos hβ (hf.cont.comp (continuous_id.add continuous_const))
    (C := C * (1 + ‖w‖) ^ 2) (by positivity) fun z => (hfC _).trans ?_
  have h1 : ‖z + w‖ ≤ (1 + ‖w‖) * (1 + ‖z‖) := by
    nlinarith [norm_add_le z w, mul_nonneg (norm_nonneg z) (norm_nonneg w)]
  calc C * ‖z + w‖ ^ 2 ≤ C * ((1 + ‖w‖) * (1 + ‖z‖)) ^ 2 := by gcongr
    _ = _ := by ring

/-- Average over a measure-preserving map. -/
lemma avg_comp {X : Type*} [MeasurableSpace X] {ρ : Measure X} {T : X → X}
    (hT : MeasurePreserving T ρ ρ) {g : X → ℝ} (hg : Integrable g ρ) :
    Integrable (fun z => g (T z)) ρ ∧ ∫ z, g (T z) ∂ρ = ∫ z, g z ∂ρ := by
  have hg' : Integrable g (ρ.map T) := by rwa [hT.map_eq]
  refine ⟨hg'.comp_measurable hT.measurable, ?_⟩
  have h := integral_map hT.measurable.aemeasurable hg'.aestronglyMeasurable
  rw [hT.map_eq] at h
  exact h.symm

/-- Average of a shifted quadratic function over a probability law that is symmetric about zero. -/
lemma avg_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {f : X → ℝ} (hf : IsQuad f)
    (hneg : MeasurePreserving (fun z : X => -z) ρ ρ) (hi0 : Integrable f ρ) (w : X)
    (hi : Integrable (fun z => f (z + w)) ρ) :
    ∫ z, f (z + w) ∂ρ = (∫ z, f z ∂ρ) + f w := by
  obtain ⟨hni, hn⟩ := avg_comp hneg hi
  have h1 : ∫ z, (f (z + w) + f (-z + w)) ∂ρ = ∫ z, (2 * f z + 2 * f w) ∂ρ :=
    integral_congr_ae (ae_of_all _ fun z => hf.para z w)
  rw [integral_add hi hni, integral_add (hi0.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h1
  linarith

/-- Thermal average of a quadratic function after a linear energy-preserving map and a shift. -/
lemma law_shift (hU : IsQuad U) (hpos : ∀ z, z ≠ 0 → 0 < U z) (hβ : 0 < β) (hf : IsQuad f)
    (L : E →L[ℝ] E) (hL : ∀ z, U (L z) = U z) (w : E) :
    Integrable (fun z => f (L z + w)) (law β U) ∧
      ∫ z, f (L z + w) ∂law β U = (∫ z, f z ∂law β U) + f w := by
  have := law_isProbability hU hpos hβ
  have hLp : MeasurePreserving L (law β U) (law β U) :=
    (gibbs_preserving hU hpos hβ L hL).smul_measure _
  have hneg : MeasurePreserving (fun z : E => -z) (law β U) (law β U) :=
    (gibbs_preserving hU hpos hβ (-ContinuousLinearMap.id ℝ E)
      fun z => by simpa using hU.map_neg z).smul_measure _
  have hi := law_integrable hU hpos hβ hf w
  have hi0 : Integrable f (law β U) := by simpa using law_integrable hU hpos hβ hf 0
  obtain ⟨h1, h2⟩ := avg_comp hLp hi
  exact ⟨h1, h2.trans (avg_add hf hneg hi0 w hi)⟩

end Gibbs

end OpticalCavityChemistryParadox.DonorThermal
