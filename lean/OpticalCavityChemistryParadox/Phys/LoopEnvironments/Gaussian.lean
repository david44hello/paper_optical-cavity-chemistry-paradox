-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.LoopEnvironments.GaussianTilt
public import OpticalCavityChemistryParadox.Phys.LoopEnvironments.Moments

import Mathlib

@[expose] public section

/-! # Finite sets of environment modes: the log-concave and the Gaussian estimate -/

set_option linter.unusedSectionVars false

namespace OpticalCavityChemistryParadox.LoopEnv

open scoped BigOperators ENNReal ComplexConjugate RealInnerProductSpace
open MeasureTheory Filter PFSystem ProbabilityTheory

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]
  {X : S.MatterLoops β hbar} {C : Finset (Fin S.N)}

/-- A finite family of modes as one random vector. -/
noncomputable def modeVec (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (F : Finset {n : ℤ // n ≠ 0}) (w : X.Ω) : F × Fin S.M → ℂ :=
  fun nk => loopScaledMode X C nk.2 nk.1.1 w

lemma measurable_modeVec (h : ∀ k, Continuous (S.dipOn C k)) (F : Finset {n : ℤ // n ≠ 0}) :
    Measurable (modeVec X C F) :=
  Measurable.of_eval fun nk => measurable_scaledMode (h nk.2) _

/-- Sums over pairs as iterated sums over the finite set of indices. -/
lemma sum_modes (F : Finset {n : ℤ // n ≠ 0}) (φ : {n : ℤ // n ≠ 0} → Fin S.M → ℝ) :
    ∑ p : F × Fin S.M, φ p.1.1 p.2 = ∑ n ∈ F, ∑ k, φ n k := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort F fun n => ∑ k, φ n k

lemma quadF_eq (F : Finset {n : ℤ // n ≠ 0}) (w : X.Ω) :
    quadF X C F w = ∑ p, ‖modeVec X C F w p‖ ^ 2 :=
  (sum_modes F fun n k => ‖loopScaledMode X C k n w‖ ^ 2).symm

lemma crossF_eq (F : Finset {n : ℤ // n ≠ 0}) (w w' : X.Ω) :
    crossF X C F w w' = ∑ p, (star (modeVec X C F w p) * modeVec X Cᶜ F w' p).re :=
  (sum_modes F fun n k => (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re).symm

/-! ### Log-concave environments -/

/-- `|v|²` as a real quadratic form on the space of finite mode vectors. -/
noncomputable def normSqForm (ι : Type*) [Fintype ι] : QuadraticMap ℝ (ι → ℂ) ℝ :=
  ∑ p, ((QuadraticMap.sq (R := ℝ) (A := ℝ)).comp (Complex.reLm ∘ₗ LinearMap.proj p) +
    (QuadraticMap.sq (R := ℝ) (A := ℝ)).comp (Complex.imLm ∘ₗ LinearMap.proj p))

lemma normSqForm_apply {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    normSqForm ι v = ∑ p, ‖v p‖ ^ 2 := by
  rw [normSqForm, sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [QuadraticMap.sq_apply]

lemma norm_add_sq_complex (z v : ℂ) :
    ‖z + v‖ ^ 2 = ‖z‖ ^ 2 + ‖v‖ ^ 2 + 2 * (star z * v).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im]
  ring

/-- Anderson's inequality for a finite set of modes, in the form of a sub-Gaussian estimate. -/
lemma finite_of_anderson (h' : ∀ k, Continuous (S.dipOn Cᶜ k)) (F : Finset {n : ℤ // n ≠ 0})
    (hand : ∀ a : F × Fin S.M → ℂ,
      ∫ v, Real.exp (-normSqForm _ (a + v)) ∂(X.law.map (modeVec X Cᶜ F)) ≤
        ∫ v, Real.exp (-normSqForm _ v) ∂(X.law.map (modeVec X Cᶜ F))) (w : X.Ω) :
    ∫ w', Real.exp (-quadF X Cᶜ F w' - 2 * crossF X C F w w') ∂X.law ≤
      Real.exp (1 * quadF X C F w) * ∫ w', Real.exp (-quadF X Cᶜ F w') ∂X.law := by
  have hm := (measurable_modeVec (X := X) h' F).aemeasurable (μ := X.law)
  have h1 := hand (modeVec X C F w)
  have hc : ∀ a : F × Fin S.M → ℂ, Continuous fun v => Real.exp (-normSqForm _ (a + v)) := by
    intro a
    simp only [normSqForm_apply, Pi.add_apply]
    fun_prop
  have hc0 : Continuous fun v : F × Fin S.M → ℂ => Real.exp (-normSqForm _ v) := by
    simp only [normSqForm_apply]
    fun_prop
  rw [integral_map hm (hc _).aestronglyMeasurable, integral_map hm hc0.aestronglyMeasurable] at h1
  simp only [normSqForm_apply, ← quadF_eq] at h1
  have h2 : ∀ w', Real.exp (-quadF X Cᶜ F w' - 2 * crossF X C F w w') =
      Real.exp (1 * quadF X C F w) *
        Real.exp (-∑ p, ‖(modeVec X C F w + modeVec X Cᶜ F w') p‖ ^ 2) := by
    intro w'
    rw [← Real.exp_add, quadF_eq, quadF_eq, crossF_eq]
    simp only [Pi.add_apply, norm_add_sq_complex, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    ring
  simp_rw [h2]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-! ### Gaussian environments -/

/-- The Euclidean space of finite mode vectors. -/
abbrev ModeSpace (ι : Type*) : Type _ := PiLp 2 fun _ : ι => ℂ

lemma modeSpace_inner {ι : Type*} [Fintype ι] (x y : ModeSpace ι) :
    ⟪x, y⟫ = ∑ p, (star (x p) * y p).re := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.inner, mul_comm]
  rfl

/-- The Gaussian estimate for a finite symmetric set of modes. -/
lemma finite_of_gaussian (hS : S.IsPhysical) (hβ : 0 < β) (h' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hfl : ∀ k t, Integrable (fun w => S.dipOn Cᶜ k (X.path w t) ^ 2) X.law) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ n : ℤ, n ≠ 0 → ∀ x : Fin S.M → ℂ,
      2 * ∫ w, ‖modeComb X Cᶜ n x w‖ ^ 2 ∂X.law ≤ g * ∑ k, ‖x k‖ ^ 2)
    {F : Finset {n : ℤ // n ≠ 0}} (hF : ∀ n ∈ F, negIdx n ∈ F)
    (hG : IsGaussian (X.law.map (modeVec X Cᶜ F))) (w : X.Ω) :
    ∫ w', Real.exp (-quadF X Cᶜ F w' - 2 * crossF X C F w w') ∂X.law ≤
      Real.exp (g / (1 + g) * quadF X C F w) * ∫ w', Real.exp (-quadF X Cᶜ F w') ∂X.law := by
  let L : (F × Fin S.M → ℂ) ≃L[ℝ] ModeSpace (F × Fin S.M) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : F × Fin S.M => ℂ).symm
  have hLapp : ∀ v p, L v p = v p := fun _ _ => rfl
  have hm : Measurable (modeVec X Cᶜ F) := measurable_modeVec h' F
  have hLm : AEMeasurable (fun w' => L (modeVec X Cᶜ F w')) X.law :=
    (L.continuous.measurable.comp hm).aemeasurable
  have hρ : IsGaussian (X.law.map fun w' => L (modeVec X Cᶜ F w')) := by
    have : IsGaussian ((X.law.map (modeVec X Cᶜ F)).map L) := isGaussian_map_equiv L
    rwa [Measure.map_map L.continuous.measurable hm] at this
  have hnorm : ∀ v : F × Fin S.M → ℂ, ‖L v‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := fun v => by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have hint1 : ∀ (z : ℂ) (p : F × Fin S.M),
      Integrable (fun w' => star z * modeVec X Cᶜ F w' p) X.law := fun z p =>
    ((memLp_scaledMode hS hβ (h' p.2) (hfl p.2) p.1.1).integrable one_le_two).const_mul _
  have hmean : ∀ b : ModeSpace (F × Fin S.M),
      ∫ x, ⟪b, x⟫ ∂(X.law.map fun w' => L (modeVec X Cᶜ F w')) = 0 := by
    intro b
    rw [integral_map hLm (by fun_prop : Continuous fun x => ⟪b, x⟫).aestronglyMeasurable]
    simp_rw [modeSpace_inner, hLapp]
    have hre : ∀ p, Integrable (fun w' => (star (b p) * modeVec X Cᶜ F w' p).re) X.law :=
      fun p => (hint1 (b p) p).re
    rw [integral_finsetSum _ fun p _ => hre p]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h1 : ∫ w', (star (b p) * modeVec X Cᶜ F w' p).re ∂X.law =
        (∫ w', star (b p) * modeVec X Cᶜ F w' p ∂X.law).re := integral_re (hint1 (b p) p)
    have h2 : ∫ w', modeVec X Cᶜ F w' p ∂X.law = 0 :=
      integral_scaledMode (h' p.2) p.1.1.2
    rw [h1, integral_const_mul, h2, mul_zero, Complex.zero_re]
  have hvar : ∀ b : ModeSpace (F × Fin S.M),
      ∫ x, ⟪b, x⟫ ^ 2 ∂(X.law.map fun w' => L (modeVec X Cᶜ F w')) ≤ g / 2 * ‖b‖ ^ 2 := by
    intro b
    rw [integral_map hLm (by fun_prop : Continuous fun x => ⟪b, x⟫ ^ 2).aestronglyMeasurable]
    simp_rw [modeSpace_inner, hLapp]
    let a : {n : ℤ // n ≠ 0} → Fin S.M → ℂ := fun n k => if hn : n ∈ F then b (⟨n, hn⟩, k) else 0
    have ha : ∀ p : F × Fin S.M, a p.1.1 p.2 = b p := fun p => by simp [a]
    have h1 : ∀ w', ∑ p, (star (b p) * modeVec X Cᶜ F w' p).re =
        ∑ n ∈ F, ∑ k, (star (a n k) * loopScaledMode X Cᶜ k n w').re := by
      intro w'
      rw [← sum_modes F fun n k => (star (a n k) * loopScaledMode X Cᶜ k n w').re]
      exact Finset.sum_congr rfl fun p _ => by rw [ha]; rfl
    have h2 : ‖b‖ ^ 2 = ∑ n ∈ F, ∑ k, ‖a n k‖ ^ 2 := by
      rw [← sum_modes F fun n k => ‖a n k‖ ^ 2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun p _ => by rw [ha]
    simp_rw [h1]
    rw [h2]
    exact variance_functional_le hS hβ h' hfl hg0 hg hF a
  have key := gaussian_tilt _ hmean hg0 hvar (L (modeVec X C F w))
  rw [integral_map hLm (by fun_prop : Continuous fun x : ModeSpace (F × Fin S.M) =>
      Real.exp (-‖x‖ ^ 2 - 2 * ⟪L (modeVec X C F w), x⟫)).aestronglyMeasurable,
    integral_map hLm (by fun_prop : Continuous fun x : ModeSpace (F × Fin S.M) =>
      Real.exp (-‖x‖ ^ 2)).aestronglyMeasurable] at key
  simp only [hnorm, modeSpace_inner, hLapp, ← quadF_eq, ← crossF_eq] at key
  exact key

/-- Every finite set of modes lies in a symmetric one. -/
lemma exists_symm_superset (F₀ : Finset {n : ℤ // n ≠ 0}) :
    ∃ F ≥ F₀, ∀ n ∈ F, negIdx n ∈ F := by
  classical
  refine ⟨F₀ ∪ F₀.image negIdx, Finset.subset_union_left, fun n hn => ?_⟩
  rcases Finset.mem_union.1 hn with hn | hn
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [negIdx_negIdx]
    exact Finset.mem_union_left _ hm

end OpticalCavityChemistryParadox.LoopEnv
