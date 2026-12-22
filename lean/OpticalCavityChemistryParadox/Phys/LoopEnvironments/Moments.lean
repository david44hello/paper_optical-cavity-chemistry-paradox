-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.LoopEnvironments.Fourier
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib

@[expose] public section

/-! # Second moments of the Matsubara modes

With finite equal-time dipole fluctuations the modes are square integrable, their covariance matrices
are positive semidefinite with a common bound, and rotation invariance turns a bound on every `G_n` into
a bound on the variance of every real linear functional of finitely many modes. -/

set_option linter.unusedSectionVars false

namespace OpticalCavityChemistryParadox.LoopEnv

open scoped BigOperators ENNReal ComplexConjugate Matrix ComplexOrder
open MeasureTheory Filter PFSystem

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]
  {X : S.MatterLoops β hbar} {C : Finset (Fin S.N)}

/-! ### Equal-time fluctuations -/

variable (X C) in
/-- Equal-time mean square of the dipole. -/
noncomputable def dipVar (k : Fin S.M) : ℝ := ∫ w, dipLoop X C k w 0 ^ 2 ∂X.law

lemma dipVar_nonneg (k : Fin S.M) : 0 ≤ dipVar X C k := integral_nonneg fun _ => sq_nonneg _

lemma measurable_dipLoop {k : Fin S.M} (h : Continuous (S.dipOn C k)) (t : AddCircle (β * hbar)) :
    Measurable fun w : X.Ω => dipLoop X C k w t := h.measurable.comp (X.measurable_path t)

lemma integral_dipLoop_sq {k : Fin S.M} (h : Continuous (S.dipOn C k)) (t : AddCircle (β * hbar)) :
    ∫ w, dipLoop X C k w t ^ 2 ∂X.law = dipVar X C k := by
  have h1 := integral_rot (X := X) ((measurable_dipLoop h 0).pow_const 2).stronglyMeasurable t
  rw [dipVar, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [dipLoop, X.path_rot, zero_add]

lemma integrable_dipLoop_sq_prod {k : Fin S.M} (h : Continuous (S.dipOn C k))
    (hfl : ∀ t, Integrable (fun w => S.dipOn C k (X.path w t) ^ 2) X.law) :
    Integrable (fun z : X.Ω × AddCircle (β * hbar) => dipLoop X C k z.1 z.2 ^ 2)
      (X.law.prod AddCircle.haarAddCircle) := by
  have hm : StronglyMeasurable fun z : X.Ω × AddCircle (β * hbar) => dipLoop X C k z.1 z.2 ^ 2 :=
    (measurable_path_comp (X := X) h).pow 2
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ hfl, ?_⟩
  have : (fun t : AddCircle (β * hbar) => ∫ w, ‖dipLoop X C k w t ^ 2‖ ∂X.law) =
      fun _ => dipVar X C k := by
    funext t
    rw [← integral_dipLoop_sq h t]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  rw [this]
  exact integrable_const _

lemma integrable_meanSq {k : Fin S.M} (h : Continuous (S.dipOn C k))
    (hfl : ∀ t, Integrable (fun w => S.dipOn C k (X.path w t) ^ 2) X.law) :
    Integrable (meanSq X C k) X.law := (integrable_dipLoop_sq_prod h hfl).integral_prod_left

lemma integral_meanSq {k : Fin S.M} (h : Continuous (S.dipOn C k))
    (hfl : ∀ t, Integrable (fun w => S.dipOn C k (X.path w t) ^ 2) X.law) :
    ∫ w, meanSq X C k w ∂X.law = dipVar X C k := by
  unfold meanSq
  rw [integral_integral_swap (integrable_dipLoop_sq_prod h hfl)]
  simp_rw [integral_dipLoop_sq h]
  simp

lemma integrable_scaledMode_sq (hS : S.IsPhysical) (hβ : 0 < β) {k : Fin S.M}
    (h : Continuous (S.dipOn C k))
    (hfl : ∀ t, Integrable (fun w => S.dipOn C k (X.path w t) ^ 2) X.law) (n : ℤ) :
    Integrable (fun w => ‖loopScaledMode X C k n w‖ ^ 2) X.law := by
  refine ((integrable_meanSq h hfl).const_mul (β / 2 * S.lam k ^ 2)).mono'
    ((measurable_scaledMode h n).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_scaledMode_sq_le_meanSq hS hβ h n w

lemma memLp_scaledMode (hS : S.IsPhysical) (hβ : 0 < β) {k : Fin S.M}
    (h : Continuous (S.dipOn C k))
    (hfl : ∀ t, Integrable (fun w => S.dipOn C k (X.path w t) ^ 2) X.law) (n : ℤ) :
    MemLp (fun w => loopScaledMode X C k n w) 2 X.law :=
  (memLp_two_iff_integrable_sq_norm (measurable_scaledMode h n).aestronglyMeasurable).2
    (integrable_scaledMode_sq hS hβ h hfl n)

lemma integral_scaledMode_sq_le (hS : S.IsPhysical) (hβ : 0 < β) {k : Fin S.M}
    (h : Continuous (S.dipOn C k))
    (hfl : ∀ t, Integrable (fun w => S.dipOn C k (X.path w t) ^ 2) X.law) (n : ℤ) :
    ∫ w, ‖loopScaledMode X C k n w‖ ^ 2 ∂X.law ≤ β / 2 * S.lam k ^ 2 * dipVar X C k := by
  rw [← integral_meanSq h hfl, ← integral_const_mul]
  exact integral_mono (integrable_scaledMode_sq hS hβ h hfl n)
    ((integrable_meanSq h hfl).const_mul _) fun w => norm_scaledMode_sq_le_meanSq hS hβ h n w

/-! ### Linear combinations over the cavity modes -/

variable (X C) in
/-- `x† B^{(n)} = ∑_k x_k* B_k^{(n)}`. -/
noncomputable def modeComb (n : ℤ) (x : Fin S.M → ℂ) (w : X.Ω) : ℂ :=
  ∑ k, star (x k) * loopScaledMode X C k n w

variable (X C) in
/-- Covariance matrix `2 E[B^{(n)} B^{(n)†}]`. -/
noncomputable def modeCov (n : ℤ) : Matrix (Fin S.M) (Fin S.M) ℂ :=
  Matrix.of fun k k' => 2 * ∫ w, loopScaledMode X C k n w * star (loopScaledMode X C k' n w) ∂X.law

section L2

variable (hS : S.IsPhysical) (hβ : 0 < β) (h : ∀ k, Continuous (S.dipOn C k))
  (hfl : ∀ k t, Integrable (fun w => S.dipOn C k (X.path w t) ^ 2) X.law)

include hS hβ h hfl

lemma memLp_modeComb (n : ℤ) (x : Fin S.M → ℂ) : MemLp (modeComb X C n x) 2 X.law :=
  memLp_finsetSum _ fun k _ => (memLp_scaledMode hS hβ (h k) (hfl k) n).const_mul _

lemma integrable_scaledMode_mul_star (k k' : Fin S.M) (n m : ℤ) :
    Integrable (fun w => loopScaledMode X C k n w * star (loopScaledMode X C k' m w)) X.law :=
  (memLp_scaledMode hS hβ (h k) (hfl k) n).integrable_mul
    (memLp_scaledMode hS hβ (h k') (hfl k') m).star

lemma integrable_modeComb_mul_star (n m : ℤ) (x y : Fin S.M → ℂ) :
    Integrable (fun w => modeComb X C n x w * star (modeComb X C m y w)) X.law :=
  (memLp_modeComb hS hβ h hfl n x).integrable_mul (memLp_modeComb hS hβ h hfl m y).star

lemma integrable_modeComb_sq (n : ℤ) (x : Fin S.M → ℂ) :
    Integrable (fun w => ‖modeComb X C n x w‖ ^ 2) X.law :=
  (memLp_two_iff_integrable_sq_norm (memLp_modeComb hS hβ h hfl n x).aestronglyMeasurable).1
    (memLp_modeComb hS hβ h hfl n x)

lemma integral_modeComb_mul_star (n m : ℤ) (x y : Fin S.M → ℂ) :
    ∫ w, modeComb X C n x w * star (modeComb X C m y w) ∂X.law =
      ∑ k, ∑ k', star (x k) * y k' *
        ∫ w, loopScaledMode X C k n w * star (loopScaledMode X C k' m w) ∂X.law := by
  have hexp : ∀ w, modeComb X C n x w * star (modeComb X C m y w) =
      ∑ k, ∑ k', star (x k) * y k' *
        (loopScaledMode X C k n w * star (loopScaledMode X C k' m w)) := by
    intro w
    unfold modeComb
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [star_mul', star_star]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
    (integrable_scaledMode_mul_star hS hβ h hfl k k' n m).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun k' _ =>
    (integrable_scaledMode_mul_star hS hβ h hfl k k' n m).const_mul _]
  exact Finset.sum_congr rfl fun k' _ => integral_const_mul _ _

lemma integral_modeComb_mul_star_of_ne {n m : ℤ} (hnm : n ≠ m) (x y : Fin S.M → ℂ) :
    ∫ w, modeComb X C n x w * star (modeComb X C m y w) ∂X.law = 0 := by
  rw [integral_modeComb_mul_star hS hβ h hfl]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => ?_
  rw [integral_scaledMode_mul_star (h k) (h k') hnm, mul_zero]

omit hS hβ h hfl in
lemma integral_mul_star_self (f : X.Ω → ℂ) :
    ∫ w, f w * star (f w) ∂X.law = ((∫ w, ‖f w‖ ^ 2 ∂X.law : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The quadratic form of the covariance matrix. -/
lemma quadForm_modeCov (n : ℤ) (x : Fin S.M → ℂ) :
    star x ⬝ᵥ (modeCov X C n).mulVec x = ((2 * ∫ w, ‖modeComb X C n x w‖ ^ 2 ∂X.law : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, ← integral_mul_star_self, integral_modeComb_mul_star hS hβ h hfl]
  simp only [dotProduct, Matrix.mulVec, modeCov, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  push_cast
  ring

omit hS hβ h hfl in
lemma isHermitian_modeCov (n : ℤ) : (modeCov X C n).IsHermitian := by
  ext k k'
  simp only [Matrix.conjTranspose_apply, modeCov, Matrix.of_apply, star_mul']
  rw [Complex.star_def, ← integral_conj]
  simp only [map_ofNat, map_mul, Complex.conj_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [mul_comm]

theorem posSemidef_modeCov (n : ℤ) : (modeCov X C n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_modeCov n) fun x => ?_
  rw [quadForm_modeCov hS hβ h hfl]
  exact Complex.zero_le_real.2 (mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _))

/-- `G_n ≤ g` in terms of the quadratic form. -/
theorem posSemidef_sub_iff (g : ℝ) (n : ℤ) :
    ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) - modeCov X C n).PosSemidef ↔
      ∀ x : Fin S.M → ℂ, 2 * ∫ w, ‖modeComb X C n x w‖ ^ 2 ∂X.law ≤ g * ∑ k, ‖x k‖ ^ 2 := by
  have hq : ∀ x : Fin S.M → ℂ,
      star x ⬝ᵥ ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) - modeCov X C n).mulVec x =
        ((g * ∑ k, ‖x k‖ ^ 2 - 2 * ∫ w, ‖modeComb X C n x w‖ ^ 2 ∂X.law : ℝ) : ℂ) := by
    intro x
    rw [Matrix.sub_mulVec, dotProduct_sub, quadForm_modeCov hS hβ h hfl, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, Complex.ofReal_sub, Complex.ofReal_mul g]
    congr 2
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · intro hP x
    have := hP.dotProduct_mulVec_nonneg x
    rw [hq] at this
    exact sub_nonneg.1 (Complex.zero_le_real.1 this)
  · intro hx
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · refine Matrix.IsHermitian.sub ?_ (isHermitian_modeCov n)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    · rw [hq]
      exact Complex.zero_le_real.2 (sub_nonneg.2 (hx x))

/-- Trace bound, uniform in the Matsubara index. -/
theorem modeComb_sq_le (n : ℤ) (x : Fin S.M → ℂ) :
    2 * ∫ w, ‖modeComb X C n x w‖ ^ 2 ∂X.law ≤
      (∑ k, β * S.lam k ^ 2 * dipVar X C k) * ∑ k, ‖x k‖ ^ 2 := by
  have hpt : ∀ w, ‖modeComb X C n x w‖ ^ 2 ≤
      (∑ k, ‖x k‖ ^ 2) * ∑ k, ‖loopScaledMode X C k n w‖ ^ 2 := by
    intro w
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖)
      fun k => ‖loopScaledMode X C k n w‖)
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
    exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin S.M)),
      Integrable (fun w => ‖loopScaledMode X C k n w‖ ^ 2) X.law :=
    fun k _ => integrable_scaledMode_sq hS hβ (h k) (hfl k) n
  have h1 : ∫ w, ‖modeComb X C n x w‖ ^ 2 ∂X.law ≤
      (∑ k, ‖x k‖ ^ 2) * ∑ k, β / 2 * S.lam k ^ 2 * dipVar X C k := by
    calc ∫ w, ‖modeComb X C n x w‖ ^ 2 ∂X.law
        ≤ ∫ w, (∑ k, ‖x k‖ ^ 2) * ∑ k, ‖loopScaledMode X C k n w‖ ^ 2 ∂X.law :=
          integral_mono (integrable_modeComb_sq hS hβ h hfl n x)
            ((integrable_finsetSum _ hint).const_mul _) hpt
      _ = (∑ k, ‖x k‖ ^ 2) * ∑ k, ∫ w, ‖loopScaledMode X C k n w‖ ^ 2 ∂X.law := by
          rw [integral_const_mul, integral_finsetSum _ hint]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          integral_scaledMode_sq_le hS hβ (h k) (hfl k) n)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : ∑ k, β * S.lam k ^ 2 * dipVar X C k =
      2 * ∑ k, β / 2 * S.lam k ^ 2 * dipVar X C k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2]
  linarith

/-! ### Variance of real linear functionals -/

omit hS hβ h hfl in
/-- `B_k^{(-n)} = B_k^{(n)*}` for a real dipole. -/
lemma scaledMode_neg (k : Fin S.M) (n : ℤ) (w : X.Ω) :
    loopScaledMode X C k (-n) w = star (loopScaledMode X C k n w) := by
  have hw : S.loopWeight β hbar k (-n) = S.loopWeight β hbar k n := by
    have : matsubaraFreq β hbar (-n) = -matsubaraFreq β hbar n := by
      unfold matsubaraFreq
      push_cast
      ring
    simp only [loopWeight, matsubaraWeight, this, abs_neg, neg_sq]
  have hc : ∀ f : AddCircle (β * hbar) → ℝ,
      matsubaraCoeff f (-n) = star (matsubaraCoeff f n) := by
    intro f
    unfold matsubaraCoeff
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [fourier_neg, map_mul, Complex.conj_ofReal]
  unfold loopScaledMode
  rw [hw, hc, star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- Pythagoras: different Matsubara indices are orthogonal. -/
lemma integral_sum_modeComb_sq (F : Finset {n : ℤ // n ≠ 0}) (x : {n : ℤ // n ≠ 0} → Fin S.M → ℂ) :
    ∫ w, ‖∑ n ∈ F, modeComb X C n (x n) w‖ ^ 2 ∂X.law =
      ∑ n ∈ F, ∫ w, ‖modeComb X C n (x n) w‖ ^ 2 ∂X.law := by
  have hexp : ∀ w, (∑ n ∈ F, modeComb X C n (x n) w) * star (∑ n ∈ F, modeComb X C n (x n) w) =
      ∑ n ∈ F, ∑ m ∈ F, modeComb X C n (x n) w * star (modeComb X C m (x m) w) := by
    intro w
    rw [star_sum, Finset.sum_mul_sum]
  have hC : ((∫ w, ‖∑ n ∈ F, modeComb X C n (x n) w‖ ^ 2 ∂X.law : ℝ) : ℂ) =
      ((∑ n ∈ F, ∫ w, ‖modeComb X C n (x n) w‖ ^ 2 ∂X.law : ℝ) : ℂ) := by
    rw [← integral_mul_star_self]
    simp_rw [hexp]
    have hi : ∀ n m : {n : ℤ // n ≠ 0},
        Integrable (fun w => modeComb X C n (x n) w * star (modeComb X C m (x m) w)) X.law :=
      fun n m => integrable_modeComb_mul_star hS hβ h hfl n.1 m.1 (x n) (x m)
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hi n m,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_finsetSum _ fun m _ => hi n m, Finset.sum_eq_single_of_mem n hn,
      integral_mul_star_self]
    intro m _ hmn
    exact integral_modeComb_mul_star_of_ne hS hβ h hfl (fun e => hmn (Subtype.ext e.symm)) _ _
  exact_mod_cast hC

omit hS hβ h hfl in
/-- The reflection `n ↦ -n` of the nonzero integers. -/
def negIdx : {n : ℤ // n ≠ 0} ≃ {n : ℤ // n ≠ 0} where
  toFun n := ⟨-n.1, neg_ne_zero.2 n.2⟩
  invFun n := ⟨-n.1, neg_ne_zero.2 n.2⟩
  left_inv n := Subtype.ext (neg_neg n.1)
  right_inv n := Subtype.ext (neg_neg n.1)

omit hS hβ h hfl in
lemma negIdx_negIdx (n : {n : ℤ // n ≠ 0}) : negIdx (negIdx n) = n := Subtype.ext (neg_neg n.1)

omit hS hβ h hfl in
lemma sum_negIdx {A : Type*} [AddCommMonoid A] {F : Finset {n : ℤ // n ≠ 0}}
    (hF : ∀ n ∈ F, negIdx n ∈ F) (f : {n : ℤ // n ≠ 0} → A) :
    ∑ n ∈ F, f (negIdx n) = ∑ n ∈ F, f n :=
  Finset.sum_equiv negIdx (fun n => ⟨hF n, fun hn => by simpa [negIdx_negIdx] using hF _ hn⟩)
    fun _ _ => rfl

omit hS hβ h hfl in
/-- Symmetrized coefficients. -/
noncomputable def symmCoeff (a : {n : ℤ // n ≠ 0} → Fin S.M → ℂ) (n : {n : ℤ // n ≠ 0})
    (k : Fin S.M) : ℂ := (a n k + star (a (negIdx n) k)) / 2

omit hS hβ h hfl in
/-- A real linear functional of a symmetric set of modes is the real part of its symmetrization. -/
lemma re_functional_eq {F : Finset {n : ℤ // n ≠ 0}} (hF : ∀ n ∈ F, negIdx n ∈ F)
    (a : {n : ℤ // n ≠ 0} → Fin S.M → ℂ) (w : X.Ω) :
    ∑ n ∈ F, ∑ k, (star (a n k) * loopScaledMode X C k n w).re =
      (∑ n ∈ F, modeComb X C n (symmCoeff a n) w).re := by
  have h1 : ∑ n ∈ F, ∑ k, (a (negIdx n) k * loopScaledMode X C k n w).re =
      ∑ n ∈ F, ∑ k, (star (a n k) * loopScaledMode X C k n w).re := by
    rw [← sum_negIdx hF fun n => ∑ k, (star (a n k) * loopScaledMode X C k n w).re]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
    have : loopScaledMode X C k (negIdx n) w = star (loopScaledMode X C k n w) :=
      scaledMode_neg k n w
    rw [this, ← star_mul', Complex.star_def, Complex.conj_re]
  have h2 : (∑ n ∈ F, modeComb X C n (symmCoeff a n) w).re =
      (∑ n ∈ F, ∑ k, (star (a n k) * loopScaledMode X C k n w).re +
        ∑ n ∈ F, ∑ k, (a (negIdx n) k * loopScaledMode X C k n w).re) / 2 := by
    simp only [modeComb, Complex.re_sum]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : star (symmCoeff a n k) * loopScaledMode X C k n w =
        (star (a n k) * loopScaledMode X C k n w + a (negIdx n) k * loopScaledMode X C k n w) /
          (2 : ℝ) := by
      unfold symmCoeff
      rw [star_div₀, star_add, star_star]
      simp only [Complex.star_def, map_ofNat]
      push_cast
      ring
    rw [this, Complex.div_ofReal_re, Complex.add_re]
  rw [h2, h1]
  ring

/-- **Variance bound.** If `G_n ≤ g` for all `n ≠ 0`, every real linear functional of finitely many
modes has second moment at most `g/2` times the squared length of its coefficient vector. -/
theorem variance_functional_le {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ n : ℤ, n ≠ 0 → ∀ x : Fin S.M → ℂ,
      2 * ∫ w, ‖modeComb X C n x w‖ ^ 2 ∂X.law ≤ g * ∑ k, ‖x k‖ ^ 2)
    {F : Finset {n : ℤ // n ≠ 0}} (hF : ∀ n ∈ F, negIdx n ∈ F)
    (a : {n : ℤ // n ≠ 0} → Fin S.M → ℂ) :
    ∫ w, (∑ n ∈ F, ∑ k, (star (a n k) * loopScaledMode X C k n w).re) ^ 2 ∂X.law ≤
      g / 2 * ∑ n ∈ F, ∑ k, ‖a n k‖ ^ 2 := by
  have hL2 : MemLp (fun w => ∑ n ∈ F, modeComb X C n (symmCoeff a n) w) 2 X.law :=
    memLp_finsetSum _ fun n _ => memLp_modeComb hS hβ h hfl n _
  have hpt : ∀ w, (∑ n ∈ F, ∑ k, (star (a n k) * loopScaledMode X C k n w).re) ^ 2 ≤
      ‖∑ n ∈ F, modeComb X C n (symmCoeff a n) w‖ ^ 2 := by
    intro w
    rw [re_functional_eq hF, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hcoef : ∀ n k, ‖symmCoeff a n k‖ ^ 2 ≤ (‖a n k‖ ^ 2 + ‖a (negIdx n) k‖ ^ 2) / 2 := by
    intro n k
    have h1 : ‖symmCoeff a n k‖ ≤ (‖a n k‖ + ‖a (negIdx n) k‖) / 2 := by
      unfold symmCoeff
      rw [norm_div, Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) zero_le_two
      rw [norm_star]
    nlinarith [norm_nonneg (symmCoeff a n k), sq_nonneg (‖a n k‖ - ‖a (negIdx n) k‖),
      norm_nonneg (a n k), norm_nonneg (a (negIdx n) k)]
  calc ∫ w, (∑ n ∈ F, ∑ k, (star (a n k) * loopScaledMode X C k n w).re) ^ 2 ∂X.law
      ≤ ∫ w, ‖∑ n ∈ F, modeComb X C n (symmCoeff a n) w‖ ^ 2 ∂X.law :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2) (ae_of_all _ hpt)
    _ = ∑ n ∈ F, ∫ w, ‖modeComb X C n (symmCoeff a n) w‖ ^ 2 ∂X.law :=
        integral_sum_modeComb_sq hS hβ h hfl F _
    _ ≤ ∑ n ∈ F, g / 2 * ∑ k, ‖symmCoeff a n k‖ ^ 2 :=
        Finset.sum_le_sum fun n _ => by linarith [hg n n.2 (symmCoeff a n)]
    _ ≤ ∑ n ∈ F, g / 2 * ∑ k, (‖a n k‖ ^ 2 + ‖a (negIdx n) k‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => hcoef n k) (by linarith)
    _ = g / 2 * ∑ n ∈ F, ∑ k, ‖a n k‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        have : ∑ n ∈ F, ∑ k, ‖a (negIdx n) k‖ ^ 2 = ∑ n ∈ F, ∑ k, ‖a n k‖ ^ 2 :=
          sum_negIdx hF fun n => ∑ k, ‖a n k‖ ^ 2
        simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
        rw [this]
        ring

end L2

end OpticalCavityChemistryParadox.LoopEnv
