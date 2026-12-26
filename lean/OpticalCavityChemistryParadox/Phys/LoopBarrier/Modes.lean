-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.LoopEquilibrium

import Mathlib

@[expose] public section

/-! # Matsubara modes of the reacting unit and of the environment

Measurability, square summability, rotation covariance and independence of the scaled Matsubara
modes `A_k^{(n)}` and `B_k^{(n)}` of continuous matter loops, and the completed square
`𝒜 + ℬ + 2 Re ∑ A* B = ∑ |A + B|² = ΔS_eff / ħ`. -/

namespace OpticalCavityChemistryParadox.LoopModes

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter PFSystem

/-! ### Complex numbers -/

lemma norm_add_sq_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma abs_re_star_mul_le (a b : ℂ) : |(star a * b).re| ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h1 : |(star a * b).re| ≤ ‖a‖ * ‖b‖ := by
    simpa using Complex.abs_re_le_norm (star a * b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- A doubly indexed family is measurable if every entry is. -/
lemma measurable_family {Ω' κ ι : Type*} [mΩ' : MeasurableSpace Ω'] (f : Ω' → κ → ι → ℂ)
    (hf : ∀ k n, Measurable fun w => f w k n) : Measurable f :=
  Measurable.of_eval fun k => Measurable.of_eval fun n => hf k n

section Circle

variable {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- Circle averages of a family of continuous functions depend measurably on the parameter. -/
lemma stronglyMeasurable_circle_integral {Ω' E : Type*} [mΩ' : MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Ω' → AddCircle (β * hbar) → E)
    (hc : ∀ w, Continuous (g w)) (hm : ∀ t, StronglyMeasurable fun w => g w t) :
    StronglyMeasurable fun w => ∫ t, g w t ∂AddCircle.haarAddCircle := by
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun t w => g w t) hc hm
  exact (h.comp_measurable measurable_swap).integral_prod_right'

lemma measurable_matsubaraCoeff {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    (g : Ω' → AddCircle (β * hbar) → ℝ) (hc : ∀ w, Continuous (g w))
    (hm : ∀ t, Measurable fun w => g w t) (n : ℤ) :
    Measurable fun w => matsubaraCoeff (g w) n := by
  refine (stronglyMeasurable_circle_integral
    (fun w t => (fourier n t : ℂ) * (g w t : ℂ)) (fun w => ?_) fun t => ?_).measurable
  · exact (fourier n).continuous.mul (Complex.continuous_ofReal.comp (hc w))
  · exact ((Complex.measurable_ofReal.comp (hm t)).const_mul _).stronglyMeasurable

lemma integrable_circle {E : Type*} [NormedAddCommGroup E] {f : AddCircle (β * hbar) → E}
    (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma matsubaraCoeff_add {f g : AddCircle (β * hbar) → ℝ} (hf : Continuous f)
    (hg : Continuous g) (n : ℤ) :
    matsubaraCoeff (fun t => f t + g t) n = matsubaraCoeff f n + matsubaraCoeff g n := by
  unfold matsubaraCoeff
  rw [← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Complex.ofReal_add]
    ring
  · exact integrable_circle ((fourier n).continuous.mul (Complex.continuous_ofReal.comp hf))
  · exact integrable_circle ((fourier n).continuous.mul (Complex.continuous_ofReal.comp hg))

/-- Rotation of imaginary time multiplies a Matsubara coefficient by a phase. -/
lemma matsubaraCoeff_rot (f : AddCircle (β * hbar) → ℝ) (n : ℤ) (a : AddCircle (β * hbar)) :
    matsubaraCoeff (fun t => f (t + a)) n = (fourier n (-a) : ℂ) * matsubaraCoeff f n := by
  unfold matsubaraCoeff
  rw [← integral_const_mul,
    ← integral_add_right_eq_self
      (fun t => (fourier n (-a) : ℂ) * ((fourier n t : ℂ) * (f t : ℂ))) a]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h : (fourier n t : ℂ) = (fourier n (-a) : ℂ) * (fourier n (t + a) : ℂ) := by
    simp only [fourier_apply]
    rw [← Circle.coe_mul, ← AddCircle.toCircle_add, ← zsmul_add]
    congr 3
    abel
  change (fourier n t : ℂ) * _ = _
  rw [h]
  ring

end Circle

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-! ### Weights and summability -/

omit [Fact (0 < β * hbar)] in
lemma loopWeight_nonneg (hS : S.IsPhysical) (k : Fin S.M) (n : ℤ) :
    0 ≤ S.loopWeight β hbar k n := by
  have hg := hS.γhat_nonneg k _ (abs_nonneg (matsubaraFreq β hbar n))
  unfold loopWeight matsubaraWeight
  positivity

omit [Fact (0 < β * hbar)] in
lemma loopWeight_le_one (hS : S.IsPhysical) (k : Fin S.M) (n : ℤ) :
    S.loopWeight β hbar k n ≤ 1 := by
  have hg := hS.γhat_nonneg k _ (abs_nonneg (matsubaraFreq β hbar n))
  have hw := hS.ω_pos k
  unfold loopWeight matsubaraWeight
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (S.ω k)]

variable (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))

lemma norm_sq_scaledMode (hS : S.IsPhysical) (hβ : 0 < β) (k : Fin S.M) (n : ℤ) (w : X.Ω) :
    ‖loopScaledMode X C k n w‖ ^ 2 = β / 2 * S.lam k ^ 2 * S.loopWeight β hbar k n *
      ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2 := by
  have hw := loopWeight_nonneg (β := β) (hbar := hbar) hS k n
  unfold loopScaledMode
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

lemma summable_scaledMode (hS : S.IsPhysical) (hβ : 0 < β) (hdip : ∀ k, Continuous (S.dipOn C k))
    (k : Fin S.M) (w : X.Ω) :
    Summable fun n : {n : ℤ // n ≠ 0} => ‖loopScaledMode X C k n w‖ ^ 2 := by
  have h1 := (loop_parseval _ ((hdip k).comp (X.continuous_path w))).summable
  have h2 := (h1.comp_injective (Subtype.val_injective (p := fun n : ℤ => n ≠ 0))).mul_left
    (β / 2 * S.lam k ^ 2)
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) h2
  rw [norm_sq_scaledMode X C hS hβ]
  have hw := loopWeight_le_one (β := β) (hbar := hbar) hS k n
  simp only [Function.comp_apply]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_of_le_one_right (by positivity) hw

lemma loopQuadAction_nonneg (w : X.Ω) : 0 ≤ loopQuadAction X C w :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => sq_nonneg _

/-- A single mode is bounded by the full quadratic action. -/
lemma norm_sq_le_quadAction (hS : S.IsPhysical) (hβ : 0 < β)
    (hdip : ∀ k, Continuous (S.dipOn C k)) (k : Fin S.M) (n : {n : ℤ // n ≠ 0}) (w : X.Ω) :
    ‖loopScaledMode X C k n w‖ ^ 2 ≤ loopQuadAction X C w := by
  refine ((summable_scaledMode X C hS hβ hdip k w).le_tsum n fun _ _ => sq_nonneg _).trans ?_
  exact Finset.single_le_sum
    (f := fun k => ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2)
    (fun _ _ => tsum_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)

/-! ### The completed square -/

/-- `∑_k ∑_{n ≠ 0} |A_k^{(n)} + B_k^{(n)}|²` with `A` from the loop `w` and `B` from `w'`. -/
noncomputable def mixAction (w w' : X.Ω) : ℝ :=
  ∑ k, ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w + loopScaledMode X Cᶜ k n w'‖ ^ 2

lemma mixAction_nonneg (w w' : X.Ω) : 0 ≤ mixAction X C w w' :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => sq_nonneg _

lemma summable_cross (hS : S.IsPhysical) (hβ : 0 < β) (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (k : Fin S.M) (w w' : X.Ω) :
    Summable fun n : {n : ℤ // n ≠ 0} =>
      (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re := by
  refine Summable.of_norm_bounded (((summable_scaledMode X C hS hβ hdip k w).add
    (summable_scaledMode X Cᶜ hS hβ hdip' k w')).div_const 2) fun n => ?_
  exact abs_re_star_mul_le _ _

lemma mixAction_eq (hS : S.IsPhysical) (hβ : 0 < β) (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (w w' : X.Ω) :
    mixAction X C w w' =
      loopQuadAction X C w + loopQuadAction X Cᶜ w' + 2 * loopCrossTerm X C w w' := by
  unfold mixAction loopQuadAction loopCrossTerm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hA := summable_scaledMode X C hS hβ hdip k w
  have hB := summable_scaledMode X Cᶜ hS hβ hdip' k w'
  have hc := summable_cross X C hS hβ hdip hdip' k w w'
  rw [← tsum_mul_left, ← hA.tsum_add hB, ← (hA.add hB).tsum_add (hc.mul_left 2)]
  exact tsum_congr fun n => norm_add_sq_complex _ _

lemma dipOn_add_compl (k : Fin S.M) (x : S.Conf) :
    S.dipOn C k x + S.dipOn Cᶜ k x = S.dip k x :=
  Finset.sum_add_sum_compl C _

/-- On the diagonal the completed square is the effective action of Eq. (6). -/
lemma mixAction_diag (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (w : X.Ω) :
    mixAction X C w w = loopEffectiveAction X w / hbar := by
  have hmode : ∀ (k : Fin S.M) (n : ℤ),
      ‖loopScaledMode X C k n w + loopScaledMode X Cᶜ k n w‖ ^ 2 =
        β / 2 * S.lam k ^ 2 * (S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2) := by
    intro k n
    have hw := loopWeight_nonneg (β := β) (hbar := hbar) hS k n
    have hadd : X.dipMode k n w = matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n +
        matsubaraCoeff (fun t => S.dipOn Cᶜ k (X.path w t)) n := by
      have h := matsubaraCoeff_add (f := fun t => S.dipOn C k (X.path w t))
        (g := fun t => S.dipOn Cᶜ k (X.path w t)) ((hdip k).comp (X.continuous_path w))
        ((hdip' k).comp (X.continuous_path w)) n
      simp only [dipOn_add_compl] at h
      exact h
    unfold loopScaledMode
    rw [← mul_add, ← hadd, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
    ring
  unfold mixAction loopEffectiveAction
  rw [mul_div_right_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [hmode]
  rw [tsum_mul_left]
  field_simp

/-! ### Measurability -/

omit [Fact (0 < β * hbar)] in
/-- An observable of the coordinates in `C` is measurable with respect to the paths of `C`. -/
lemma measurable_comp_path (F : S.Conf → ℝ) (hF : Continuous F)
    (hd : DependsOn F (C : Set (Fin S.N))) (t : AddCircle (β * hbar)) :
    Measurable[MeasurableSpace.comap (X.pathOn C) inferInstance] fun w => F (X.path w t) := by
  let ext : ((i : {i : Fin S.N // i ∈ C}) → Fin (S.d i) → ℝ) → S.Conf :=
    fun y i => if h : i ∈ C then y ⟨i, h⟩ else 0
  have hext : Measurable ext := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ C
    · simp only [ext, h, dite_true]
      exact measurable_pi_apply (⟨i, h⟩ : {i : Fin S.N // i ∈ C})
    · simp only [ext, h, dite_false]
      exact measurable_const
  have h1 : (fun w => F (X.path w t)) =
      (fun p : (i : {i : Fin S.N // i ∈ C}) → AddCircle (β * hbar) → Fin (S.d i) → ℝ =>
        F (ext fun i => p i t)) ∘ X.pathOn C := by
    funext w
    refine hd fun i hi => ?_
    have hi' : i ∈ C := hi
    simp [ext, MatterLoops.pathOn, hi']
  rw [h1]
  refine Measurable.comp ?_ (comap_measurable _)
  have hy : Measurable fun (p : (i : {i : Fin S.N // i ∈ C}) → AddCircle (β * hbar) →
      Fin (S.d i) → ℝ) (i : {i : Fin S.N // i ∈ C}) => p i t :=
    Measurable.of_eval fun i => (measurable_pi_apply t).comp (measurable_pi_apply i)
  exact hF.measurable.comp (hext.comp hy)

lemma dependsOn_dipOn (k : Fin S.M) : DependsOn (S.dipOn C k) (C : Set (Fin S.N)) := by
  intro x y h
  unfold dipOn
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

lemma measurable_scaledMode_comap (hdip : ∀ k, Continuous (S.dipOn C k)) (k : Fin S.M) (n : ℤ) :
    Measurable[MeasurableSpace.comap (X.pathOn C) inferInstance] (loopScaledMode X C k n) := by
  refine Measurable.const_mul ?_ _
  exact measurable_matsubaraCoeff (mΩ' := MeasurableSpace.comap (X.pathOn C) inferInstance)
    (fun w t => S.dipOn C k (X.path w t)) (fun w => (hdip k).comp (X.continuous_path w))
    (fun t => measurable_comp_path X C _ (hdip k) (dependsOn_dipOn C k) t) n

lemma measurable_centroid_comap (Q : S.Conf → ℝ) (hQm : Continuous Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) :
    Measurable[MeasurableSpace.comap (X.pathOn C) inferInstance]
      fun w => ∫ t, Q (X.path w t) ∂AddCircle.haarAddCircle :=
  (stronglyMeasurable_circle_integral
    (mΩ' := MeasurableSpace.comap (X.pathOn C) inferInstance)
    (fun w t => Q (X.path w t)) (fun w => hQm.comp (X.continuous_path w))
    fun t => (measurable_comp_path X C Q hQm hQ t).stronglyMeasurable).measurable

lemma measurable_scaledMode (hdip : ∀ k, Continuous (S.dipOn C k)) (k : Fin S.M) (n : ℤ) :
    Measurable (loopScaledMode X C k n) := by
  refine Measurable.const_mul ?_ _
  exact measurable_matsubaraCoeff
    (fun w t => S.dipOn C k (X.path w t)) (fun w => (hdip k).comp (X.continuous_path w))
    (fun t => (hdip k).measurable.comp (X.measurable_path t)) n

lemma measurable_centroid (Q : S.Conf → ℝ) (hQm : Continuous Q) :
    Measurable fun w => ∫ t, Q (X.path w t) ∂AddCircle.haarAddCircle :=
  (stronglyMeasurable_circle_integral
    (fun w t => Q (X.path w t)) (fun w => hQm.comp (X.continuous_path w))
    fun t => (hQm.measurable.comp (X.measurable_path t)).stronglyMeasurable).measurable

lemma measurableSet_centroidEvent (Q : S.Conf → ℝ) (hQm : Continuous Q) {I : Set ℝ}
    (hI : MeasurableSet I) : MeasurableSet (loopCentroidEvent X Q I) :=
  measurable_centroid X Q hQm hI

/-- The sum of squares of a family of modes is a measurable function of the family. -/
lemma measurable_modeSum {M : ℕ} :
    Measurable fun y : Fin M → {n : ℤ // n ≠ 0} → ℂ => ∑ k, ∑' n, ‖y k n‖ ^ 2 := by
  refine Finset.measurable_sum _ fun k _ => Measurable.tsum fun n => ?_
  exact (((measurable_pi_apply n).comp (measurable_pi_apply k)).norm).pow_const 2

lemma measurable_modes (hdip : ∀ k, Continuous (S.dipOn C k)) :
    Measurable fun w => fun (k : Fin S.M) (n : {n : ℤ // n ≠ 0}) => loopScaledMode X C k n w :=
  Measurable.of_eval fun k => Measurable.of_eval fun n =>
    measurable_scaledMode X C hdip k n

lemma measurable_loopQuadAction (hdip : ∀ k, Continuous (S.dipOn C k)) :
    Measurable (loopQuadAction X C) :=
  measurable_modeSum.comp (measurable_modes X C hdip)

lemma measurable_mixAction (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) :
    Measurable fun z : X.Ω × X.Ω => mixAction X C z.1 z.2 :=
  measurable_modeSum.comp (((measurable_modes X C hdip).comp measurable_fst).add
    ((measurable_modes X Cᶜ hdip').comp measurable_snd))

/-! ### Independence -/

/-- With cavity-only coupling the modes of `C` together with the centroid of the reaction coordinate
are independent of the modes of the environment. -/
lemma indepFun_modes (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (hC : X.CavityOnlyCoupling C) (Q : S.Conf → ℝ)
    (hQm : Continuous Q) (hQ : DependsOn Q (C : Set (Fin S.N))) :
    IndepFun (fun w => ((fun (k : Fin S.M) (n : {n : ℤ // n ≠ 0}) => loopScaledMode X C k n w),
        ∫ t, Q (X.path w t) ∂AddCircle.haarAddCircle))
      (fun w => fun (k : Fin S.M) (n : {n : ℤ // n ≠ 0}) => loopScaledMode X Cᶜ k n w)
      X.law := by
  have h0 := (IndepFun_iff_Indep _ _ _).1 hC
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le h0 (Measurable.comap_le ?_) (Measurable.comap_le ?_)
  · refine Measurable.prodMk ?_ (measurable_centroid_comap X C Q hQm hQ)
    exact measurable_family (mΩ' := MeasurableSpace.comap (X.pathOn C) inferInstance) _
      fun k n => measurable_scaledMode_comap X C hdip k n
  · exact measurable_family (mΩ' := MeasurableSpace.comap (X.pathOn Cᶜ) inferInstance) _
      fun k n => measurable_scaledMode_comap X Cᶜ hdip' k n

/-- Factorization of the path average over an event of centroids. -/
lemma setIntegral_exp_mixAction (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (hC : X.CavityOnlyCoupling C) (Q : S.Conf → ℝ)
    (hQm : Continuous Q) (hQ : DependsOn Q (C : Set (Fin S.N))) (I : Set ℝ)
    (hI : MeasurableSet I) :
    ∫ w in loopCentroidEvent X Q I, Real.exp (-mixAction X C w w) ∂X.law =
      ∫ w in loopCentroidEvent X Q I, ∫ w', Real.exp (-mixAction X C w w') ∂X.law ∂X.law := by
  let modeA : X.Ω → (Fin S.M → {n : ℤ // n ≠ 0} → ℂ) × ℝ := fun w =>
    ((fun k n => loopScaledMode X C k n w), ∫ t, Q (X.path w t) ∂AddCircle.haarAddCircle)
  let modeB : X.Ω → Fin S.M → {n : ℤ // n ≠ 0} → ℂ := fun w k n => loopScaledMode X Cᶜ k n w
  let kernel : ((Fin S.M → {n : ℤ // n ≠ 0} → ℂ) × ℝ) × (Fin S.M → {n : ℤ // n ≠ 0} → ℂ) → ℝ :=
    fun z => Set.indicator I (fun _ => (1 : ℝ)) z.1.2 *
      Real.exp (-∑ k, ∑' n, ‖(z.1.1 + z.2) k n‖ ^ 2)
  have hA : Measurable modeA :=
    (measurable_modes X C hdip).prodMk (measurable_centroid X Q hQm)
  have hB : Measurable modeB := measurable_modes X Cᶜ hdip'
  have hkm : Measurable kernel := by
    refine Measurable.mul ?_ ?_
    · exact (measurable_const.indicator hI).comp (measurable_snd.comp measurable_fst)
    · exact Real.measurable_exp.comp (measurable_modeSum.comp
        ((measurable_fst.comp measurable_fst).add measurable_snd)).neg
  have hkb : ∀ z, ‖kernel z‖ ≤ 1 := by
    intro z
    have h0 : 0 ≤ ∑ k, ∑' n, ‖(z.1.1 + z.2) k n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => sq_nonneg _
    have h1 : Real.exp (-∑ k, ∑' n, ‖(z.1.1 + z.2) k n‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 h0)
    simp only [kernel]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : ‖Set.indicator I (fun _ => (1 : ℝ)) z.1.2‖ ≤ 1 := by
      by_cases h : z.1.2 ∈ I <;> simp [h]
    exact (mul_le_mul h2 h1 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have hE := measurableSet_centroidEvent X Q hQm hI
  have hval : ∀ w w', kernel (modeA w, modeB w') =
      Set.indicator (loopCentroidEvent X Q I)
        (fun w => Real.exp (-mixAction X C w w')) w := by
    intro w w'
    by_cases h : w ∈ loopCentroidEvent X Q I
    · have h' : ∫ t, Q (X.path w t) ∂AddCircle.haarAddCircle ∈ I := h
      rw [Set.indicator_of_mem h]
      simp only [kernel, modeA, modeB, Set.indicator_of_mem h', one_mul]
      rfl
    · have h' : ∫ t, Q (X.path w t) ∂AddCircle.haarAddCircle ∉ I := h
      rw [Set.indicator_of_notMem h]
      simp only [kernel, modeA, Set.indicator_of_notMem h', zero_mul]
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1
    (indepFun_modes X C hdip hdip' hC Q hQm hQ)
  have hpA : IsProbabilityMeasure (X.law.map modeA) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hpB : IsProbabilityMeasure (X.law.map modeB) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hint : Integrable kernel ((X.law.map modeA).prod (X.law.map modeB)) :=
    Integrable.of_bound hkm.aestronglyMeasurable 1 (Eventually.of_forall hkb)
  calc ∫ w in loopCentroidEvent X Q I, Real.exp (-mixAction X C w w) ∂X.law
      = ∫ w, kernel (modeA w, modeB w) ∂X.law := by
        rw [← integral_indicator hE]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hval]
        by_cases h : w ∈ loopCentroidEvent X Q I <;> simp [h]
    _ = ∫ z, kernel z ∂(X.law.map fun w => (modeA w, modeB w)) :=
        (integral_map (hA.prodMk hB).aemeasurable hkm.aestronglyMeasurable).symm
    _ = ∫ z, kernel z ∂((X.law.map modeA).prod (X.law.map modeB)) := by rw [hmap]
    _ = ∫ x, ∫ y, kernel (x, y) ∂(X.law.map modeB) ∂(X.law.map modeA) := integral_prod _ hint
    _ = ∫ w, ∫ y, kernel (modeA w, y) ∂(X.law.map modeB) ∂X.law :=
        integral_map hA.aemeasurable
          (hkm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    _ = ∫ w, ∫ w', kernel (modeA w, modeB w') ∂X.law ∂X.law := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        exact integral_map hB.aemeasurable
          (hkm.comp measurable_prodMk_left).aestronglyMeasurable
    _ = ∫ w in loopCentroidEvent X Q I, ∫ w', Real.exp (-mixAction X C w w') ∂X.law ∂X.law := by
        rw [← integral_indicator hE]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hval]
        by_cases h : w ∈ loopCentroidEvent X Q I <;> simp [h]

/-! ### Rotation of imaginary time -/

lemma scaledMode_rot (k : Fin S.M) (n : ℤ) (a : AddCircle (β * hbar)) (w : X.Ω) :
    loopScaledMode X C k n (X.rot a w) = (fourier n (-a) : ℂ) * loopScaledMode X C k n w := by
  unfold loopScaledMode
  simp only [X.path_rot]
  rw [matsubaraCoeff_rot (fun t => S.dipOn C k (X.path w t)) n a]
  ring

lemma loopQuadAction_rot (a : AddCircle (β * hbar)) (w : X.Ω) :
    loopQuadAction X C (X.rot a w) = loopQuadAction X C w := by
  unfold loopQuadAction
  refine Finset.sum_congr rfl fun k _ => tsum_congr fun n => ?_
  rw [scaledMode_rot, norm_mul]
  simp [fourier_apply]

/-- For `n ≠ 0` some rotation multiplies the Matsubara component `n` by `-1`. -/
lemma exists_fourier_neg_one {n : ℤ} (hn : n ≠ 0) :
    ∃ a : AddCircle (β * hbar), (fourier n (-a) : ℂ) = -1 := by
  refine ⟨-((β * hbar / 2 / n : ℝ) : AddCircle (β * hbar)), ?_⟩
  have h := fourier_add_half_inv_index hn (Fact.out : 0 < β * hbar) (0 : AddCircle (β * hbar))
  rw [zero_add] at h
  rw [neg_neg, h]
  simp

end OpticalCavityChemistryParadox.LoopModes
