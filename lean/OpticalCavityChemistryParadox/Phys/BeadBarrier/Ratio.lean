-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.BeadPartition
public import OpticalCavityChemistryParadox.Phys.BeadBarrier.Modes

import Mathlib

@[expose] public section

/-! # Partition functions for a centroid window of the reaction coordinate

Fubini for mixed paths turns the restricted Pauli--Fierz partition function into an average over the
reacting unit of `e^{-𝒜}` times the dressed environment average. The Jensen steps of Theorem 3.1(c)
are carried out for that average. -/

namespace OpticalCavityChemistryParadox.BeadBarrier

open scoped BigOperators ENNReal
open MeasureTheory

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### Integrability -/

section Integrability

variable (S : PFSystem) [IsProbabilityMeasure (S.matterLaw β hbar P)] (C : Finset (Fin S.N))

lemma integrable_exp_neg_quad (hdip : ∀ k, Measurable (S.dipOn C k)) :
    Integrable (fun x => Real.exp (-S.quadAction β hbar P C x)) (S.matterLaw β hbar P) := by
  refine Integrable.of_bound
    (Real.measurable_exp.comp (measurable_quadAction S C hdip).neg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (quadAction_nonneg S C x))

lemma integral_exp_neg_quad_pos (hdip : ∀ k, Measurable (S.dipOn C k)) :
    0 < ∫ x, Real.exp (-S.quadAction β hbar P C x) ∂S.matterLaw β hbar P :=
  integral_exp_pos (integrable_exp_neg_quad S C hdip)

omit [IsProbabilityMeasure (S.matterLaw β hbar P)] in
/-- The weight `e^{-ℬ} e^{-2 Re ∑ A* B}` as a function of both paths. -/
lemma measurable_dressedWeight (hdip : ∀ k, Measurable (S.dipOn C k))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    Measurable fun p : (Fin P → S.Conf) × (Fin P → S.Conf) =>
      Real.exp (-S.quadAction β hbar P Cᶜ p.2) * Real.exp (-2 * S.crossTerm β hbar P C p.1 p.2) :=
  (Real.measurable_exp.comp ((measurable_quadAction S Cᶜ hdip').comp measurable_snd).neg).mul
    (Real.measurable_exp.comp ((measurable_crossTerm S C hdip hdip').const_mul (-2)))

lemma integrable_dressedWeight (hdip : ∀ k, Measurable (S.dipOn C k))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) (x : Fin P → S.Conf) :
    Integrable (fun x' => Real.exp (-S.quadAction β hbar P Cᶜ x') *
      Real.exp (-2 * S.crossTerm β hbar P C x x')) (S.matterLaw β hbar P) := by
  refine Integrable.of_bound ((measurable_dressedWeight S C hdip hdip').comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Real.exp (S.quadAction β hbar P C x)) (Filter.Eventually.of_forall fun x' => ?_)
  have h := quad_add_cross_nonneg (β := β) (hbar := hbar) S C x x'
  rw [← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith)

lemma integrable_jointWeight (hdip : ∀ k, Measurable (S.dipOn C k))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    Integrable (fun p : (Fin P → S.Conf) × (Fin P → S.Conf) =>
      Real.exp (-S.quadAction β hbar P C p.1) * (Real.exp (-S.quadAction β hbar P Cᶜ p.2) *
        Real.exp (-2 * S.crossTerm β hbar P C p.1 p.2)))
      ((S.matterLaw β hbar P).prod (S.matterLaw β hbar P)) := by
  refine Integrable.of_bound ((Real.measurable_exp.comp
    ((measurable_quadAction S C hdip).comp measurable_fst).neg).mul
    (measurable_dressedWeight S C hdip hdip')).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => ?_)
  have h := quad_add_cross_nonneg (β := β) (hbar := hbar) S C p.1 p.2
  rw [← Real.exp_add, ← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- The integrand of Eq. (11), as a function of the path of the reacting unit. -/
noncomputable def ratioIntegrand (β hbar : ℝ) (P : ℕ) [NeZero P] (S : PFSystem)
    (C : Finset (Fin S.N)) (x : Fin P → S.Conf) : ℝ :=
  Real.exp (-S.quadAction β hbar P C x) *
    S.dressedEnv β hbar P C fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x')

lemma integrable_ratioIntegrand (hdip : ∀ k, Measurable (S.dipOn C k))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    Integrable (ratioIntegrand β hbar P S C) (S.matterLaw β hbar P) := by
  have h := ((integrable_jointWeight (β := β) (hbar := hbar) (P := P) S C hdip
    hdip').integral_prod_left).const_mul
      (∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P)⁻¹
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ratioIntegrand, PFSystem.dressedEnv]
  rw [integral_const_mul]
  ring

end Integrability

/-! ### Fubini for mixed paths -/

section Fubini

variable (S : PFSystem) (hS : S.IsPhysical) (hZ0 : S.Zmat β hbar P ≠ 0)
  (hZ : S.Zmat β hbar P ≠ ∞) {C : Finset (Fin S.N)} (hC : S.CavityOnlyCoupling C)

include hS hZ0 hZ hC in
lemma integral_eq_integral_mix {F : (Fin P → S.Conf) → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂S.matterLaw β hbar P = ∫ p, F (mixPath S P C p.1 p.2)
      ∂(S.matterLaw β hbar P).prod (S.matterLaw β hbar P) := by
  have hmix := matterLaw_mix (β := β) (hbar := hbar) (P := P) S hS hZ0 hZ hC
  have h := integral_map (φ := fun p : (Fin P → S.Conf) × (Fin P → S.Conf) =>
    mixPath S P C p.1 p.2) hmix.measurable.aemeasurable (f := F)
    (by rw [hmix.map_eq]; exact hF.aestronglyMeasurable)
  rw [hmix.map_eq] at h
  exact h

include hS hZ0 hZ hC in
/-- `∫_E e^{-𝒜 - ℬ - 2 Re ∑ A* B} = Z_env ∫_E e^{-𝒜} E_{P̃_env}[e^{-2 Re ∑ A* B}]`. -/
lemma setIntegral_full (hdip : ∀ k, Measurable (S.dipOn C k))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) {Q : S.Conf → ℝ} (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) {I : Set ℝ} (hI : MeasurableSet I) :
    ∫ x in S.centroidEvent P Q I, Real.exp (-(S.quadAction β hbar P C x +
        S.quadAction β hbar P Cᶜ x + 2 * S.crossTerm β hbar P C x x)) ∂S.matterLaw β hbar P =
      (∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P) *
        ∫ x in S.centroidEvent P Q I, ratioIntegrand β hbar P S C x ∂S.matterLaw β hbar P := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  have hE := measurableSet_centroidEvent (P := P) S hQm hI
  have hpos := integral_exp_neg_quad_pos (β := β) (hbar := hbar) (P := P) S Cᶜ hdip'
  have hmeas : Measurable fun x : Fin P → S.Conf => Real.exp (-(S.quadAction β hbar P C x +
      S.quadAction β hbar P Cᶜ x + 2 * S.crossTerm β hbar P C x x)) :=
    Real.measurable_exp.comp (((measurable_quadAction S C hdip).add
      (measurable_quadAction S Cᶜ hdip')).add (((measurable_crossTerm S C hdip hdip').comp
        (measurable_id.prodMk measurable_id)).const_mul 2)).neg
  rw [← integral_indicator hE, integral_eq_integral_mix S hS hZ0 hZ hC (hmeas.indicator hE)]
  have hpt : ∀ p : (Fin P → S.Conf) × (Fin P → S.Conf),
      (S.centroidEvent P Q I).indicator (fun x => Real.exp (-(S.quadAction β hbar P C x +
        S.quadAction β hbar P Cᶜ x + 2 * S.crossTerm β hbar P C x x))) (mixPath S P C p.1 p.2) =
      (S.centroidEvent P Q I ×ˢ Set.univ).indicator (fun p =>
        Real.exp (-S.quadAction β hbar P C p.1) * (Real.exp (-S.quadAction β hbar P Cᶜ p.2) *
          Real.exp (-2 * S.crossTerm β hbar P C p.1 p.2))) p := by
    intro p
    by_cases hp : p.1 ∈ S.centroidEvent P Q I
    · rw [Set.indicator_of_mem ((mem_centroidEvent_mix S C hQ I p.1 p.2).mpr hp),
        Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ p.2)), quadAction_mix,
        quadAction_compl_mix, crossTerm_mix, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (fun h => hp ((mem_centroidEvent_mix S C hQ I p.1 p.2).mp h)),
        Set.indicator_of_notMem (fun h => hp h.1)]
  simp_rw [hpt]
  have hjoint := integrable_jointWeight (β := β) (hbar := hbar) (P := P) S C hdip hdip'
  rw [integral_indicator (hE.prod MeasurableSet.univ), setIntegral_prod _ hjoint.integrableOn,
    ← integral_const_mul]
  refine setIntegral_congr_fun hE fun x _ => ?_
  simp only [Measure.restrict_univ, ratioIntegrand, PFSystem.dressedEnv]
  rw [integral_const_mul]
  field_simp

include hS hZ0 hZ hC in
/-- The environment weight is independent of the reacting unit. -/
lemma setIntegral_env (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) {Q : S.Conf → ℝ}
    (hQm : Measurable Q) (hQ : DependsOn Q (C : Set (Fin S.N))) {I : Set ℝ}
    (hI : MeasurableSet I) :
    ∫ x in S.centroidEvent P Q I, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P =
      (S.matterLaw β hbar P).real (S.centroidEvent P Q I) *
        ∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  have hE := measurableSet_centroidEvent (P := P) S hQm hI
  have hmeas : Measurable fun x : Fin P → S.Conf => Real.exp (-S.quadAction β hbar P Cᶜ x) :=
    Real.measurable_exp.comp (measurable_quadAction S Cᶜ hdip').neg
  rw [← integral_indicator hE, integral_eq_integral_mix S hS hZ0 hZ hC (hmeas.indicator hE)]
  have hpt : ∀ p : (Fin P → S.Conf) × (Fin P → S.Conf),
      (S.centroidEvent P Q I).indicator (fun x => Real.exp (-S.quadAction β hbar P Cᶜ x))
        (mixPath S P C p.1 p.2) = (S.centroidEvent P Q I).indicator (fun _ => (1 : ℝ)) p.1 *
          Real.exp (-S.quadAction β hbar P Cᶜ p.2) := by
    intro p
    by_cases hp : p.1 ∈ S.centroidEvent P Q I
    · rw [Set.indicator_of_mem ((mem_centroidEvent_mix S C hQ I p.1 p.2).mpr hp),
        Set.indicator_of_mem hp, quadAction_compl_mix, one_mul]
    · rw [Set.indicator_of_notMem (fun h => hp ((mem_centroidEvent_mix S C hQ I p.1 p.2).mp h)),
        Set.indicator_of_notMem hp, zero_mul]
  simp_rw [hpt]
  rw [integral_prod_mul (fun x => (S.centroidEvent P Q I).indicator (fun _ => (1 : ℝ)) x)
    (fun x => Real.exp (-S.quadAction β hbar P Cᶜ x)), integral_indicator hE]
  simp

end Fubini

/-! ### Partition functions -/

section Partition

lemma measurable_effectiveAction (S : PFSystem) (hS : S.IsPhysical) :
    Measurable (S.effectiveAction β hbar P) := by
  unfold PFSystem.effectiveAction PFSystem.dipMode
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (Finset.measurable_sum _ fun n _ => measurable_const.mul ?_))
  have hpath : Measurable fun (x : Fin P → S.Conf) s => S.dip k (x s) :=
    Measurable.of_eval fun s => (hS.measurable_dip k).comp (measurable_pi_apply s)
  exact (((measurable_dftCoeff n).comp hpath).norm).pow_const 2

lemma effectiveAction_div_nonneg (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (x : Fin P → S.Conf) : 0 ≤ S.effectiveAction β hbar P x / hbar := by
  rw [effectiveAction_eq S hS hβ hħ ∅]
  exact quad_add_cross_nonneg S ∅ x x

/-- The restricted Pauli--Fierz partition function as an integral over the bare matter path law. -/
lemma ZPFOn_toReal (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) {E : Set (Fin P → S.Conf)}
    (hE : MeasurableSet E) :
    (S.ZPFOn β hbar P E).toReal = (S.ZcavFree β hbar P).toReal * ((S.Zmat β hbar P).toReal *
      ∫ x in E, Real.exp (-(S.effectiveAction β hbar P x / hbar)) ∂S.matterLaw β hbar P) := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  have hint : Integrable (fun x => Real.exp (-(S.effectiveAction β hbar P x / hbar)))
      ((S.matterLaw β hbar P).restrict E) := by
    refine Integrable.of_bound (Real.measurable_exp.comp
      ((measurable_effectiveAction S hS).div_const _).neg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (effectiveAction_div_nonneg S hS hβ hħ x))
  have h1 : S.ZPFOn β hbar P E = S.ZcavFree β hbar P * (S.Zmat β hbar P * ENNReal.ofReal
      (∫ x in E, Real.exp (-(S.effectiveAction β hbar P x / hbar)) ∂S.matterLaw β hbar P)) := by
    rw [PFSystem.ZPFOn, ← Measure.map_apply measurable_fst hE, bead_matsubara_identity S hS hβ hħ,
      Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE, matterMeasure_eq_smul_law S hZ0 hZ,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x =>
        (Real.exp_pos _).le)]
    simp only [neg_div]
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg fun x => (Real.exp_pos _).le)]

lemma ZmatOn_toReal (S : PFSystem) (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞)
    (E : Set (Fin P → S.Conf)) :
    (S.ZmatOn β hbar P E).toReal = (S.Zmat β hbar P).toReal * (S.matterLaw β hbar P).real E := by
  rw [PFSystem.ZmatOn, matterMeasure_eq_smul_law S hZ0 hZ, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, Measure.real]

lemma matterLaw_ne_zero_of_ZmatOn (S : PFSystem) {E : Set (Fin P → S.Conf)}
    (hE0 : S.ZmatOn β hbar P E ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) : S.matterLaw β hbar P E ≠ 0 := by
  rw [PFSystem.matterLaw, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hZ) hE0

lemma condAvg_eq (S : PFSystem) (Q : S.Conf → ℝ) (I : Set ℝ) (f : (Fin P → S.Conf) → ℝ) :
    S.condAvg β hbar P Q I f = ((S.matterLaw β hbar P).real (S.centroidEvent P Q I))⁻¹ *
      ∫ x in S.centroidEvent P Q I, f x ∂S.matterLaw β hbar P := by
  rw [PFSystem.condAvg, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, Measure.real]

variable (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
  (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) {C : Finset (Fin S.N)}

/-- The partition function `∫ e^{-ℬ}` of the dressed environment. -/
noncomputable def envZ (β hbar : ℝ) (P : ℕ) [NeZero P] (S : PFSystem) (C : Finset (Fin S.N)) : ℝ :=
  ∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P

include hS hβ hħ hZ0 hZ in
lemma ZPFOn_centroid_toReal (hdip : ∀ k, Measurable (S.dipOn C k))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) (hC : S.CavityOnlyCoupling C) {Q : S.Conf → ℝ}
    (hQm : Measurable Q) (hQ : DependsOn Q (C : Set (Fin S.N))) {I : Set ℝ}
    (hI : MeasurableSet I) (hI0 : S.ZmatOn β hbar P (S.centroidEvent P Q I) ≠ 0) :
    (S.ZPFOn β hbar P (S.centroidEvent P Q I)).toReal =
      (S.ZcavFree β hbar P).toReal * ((S.ZmatOn β hbar P (S.centroidEvent P Q I)).toReal *
        (envZ β hbar P S C * S.condAvg β hbar P Q I (ratioIntegrand β hbar P S C))) := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  have hE := measurableSet_centroidEvent (P := P) S hQm hI
  have hμ : (S.matterLaw β hbar P).real (S.centroidEvent P Q I) ≠ 0 :=
    (measureReal_ne_zero_iff).mpr (matterLaw_ne_zero_of_ZmatOn S hI0 hZ)
  rw [ZPFOn_toReal S hS hβ hħ hZ0 hZ hE, ZmatOn_toReal S hZ0 hZ, condAvg_eq]
  simp_rw [effectiveAction_eq S hS hβ hħ C]
  rw [setIntegral_full S hS hZ0 hZ hC hdip hdip' hQm hQ hI, envZ]
  field_simp

include hS hβ hħ hZ0 hZ in
/-- Decoupling the reacting unit changes the mode profile only, so the matter path law and the free
cavity stay the same and `ℬ` is what remains of the effective action. -/
lemma decouple_ZPFOn_toReal (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    {E : Set (Fin P → S.Conf)} (hE : MeasurableSet E) :
    ((S.decouple C).ZPFOn β hbar P E).toReal =
      (S.ZcavFree β hbar P).toReal * ((S.Zmat β hbar P).toReal *
        ∫ x in E, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P) := by
  have h := ZPFOn_toReal (β := β) (hbar := hbar) (P := P) (S.decouple C)
    (decouple_isPhysical S hS C hdip') hβ hħ hZ0 hZ (E := E) hE
  have hfun : (fun x : Fin P → S.Conf =>
      Real.exp (-((S.decouple C).effectiveAction β hbar P x / hbar))) =
      fun x => Real.exp (-S.quadAction β hbar P Cᶜ x) :=
    funext fun x => congrArg (fun t => Real.exp (-t)) (decouple_effectiveAction S hS hβ hħ C x)
  exact h.trans (congrArg (fun f : (Fin P → S.Conf) → ℝ => (S.ZcavFree β hbar P).toReal *
    ((S.Zmat β hbar P).toReal * ∫ x in E, f x ∂S.matterLaw β hbar P)) hfun)

include hS hβ hħ hZ0 hZ in
lemma decouple_ZPFOn_centroid_toReal
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) (hC : S.CavityOnlyCoupling C) {Q : S.Conf → ℝ}
    (hQm : Measurable Q) (hQ : DependsOn Q (C : Set (Fin S.N))) {I : Set ℝ}
    (hI : MeasurableSet I) :
    ((S.decouple C).ZPFOn β hbar P (S.centroidEvent P Q I)).toReal =
      (S.ZcavFree β hbar P).toReal * ((S.ZmatOn β hbar P (S.centroidEvent P Q I)).toReal *
        envZ β hbar P S C) := by
  have hE := measurableSet_centroidEvent (P := P) S hQm hI
  refine (decouple_ZPFOn_toReal S hS hβ hħ hZ0 hZ hdip' hE).trans ?_
  rw [setIntegral_env S hS hZ0 hZ hC hdip' hQm hQ hI, ZmatOn_toReal S hZ0 hZ, envZ]
  ring

include hS hβ hħ hZ0 hZ in
lemma decouple_ZPF_toReal (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    ((S.decouple C).ZPF β hbar P).toReal =
      (S.ZcavFree β hbar P).toReal * ((S.Zmat β hbar P).toReal * envZ β hbar P S C) := by
  have h := decouple_ZPFOn_toReal S hS hβ hħ hZ0 hZ hdip' (E := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  exact h

include hZ in
lemma ZmatOn_ne_top (E : Set (Fin P → S.Conf)) : S.ZmatOn β hbar P E ≠ ∞ :=
  ne_top_of_le_ne_top hZ (measure_mono (Set.subset_univ E))

end Partition

/-! ### Mean of the environment modes and the inner Jensen step -/

section EnvironmentMean

variable (S : PFSystem) [IsProbabilityMeasure (S.matterLaw β hbar P)] (C : Finset (Fin S.N))

omit [IsProbabilityMeasure (S.matterLaw β hbar P)] in
lemma norm_sq_scaledMode_le (k : Fin S.M) {n : Fin P} (hn : n ≠ 0) (x : Fin P → S.Conf) :
    ‖S.scaledMode β hbar P C k n x‖ ^ 2 ≤ S.quadAction β hbar P C x := by
  unfold PFSystem.quadAction
  have h1 := Finset.single_le_sum (f := fun n => ‖S.scaledMode β hbar P C k n x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ n⟩)
  have h2 := Finset.single_le_sum (f := fun k => ∑ n ∈ Finset.univ.erase (0 : Fin P),
    ‖S.scaledMode β hbar P C k n x‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  exact h1.trans h2

lemma integrable_exp_mul_mode (hdip : ∀ k, Measurable (S.dipOn C k)) (k : Fin S.M) {n : Fin P}
    (hn : n ≠ 0) :
    Integrable (fun x => (Real.exp (-S.quadAction β hbar P C x) : ℂ) *
      S.scaledMode β hbar P C k n x) (S.matterLaw β hbar P) := by
  refine Integrable.of_bound ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_quadAction S C hdip).neg)).mul
      (measurable_scaledMode S C hdip k n)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  have hle := norm_sq_scaledMode_le (β := β) (hbar := hbar) S C k hn x
  set z := ‖S.scaledMode β hbar P C k n x‖ with hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← hz]
  have h1 : z ≤ Real.exp (S.quadAction β hbar P C x) := by
    have h2 := Real.add_one_le_exp (S.quadAction β hbar P C x)
    nlinarith [sq_nonneg (z - 1)]
  calc Real.exp (-S.quadAction β hbar P C x) * z
      ≤ Real.exp (-S.quadAction β hbar P C x) * Real.exp (S.quadAction β hbar P C x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

omit [IsProbabilityMeasure (S.matterLaw β hbar P)] in
/-- Imaginary-time translation invariance: every mode with `n ≠ 0` has mean zero under the dressed
law. -/
lemma integral_exp_mul_mode (hS : S.IsPhysical) (hdip : ∀ k, Measurable (S.dipOn C k))
    (k : Fin S.M) {n : Fin P} (hn : n ≠ 0) :
    ∫ x, (Real.exp (-S.quadAction β hbar P C x) : ℂ) * S.scaledMode β hbar P C k n x
      ∂S.matterLaw β hbar P = 0 := by
  have hshift := matterLaw_shift (β := β) (hbar := hbar) (P := P) S hS
  set g : (Fin P → S.Conf) → ℂ := fun x =>
    (Real.exp (-S.quadAction β hbar P C x) : ℂ) * S.scaledMode β hbar P C k n x with hg
  have hgm : Measurable g := (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_quadAction S C hdip).neg)).mul (measurable_scaledMode S C hdip k n)
  have h1 : ∫ x, g x ∂S.matterLaw β hbar P =
      ∫ x, g (fun s => x (s + 1)) ∂S.matterLaw β hbar P := by
    have h := integral_map (φ := fun (x : Fin P → S.Conf) s => x (s + 1))
      hshift.measurable.aemeasurable (f := g)
      (by rw [hshift.map_eq]; exact hgm.aestronglyMeasurable)
    rw [hshift.map_eq] at h
    exact h
  have h2 : ∀ x, g x = beadPhase n * g (fun s => x (s + 1)) := by
    intro x
    simp only [hg]
    rw [quadAction_shift, scaledMode_shift S C k n x]
    ring
  have h3 : ∫ x, g x ∂S.matterLaw β hbar P = beadPhase n * ∫ x, g x ∂S.matterLaw β hbar P := by
    conv_lhs => rw [integral_congr_ae (Filter.Eventually.of_forall h2)]
    rw [integral_const_mul, ← h1]
  have h4 : (1 - beadPhase n) * ∫ x, g x ∂S.matterLaw β hbar P = 0 := by
    rw [sub_mul, one_mul, ← h3, sub_self]
  exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr (beadPhase_ne_one hn).symm)

/-- The cross term has mean zero under the dressed environment. -/
lemma integral_exp_mul_cross (hS : S.IsPhysical) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (x : Fin P → S.Conf) :
    Integrable (fun x' => Real.exp (-S.quadAction β hbar P Cᶜ x') * S.crossTerm β hbar P C x x')
        (S.matterLaw β hbar P) ∧
      ∫ x', Real.exp (-S.quadAction β hbar P Cᶜ x') * S.crossTerm β hbar P C x x'
        ∂S.matterLaw β hbar P = 0 := by
  have hpt : ∀ x', Real.exp (-S.quadAction β hbar P Cᶜ x') * S.crossTerm β hbar P C x x' =
      ∑ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), Complex.reCLM (star (S.scaledMode β hbar P C k n x) *
        ((Real.exp (-S.quadAction β hbar P Cᶜ x') : ℂ) * S.scaledMode β hbar P Cᶜ k n x')) := by
    intro x'
    unfold PFSystem.crossTerm
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, Complex.reCLM_apply, Complex.re_ofReal_mul]
  have hint : ∀ k, ∀ n ∈ Finset.univ.erase (0 : Fin P), Integrable (fun x' =>
      star (S.scaledMode β hbar P C k n x) * ((Real.exp (-S.quadAction β hbar P Cᶜ x') : ℂ) *
        S.scaledMode β hbar P Cᶜ k n x')) (S.matterLaw β hbar P) := fun k n hn =>
    (integrable_exp_mul_mode S Cᶜ hdip' k (Finset.ne_of_mem_erase hn)).const_mul _
  have hint' : ∀ k, ∀ n ∈ Finset.univ.erase (0 : Fin P), Integrable (fun x' =>
      Complex.reCLM (star (S.scaledMode β hbar P C k n x) *
        ((Real.exp (-S.quadAction β hbar P Cᶜ x') : ℂ) * S.scaledMode β hbar P Cᶜ k n x')))
        (S.matterLaw β hbar P) := fun k n hn => Complex.reCLM.integrable_comp (hint k n hn)
  simp_rw [hpt]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ (hint' k), ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ (hint' k)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_finsetSum _ (hint' k)]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Complex.reCLM.integral_comp_comm (hint k n hn), integral_const_mul,
    integral_exp_mul_mode S Cᶜ hS hdip' k (Finset.ne_of_mem_erase hn), mul_zero, map_zero]

/-- Inner Jensen step: `E_{P̃_env}[e^{-2 Re ∑ A* B}] ≥ 1`. -/
lemma one_le_dressedEnv (hS : S.IsPhysical) (hdip : ∀ k, Measurable (S.dipOn C k))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) (x : Fin P → S.Conf) :
    1 ≤ S.dressedEnv β hbar P C fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x') := by
  have hpos := integral_exp_neg_quad_pos (β := β) (hbar := hbar) (P := P) S Cᶜ hdip'
  have hZint := integrable_exp_neg_quad (β := β) (hbar := hbar) (P := P) S Cᶜ hdip'
  obtain ⟨hcint, hc0⟩ := integral_exp_mul_cross (β := β) (hbar := hbar) (P := P) S C hS hdip' x
  have hmono := integral_mono (hZint.add (hcint.const_mul (-2)))
    (integrable_dressedWeight S C hdip hdip' x) fun x' => by
      have h1 := Real.add_one_le_exp (-2 * S.crossTerm β hbar P C x x')
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-S.quadAction β hbar P Cᶜ x')).le
      simp only [Pi.add_apply]
      linarith
  simp only [Pi.add_apply] at hmono
  rw [integral_add hZint (hcint.const_mul (-2)), integral_const_mul, hc0, mul_zero, add_zero]
    at hmono
  unfold PFSystem.dressedEnv
  rw [inv_mul_eq_div, le_div_iff₀ hpos, one_mul]
  exact hmono

end EnvironmentMean

/-! ### Bounds on the ratio `Z_PF(Q)/Z_PF^{(∖C)}(Q)` -/

section RatioBounds

variable (S : PFSystem) (hS : S.IsPhysical) (hZ0 : S.Zmat β hbar P ≠ 0)
  (hZ : S.Zmat β hbar P ≠ ∞) {C : Finset (Fin S.N)} (hdip : ∀ k, Measurable (S.dipOn C k))
  (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) {Q : S.Conf → ℝ} {I : Set ℝ}
  (hI0 : S.ZmatOn β hbar P (S.centroidEvent P Q I) ≠ 0)

include hZ0 hZ hI0 in
lemma isProbabilityMeasure_cond :
    IsProbabilityMeasure
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  exact ProbabilityTheory.cond_isProbabilityMeasure (matterLaw_ne_zero_of_ZmatOn S hI0 hZ)

include hZ hI0 in
lemma integrable_cond {f : (Fin P → S.Conf) → ℝ} (hf : Integrable f (S.matterLaw β hbar P)) :
    Integrable f (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) := by
  unfold ProbabilityTheory.cond
  exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr (matterLaw_ne_zero_of_ZmatOn S hI0 hZ))

include hS hZ0 hZ hdip hdip' hI0 in
/-- `⟨e^{-𝒜}⟩ ≤ Z_PF(Q)/Z_PF^{(∖C)}(Q)`. -/
lemma condAvg_exp_neg_le :
    S.condAvg β hbar P Q I (fun x => Real.exp (-S.quadAction β hbar P C x)) ≤
      S.condAvg β hbar P Q I (ratioIntegrand β hbar P S C) := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  refine integral_mono (integrable_cond S hZ hI0 (integrable_exp_neg_quad S C hdip))
    (integrable_cond S hZ hI0 (integrable_ratioIntegrand S C hdip hdip')) fun x => ?_
  exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_dressedEnv S C hS hdip hdip' x)

include hS hZ0 hZ hdip hdip' hI0 in
lemma ratio_pos : 0 < S.condAvg β hbar P Q I (ratioIntegrand β hbar P S C) := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  have := isProbabilityMeasure_cond S hZ0 hZ hI0
  exact (integral_exp_pos (integrable_cond S hZ hI0
    (integrable_exp_neg_quad S C hdip))).trans_le
      (condAvg_exp_neg_le S hS hZ0 hZ hdip hdip' hI0)

include hS hZ0 hZ hdip hdip' hI0 in
/-- Outer Jensen step: `-⟨𝒜⟩ ≤ ln (Z_PF(Q)/Z_PF^{(∖C)}(Q))`. -/
lemma neg_condAvg_le_log_ratio (hA : Integrable (S.quadAction β hbar P C)
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I))) :
    -S.condAvg β hbar P Q I (S.quadAction β hbar P C) ≤
      Real.log (S.condAvg β hbar P Q I (ratioIntegrand β hbar P S C)) := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  have := isProbabilityMeasure_cond S hZ0 hZ hI0
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hA.neg
    (integrable_cond S hZ hI0 (integrable_exp_neg_quad S C hdip))
  simp only [Pi.neg_apply] at hj
  rw [integral_neg] at hj
  rw [Real.le_log_iff_exp_le (ratio_pos S hS hZ0 hZ hdip hdip' hI0)]
  exact hj.trans (condAvg_exp_neg_le S hS hZ0 hZ hdip hdip' hI0)

/-- The sub-Gaussian bound on the integrand of Eq. (11). -/
lemma ratioIntegrand_le {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv) :
    ∀ᵐ x ∂ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I),
      ratioIntegrand β hbar P S C x ≤ Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x) := by
  refine ProbabilityTheory.cond_absolutelyContinuous.ae_le (hsub.mono fun x hx => ?_)
  calc ratioIntegrand β hbar P S C x
      ≤ Real.exp (-S.quadAction β hbar P C x) *
          Real.exp (2 * Cenv * S.quadAction β hbar P C x) :=
        mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ = Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x) := by
        rw [← Real.exp_add]; congr 1; ring

include hS hZ0 hZ hdip hdip' hI0 in
lemma log_ratio_nonpos {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv)
    (hCenv : 2 * Cenv ≤ 1) :
    Real.log (S.condAvg β hbar P Q I (ratioIntegrand β hbar P S C)) ≤ 0 := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  have := isProbabilityMeasure_cond S hZ0 hZ hI0
  refine Real.log_nonpos (ratio_pos S hS hZ0 hZ hdip hdip' hI0).le ?_
  have h := integral_mono_ae (integrable_cond S hZ hI0 (integrable_ratioIntegrand S C hdip hdip'))
    (integrable_const (1 : ℝ)) ((ratioIntegrand_le (Q := Q) (I := I) S hsub).mono fun x hx =>
      hx.trans (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (quadAction_nonneg S C x))))
  simpa [PFSystem.condAvg] using h

include hS hZ0 hZ hdip hdip' hI0 in
lemma log_ratio_le {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv)
    (hexp : Integrable (fun x => Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x))
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I))) :
    Real.log (S.condAvg β hbar P Q I (ratioIntegrand β hbar P S C)) ≤
      Real.log (S.condAvg β hbar P Q I fun x =>
        Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x)) := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  exact Real.log_le_log (ratio_pos S hS hZ0 hZ hdip hdip' hI0)
    (integral_mono_ae (integrable_cond S hZ hI0 (integrable_ratioIntegrand S C hdip hdip')) hexp
      (ratioIntegrand_le S hsub))

include hZ0 hZ hI0 in
lemma condCumulant_nonneg (hβ : 0 < β) {a : ℝ} (ha : 0 ≤ a)
    (hexp : Integrable (fun x => Real.exp (a * S.quadAction β hbar P C x))
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I))) :
    0 ≤ S.condCumulant β hbar P C Q I a := by
  have := isProbabilityMeasure_cond S hZ0 hZ hI0
  refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
  have h := integral_mono (integrable_const (1 : ℝ)) hexp fun x =>
    Real.one_le_exp (mul_nonneg ha (quadAction_nonneg S C x))
  simpa [PFSystem.condAvg] using h

/-- An exponential moment of `𝒜` controls its mean. -/
lemma integrable_quadAction_of_exp (hdip : ∀ k, Measurable (S.dipOn C k)) {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun x => Real.exp (a * S.quadAction β hbar P C x))
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I))) :
    Integrable (S.quadAction β hbar P C)
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) := by
  refine (hexp.const_mul a⁻¹).mono' (measurable_quadAction S C hdip).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (quadAction_nonneg S C x), inv_mul_eq_div, le_div_iff₀ ha,
    mul_comm]
  linarith [Real.add_one_le_exp (a * S.quadAction β hbar P C x)]

end RatioBounds

end OpticalCavityChemistryParadox.BeadBarrier
