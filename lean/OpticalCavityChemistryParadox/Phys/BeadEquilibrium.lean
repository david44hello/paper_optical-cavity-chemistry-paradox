-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.BeadPartition
public import Mathlib.Order.Filter.AtTopBot.Basic

import OpticalCavityChemistryParadox.Phys.BeadPartition.Fourier
import OpticalCavityChemistryParadox.Phys.BeadEquilibrium.Symmetry
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### Weights and modes -/

private lemma freq_pos (hβ : 0 < β) (hħ : 0 < hbar) {n : Fin P} (hn : n ≠ 0) :
    0 < ringPolymerFreq P β hbar n := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have h1 : (0 : ℝ) < n.1 :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => hn (Fin.ext (by simpa using h)))
  refine mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  rw [div_lt_iff₀ hP]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr n.2) Real.pi_pos

private lemma weight_zero (S : PFSystem) (β hbar : ℝ) (k : Fin S.M) :
    S.beadWeight β hbar P k 0 = 0 := by
  rw [PFSystem.beadWeight, BeadFourier.freq_zero]
  simp [matsubaraWeight]

private lemma weight_mem {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (k : Fin S.M) {n : Fin P} (hn : n ≠ 0) :
    0 < S.beadWeight β hbar P k n ∧ S.beadWeight β hbar P k n < 1 := by
  have h1 := freq_pos hβ hħ hn
  have h2 := hS.γhat_nonneg k _ h1.le
  have h3 := hS.ω_pos k
  unfold PFSystem.beadWeight matsubaraWeight
  rw [abs_of_pos h1]
  have h4 := pow_pos h3 2
  have h5 := pow_pos h1 2
  have h6 := mul_nonneg h1.le h2
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma weight_nonneg {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (k : Fin S.M) (n : Fin P) : 0 ≤ S.beadWeight β hbar P k n := by
  by_cases hn : n = 0
  · rw [hn, weight_zero]
  · exact (weight_mem hS hβ hħ k hn).1.le

private lemma effectiveAction_nonneg {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) (x : Fin P → S.Conf) : 0 ≤ S.effectiveAction β hbar P x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun n _ => mul_nonneg (weight_nonneg hS hβ hħ k n) (sq_nonneg _)))

private lemma sum_dipMode_sq (S : PFSystem) (k : Fin S.M) (x : Fin P → S.Conf) :
    ∑ n, ‖S.dipMode P k n x‖ ^ 2 = (P : ℝ)⁻¹ * ∑ t, S.dip k (x t) ^ 2 := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [BeadFourier.parseval fun t => S.dip k (x t), ← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  rfl

private lemma dipMode_zero_sq (S : PFSystem) (k : Fin S.M) (x : Fin P → S.Conf) :
    ‖S.dipMode P k 0 x‖ ^ 2 = ((P : ℝ)⁻¹ * ∑ t, S.dip k (x t)) ^ 2 := by
  have h1 : S.dipMode P k 0 x = (((P : ℝ)⁻¹ * ∑ t, S.dip k (x t) : ℝ) : ℂ) := by
    rw [PFSystem.dipMode, BeadFourier.dft_eq]
    simp [BeadFourier.chi_zero_left]
  rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Transport of averages by symmetries -/

private lemma integral_comp_symm {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  have h1 : AEStronglyMeasurable f (μ.map T) := by rwa [hT.map_eq]
  have h2 := integral_map hT.measurable.aemeasurable h1
  rw [hT.map_eq] at h2
  exact h2.symm

private lemma integrable_bead {S : PFSystem} (hS : S.IsPhysical) (g : S.Conf → ℝ) (s t : Fin P)
    (h : Integrable (fun x => g (x s)) (S.matterLaw β hbar P)) :
    Integrable (fun x => g (x t)) (S.matterLaw β hbar P) := by
  have h1 := (BeadSymmetry.matterLaw_shift hS β hbar (t - s)).integrable_comp_of_integrable h
  simpa [Function.comp_def, BeadSymmetry.shift] using h1

private lemma integral_bead {S : PFSystem} (hS : S.IsPhysical) (g : S.Conf → ℝ) (s t : Fin P)
    (h : Integrable (fun x => g (x s)) (S.matterLaw β hbar P)) :
    ∫ x, g (x t) ∂S.matterLaw β hbar P = ∫ x, g (x s) ∂S.matterLaw β hbar P := by
  have h1 := integral_comp_symm (BeadSymmetry.matterLaw_shift hS β hbar (t - s))
    h.aestronglyMeasurable
  simpa [BeadSymmetry.shift] using h1

/-! ### The Pauli--Fierz partition function on events -/

private lemma ZPFOn_eq {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    {E : Set (Fin P → S.Conf)} (hE : MeasurableSet E) :
    S.ZPFOn β hbar P E = S.ZcavFree β hbar P *
      ∫⁻ x in E, ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar))
        ∂S.matterMeasure β hbar P := by
  rw [PFSystem.ZPFOn, ← Measure.map_apply measurable_fst hE, bead_matsubara_identity S hS hβ hħ,
    Measure.smul_apply, withDensity_apply _ hE, smul_eq_mul]

private lemma ZPF_eq_univ (S : PFSystem) (β hbar : ℝ) :
    S.ZPF β hbar P = S.ZPFOn β hbar P Set.univ := by
  rw [PFSystem.ZPF, PFSystem.ZPFOn, Set.preimage_univ]

private lemma exp_action_le_one {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (x : Fin P → S.Conf) : Real.exp (-(S.effectiveAction β hbar P x) / hbar) ≤ 1 := by
  have h1 := effectiveAction_nonneg hS hβ hħ x
  rw [neg_div]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private lemma ZPFOn_le {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    {E : Set (Fin P → S.Conf)} (hE : MeasurableSet E) :
    S.ZPFOn β hbar P E ≤ S.ZcavFree β hbar P * S.ZmatOn β hbar P E := by
  rw [ZPFOn_eq hS hβ hħ hE]
  gcongr
  calc _ ≤ ∫⁻ _ in E, 1 ∂S.matterMeasure β hbar P :=
        lintegral_mono fun x => ENNReal.ofReal_le_one.mpr (exp_action_le_one hS hβ hħ x)
    _ = S.ZmatOn β hbar P E := setLIntegral_one E

private lemma ZPFOn_ne_zero {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    {E : Set (Fin P → S.Conf)} (hE : MeasurableSet E) (hE0 : S.ZmatOn β hbar P E ≠ 0) :
    S.ZPFOn β hbar P E ≠ 0 := by
  have hm := BeadSymmetry.measurable_effectiveAction (P := P) hS β hbar
  rw [ZPFOn_eq hS hβ hħ hE]
  refine mul_ne_zero (ZcavFree_ne_zero_ne_top S hS hβ hħ).1 fun h => hE0 ?_
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  rw [PFSystem.ZmatOn, ← Measure.restrict_eq_zero, ← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
  filter_upwards [h] with x hx
  simp [Real.exp_pos, not_le.mpr] at hx

private lemma ZmatOn_ne_top {S : PFSystem} (hZ : S.Zmat β hbar P ≠ ∞)
    (E : Set (Fin P → S.Conf)) : S.ZmatOn β hbar P E ≠ ∞ :=
  ((measure_mono (Set.subset_univ E)).trans_lt (lt_top_iff_ne_top.mpr hZ)).ne

/-- Free energies add under products and decrease with the partition function. -/
private lemma freeEnergy_add_le (hβ : 0 < β) {a b c : ℝ≥0∞} (hc : c ≠ 0) (h : c ≤ b * a)
    (ha : a ≠ ∞) (hb : b ≠ ∞) : freeEnergy β a + freeEnergy β b ≤ freeEnergy β c := by
  have hba : b * a ≠ ∞ := ENNReal.mul_ne_top hb ha
  have hba0 : b * a ≠ 0 := fun h0 => hc (le_antisymm (h0 ▸ h) bot_le)
  have ha0 : a.toReal ≠ 0 := (ENNReal.toReal_pos (right_ne_zero_of_mul hba0) ha).ne'
  have hb0 : b.toReal ≠ 0 := (ENNReal.toReal_pos (left_ne_zero_of_mul hba0) hb).ne'
  have hct : c ≠ ∞ := (h.trans_lt (lt_top_iff_ne_top.mpr hba)).ne
  have h1 : Real.log c.toReal ≤ Real.log b.toReal + Real.log a.toReal := by
    rw [← Real.log_mul hb0 ha0, ← ENNReal.toReal_mul]
    exact Real.log_le_log (ENNReal.toReal_pos hc hct) (ENNReal.toReal_mono hba h)
  have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hβ).le
  unfold freeEnergy
  linarith

/-! ### The free-energy shift -/

private lemma matterLaw_prob {S : PFSystem} (hZ0 : S.Zmat β hbar P ≠ 0)
    (hZ : S.Zmat β hbar P ≠ ∞) : IsProbabilityMeasure (S.matterLaw β hbar P) :=
  ⟨by
    rw [PFSystem.matterLaw, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hZ0 hZ⟩

/-- `ΔF_PF = -β⁻¹ ln ⟨e^{-ΔS_eff/ħ}⟩_mat`. -/
private lemma ΔFPF_eq {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) :
    0 < ∫ x, Real.exp (-(S.effectiveAction β hbar P x) / hbar) ∂S.matterLaw β hbar P ∧
      S.ΔFPF β hbar P = -(1 / β) *
        Real.log (∫ x, Real.exp (-(S.effectiveAction β hbar P x) / hbar) ∂S.matterLaw β hbar P) := by
  have hm := BeadSymmetry.measurable_effectiveAction (P := P) hS β hbar
  obtain ⟨hc0, hc⟩ := ZcavFree_ne_zero_ne_top (P := P) S hS hβ hħ
  have h0 : S.ZPF β hbar P ≠ 0 := by
    rw [ZPF_eq_univ]
    exact ZPFOn_ne_zero hS hβ hħ .univ hZ0
  have h1 : S.ZPF β hbar P ≤ S.ZcavFree β hbar P * S.Zmat β hbar P := by
    rw [ZPF_eq_univ]
    exact ZPFOn_le hS hβ hħ .univ
  have htop : S.ZPF β hbar P ≠ ∞ :=
    (h1.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc hZ))).ne
  have h2 := ZPFOn_eq (P := P) hS hβ hħ .univ
  rw [← ZPF_eq_univ, Measure.restrict_univ] at h2
  set W := ∫⁻ x, ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar))
    ∂S.matterMeasure β hbar P with hW
  have hW0 : W ≠ 0 := fun h => h0 (by rw [h2, h, mul_zero])
  have hWt : W ≠ ∞ := fun h => htop (by rw [h2, h, ENNReal.mul_top hc0])
  have h3 : ∫ x, Real.exp (-(S.effectiveAction β hbar P x) / hbar) ∂S.matterLaw β hbar P =
      (S.Zmat β hbar P).toReal⁻¹ * W.toReal := by
    rw [PFSystem.matterLaw, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le)
        (by fun_prop)]
  have hWp := ENNReal.toReal_pos hW0 hWt
  have hZp := ENNReal.toReal_pos hZ0 hZ
  have hcp := ENNReal.toReal_pos hc0 hc
  rw [h3]
  refine ⟨by positivity, ?_⟩
  rw [PFSystem.ΔFPF, freeEnergy, freeEnergy, freeEnergy, h2, ENNReal.toReal_mul,
    Real.log_mul hcp.ne' hWp.ne', Real.log_mul (inv_pos.mpr hZp).ne' hWp.ne', Real.log_inv]
  ring

/-- Jensen bound `ΔF_PF ≤ β⁻¹ ⟨ΔS_eff/ħ⟩_mat`. -/
private lemma ΔFPF_le {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞)
    (hint : Integrable (S.effectiveAction β hbar P) (S.matterLaw β hbar P)) :
    S.ΔFPF β hbar P ≤
      1 / β * ((∫ x, S.effectiveAction β hbar P x ∂S.matterLaw β hbar P) / hbar) := by
  have hprob := matterLaw_prob hZ0 hZ
  have hm := BeadSymmetry.measurable_effectiveAction (P := P) hS β hbar
  obtain ⟨hpos, hΔ⟩ := ΔFPF_eq hS hβ hħ hZ0 hZ
  have h1 : Integrable (fun x => -(S.effectiveAction β hbar P x) / hbar) (S.matterLaw β hbar P) :=
    hint.neg.div_const hbar
  have h2 : Integrable (Real.exp ∘ fun x => -(S.effectiveAction β hbar P x) / hbar)
      (S.matterLaw β hbar P) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_action_le_one hS hβ hħ x)
  have h3 := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) h1 h2
  rw [integral_div, integral_neg] at h3
  have h4 := (Real.le_log_iff_exp_le hpos).mpr h3
  rw [hΔ]
  have h5 := mul_le_mul_of_nonneg_left h4 (one_div_pos.mpr hβ).le
  rw [neg_div, mul_neg] at h5
  linarith

private lemma integrable_effectiveAction {S : PFSystem}
    (hint : ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P)) :
    Integrable (S.effectiveAction β hbar P) (S.matterLaw β hbar P) := by
  unfold PFSystem.effectiveAction
  exact (integrable_finsetSum _ fun k _ => (integrable_finsetSum _ fun n hn =>
    (hint k n (Finset.ne_of_mem_erase hn)).const_mul _).const_mul _).const_mul _

private lemma integral_effectiveAction {S : PFSystem}
    (hint : ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P)) :
    ∫ x, S.effectiveAction β hbar P x ∂S.matterLaw β hbar P =
      β * hbar / 2 * ∑ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P),
        S.beadWeight β hbar P k n * ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P := by
  have h1 : ∀ k, ∀ n ∈ Finset.univ.erase (0 : Fin P),
      Integrable (fun x => S.beadWeight β hbar P k n * ‖S.dipMode P k n x‖ ^ 2)
        (S.matterLaw β hbar P) := fun k n hn =>
    (hint k n (Finset.ne_of_mem_erase hn)).const_mul _
  unfold PFSystem.effectiveAction
  rw [integral_const_mul, integral_finsetSum _ fun k _ =>
    (integrable_finsetSum _ (h1 k)).const_mul _]
  simp_rw [integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (h1 k)]
  simp_rw [integral_const_mul]

/-! ### Integrability under the full path measure -/

/-- The cavity path shifted by the dipole path has first moments under the full path measure. -/
private lemma integrable_shifted {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ : S.Zmat β hbar P ≠ ∞) {A : Fin S.M → Matrix (Fin P) (Fin P) ℝ}
    (hA : BeadSymmetry.Completes S β hbar A) (s : Fin P) (k : Fin S.M) :
    Integrable (fun z => (z.2 + BeadSymmetry.cavShift S A z.1) s k) (S.pfMeasure β hbar P) := by
  have hme := BeadSymmetry.measurable_pfExponent (P := P) hS β hbar
  have hm := BeadSymmetry.measurable_effectiveAction (P := P) hS β hbar
  have hmm := BeadSymmetry.measurable_matterExponent (P := P) hS β hbar
  have hsh := BeadSymmetry.measurable_cavShift hS A
  have hT : MeasurePreserving (fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) =>
      (z.1, z.2 + BeadSymmetry.cavShift S A z.1)) volume volume := by
    refine MeasurePreserving.skew_product (g := fun x q => q + BeadSymmetry.cavShift S A x)
      (MeasurePreserving.id volume) ?_ ?_
    · exact measurable_snd.add (hsh.comp measurable_fst)
    · exact Eventually.of_forall fun x => (measurePreserving_add_right volume _).map_eq
  have h1 : Integrable fun x : Fin P → S.Conf => Real.exp (-S.matterExponent β hbar P x) *
      Real.exp (-(S.effectiveAction β hbar P x) / hbar) := by
    refine (BeadSymmetry.integrable_matter_exp hS hβ hħ hZ).mono' (by fun_prop)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (exp_action_le_one hS hβ hħ x)
  have h2 := hT.integrable_comp_of_integrable
    (h1.mul_prod (BeadSymmetry.integrable_cavity_moment hS hβ hħ s k))
  unfold PFSystem.pfMeasure
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, BeadSymmetry.cavityExponent_dipPath hħ hA,
    ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- Matter observables that are integrable in the bare law are integrable under the full path
measure. -/
private lemma integrable_dip_pf {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M) (t : Fin P)
    (h : Integrable (fun x => S.dip k (x t)) (S.matterLaw β hbar P)) :
    Integrable (fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) => S.dip k (z.1 t))
      (S.pfMeasure β hbar P) := by
  have h1 : Integrable (fun x => S.dip k (x t)) (S.matterMeasure β hbar P) :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hZ) (ENNReal.inv_ne_top.mpr hZ0)).mp h
  have h2 : (S.matterMeasure β hbar P).withDensity (fun x =>
      ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar))) ≤
        S.matterMeasure β hbar P := by
    calc _ ≤ (S.matterMeasure β hbar P).withDensity 1 :=
          withDensity_mono (Eventually.of_forall fun x =>
            ENNReal.ofReal_le_one.mpr (exp_action_le_one hS hβ hħ x))
      _ = _ := withDensity_one
  have h3 : Integrable (fun x => S.dip k (x t)) ((S.pfMeasure β hbar P).map Prod.fst) := by
    rw [bead_matsubara_identity S hS hβ hħ]
    exact (h1.mono_measure h2).smul_measure (ZcavFree_ne_zero_ne_top S hS hβ hħ).2
  exact h3.comp_measurable measurable_fst

omit [NeZero P] in
private lemma measurableSet_polWindow {S : PFSystem} (hS : S.IsPhysical) (K : Finset (Fin S.M))
    (m δ : ℝ) : MeasurableSet (S.polWindow P K m δ) := by
  have := hS.measurable_dip
  unfold PFSystem.polWindow PFSystem.centroidPolarization
  simp_rw [Set.ofPred_forall]
  exact Finset.measurableSet_biInter K fun k _ => measurableSet_le (by fun_prop) measurable_const

/-! ### Theorems -/

/-- `ΔS_eff ≥ 0`, and every weight with `n ≠ 0` lies strictly between 0 and 1, while `w_k(0) = 0`. -/
theorem bead_effectiveAction_nonneg (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) :
    (∀ x, 0 ≤ S.effectiveAction β hbar P x) ∧
      (∀ k, S.beadWeight β hbar P k 0 = 0) ∧
      ∀ k (n : Fin P), n ≠ 0 → 0 < S.beadWeight β hbar P k n ∧ S.beadWeight β hbar P k n < 1 := by
  exact ⟨effectiveAction_nonneg hS hβ hħ, weight_zero S β hbar, fun k n hn =>
    weight_mem hS hβ hħ k hn⟩

/-- The bare fluctuation hypothesis follows from a bound on equal-time dipole fluctuations. If the
dipole has a finite second moment, then
`∑_{n≠0} w_k ⟨|M_k^{(n)}|²⟩ ≤ ⟨M_k²⟩ - ⟨(M_k^{(0)})²⟩ ≤ ⟨M_k²⟩` at any bead `s`. The invariance of
the bare path law under cyclic relabeling of the beads is proved, not assumed. -/
theorem bead_parseval_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M) (s : Fin P)
    (hint : Integrable (fun x => S.dip k (x s) ^ 2) (S.matterLaw β hbar P)) :
    (∀ n, Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P)) ∧
      ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
          ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ≤
        (∫ x, S.dip k (x s) ^ 2 ∂S.matterLaw β hbar P) -
          ∫ x, ((P : ℝ)⁻¹ * ∑ t, S.dip k (x t)) ^ 2 ∂S.matterLaw β hbar P ∧
      (∫ x, S.dip k (x s) ^ 2 ∂S.matterLaw β hbar P) -
          ∫ x, ((P : ℝ)⁻¹ * ∑ t, S.dip k (x t)) ^ 2 ∂S.matterLaw β hbar P ≤
        ∫ x, S.dip k (x s) ^ 2 ∂S.matterLaw β hbar P := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hall : ∀ t, Integrable (fun x => S.dip k (x t) ^ 2) (S.matterLaw β hbar P) := fun t =>
    integrable_bead hS (fun y => S.dip k y ^ 2) s t hint
  have hdom : Integrable (fun x => (P : ℝ)⁻¹ * ∑ t, S.dip k (x t) ^ 2) (S.matterLaw β hbar P) :=
    (integrable_finsetSum _ fun t _ => hall t).const_mul _
  have hmode : ∀ n, Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P) := by
    intro n
    have hm := BeadSymmetry.measurable_dipMode (P := P) hS k n
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sum_dipMode_sq]
    exact Finset.single_le_sum (f := fun n => ‖S.dipMode P k n x‖ ^ 2)
      (fun n _ => sq_nonneg _) (Finset.mem_univ n)
  have hsum : ∑ n, ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P =
      ∫ x, S.dip k (x s) ^ 2 ∂S.matterLaw β hbar P := by
    rw [← integral_finsetSum _ fun n _ => hmode n]
    simp_rw [sum_dipMode_sq]
    rw [integral_const_mul, integral_finsetSum _ fun t _ => hall t,
      Finset.sum_congr rfl fun t _ => integral_bead hS (fun y => S.dip k y ^ 2) s t hint,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hP, one_mul]
  refine ⟨hmode, ?_, sub_le_self _ (integral_nonneg fun x => sq_nonneg _)⟩
  simp_rw [← dipMode_zero_sq]
  rw [← hsum, ← Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin P))]
  refine Finset.sum_le_sum fun n hn => ?_
  exact mul_le_of_le_one_left (integral_nonneg fun x => sq_nonneg _)
    (weight_mem hS hβ hħ k (Finset.ne_of_mem_erase hn)).2.le

/-- **Theorem 3.1(b), Eq. (7), for `P` beads.** Let `Z_mat` be finite and positive, let
`λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, and let the weighted sum of the bare dipole fluctuations over
`n ≠ 0` be at most `C_mat N` for every mode. Then the free-energy shift obeys
`0 ≤ ΔF_PF ≤ ½ C_mat ∑_k α_k ≤ ½ C_mat α_max M`. -/
theorem bead_free_energy_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P))
    (hfluct : ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
      ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ≤ C_mat * S.N) :
    S.ZPF β hbar P ≠ 0 ∧ S.ZPF β hbar P ≠ ∞ ∧
      0 ≤ S.ΔFPF β hbar P ∧
      S.ΔFPF β hbar P ≤ 1 / 2 * ∑ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P),
        S.beadWeight β hbar P k n * ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ∧
      1 / 2 * ∑ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P),
          S.beadWeight β hbar P k n * ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ≤
        C_mat / 2 * ∑ k, α k ∧
      C_mat / 2 * ∑ k, α k ≤ C_mat * α_max / 2 * S.M := by
  have hN : (0 : ℝ) < S.N := Nat.cast_pos.mpr hscal.N_pos
  have hprob := matterLaw_prob hZ0 hZ
  obtain ⟨-, hc⟩ := ZcavFree_ne_zero_ne_top (P := P) S hS hβ hħ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ZPF_eq_univ]
    exact ZPFOn_ne_zero hS hβ hħ .univ hZ0
  · rw [ZPF_eq_univ]
    exact ((ZPFOn_le hS hβ hħ .univ).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc hZ))).ne
  · obtain ⟨hpos, hΔ⟩ := ΔFPF_eq hS hβ hħ hZ0 hZ
    have h1 : ∫ x, Real.exp (-(S.effectiveAction β hbar P x) / hbar) ∂S.matterLaw β hbar P ≤ 1 := by
      calc _ ≤ ∫ _, (1 : ℝ) ∂S.matterLaw β hbar P :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => (Real.exp_pos _).le)
              (integrable_const _) (Eventually.of_forall fun x => exp_action_le_one hS hβ hħ x)
        _ = 1 := by simp
    rw [hΔ, neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hβ).le
      (Real.log_nonpos hpos.le h1))
  · refine (ΔFPF_le hS hβ hħ hZ0 hZ (integrable_effectiveAction hint)).trans (le_of_eq ?_)
    rw [integral_effectiveAction hint]
    field_simp
  · rw [show C_mat / 2 * ∑ k, α k = 1 / 2 * ∑ k, C_mat * α k by rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
    rw [hscal.lam_sq]
    calc _ ≤ α k / S.N * (C_mat * S.N) :=
          mul_le_mul_of_nonneg_left (hfluct k) (div_nonneg (hscal.α_nonneg k) hN.le)
      _ = _ := by field_simp
  · have h1 : ∑ k, α k ≤ S.M * α_max := by
      calc _ ≤ ∑ _k : Fin S.M, α_max := Finset.sum_le_sum fun k _ => hscal.α_le k
        _ = _ := by simp
    rcases Nat.eq_zero_or_pos S.M with hM | hM
    · have h2 : IsEmpty (Fin S.M) := by
        rw [hM]
        infer_instance
      simp [hM, Finset.univ_eq_empty]
    · have h2 : 0 ≤ C_mat * S.N := (Finset.sum_nonneg fun n _ =>
        mul_nonneg (weight_nonneg hS hβ hħ ⟨0, hM⟩ n)
          (integral_nonneg fun x => sq_nonneg _)).trans (hfluct ⟨0, hM⟩)
      have h3 : 0 ≤ C_mat := nonneg_of_mul_nonneg_left h2 hN
      have h4 := mul_le_mul_of_nonneg_left h1 (div_nonneg h3 zero_le_two)
      linarith

/-- **Theorem 3.1(b).** For integrable dipoles, the shifted cavity displacement has mean zero in the
full equilibrium, at every bead and for every mode: `⟨q_k + (λ_k/ω_k) M_k⟩_PF = 0`. -/
theorem bead_shifted_displacement_mean (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M)
    (hint : ∀ s, Integrable (fun x => S.dip k (x s)) (S.matterLaw β hbar P)) (s : Fin P) :
    Integrable (fun z => z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s)) (S.pfLaw β hbar P) ∧
      ∫ z, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s)) ∂S.pfLaw β hbar P = 0 := by
  obtain ⟨A, hA, hcol⟩ := cavityExponent_complete_square (P := P) S hS hβ hħ
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have h0 : S.ZPF β hbar P ≠ 0 := by
    rw [ZPF_eq_univ]
    exact ZPFOn_ne_zero hS hβ hħ .univ hZ0
  have hF : ∀ t, Integrable (fun z => z.2 t k + S.lam k / S.ω k * S.dip k (z.1 t))
      (S.pfLaw β hbar P) := fun t => by
    have h1 := integrable_shifted hS hβ hħ hZ hA t k
    have h2 := fun t => integrable_dip_pf hS hβ hħ hZ0 hZ k t (hint t)
    have h3 := (h1.sub (integrable_finsetSum Finset.univ fun r _ => (h2 r).const_mul (A k t r))).add
      ((h2 t).const_mul (S.lam k / S.ω k))
    refine Integrable.smul_measure (h3.congr (Eventually.of_forall fun z => ?_))
      (ENNReal.inv_ne_top.mpr h0)
    simp [BeadSymmetry.cavShift, PFSystem.dipPath]
  refine ⟨hF s, ?_⟩
  -- every bead has the same mean
  have hsame : ∀ t, ∫ z, (z.2 t k + S.lam k / S.ω k * S.dip k (z.1 t)) ∂S.pfLaw β hbar P =
      ∫ z, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s)) ∂S.pfLaw β hbar P := fun t => by
    have h1 := integral_comp_symm (BeadSymmetry.pfLaw_shift hS β hbar (t - s))
      (hF s).aestronglyMeasurable
    simpa [BeadSymmetry.shift] using h1
  -- the sum over the beads is odd under the reflection of the cavity path
  have hrefl : MeasurePreserving (BeadSymmetry.reflect S A) (S.pfLaw β hbar P)
      (S.pfLaw β hbar P) := (BeadSymmetry.pfMeasure_reflect hS hħ hA).smul_measure _
  have hodd := integral_comp_symm hrefl
    (integrable_finsetSum Finset.univ fun t _ => hF t).aestronglyMeasurable
  have hneg : ∀ z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ),
      ∑ t, ((BeadSymmetry.reflect S A z).2 t k +
        S.lam k / S.ω k * S.dip k ((BeadSymmetry.reflect S A z).1 t)) =
      -∑ t, (z.2 t k + S.lam k / S.ω k * S.dip k (z.1 t)) := fun z => by
    have h1 : ∑ t, BeadSymmetry.cavShift S A z.1 t k =
        S.lam k / S.ω k * ∑ t, S.dip k (z.1 t) := by
      unfold BeadSymmetry.cavShift PFSystem.dipPath
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_mul, hcol]
    simp only [BeadSymmetry.reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1]
    ring
  simp_rw [hneg] at hodd
  rw [integral_neg, integral_finsetSum _ fun t _ => hF t, Finset.sum_congr rfl fun t _ => hsame t,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hodd
  exact (mul_eq_zero.mp (self_eq_neg.mp hodd.symm)).resolve_left hP

/-- **Theorem 3.1(b).** Conditioned on any measurable event of matter paths with positive bare weight,
in particular on such a window of centroid polarizations, the cavity raises the free energy:
`F_PF(E) ≥ F_mat(E) + F_{cav,free}`. The first inequality holds for every measurable event. So the
unnormalized measure `E ↦ Z_PF(E) / Z_{cav,free}` is at most the bare measure `E ↦ Z_mat(E)`. If the
centroid polarization has densities for these two measures with respect to one common reference
measure, the first density is at most the second at almost every value `m` for that measure. That
such densities exist is neither assumed nor proved here. The two normalized laws need not be
ordered, because the division by the total weight can raise the probability of an event. -/
theorem bead_conditioned_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ : S.Zmat β hbar P ≠ ∞) (E : Set (Fin P → S.Conf)) (hE : MeasurableSet E) :
    S.ZPFOn β hbar P E ≤ S.ZcavFree β hbar P * S.ZmatOn β hbar P E ∧
      (S.ZmatOn β hbar P E ≠ 0 → S.ZPFOn β hbar P E ≠ 0 ∧
        freeEnergy β (S.ZmatOn β hbar P E) + freeEnergy β (S.ZcavFree β hbar P) ≤
          freeEnergy β (S.ZPFOn β hbar P E)) := by
  refine ⟨ZPFOn_le hS hβ hħ hE, fun hE0 => ?_⟩
  have h1 := ZPFOn_ne_zero hS hβ hħ hE hE0
  exact ⟨h1, freeEnergy_add_le hβ h1 (ZPFOn_le hS hβ hħ hE) (ZmatOn_ne_top hZ E)
    (ZcavFree_ne_zero_ne_top S hS hβ hħ).2⟩

/-- **Theorem 3.1(b), first inequality of Eq. (8), for `P` beads.** The unconditioned free energy
`F_PF` is compared with the free energy of an event `E` of positive bare weight, for example a
window of the centroid polarization. The hypotheses are those of `bead_free_energy_bound`:
`λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, and the bound `C_mat N` on the weighted bare dipole
fluctuations of every mode. No fluctuation bound for the conditioned ensemble is used. -/
theorem bead_condensation_inequality (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖S.dipMode P k n x‖ ^ 2) (S.matterLaw β hbar P))
    (hfluct : ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
      ∫ x, ‖S.dipMode P k n x‖ ^ 2 ∂S.matterLaw β hbar P ≤ C_mat * S.N)
    (E : Set (Fin P → S.Conf)) (hE : MeasurableSet E) (hE0 : S.ZmatOn β hbar P E ≠ 0) :
    (freeEnergy β (S.ZmatOn β hbar P E) - freeEnergy β (S.Zmat β hbar P)) / S.N -
        C_mat * (∑ k, α k) / (2 * S.N) ≤
      (freeEnergy β (S.ZmatOn β hbar P E) - freeEnergy β (S.Zmat β hbar P)) / S.N -
        S.ΔFPF β hbar P / S.N ∧
    (freeEnergy β (S.ZmatOn β hbar P E) - freeEnergy β (S.Zmat β hbar P)) / S.N -
        S.ΔFPF β hbar P / S.N ≤
      (freeEnergy β (S.ZPFOn β hbar P E) - freeEnergy β (S.ZPF β hbar P)) / S.N := by
  have hN : (0 : ℝ) < S.N := Nat.cast_pos.mpr hscal.N_pos
  obtain ⟨-, -, -, h1, h2, -⟩ := bead_free_energy_bound S hS hβ hħ hZ0 hZ hscal hint hfluct
  have h3 := ((bead_conditioned_bound S hS hβ hħ hZ E hE).2 hE0).2
  constructor
  · have h4 : C_mat * (∑ k, α k) / (2 * S.N) = C_mat / 2 * (∑ k, α k) / S.N := by
      field_simp
    rw [h4]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (h1.trans h2) hN.le) _
  · rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hN.le
    unfold PFSystem.ΔFPF
    linarith

private lemma BeadCondensationFamily.sum_alpha_le {C_mat α_max c0 : ℝ} {𝓜 : Set ℝ}
    (F : BeadCondensationFamily C_mat α_max c0 𝓜) (n : ℕ) :
    C_mat / 2 * ∑ k, F.α n k ≤ C_mat * α_max / 2 * (F.S n).M :=
  (bead_free_energy_bound (F.S n) (F.physical n) (F.β_pos n) (F.hbar_pos n) (F.Zmat_ne_zero n)
    (F.Zmat_ne_top n) (F.scaling n) (F.integrable n) (F.fluct n)).2.2.2.2.2

/-- Member by member lower bound: `c₀ m² - ε_n - C_mat ∑_k α_k / (2N) ≤ [F_PF(m) - F_PF]/N`. -/
private lemma BeadCondensationFamily.le_excess {C_mat α_max c0 : ℝ} {𝓜 : Set ℝ}
    (F : BeadCondensationFamily C_mat α_max c0 𝓜) (n : ℕ) {m : ℝ} (hm : m ∈ 𝓜)
    (hE0 : (F.S n).ZmatOn (F.β n) (F.hbar n) (F.P n)
      ((F.S n).polWindow (F.P n) (F.K n) m (F.δ n)) ≠ 0) :
    c0 * m ^ 2 - F.ε n - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) ≤ F.excess n m := by
  have h1 := F.basin n m hm hE0
  have h2 := bead_condensation_inequality (F.S n) (F.physical n) (F.β_pos n) (F.hbar_pos n)
    (F.Zmat_ne_zero n) (F.Zmat_ne_top n) (F.scaling n) (F.integrable n) (F.fluct n) _
    (measurableSet_polWindow (F.physical n) _ _ _) hE0
  have h3 := h2.1.trans h2.2
  unfold BeadCondensationFamily.excess
  linarith

/-- **Theorem 3.1(b), Eq. (8): condensation no-go for `M = o(N)`, `P` beads.** Three hypotheses are
fields of `F`, with the same constants along the whole sequence: `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`, the bound `C_mat N` on the weighted bare dipole fluctuations of every mode, and
the bare basin over `𝓜` with an error `ε_n → 0`. Let `c₀ > 0` and `|m| ≥ m₀ > 0` for all `m ∈ 𝓜`.
Then for large `N` and every `m ∈ 𝓜` whose centroid window has positive bare weight,
`[F_PF(m) - F_PF]/N ≥ c₀ m² - ½ C_mat α_max M/N - ε_n > 0`. This is uniform over `𝓜`, so it covers
moving minima, and the temperature may change along the sequence. For a fixed `m ≠ 0` take
`𝓜 = {m}`. -/
theorem bead_condensation_nogo {C_mat α_max c0 m0 : ℝ} {𝓜 : Set ℝ}
    (F : BeadCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm0 : 0 < m0)
    (h𝓜 : ∀ m ∈ 𝓜, m0 ≤ |m|)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds 0)) :
    ∀ᶠ n in atTop, ∀ m ∈ 𝓜, (F.S n).ZmatOn (F.β n) (F.hbar n) (F.P n)
      ((F.S n).polWindow (F.P n) (F.K n) m (F.δ n)) ≠ 0 →
        c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n := by
  have h1 : Tendsto (fun n => F.ε n + C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N)) atTop
      (nhds (0 + C_mat * α_max / 2 * 0)) := F.tendsto_ε.add (hM.const_mul _)
  have h2 : 0 + C_mat * α_max / 2 * 0 < c0 * m0 ^ 2 := by
    rw [mul_zero, add_zero]
    positivity
  filter_upwards [h1.eventually_lt_const h2] with n hn m hm hE0
  have h3 := F.le_excess n hm hE0
  have hN : (0 : ℝ) < (F.S n).N := Nat.cast_pos.mpr (F.scaling n).N_pos
  have h5 : C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) ≤
      C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) := by
    rw [show C_mat * (∑ k, F.α n k) / (2 * ((F.S n).N : ℝ)) =
      C_mat / 2 * (∑ k, F.α n k) / (F.S n).N by field_simp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (F.sum_alpha_le n) hN.le
  have h6 : c0 * m0 ^ 2 ≤ c0 * m ^ 2 := by
    rw [← sq_abs m]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le (h𝓜 m hm) 2) hc0.le
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 3.1(b): fixed mode density, `P` beads.** Three hypotheses are fields of `F`, with the
same constants along the whole sequence: `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, the bound `C_mat N`
on the weighted bare dipole fluctuations of every mode, and the bare basin over `𝓜` with an error
`ε_n → 0`. Let `c₀ > 0`, `M/N → η > 0` and `(∑_k α_k)/M → ᾱ`, and let `m ∈ 𝓜` with
`|m| > √(C_mat ᾱ η / (2 c₀))`. For large `N`, if the centroid window at `m` has positive bare
weight, `[F_PF(m) - F_PF]/N ≥ c₀ m² - C_mat ∑_k α_k/(2N) - ε_n > 0`. By the hypotheses this lower
bound tends to `c₀ m² - ½ C_mat ᾱ η > 0`. -/
theorem bead_condensation_fixed_density {C_mat α_max c0 η αbar m : ℝ} {𝓜 : Set ℝ}
    (F : BeadCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm𝓜 : m ∈ 𝓜) (hη : 0 < η)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds η))
    (hα : Tendsto (fun n => (∑ k, F.α n k) / ((F.S n).M : ℝ)) atTop (nhds αbar))
    (hm : Real.sqrt (C_mat * αbar * η / (2 * c0)) < |m|) :
    ∀ᶠ n in atTop, (F.S n).ZmatOn (F.β n) (F.hbar n) (F.P n)
      ((F.S n).polWindow (F.P n) (F.K n) m (F.δ n)) ≠ 0 →
        c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n := by
  have h1 : Tendsto (fun n => F.ε n + C_mat / 2 * ((∑ k, F.α n k) / ((F.S n).M : ℝ) *
      (((F.S n).M : ℝ) / (F.S n).N))) atTop (nhds (0 + C_mat / 2 * (αbar * η))) :=
    F.tendsto_ε.add ((hα.mul hM).const_mul _)
  have h2 : 0 + C_mat / 2 * (αbar * η) < c0 * m ^ 2 := by
    have h3 := Real.lt_sq_of_sqrt_lt hm
    rw [sq_abs, div_lt_iff₀ (by positivity)] at h3
    linarith
  filter_upwards [h1.eventually_lt_const h2] with n hn hE0
  have h3 := F.le_excess n hm𝓜 hE0
  have h4 : C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) = C_mat / 2 * ((∑ k, F.α n k) /
      ((F.S n).M : ℝ) * (((F.S n).M : ℝ) / (F.S n).N)) := by
    rcases Nat.eq_zero_or_pos (F.S n).M with h5 | h5
    · have h6 : IsEmpty (Fin (F.S n).M) := by
        rw [h5]
        infer_instance
      simp [Finset.univ_eq_empty]
    · have h6 : ((F.S n).M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h5.ne'
      field_simp
  exact ⟨by linarith, by linarith⟩

end OpticalCavityChemistryParadox
