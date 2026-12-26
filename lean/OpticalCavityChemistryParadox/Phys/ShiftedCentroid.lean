-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.System

import OpticalCavityChemistryParadox.Phys.BeadPartition.Fourier
import OpticalCavityChemistryParadox.Phys.BeadEquilibrium
import OpticalCavityChemistryParadox.Phys.BeadEquilibrium.Symmetry
import OpticalCavityChemistryParadox.Proofs.Escape
import Mathlib

@[expose] public section

/-! # Section 4.3: the centroid of the shifted cavity displacement is Gaussian

A common translation of all beads of one cavity mode changes the exponent of the full path measure only through the centroid of
the shifted displacement `q_k + (λ_k/ω_k) M_k`. So this centroid has the Gaussian law with variance `1/(β ω_k²)`, for every number
of beads and every matter potential with a finite and positive bare partition function. A cavity without dipole
self-energy is the case of the potential `V - ∑_k λ_k² M_k² / 2`. -/

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### The exponent under a common translation of one mode -/

/-- Centroid of the shifted cavity displacement of mode `k`. -/
private noncomputable def shiftedCentroid (S : PFSystem) (k : Fin S.M)
    (z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) : ℝ :=
  (P : ℝ)⁻¹ * ∑ s, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s))

/-- Common translation of all beads of mode `k` by `t`. -/
private noncomputable def translate (S : PFSystem) (k : Fin S.M) (t : ℝ)
    (z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) :
    (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) :=
  (z.1, z.2 + fun _ j => if j = k then t else 0)

private lemma dft_const (t : ℝ) (n : Fin P) :
    dftCoeff (fun _ : Fin P => t) n = if n = 0 then (t : ℂ) else 0 := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [BeadFourier.dft_eq, ← Finset.sum_mul, BeadFourier.sum_chi]
  split_ifs
  · rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  · rw [zero_mul, mul_zero]

private lemma dft_index_zero (f : Fin P → ℝ) :
    dftCoeff f 0 = (((P : ℝ)⁻¹ * ∑ s, f s : ℝ) : ℂ) := by
  rw [BeadFourier.dft_eq]
  simp only [BeadFourier.chi_zero_left, one_mul]
  push_cast
  rfl

/-- The action of the zero mode is a square of the shifted displacement. -/
private lemma action_zero_mode (hħ : hbar ≠ 0) {w : ℝ} (hw : w ≠ 0) (β γ lam Q M : ℝ) :
    cavityMatsubaraAction β hbar w γ lam 0 (Q : ℂ) (M : ℂ) / hbar =
      β * w ^ 2 / 2 * (Q + lam / w * M) ^ 2 := by
  have h1 : (star (Q : ℂ) * (M : ℂ)).re = Q * M := by simp
  unfold cavityMatsubaraAction
  rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  field_simp
  ring

/-- A common translation of mode `k` changes the cavity exponent only through the shifted centroid. -/
private lemma cavityExponent_translate {S : PFSystem} (hS : S.IsPhysical) (hħ : 0 < hbar)
    (k : Fin S.M) (t : ℝ) (D q : Fin P → Fin S.M → ℝ) :
    S.cavityExponent β hbar P D (q + fun _ j => if j = k then t else 0) =
      S.cavityExponent β hbar P D q + β * S.ω k ^ 2 *
        (t * ((P : ℝ)⁻¹ * ∑ s, (q s k + S.lam k / S.ω k * D s k)) + t ^ 2 / 2) := by
  set X : ℝ := β * S.ω k ^ 2 *
    (t * ((P : ℝ)⁻¹ * ∑ s, (q s k + S.lam k / S.ω k * D s k)) + t ^ 2 / 2) with hX
  have hdft : ∀ (j : Fin S.M) (n : Fin P),
      dftCoeff (fun s => (q + fun _ j => if j = k then t else 0 : Fin P → Fin S.M → ℝ) s j) n =
        dftCoeff (fun s => q s j) n +
          if n = 0 then (((if j = k then t else 0 : ℝ)) : ℂ) else 0 := fun j n => by
    rw [← dft_const, ← BeadFourier.dft_add]
    rfl
  have key : ∀ (j : Fin S.M) (n : Fin P),
      cavityMatsubaraAction β hbar (S.ω j) (S.γhat j (ringPolymerFreq P β hbar n)) (S.lam j)
          (ringPolymerFreq P β hbar n)
          (dftCoeff (fun s => (q + fun _ j => if j = k then t else 0 : Fin P → Fin S.M → ℝ) s j) n)
          (dftCoeff (fun s => D s j) n) / hbar =
        cavityMatsubaraAction β hbar (S.ω j) (S.γhat j (ringPolymerFreq P β hbar n)) (S.lam j)
          (ringPolymerFreq P β hbar n) (dftCoeff (fun s => q s j) n)
          (dftCoeff (fun s => D s j) n) / hbar +
        if n = 0 then (if j = k then X else 0) else 0 := fun j n => by
    rw [hdft]
    by_cases hn : n = 0
    · subst hn
      by_cases hj : j = k
      · subst hj
        simp only [ite_true]
        rw [BeadFourier.freq_zero, dft_index_zero, dft_index_zero, ← Complex.ofReal_add,
          action_zero_mode hħ.ne' (hS.ω_pos j).ne', action_zero_mode hħ.ne' (hS.ω_pos j).ne', hX,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      · simp [hj]
    · simp [hn]
  unfold PFSystem.cavityExponent
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma shiftedCentroid_translate (S : PFSystem) (k : Fin S.M) (t : ℝ)
    (z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) :
    shiftedCentroid S k (translate S k t z) = t + shiftedCentroid S k z := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have h1 : ∀ s, (translate S k t z).2 s k + S.lam k / S.ω k * S.dip k ((translate S k t z).1 s) =
      t + (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s)) := fun s => by
    simp only [translate, Pi.add_apply, ite_true]
    ring
  unfold shiftedCentroid
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, inv_mul_cancel₀ hP, one_mul]

omit [NeZero P] in
private lemma measurable_shiftedCentroid {S : PFSystem} (hS : S.IsPhysical) (k : Fin S.M) :
    Measurable (shiftedCentroid (P := P) S k) := by
  have := hS.measurable_dip k
  unfold shiftedCentroid
  fun_prop

/-! ### The tilted path measure is invariant under the translation -/

/-- The factor that cancels the Gaussian weight of the centroid. -/
private noncomputable def tilt (S : PFSystem) (β : ℝ) (k : Fin S.M)
    (z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (β * S.ω k ^ 2 / 2 * shiftedCentroid S k z ^ 2))

omit [NeZero P] in
private lemma measurable_tilt {S : PFSystem} (hS : S.IsPhysical) (β : ℝ) (k : Fin S.M) :
    Measurable (tilt (P := P) S β k) := by
  have := measurable_shiftedCentroid (P := P) hS k
  unfold tilt
  fun_prop

private lemma translate_measurePreserving {S : PFSystem} (hS : S.IsPhysical) (hħ : 0 < hbar)
    (k : Fin S.M) (t : ℝ) :
    MeasurePreserving (translate S k t) ((S.pfMeasure β hbar P).withDensity (tilt S β k))
      ((S.pfMeasure β hbar P).withDensity (tilt S β k)) := by
  have h1 := BeadSymmetry.measurable_pfExponent (P := P) hS β hbar
  have h2 := measurable_tilt (P := P) hS β k
  have h3 : MeasurePreserving (translate (P := P) S k t) volume volume := by
    refine MeasurePreserving.skew_product
      (g := fun (_ : Fin P → S.Conf) (q : Fin P → Fin S.M → ℝ) =>
        q + fun _ j => if j = k then t else 0) (MeasurePreserving.id volume) ?_ ?_
    · exact measurable_snd.add measurable_const
    · exact Eventually.of_forall fun x => (measurePreserving_add_right volume _).map_eq
  have h4 : Measurable fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) => ENNReal.ofReal
      (Real.exp (-(S.matterExponent β hbar P z.1 +
        S.cavityExponent β hbar P (S.dipPath P z.1) z.2))) := by fun_prop
  unfold PFSystem.pfMeasure
  rw [withDensity_smul_measure, ← withDensity_mul _ h4 h2]
  refine BeadSymmetry.measurePreserving_withDensity h3 (h4.mul h2) (fun z => ?_) _
  have h5 := cavityExponent_translate (β := β) hS hħ k t (S.dipPath P z.1) z.2
  have h6 : (P : ℝ)⁻¹ * ∑ s, (z.2 s k + S.lam k / S.ω k * S.dipPath P z.1 s k) =
      shiftedCentroid S k z := rfl
  rw [h6] at h5
  simp only [Pi.mul_apply, tilt]
  rw [shiftedCentroid_translate, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [translate]
  rw [h5]
  ring

/-! ### The partition function -/

private lemma exp_action_le_one {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (x : Fin P → S.Conf) :
    ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar)) ≤ 1 := by
  have h1 := (bead_effectiveAction_nonneg S hS hβ hħ).1 x
  rw [neg_div]
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma ZPF_ne {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) :
    S.ZPF β hbar P ≠ 0 ∧ S.ZPF β hbar P ≠ ∞ := by
  have hm := BeadSymmetry.measurable_effectiveAction (P := P) hS β hbar
  obtain ⟨hc0, hc⟩ := ZcavFree_ne_zero_ne_top (P := P) S hS hβ hħ
  have h := congrArg (fun μ => μ Set.univ) (bead_matsubara_identity (P := P) S hS hβ hħ)
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
    Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul] at h
  rw [PFSystem.ZPF, h]
  constructor
  · refine mul_ne_zero hc0 fun h0 => hZ0 ?_
    rw [lintegral_eq_zero_iff (by fun_prop)] at h0
    rw [PFSystem.Zmat, Measure.measure_univ_eq_zero, ← ae_eq_bot,
      ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [h0] with x hx
    simp [Real.exp_pos, not_le.mpr] at hx
  · refine ENNReal.mul_ne_top hc (ne_top_of_le_ne_top hZ ?_)
    calc _ ≤ ∫⁻ _, 1 ∂S.matterMeasure β hbar P := lintegral_mono fun x => exp_action_le_one hS hβ hħ x
      _ = S.Zmat β hbar P := lintegral_one

/-! ### The law of the centroid -/

/-- The unnormalized law of the shifted centroid is a multiple of `e^{-β ω² y² / 2} dy`. -/
private lemma centroid_law {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZPF : S.ZPF β hbar P ≠ ∞) (k : Fin S.M) :
    ∃ b : ℝ≥0∞, ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (shiftedCentroid S k z) ∂S.pfMeasure β hbar P =
        b * ∫⁻ y, f y * ENNReal.ofReal (Real.exp (-(β * S.ω k ^ 2 / 2) * y ^ 2)) := by
  have hc := measurable_shiftedCentroid (P := P) hS k
  have hg := measurable_tilt (P := P) hS β k
  have hw := hS.ω_pos k
  set μ := (S.pfMeasure β hbar P).withDensity (tilt S β k) with hμ
  set m := μ.map (shiftedCentroid S k) with hm
  have hinv : m.IsAddLeftInvariant := ⟨fun t => by
    have h1 : (fun y => t + y) ∘ shiftedCentroid (P := P) S k =
        shiftedCentroid S k ∘ translate S k t :=
      funext fun z => (shiftedCentroid_translate S k t z).symm
    have h2 := translate_measurePreserving (β := β) (P := P) hS hħ k t
    rw [hm, Measure.map_map (measurable_const_add t) hc, h1, ← Measure.map_map hc h2.measurable,
      h2.map_eq]⟩
  have hfin : IsFiniteMeasureOnCompacts m := ⟨fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    have hKm := hc hK.measurableSet
    rw [hm, Measure.map_apply hc hK.measurableSet, hμ, withDensity_apply _ hKm]
    calc ∫⁻ z in shiftedCentroid S k ⁻¹' K, tilt S β k z ∂S.pfMeasure β hbar P
        ≤ ∫⁻ _ in shiftedCentroid S k ⁻¹' K, ENNReal.ofReal (Real.exp (β * S.ω k ^ 2 / 2 * r ^ 2))
            ∂S.pfMeasure β hbar P := by
          refine setLIntegral_mono measurable_const fun z hz => ?_
          have h1 : |shiftedCentroid S k z| ≤ r := by
            simpa [Real.norm_eq_abs] using hr hz
          have h2 : shiftedCentroid S k z ^ 2 ≤ r ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          unfold tilt
          gcongr
      _ = ENNReal.ofReal (Real.exp (β * S.ω k ^ 2 / 2 * r ^ 2)) *
            S.pfMeasure β hbar P (shiftedCentroid S k ⁻¹' K) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_mono (Set.subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr hZPF))⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0∞, m = b • (volume : Measure ℝ) :=
    ⟨(Measure.addHaarScalarFactor m volume : ℝ≥0∞), Measure.isAddLeftInvariant_eq_smul m volume⟩
  refine ⟨b, fun f hf => ?_⟩
  have hG : Measurable fun y : ℝ =>
      f y * ENNReal.ofReal (Real.exp (-(β * S.ω k ^ 2 / 2) * y ^ 2)) := by fun_prop
  have hGc : Measurable fun z => f (shiftedCentroid (P := P) S k z) *
      ENNReal.ofReal (Real.exp (-(β * S.ω k ^ 2 / 2) * shiftedCentroid S k z ^ 2)) := hG.comp hc
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← hb, hm, lintegral_map hG hc, hμ,
    lintegral_withDensity_eq_lintegral_mul _ hg hGc]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, tilt]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]

/-- The first absolute moment of the Gaussian weight as a lower integral. -/
private lemma lintegral_abs_gaussian (hβ : 0 < β) {w : ℝ} (hw : 0 < w) :
    ∫⁻ y : ℝ, ENNReal.ofReal |y| * ENNReal.ofReal (Real.exp (-(β * w ^ 2 / 2) * y ^ 2)) =
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) / (w * Real.sqrt β)) *
        ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(β * w ^ 2 / 2) * y ^ 2)) := by
  have hb : 0 < β * w ^ 2 / 2 := by positivity
  have hpos : 0 < ∫ y : ℝ, Real.exp (-(β * w ^ 2 / 2) * y ^ 2) := by
    rw [integral_gaussian]
    positivity
  have hval := (div_eq_iff hpos.ne').1 (Proofs.sec4_3_shifted_field_reverse_triangle.{0}.1 β w hβ hw)
  have hint : Integrable fun y : ℝ => |y| * Real.exp (-(β * w ^ 2 / 2) * y ^ 2) := by
    refine (integrable_mul_exp_neg_mul_sq hb).abs.congr (Eventually.of_forall fun y => ?_)
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity), ← hval, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  exact lintegral_congr fun y => (ENNReal.ofReal_mul (abs_nonneg y)).symm

/-- Matter observables that are integrable in the bare law are integrable in the full equilibrium. -/
private lemma integrable_pfLaw_of_matterLaw {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞)
    {f : (Fin P → S.Conf) → ℝ} (h : Integrable f (S.matterLaw β hbar P)) :
    Integrable (fun z => f z.1) (S.pfLaw β hbar P) := by
  have h1 : Integrable f (S.matterMeasure β hbar P) :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hZ) (ENNReal.inv_ne_top.mpr hZ0)).mp h
  have h2 : (S.matterMeasure β hbar P).withDensity (fun x =>
      ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar))) ≤
        S.matterMeasure β hbar P := by
    calc _ ≤ (S.matterMeasure β hbar P).withDensity 1 :=
          withDensity_mono (Eventually.of_forall fun x => exp_action_le_one hS hβ hħ x)
      _ = _ := withDensity_one
  have h3 : Integrable f ((S.pfMeasure β hbar P).map Prod.fst) := by
    rw [bead_matsubara_identity S hS hβ hħ]
    exact (h1.mono_measure h2).smul_measure (ZcavFree_ne_zero_ne_top S hS hβ hħ).2
  exact (h3.comp_measurable measurable_fst).smul_measure
    (ENNReal.inv_ne_top.mpr (ZPF_ne hS hβ hħ hZ0 hZ).1)

/-! ### Theorems -/

/-- **Section 4.3, first absolute moment.** In the full equilibrium of `P` beads the centroid of the shifted cavity displacement
`q_k + (λ_k/ω_k) M_k` has the first absolute moment `√(2/π) / (ω_k √β)` of its Gaussian law. -/
theorem bead_shifted_centroid_first_moment (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M) :
    Integrable (fun z => |(P : ℝ)⁻¹ * ∑ s, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s))|) (S.pfLaw β hbar P) ∧
      ∫ z, |(P : ℝ)⁻¹ * ∑ s, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s))| ∂S.pfLaw β hbar P =
        Real.sqrt (2 / Real.pi) / (S.ω k * Real.sqrt β) := by
  change Integrable (fun z => |shiftedCentroid S k z|) (S.pfLaw β hbar P) ∧
    ∫ z, |shiftedCentroid S k z| ∂S.pfLaw β hbar P = _
  obtain ⟨hP0, hP⟩ := ZPF_ne hS hβ hħ hZ0 hZ
  have hw := hS.ω_pos k
  have hc := (measurable_shiftedCentroid (P := P) hS k).abs
  obtain ⟨b, hb⟩ := centroid_law hS hβ hħ hP k
  have hone := hb (fun _ => 1) measurable_const
  simp only [lintegral_one, one_mul] at hone
  rw [PFSystem.ZPF] at hP0 hP
  have hlin : ∫⁻ z, ENNReal.ofReal |shiftedCentroid S k z| ∂S.pfLaw β hbar P =
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) / (S.ω k * Real.sqrt β)) := by
    have h1 := hb (fun y => ENNReal.ofReal |y|) (by fun_prop)
    rw [lintegral_abs_gaussian hβ hw, mul_left_comm, ← hone] at h1
    rw [PFSystem.pfLaw, lintegral_smul_measure, smul_eq_mul, h1, mul_left_comm, PFSystem.ZPF,
      ENNReal.inv_mul_cancel hP0 hP, mul_one]
  have hnn : 0 ≤ᵐ[S.pfLaw β hbar P] fun z => |shiftedCentroid S k z| :=
    Eventually.of_forall fun z => abs_nonneg _
  constructor
  · refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hlin]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hc.aestronglyMeasurable, hlin,
      ENNReal.toReal_ofReal (by positivity)]

/-- **Section 4.3, reverse triangle bound in equilibrium.** Let `λ_k = Ω_R/√N`, let `m_c` be the mean of `|q̄_k|/√N` and `m_D` the
mean of the absolute centroid polarization per molecule, both in the full equilibrium of `P` beads. If the dipoles are integrable,
then `|m_c - (Ω_R/ω_k) m_D| ≤ √(2/π) / (ω_k √(β N))`. Without dipole self-energy, `hZ` and `hint` refer to the changed potential,
not to the bare matter. -/
theorem bead_shifted_field_reverse_triangle (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (k : Fin S.M)
    (hint : ∀ s, Integrable (fun x => S.dip k (x s)) (S.matterLaw β hbar P))
    (hN : 0 < S.N) {ΩR : ℝ} (hΩ : 0 ≤ ΩR) (hlam : S.lam k = ΩR / Real.sqrt (S.N : ℝ)) :
    |(∫ z, |(P : ℝ)⁻¹ * ∑ s, z.2 s k| ∂S.pfLaw β hbar P) / Real.sqrt (S.N : ℝ) -
        ΩR / S.ω k * ∫ z, |S.centroidPolarization P k z.1| ∂S.pfLaw β hbar P| ≤
      Real.sqrt (2 / Real.pi) / (S.ω k * Real.sqrt (β * (S.N : ℝ))) := by
  obtain ⟨hmom, hval⟩ := bead_shifted_centroid_first_moment (P := P) S hS hβ hħ hZ0 hZ k
  have hw := hS.ω_pos k
  have ha : S.lam k / S.ω k = ΩR / (S.ω k * Real.sqrt (S.N : ℝ)) := by
    rw [hlam, div_div, mul_comm]
  have hsplit : ∀ z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ),
      (P : ℝ)⁻¹ * ∑ s, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s)) =
        (P : ℝ)⁻¹ * ∑ s, z.2 s k +
          ΩR / (S.ω k * Real.sqrt (S.N : ℝ)) * ((P : ℝ)⁻¹ * ∑ s, S.dip k (z.1 s)) := fun z => by
    rw [← ha, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hDmat : Integrable (fun x : Fin P → S.Conf => (P : ℝ)⁻¹ * ∑ s, S.dip k (x s))
      (S.matterLaw β hbar P) :=
    (integrable_finsetSum Finset.univ fun s _ => hint s).const_mul _
  have hD : Integrable (fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) =>
      (P : ℝ)⁻¹ * ∑ s, S.dip k (z.1 s)) (S.pfLaw β hbar P) :=
    integrable_pfLaw_of_matterLaw (f := fun x : Fin P → S.Conf => (P : ℝ)⁻¹ * ∑ s, S.dip k (x s))
      hS hβ hħ hZ0 hZ hDmat
  have hcen : Integrable (fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) =>
      (P : ℝ)⁻¹ * ∑ s, (z.2 s k + S.lam k / S.ω k * S.dip k (z.1 s))) (S.pfLaw β hbar P) :=
    (integrable_norm_iff (measurable_shiftedCentroid hS k).aestronglyMeasurable).1 hmom
  simp only [hsplit] at hmom hval hcen
  have hq : Integrable (fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) =>
      (P : ℝ)⁻¹ * ∑ s, z.2 s k) (S.pfLaw β hbar P) := by
    refine (hcen.sub (hD.const_mul (ΩR / (S.ω k * Real.sqrt (S.N : ℝ))))).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, add_sub_cancel_right]
  have hpol : ∫ z, |S.centroidPolarization P k z.1| ∂S.pfLaw β hbar P =
      (∫ z, |(P : ℝ)⁻¹ * ∑ s, S.dip k (z.1 s)| ∂S.pfLaw β hbar P) / (S.N : ℝ) := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [PFSystem.centroidPolarization, abs_div, Nat.abs_cast]
  rw [hpol]
  exact Proofs.sec4_3_shifted_field_reverse_triangle.2 (S.pfLaw β hbar P) S.N β (S.ω k) ΩR
    (fun z => (P : ℝ)⁻¹ * ∑ s, z.2 s k) (fun z => (P : ℝ)⁻¹ * ∑ s, S.dip k (z.1 s))
    hN hβ hw hΩ hq.abs hD.abs hmom hval

end OpticalCavityChemistryParadox
