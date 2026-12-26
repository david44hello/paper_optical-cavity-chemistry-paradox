-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.System

import OpticalCavityChemistryParadox.Phys.BeadPartition.Fourier
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### One Matsubara mode -/

/-- Completing the square in one complex Matsubara mode. -/
private lemma mode_square (hħ : hbar ≠ 0) {ω γ ν : ℝ} (hA : 0 < ν ^ 2 + |ν| * γ + ω ^ 2)
    (β lam : ℝ) (z w : ℂ) :
    cavityMatsubaraAction β hbar ω γ lam ν z w / hbar =
      β / 2 * (ν ^ 2 + |ν| * γ + ω ^ 2) *
          ‖z + ((ω * lam / (ν ^ 2 + |ν| * γ + ω ^ 2) : ℝ) : ℂ) * w‖ ^ 2 +
        β / 2 * (lam ^ 2 * (matsubaraWeight ω γ ν * ‖w‖ ^ 2)) := by
  have hw : matsubaraWeight ω γ ν =
      (ν ^ 2 + |ν| * γ + ω ^ 2 - ω ^ 2) / (ν ^ 2 + |ν| * γ + ω ^ 2) := by
    unfold matsubaraWeight
    congr 1 <;> ring
  rw [hw]
  unfold cavityMatsubaraAction
  generalize ν ^ 2 + |ν| * γ + ω ^ 2 = A at hA ⊢
  have hA' : A ≠ 0 := hA.ne'
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- The cavity springs, the potential `ω²/2 (q + (λ/ω) M)²` and the bath kernel add up to the
Matsubara action of the mode. -/
private lemma mode_cavity (hħ : hbar ≠ 0) {ω ν : ℝ} (hω : ω ≠ 0) (hν : 0 ≤ ν) (β γ lam : ℝ)
    (z w : ℂ) :
    β / 2 * 1 * ν ^ 2 * ‖z‖ ^ 2 + β * (ω ^ 2 / 2) * ‖z + ((lam / ω : ℝ) : ℂ) * w‖ ^ 2 +
        β / 2 * ν * γ * ‖z‖ ^ 2 =
      cavityMatsubaraAction β hbar ω γ lam ν z w / hbar := by
  unfold cavityMatsubaraAction
  rw [abs_of_nonneg hν]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- Completing the square in one Matsubara mode of one bath oscillator. -/
private lemma mode_bath {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (β c ν : ℝ) (z w : ℂ) :
    β / 2 * m * ν ^ 2 * ‖w‖ ^ 2 +
        β * (1 / 2 * m * ω ^ 2) * ‖w - ((c / (m * ω ^ 2) : ℝ) : ℂ) * z‖ ^ 2 =
      β / 2 * m * ν ^ 2 * ‖w - ((c / (m * (ω ^ 2 + ν ^ 2)) : ℝ) : ℂ) * z‖ ^ 2 +
        β * (1 / 2 * m * ω ^ 2) * ‖w - ((c / (m * (ω ^ 2 + ν ^ 2)) : ℝ) : ℂ) * z‖ ^ 2 +
        β / 2 * ν * (c ^ 2 * ν / (m * ω ^ 2 * (ω ^ 2 + ν ^ 2))) * ‖z‖ ^ 2 := by
  have h1 : ω ^ 2 + ν ^ 2 ≠ 0 := by positivity
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-! ### The cavity exponent -/

/-- The stiffness `ν̃_n² + |ν̃_n| γ̂ + ω²` of the `n`-th mode. -/
private noncomputable def stiff (S : PFSystem) (β hbar : ℝ) (k : Fin S.M) (n : Fin P) : ℝ :=
  ringPolymerFreq P β hbar n ^ 2 +
    |ringPolymerFreq P β hbar n| * S.γhat k (ringPolymerFreq P β hbar n) + S.ω k ^ 2

private lemma le_stiff {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (k : Fin S.M) (n : Fin P) : S.ω k ^ 2 ≤ stiff S β hbar k n := by
  have h1 := hS.γhat_nonneg k _ (BeadFourier.freq_nonneg hβ hħ n)
  have h2 : 0 ≤ ringPolymerFreq P β hbar n ^ 2 +
      |ringPolymerFreq P β hbar n| * S.γhat k (ringPolymerFreq P β hbar n) := by positivity
  unfold stiff
  linarith

private lemma stiff_pos {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (k : Fin S.M) (n : Fin P) : 0 < stiff S β hbar k n :=
  lt_of_lt_of_le (pow_pos (hS.ω_pos k) 2) (le_stiff hS hβ hħ k n)

private lemma stiff_neg (S : PFSystem) (β hbar : ℝ) (k : Fin S.M) (n : Fin P) :
    stiff S β hbar k (-n) = stiff S β hbar k n := by
  unfold stiff
  rw [BeadFourier.freq_neg]

omit [NeZero P] in
private lemma cavityExponent_zero (S : PFSystem) (β : ℝ) (hħ : 0 < hbar)
    (q : Fin P → Fin S.M → ℝ) :
    S.cavityExponent β hbar P 0 q =
      ∑ k, ∑ n : Fin P, β / 2 * stiff S β hbar k n * ‖dftCoeff (fun s => q s k) n‖ ^ 2 := by
  unfold PFSystem.cavityExponent cavityMatsubaraAction stiff
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  have h0 : dftCoeff (fun s => (0 : Fin P → Fin S.M → ℝ) s k) n = 0 := BeadFourier.dft_zero n
  rw [h0]
  simp only [mul_zero, Complex.zero_re, norm_zero]
  field_simp
  ring

/-- Completing the square in the cavity beads. There is one real matrix per mode that turns the
dipole path into a shift of the cavity path, and what remains is the effective action of Eq. (6). The
centroid of the shift is `(λ_k/ω_k) M_k^{(0)}`. -/
theorem cavityExponent_complete_square (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) :
    ∃ A : Fin S.M → Matrix (Fin P) (Fin P) ℝ,
      (∀ D q : Fin P → Fin S.M → ℝ, S.cavityExponent β hbar P D q =
        S.cavityExponent β hbar P 0 (fun s k => q s k + ∑ t, A k s t * D t k) +
          β / 2 * ∑ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P),
            S.beadWeight β hbar P k n * ‖dftCoeff (fun s => D s k) n‖ ^ 2) ∧
      ∀ k t, ∑ s, A k s t = S.lam k / S.ω k := by
  have hc : ∀ k, ∀ n : Fin P, (fun n => S.ω k * S.lam k / stiff S β hbar k n) (-n) =
      (fun n => S.ω k * S.lam k / stiff S β hbar k n) n := fun k n => by
    simp only [stiff_neg]
  refine ⟨fun k => BeadFourier.mult fun n => S.ω k * S.lam k / stiff S β hbar k n, ?_, ?_⟩
  · intro D q
    have hz : ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P),
        S.beadWeight β hbar P k n * ‖dftCoeff (fun s => D s k) n‖ ^ 2 =
        ∑ n, S.beadWeight β hbar P k n * ‖dftCoeff (fun s => D s k) n‖ ^ 2 := fun k =>
      Finset.sum_erase _ (by
        rw [PFSystem.beadWeight, BeadFourier.freq_zero]
        simp [matsubaraWeight])
    rw [cavityExponent_zero S β hħ]
    simp_rw [hz, Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold PFSystem.cavityExponent
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    rw [BeadFourier.dft_add (fun s => q s k), BeadFourier.dft_mult (hc k) (fun t => D t k)]
    exact mode_square hħ.ne' (stiff_pos hS hβ hħ k n) β (S.lam k) _ _
  · intro k t
    rw [BeadFourier.mult_col_sum (hc k)]
    have hω := (hS.ω_pos k).ne'
    simp only [stiff, BeadFourier.freq_zero, abs_zero, zero_mul, zero_pow two_ne_zero, zero_add]
    field_simp

/-! ### Gaussian integrals and marginals -/

private lemma lintegral_exp_ne_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} (hμ : μ ≠ 0)
    {f : X → ℝ} (hf : Measurable f) : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  apply hμ
  rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
  filter_upwards [h] with x hx
  simp [Real.exp_pos, not_le.mpr] at hx

private lemma lintegral_exp_ne_top {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hg : Integrable g μ) (h : ∀ x, Real.exp (f x) ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ ≠ ∞ :=
  ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h x)).trans_lt hg.lintegral_lt_top).ne

/-- The first marginal of a density on a product space whose fibre integrals factor. -/
private lemma map_fst_withDensity {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)] {F : X → ℝ≥0∞} {G : X × Y → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (I : ℝ≥0∞) (h : ∀ x, ∫⁻ y, G (x, y) = F x * I) :
    ((volume : Measure (X × Y)).withDensity G).map Prod.fst =
      I • (volume : Measure X).withDensity F := by
  ext E hE
  have h1 : (Prod.fst ⁻¹' E : Set (X × Y)) = E ×ˢ Set.univ := by ext; simp
  rw [Measure.map_apply measurable_fst hE, withDensity_apply _ (measurable_fst hE),
    Measure.smul_apply, withDensity_apply _ hE, h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod _ hG.aemeasurable]
  simp_rw [h]
  rw [lintegral_mul_const _ hF, smul_eq_mul, mul_comm]

private lemma prefactor_pos (hβ : 0 < β) (hħ : 0 < hbar) {m : ℝ} (hm : 0 < m) :
    0 < beadPrefactor β hbar P m := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  exact Real.rpow_pos_of_pos (by positivity) _

omit [NeZero P] in
private lemma continuous_dft {X : Type*} [TopologicalSpace X] {f : X → Fin P → ℝ}
    (hf : ∀ s, Continuous fun x => f x s) (n : Fin P) : Continuous fun x => dftCoeff (f x) n := by
  unfold dftCoeff
  have := fun s => Complex.continuous_ofReal.comp (hf s)
  fun_prop

omit [NeZero P] in
private lemma measurable_dft {X : Type*} [MeasurableSpace X] {f : X → Fin P → ℝ}
    (hf : ∀ s, Measurable fun x => f x s) (n : Fin P) : Measurable fun x => dftCoeff (f x) n := by
  unfold dftCoeff
  have := fun s => Complex.measurable_ofReal.comp (hf s)
  fun_prop

omit [NeZero P] in
private lemma measurable_cavityExponent (S : PFSystem) (β hbar : ℝ) {X : Type*}
    [MeasurableSpace X] {D q : X → Fin P → Fin S.M → ℝ} (hD : ∀ s k, Measurable fun x => D x s k)
    (hq : ∀ s k, Measurable fun x => q x s k) :
    Measurable fun x => S.cavityExponent β hbar P (D x) (q x) := by
  unfold PFSystem.cavityExponent cavityMatsubaraAction
  have h1 := fun k => measurable_dft (P := P) fun s => hD s k
  have h2 := fun k => measurable_dft (P := P) fun s => hq s k
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun n _ => ?_
  have h3 := h1 k n
  have h4 := h2 k n
  have h5 : Measurable fun x => (star (dftCoeff (fun s => q x s k) n) *
      dftCoeff (fun s => D x s k) n).re :=
    Complex.measurable_re.comp ((continuous_star.measurable.comp h4).mul h3)
  fun_prop

private lemma measurable_matterExponent {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ) :
    Measurable (S.matterExponent β hbar P) := by
  unfold PFSystem.matterExponent springExponent
  have := hS.measurable_V
  fun_prop

omit [NeZero P] in
private lemma measurable_dipPath {S : PFSystem} (hS : S.IsPhysical) (s : Fin P) (k : Fin S.M) :
    Measurable fun x : Fin P → S.Conf => S.dipPath P x s k :=
  (hS.measurable_dip k).comp (measurable_pi_apply s)

omit [NeZero P] in
private lemma ZcavFree_eq (S : PFSystem) (β hbar : ℝ) :
    S.ZcavFree β hbar P = ENNReal.ofReal (∏ _k : Fin S.M, beadPrefactor β hbar P 1) *
      ∫⁻ q, ENNReal.ofReal (Real.exp (-S.cavityExponent β hbar P 0 q)) := by
  rw [PFSystem.ZcavFree, PFSystem.cavityFreeMeasure, Measure.smul_apply, withDensity_apply _ .univ,
    Measure.restrict_univ, smul_eq_mul]

/-- The free cavity exponent dominates a diagonal quadratic form. -/
private lemma le_cavityExponent_zero {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) (q : Fin P → Fin S.M → ℝ) :
    ∑ s, ∑ k, β / P * (S.ω k ^ 2 / 2) * q s k ^ 2 ≤ S.cavityExponent β hbar P 0 q := by
  rw [cavityExponent_zero S β hħ, Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : ∑ s, β / P * (S.ω k ^ 2 / 2) * q s k ^ 2 =
      ∑ n, β / 2 * S.ω k ^ 2 * ‖dftCoeff (fun s => q s k) n‖ ^ 2 := by
    calc _ = S.ω k ^ 2 / 2 * (β / P * ∑ s, q s k ^ 2) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by
          rw [BeadFourier.avg_sq_eq β fun s => q s k, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
  rw [h1]
  refine Finset.sum_le_sum fun n _ => ?_
  have := le_stiff hS hβ hħ k n
  gcongr

/-- The free cavity bead partition function is positive and finite. -/
theorem ZcavFree_ne_zero_ne_top (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    S.ZcavFree β hbar P ≠ 0 ∧ S.ZcavFree β hbar P ≠ ∞ := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hpre : 0 < ∏ _k : Fin S.M, beadPrefactor β hbar P 1 :=
    Finset.prod_pos fun _ _ => prefactor_pos hβ hħ one_pos
  have hmeas : Measurable fun q : Fin P → Fin S.M → ℝ => -S.cavityExponent β hbar P 0 q :=
    (measurable_cavityExponent S β hbar (D := fun _ => 0) (q := id) (fun _ _ => measurable_const)
      fun s k => by fun_prop).neg
  have hint : Integrable fun q : Fin P → Fin S.M → ℝ =>
      ∏ s, ∏ k, Real.exp (-(β / P * (S.ω k ^ 2 / 2)) * q s k ^ 2) :=
    Integrable.fintype_prod
      (f := fun (_ : Fin P) (x : Fin S.M → ℝ) =>
        ∏ k, Real.exp (-(β / P * (S.ω k ^ 2 / 2)) * x k ^ 2)) fun _ =>
      Integrable.fintype_prod
        (f := fun (k : Fin S.M) (x : ℝ) => Real.exp (-(β / P * (S.ω k ^ 2 / 2)) * x ^ 2)) fun k =>
        integrable_exp_neg_mul_sq (by have := hS.ω_pos k; positivity)
  rw [ZcavFree_eq]
  constructor
  · exact mul_ne_zero (ENNReal.ofReal_pos.mpr hpre).ne'
      (lintegral_exp_ne_zero (NeZero.ne _) hmeas)
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_exp_ne_top hint fun q => ?_)
    simp_rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have := le_cavityExponent_zero hS hβ hħ q
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith

/-- **Theorem 3.1(b), Eqs. (5)--(6), for `P` beads.** Integrating out all cavity modes of the full
ring polymer leaves the bare matter path measure weighted by `e^{-ΔS_eff/ħ}`, times
`Z_{cav,free}`. The identity holds between measures on matter paths, so it contains (5) and its
restriction to every event. -/
theorem bead_matsubara_identity (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    (S.pfMeasure β hbar P).map Prod.fst =
      S.ZcavFree β hbar P • (S.matterMeasure β hbar P).withDensity
        fun x => ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar)) := by
  obtain ⟨A, hA, -⟩ := cavityExponent_complete_square (P := P) S hS hβ hħ
  have hmat := measurable_matterExponent (P := P) hS β hbar
  have hdip := measurable_dipPath (P := P) hS
  have hcav : Measurable fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) =>
      S.cavityExponent β hbar P (S.dipPath P z.1) z.2 :=
    measurable_cavityExponent S β hbar (fun s k => (hdip s k).comp measurable_fst)
      fun s k => by fun_prop
  have hdft : ∀ k n, Measurable fun x : Fin P → S.Conf => S.dipMode P k n x := fun k n =>
    measurable_dft (fun s => hdip s k) n
  have heff : Measurable (S.effectiveAction β hbar P) := by
    unfold PFSystem.effectiveAction
    fun_prop
  have hM : Measurable fun x : Fin P → S.Conf =>
      ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x)) := by fun_prop
  have hW : Measurable fun x : Fin P → S.Conf =>
      ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar)) := by fun_prop
  have hpre : 0 ≤ ∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun a _ =>
      (prefactor_pos hβ hħ (hS.mass_pos i a)).le
  have hfib : ∀ x : Fin P → S.Conf, ∫⁻ q : Fin P → Fin S.M → ℝ, ENNReal.ofReal (Real.exp
      (-(S.matterExponent β hbar P x + S.cavityExponent β hbar P (S.dipPath P x) q))) =
      ((fun x => ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x))) *
        fun x => ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar))) x *
        ∫⁻ q, ENNReal.ofReal (Real.exp (-S.cavityExponent β hbar P 0 q)) := by
    intro x
    have hS1 : S.effectiveAction β hbar P x / hbar = β / 2 * ∑ k, S.lam k ^ 2 *
        ∑ n ∈ Finset.univ.erase (0 : Fin P),
          S.beadWeight β hbar P k n * ‖dftCoeff (fun s => S.dipPath P x s k) n‖ ^ 2 := by
      unfold PFSystem.effectiveAction PFSystem.dipMode PFSystem.dipPath
      field_simp
    have h1 : ∀ q : Fin P → Fin S.M → ℝ, ENNReal.ofReal (Real.exp
        (-(S.matterExponent β hbar P x + S.cavityExponent β hbar P (S.dipPath P x) q))) =
        ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x)) *
          ENNReal.ofReal (Real.exp (-(S.effectiveAction β hbar P x) / hbar)) *
          (fun q => ENNReal.ofReal (Real.exp (-S.cavityExponent β hbar P 0 q)))
            (q + fun s k => ∑ t, A k s t * S.dipPath P x t k) := fun q => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        ← Real.exp_add, ← Real.exp_add, hA, ← hS1]
      congr 2
      simp only [Pi.add_def]
      ring
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ (by finiteness), Pi.mul_apply]
    exact congrArg _ (lintegral_add_right_eq_self (μ := volume)
      (fun q : Fin P → Fin S.M → ℝ =>
        ENNReal.ofReal (Real.exp (-S.cavityExponent β hbar P 0 q))) _)
  unfold PFSystem.pfMeasure PFSystem.matterMeasure
  rw [Measure.map_smul, map_fst_withDensity (hM.mul hW) (by fun_prop) _ hfib,
    withDensity_smul_measure, ← withDensity_mul _ hM hW, ZcavFree_eq, ENNReal.ofReal_mul hpre,
    smul_smul, smul_smul]
  · congr 1
    ring
  · exact measurable_fst.aemeasurable

/-! ### Explicit baths -/

private lemma measurable_springExponent (β hbar m : ℝ) {X : Type*} [MeasurableSpace X]
    {f : X → Fin P → ℝ} (hf : ∀ s, Measurable fun x => f x s) :
    Measurable fun x => springExponent β hbar P m (f x) := by
  unfold springExponent
  fun_prop

/-- Exponent of the bare bath beads. -/
private noncomputable def bathFree (β hbar : ℝ) (P : ℕ) [NeZero P] {M : ℕ}
    (bath : Fin M → CavityBathMode) (y : Fin P → PFSystem.BathConf bath) : ℝ :=
  (∑ k, ∑ a, springExponent β hbar P ((bath k).m a) fun s => y s k a) +
    β / P * ∑ s, ∑ k, ∑ a, (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 * y s k a ^ 2

private lemma measurable_bathFree (β hbar : ℝ) {M : ℕ} (bath : Fin M → CavityBathMode) :
    Measurable (bathFree β hbar P bath) := by
  unfold bathFree springExponent
  fun_prop

private lemma springExponent_nonneg (hβ : 0 < β) {m : ℝ} (hm : 0 < m) (hbar : ℝ)
    (z : Fin P → ℝ) : 0 ≤ springExponent β hbar P m z := by
  unfold springExponent
  positivity

/-- The free bath bead partition function is positive and finite. -/
theorem ZbathFree_ne_zero_ne_top {M : ℕ} (bath : Fin M → CavityBathMode)
    (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    PFSystem.ZbathFree β hbar P bath ≠ 0 ∧ PFSystem.ZbathFree β hbar P bath ≠ ∞ := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hpre : 0 < ∏ k, ∏ a, beadPrefactor β hbar P ((bath k).m a) :=
    Finset.prod_pos fun k _ => Finset.prod_pos fun a _ => prefactor_pos hβ hħ ((hbath k).1 a)
  have hint : Integrable fun y : Fin P → PFSystem.BathConf bath => ∏ s, ∏ k, ∏ a,
      Real.exp (-(β / P * (1 / 2 * (bath k).m a * (bath k).ω a ^ 2)) * y s k a ^ 2) :=
    Integrable.fintype_prod
      (f := fun (_ : Fin P) (x : PFSystem.BathConf bath) => ∏ k, ∏ a,
        Real.exp (-(β / P * (1 / 2 * (bath k).m a * (bath k).ω a ^ 2)) * x k a ^ 2)) fun _ =>
      Integrable.fintype_prod_dep
        (f := fun (k : Fin M) (x : Fin (bath k).B → ℝ) => ∏ a,
          Real.exp (-(β / P * (1 / 2 * (bath k).m a * (bath k).ω a ^ 2)) * x a ^ 2)) fun k =>
        Integrable.fintype_prod
          (f := fun (a : Fin (bath k).B) (x : ℝ) =>
            Real.exp (-(β / P * (1 / 2 * (bath k).m a * (bath k).ω a ^ 2)) * x ^ 2)) fun a =>
          integrable_exp_neg_mul_sq (by
            have := (hbath k).1 a
            have := (hbath k).2 a
            positivity)
  have hvol : (volume : Measure (Fin P → PFSystem.BathConf bath)) ≠ 0 := by
    have h1 : ∀ k, (volume : Measure (Fin (bath k).B → ℝ)).IsOpenPosMeasure := fun k =>
      inferInstance
    have h2 : (volume : Measure (PFSystem.BathConf bath)).IsOpenPosMeasure :=
      Measure.pi.isOpenPosMeasure (fun k => (volume : Measure (Fin (bath k).B → ℝ)))
    have h3 : (volume : Measure (Fin P → PFSystem.BathConf bath)).IsOpenPosMeasure :=
      Measure.pi.isOpenPosMeasure (fun _ => (volume : Measure (PFSystem.BathConf bath)))
    exact NeZero.ne _
  constructor
  · exact mul_ne_zero (ENNReal.ofReal_pos.mpr hpre).ne'
      (lintegral_exp_ne_zero hvol (measurable_bathFree β hbar bath).neg)
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_exp_ne_top hint fun y => ?_)
    simp_rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 0 ≤ ∑ k, ∑ a, springExponent β hbar P ((bath k).m a) fun s => y s k a :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ =>
        springExponent_nonneg hβ ((hbath k).1 a) hbar _
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, ← mul_assoc] at h1 ⊢
    linarith

/-- A bead average of a multiple of squares in the Fourier basis. -/
private lemma avg_const_sq (β C : ℝ) (f : Fin P → ℝ) :
    β / P * ∑ s, C * f s ^ 2 = ∑ n, β * C * ‖dftCoeff f n‖ ^ 2 := by
  rw [← Finset.mul_sum, mul_left_comm, BeadFourier.avg_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- The symbol of the shift of a bath oscillator by the cavity path. -/
private noncomputable def bathSymbol (β hbar m ω c : ℝ) (n : Fin P) : ℝ :=
  c / (m * (ω ^ 2 + ringPolymerFreq P β hbar n ^ 2))

private lemma bathSymbol_neg (β hbar m ω c : ℝ) (n : Fin P) :
    bathSymbol β hbar m ω c (-n) = bathSymbol β hbar m ω c n := by
  unfold bathSymbol
  rw [BeadFourier.freq_neg]

/-- Completing the square in the beads of one bath oscillator. -/
private lemma oscillator_square (hβ : 0 < β) (hħ : 0 < hbar) {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (c : ℝ) (q y : Fin P → ℝ) :
    springExponent β hbar P m y +
        β / P * ∑ s, 1 / 2 * m * ω ^ 2 * (y s - c / (m * ω ^ 2) * q s) ^ 2 =
      springExponent β hbar P m
          (fun s => y s - ∑ t, BeadFourier.mult (bathSymbol β hbar m ω c) s t * q t) +
        β / P * ∑ s, 1 / 2 * m * ω ^ 2 *
          (y s - ∑ t, BeadFourier.mult (bathSymbol β hbar m ω c) s t * q t) ^ 2 +
        ∑ n : Fin P, β / 2 * ringPolymerFreq P β hbar n *
          (c ^ 2 * ringPolymerFreq P β hbar n /
            (m * ω ^ 2 * (ω ^ 2 + ringPolymerFreq P β hbar n ^ 2))) * ‖dftCoeff q n‖ ^ 2 := by
  rw [avg_const_sq β (1 / 2 * m * ω ^ 2) fun s => y s - c / (m * ω ^ 2) * q s,
    avg_const_sq β (1 / 2 * m * ω ^ 2) fun s => y s -
      ∑ t, BeadFourier.mult (bathSymbol β hbar m ω c) s t * q t,
    BeadFourier.springExponent_eq hβ hħ, BeadFourier.springExponent_eq hβ hħ]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [BeadFourier.dft_sub y, BeadFourier.dft_sub y, BeadFourier.dft_const_mul,
    BeadFourier.dft_mult (bathSymbol_neg β hbar m ω c)]
  exact mode_bath hm hω β c _ _ _

/-- The beads of one cavity mode with the kernel left by its bath. -/
private lemma cavity_mode_sum (hβ : 0 < β) (hħ : 0 < hbar) {ω : ℝ} (hω : ω ≠ 0) (lam : ℝ)
    (γ : Fin P → ℝ) (q D : Fin P → ℝ) :
    springExponent β hbar P 1 q + β / P * ∑ s, ω ^ 2 / 2 * (q s + lam / ω * D s) ^ 2 +
        ∑ n : Fin P, β / 2 * ringPolymerFreq P β hbar n * γ n * ‖dftCoeff q n‖ ^ 2 =
      ∑ n : Fin P, cavityMatsubaraAction β hbar ω (γ n) lam (ringPolymerFreq P β hbar n)
        (dftCoeff q n) (dftCoeff D n) / hbar := by
  rw [avg_const_sq β (ω ^ 2 / 2) fun s => q s + lam / ω * D s,
    BeadFourier.springExponent_eq hβ hħ]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [BeadFourier.dft_add q, BeadFourier.dft_const_mul]
  exact mode_cavity hħ.ne' hω (BeadFourier.freq_nonneg hβ hħ n) β (γ n) lam _ _

/-- The shift of the bath beads by the cavity path. -/
private noncomputable def bathShift (β hbar : ℝ) {M : ℕ} (bath : Fin M → CavityBathMode)
    (q : Fin P → Fin M → ℝ) : Fin P → PFSystem.BathConf bath := fun s k a =>
  ∑ t, BeadFourier.mult (bathSymbol β hbar ((bath k).m a) ((bath k).ω a) ((bath k).c a)) s t * q t k

/-- After the shift of the bath beads the exponent read off from Eq. (1) splits into the cavity
exponent with the damping kernel and the exponent of the bare bath. -/
private lemma cavityBathExponent_eq {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν) (D q : Fin P → Fin S.M → ℝ)
    (y : Fin P → PFSystem.BathConf bath) :
    S.cavityBathExponent β hbar P bath D q y =
      S.cavityExponent β hbar P D q + bathFree β hbar P bath (y - bathShift β hbar bath q) := by
  have hL : S.cavityBathExponent β hbar P bath D q y = ∑ k,
      ((springExponent β hbar P 1 fun s => q s k) +
        β / P * ∑ s, S.ω k ^ 2 / 2 * (q s k + S.lam k / S.ω k * D s k) ^ 2 +
        ∑ a, ((springExponent β hbar P ((bath k).m a) fun s => y s k a) +
          β / P * ∑ s, 1 / 2 * (bath k).m a * (bath k).ω a ^ 2 *
            (y s k a - (bath k).c a / ((bath k).m a * (bath k).ω a ^ 2) * q s k) ^ 2)) := by
    unfold PFSystem.cavityBathExponent
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P)))]
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm (s := (Finset.univ : Finset (Fin P)))
      (t := (Finset.univ : Finset (Fin (bath k).B)))]
    ring
  have hR : bathFree β hbar P bath (y - bathShift β hbar bath q) = ∑ k, ∑ a,
      ((springExponent β hbar P ((bath k).m a) fun s => (y - bathShift β hbar bath q) s k a) +
        β / P * ∑ s, 1 / 2 * (bath k).m a * (bath k).ω a ^ 2 *
          (y - bathShift β hbar bath q) s k a ^ 2) := by
    unfold bathFree
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P)))]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm (s := (Finset.univ : Finset (Fin P)))
      (t := (Finset.univ : Finset (Fin (bath k).B)))]
  rw [hL, hR]
  unfold PFSystem.cavityExponent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← cavity_mode_sum hβ hħ (hS.ω_pos k).ne' (S.lam k)
    (fun n => S.γhat k (ringPolymerFreq P β hbar n)) (fun s => q s k) fun s => D s k]
  have h1 : ∑ n : Fin P, β / 2 * ringPolymerFreq P β hbar n *
      S.γhat k (ringPolymerFreq P β hbar n) * ‖dftCoeff (fun s => q s k) n‖ ^ 2 =
      ∑ a, ∑ n : Fin P, β / 2 * ringPolymerFreq P β hbar n *
        ((bath k).c a ^ 2 * ringPolymerFreq P β hbar n / ((bath k).m a * (bath k).ω a ^ 2 *
          ((bath k).ω a ^ 2 + ringPolymerFreq P β hbar n ^ 2))) *
          ‖dftCoeff (fun s => q s k) n‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hγ, bathKernel, Finset.mul_sum, Finset.sum_mul]
  rw [h1, add_assoc (_ + _) _ _, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [oscillator_square hβ hħ ((hbath k).1 a) ((hbath k).2 a) ((bath k).c a) (fun s => q s k)
    fun s => y s k a, add_comm]
  rfl

private lemma measurable_cavityBathExponent (S : PFSystem) (β hbar : ℝ)
    (bath : Fin S.M → CavityBathMode) {X : Type*} [MeasurableSpace X]
    {D q : X → Fin P → Fin S.M → ℝ} {y : X → Fin P → PFSystem.BathConf bath}
    (hD : ∀ s k, Measurable fun x => D x s k) (hq : ∀ s k, Measurable fun x => q x s k)
    (hy : ∀ s k a, Measurable fun x => y x s k a) :
    Measurable fun x => S.cavityBathExponent β hbar P bath (D x) (q x) (y x) := by
  unfold PFSystem.cavityBathExponent springExponent
  fun_prop

/-- Integrating out explicit Caldeira--Leggett baths, one per cavity mode, from the ring polymer of
the full Hamiltonian (1). The result is the ring polymer of matter and cavity with the damping kernel
`γ̂(ν) = ∑_α c_α² ν/(m_α ω_α² (ω_α² + ν²))`, times a constant that depends only on the baths, `β`,
`ħ` and `P`. -/
theorem bead_bath_identity (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν) :
    (S.pfBathMeasure β hbar P bath).map Prod.fst =
      PFSystem.ZbathFree β hbar P bath • S.pfMeasure β hbar P := by
  have hmat := measurable_matterExponent (P := P) hS β hbar
  have hdip := measurable_dipPath (P := P) hS
  have hcav : Measurable fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) =>
      S.cavityExponent β hbar P (S.dipPath P z.1) z.2 :=
    measurable_cavityExponent S β hbar (fun s k => (hdip s k).comp measurable_fst)
      fun s k => by fun_prop
  have hcb : Measurable fun z : ((Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) ×
      (Fin P → PFSystem.BathConf bath) =>
      S.cavityBathExponent β hbar P bath (S.dipPath P z.1.1) z.1.2 z.2 :=
    measurable_cavityBathExponent S β hbar bath
      (fun s k => (hdip s k).comp (measurable_fst.comp measurable_fst))
      (fun s k => by fun_prop) fun s k a => by fun_prop
  have hpre : 0 ≤ (∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a)) *
      ∏ _k : Fin S.M, beadPrefactor β hbar P 1 :=
    mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun a _ =>
      (prefactor_pos hβ hħ (hS.mass_pos i a)).le)
      (Finset.prod_nonneg fun _ _ => (prefactor_pos hβ hħ one_pos).le)
  have hfib : ∀ w : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ),
      ∫⁻ y : Fin P → PFSystem.BathConf bath, ENNReal.ofReal (Real.exp
        (-(S.matterExponent β hbar P w.1 +
          S.cavityBathExponent β hbar P bath (S.dipPath P w.1) w.2 y))) =
      ENNReal.ofReal (Real.exp (-(S.matterExponent β hbar P w.1 +
        S.cavityExponent β hbar P (S.dipPath P w.1) w.2))) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-bathFree β hbar P bath y)) := by
    intro w
    have h1 : ∀ y : Fin P → PFSystem.BathConf bath, ENNReal.ofReal (Real.exp
        (-(S.matterExponent β hbar P w.1 +
          S.cavityBathExponent β hbar P bath (S.dipPath P w.1) w.2 y))) =
        ENNReal.ofReal (Real.exp (-(S.matterExponent β hbar P w.1 +
          S.cavityExponent β hbar P (S.dipPath P w.1) w.2))) *
          (fun y => ENNReal.ofReal (Real.exp (-bathFree β hbar P bath y)))
            (y - bathShift β hbar bath w.2) := fun y => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        cavityBathExponent_eq hS hβ hħ bath hbath hγ]
      congr 2
      ring
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact congrArg _ (lintegral_sub_right_eq_self (μ := volume)
      (fun y : Fin P → PFSystem.BathConf bath =>
        ENNReal.ofReal (Real.exp (-bathFree β hbar P bath y))) _)
  have hZ : PFSystem.ZbathFree β hbar P bath =
      ENNReal.ofReal (∏ k, ∏ a, beadPrefactor β hbar P ((bath k).m a)) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-bathFree β hbar P bath y)) := rfl
  unfold PFSystem.pfBathMeasure PFSystem.pfMeasure
  rw [Measure.map_smul, map_fst_withDensity (by fun_prop) (by fun_prop) _ hfib, hZ,
    ENNReal.ofReal_mul hpre, smul_smul, smul_smul]
  · congr 1
    ring
  · exact measurable_fst.aemeasurable

end OpticalCavityChemistryParadox
