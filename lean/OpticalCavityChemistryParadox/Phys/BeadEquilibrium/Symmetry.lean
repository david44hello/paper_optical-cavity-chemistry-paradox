-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.BeadPartition

import OpticalCavityChemistryParadox.Phys.BeadPartition.Fourier
import Mathlib

@[expose] public section

/-! # Symmetries of the bead path measures

Cyclic relabeling of the beads preserves the bare matter path measure and the full path measure. The
reflection `q ↦ -q - 2 A D` of the cavity path at fixed matter path preserves the full path measure. -/

namespace OpticalCavityChemistryParadox.BeadSymmetry

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### Measurability -/

omit [NeZero P] in
lemma measurable_dft {X : Type*} [MeasurableSpace X] {f : X → Fin P → ℝ}
    (hf : ∀ s, Measurable fun x => f x s) (n : Fin P) : Measurable fun x => dftCoeff (f x) n := by
  unfold dftCoeff
  have := fun s => Complex.measurable_ofReal.comp (hf s)
  fun_prop

omit [NeZero P] in
lemma measurable_dipPath {S : PFSystem} (hS : S.IsPhysical) (s : Fin P) (k : Fin S.M) :
    Measurable fun x : Fin P → S.Conf => S.dipPath P x s k :=
  (hS.measurable_dip k).comp (measurable_pi_apply s)

omit [NeZero P] in
lemma measurable_dipMode {S : PFSystem} (hS : S.IsPhysical) (k : Fin S.M) (n : Fin P) :
    Measurable (S.dipMode P k n) :=
  measurable_dft (fun s => measurable_dipPath hS s k) n

lemma measurable_effectiveAction {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ) :
    Measurable (S.effectiveAction β hbar P) := by
  unfold PFSystem.effectiveAction
  have := fun k n => measurable_dipMode (P := P) hS k n
  fun_prop

lemma measurable_matterExponent {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ) :
    Measurable (S.matterExponent β hbar P) := by
  unfold PFSystem.matterExponent springExponent
  have := hS.measurable_V
  fun_prop

omit [NeZero P] in
lemma measurable_cavityExponent (S : PFSystem) (β hbar : ℝ) {X : Type*}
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

/-- Exponent of the full path measure is measurable. -/
lemma measurable_pfExponent {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ) :
    Measurable fun z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) =>
      S.matterExponent β hbar P z.1 + S.cavityExponent β hbar P (S.dipPath P z.1) z.2 :=
  ((measurable_matterExponent hS β hbar).comp measurable_fst).add
    (measurable_cavityExponent S β hbar
      (fun s k => (measurable_dipPath hS s k).comp measurable_fst) fun s k => by fun_prop)

/-! ### Cyclic relabeling -/

/-- Cyclic relabeling of the beads by `r`. -/
def shift {E : Type*} (r : Fin P) (x : Fin P → E) : Fin P → E := fun s => x (s + r)

lemma shift_measurePreserving {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    (r : Fin P) : MeasurePreserving (shift (E := E) r) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin P => E) (Equiv.addRight r)).symm

/-- A measure preserving map that leaves a density invariant preserves the weighted measure. -/
lemma measurePreserving_withDensity {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ≥0∞} (hf : Measurable f) (h : ∀ x, f (T x) = f x)
    (c : ℝ≥0∞) : MeasurePreserving T (c • μ.withDensity f) (c • μ.withDensity f) := by
  refine ⟨hT.measurable, ?_⟩
  rw [Measure.map_smul]
  · congr 1
    ext E hE
    rw [Measure.map_apply hT.measurable hE, withDensity_apply _ (hT.measurable hE),
      withDensity_apply _ hE, ← hT.setLIntegral_comp_preimage hE hf]
    simp_rw [h]
  · exact hT.measurable.aemeasurable

lemma sum_shift {A : Type*} [AddCommMonoid A] (r : Fin P) (f : Fin P → A) :
    ∑ s, f (s + r) = ∑ s, f s :=
  Equiv.sum_comp (Equiv.addRight r) f

lemma springExponent_shift (β hbar m : ℝ) (r : Fin P) (z : Fin P → ℝ) :
    springExponent β hbar P m (fun s => z (s + r)) = springExponent β hbar P m z := by
  unfold springExponent
  rw [← sum_shift r fun s => (z (s + 1) - z s) ^ 2]
  simp_rw [add_right_comm]

lemma matterExponent_shift (S : PFSystem) (β hbar : ℝ) (r : Fin P) (x : Fin P → S.Conf) :
    S.matterExponent β hbar P (shift r x) = S.matterExponent β hbar P x := by
  unfold PFSystem.matterExponent shift
  rw [sum_shift r fun s => S.V (x s)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    springExponent_shift β hbar (S.mass i a) r fun s => x s i a

/-- The bare matter path measure is invariant under cyclic relabeling of the beads. -/
lemma matterMeasure_shift {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ) (r : Fin P) :
    MeasurePreserving (shift r) (S.matterMeasure β hbar P) (S.matterMeasure β hbar P) := by
  have := measurable_matterExponent (P := P) hS β hbar
  exact measurePreserving_withDensity (shift_measurePreserving r) (by fun_prop)
    (fun x => by rw [matterExponent_shift]) _

lemma matterLaw_shift {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ) (r : Fin P) :
    MeasurePreserving (shift r) (S.matterLaw β hbar P) (S.matterLaw β hbar P) :=
  (matterMeasure_shift hS β hbar r).smul_measure _

private lemma dft_shift (f : Fin P → ℝ) (r n : Fin P) :
    dftCoeff (fun s => f (s + r)) n = conj (BeadFourier.chi n r) * dftCoeff f n := by
  rw [BeadFourier.dft_eq, BeadFourier.dft_eq,
    ← Equiv.sum_comp (Equiv.addRight r) (fun s => BeadFourier.chi n s * (f s : ℂ))]
  simp only [Equiv.coe_addRight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [BeadFourier.chi_add]
  linear_combination (-(P : ℂ)⁻¹ * BeadFourier.chi n s * (f (s + r) : ℂ)) *
    BeadFourier.conj_chi_mul n r

lemma cavityMatsubaraAction_phase (β hbar ω γ lam ν : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (z w : ℂ) :
    cavityMatsubaraAction β hbar ω γ lam ν (c * z) (c * w) =
      cavityMatsubaraAction β hbar ω γ lam ν z w := by
  have h1 : star (c * z) * (c * w) = star z * w := by
    have h2 : star c * c = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    rw [star_mul]
    linear_combination (star z * w) * h2
  unfold cavityMatsubaraAction
  rw [h1, norm_mul, norm_mul, hc, one_mul, one_mul]

lemma cavityExponent_shift (S : PFSystem) (β hbar : ℝ) (r : Fin P) (D q : Fin P → Fin S.M → ℝ) :
    S.cavityExponent β hbar P (shift r D) (shift r q) = S.cavityExponent β hbar P D q := by
  unfold PFSystem.cavityExponent shift
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [dft_shift (fun s => q s k), dft_shift (fun s => D s k), cavityMatsubaraAction_phase]
  rw [Complex.norm_conj, BeadFourier.norm_chi]

/-- The full path measure is invariant under simultaneous cyclic relabeling. -/
lemma pfMeasure_shift {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ) (r : Fin P) :
    MeasurePreserving (Prod.map (shift r) (shift r)) (S.pfMeasure β hbar P)
      (S.pfMeasure β hbar P) := by
  have := measurable_pfExponent (P := P) hS β hbar
  refine measurePreserving_withDensity
    ((shift_measurePreserving r).prod (shift_measurePreserving r)) (by fun_prop) (fun z => ?_) _
  have h1 : S.dipPath P (shift r z.1) = shift r (S.dipPath P z.1) := rfl
  rw [Prod.map_fst, Prod.map_snd, matterExponent_shift, h1, cavityExponent_shift]

lemma pfLaw_shift {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ) (r : Fin P) :
    MeasurePreserving (Prod.map (shift r) (shift r)) (S.pfLaw β hbar P) (S.pfLaw β hbar P) :=
  (pfMeasure_shift hS β hbar r).smul_measure _

/-! ### Reflection of the cavity path -/

/-- The shift of the cavity path by the dipole path. -/
noncomputable def cavShift (S : PFSystem) (A : Fin S.M → Matrix (Fin P) (Fin P) ℝ) (x : Fin P → S.Conf) :
    Fin P → Fin S.M → ℝ := fun s k => ∑ t, A k s t * S.dipPath P x t k

omit [NeZero P] in
lemma measurable_cavShift {S : PFSystem} (hS : S.IsPhysical)
    (A : Fin S.M → Matrix (Fin P) (Fin P) ℝ) : Measurable (cavShift S A) := by
  unfold cavShift
  have := fun s k => measurable_dipPath (P := P) hS s k
  fun_prop

/-- The reflection `q ↦ -q - 2 A D` at fixed matter path. -/
noncomputable def reflect (S : PFSystem) (A : Fin S.M → Matrix (Fin P) (Fin P) ℝ)
    (z : (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ)) :
    (Fin P → S.Conf) × (Fin P → Fin S.M → ℝ) := (z.1, (-2 : ℝ) • cavShift S A z.1 - z.2)

omit [NeZero P] in
lemma cavityExponent_neg (S : PFSystem) (β hbar : ℝ) (q : Fin P → Fin S.M → ℝ) :
    S.cavityExponent β hbar P 0 (-q) = S.cavityExponent β hbar P 0 q := by
  unfold PFSystem.cavityExponent
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  have h0 : dftCoeff (fun s => (0 : Fin P → Fin S.M → ℝ) s k) n = 0 := BeadFourier.dft_zero n
  have h1 : dftCoeff (fun s => (-q) s k) n = ((-1 : ℝ) : ℂ) * dftCoeff (fun s => q s k) n := by
    rw [← BeadFourier.dft_const_mul]
    simp
  rw [h0, h1]
  unfold cavityMatsubaraAction
  simp

/-- The statement that `A` completes the square in the cavity exponent. -/
def Completes (S : PFSystem) (β hbar : ℝ) (A : Fin S.M → Matrix (Fin P) (Fin P) ℝ) : Prop :=
  ∀ D q : Fin P → Fin S.M → ℝ, S.cavityExponent β hbar P D q =
    S.cavityExponent β hbar P 0 (fun s k => q s k + ∑ t, A k s t * D t k) +
      β / 2 * ∑ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P),
        S.beadWeight β hbar P k n * ‖dftCoeff (fun s => D s k) n‖ ^ 2

/-- Completed square with the effective action. -/
lemma cavityExponent_dipPath {S : PFSystem} (hħ : 0 < hbar)
    {A : Fin S.M → Matrix (Fin P) (Fin P) ℝ} (hA : Completes S β hbar A) (x : Fin P → S.Conf)
    (q : Fin P → Fin S.M → ℝ) :
    S.cavityExponent β hbar P (S.dipPath P x) q =
      S.cavityExponent β hbar P 0 (q + cavShift S A x) + S.effectiveAction β hbar P x / hbar := by
  have h1 : S.effectiveAction β hbar P x / hbar = β / 2 * ∑ k, S.lam k ^ 2 *
      ∑ n ∈ Finset.univ.erase (0 : Fin P),
        S.beadWeight β hbar P k n * ‖dftCoeff (fun s => S.dipPath P x s k) n‖ ^ 2 := by
    unfold PFSystem.effectiveAction PFSystem.dipMode PFSystem.dipPath
    field_simp
  rw [h1, hA]
  rfl

omit [NeZero P] in
lemma measurable_reflect {S : PFSystem} (hS : S.IsPhysical)
    (A : Fin S.M → Matrix (Fin P) (Fin P) ℝ) : Measurable (reflect S A) := by
  have := measurable_cavShift hS A
  unfold reflect
  fun_prop

/-- The reflection preserves the full path measure. -/
lemma pfMeasure_reflect {S : PFSystem} (hS : S.IsPhysical) (hħ : 0 < hbar)
    {A : Fin S.M → Matrix (Fin P) (Fin P) ℝ} (hA : Completes S β hbar A) :
    MeasurePreserving (reflect S A) (S.pfMeasure β hbar P) (S.pfMeasure β hbar P) := by
  have h1 := measurable_pfExponent (P := P) hS β hbar
  have h2 := measurable_cavShift hS A
  have h3 : MeasurePreserving (reflect S A) volume volume := by
    refine MeasurePreserving.skew_product
      (g := fun x q => (-2 : ℝ) • cavShift S A x - q) (MeasurePreserving.id volume) ?_ ?_
    · exact ((h2.comp measurable_fst).const_smul (-2 : ℝ)).sub measurable_snd
    · exact Filter.Eventually.of_forall fun x =>
        (Measure.measurePreserving_sub_left volume ((-2 : ℝ) • cavShift S A x)).map_eq
  refine measurePreserving_withDensity h3 (by fun_prop) (fun z => ?_) _
  have h4 : (-2 : ℝ) • cavShift S A z.1 - z.2 + cavShift S A z.1 = -(z.2 + cavShift S A z.1) := by
    module
  simp only [reflect]
  rw [cavityExponent_dipPath hħ hA, cavityExponent_dipPath hħ hA, h4, cavityExponent_neg]

/-! ### Gaussian moments of the free cavity path -/

/-- The free cavity exponent dominates a diagonal quadratic form. -/
lemma le_cavityExponent_zero {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β)
    (hħ : 0 < hbar) (q : Fin P → Fin S.M → ℝ) :
    ∑ s, ∑ k, β / P * (S.ω k ^ 2 / 2) * q s k ^ 2 ≤ S.cavityExponent β hbar P 0 q := by
  rw [Finset.sum_comm]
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
  have h0 : dftCoeff (fun s => (0 : Fin P → Fin S.M → ℝ) s k) n = 0 := BeadFourier.dft_zero n
  have hγ := hS.γhat_nonneg k _ (BeadFourier.freq_nonneg hβ hħ n)
  rw [h0]
  unfold cavityMatsubaraAction
  simp only [mul_zero, Complex.zero_re, norm_zero]
  rw [le_div_iff₀ hħ]
  have h2 : 0 ≤ (ringPolymerFreq P β hbar n ^ 2 +
      |ringPolymerFreq P β hbar n| * S.γhat k (ringPolymerFreq P β hbar n)) *
        ‖dftCoeff (fun s => q s k) n‖ ^ 2 := by positivity
  have h3 := mul_nonneg (mul_pos hβ hħ).le h2
  linarith

lemma abs_le_exp_sq {a : ℝ} (ha : 0 < a) (t : ℝ) : |t| ≤ (1 + 1 / a) * Real.exp (a * t ^ 2) := by
  have h1 : a * t ^ 2 + 1 ≤ Real.exp (a * t ^ 2) := Real.add_one_le_exp _
  have h2 : |t| ≤ 1 + t ^ 2 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
  have h3 : 0 < 1 / a := by positivity
  calc |t| ≤ 1 + t ^ 2 := h2
    _ ≤ (1 + 1 / a) * (a * t ^ 2 + 1) := by
        have : (1 + 1 / a) * (a * t ^ 2 + 1) = 1 + t ^ 2 + a * t ^ 2 + 1 / a := by
          field_simp
          ring
        rw [this]
        nlinarith [mul_nonneg ha.le (sq_nonneg t)]
    _ ≤ _ := by gcongr

/-- The free cavity beads have finite first moments. -/
lemma integrable_cavity_moment {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (s : Fin P) (k : Fin S.M) :
    Integrable fun q : Fin P → Fin S.M → ℝ =>
      Real.exp (-S.cavityExponent β hbar P 0 q) * q s k := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  let a : Fin S.M → ℝ := fun k => β / P * (S.ω k ^ 2 / 2) / 2
  have ha : ∀ k, 0 < a k := fun k => by
    have := hS.ω_pos k
    positivity
  have hint : Integrable fun q : Fin P → Fin S.M → ℝ => ∏ s, ∏ k, Real.exp (-a k * q s k ^ 2) :=
    Integrable.fintype_prod
      (f := fun (_ : Fin P) (x : Fin S.M → ℝ) => ∏ k, Real.exp (-a k * x k ^ 2)) fun _ =>
      Integrable.fintype_prod (f := fun (k : Fin S.M) (x : ℝ) => Real.exp (-a k * x ^ 2)) fun k =>
        integrable_exp_neg_mul_sq (ha k)
  have hmeas : Measurable fun q : Fin P → Fin S.M → ℝ => S.cavityExponent β hbar P 0 q :=
    measurable_cavityExponent S β hbar (D := fun _ => 0) (q := id) (fun _ _ => measurable_const)
      fun s k => by fun_prop
  refine (hint.const_mul (1 + 1 / a k)).mono' (by fun_prop) (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simp_rw [← Real.exp_sum]
  have h1 := le_cavityExponent_zero hS hβ hħ q
  have h2 : ∑ s, ∑ k, β / P * (S.ω k ^ 2 / 2) * q s k ^ 2 =
      ∑ s, ∑ k, a k * q s k ^ 2 + ∑ s, ∑ k, a k * q s k ^ 2 := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by
      simp only [a]
      ring
  have h3 : a k * q s k ^ 2 ≤ ∑ s, ∑ k, a k * q s k ^ 2 := by
    have h4 : ∀ s k, 0 ≤ a k * q s k ^ 2 := fun s k => mul_nonneg (ha k).le (sq_nonneg _)
    exact (Finset.single_le_sum (f := fun k => a k * q s k ^ 2) (fun k _ => h4 s k)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun s => ∑ k, a k * q s k ^ 2)
        (fun s _ => Finset.sum_nonneg fun k _ => h4 s k) (Finset.mem_univ s))
  have h5 : (0 : ℝ) ≤ 1 + 1 / a k := by
    have := ha k
    positivity
  calc Real.exp (-S.cavityExponent β hbar P 0 q) * |q s k|
      ≤ Real.exp (-S.cavityExponent β hbar P 0 q) *
          ((1 + 1 / a k) * Real.exp (a k * q s k ^ 2)) := by
        gcongr
        exact abs_le_exp_sq (ha k) _
    _ = (1 + 1 / a k) * Real.exp (-S.cavityExponent β hbar P 0 q + a k * q s k ^ 2) := by
        rw [Real.exp_add]
        ring
    _ ≤ (1 + 1 / a k) * Real.exp (∑ s, ∑ k, -a k * q s k ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h5
        simp only [neg_mul, Finset.sum_neg_distrib]
        linarith

lemma prefactor_pos (hβ : 0 < β) (hħ : 0 < hbar) {m : ℝ} (hm : 0 < m) :
    0 < beadPrefactor β hbar P m := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The Boltzmann factor of the bare matter path is integrable when `Z_mat` is finite. -/
lemma integrable_matter_exp {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ : S.Zmat β hbar P ≠ ∞) :
    Integrable fun x : Fin P → S.Conf => Real.exp (-S.matterExponent β hbar P x) := by
  have hm := measurable_matterExponent (P := P) hS β hbar
  have hpre : 0 < ∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun a _ => prefactor_pos hβ hħ (hS.mass_pos i a)
  rw [PFSystem.Zmat, PFSystem.matterMeasure, Measure.smul_apply, withDensity_apply _ .univ,
    Measure.restrict_univ, smul_eq_mul] at hZ
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  exact lt_top_iff_ne_top.mpr fun h => hZ (by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpre).ne'])

end OpticalCavityChemistryParadox.BeadSymmetry
