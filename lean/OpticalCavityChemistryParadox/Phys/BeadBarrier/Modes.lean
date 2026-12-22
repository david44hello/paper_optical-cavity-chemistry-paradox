-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.BeadBarrier.Mixing

import Mathlib

@[expose] public section

/-! # The quadratic functionals of the reacting unit and of the environment

Algebra and measurability of `𝒜`, `ℬ` and the cross term, their behavior under mixing of two paths
and under cyclic relabeling of the beads, and the effective action as `𝒜 + ℬ + 2 Re ∑ A* B`. -/

namespace OpticalCavityChemistryParadox.BeadBarrier

open scoped BigOperators ENNReal
open MeasureTheory

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### Discrete Fourier coefficients -/

omit [NeZero P] in
lemma dftCoeff_add (f g : Fin P → ℝ) (n : Fin P) :
    dftCoeff (fun s => f s + g s) n = dftCoeff f n + dftCoeff g n := by
  unfold dftCoeff
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  ring

omit [NeZero P] in
lemma measurable_dftCoeff (n : Fin P) : Measurable fun f : Fin P → ℝ => dftCoeff f n := by
  unfold dftCoeff
  fun_prop

/-- The phase `e^{2πi n/P}` picked up by the `n`-th mode under a shift by one bead. -/
noncomputable def beadPhase (n : Fin P) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) / (P : ℂ))

lemma beadPhase_ne_one {n : Fin P} (hn : n ≠ 0) : beadPhase n ≠ 1 := by
  intro h
  rw [beadPhase, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have h2 : (n.1 : ℂ) = (m : ℂ) * P := by
    have hpi := Complex.two_pi_I_ne_zero
    field_simp at hm
    linear_combination hm
  have h3 : (n.1 : ℤ) = m * P := by exact_mod_cast h2
  have hn0 : 0 < n.1 := Nat.pos_of_ne_zero fun h => hn (Fin.ext (by simpa using h))
  have hlt := n.2
  have hm1 : 0 < m := by
    by_contra hneg
    have : m * (P : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (by positivity)
    omega
  have : (P : ℤ) ≤ m * P := le_mul_of_one_le_left (by positivity) hm1
  omega

omit [NeZero P] in
lemma norm_beadPhase (n : Fin P) : ‖beadPhase n‖ = 1 := by
  rw [beadPhase, show 2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) / (P : ℂ) =
    ((2 * Real.pi * n.1 / P : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Shifting the beads multiplies the `n`-th Fourier coefficient by a phase. -/
lemma dftCoeff_shift (f : Fin P → ℝ) (n : Fin P) :
    dftCoeff f n = beadPhase n * dftCoeff (fun s => f (s + 1)) n := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have key : ∀ s : Fin P,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * ((s + 1 : Fin P).1 : ℂ) / (P : ℂ)) =
        beadPhase n *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (P : ℂ)) := by
    intro s
    rw [beadPhase, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    have h1 : (s + 1 : Fin P).1 = (s.1 + 1) % P := by
      rw [Fin.val_add, show ((1 : Fin P) : ℕ) = 1 % P from rfl, Nat.add_mod_mod]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, s.1 + 1 = P * m + (s + 1 : Fin P).1 :=
      ⟨(s.1 + 1) / P, by rw [h1]; exact (Nat.div_add_mod _ _).symm⟩
    have h3 : ((s.1 : ℂ) + 1) = P * (m : ℂ) + ((s + 1 : Fin P).1 : ℂ) := by
      exact_mod_cast hm
    refine ⟨-((n.1 : ℤ) * (m : ℤ)), ?_⟩
    rw [show ((s + 1 : Fin P).1 : ℂ) = ((s.1 : ℂ) + 1) - P * (m : ℂ) by rw [h3]; ring]
    push_cast
    field_simp
    ring
  unfold dftCoeff
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (1 : Fin P))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Equiv.coe_addRight, key, mul_assoc]

/-! ### Weights -/

lemma beadWeight_nonneg (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (k : Fin S.M) (n : Fin P) : 0 ≤ S.beadWeight β hbar P k n := by
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne P))
  have hν : 0 ≤ ringPolymerFreq P β hbar n := by
    unfold ringPolymerFreq
    refine mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [div_le_iff₀ hP]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast n.2.le) Real.pi_pos.le
  have hγ := hS.γhat_nonneg k _ hν
  unfold PFSystem.beadWeight matsubaraWeight
  positivity

lemma coeff_nonneg (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (k : Fin S.M) (n : Fin P) : 0 ≤ β / 2 * S.lam k ^ 2 * S.beadWeight β hbar P k n :=
  mul_nonneg (by positivity) (beadWeight_nonneg S hS hβ hħ k n)

lemma norm_sq_sqrt_mul {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : ‖(Real.sqrt c : ℂ) * z‖ ^ 2 = c * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc]

lemma norm_sq_scaledMode (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (C : Finset (Fin S.N)) (k : Fin S.M) (n : Fin P) (x : Fin P → S.Conf) :
    ‖S.scaledMode β hbar P C k n x‖ ^ 2 = β / 2 * S.lam k ^ 2 * S.beadWeight β hbar P k n *
      ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2 :=
  norm_sq_sqrt_mul (coeff_nonneg S hS hβ hħ k n) _

/-! ### Quadratic functionals -/

lemma quadAction_nonneg (S : PFSystem) (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    0 ≤ S.quadAction β hbar P C x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `𝒜[x] + ℬ[x'] + 2 Re ∑ A* B = ∑ |A + B|²`. -/
lemma quad_add_cross (S : PFSystem) (C : Finset (Fin S.N)) (x x' : Fin P → S.Conf) :
    S.quadAction β hbar P C x + S.quadAction β hbar P Cᶜ x' + 2 * S.crossTerm β hbar P C x x' =
      ∑ k, ∑ n ∈ Finset.univ.erase (0 : Fin P),
        ‖S.scaledMode β hbar P C k n x + S.scaledMode β hbar P Cᶜ k n x'‖ ^ 2 := by
  unfold PFSystem.quadAction PFSystem.crossTerm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  generalize S.scaledMode β hbar P C k n x = a
  generalize S.scaledMode β hbar P Cᶜ k n x' = b
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

lemma quad_add_cross_nonneg (S : PFSystem) (C : Finset (Fin S.N)) (x x' : Fin P → S.Conf) :
    0 ≤ S.quadAction β hbar P C x + S.quadAction β hbar P Cᶜ x' +
      2 * S.crossTerm β hbar P C x x' := by
  rw [quad_add_cross]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero P] in
lemma dip_eq_dipOn_add (S : PFSystem) (C : Finset (Fin S.N)) (k : Fin S.M) (x : S.Conf) :
    S.dip k x = S.dipOn C k x + S.dipOn Cᶜ k x := by
  unfold PFSystem.dip PFSystem.dipOn
  exact (Finset.sum_add_sum_compl C _).symm

/-- The effective action of the full system: `ΔS_eff/ħ = 𝒜 + ℬ + 2 Re ∑ A* B`. -/
lemma effectiveAction_eq (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    S.effectiveAction β hbar P x / hbar =
      S.quadAction β hbar P C x + S.quadAction β hbar P Cᶜ x + 2 * S.crossTerm β hbar P C x x := by
  rw [quad_add_cross]
  unfold PFSystem.effectiveAction
  rw [show ∀ t : ℝ, β * hbar / 2 * t / hbar = β / 2 * t from fun t => by field_simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold PFSystem.scaledMode PFSystem.dipMode
  rw [← mul_add, ← dftCoeff_add, norm_sq_sqrt_mul (coeff_nonneg S hS hβ hħ k n)]
  simp_rw [dip_eq_dipOn_add S C]
  ring

omit [NeZero P] in
lemma decouple_dip (S : PFSystem) (C : Finset (Fin S.N)) (k : Fin S.M) (x : S.Conf) :
    (S.decouple C).dip k x = S.dipOn Cᶜ k x := by
  change ∑ i, (if i ∈ C then 0 else S.u k i) * S.dipole i k (x i) = _
  unfold PFSystem.dipOn
  rw [← Finset.sum_add_sum_compl C]
  rw [Finset.sum_eq_zero fun i hi => by rw [ite_eq_left hi, zero_mul], zero_add]
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_compl.mp hi)]

lemma decouple_isPhysical (S : PFSystem) (hS : S.IsPhysical) (C : Finset (Fin S.N))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) : (S.decouple C).IsPhysical where
  mass_pos := hS.mass_pos
  ω_pos := hS.ω_pos
  lam_nonneg := hS.lam_nonneg
  γhat_nonneg := hS.γhat_nonneg
  measurable_V := hS.measurable_V
  measurable_dip := fun k => by
    have : (S.decouple C).dip k = S.dipOn Cᶜ k := funext fun x => decouple_dip S C k x
    rw [this]
    exact hdip' k

/-- The effective action with the reacting unit decoupled: `ΔS_eff/ħ = ℬ`. -/
lemma decouple_effectiveAction (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    (S.decouple C).effectiveAction β hbar P x / hbar = S.quadAction β hbar P Cᶜ x := by
  have h : (S.decouple C).effectiveAction β hbar P x = β * hbar / 2 * ∑ k, S.lam k ^ 2 *
      ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
        ‖dftCoeff (fun s => S.dipOn Cᶜ k (x s)) n‖ ^ 2 := by
    simp_rw [← decouple_dip]
    rfl
  rw [h, show ∀ t : ℝ, β * hbar / 2 * t / hbar = β / 2 * t from fun t => by field_simp,
    Finset.mul_sum]
  unfold PFSystem.quadAction
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_sq_scaledMode S hS hβ hħ]
  ring

/-! ### Mixing and shifting paths -/

omit [NeZero P] in
lemma dipOn_mix (S : PFSystem) (C : Finset (Fin S.N)) (k : Fin S.M) (x x' : Fin P → S.Conf)
    (s : Fin P) : S.dipOn C k (mixPath S P C x x' s) = S.dipOn C k (x s) :=
  Finset.sum_congr rfl fun i hi => by simp [mixPath, hi]

omit [NeZero P] in
lemma dipOn_compl_mix (S : PFSystem) (C : Finset (Fin S.N)) (k : Fin S.M) (x x' : Fin P → S.Conf)
    (s : Fin P) : S.dipOn Cᶜ k (mixPath S P C x x' s) = S.dipOn Cᶜ k (x' s) :=
  Finset.sum_congr rfl fun i hi => by simp [mixPath, Finset.mem_compl.mp hi]

omit [NeZero P] in
lemma scaledMode_mix (S : PFSystem) (C : Finset (Fin S.N)) (k : Fin S.M) (n : Fin P)
    (x x' : Fin P → S.Conf) :
    S.scaledMode β hbar P C k n (mixPath S P C x x') = S.scaledMode β hbar P C k n x := by
  unfold PFSystem.scaledMode
  simp_rw [dipOn_mix]

omit [NeZero P] in
lemma scaledMode_compl_mix (S : PFSystem) (C : Finset (Fin S.N)) (k : Fin S.M) (n : Fin P)
    (x x' : Fin P → S.Conf) :
    S.scaledMode β hbar P Cᶜ k n (mixPath S P C x x') = S.scaledMode β hbar P Cᶜ k n x' := by
  unfold PFSystem.scaledMode
  simp_rw [dipOn_compl_mix]

lemma quadAction_mix (S : PFSystem) (C : Finset (Fin S.N)) (x x' : Fin P → S.Conf) :
    S.quadAction β hbar P C (mixPath S P C x x') = S.quadAction β hbar P C x := by
  unfold PFSystem.quadAction
  simp_rw [scaledMode_mix]

lemma quadAction_compl_mix (S : PFSystem) (C : Finset (Fin S.N)) (x x' : Fin P → S.Conf) :
    S.quadAction β hbar P Cᶜ (mixPath S P C x x') = S.quadAction β hbar P Cᶜ x' := by
  unfold PFSystem.quadAction
  simp_rw [scaledMode_compl_mix]

lemma crossTerm_mix (S : PFSystem) (C : Finset (Fin S.N)) (x x' : Fin P → S.Conf) :
    S.crossTerm β hbar P C (mixPath S P C x x') (mixPath S P C x x') =
      S.crossTerm β hbar P C x x' := by
  unfold PFSystem.crossTerm
  simp_rw [scaledMode_mix, scaledMode_compl_mix]

omit [NeZero P] in
lemma mem_centroidEvent_mix (S : PFSystem) (C : Finset (Fin S.N)) {Q : S.Conf → ℝ}
    (hQ : DependsOn Q (C : Set (Fin S.N))) (I : Set ℝ) (x x' : Fin P → S.Conf) :
    mixPath S P C x x' ∈ S.centroidEvent P Q I ↔ x ∈ S.centroidEvent P Q I := by
  have h : ∀ s, Q (mixPath S P C x x' s) = Q (x s) := fun s =>
    hQ fun i hi => by simp [mixPath, Finset.mem_coe.mp hi]
  simp only [PFSystem.centroidEvent, Set.mem_ofPred_eq, h]

lemma scaledMode_shift (S : PFSystem) (C : Finset (Fin S.N)) (k : Fin S.M) (n : Fin P)
    (x : Fin P → S.Conf) :
    S.scaledMode β hbar P C k n x =
      beadPhase n * S.scaledMode β hbar P C k n (fun s => x (s + 1)) := by
  unfold PFSystem.scaledMode
  rw [dftCoeff_shift (fun s => S.dipOn C k (x s)) n]
  ring

lemma quadAction_shift (S : PFSystem) (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    S.quadAction β hbar P C (fun s => x (s + 1)) = S.quadAction β hbar P C x := by
  unfold PFSystem.quadAction
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [scaledMode_shift S C k n x, norm_mul, norm_beadPhase, one_mul]

/-! ### Measurability -/

omit [NeZero P] in
lemma measurable_scaledMode (S : PFSystem) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (k : Fin S.M) (n : Fin P) :
    Measurable (S.scaledMode β hbar P C k n) := by
  unfold PFSystem.scaledMode
  have hpath : Measurable fun (x : Fin P → S.Conf) s => S.dipOn C k (x s) :=
    Measurable.of_eval fun s => (hdip k).comp (measurable_pi_apply s)
  exact measurable_const.mul ((measurable_dftCoeff n).comp hpath)

lemma measurable_quadAction (S : PFSystem) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) : Measurable (S.quadAction β hbar P C) := by
  unfold PFSystem.quadAction
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun n _ =>
    ((measurable_scaledMode S C hdip k n).norm).pow_const 2

lemma measurable_crossTerm (S : PFSystem) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    Measurable fun p : (Fin P → S.Conf) × (Fin P → S.Conf) => S.crossTerm β hbar P C p.1 p.2 := by
  unfold PFSystem.crossTerm
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun n _ => ?_
  refine Complex.measurable_re.comp (Measurable.mul ?_ ?_)
  · exact Complex.continuous_conj.measurable.comp
      ((measurable_scaledMode S C hdip k n).comp measurable_fst)
  · exact (measurable_scaledMode S Cᶜ hdip' k n).comp measurable_snd

omit [NeZero P] in
lemma measurableSet_centroidEvent (S : PFSystem) {Q : S.Conf → ℝ} (hQm : Measurable Q)
    {I : Set ℝ} (hI : MeasurableSet I) : MeasurableSet (S.centroidEvent P Q I) := by
  have : Measurable fun x : Fin P → S.Conf => (P : ℝ)⁻¹ * ∑ s, Q (x s) :=
    measurable_const.mul
      (Finset.measurable_sum _ fun s _ => hQm.comp (measurable_pi_apply s))
  exact this hI

end OpticalCavityChemistryParadox.BeadBarrier
