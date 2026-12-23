-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.BeadPartition

import OpticalCavityChemistryParadox.Phys.BeadBarrier.Ratio
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- The free cavity, the bare matter in the centroid window and the dressed environment all have
positive partition functions. -/
private lemma partition_pos (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) (Q : S.Conf → ℝ) (I : Set ℝ)
    (hI0 : S.ZmatOn β hbar P (S.centroidEvent P Q I) ≠ 0) :
    0 < (S.ZcavFree β hbar P).toReal ∧
      0 < (S.ZmatOn β hbar P (S.centroidEvent P Q I)).toReal ∧
      0 < BeadBarrier.envZ β hbar P S C := by
  have := BeadBarrier.isProbabilityMeasure_matterLaw S hZ0 hZ
  have hc := ZcavFree_ne_zero_ne_top (P := P) S hS hβ hħ
  exact ⟨ENNReal.toReal_pos hc.1 hc.2, ENNReal.toReal_pos hI0 (BeadBarrier.ZmatOn_ne_top S hZ _),
    BeadBarrier.integral_exp_neg_quad_pos S Cᶜ hdip'⟩

/-- The barrier shift is the difference of the logarithms of the ratios of Eq. (11). -/
private lemma barrierShift_eq (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ) (hIR : MeasurableSet IR)
    (hITS : MeasurableSet ITS) (hIR0 : S.ZmatOn β hbar P (S.centroidEvent P Q IR) ≠ 0)
    (hITS0 : S.ZmatOn β hbar P (S.centroidEvent P Q ITS) ≠ 0) :
    S.barrierShift β hbar P Q IR ITS =
      1 / β * Real.log (S.condAvg β hbar P Q IR (BeadBarrier.ratioIntegrand β hbar P S C)) -
        1 / β * Real.log (S.condAvg β hbar P Q ITS (BeadBarrier.ratioIntegrand β hbar P S C)) := by
  have key : ∀ I : Set ℝ, MeasurableSet I → S.ZmatOn β hbar P (S.centroidEvent P Q I) ≠ 0 →
      S.FPFAt β hbar P Q I = S.FmatAt β hbar P Q I - 1 / β *
        (Real.log (S.ZcavFree β hbar P).toReal + Real.log (BeadBarrier.envZ β hbar P S C) +
          Real.log (S.condAvg β hbar P Q I (BeadBarrier.ratioIntegrand β hbar P S C))) := by
    intro I hI hI0
    obtain ⟨hc, hz, he⟩ := partition_pos S hS hβ hħ hZ0 hZ C hdip' Q I hI0
    have hr := BeadBarrier.ratio_pos S hS hZ0 hZ hdip hdip' hI0
    unfold PFSystem.FPFAt PFSystem.FmatAt freeEnergy
    rw [BeadBarrier.ZPFOn_centroid_toReal S hS hβ hħ hZ0 hZ hdip hdip' hC hQm hQ hI hI0,
      Real.log_mul hc.ne' (by positivity), Real.log_mul hz.ne' (by positivity),
      Real.log_mul he.ne' hr.ne']
    ring
  rw [PFSystem.barrierShift, key IR hIR hIR0, key ITS hITS hITS0]
  ring

/-- `e^{-ℬ} e^{-2 Re ∑ A* B}` is bounded by `e^{𝒜}`, so the dressed environment average exists for
every reacting-unit path, and the normalization is positive. -/
theorem dressed_integrable (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    0 < ∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P ∧
      ∀ x, Integrable (fun x' => Real.exp (-S.quadAction β hbar P Cᶜ x') *
        Real.exp (-2 * S.crossTerm β hbar P C x x')) (S.matterLaw β hbar P) := by
  have := BeadBarrier.isProbabilityMeasure_matterLaw S hZ0 hZ
  exact ⟨BeadBarrier.integral_exp_neg_quad_pos S Cᶜ hdip',
    fun x => BeadBarrier.integrable_dressedWeight S C hdip hdip' x⟩

/-- **Theorem 3.1(c), Eq. (11).** Under cavity-only coupling the ratio of the partition function of
the full system to that with the reacting unit decoupled, both restricted to a window of positive
bare weight for the centroid of a reaction coordinate of the reacting unit, is
`⟨e^{-𝒜} E_{P̃_env}[e^{-2 Re ∑ A* B}]⟩_{mat|Q}`. -/
theorem bead_partition_ratio (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (I : Set ℝ) (hI : MeasurableSet I)
    (hI0 : S.ZmatOn β hbar P (S.centroidEvent P Q I) ≠ 0) :
    (S.ZPFOn β hbar P (S.centroidEvent P Q I)).toReal /
        ((S.decouple C).ZPFOn β hbar P (S.centroidEvent P Q I)).toReal =
      S.condAvg β hbar P Q I fun x => Real.exp (-S.quadAction β hbar P C x) *
        S.dressedEnv β hbar P C fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x') := by
  have h1 := BeadBarrier.ZPFOn_centroid_toReal S hS hβ hħ hZ0 hZ hdip hdip' hC hQm hQ hI hI0
  have h2 := BeadBarrier.decouple_ZPFOn_centroid_toReal S hS hβ hħ hZ0 hZ hdip' hC hQm hQ hI
  obtain ⟨hc, hz, he⟩ := partition_pos S hS hβ hħ hZ0 hZ C hdip' Q I hI0
  refine (congrArg₂ (· / ·) h1 h2).trans ?_
  change _ = S.condAvg β hbar P Q I (BeadBarrier.ratioIntegrand β hbar P S C)
  field_simp

/-- Under cavity-only coupling, and for a window of positive bare weight for the centroid of a
reaction coordinate of the reacting unit, the reference with the reacting unit decoupled differs
from bare matter by a constant that does not depend on the reaction coordinate:
`F_PF^{(∖C)}(Q) = F_mat(Q) + ΔF_env^PF + F_{cav,free}`. -/
theorem bead_decoupled_reference (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (I : Set ℝ) (hI : MeasurableSet I)
    (hI0 : S.ZmatOn β hbar P (S.centroidEvent P Q I) ≠ 0) :
    freeEnergy β ((S.decouple C).ZPFOn β hbar P (S.centroidEvent P Q I)) =
      S.FmatAt β hbar P Q I + (S.decouple C).ΔFPF β hbar P + freeEnergy β (S.ZcavFree β hbar P) := by
  obtain ⟨hc, hz, he⟩ := partition_pos S hS hβ hħ hZ0 hZ C hdip' Q I hI0
  have hZpos : 0 < (S.Zmat β hbar P).toReal := ENNReal.toReal_pos hZ0 hZ
  have h1 : freeEnergy β ((S.decouple C).ZPFOn β hbar P (S.centroidEvent P Q I)) =
      -(1 / β) * (Real.log (S.ZcavFree β hbar P).toReal +
        (Real.log (S.ZmatOn β hbar P (S.centroidEvent P Q I)).toReal +
          Real.log (BeadBarrier.envZ β hbar P S C))) := by
    refine (congrArg (fun t => -(1 / β) * Real.log t)
      (BeadBarrier.decouple_ZPFOn_centroid_toReal S hS hβ hħ hZ0 hZ hdip' hC hQm hQ hI)).trans ?_
    rw [Real.log_mul hc.ne' (by positivity), Real.log_mul hz.ne' he.ne']
  have h2 : freeEnergy β ((S.decouple C).ZPF β hbar P) =
      -(1 / β) * (Real.log (S.ZcavFree β hbar P).toReal +
        (Real.log (S.Zmat β hbar P).toReal + Real.log (BeadBarrier.envZ β hbar P S C))) := by
    refine (congrArg (fun t => -(1 / β) * Real.log t)
      (BeadBarrier.decouple_ZPF_toReal S hS hβ hħ hZ0 hZ hdip')).trans ?_
    rw [Real.log_mul hc.ne' (by positivity), Real.log_mul hZpos.ne' he.ne']
  have h3 : (S.decouple C).ΔFPF β hbar P = freeEnergy β ((S.decouple C).ZPF β hbar P) -
      (freeEnergy β (S.Zmat β hbar P) + freeEnergy β (S.ZcavFree β hbar P)) := rfl
  rw [h1, h3, h2]
  unfold PFSystem.FmatAt freeEnergy
  ring

/-- Imaginary-time translation invariance of the dressed environment gives `E_{P̃_env}[B_k^{(n)}] = 0`
for every `n ≠ 0`, also in polar and non-centrosymmetric liquids, and hence by Jensen
`E_{P̃_env}[e^{-2 Re ∑ A* B}] ≥ 1`. -/
theorem bead_environment_mean (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) :
    (∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => (Real.exp (-S.quadAction β hbar P Cᶜ x) : ℂ) *
        S.scaledMode β hbar P Cᶜ k n x) (S.matterLaw β hbar P) ∧
      ∫ x, (Real.exp (-S.quadAction β hbar P Cᶜ x) : ℂ) * S.scaledMode β hbar P Cᶜ k n x
        ∂S.matterLaw β hbar P = 0) ∧
    ∀ x, 1 ≤ S.dressedEnv β hbar P C fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x') := by
  have := BeadBarrier.isProbabilityMeasure_matterLaw S hZ0 hZ
  exact ⟨fun k n hn => ⟨BeadBarrier.integrable_exp_mul_mode S Cᶜ hdip' k hn,
    BeadBarrier.integral_exp_mul_mode S Cᶜ hS hdip' k hn⟩,
    fun x => BeadBarrier.one_le_dressedEnv S C hS hdip hdip' x⟩

/-- **Theorem 3.1(c), Eq. (9), for `P` beads.** Two-sided barrier-shift bound for `2 C_env ≤ 1`.
Assumed are cavity-only coupling, a reaction coordinate that depends on the reacting unit only, two
centroid windows of positive bare weight, a sub-Gaussian environment with constant `C_env`, and a
finite average of the action `𝒜` in both windows. -/
theorem bead_barrier_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ) (hIR : MeasurableSet IR)
    (hITS : MeasurableSet ITS) (hIR0 : S.ZmatOn β hbar P (S.centroidEvent P Q IR) ≠ 0)
    (hITS0 : S.ZmatOn β hbar P (S.centroidEvent P Q ITS) ≠ 0)
    (hAR : Integrable (S.quadAction β hbar P C)
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q IR)))
    (hATS : Integrable (S.quadAction β hbar P C)
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q ITS)))
    {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv) (hCenv : 2 * Cenv ≤ 1) :
    -(1 / β) * S.condAvg β hbar P Q IR (S.quadAction β hbar P C) ≤
        S.barrierShift β hbar P Q IR ITS ∧
      S.barrierShift β hbar P Q IR ITS ≤
        1 / β * S.condAvg β hbar P Q ITS (S.quadAction β hbar P C) := by
  have hb : 0 ≤ 1 / β := by positivity
  have hR1 := mul_le_mul_of_nonneg_left
    (BeadBarrier.neg_condAvg_le_log_ratio S hS hZ0 hZ hdip hdip' hIR0 hAR) hb
  have hT1 := mul_le_mul_of_nonneg_left
    (BeadBarrier.neg_condAvg_le_log_ratio S hS hZ0 hZ hdip hdip' hITS0 hATS) hb
  have hR2 := mul_nonpos_of_nonneg_of_nonpos hb
    (BeadBarrier.log_ratio_nonpos S hS hZ0 hZ hdip hdip' hIR0 hsub hCenv)
  have hT2 := mul_nonpos_of_nonneg_of_nonpos hb
    (BeadBarrier.log_ratio_nonpos S hS hZ0 hZ hdip hdip' hITS0 hsub hCenv)
  rw [barrierShift_eq S hS hβ hħ hZ0 hZ C hdip hdip' hC Q hQm hQ IR ITS hIR hITS hIR0 hITS0]
  constructor <;> linarith

/-- **Theorem 3.1(c), Eq. (10), for `P` beads.** Two-sided barrier-shift bound for `2 C_env > 1`,
with the cumulant generating function `Λ_Q(2 C_env - 1)`. Assumed are cavity-only coupling, a
reaction coordinate that depends on the reacting unit only, two centroid windows of positive bare
weight, a sub-Gaussian environment with constant `C_env`, and that `e^{(2 C_env - 1) 𝒜}` is
integrable in both windows. -/
theorem bead_barrier_bound_general (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Measurable Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ) (hIR : MeasurableSet IR)
    (hITS : MeasurableSet ITS) (hIR0 : S.ZmatOn β hbar P (S.centroidEvent P Q IR) ≠ 0)
    (hITS0 : S.ZmatOn β hbar P (S.centroidEvent P Q ITS) ≠ 0)
    {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv) (hCenv : 1 < 2 * Cenv)
    (hER : Integrable (fun x => Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x))
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q IR)))
    (hETS : Integrable (fun x => Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x))
      (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q ITS))) :
    0 ≤ S.condCumulant β hbar P C Q IR (2 * Cenv - 1) ∧
      0 ≤ S.condCumulant β hbar P C Q ITS (2 * Cenv - 1) ∧
      -(1 / β) * S.condAvg β hbar P Q IR (S.quadAction β hbar P C) -
          S.condCumulant β hbar P C Q ITS (2 * Cenv - 1) ≤ S.barrierShift β hbar P Q IR ITS ∧
      S.barrierShift β hbar P Q IR ITS ≤
        1 / β * S.condAvg β hbar P Q ITS (S.quadAction β hbar P C) +
          S.condCumulant β hbar P C Q IR (2 * Cenv - 1) := by
  have hb : 0 ≤ 1 / β := by positivity
  have ha : 0 < 2 * Cenv - 1 := by linarith
  have hAR := BeadBarrier.integrable_quadAction_of_exp S hdip ha hER
  have hATS := BeadBarrier.integrable_quadAction_of_exp S hdip ha hETS
  have hR1 := mul_le_mul_of_nonneg_left
    (BeadBarrier.neg_condAvg_le_log_ratio S hS hZ0 hZ hdip hdip' hIR0 hAR) hb
  have hT1 := mul_le_mul_of_nonneg_left
    (BeadBarrier.neg_condAvg_le_log_ratio S hS hZ0 hZ hdip hdip' hITS0 hATS) hb
  have hR2 := mul_le_mul_of_nonneg_left
    (BeadBarrier.log_ratio_le S hS hZ0 hZ hdip hdip' hIR0 hsub hER) hb
  have hT2 := mul_le_mul_of_nonneg_left
    (BeadBarrier.log_ratio_le S hS hZ0 hZ hdip hdip' hITS0 hsub hETS) hb
  refine ⟨BeadBarrier.condCumulant_nonneg S hZ0 hZ hIR0 hβ ha.le hER,
    BeadBarrier.condCumulant_nonneg S hZ0 hZ hITS0 hβ ha.le hETS, ?_⟩
  rw [barrierShift_eq S hS hβ hħ hZ0 hZ C hdip hdip' hC Q hQm hQ IR ITS hIR hITS hIR0 hITS0]
  unfold PFSystem.condCumulant
  constructor <;> linarith

/-- **Theorem 3.1(c).** `β⁻¹ ⟨𝒜⟩_{mat|Q} ≤ ½ α_max C_C M N_TS / N` for `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`, from the reacting-unit fluctuation bound
`∑_{n≠0} w_k ⟨|M_{k,C}^{(n)}|²⟩_{mat|Q} ≤ C_C N_TS`, where `N_TS = |C|`. -/
theorem bead_action_average_bound (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) {α : Fin S.M → ℝ} {α_max : ℝ}
    (hscal : S.HasScaling α α_max) (Q : S.Conf → ℝ) (I : Set ℝ) {C_C : ℝ}
    (hint : ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2)
        (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)))
    (hfluct : ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
      S.condAvg β hbar P Q I (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2) ≤
        C_C * C.card) :
    Integrable (S.quadAction β hbar P C)
        (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) ∧
      1 / β * S.condAvg β hbar P Q I (S.quadAction β hbar P C) ≤
        1 / 2 * α_max * C_C * (S.M * C.card / S.N) := by
  have hN : 0 < (S.N : ℝ) := Nat.cast_pos.mpr hscal.N_pos
  set ν := ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I) with hν
  have hquad : S.quadAction β hbar P C = fun x => ∑ k, ∑ n ∈ Finset.univ.erase (0 : Fin P),
      β / 2 * S.lam k ^ 2 * S.beadWeight β hbar P k n *
        ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2 :=
    funext fun x => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ =>
      BeadBarrier.norm_sq_scaledMode S hS hβ hħ C k n x
  have hi : ∀ k, ∀ n ∈ Finset.univ.erase (0 : Fin P), Integrable (fun x : Fin P → S.Conf =>
      β / 2 * S.lam k ^ 2 * S.beadWeight β hbar P k n *
        ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2) ν := fun k n hn =>
    (hint k n (Finset.ne_of_mem_erase hn)).const_mul _
  have hmean : S.condAvg β hbar P Q I (S.quadAction β hbar P C) =
      ∑ k, β / 2 * S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
        S.condAvg β hbar P Q I (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2) := by
    rw [hquad]
    unfold PFSystem.condAvg
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ (hi k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ (hi k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
    ring
  refine ⟨hquad ▸ integrable_finsetSum _ fun k _ => integrable_finsetSum _ (hi k), ?_⟩
  have hterm : ∀ k, S.lam k ^ 2 * ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
      S.condAvg β hbar P Q I (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2) ≤
        α_max / S.N * (C_C * C.card) := by
    intro k
    have h0 : 0 ≤ ∑ n ∈ Finset.univ.erase (0 : Fin P), S.beadWeight β hbar P k n *
        S.condAvg β hbar P Q I (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (BeadBarrier.beadWeight_nonneg S hS hβ hħ k n)
        (integral_nonneg fun x => sq_nonneg _)
    rw [hscal.lam_sq k]
    exact mul_le_mul (div_le_div_of_nonneg_right (hscal.α_le k) hN.le) (hfluct k) h0
      (div_nonneg ((hscal.α_nonneg k).trans (hscal.α_le k)) hN.le)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hmean]
  simp_rw [mul_assoc (β / 2)]
  rw [← Finset.mul_sum, ← mul_assoc, show 1 / β * (β / 2) = 1 / 2 by field_simp]
  calc _ ≤ 1 / 2 * (S.M * (α_max / S.N * (C_C * C.card))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

/-- **Theorem 3.1(c), conclusion.** Assume `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, cavity-only
coupling, a reaction coordinate that depends on the reacting unit only, two centroid windows of
positive bare weight, a sub-Gaussian environment with constant `C_env`, and the bound `C_C N_TS`, for
every mode, on the weighted dipole fluctuations of the reacting unit conditioned on each window. If `2 C_env ≤ 1`,
then `|ΔΔF‡| ≤ ½ α_max C_C M N_TS / N`. If `2 C_env > 1`, assume also in both windows that
`e^{(2 C_env - 1) 𝒜}` is integrable and `Λ_Q(2 C_env - 1) ≤ C_Λ M N_TS / N`. Then
`|ΔΔF‡| ≤ (½ α_max C_C + C_Λ) M N_TS / N`. The theorem is about one system. For a family of systems
the bound has the order `M N_TS / N` if `α_max`, `C_C` and `C_Λ` are the same for all of them. -/
theorem bead_barrier_scaling (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hC : S.CavityOnlyCoupling C) {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max)
    (Q : S.Conf → ℝ) (hQm : Measurable Q) (hQ : DependsOn Q (C : Set (Fin S.N)))
    (IR ITS : Set ℝ) (hIR : MeasurableSet IR) (hITS : MeasurableSet ITS)
    (hIR0 : S.ZmatOn β hbar P (S.centroidEvent P Q IR) ≠ 0)
    (hITS0 : S.ZmatOn β hbar P (S.centroidEvent P Q ITS) ≠ 0) {C_C : ℝ}
    (hint : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k (n : Fin P), n ≠ 0 →
      Integrable (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2)
        (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)))
    (hfluct : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P),
      S.beadWeight β hbar P k n * S.condAvg β hbar P Q I
        (fun x => ‖dftCoeff (fun s => S.dipOn C k (x s)) n‖ ^ 2) ≤ C_C * C.card)
    {Cenv : ℝ} (hsub : S.SubGaussianEnv β hbar P C Cenv) :
    (2 * Cenv ≤ 1 → |S.barrierShift β hbar P Q IR ITS| ≤
      1 / 2 * α_max * C_C * (S.M * C.card / S.N)) ∧
    ∀ CΛ : ℝ, 1 < 2 * Cenv →
      (∀ I ∈ ({IR, ITS} : Set (Set ℝ)),
        Integrable (fun x => Real.exp ((2 * Cenv - 1) * S.quadAction β hbar P C x))
          (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) ∧
        S.condCumulant β hbar P C Q I (2 * Cenv - 1) ≤ CΛ * (S.M * C.card / S.N)) →
      |S.barrierShift β hbar P Q IR ITS| ≤
        (1 / 2 * α_max * C_C + CΛ) * (S.M * C.card / S.N) := by
  have hR : IR ∈ ({IR, ITS} : Set (Set ℝ)) := Set.mem_insert _ _
  have hT : ITS ∈ ({IR, ITS} : Set (Set ℝ)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hAR, hbR⟩ := bead_action_average_bound S hS hβ hħ hZ0 hZ C hdip hscal Q IR
    (hint IR hR) (hfluct IR hR)
  obtain ⟨hATS, hbT⟩ := bead_action_average_bound S hS hβ hħ hZ0 hZ C hdip hscal Q ITS
    (hint ITS hT) (hfluct ITS hT)
  refine ⟨fun hCenv => ?_, fun CΛ hCenv hcum => ?_⟩
  · obtain ⟨hlo, hhi⟩ := bead_barrier_bound S hS hβ hħ hZ0 hZ C hdip hdip' hC Q hQm hQ IR ITS
      hIR hITS hIR0 hITS0 hAR hATS hsub hCenv
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨-, -, hlo, hhi⟩ := bead_barrier_bound_general S hS hβ hħ hZ0 hZ C hdip hdip' hC Q hQm
      hQ IR ITS hIR hITS hIR0 hITS0 hsub hCenv (hcum IR hR).1 (hcum ITS hT).1
    have hcR := (hcum IR hR).2
    have hcT := (hcum ITS hT).2
    rw [add_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end OpticalCavityChemistryParadox
