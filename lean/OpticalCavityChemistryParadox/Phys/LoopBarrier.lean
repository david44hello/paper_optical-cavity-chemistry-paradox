-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.LoopEquilibrium

import Mathlib
import OpticalCavityChemistryParadox.Phys.LoopBarrier.Modes

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-! ### Averages over the dressed environment -/

section Environment

variable (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))

private lemma integrable_exp_neg_quadAction (hdip : ∀ k, Continuous (S.dipOn C k)) :
    Integrable (fun w => Real.exp (-loopQuadAction X C w)) X.law := by
  refine Integrable.of_bound (Real.measurable_exp.comp
    (LoopModes.measurable_loopQuadAction X C hdip).neg).aestronglyMeasurable 1
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (LoopModes.loopQuadAction_nonneg X C w))

private lemma env_partition_pos (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) :
    0 < ∫ w, Real.exp (-loopQuadAction X Cᶜ w) ∂X.law :=
  integral_exp_pos (integrable_exp_neg_quadAction X Cᶜ hdip')

private lemma exp_neg_mixAction_le_one (w w' : X.Ω) :
    ‖Real.exp (-LoopModes.mixAction X C w w')‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (LoopModes.mixAction_nonneg X C w w'))

private lemma measurable_exp_neg_mixAction (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) :
    Measurable fun z : X.Ω × X.Ω => Real.exp (-LoopModes.mixAction X C z.1 z.2) :=
  Real.measurable_exp.comp (LoopModes.measurable_mixAction X C hdip hdip').neg

private lemma integrable_exp_neg_mixAction (hdip : ∀ k, Continuous (S.dipOn C k))
    (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (w : X.Ω) :
    Integrable (fun w' => Real.exp (-LoopModes.mixAction X C w w')) X.law :=
  Integrable.of_bound ((measurable_exp_neg_mixAction X C hdip hdip').comp
    measurable_prodMk_left).aestronglyMeasurable 1
    (Eventually.of_forall fun w' => exp_neg_mixAction_le_one X C w w')

/-- `e^{-𝒜} E_env[e^{-2 Re ∑ A* B}] = E[e^{-∑ |A + B|²}] / E[e^{-ℬ}]`. -/
private lemma exp_neg_mul_dressedEnv (hS : S.IsPhysical) (hβ : 0 < β)
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (w : X.Ω) :
    Real.exp (-loopQuadAction X C w) *
        loopDressedEnv X C (fun w' => Real.exp (-2 * loopCrossTerm X C w w')) =
      (∫ w, Real.exp (-loopQuadAction X Cᶜ w) ∂X.law)⁻¹ *
        ∫ w', Real.exp (-LoopModes.mixAction X C w w') ∂X.law := by
  unfold loopDressedEnv
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
  simp only
  rw [← Real.exp_add, ← Real.exp_add, LoopModes.mixAction_eq X C hS hβ hdip hdip']
  congr 1
  ring

/-- The integrand of the partition function ratio is bounded and measurable. -/
private lemma integrable_exp_neg_mul_dressedEnv (hS : S.IsPhysical) (hβ : 0 < β)
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (μ : Measure X.Ω) [IsFiniteMeasure μ] :
    Integrable (fun w => Real.exp (-loopQuadAction X C w) *
      loopDressedEnv X C (fun w' => Real.exp (-2 * loopCrossTerm X C w w'))) μ := by
  simp_rw [exp_neg_mul_dressedEnv X C hS hβ hdip hdip']
  have hm := (measurable_exp_neg_mixAction X C hdip hdip').stronglyMeasurable.integral_prod_right'
    (ν := X.law)
  refine Integrable.const_mul (Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun w => ?_)) _
  refine (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun w' => exp_neg_mixAction_le_one X C w w')).trans ?_
  simp

private lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

private lemma integrable_exp_neg_mul_mode (hS : S.IsPhysical) (hβ : 0 < β)
    (hdip : ∀ k, Continuous (S.dipOn C k)) (k : Fin S.M) (n : {n : ℤ // n ≠ 0}) :
    Integrable (fun w => (Real.exp (-loopQuadAction X C w) : ℂ) * loopScaledMode X C k n w)
      X.law := by
  refine Integrable.of_bound ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    (LoopModes.measurable_loopQuadAction X C hdip).neg)).mul
    (LoopModes.measurable_scaledMode X C hdip k n)).aestronglyMeasurable 1
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := LoopModes.norm_sq_le_quadAction X C hS hβ hdip k n w
  have h2 := Real.add_one_le_exp (loopQuadAction X C w)
  have h3 : Real.exp (loopQuadAction X C w) * Real.exp (-loopQuadAction X C w) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : ‖loopScaledMode X C k n w‖ ≤ Real.exp (loopQuadAction X C w) := by
    nlinarith [sq_nonneg (‖loopScaledMode X C k n w‖ - 1)]
  nlinarith [Real.exp_pos (-loopQuadAction X C w)]

/-- Rotation invariance: the dressed mean of a mode with `n ≠ 0` vanishes. -/
private lemma integral_exp_neg_mul_mode (hdip : ∀ k, Continuous (S.dipOn C k)) (k : Fin S.M)
    (n : {n : ℤ // n ≠ 0}) :
    ∫ w, (Real.exp (-loopQuadAction X C w) : ℂ) * loopScaledMode X C k n w ∂X.law = 0 := by
  obtain ⟨a, ha⟩ := LoopModes.exists_fourier_neg_one (β := β) (hbar := hbar) n.2
  have hT := X.measurePreserving_rot a
  have hmeas : Measurable fun w =>
      (Real.exp (-loopQuadAction X C w) : ℂ) * loopScaledMode X C k n w :=
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      (LoopModes.measurable_loopQuadAction X C hdip).neg)).mul
      (LoopModes.measurable_scaledMode X C hdip k n)
  have h := integral_map (μ := X.law) hT.measurable.aemeasurable (f := fun w =>
    (Real.exp (-loopQuadAction X C w) : ℂ) * loopScaledMode X C k n w)
    hmeas.aestronglyMeasurable
  rw [hT.map_eq] at h
  simp only [LoopModes.loopQuadAction_rot, LoopModes.scaledMode_rot, ha, neg_mul, one_mul,
    mul_neg, integral_neg] at h
  exact self_eq_neg.1 h

/-- The dressed mean of `Re ∑_n A_k^{(n)*} B_k^{(n)}` vanishes for every fixed `A`. -/
private lemma cross_mode_mean (hS : S.IsPhysical) (hβ : 0 < β)
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (k : Fin S.M) (w : X.Ω) :
    Integrable (fun w' => Real.exp (-loopQuadAction X Cᶜ w') * ∑' n : {n : ℤ // n ≠ 0},
        (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re) X.law ∧
      ∫ w', Real.exp (-loopQuadAction X Cᶜ w') * ∑' n : {n : ℤ // n ≠ 0},
        (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re ∂X.law = 0 := by
  have hBm : Measurable fun w' => Real.exp (-loopQuadAction X Cᶜ w') :=
    Real.measurable_exp.comp (LoopModes.measurable_loopQuadAction X Cᶜ hdip').neg
  have htm : ∀ n : {n : ℤ // n ≠ 0}, Measurable fun w' =>
      (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re := fun n =>
    Complex.measurable_re.comp ((LoopModes.measurable_scaledMode X Cᶜ hdip' k n).const_mul _)
  have hsA := LoopModes.summable_scaledMode X C hS hβ hdip k w
  have hsB := fun w' => LoopModes.summable_scaledMode X Cᶜ hS hβ hdip' k w'
  have hbs : ∀ w', HasSum (fun n : {n : ℤ // n ≠ 0} => Real.exp (-loopQuadAction X Cᶜ w') *
      ((‖loopScaledMode X C k n w‖ ^ 2 + ‖loopScaledMode X Cᶜ k n w'‖ ^ 2) / 2))
      (Real.exp (-loopQuadAction X Cᶜ w') *
        ((∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2 +
          ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X Cᶜ k n w'‖ ^ 2) / 2)) := fun w' =>
    ((hsA.hasSum.add (hsB w').hasSum).div_const 2).mul_left _
  have hA0 : 0 ≤ ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2 :=
    tsum_nonneg fun _ => sq_nonneg _
  have hB0 : ∀ w', 0 ≤ ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X Cᶜ k n w'‖ ^ 2 := fun w' =>
    tsum_nonneg fun _ => sq_nonneg _
  have hBle : ∀ w', ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X Cᶜ k n w'‖ ^ 2 ≤
      loopQuadAction X Cᶜ w' := fun w' =>
    Finset.single_le_sum
      (f := fun k => ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X Cᶜ k n w'‖ ^ 2)
      (fun _ _ => tsum_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)
  have hbound : ∀ w', Real.exp (-loopQuadAction X Cᶜ w') *
        ((∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2 +
          ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X Cᶜ k n w'‖ ^ 2) / 2) ≤
      (∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2 + 1) / 2 := by
    intro w'
    have h1 := mul_exp_neg_le_one (loopQuadAction X Cᶜ w')
    have h2 : Real.exp (-loopQuadAction X Cᶜ w') ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (LoopModes.loopQuadAction_nonneg X Cᶜ w'))
    have h3 := mul_le_mul_of_nonneg_left (hBle w') (Real.exp_pos (-loopQuadAction X Cᶜ w')).le
    have h4 := mul_le_mul_of_nonneg_right h2 hA0
    linarith
  have hBtm : Measurable fun w' =>
      ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X Cᶜ k n w'‖ ^ 2 :=
    Measurable.tsum fun n => (LoopModes.measurable_scaledMode X Cᶜ hdip' k n).norm.pow_const 2
  have hbi : Integrable (fun w' => Real.exp (-loopQuadAction X Cᶜ w') *
      ((∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2 +
        ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X Cᶜ k n w'‖ ^ 2) / 2)) X.law := by
    refine Integrable.of_bound
      (hBm.mul ((measurable_const.add hBtm).div_const 2)).aestronglyMeasurable
      ((∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2 + 1) / 2)
      (Eventually.of_forall fun w' => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (add_nonneg hA0 (hB0 w')) zero_le_two))]
    exact hbound w'
  have hterm : ∀ (n : {n : ℤ // n ≠ 0}) (w' : X.Ω),
      ‖Real.exp (-loopQuadAction X Cᶜ w') *
        (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re‖ ≤
      Real.exp (-loopQuadAction X Cᶜ w') *
        ((‖loopScaledMode X C k n w‖ ^ 2 + ‖loopScaledMode X Cᶜ k n w'‖ ^ 2) / 2) := by
    intro n w'
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (LoopModes.abs_re_star_mul_le _ _) (Real.exp_pos _).le
  have hlim : ∀ w', HasSum (fun n : {n : ℤ // n ≠ 0} => Real.exp (-loopQuadAction X Cᶜ w') *
      (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re)
      (Real.exp (-loopQuadAction X Cᶜ w') * ∑' n : {n : ℤ // n ≠ 0},
        (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re) := fun w' =>
    (LoopModes.summable_cross X C hS hβ hdip hdip' k w w').hasSum.mul_left _
  constructor
  · refine hbi.mono' (hBm.mul (Measurable.tsum htm)).aestronglyMeasurable
      (Eventually.of_forall fun w' => ?_)
    rw [← (hlim w').tsum_eq]
    exact tsum_of_norm_bounded (hbs w') fun n => hterm n w'
  · have hsum := hasSum_integral_of_dominated_convergence (μ := X.law)
      (fun (n : {n : ℤ // n ≠ 0}) w' => Real.exp (-loopQuadAction X Cᶜ w') *
        ((‖loopScaledMode X C k n w‖ ^ 2 + ‖loopScaledMode X Cᶜ k n w'‖ ^ 2) / 2))
      (fun n => (hBm.mul (htm n)).aestronglyMeasurable)
      (fun n => Eventually.of_forall (hterm n))
      (Eventually.of_forall fun w' => (hbs w').summable)
      (hbi.congr (Eventually.of_forall fun w' => (hbs w').tsum_eq.symm))
      (Eventually.of_forall hlim)
    have hzero : ∀ n : {n : ℤ // n ≠ 0}, ∫ w', Real.exp (-loopQuadAction X Cᶜ w') *
        (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re ∂X.law = 0 := by
      intro n
      have hi := (integrable_exp_neg_mul_mode X Cᶜ hS hβ hdip' k n).const_mul
        (star (loopScaledMode X C k n w))
      have h := Complex.reCLM.integral_comp_comm hi
      rw [integral_const_mul, integral_exp_neg_mul_mode X Cᶜ hdip' k n, mul_zero, map_zero] at h
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
      simp only [Complex.reCLM_apply]
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have hz : HasSum (fun n : {n : ℤ // n ≠ 0} => ∫ w', Real.exp (-loopQuadAction X Cᶜ w') *
        (star (loopScaledMode X C k n w) * loopScaledMode X Cᶜ k n w').re ∂X.law) 0 := by
      rw [funext hzero]
      exact hasSum_zero
    exact hsum.unique hz

private lemma cross_mean (hS : S.IsPhysical) (hβ : 0 < β)
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (w : X.Ω) :
    Integrable (fun w' => Real.exp (-loopQuadAction X Cᶜ w') * loopCrossTerm X C w w') X.law ∧
      ∫ w', Real.exp (-loopQuadAction X Cᶜ w') * loopCrossTerm X C w w' ∂X.law = 0 := by
  have h := fun k => cross_mode_mean X C hS hβ hdip hdip' k w
  unfold loopCrossTerm
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun k _ => (h k).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => (h k).1]
  exact Finset.sum_eq_zero fun k _ => (h k).2

/-- Jensen's inequality for the dressed environment. -/
private lemma one_le_dressedEnv (hS : S.IsPhysical) (hβ : 0 < β)
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) (w : X.Ω) :
    1 ≤ loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w') := by
  have hZ := env_partition_pos X C hdip'
  obtain ⟨hci, hc0⟩ := cross_mean X C hS hβ hdip hdip' w
  have hZi := integrable_exp_neg_quadAction X Cᶜ hdip'
  have hei : Integrable (fun w' => Real.exp (-loopQuadAction X Cᶜ w') *
      Real.exp (-2 * loopCrossTerm X C w w')) X.law := by
    refine ((integrable_exp_neg_mixAction X C hdip hdip' w).const_mul
      (Real.exp (loopQuadAction X C w))).congr (Eventually.of_forall fun w' => ?_)
    simp only
    rw [← Real.exp_add, ← Real.exp_add, LoopModes.mixAction_eq X C hS hβ hdip hdip']
    congr 1
    ring
  have hle := integral_mono (hZi.add (hci.const_mul (-2))) hei fun w' => by
    have h1 := Real.add_one_le_exp (-2 * loopCrossTerm X C w w')
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-loopQuadAction X Cᶜ w')).le
    simp only [Pi.add_apply]
    linarith
  simp only [Pi.add_apply] at hle
  rw [integral_add hZi (hci.const_mul (-2)), integral_const_mul, hc0, mul_zero, add_zero] at hle
  unfold loopDressedEnv
  have h := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hZ.le)
  rwa [inv_mul_cancel₀ hZ.ne'] at h

end Environment

/-- **Theorem 3.1(c), Eq. (11), continuous imaginary time.** Under cavity-only coupling, and for a
window `I` of positive probability for the centroid of a reaction coordinate `Q` of the reacting
unit, the full partition function at the window, divided by `Z_mat Z_{cav,free}`, is
`P_mat(I) ∫ e^{-ℬ}` times `⟨e^{-𝒜} E_{P̃_env}[e^{-2 Re ∑ A* B}]⟩_{mat|Q}`. The integral `∫ e^{-ℬ}`
does not depend on `Q`. That `P_mat(I) ∫ e^{-ℬ}` is the partition function with the reacting unit
decoupled from the cavity, divided by the same factor, is a remark and not part of the statement. -/
theorem loop_partition_ratio (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (Y : S.CavityLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hC : X.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Continuous Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (I : Set ℝ) (hI : MeasurableSet I)
    (hI0 : X.law (loopCentroidEvent X Q I) ≠ 0) :
    0 < ∫ w, Real.exp (-loopQuadAction X Cᶜ w) ∂X.law ∧
    loopZRatioOn X Y (loopCentroidEvent X Q I) =
      X.law.real (loopCentroidEvent X Q I) *
        (∫ w, Real.exp (-loopQuadAction X Cᶜ w) ∂X.law) *
        loopCondAvg X Q I fun w => Real.exp (-loopQuadAction X C w) *
          loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w') := by
  have hZ := env_partition_pos X C hdip'
  refine ⟨hZ, ?_⟩
  have hE := LoopModes.measurableSet_centroidEvent X Q hQm hI
  have hdipS : ∀ k, Continuous (S.dip k) := fun k => by
    have h := (hdip k).add (hdip' k)
    have he : S.dip k = fun x => S.dipOn C k x + S.dipOn Cᶜ k x :=
      funext fun x => (LoopModes.dipOn_add_compl C k x).symm
    rw [he]
    exact h
  have h1 : loopZRatioOn X Y (loopCentroidEvent X Q I) =
      ∫ w in loopCentroidEvent X Q I,
        ∫ w', Real.exp (-LoopModes.mixAction X C w w') ∂X.law ∂X.law := by
    rw [(loop_partition_identity hS hβ hħ hdipS X Y).2.2 _ hE,
      ← LoopModes.setIntegral_exp_mixAction X C hdip hdip' hC Q hQm hQ I hI]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [LoopModes.mixAction_diag X C hS hβ hħ hdip hdip' w, neg_div]
  have hP : X.law.real (loopCentroidEvent X Q I) ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hI0, measure_ne_top _ _⟩
  unfold loopCondAvg
  simp_rw [exp_neg_mul_dressedEnv X C hS hβ hdip hdip']
  rw [h1, integral_const_mul, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, ← measureReal_def]
  field_simp

/-- Rotation invariance gives `E_{P̃_env}[B_k^{(n)}] = 0` for `n ≠ 0`, and by Jensen
`E_{P̃_env}[e^{-2 Re ∑ A* B}] ≥ 1`. -/
theorem loop_environment_mean (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k)) :
    (∀ k (n : ℤ), n ≠ 0 →
      Integrable (fun w => (Real.exp (-loopQuadAction X Cᶜ w) : ℂ) *
        loopScaledMode X Cᶜ k n w) X.law ∧
      ∫ w, (Real.exp (-loopQuadAction X Cᶜ w) : ℂ) * loopScaledMode X Cᶜ k n w ∂X.law = 0) ∧
    ∀ w, 1 ≤ loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w') :=
  ⟨fun k n hn => ⟨integrable_exp_neg_mul_mode X Cᶜ hS hβ hdip' k ⟨n, hn⟩,
    integral_exp_neg_mul_mode X Cᶜ hdip' k ⟨n, hn⟩⟩, one_le_dressedEnv X C hS hβ hdip hdip'⟩

/-! ### The two Jensen steps at a fixed centroid window -/

/-- Bounds on `r = ⟨e^{-𝒜} G⟩` for a probability measure, with `G ≥ 1` and `G ≤ e^{2 c 𝒜}`. -/
private lemma ratio_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (hβ : 0 < β) {A G : α → ℝ} (hA0 : ∀ w, 0 ≤ A w) (hAm : Measurable A) (hG1 : ∀ w, 1 ≤ G w)
    (hint : Integrable (fun w => Real.exp (-A w) * G w) μ) {c : ℝ}
    (hsub : ∀ᵐ w ∂μ, G w ≤ Real.exp (2 * c * A w)) :
    0 < ∫ w, Real.exp (-A w) * G w ∂μ ∧
    (Integrable A μ →
      -(1 / β) * Real.log (∫ w, Real.exp (-A w) * G w ∂μ) ≤ 1 / β * ∫ w, A w ∂μ) ∧
    (2 * c ≤ 1 → 0 ≤ -(1 / β) * Real.log (∫ w, Real.exp (-A w) * G w ∂μ)) ∧
    (1 < 2 * c → Integrable (fun w => Real.exp ((2 * c - 1) * A w)) μ →
      Integrable A μ ∧ 0 ≤ 1 / β * Real.log (∫ w, Real.exp ((2 * c - 1) * A w) ∂μ) ∧
      -(1 / β * Real.log (∫ w, Real.exp ((2 * c - 1) * A w) ∂μ)) ≤
        -(1 / β) * Real.log (∫ w, Real.exp (-A w) * G w ∂μ)) := by
  have hinv : 0 < 1 / β := by positivity
  have hexpA : Integrable (fun w => Real.exp (-A w)) μ :=
    Integrable.of_bound (Real.measurable_exp.comp hAm.neg).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hA0 w)))
  have hlow : ∫ w, Real.exp (-A w) ∂μ ≤ ∫ w, Real.exp (-A w) * G w ∂μ :=
    integral_mono hexpA hint fun w => le_mul_of_one_le_right (Real.exp_pos _).le (hG1 w)
  have hpos : 0 < ∫ w, Real.exp (-A w) * G w ∂μ := (integral_exp_pos hexpA).trans_le hlow
  have hpt : ∀ᵐ w ∂μ, Real.exp (-A w) * G w ≤ Real.exp ((2 * c - 1) * A w) := by
    filter_upwards [hsub] with w hw
    refine (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨hpos, fun hA => ?_, fun hc => ?_, fun hc hexp => ?_⟩
  · have hjensen : Real.exp (∫ w, -A w ∂μ) ≤ ∫ w, Real.exp (-A w) ∂μ :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => Set.mem_univ _) hA.neg hexpA
    have hlog := Real.log_le_log (Real.exp_pos _) (hjensen.trans hlow)
    rw [Real.log_exp, integral_neg] at hlog
    have h := mul_le_mul_of_nonneg_left hlog hinv.le
    linarith
  · have h1 : ∫ w, Real.exp (-A w) * G w ∂μ ≤ 1 := by
      have h := integral_mono_ae hint (integrable_const (1 : ℝ)) (hpt.mono fun w hw =>
        hw.trans (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hA0 w))))
      simpa using h
    have h2 := Real.log_nonpos hpos.le h1
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h2
  · have hc' : 0 < 2 * c - 1 := by linarith
    have hge : 1 ≤ ∫ w, Real.exp ((2 * c - 1) * A w) ∂μ := by
      have h := integral_mono (integrable_const (1 : ℝ)) hexp fun w =>
        Real.one_le_exp (mul_nonneg hc'.le (hA0 w))
      simpa using h
    refine ⟨?_, mul_nonneg hinv.le (Real.log_nonneg hge), ?_⟩
    · refine (hexp.const_mul (2 * c - 1)⁻¹).mono' hAm.aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (hA0 w), inv_mul_eq_div, le_div_iff₀ hc', mul_comm]
      linarith [Real.add_one_le_exp ((2 * c - 1) * A w)]
    · have hlog := Real.log_le_log hpos (integral_mono_ae hint hexp hpt)
      have h := mul_le_mul_of_nonneg_left hlog hinv.le
      linarith

/-- The barrier shift is the difference of the free energies of the two ratios of Eq. (11). -/
private lemma loopBarrierShift_eq (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (Y : S.CavityLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hC : X.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Continuous Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ) (hIR : MeasurableSet IR)
    (hITS : MeasurableSet ITS) (hIR0 : X.law (loopCentroidEvent X Q IR) ≠ 0)
    (hITS0 : X.law (loopCentroidEvent X Q ITS) ≠ 0)
    (hposR : 0 < loopCondAvg X Q IR fun w => Real.exp (-loopQuadAction X C w) *
      loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w'))
    (hposTS : 0 < loopCondAvg X Q ITS fun w => Real.exp (-loopQuadAction X C w) *
      loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w')) :
    loopBarrierShift X Y Q IR ITS =
      -(1 / β) * Real.log (loopCondAvg X Q ITS fun w => Real.exp (-loopQuadAction X C w) *
        loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w')) -
      -(1 / β) * Real.log (loopCondAvg X Q IR fun w => Real.exp (-loopQuadAction X C w) *
        loopDressedEnv X C fun w' => Real.exp (-2 * loopCrossTerm X C w w')) := by
  obtain ⟨hZ, hR⟩ := loop_partition_ratio hS hβ hħ X Y C hdip hdip' hC Q hQm hQ IR hIR hIR0
  obtain ⟨-, hTS⟩ := loop_partition_ratio hS hβ hħ X Y C hdip hdip' hC Q hQm hQ ITS hITS hITS0
  have hPR : X.law.real (loopCentroidEvent X Q IR) ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hIR0, measure_ne_top _ _⟩
  have hPTS : X.law.real (loopCentroidEvent X Q ITS) ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hITS0, measure_ne_top _ _⟩
  unfold loopBarrierShift
  rw [hR, hTS, Real.log_mul (mul_ne_zero hPR hZ.ne') hposR.ne', Real.log_mul hPR hZ.ne',
    Real.log_mul (mul_ne_zero hPTS hZ.ne') hposTS.ne', Real.log_mul hPTS hZ.ne']
  ring

/-- **Theorem 3.1(c), Eqs. (9)--(10), continuous imaginary time.** Two-sided barrier-shift bounds.
Assumed are cavity-only coupling, a reaction coordinate that depends on the reacting unit only, two
centroid windows of positive probability, a sub-Gaussian environment with constant `C_env`, and in
both windows a finite average of the action `𝒜` if `2 C_env ≤ 1`, or an integrable
`e^{(2 C_env - 1) 𝒜}` if `2 C_env > 1`. -/
theorem loop_barrier_bound (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (Y : S.CavityLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hC : X.CavityOnlyCoupling C) (Q : S.Conf → ℝ) (hQm : Continuous Q)
    (hQ : DependsOn Q (C : Set (Fin S.N))) (IR ITS : Set ℝ) (hIR : MeasurableSet IR)
    (hITS : MeasurableSet ITS) (hIR0 : X.law (loopCentroidEvent X Q IR) ≠ 0)
    (hITS0 : X.law (loopCentroidEvent X Q ITS) ≠ 0)
    {Cenv : ℝ} (hsub : LoopSubGaussianEnv X C Cenv) :
    (2 * Cenv ≤ 1 →
      Integrable (loopQuadAction X C) (ProbabilityTheory.cond X.law (loopCentroidEvent X Q IR)) →
      Integrable (loopQuadAction X C) (ProbabilityTheory.cond X.law (loopCentroidEvent X Q ITS)) →
      -(1 / β) * loopCondAvg X Q IR (loopQuadAction X C) ≤ loopBarrierShift X Y Q IR ITS ∧
        loopBarrierShift X Y Q IR ITS ≤ 1 / β * loopCondAvg X Q ITS (loopQuadAction X C)) ∧
    (1 < 2 * Cenv →
      Integrable (fun w => Real.exp ((2 * Cenv - 1) * loopQuadAction X C w))
        (ProbabilityTheory.cond X.law (loopCentroidEvent X Q IR)) →
      Integrable (fun w => Real.exp ((2 * Cenv - 1) * loopQuadAction X C w))
        (ProbabilityTheory.cond X.law (loopCentroidEvent X Q ITS)) →
      0 ≤ loopCondCumulant X C Q IR (2 * Cenv - 1) ∧
        0 ≤ loopCondCumulant X C Q ITS (2 * Cenv - 1) ∧
        -(1 / β) * loopCondAvg X Q IR (loopQuadAction X C) -
            loopCondCumulant X C Q ITS (2 * Cenv - 1) ≤ loopBarrierShift X Y Q IR ITS ∧
        loopBarrierShift X Y Q IR ITS ≤
          1 / β * loopCondAvg X Q ITS (loopQuadAction X C) +
            loopCondCumulant X C Q IR (2 * Cenv - 1)) := by
  have hbounds := fun (I : Set ℝ) (hI0 : X.law (loopCentroidEvent X Q I) ≠ 0) =>
    haveI := ProbabilityTheory.cond_isProbabilityMeasure (μ := X.law) hI0
    ratio_bounds (ProbabilityTheory.cond X.law (loopCentroidEvent X Q I)) hβ
      (LoopModes.loopQuadAction_nonneg X C) (LoopModes.measurable_loopQuadAction X C hdip)
      (one_le_dressedEnv X C hS hβ hdip hdip')
      (integrable_exp_neg_mul_dressedEnv X C hS hβ hdip hdip' _)
      (ProbabilityTheory.cond_absolutelyContinuous.ae_le hsub)
  obtain ⟨hR0, hR1, hR2, hR3⟩ := hbounds IR hIR0
  obtain ⟨hT0, hT1, hT2, hT3⟩ := hbounds ITS hITS0
  rw [loopBarrierShift_eq hS hβ hħ X Y C hdip hdip' hC Q hQm hQ IR ITS hIR hITS hIR0 hITS0 hR0 hT0]
  unfold loopCondCumulant loopCondAvg
  refine ⟨fun hc hAR hAT => ?_, fun hc hER hET => ?_⟩
  · have h1 := hR1 hAR
    have h2 := hR2 hc
    have h3 := hT1 hAT
    have h4 := hT2 hc
    constructor <;> linarith
  · obtain ⟨hAR, h1, h2⟩ := hR3 hc hER
    obtain ⟨hAT, h3, h4⟩ := hT3 hc hET
    have h5 := hR1 hAR
    have h6 := hT1 hAT
    refine ⟨h1, h3, ?_, ?_⟩ <;> linarith

/-! ### Collective scaling -/

/-- Tonelli for a series of nonnegative functions with summable integrals. -/
private lemma integrable_tsum_of_nonneg {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {F : ι → α → ℝ} (hF0 : ∀ n w, 0 ≤ F n w) (hFm : ∀ n, Measurable (F n))
    (hFi : ∀ n, Integrable (F n) μ) (hs : Summable fun n => ∫ w, F n w ∂μ) :
    Integrable (fun w => ∑' n, F n w) μ ∧ ∫ w, ∑' n, F n w ∂μ = ∑' n, ∫ w, F n w ∂μ := by
  have hnorm : ∀ n, ∫ w, ‖F n w‖ ∂μ = ∫ w, F n w ∂μ := fun n =>
    integral_congr_ae (Eventually.of_forall fun w => Real.norm_of_nonneg (hF0 n w))
  refine ⟨⟨(Measurable.tsum hFm).aestronglyMeasurable, ?_⟩, ?_⟩
  · calc ∫⁻ w, ‖∑' n, F n w‖ₑ ∂μ ≤ ∫⁻ w, ∑' n, ‖F n w‖ₑ ∂μ :=
          lintegral_mono fun w => enorm_tsum_le_tsum_enorm
      _ = ∑' n, ∫⁻ w, ‖F n w‖ₑ ∂μ := lintegral_tsum fun n => (hFm n).enorm.aemeasurable
      _ = ∑' n, ENNReal.ofReal (∫ w, F n w ∂μ) := tsum_congr fun n => by
          rw [← hnorm n, ofReal_integral_norm_eq_lintegral_enorm (hFi n)]
      _ < ⊤ := hs.tsum_ofReal_lt_top
  · exact (hasSum_integral_of_summable_integral_norm hFi
      (by simpa only [hnorm] using hs)).tsum_eq.symm

/-- `β⁻¹ ⟨𝒜⟩ ≤ ½ α_max C_C M N_TS / N` from the fluctuation hypothesis. -/
private lemma integral_quadAction_le (hS : S.IsPhysical) (hβ : 0 < β)
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N)) (hdip : ∀ k, Continuous (S.dipOn C k))
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) (μ : Measure X.Ω) {C_C : ℝ}
    (hint : ∀ k (n : ℤ), n ≠ 0 →
      Integrable (fun w => ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2) μ)
    (hsum : ∀ k, Summable fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
      ∫ w, ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2 ∂μ)
    (hfluct : ∀ k, ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
      ∫ w, ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2 ∂μ ≤ C_C * C.card) :
    Integrable (loopQuadAction X C) μ ∧
      1 / β * ∫ w, loopQuadAction X C w ∂μ ≤
        1 / 2 * α_max * C_C * (S.M * C.card / S.N) := by
  have hN : (0 : ℝ) < S.N := Nat.cast_pos.2 hscal.N_pos
  have hterm : ∀ k (n : {n : ℤ // n ≠ 0}), ∫ w, ‖loopScaledMode X C k n w‖ ^ 2 ∂μ =
      β / 2 * S.lam k ^ 2 * (S.loopWeight β hbar k n *
        ∫ w, ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2 ∂μ) := by
    intro k n
    simp_rw [LoopModes.norm_sq_scaledMode X C hS hβ]
    rw [integral_const_mul]
    ring
  have hmode : ∀ k, Integrable (fun w => ∑' n : {n : ℤ // n ≠ 0},
        ‖loopScaledMode X C k n w‖ ^ 2) μ ∧
      ∫ w, ∑' n : {n : ℤ // n ≠ 0}, ‖loopScaledMode X C k n w‖ ^ 2 ∂μ =
        β / 2 * S.lam k ^ 2 * ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
          ∫ w, ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2 ∂μ := by
    intro k
    have h := integrable_tsum_of_nonneg (μ := μ)
      (F := fun (n : {n : ℤ // n ≠ 0}) w => ‖loopScaledMode X C k n w‖ ^ 2)
      (fun n w => sq_nonneg _)
      (fun n => (LoopModes.measurable_scaledMode X C hdip k n).norm.pow_const 2)
      (fun n => by
        simp_rw [LoopModes.norm_sq_scaledMode X C hS hβ]
        exact (hint k n n.2).const_mul _)
      (by
        simp_rw [hterm]
        exact (hsum k).mul_left _)
    refine ⟨h.1, h.2.trans ?_⟩
    simp_rw [hterm]
    exact tsum_mul_left
  have hquad : loopQuadAction X C = fun w => ∑ k, ∑' n : {n : ℤ // n ≠ 0},
      ‖loopScaledMode X C k n w‖ ^ 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [hquad]
    exact integrable_finsetSum _ fun k _ => (hmode k).1
  · have hk : ∀ k, β / 2 * S.lam k ^ 2 * ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
        ∫ w, ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2 ∂μ ≤
        β / 2 * (α_max / S.N) * (C_C * C.card) := by
      intro k
      have h0 : 0 ≤ ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
          ∫ w, ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2 ∂μ :=
        tsum_nonneg fun n => mul_nonneg (LoopModes.loopWeight_nonneg hS k n)
          (integral_nonneg fun w => sq_nonneg _)
      have h1 : S.lam k ^ 2 ≤ α_max / S.N := by
        rw [hscal.lam_sq k]
        exact div_le_div_of_nonneg_right (hscal.α_le k) hN.le
      have h2 : 0 ≤ α_max / S.N := (sq_nonneg _).trans h1
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hfluct k) h0 (by positivity)
    simp_rw [hquad]
    rw [integral_finsetSum _ fun k _ => (hmode k).1]
    simp_rw [(hmode _).2]
    have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k)
      (by positivity : 0 ≤ 1 / β)
    refine h.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- **Theorem 3.1(c), conclusion, continuous imaginary time.** Let `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`. The paths of `C` and of the environment are independent, the reaction coordinate
`Q` depends on `C` only, both centroid windows have positive probability, `C_env` is a sub-Gaussian
constant of the dressed environment, and `C_C N_TS` bounds, for every mode, the weighted dipole
fluctuations of `C` conditioned on each of the two windows. If `2 C_env ≤ 1`, then `|ΔΔF‡| ≤ ½ α_max C_C M N_TS / N`. If
`2 C_env > 1`, one more hypothesis is used in both windows: `e^{(2 C_env - 1) 𝒜}` is integrable and
`Λ_Q(2 C_env - 1) ≤ C_Λ M N_TS / N`. Then `|ΔΔF‡| ≤ (½ α_max C_C + C_Λ) M N_TS / N`. -/
theorem loop_barrier_scaling (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (Y : S.CavityLoops β hbar) (C : Finset (Fin S.N))
    (hdip : ∀ k, Continuous (S.dipOn C k)) (hdip' : ∀ k, Continuous (S.dipOn Cᶜ k))
    (hC : X.CavityOnlyCoupling C) {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max)
    (Q : S.Conf → ℝ) (hQm : Continuous Q) (hQ : DependsOn Q (C : Set (Fin S.N)))
    (IR ITS : Set ℝ) (hIR : MeasurableSet IR) (hITS : MeasurableSet ITS)
    (hIR0 : X.law (loopCentroidEvent X Q IR) ≠ 0)
    (hITS0 : X.law (loopCentroidEvent X Q ITS) ≠ 0) {C_C : ℝ}
    (hint : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k (n : ℤ), n ≠ 0 →
      Integrable (fun w => ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2)
        (ProbabilityTheory.cond X.law (loopCentroidEvent X Q I)))
    (hsum : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k, Summable fun n : {n : ℤ // n ≠ 0} =>
      S.loopWeight β hbar k n * loopCondAvg X Q I
        (fun w => ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2))
    (hfluct : ∀ I ∈ ({IR, ITS} : Set (Set ℝ)), ∀ k, ∑' n : {n : ℤ // n ≠ 0},
      S.loopWeight β hbar k n * loopCondAvg X Q I
        (fun w => ‖matsubaraCoeff (fun t => S.dipOn C k (X.path w t)) n‖ ^ 2) ≤ C_C * C.card)
    {Cenv : ℝ} (hsub : LoopSubGaussianEnv X C Cenv) :
    (2 * Cenv ≤ 1 → |loopBarrierShift X Y Q IR ITS| ≤
      1 / 2 * α_max * C_C * (S.M * C.card / S.N)) ∧
    ∀ CΛ : ℝ, 1 < 2 * Cenv →
      (∀ I ∈ ({IR, ITS} : Set (Set ℝ)),
        Integrable (fun w => Real.exp ((2 * Cenv - 1) * loopQuadAction X C w))
          (ProbabilityTheory.cond X.law (loopCentroidEvent X Q I)) ∧
        loopCondCumulant X C Q I (2 * Cenv - 1) ≤ CΛ * (S.M * C.card / S.N)) →
      |loopBarrierShift X Y Q IR ITS| ≤
        (1 / 2 * α_max * C_C + CΛ) * (S.M * C.card / S.N) := by
  have hmemR : IR ∈ ({IR, ITS} : Set (Set ℝ)) := Set.mem_insert _ _
  have hmemT : ITS ∈ ({IR, ITS} : Set (Set ℝ)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hAR, hR⟩ := integral_quadAction_le hS hβ X C hdip hscal _ (hint IR hmemR)
    (hsum IR hmemR) (hfluct IR hmemR)
  obtain ⟨hAT, hT⟩ := integral_quadAction_le hS hβ X C hdip hscal _ (hint ITS hmemT)
    (hsum ITS hmemT) (hfluct ITS hmemT)
  obtain ⟨hlow, hhigh⟩ := loop_barrier_bound hS hβ hħ X Y C hdip hdip' hC Q hQm hQ IR ITS hIR hITS
    hIR0 hITS0 hsub
  unfold loopCondAvg at hlow hhigh
  refine ⟨fun hc => ?_, fun CΛ hc hΛ => ?_⟩
  · obtain ⟨h1, h2⟩ := hlow hc hAR hAT
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨-, -, h1, h2⟩ := hhigh hc (hΛ IR hmemR).1 (hΛ ITS hmemT).1
    have h3 := (hΛ IR hmemR).2
    have h4 := (hΛ ITS hmemT).2
    rw [add_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩

end OpticalCavityChemistryParadox
