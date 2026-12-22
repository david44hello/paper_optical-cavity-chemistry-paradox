-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.BeadBarrier
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

/-! ### Anderson's inequality from Borell's inequality -/

section Anderson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A quadratic form on a finite-dimensional space is continuous. -/
private lemma continuous_quadraticMap [FiniteDimensional ℝ E] (q : QuadraticMap ℝ E ℝ) :
    Continuous q := by
  have h : ∀ v, q v = (1 / 2 : ℝ) * q.polarBilin.toContinuousBilinearMap v v := by
    intro v
    simp only [LinearMap.toContinuousBilinearMap_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_self, nsmul_eq_mul]
    push_cast
    ring
  rw [show (q : E → ℝ) = fun v => (1 / 2 : ℝ) * q.polarBilin.toContinuousBilinearMap v v from
    funext h]
  fun_prop

/-- `q(½(u - w)) ≤ ½ q(u) + ½ q(w)` for a nonnegative quadratic form, by the parallelogram law. -/
private lemma quad_half_sub_le (q : QuadraticMap ℝ E ℝ) (hq : ∀ v, 0 ≤ q v) (u w : E) :
    q ((1 / 2 : ℝ) • (u - w)) ≤ (q u + q w) / 2 := by
  have h1 : q (u + w) = q u + q w + QuadraticMap.polar q u w := QuadraticMap.map_add q u w
  have h2 : q (u - w) = q u + q w - QuadraticMap.polar q u w := by
    rw [sub_eq_add_neg, QuadraticMap.map_add q u (-w), QuadraticMap.map_neg,
      QuadraticMap.polar_neg_right]
    ring
  have h3 := hq (u + w)
  rw [QuadraticMap.map_smul, smul_eq_mul]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Anderson's inequality for the sublevel sets of a nonnegative quadratic form. -/
private lemma shifted_sublevel_le (ρ : Measure E) (hρ : IsSymmLogConcave ρ)
    (q : QuadraticMap ℝ E ℝ) (hq : ∀ v, 0 ≤ q v) (a : E) (s : ℝ) :
    ρ {v | q (a + v) ≤ s} ≤ ρ {v | q v ≤ s} := by
  have hqc : Continuous q := continuous_quadraticMap q
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcomp : ∀ r : ℕ, IsCompact ({v | q (a + v) ≤ s} ∩ Metric.closedBall 0 (r : ℝ)) := fun r =>
    (isCompact_closedBall (0 : E) (r : ℝ)).inter_left
      (isClosed_le (hqc.comp (continuous_const.add continuous_id)) continuous_const)
  have hball : ∀ r : ℕ, ρ ({v | q (a + v) ≤ s} ∩ Metric.closedBall 0 (r : ℝ)) ≤
      ρ {v | q v ≤ s} := by
    intro r
    set A : Set E := {v | q (a + v) ≤ s} ∩ Metric.closedBall 0 (r : ℝ) with hA
    have hneg : ρ (-A) = ρ A := by
      have hm : Measurable fun v : E => -v := measurable_neg
      have h : ρ.map (fun v => -v) A = ρ A := by rw [hρ.symm]
      rw [Measure.map_apply hm (hcomp r).measurableSet] at h
      exact h
    have h := hρ.logConcave A (-A) (hcomp r) (hcomp r).neg (1 / 2) (by norm_num) (by norm_num)
    rw [hneg, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + (1 - 1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
    refine h.trans (measure_mono ?_)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hx' : q (a + x) ≤ s := hx.1
    have hy' : q (a + -y) ≤ s := (Set.mem_neg.1 hy).1
    have hxy : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y = (1 / 2 : ℝ) • ((a + x) - (a + -y)) := by
      module
    change q ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y) ≤ s
    rw [hxy]
    linarith [quad_half_sub_le q hq (a + x) (a + -y)]
  have hunion : {v | q (a + v) ≤ s} =
      ⋃ r : ℕ, {v | q (a + v) ≤ s} ∩ Metric.closedBall 0 (r : ℝ) := by
    rw [← Set.inter_iUnion, Metric.iUnion_closedBall_nat, Set.inter_univ]
  have hmono : Monotone fun r : ℕ => {v | q (a + v) ≤ s} ∩ Metric.closedBall (0 : E) (r : ℝ) :=
    fun r r' h => Set.inter_subset_inter_right _
      (Metric.closedBall_subset_closedBall (Nat.cast_le.2 h))
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le hball

/-- Layer cake: the Gaussian weight of a shifted form is an integral over sublevel sets. -/
private lemma lintegral_weight_eq (ρ : Measure E) (q : QuadraticMap ℝ E ℝ) (a : E) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-q (a + v))) ∂ρ =
      ∫⁻ t in Set.Ioi (0 : ℝ), ρ {v | q (a + v) ≤ -Real.log t} := by
  have hqc : Continuous q := continuous_quadraticMap q
  rw [lintegral_eq_lintegral_meas_le ρ (Eventually.of_forall fun v => (Real.exp_pos _).le)
    (by fun_prop : Continuous fun v => Real.exp (-q (a + v))).measurable.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [← Real.log_le_iff_le_exp ht]
  exact le_neg

end Anderson

/-- Anderson's inequality for the Gaussian weight: a shift does not raise `E[e^{-|B|²}]` for a
symmetric log-concave law. Here `|·|²` is any continuous nonnegative quadratic form. -/
theorem anderson_gaussian_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E)
    [IsProbabilityMeasure ρ] (hρ : IsSymmLogConcave ρ) (q : QuadraticMap ℝ E ℝ)
    (hq : ∀ v, 0 ≤ q v) (a : E) :
    ∫ v, Real.exp (-q (a + v)) ∂ρ ≤ ∫ v, Real.exp (-q v) ∂ρ := by
  have hqc : Continuous q := continuous_quadraticMap q
  have hle : ∫⁻ v, ENNReal.ofReal (Real.exp (-q (a + v))) ∂ρ ≤
      ∫⁻ v, ENNReal.ofReal (Real.exp (-q v)) ∂ρ := by
    have h0 := lintegral_weight_eq ρ q 0
    simp only [zero_add] at h0
    rw [lintegral_weight_eq ρ q a, h0]
    exact lintegral_mono fun t => shifted_sublevel_le ρ hρ q hq a _
  have hfin : ∫⁻ v, ENNReal.ofReal (Real.exp (-q v)) ∂ρ ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ v, ENNReal.ofReal (Real.exp (-q v)) ∂ρ ≤ ∫⁻ _, 1 ∂ρ := by
          refine lintegral_mono fun v => ?_
          rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
          exact neg_nonpos.2 (hq v)
      _ = 1 := by simp
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v => (Real.exp_pos _).le)
      (by fun_prop : Continuous fun v => Real.exp (-q (a + v))).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v => (Real.exp_pos _).le)
      (by fun_prop : Continuous fun v => Real.exp (-q v)).aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin hle

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### The vector of environment modes -/

/-- `v ↦ ∑_i |v_i|²` is a real quadratic form on `ι → ℂ`. -/
private lemma exists_normSq_form (ι : Type*) [Fintype ι] :
    ∃ q : QuadraticMap ℝ (ι → ℂ) ℝ, ∀ v, q v = ∑ i, ‖v i‖ ^ 2 := by
  refine ⟨∑ i, ((QuadraticMap.sq (R := ℝ) (A := ℝ)).comp (Complex.reLm ∘ₗ LinearMap.proj i) +
    (QuadraticMap.sq (R := ℝ) (A := ℝ)).comp (Complex.imLm ∘ₗ LinearMap.proj i)), fun v => ?_⟩
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- A sum over modes and nonzero Matsubara indices as a sum over pairs. -/
private lemma sum_modes_eq {M : ℕ} (f : Fin M → Fin P → ℝ) :
    ∑ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), f k n =
      ∑ nk : {n : Fin P // n ≠ 0} × Fin M, f nk.2 nk.1 := by
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_subtype _ (by simp) _

private lemma measurable_envModes (S : PFSystem) (β hbar : ℝ) (C : Finset (Fin S.N))
    (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k)) : Measurable (S.envModes β hbar P C) := by
  refine Measurable.of_eval fun nk => ?_
  unfold PFSystem.envModes PFSystem.scaledMode dftCoeff
  refine Measurable.const_mul (Measurable.const_mul ?_ _) _
  exact Finset.measurable_sum _ fun s _ => Measurable.const_mul
    (Complex.measurable_ofReal.comp ((hdip' nk.2).comp (measurable_pi_apply s))) _

/-- `𝒜[x] + ℬ[x'] + 2 Re ∑ A* B = ∑ |A + B|²`. -/
private lemma action_shift (S : PFSystem) (β hbar : ℝ) (C : Finset (Fin S.N))
    (x x' : Fin P → S.Conf) :
    S.quadAction β hbar P C x + S.quadAction β hbar P Cᶜ x' + 2 * S.crossTerm β hbar P C x x' =
      ∑ nk : {n : Fin P // n ≠ 0} × Fin S.M,
        ‖S.scaledMode β hbar P C nk.2 nk.1 x + S.envModes β hbar P C x' nk‖ ^ 2 := by
  unfold PFSystem.quadAction PFSystem.crossTerm PFSystem.envModes
  rw [sum_modes_eq, sum_modes_eq, sum_modes_eq, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun nk _ => ?_
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma isProbabilityMeasure_matterLaw (S : PFSystem) (β hbar : ℝ)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) :
    IsProbabilityMeasure (S.matterLaw β hbar P) := by
  refine ⟨?_⟩
  change (S.Zmat β hbar P)⁻¹ * S.Zmat β hbar P = 1
  exact ENNReal.inv_mul_cancel hZ0 hZ

/-- **Theorem 3.1(c), log-concave environments.** If the Matsubara variables `{B_k^{(n)}}_{n ≠ 0}` of
the environment have a jointly symmetric log-concave law, the sub-Gaussian bound holds with
`2 C_env = 1`. -/
theorem subGaussian_of_logConcave (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hlc : IsSymmLogConcave ((S.matterLaw β hbar P).map (S.envModes β hbar P C))) :
    S.SubGaussianEnv β hbar P C (1 / 2) := by
  have hP : IsProbabilityMeasure (S.matterLaw β hbar P) :=
    isProbabilityMeasure_matterLaw S β hbar hZ0 hZ
  have hB : Measurable (S.envModes β hbar P C) := measurable_envModes S β hbar C hdip'
  have : IsProbabilityMeasure ((S.matterLaw β hbar P).map (S.envModes β hbar P C)) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 hP
  obtain ⟨q, hq⟩ := exists_normSq_form ({n : Fin P // n ≠ 0} × Fin S.M)
  have hqc : Continuous q := continuous_quadraticMap q
  have hq0 : ∀ v, 0 ≤ q v := fun v => by rw [hq]; positivity
  refine Eventually.of_forall fun x => ?_
  set a : {n : Fin P // n ≠ 0} × Fin S.M → ℂ := fun nk => S.scaledMode β hbar P C nk.2 nk.1 x
  have hB2 : ∀ x', S.quadAction β hbar P Cᶜ x' = q (S.envModes β hbar P C x') := fun x' => by
    rw [hq]
    exact sum_modes_eq _
  have hshift : ∀ x', Real.exp (-S.quadAction β hbar P Cᶜ x') *
      Real.exp (-2 * S.crossTerm β hbar P C x x') =
        Real.exp (S.quadAction β hbar P C x) *
          Real.exp (-q (a + S.envModes β hbar P C x')) := fun x' => by
    have h : q (a + S.envModes β hbar P C x') = S.quadAction β hbar P C x +
        S.quadAction β hbar P Cᶜ x' + 2 * S.crossTerm β hbar P C x x' := by
      rw [hq, action_shift]
      rfl
    rw [h, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have handerson := anderson_gaussian_weight _ hlc q hq0 a
  rw [integral_map hB.aemeasurable
      (by fun_prop : Continuous fun v => Real.exp (-q (a + v))).aestronglyMeasurable,
    integral_map hB.aemeasurable
      (by fun_prop : Continuous fun v => Real.exp (-q v)).aestronglyMeasurable] at handerson
  unfold PFSystem.dressedEnv
  simp only [hshift]
  rw [integral_const_mul, mul_left_comm, show (2 * (1 / 2) : ℝ) = 1 by norm_num, one_mul]
  simp only [hB2]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  exact inv_mul_le_one_of_le₀ handerson (integral_nonneg fun x' => (Real.exp_pos _).le)

end OpticalCavityChemistryParadox
