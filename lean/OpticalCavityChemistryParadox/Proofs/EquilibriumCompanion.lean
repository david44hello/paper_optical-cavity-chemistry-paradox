-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Core
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic

import OpticalCavityChemistryParadox.Proofs.Equilibrium
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace OpticalCavityChemistryParadox.Proofs

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-- Helper: Tonelli integrability and expectation bound for a single mode's Matsubara sum
`∑' n, w_k(ν_n) ‖M_C k n x‖²`. -/
private lemma reacting_mode_tonelli
    {Ω_C ι : Type*} [MeasurableSpace Ω_C] [Countable ι]
    (μC : Measure Ω_C)
    (ω lam β : ℝ) (hβ : 0 < β) (hω : 0 < ω)
    (γ : ι → ℝ) (hγ : ∀ n, 0 ≤ γ n) (ν : ι → ℝ)
    (M_C : ι → Ω_C → ℂ)
    (hint : ∀ n, Integrable (fun xC => ‖M_C n xC‖ ^ 2) μC)
    (hsumm : Summable (fun n : ι => matsubaraWeight ω (γ n) (ν n) * ∫ xC, ‖M_C n xC‖ ^ 2 ∂μC)) :
    let c : ι → ℝ := fun n => (β / 2) * lam ^ 2 * matsubaraWeight ω (γ n) (ν n)
    Integrable (fun xC => ∑' n : ι, c n * ‖M_C n xC‖ ^ 2) μC ∧
    (∫ xC, (∑' n : ι, c n * ‖M_C n xC‖ ^ 2) ∂μC) =
      (β / 2) * lam ^ 2 *
        ∑' n : ι, matsubaraWeight ω (γ n) (ν n) * ∫ xC, ‖M_C n xC‖ ^ 2 ∂μC := by
  dsimp only
  have hw_nn : ∀ n, 0 ≤ matsubaraWeight ω (γ n) (ν n) := by
    intro n
    unfold matsubaraWeight
    have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
    have hnum : 0 ≤ (ν n) ^ 2 + |ν n| * γ n := by
      have := sq_nonneg (ν n)
      have := mul_nonneg (abs_nonneg (ν n)) (hγ n)
      linarith
    exact div_nonneg hnum (by linarith)
  have hpre_nn : 0 ≤ (β / 2) * lam ^ 2 := by positivity
  let f : ι → Ω_C → ℝ := fun n xC => ((β / 2) * lam ^ 2 * matsubaraWeight ω (γ n) (ν n)) * ‖M_C n xC‖ ^ 2
  have hf_int : ∀ n, Integrable (f n) μC := fun n => (hint n).const_mul _
  have hf_nn : ∀ n xC, 0 ≤ f n xC := fun n xC =>
    mul_nonneg (mul_nonneg hpre_nn (hw_nn n)) (sq_nonneg _)
  have hf_int_val : ∀ n, (∫ xC, f n xC ∂μC) =
      ((β / 2) * lam ^ 2) * (matsubaraWeight ω (γ n) (ν n) * ∫ xC, ‖M_C n xC‖ ^ 2 ∂μC) := by
    intro n
    dsimp [f]
    rw [integral_const_mul, mul_assoc]
  have hf_summ : Summable (fun n : ι => ∫ xC, f n xC ∂μC) := by
    simp_rw [hf_int_val]
    exact hsumm.mul_left ((β / 2) * lam ^ 2)
  have hf_lint : ∀ n, (∫⁻ xC, ‖f n xC‖ₑ ∂μC) = ENNReal.ofReal (∫ xC, f n xC ∂μC) := by
    intro n
    rw [ofReal_integral_eq_lintegral_ofReal (hf_int n) (Eventually.of_forall (hf_nn n))]
    exact lintegral_congr fun xC => Real.enorm_eq_ofReal (hf_nn n xC)
  have htsum_ne_top : (∑' n : ι, ∫⁻ xC, ‖f n xC‖ₑ ∂μC) ≠ ⊤ := by
    simp_rw [hf_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hf_nn n)) hf_summ]
    exact ENNReal.ofReal_ne_top
  have hint_sum : Integrable (fun xC => ∑' n : ι, f n xC) μC := by
    have hmeas_n : ∀ n, AEStronglyMeasurable (f n) μC := fun n => (hf_int n).1
    have hmeas_en : ∀ n, AEMeasurable (fun xC => ‖f n xC‖ₑ) μC := fun n => (hmeas_n n).enorm
    have hfin_sum : (∫⁻ xC, ∑' n : ι, ‖f n xC‖ₑ ∂μC) < ⊤ := by
      rwa [lintegral_tsum hmeas_en, lt_top_iff_ne_top]
    have hle_en : ∀ xC : Ω_C, ‖∑' n : ι, f n xC‖ₑ ≤ ∑' n : ι, ‖f n xC‖ₑ := by
      intro xC
      rw [Real.enorm_eq_ofReal (tsum_nonneg (fun n => hf_nn n xC))]
      by_cases hs : Summable (fun n : ι => f n xC)
      · rw [ENNReal.ofReal_tsum_of_nonneg (fun n => hf_nn n xC) hs]
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [Real.enorm_eq_ofReal (hf_nn n xC)]
      · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
        exact zero_le
    have hmeas_tsum : AEStronglyMeasurable (fun xC => ∑' n : ι, f n xC) μC := by
      have h1 : AEStronglyMeasurable (fun xC => (∑' n : ι, ‖f n xC‖ₑ).toReal) μC :=
        (AEMeasurable.tsum hmeas_en).ennreal_toReal.aestronglyMeasurable
      refine h1.congr ?_
      filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_en) hfin_sum.ne] with xC hx
      have hsumm_x : Summable (fun n : ι => f n xC) := by
        have h2 : Summable (fun n : ι => (‖f n xC‖₊ : ℝ)) :=
          ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne
        refine h2.congr fun n => ?_
        rw [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hf_nn n xC)]
      have heq_x : (∑' n : ι, ‖f n xC‖ₑ) = ENNReal.ofReal (∑' n : ι, f n xC) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => hf_nn n xC) hsumm_x]
        exact tsum_congr fun n => Real.enorm_eq_ofReal (hf_nn n xC)
      rw [heq_x, ENNReal.toReal_ofReal (tsum_nonneg fun n => hf_nn n xC)]
    exact ⟨hmeas_tsum, (lintegral_mono hle_en).trans_lt hfin_sum⟩
  have heq : (∫ xC, ∑' n : ι, f n xC ∂μC) = ∑' n : ι, ∫ xC, f n xC ∂μC :=
    integral_tsum (fun n => (hf_int n).1) htsum_ne_top
  refine ⟨hint_sum, ?_⟩
  rw [heq]
  simp_rw [hf_int_val]
  exact tsum_mul_left

/-- Theorem 3.1(c) companion: From the per-mode conditional reacting-unit Matsubara fluctuation
bound `∑_n w_k(ν_n) ⟨‖M_{k,C}^{(n)}‖²⟩_{mat|Q} ≤ C_C N_TS` with
`A_k^{(n)} = √((β/2) λ_k² w_k(ν_n)) M_{k,C}^{(n)}` and `λ_k² = α_k / N`, `0 ≤ α_k ≤ α_max`, derives
integrability and the aggregate mean-action bound `⟨𝒜⟩_{mat|Q} ≤ (β/2) α_max C_C (M N_TS / N)`, then
deduces the explicit two-regime barrier-shift bound in `M N_TS / N` for a sub-Gaussian dressed
environment whose law is invariant under imaginary-time shifts that rotate each `B_k^{(n)}` by a
nontrivial phase, using a common cumulant bound in the `2 C_env > 1` regime (uniform constants
needed for the asymptotic order statement). -/
theorem thm_3_1c_per_mode_scaling
    {Ω_C Ω_env ι : Type*} [MeasurableSpace Ω_C] [MeasurableSpace Ω_env] [Countable ι]
    (μ_R μ_TS : Measure Ω_C) [IsProbabilityMeasure μ_R] [IsProbabilityMeasure μ_TS]
    (μ_env : Measure Ω_env) [IsProbabilityMeasure μ_env]
    (β : ℝ) (hβ : 0 < β) {M N N_TS : ℕ} (hN : 0 < N)
    (ω α lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (hα_nn : ∀ k, 0 ≤ α k) (α_max : ℝ) (hα_le : ∀ k, α k ≤ α_max)
    (hlam_sq : ∀ k, (lam k) ^ 2 = α k / (N : ℝ))
    (γ : Fin M → ι → ℝ) (hγ : ∀ k n, 0 ≤ γ k n) (ν : ι → ℝ)
    (M_C : Fin M → ι → Ω_C → ℂ) (B : Fin M → ι → Ω_env → ℂ)
    (hint_MC_R : ∀ k n, Integrable (fun xC => ‖M_C k n xC‖ ^ 2) μ_R)
    (hsum_MC_R : ∀ k, Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μ_R))
    (hint_MC_TS : ∀ k n, Integrable (fun xC => ‖M_C k n xC‖ ^ 2) μ_TS)
    (hsum_MC_TS : ∀ k, Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μ_TS))
    (C_C : ℝ) (hCC_nn : 0 ≤ C_C)
    (hfluct_R : ∀ k : Fin M,
      (∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μ_R) ≤
        C_C * (N_TS : ℝ))
    (hfluct_TS : ∀ k : Fin M,
      (∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μ_TS) ≤
        C_C * (N_TS : ℝ))
    (hZ_env_pos : 0 < ∫ xE, Real.exp (-(envAction B xE)) ∂μ_env)
    (hint_env_B : ∀ k n, Integrable (fun xE => (Real.exp (-(envAction B xE)) : ℂ) * B k n xE) μ_env)
    (hshift_inv : ∀ k n, ∃ (T : Ω_env → Ω_env) (θ : ℝ),
      MeasurePreserving T μ_env μ_env ∧
      (∀ xE, envAction B (T xE) = envAction B xE) ∧
      Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 ∧
      ∀ xE, B k n (T xE) = Complex.exp (Complex.I * (θ : ℂ)) * B k n xE)
    (C_env : ℝ) :
    let A : Fin M → ι → Ω_C → ℂ := fun k n xC =>
      ((Real.sqrt ((β / 2) * (lam k) ^ 2 * matsubaraWeight (ω k) (γ k n) (ν n)) : ℝ) : ℂ) * M_C k n xC
    (∀ xC,
      Integrable (fun xE => Real.exp (-(envAction B xE)) * crossAction A B xC xE) μ_env ∧
      ∫ xE, Real.exp (-(envAction B xE)) * crossAction A B xC xE ∂μ_env =
        ∑ k : Fin M, ∑' n : ι,
          (star (A k n xC) * ∫ xE, (Real.exp (-(envAction B xE)) : ℂ) * B k n xE ∂μ_env).re) →
    (∀ xC,
      Integrable (fun xE => Real.exp (-(envAction B xE)) * Real.exp (-2 * crossAction A B xC xE)) μ_env) →
    Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μ_R →
    Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μ_TS →
    (∀ xC : Ω_C,
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE)) ≤
        Real.exp (2 * C_env * reactingAction A xC)) →
    let ΔF_R := -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B)
    let ΔF_TS := -(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B)
    let ΔΔF := ΔF_TS - ΔF_R
    Integrable (reactingAction A) μ_R ∧
    Integrable (reactingAction A) μ_TS ∧
    (∫ xC, reactingAction A xC ∂μ_R) ≤
      (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) ∧
    (∫ xC, reactingAction A xC ∂μ_TS) ≤
      (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) ∧
    (2 * C_env ≤ 1 →
      |ΔΔF| ≤ (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ))) ∧
    (1 < 2 * C_env →
      ∀ C_Λ : ℝ,
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_R →
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_TS →
        cumulantGenFun β (2 * C_env - 1) μ_R A ≤ C_Λ * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) →
        cumulantGenFun β (2 * C_env - 1) μ_TS A ≤ C_Λ * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) →
        |ΔΔF| ≤ ((1 / 2 : ℝ) * α_max * C_C + C_Λ) * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ))) := by
  intro A hint_cross_tsum hint_exp_cross hint_ratio_R hint_ratio_TS hsubG
  dsimp only
  have hw_nn : ∀ k n, 0 ≤ matsubaraWeight (ω k) (γ k n) (ν n) := by
    intro k n
    unfold matsubaraWeight
    have hω2 : 0 < (ω k) ^ 2 := sq_pos_of_pos (hω k)
    have hnum : 0 ≤ (ν n) ^ 2 + |ν n| * γ k n := by
      have := sq_nonneg (ν n)
      have := mul_nonneg (abs_nonneg (ν n)) (hγ k n)
      linarith
    exact div_nonneg hnum (by linarith)
  have hA_sq : ∀ k n xC, ‖A k n xC‖ ^ 2 =
      ((β / 2) * (lam k) ^ 2 * matsubaraWeight (ω k) (γ k n) (ν n)) * ‖M_C k n xC‖ ^ 2 := by
    intro k n xC
    dsimp [A]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg (by positivity) (hw_nn k n))]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα_max_nn : 0 ≤ α_max ∨ M = 0 := by
    by_cases hM : M = 0
    · exact Or.inr hM
    · left
      have h0 : Fin M := ⟨0, Nat.pos_of_ne_zero hM⟩
      exact (hα_nn h0).trans (hα_le h0)
  have hagg : ∀ (μC : Measure Ω_C) [IsProbabilityMeasure μC],
      (∀ k n, Integrable (fun xC => ‖M_C k n xC‖ ^ 2) μC) →
      (∀ k, Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μC)) →
      (∀ k : Fin M,
        (∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μC) ≤
          C_C * (N_TS : ℝ)) →
      Integrable (reactingAction A) μC ∧
      (∫ xC, reactingAction A xC ∂μC) ≤
        (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) := by
    intro μC _ hintMC hsumMC hfluct
    have hmode : ∀ k : Fin M,
        Integrable (fun xC => ∑' n : ι, ‖A k n xC‖ ^ 2) μC ∧
        (∫ xC, (∑' n : ι, ‖A k n xC‖ ^ 2) ∂μC) =
          (β / 2) * (lam k) ^ 2 *
            ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μC := by
      intro k
      have hk := reacting_mode_tonelli μC (ω k) (lam k) β hβ (hω k) (γ k) (hγ k) ν
        (M_C k) (hintMC k) (hsumMC k)
      have hfun_eq : (fun xC => ∑' n : ι, ‖A k n xC‖ ^ 2) =
          fun xC => ∑' n : ι, ((β / 2) * (lam k) ^ 2 * matsubaraWeight (ω k) (γ k n) (ν n)) *
            ‖M_C k n xC‖ ^ 2 := by
        ext xC; exact tsum_congr fun n => hA_sq k n xC
      rw [hfun_eq]
      exact hk
    have hint_A : Integrable (reactingAction A) μC := by
      unfold reactingAction
      exact integrable_finsetSum Finset.univ fun k _ => (hmode k).1
    refine ⟨hint_A, ?_⟩
    unfold reactingAction
    rw [integral_finsetSum Finset.univ fun k _ => (hmode k).1]
    calc
      (∑ k : Fin M, ∫ xC, (∑' n : ι, ‖A k n xC‖ ^ 2) ∂μC)
          = ∑ k : Fin M, (β / 2) * (lam k) ^ 2 *
              ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μC :=
            Finset.sum_congr rfl fun k _ => (hmode k).2
      _ ≤ ∑ k : Fin M, (β / 2) * (α_max / (N : ℝ)) * (C_C * (N_TS : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hlam_sq k]
            have h1 : (β / 2) * (α k / (N : ℝ)) ≤ (β / 2) * (α_max / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hα_le k) hN_pos.le) (by positivity)
            have h2 : 0 ≤ (β / 2) * (α k / (N : ℝ)) :=
              mul_nonneg (by positivity) (div_nonneg (hα_nn k) hN_pos.le)
            have h3 : 0 ≤ C_C * (N_TS : ℝ) := mul_nonneg hCC_nn (Nat.cast_nonneg N_TS)
            have h4 : 0 ≤ ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ xC, ‖M_C k n xC‖ ^ 2 ∂μC :=
              tsum_nonneg fun n => mul_nonneg (hw_nn k n) (integral_nonneg fun _ => sq_nonneg _)
            exact mul_le_mul h1 (hfluct k) h4 (h2.trans h1)
      _ = (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hR := hagg μ_R hint_MC_R hsum_MC_R hfluct_R
  have hTS := hagg μ_TS hint_MC_TS hsum_MC_TS hfluct_TS
  have hmain := thm_3_1c_quantum_barrier_bound μ_R μ_TS μ_env β hβ A B
    hZ_env_pos hint_env_B hint_cross_tsum hshift_inv hint_exp_cross
    hR.1 hTS.1 hint_ratio_R hint_ratio_TS C_env hsubG
  refine ⟨hR.1, hTS.1, hR.2, hTS.2, ?_, ?_⟩
  · intro hle1
    rcases hα_max_nn with hα_nn' | hM0
    · exact (hmain.2.2.2.2.2.2 N N_TS α_max C_C hN hα_nn' hCC_nn hR.2 hTS.2).1 hle1
    · subst hM0
      have h1 := hmain.2.2.2.2.1 hle1
      have hA0 : ∀ xC, reactingAction A xC = 0 := fun xC => by
        unfold reactingAction
        exact Finset.sum_empty
      simp only [hA0, integral_zero, mul_zero] at h1
      have h0 : -(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B) -
          -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B) = 0 := by linarith
      rw [h0, abs_zero]
      simp
  · intro hgt1 C_Λ hint_cgf_R hint_cgf_TS hcgf_R hcgf_TS
    have h2 := hmain.2.2.2.2.2.1 hgt1 hint_cgf_R hint_cgf_TS
    have hinv_nn : 0 ≤ 1 / β := by positivity
    have hR_div : (1 / β) * ∫ xC, reactingAction A xC ∂μ_R ≤
        (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hR.2 hinv_nn
      refine h.trans (le_of_eq ?_)
      field_simp [hβ.ne']
    have hTS_div : (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS ≤
        (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hTS.2 hinv_nn
      refine h.trans (le_of_eq ?_)
      field_simp [hβ.ne']
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [h2.2.2.1, hR_div, hcgf_TS]
    · linarith [h2.2.2.2, hTS_div, hcgf_R]

/-- Theorem 3.1(c) companion (Eq. (11) product-law factorization): Starting from a product
probability law `μ_C ⊗ μ_env` (`V_int(x_C, x_env) = 0`) with summability and integrability,
integrating `exp(-∑_{k,n} ‖A_k^{(n)} + B_k^{(n)}‖²)` and multiplying by `(∫ exp(-ℬ) dμ_env)⁻¹`
yields `barrierZRatio` (physical partition interpretation retains the positive environment
denominator in the barrier theorem). -/
theorem thm_3_1c_product_factorization
    {Ω_C Ω_env ι : Type*} [MeasurableSpace Ω_C] [MeasurableSpace Ω_env]
    (μ_C : Measure Ω_C) [IsProbabilityMeasure μ_C]
    (μ_env : Measure Ω_env) [IsProbabilityMeasure μ_env]
    {M : ℕ} (A : Fin M → ι → Ω_C → ℂ) (B : Fin M → ι → Ω_env → ℂ)
    (hsumA : ∀ k xC, Summable (fun n : ι => ‖A k n xC‖ ^ 2))
    (hsumB : ∀ k xE, Summable (fun n : ι => ‖B k n xE‖ ^ 2))
    (hsumAB : ∀ k xC xE, Summable (fun n : ι => (star (A k n xC) * B k n xE).re))
    (hint_prod : Integrable
      (fun p : Ω_C × Ω_env =>
        Real.exp (-(∑ k : Fin M, ∑' n : ι, ‖A k n p.1 + B k n p.2‖ ^ 2)))
      (μ_C.prod μ_env)) :
    (∀ xC xE,
      (∑ k : Fin M, ∑' n : ι, ‖A k n xC + B k n xE‖ ^ 2) =
        reactingAction A xC + envAction B xE + 2 * crossAction A B xC xE) ∧
    (∫ xE, Real.exp (-(envAction B xE)) ∂μ_env)⁻¹ *
      (∫ p : Ω_C × Ω_env,
        Real.exp (-(∑ k : Fin M, ∑' n : ι, ‖A k n p.1 + B k n p.2‖ ^ 2))
        ∂(μ_C.prod μ_env)) =
      barrierZRatio μ_C μ_env A B := by
  have hquad : ∀ xC xE,
      (∑ k : Fin M, ∑' n : ι, ‖A k n xC + B k n xE‖ ^ 2) =
        reactingAction A xC + envAction B xE + 2 * crossAction A B xC xE := by
    intro xC xE
    unfold reactingAction envAction crossAction
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : ∀ n : ι, ‖A k n xC + B k n xE‖ ^ 2 =
        (‖A k n xC‖ ^ 2 + ‖B k n xE‖ ^ 2) + 2 * (star (A k n xC) * B k n xE).re := by
      intro n
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add]
      have hconj : (A k n xC * (starRingEnd ℂ) (B k n xE)).re = (star (A k n xC) * B k n xE).re := by
        have h1 : (starRingEnd ℂ) (A k n xC * (starRingEnd ℂ) (B k n xE)) =
            star (A k n xC) * B k n xE := by simp
        rw [← Complex.conj_re (A k n xC * (starRingEnd ℂ) (B k n xE)), h1]
      rw [hconj]
    simp_rw [hpt]
    rw [Summable.tsum_add ((hsumA k xC).add (hsumB k xE)) ((hsumAB k xC xE).mul_left 2),
      Summable.tsum_add (hsumA k xC) (hsumB k xE), tsum_mul_left]
  refine ⟨hquad, ?_⟩
  rw [integral_prod _ hint_prod]
  unfold barrierZRatio dressedEnvExpect
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun xC => ?_)
  have hexp_split : ∀ xE,
      Real.exp (-(∑ k : Fin M, ∑' n : ι, ‖A k n xC + B k n xE‖ ^ 2)) =
        Real.exp (-(reactingAction A xC)) *
          (Real.exp (-(envAction B xE)) * Real.exp (-2 * crossAction A B xC xE)) := by
    intro xE
    rw [hquad xC xE, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hexp_split]
  rw [integral_const_mul]
  ring

/-- Theorem 3.1(b) companion (multimode finite-`P` complex Gaussian integration):
Integrates `M × P` independent complex Gaussian cavity coordinates at fixed dipoles via
Fubini product integration, yielding the multimode finite-`P` effective-action factor of
Eqs. (5)--(6) (real centroid and conjugate pairing remain separate). -/
theorem thm_3_1b_multimode_finiteP_gaussian_integral
    {M P : ℕ} (β hbar : ℝ) (hβ : 0 < β) (hhbar : 0 < hbar)
    (ω lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (γ : Fin M → Fin P → ℝ) (hγ : ∀ k n, 0 ≤ γ k n)
    (ν : Fin P → ℝ) (M_dip : Fin M → Fin P → ℂ) :
    (∫ qr : Fin M × Fin P → ℝ, ∫ qi : Fin M × Fin P → ℝ,
      ∏ p : Fin M × Fin P,
        Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam p.1) (ν p.2)
          ((qr p : ℂ) + (qi p : ℂ) * Complex.I) (M_dip p.1 p.2)) / hbar)) =
    (∫ qr : Fin M × Fin P → ℝ, ∫ qi : Fin M × Fin P → ℝ,
      ∏ p : Fin M × Fin P,
        Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) 0 (ν p.2)
          ((qr p : ℂ) + (qi p : ℂ) * Complex.I) 0) / hbar)) *
      Real.exp (-(β / 2) * ∑ k : Fin M, (lam k) ^ 2 *
        ∑ n : Fin P, matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n‖ ^ 2) := by
  have hsingle := thm_3_1b_matsubara_action.2.2.1
  have hinner : ∀ (lam' : Fin M → ℝ) (M' : Fin M → Fin P → ℂ) (qr : Fin M × Fin P → ℝ),
      (∫ qi : Fin M × Fin P → ℝ,
        ∏ p : Fin M × Fin P,
          Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam' p.1) (ν p.2)
            ((qr p : ℂ) + (qi p : ℂ) * Complex.I) (M' p.1 p.2)) / hbar)) =
      ∏ p : Fin M × Fin P,
        ∫ q : ℝ,
          Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam' p.1) (ν p.2)
            ((qr p : ℂ) + (q : ℂ) * Complex.I) (M' p.1 p.2)) / hbar) := by
    intro lam' M' qr
    exact integral_fintype_prod_volume_eq_prod (fun (p : Fin M × Fin P) (q : ℝ) =>
      Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam' p.1) (ν p.2)
        ((qr p : ℂ) + (q : ℂ) * Complex.I) (M' p.1 p.2)) / hbar))
  have hinner_lhs : ∀ qr : Fin M × Fin P → ℝ,
      (∫ qi : Fin M × Fin P → ℝ,
        ∏ p : Fin M × Fin P,
          Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam p.1) (ν p.2)
            ((qr p : ℂ) + (qi p : ℂ) * Complex.I) (M_dip p.1 p.2)) / hbar)) =
      ∏ p : Fin M × Fin P,
        ∫ q : ℝ,
          Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam p.1) (ν p.2)
            ((qr p : ℂ) + (q : ℂ) * Complex.I) (M_dip p.1 p.2)) / hbar) :=
    hinner lam M_dip
  have hinner_rhs : ∀ qr : Fin M × Fin P → ℝ,
      (∫ qi : Fin M × Fin P → ℝ,
        ∏ p : Fin M × Fin P,
          Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) 0 (ν p.2)
            ((qr p : ℂ) + (qi p : ℂ) * Complex.I) 0) / hbar)) =
      ∏ p : Fin M × Fin P,
        ∫ q : ℝ,
          Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) 0 (ν p.2)
            ((qr p : ℂ) + (q : ℂ) * Complex.I) 0) / hbar) :=
    hinner (fun _ => 0) (fun _ _ => 0)
  simp_rw [hinner_lhs, hinner_rhs]
  rw [integral_fintype_prod_volume_eq_prod (fun (p : Fin M × Fin P) (qr : ℝ) =>
        ∫ q : ℝ, Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam p.1) (ν p.2)
          ((qr : ℂ) + (q : ℂ) * Complex.I) (M_dip p.1 p.2)) / hbar)),
      integral_fintype_prod_volume_eq_prod (fun (p : Fin M × Fin P) (qr : ℝ) =>
        ∫ q : ℝ, Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) 0 (ν p.2)
          ((qr : ℂ) + (q : ℂ) * Complex.I) 0) / hbar))]
  have hprod_eq :
      (∏ p : Fin M × Fin P,
        ∫ qr : ℝ, ∫ q : ℝ,
          Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) (lam p.1) (ν p.2)
            ((qr : ℂ) + (q : ℂ) * Complex.I) (M_dip p.1 p.2)) / hbar)) =
      (∏ p : Fin M × Fin P,
        (∫ qr : ℝ, ∫ q : ℝ,
          Real.exp (-(cavityMatsubaraAction β hbar (ω p.1) (γ p.1 p.2) 0 (ν p.2)
            ((qr : ℂ) + (q : ℂ) * Complex.I) 0) / hbar)) *
          Real.exp (-(β / 2) * (lam p.1) ^ 2 *
            matsubaraWeight (ω p.1) (γ p.1 p.2) (ν p.2) * ‖M_dip p.1 p.2‖ ^ 2)) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    exact hsingle β hbar (ω p.1) (γ p.1 p.2) (lam p.1) (ν p.2) hβ hhbar (hω p.1) (hγ p.1 p.2)
      (M_dip p.1 p.2)
  rw [hprod_eq, Finset.prod_mul_distrib]
  congr 1
  rw [← Real.exp_sum, Fintype.sum_prod_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- Theorem 3.1(c) companion (uniform Gaussian/RPA screening upper bound across all
Matsubara modes): given a finite common spectral cap `0 ≼ G_n ≼ λ_max I` uniformly in `n`,
proves the uniform strict sub-unity upper bound `G_n (I + G_n)⁻¹ ≼ (λ_max / (1 + λ_max)) I < I`
across every mode `n` (the cap need not be attained; Gaussian-law identification is separate). -/
theorem thm_3_1c_gaussian_rpa_uniform_sup
    {ι : Type*} {M : ℕ}
    (G : ι → Matrix (Fin M) (Fin M) ℂ) (hG : ∀ n, (G n).PosSemidef)
    (lam_max : ℝ) (hlam_nn : 0 ≤ lam_max)
    (hspec : ∀ n (v : Fin M → ℂ), (star v ⬝ᵥ (G n).mulVec v).re ≤ lam_max * (star v ⬝ᵥ v).re) :
    lam_max / (1 + lam_max) < 1 ∧
    (∀ n : ι, (1 + G n).PosDef) ∧
    ∀ (n : ι) (v : Fin M → ℂ),
      0 ≤ (star v ⬝ᵥ (G n * (1 + G n)⁻¹).mulVec v).re ∧
      (star v ⬝ᵥ (G n * (1 + G n)⁻¹).mulVec v).re ≤
        (lam_max / (1 + lam_max)) * (star v ⬝ᵥ v).re := by
  have hlt1 : lam_max / (1 + lam_max) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨hlt1, fun n => (thm_3_1c_gaussian_rpa_norm (G n) (hG n) lam_max hlam_nn (hspec n)).1,
    fun n v => (thm_3_1c_gaussian_rpa_norm (G n) (hG n) lam_max hlam_nn (hspec n)).2.2 v⟩

end OpticalCavityChemistryParadox.Proofs
