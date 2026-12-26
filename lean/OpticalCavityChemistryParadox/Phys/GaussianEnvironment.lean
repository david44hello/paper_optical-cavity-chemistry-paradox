-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.BeadBarrier
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Matrix.PosDef

import OpticalCavityChemistryParadox.Phys.GaussianEnvironment.Modes
import OpticalCavityChemistryParadox.Proofs.Equilibrium
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

open GaussianEnv
open scoped ComplexConjugate

/-! ### The covariance matrices -/

/-- `G_n = 2 E[B^{(n)} B^{(n)†}]`. -/
private lemma envCov_apply {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (C : Finset (Fin S.N)) (n : Fin P) (k k' : Fin S.M) :
    S.envCov β hbar P C n k k' = 2 * ∫ x, modeVec S β hbar Cᶜ x (n, k) *
      conj (modeVec S β hbar Cᶜ x (n, k')) ∂S.matterLaw β hbar P := by
  have hw := fun k => beadWeight_nonneg (P := P) hS hβ hħ k n
  have ha : ∀ k, √(β / 2 * S.lam k ^ 2 * S.beadWeight β hbar P k n) =
      √(β / 2) * S.lam k * √(S.beadWeight β hbar P k n) := fun k => by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (hS.lam_nonneg k)]
  have hb : (√(β / 2) : ℂ) * √(β / 2) = β / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have e : ∀ x, modeVec S β hbar Cᶜ x (n, k) * conj (modeVec S β hbar Cᶜ x (n, k')) =
      ((β / 2 * S.lam k * S.lam k' *
        √(S.beadWeight β hbar P k n * S.beadWeight β hbar P k' n) : ℝ) : ℂ) *
      (dftCoeff (fun s => S.dipOn Cᶜ k (x s)) n *
        star (dftCoeff (fun s => S.dipOn Cᶜ k' (x s)) n)) := fun x => by
    simp only [modeVec, PFSystem.scaledMode, map_mul, Complex.conj_ofReal, ha,
      Real.sqrt_mul (hw k), Complex.star_def]
    push_cast
    linear_combination ((S.lam k : ℂ) * S.lam k' * √(S.beadWeight β hbar P k n) *
      √(S.beadWeight β hbar P k' n) * dftCoeff (fun s => S.dipOn Cᶜ k (x s)) n *
      conj (dftCoeff (fun s => S.dipOn Cᶜ k' (x s)) n)) * hb
  simp_rw [e]
  rw [integral_const_mul, PFSystem.envCov, Matrix.of_apply]
  push_cast
  ring

private lemma envCov_neg {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (C : Finset (Fin S.N)) (n : Fin P) (k k' : Fin S.M) :
    S.envCov β hbar P C (-n) k k' = conj (S.envCov β hbar P C n k k') := by
  rw [envCov_apply hS hβ hħ, envCov_apply hS hβ hħ, map_mul, ← integral_conj]
  simp only [modeVec_neg, map_mul, map_ofNat]

private lemma envCov_posSemidef {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (C : Finset (Fin S.N)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hG : ProbabilityTheory.IsGaussian ((S.matterLaw β hbar P).map (S.envDipPath P C)))
    (n : Fin P) : (S.envCov β hbar P C n).PosSemidef := by
  have hL := memLp_modeVec (P := P) (β := β) (hbar := hbar) hdip' hG
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine Matrix.IsHermitian.ext fun k k' => ?_
    rw [envCov_apply hS hβ hħ, envCov_apply hS hβ hħ, Complex.star_def, map_mul, ← integral_conj]
    simp [mul_comm, map_ofNat]
  · have hi : ∀ k k', Integrable (fun x => conj (v k) * v k' * (modeVec S β hbar Cᶜ x (n, k) *
        conj (modeVec S β hbar Cᶜ x (n, k')))) (S.matterLaw β hbar P) := fun k k' =>
      ((hL (n, k)).integrable_mul (hL (n, k')).star).const_mul _
    have e : ∀ x, ((‖∑ k, conj (v k) * modeVec S β hbar Cᶜ x (n, k)‖ ^ 2 : ℝ) : ℂ) =
        ∑ k, ∑ k', conj (v k) * v k' * (modeVec S β hbar Cᶜ x (n, k) *
          conj (modeVec S β hbar Cᶜ x (n, k'))) := fun x => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      simp only [map_mul, Complex.conj_conj]
      ring
    have h : star v ⬝ᵥ (S.envCov β hbar P C n *ᵥ v) =
        ((2 * ∫ x, ‖∑ k, conj (v k) * modeVec S β hbar Cᶜ x (n, k)‖ ^ 2
          ∂S.matterLaw β hbar P : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← integral_complex_ofReal]
      simp_rw [e]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hi k k']
      simp_rw [fun k => integral_finsetSum Finset.univ fun k' _ => hi k k', integral_const_mul]
      simp only [dotProduct, Matrix.mulVec, envCov_apply hS hβ hħ, Finset.mul_sum, Pi.star_apply,
        Complex.star_def]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      push_cast
      ring
    rw [h]
    exact Complex.zero_le_real.mpr (by positivity)

/-- **Theorem 3.1(c), Gaussian/RPA environments, exact screening formula.** For an environment with
jointly Gaussian dipole paths, correlated in any way between modes and with any mean, the covariance
matrices satisfy `G_n ≽ 0`, and
`E_{P̃_env}[e^{-2 Re ∑ A* B}] = exp(∑_{n≠0} A_n† G_n (1 + G_n)⁻¹ A_n)`. -/
theorem gaussian_screening (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hG : ProbabilityTheory.IsGaussian ((S.matterLaw β hbar P).map (S.envDipPath P C))) :
    (∀ n, (S.envCov β hbar P C n).PosSemidef) ∧
    ∀ x, S.dressedEnv β hbar P C (fun x' => Real.exp (-2 * S.crossTerm β hbar P C x x')) =
      Real.exp (∑ n ∈ Finset.univ.erase (0 : Fin P),
        (star (fun k => S.scaledMode β hbar P C k n x) ⬝ᵥ
          (S.envCov β hbar P C n * (1 + S.envCov β hbar P C n)⁻¹).mulVec
            fun k => S.scaledMode β hbar P C k n x).re) := by
  have hpsd := envCov_posSemidef hS hβ hħ C hdip' hG
  refine ⟨hpsd, fun x => ?_⟩
  have hprob := isProbabilityMeasure_matterLaw hZ0 hZ
  have hgauss := isGaussian_modeVec (P := P) (β := β) (hbar := hbar) hdip' hG
  have hmeas := measurable_modeVec (P := P) (β := β) (hbar := hbar) hdip'
  have hdet : ∀ n, IsUnit (1 + S.envCov β hbar P C n).det := fun n =>
    ((Matrix.PosDef.one.add_posSemidef (hpsd n)).det_pos.ne').isUnit
  set A := modeVec S β hbar C x with hA
  set R : Fin P → Fin S.M → ℂ := fun n =>
    (1 + S.envCov β hbar P C n)⁻¹ *ᵥ fun k => A (n, k) with hR
  have h1 : ∀ n k, R n k + (S.envCov β hbar P C n *ᵥ R n) k = A (n, k) := fun n k => by
    have h : (1 + S.envCov β hbar P C n) *ᵥ R n = fun k => A (n, k) := by
      rw [hR, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet n), Matrix.one_mulVec]
    have h2 := congrFun h k
    rwa [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at h2
  have hRneg : ∀ n k, R (-n) k = conj (R n k) := fun n => by
    have h : (1 + S.envCov β hbar P C (-n)) *ᵥ (fun k => conj (R n k)) = fun k => A (-n, k) := by
      ext k
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, hA, modeVec_neg, ← hA, ← h1 n k,
        map_add]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, envCov_neg hS hβ hħ]
    have h2 : R (-n) = fun k => conj (R n k) := by
      rw [hR]
      simp only
      rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet (-n)), Matrix.one_mulVec]
    exact congrFun h2
  have key := gauss_ratio ((S.matterLaw β hbar P).map (modeVec S β hbar Cᶜ))
    (fun nk => by
      rw [integral_map hmeas.aemeasurable (measurable_pi_apply nk).aestronglyMeasurable]
      exact integral_modeVec hS hdip' nk.1 nk.2)
    A (fun nk => -2 * R nk.1 nk.2) (fun nk => -(S.envCov β hbar P C nk.1 *ᵥ R nk.1) nk.2)
    (fun nk => by
      rw [integral_map hmeas.aemeasurable (by fun_prop)]
      rw [integral_pair_mul hS hdip' hG _ (fun n k => by simp [hRneg, map_ofNat]) nk.1 nk.2]
      simp only [Matrix.mulVec, dotProduct, envCov_apply hS hβ hħ, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k' _ => by ring)
    (fun nk => by
      have := h1 nk.1 nk.2
      linear_combination (-2 : ℂ) * this)
  have hc : Continuous (nsq : (Fin P × Fin S.M → ℂ) → ℝ) := continuous_nsq
  rw [integral_map hmeas.aemeasurable
      (by fun_prop : Continuous fun b => Real.exp (-nsq b - 2 * pair A b)).aestronglyMeasurable,
    integral_map hmeas.aemeasurable
      (by fun_prop : Continuous fun b : Fin P × Fin S.M → ℂ =>
        Real.exp (-nsq b)).aestronglyMeasurable] at key
  simp_rw [nsq_modeVec, hA, pair_modeVec] at key
  have hpos : 0 < ∫ x, Real.exp (-S.quadAction β hbar P Cᶜ x) ∂S.matterLaw β hbar P := by
    refine integral_exp_pos (Integrable.of_bound (C := 1) ?_ (.of_forall fun x' => ?_))
    · simp_rw [← nsq_modeVec]
      exact ((by fun_prop : Continuous fun b : Fin P × Fin S.M → ℂ =>
        Real.exp (-nsq b)).measurable.comp hmeas).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.abs_exp, ← nsq_modeVec]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nsq_nonneg _))
  have e1 : ∀ x', Real.exp (-S.quadAction β hbar P Cᶜ x') *
      Real.exp (-2 * S.crossTerm β hbar P C x x') =
      Real.exp (-S.quadAction β hbar P Cᶜ x' - 2 * S.crossTerm β hbar P C x x') := fun x' => by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [PFSystem.dressedEnv]
  simp_rw [e1]
  rw [key, mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
  congr 1
  rw [pair_apply, Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin P))]
  simp only [modeVec_zero, star_zero, zero_mul, Complex.zero_re, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Matrix.mulVec_mulVec, dotProduct, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [hR, hA, modeVec]

/-! ### Uniform bounds -/

/-- The sum of the norms of the entries bounds a Hermitian matrix. -/
private lemma posSemidef_smul_one_sub {M : ℕ} {G : Matrix (Fin M) (Fin M) ℂ} (hG : G.IsHermitian)
    {g : ℝ} (hg : ∑ k, ∑ k', ‖G k k'‖ ≤ g) :
    ((g : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - G).PosSemidef := by
  have hH : ((g : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - G).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hG
    ext k k'
    by_cases h : k = k'
    · simp [h]
    · simp [h, Ne.symm h]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hH.im_star_dotProduct_mulVec_self v).symm⟩
  have hvv : (star v ⬝ᵥ v).re = ∑ k, ‖v k‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  have hsum : ‖star v ⬝ᵥ (G *ᵥ v)‖ ≤ (∑ k, ∑ k', ‖G k k'‖) * ∑ k, ‖v k‖ ^ 2 := by
    have hT : ∀ k, ‖v k‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := fun k =>
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    generalize ∑ j, ‖v j‖ ^ 2 = T at hT ⊢
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
    rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
    have h3 : ‖v k‖ * ‖v k'‖ ≤ T := by nlinarith [sq_nonneg (‖v k‖ - ‖v k'‖), hT k, hT k']
    calc ‖v k‖ * (‖G k k'‖ * ‖v k'‖) = ‖G k k'‖ * (‖v k‖ * ‖v k'‖) := by ring
      _ ≤ ‖G k k'‖ * T := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have hle := (Complex.re_le_norm _).trans hsum
  have hnn : 0 ≤ ∑ k, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hg hnn
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hvv]
  linarith

/-- **Theorem 3.1(c), Gaussian/RPA environments.** With `g` an upper bound for all eigenvalues of all
`G_n`, `n ≠ 0`, the sub-Gaussian bound holds with `2 C_env = g/(1+g) < 1`. Such a `g` always
exists, and taking the largest eigenvalue gives the printed supremum. -/
theorem subGaussian_of_gaussian (S : PFSystem) (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) (hdip' : ∀ k, Measurable (S.dipOn Cᶜ k))
    (hG : ProbabilityTheory.IsGaussian ((S.matterLaw β hbar P).map (S.envDipPath P C))) :
    (∀ g : ℝ, 0 ≤ g →
      (∀ n : Fin P, n ≠ 0 → ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) -
        S.envCov β hbar P C n).PosSemidef) →
      g / (1 + g) < 1 ∧ S.SubGaussianEnv β hbar P C (g / (1 + g) / 2)) ∧
    ∃ g : ℝ, 0 ≤ g ∧ ∀ n : Fin P, n ≠ 0 → ((g : ℂ) • (1 : Matrix (Fin S.M) (Fin S.M) ℂ) -
        S.envCov β hbar P C n).PosSemidef := by
  obtain ⟨hpsd, hscreen⟩ := gaussian_screening S hS hβ hħ hZ0 hZ C hdip hdip' hG
  refine ⟨fun g hg hbound => ⟨(div_lt_one (by linarith)).mpr (by linarith),
    .of_forall fun x => ?_⟩, ?_⟩
  · rw [hscreen x, Real.exp_le_exp, mul_div_cancel₀ _ (two_ne_zero' ℝ), PFSystem.quadAction,
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hspec : ∀ v : Fin S.M → ℂ,
        (star v ⬝ᵥ (S.envCov β hbar P C n).mulVec v).re ≤ g * (star v ⬝ᵥ v).re := fun v => by
      have h := (Complex.nonneg_iff.mp
        ((hbound n (Finset.ne_of_mem_erase hn)).dotProduct_mulVec_nonneg v)).1
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h
      linarith
    refine ((Proofs.thm_3_1c_gaussian_rpa_norm _ (hpsd n) g hg hspec).2.2 _).2.trans (le_of_eq ?_)
    congr 1
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  · refine ⟨∑ n, ∑ k, ∑ k', ‖S.envCov β hbar P C n k k'‖, by positivity, fun n _ =>
      posSemidef_smul_one_sub (hpsd n).isHermitian ?_⟩
    exact Finset.single_le_sum (f := fun n => ∑ k, ∑ k', ‖S.envCov β hbar P C n k k'‖)
      (fun _ _ => by positivity) (Finset.mem_univ n)

end OpticalCavityChemistryParadox
