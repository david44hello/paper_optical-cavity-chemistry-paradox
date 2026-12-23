-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators
open MeasureTheory

/-! ### A smooth truncation of the identity -/

/-- There is a `C²` function `g` vanishing on `[2, ∞)`, with `|g'| ≤ 1`, `g'(0) = 1` and bounded
second derivative. Its rescalings `R g(h/R)` are the truncated energies used as test functions. -/
private lemma exists_energy_cutoff :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ (∀ t, 2 ≤ t → g t = 0) ∧ (∀ t, |deriv g t| ≤ 1) ∧
      deriv g 0 = 1 ∧ ∃ C, 0 ≤ C ∧ ∀ t, |deriv (deriv g) t| ≤ C := by
  let χ : ℝ → ℝ := fun t => 1 - Real.smoothTransition (t - 1)
  have hχ : ContDiff ℝ 1 χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hχc : Continuous χ := hχ.continuous
  have hχone : ∀ t, t ≤ 1 → χ t = 1 := fun t ht => by
    simp only [χ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hχzero : ∀ t, 2 ≤ t → χ t = 0 := fun t ht => by
    simp only [χ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have hderiv : ∀ t, HasDerivAt (fun s => ∫ r in (2 : ℝ)..s, χ r) (χ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hχc.intervalIntegrable _ _)
      (hχc.stronglyMeasurableAtFilter _ _) hχc.continuousAt
  have hd : deriv (fun s => ∫ r in (2 : ℝ)..s, χ r) = χ := funext fun t => (hderiv t).deriv
  refine ⟨fun s => ∫ r in (2 : ℝ)..s, χ r, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ContDiff ℝ (1 + 1) (fun s => ∫ r in (2 : ℝ)..s, χ r) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun t => (hderiv t).differentiableAt, by simp, ?_⟩
      rw [hd]
      exact hχ
    simpa [one_add_one_eq_two] using h
  · intro t ht
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le ht] at hs
    exact hχzero s hs.1.le
  · intro t
    rw [hd, abs_le]
    have h0 := Real.smoothTransition.nonneg (t - 1)
    have h1 := Real.smoothTransition.le_one (t - 1)
    simp only [χ]
    constructor <;> linarith
  · rw [hd]
    exact hχone 0 zero_le_one
  · rw [hd]
    have hcont : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
    rcases lt_or_ge t 1 with ht | ht
    · have : χ =ᶠ[nhds t] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds ht] with s hs using hχone s (le_of_lt hs)
      rw [this.deriv_eq]
      simp
    rcases lt_or_ge 2 t with ht' | ht'
    · have : χ =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds ht'] with s hs using hχzero s (le_of_lt hs)
      rw [this.deriv_eq]
      simp
    · exact (hC t ⟨ht, ht'⟩).trans (le_max_left _ _)

/-! ### The energy and its derivatives -/

section Energy

variable {ι : Type*} [Fintype ι]

/-- Total energy `∑ p_a²/(2 m_a) + U(x)`. -/
private noncomputable def totalEnergy (mass : ι → ℝ) (U : (ι → ℝ) → ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∑ a, z.2 a ^ 2 / (2 * mass a) + U z.1

/-- The momentum coordinate `p_a` as a continuous linear functional on phase space. -/
private noncomputable def momCLM (a : ι) : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))

omit [Fintype ι] in
private lemma hasFDerivAt_mom(a : ι) (z : (ι → ℝ) × (ι → ℝ)) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) => z.2 a) (momCLM a) z :=
  (momCLM a).hasFDerivAt

/-- Derivative of the total energy. -/
private noncomputable def energyDeriv (mass : ι → ℝ) (U : (ι → ℝ) → ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  ∑ a, (z.2 a / mass a) • momCLM a +
    (fderiv ℝ U z.1).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))

private lemma hasFDerivAt_totalEnergy {mass : ι → ℝ} (hmass : ∀ a, 0 < mass a)
    {U : (ι → ℝ) → ℝ} (hU : Differentiable ℝ U) (z : (ι → ℝ) × (ι → ℝ)) :
    HasFDerivAt (totalEnergy mass U) (energyDeriv mass U z) z := by
  have h1 : HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) => ∑ a, z.2 a ^ 2 / (2 * mass a))
      (∑ a, (z.2 a / mass a) • momCLM a) z := by
    refine HasFDerivAt.fun_sum fun a _ => ?_
    have h := ((hasFDerivAt_mom a z).pow 2).mul_const (2 * mass a)⁻¹
    have hma := (hmass a).ne'
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    · ext v <;> simp <;> field_simp
    · simp [div_eq_mul_inv]
  have h2 : HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) => U z.1)
      ((fderiv ℝ U z.1).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))) z :=
    (hU z.1).hasFDerivAt.comp z hasFDerivAt_fst
  exact h1.add h2

private lemma contDiff_totalEnergy (mass : ι → ℝ) {U : (ι → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 2 (totalEnergy mass U) := by
  refine ContDiff.add (ContDiff.sum fun a _ => ?_) (hU.comp contDiff_fst)
  exact ((momCLM a).contDiff.pow 2).div_const _

variable [DecidableEq ι]

private lemma energyDeriv_pos (mass : ι → ℝ) (U : (ι → ℝ) → ℝ) (z : (ι → ℝ) × (ι → ℝ)) (a : ι) :
    energyDeriv mass U z (Pi.single a 1, 0) = fderiv ℝ U z.1 (Pi.single a 1) := by
  simp [energyDeriv, momCLM]

private lemma energyDeriv_mom (mass : ι → ℝ) (U : (ι → ℝ) → ℝ) (z : (ι → ℝ) × (ι → ℝ)) (a : ι) :
    energyDeriv mass U z (0, Pi.single a 1) = z.2 a / mass a := by
  simp [energyDeriv, momCLM, Pi.single_apply]

omit [DecidableEq ι] in
/-- First derivative of the truncated energy `R g(H/R)`. -/
private lemma hasFDerivAt_truncated {mass : ι → ℝ} (hmass : ∀ a, 0 < mass a)
    {U : (ι → ℝ) → ℝ} (hU : Differentiable ℝ U) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {R : ℝ} (hR : 0 < R) (z : (ι → ℝ) × (ι → ℝ)) :
    HasFDerivAt (fun z => R * g (totalEnergy mass U z / R))
      (deriv g (totalEnergy mass U z / R) • energyDeriv mass U z) z := by
  have h1 := (hasFDerivAt_totalEnergy hmass hU z).mul_const R⁻¹
  have h2 : HasDerivAt g (deriv g (totalEnergy mass U z * R⁻¹)) (totalEnergy mass U z * R⁻¹) :=
    (hg _).hasDerivAt
  have h3 := (h2.comp_hasFDerivAt z h1).const_mul R
  simp only [div_eq_mul_inv]
  refine h3.congr_fderiv ?_
  have hR' := hR.ne'
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

/-- Second momentum derivative of the truncated energy. -/
private lemma fderiv_fderiv_truncated {mass : ι → ℝ} (hmass : ∀ a, 0 < mass a)
    {U : (ι → ℝ) → ℝ} (hU : Differentiable ℝ U) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {R : ℝ} (hR : 0 < R) (z : (ι → ℝ) × (ι → ℝ)) (a : ι) :
    fderiv ℝ (fun z' => fderiv ℝ (fun z => R * g (totalEnergy mass U z / R)) z'
        (0, Pi.single a 1)) z (0, Pi.single a 1) =
      deriv (deriv g) (totalEnergy mass U z / R) / R * (z.2 a / mass a) ^ 2 +
        deriv g (totalEnergy mass U z / R) / mass a := by
  have hgd : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hg' : Differentiable ℝ (deriv g) := by
    have h : ContDiff ℝ (1 + 1) g := by simpa [one_add_one_eq_two] using hg
    exact ((contDiff_succ_iff_deriv.1 h).2.2).differentiable one_ne_zero
  have hfun : (fun z' => fderiv ℝ (fun z => R * g (totalEnergy mass U z / R)) z'
      (0, Pi.single a 1)) =
      fun z' => deriv g (totalEnergy mass U z' * R⁻¹) * (z'.2 a * (mass a)⁻¹) := by
    funext w
    rw [(hasFDerivAt_truncated hmass hU hgd hR w).fderiv]
    simp [energyDeriv_mom, div_eq_mul_inv]
  have h1 := (hasFDerivAt_totalEnergy hmass hU z).mul_const R⁻¹
  have h2 : HasDerivAt (deriv g) (deriv (deriv g) (totalEnergy mass U z * R⁻¹))
      (totalEnergy mass U z * R⁻¹) := (hg' _).hasDerivAt
  have h3 := (h2.comp_hasFDerivAt z h1).mul ((hasFDerivAt_mom a z).mul_const (mass a)⁻¹)
  rw [hfun]
  have h4 := h3.fderiv
  simp only [Function.comp_def] at h4
  change fderiv ℝ (fun z' => deriv g (totalEnergy mass U z' * R⁻¹) * (z'.2 a * (mass a)⁻¹)) z = _
    at h4
  rw [h4]
  simp only [add_apply, smul_apply, energyDeriv_mom,
    smul_eq_mul, momCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, div_eq_mul_inv]
  ring

omit [DecidableEq ι] in
/-- The truncated energy has compact support when the sublevel sets of `U` are bounded. -/
private lemma hasCompactSupport_truncated {mass : ι → ℝ} (hmass : ∀ a, 0 < mass a)
    {U : (ι → ℝ) → ℝ} (hU : Continuous U)
    (hcoer : ∀ R : ℝ, Bornology.IsBounded {x | U x ≤ R}) {g : ℝ → ℝ}
    (hg : ∀ t, 2 ≤ t → g t = 0) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun z => R * g (totalEnergy mass U z / R)) := by
  have hkin : ∀ z : (ι → ℝ) × (ι → ℝ), 0 ≤ ∑ a, z.2 a ^ 2 / (2 * mass a) := fun z =>
    Finset.sum_nonneg fun a _ => by have := hmass a; positivity
  -- `U` is bounded below.
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, c ≤ U x := by
    have hcomp : IsCompact {x | U x ≤ 0} :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_le hU continuous_const) (hcoer 0)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hU.continuousOn
    refine ⟨-max C 0, fun x => ?_⟩
    rcases le_or_gt (U x) 0 with hx | hx
    · have h := hC x hx
      rw [Real.norm_eq_abs] at h
      linarith [neg_abs_le (U x), le_max_left C 0]
    · linarith [le_max_right C 0]
  obtain ⟨D, hD⟩ := (hcoer (2 * R)).exists_norm_le
  let P : ℝ := ∑ a, 2 * mass a * (2 * R - c)
  refine HasCompactSupport.intro
    (K := Metric.closedBall (0 : ι → ℝ) D ×ˢ Metric.closedBall (0 : ι → ℝ) (P + 1))
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) fun z hz => ?_
  suffices h : 2 ≤ totalEnergy mass U z / R by rw [hg _ h, mul_zero]
  by_contra hlt
  rw [not_le, div_lt_iff₀ hR] at hlt
  refine hz ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine hD z.1 ?_
    have := hkin z
    change U z.1 ≤ 2 * R
    unfold totalEnergy at hlt
    linarith
  · have hsum : ∑ a, z.2 a ^ 2 / (2 * mass a) ≤ 2 * R - c := by
      have := hc z.1
      unfold totalEnergy at hlt
      linarith
    have hE : 0 ≤ 2 * R - c := (hkin z).trans hsum
    have hnn : ∀ a, 0 ≤ 2 * mass a * (2 * R - c) := fun a =>
      mul_nonneg (by linarith [hmass a]) hE
    have hP : 0 ≤ P := Finset.sum_nonneg fun a _ => hnn a
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro a
    have h1 : z.2 a ^ 2 / (2 * mass a) ≤ 2 * R - c :=
      (Finset.single_le_sum (f := fun a => z.2 a ^ 2 / (2 * mass a))
        (fun b _ => by have := hmass b; positivity) (Finset.mem_univ a)).trans hsum
    have h2 : z.2 a ^ 2 ≤ 2 * mass a * (2 * R - c) := by
      rw [div_le_iff₀ (by linarith [hmass a])] at h1
      linarith
    have h3 : 2 * mass a * (2 * R - c) ≤ P :=
      Finset.single_le_sum (f := fun a => 2 * mass a * (2 * R - c)) (fun b _ => hnn b)
        (Finset.mem_univ a)
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    nlinarith

end Energy

/-! ### Action of the generator and removal of the truncation -/

/-- The generator applied to the truncated energy: the Hamiltonian part cancels, and only friction
and thermal noise remain. -/
private lemma langevinGenerator_truncated {n M : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {U : (Fin n ⊕ Fin M → ℝ) → ℝ} (hU : Differentiable ℝ U) (γ_m γ_c kB T_mol T_cav : ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R : ℝ} (hR : 0 < R)
    (z : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ)) :
    langevinGenerator m U γ_m γ_c kB T_mol T_cav
        (fun z => R * g (totalEnergy (Sum.elim m fun _ => 1) U z / R)) z =
      deriv g (totalEnergy (Sum.elim m fun _ => 1) U z / R) *
          (∑ i, γ_m * (kB * T_mol - z.2 (Sum.inl i) ^ 2 / m i) +
            ∑ k, γ_c * (kB * T_cav - z.2 (Sum.inr k) ^ 2)) +
        deriv (deriv g) (totalEnergy (Sum.elim m fun _ => 1) U z / R) / R *
          (∑ i, γ_m * kB * T_mol * (z.2 (Sum.inl i) ^ 2 / m i) +
            ∑ k, γ_c * kB * T_cav * z.2 (Sum.inr k) ^ 2) := by
  have hmass : ∀ a, 0 < (Sum.elim m fun _ => 1 : Fin n ⊕ Fin M → ℝ) a := by
    rintro (i | k)
    · exact hm i
    · exact one_pos
  unfold langevinGenerator
  simp only [fderiv_fderiv_truncated hmass hU hg hR,
    (hasFDerivAt_truncated hmass hU (hg.differentiable two_ne_zero) hR z).fderiv,
    smul_apply, energyDeriv_pos, energyDeriv_mom, smul_eq_mul,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := (hm i).ne'
    field_simp
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- Energy balance in integrated form: the mean power exchanged with the thermostats vanishes. -/
private lemma stationary_power {n M : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {U : (Fin n ⊕ Fin M → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hcoer : ∀ R : ℝ, Bornology.IsBounded {x | U x ≤ R}) (γ_m γ_c kB T_mol T_cav : ℝ)
    (ρ : Measure ((Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ))) [IsProbabilityMeasure ρ]
    (hstat : ∀ f : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ, ContDiff ℝ 2 f →
      HasCompactSupport f → ∫ z, langevinGenerator m U γ_m γ_c kB T_mol T_cav f z ∂ρ = 0)
    (hmom : ∀ a, Integrable (fun z => z.2 a ^ 2) ρ) :
    ∫ z, (∑ i, γ_m * (kB * T_mol - z.2 (Sum.inl i) ^ 2 / m i) +
      ∑ k, γ_c * (kB * T_cav - z.2 (Sum.inr k) ^ 2)) ∂ρ = 0 := by
  obtain ⟨g, hg, hg2, hg1, hg0, C, hC0, hC⟩ := exists_energy_cutoff
  have hmass : ∀ a, 0 < (Sum.elim m fun _ => 1 : Fin n ⊕ Fin M → ℝ) a := by
    rintro (i | k)
    · exact hm i
    · exact one_pos
  set K : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ :=
    totalEnergy (Sum.elim m fun _ => 1) U with hK
  have hKc : ContDiff ℝ 2 K := contDiff_totalEnergy _ hU
  set A : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ := fun z =>
    ∑ i, γ_m * (kB * T_mol - z.2 (Sum.inl i) ^ 2 / m i) +
      ∑ k, γ_c * (kB * T_cav - z.2 (Sum.inr k) ^ 2) with hA
  set B : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ := fun z =>
    ∑ i, γ_m * kB * T_mol * (z.2 (Sum.inl i) ^ 2 / m i) +
      ∑ k, γ_c * kB * T_cav * z.2 (Sum.inr k) ^ 2 with hB
  have hAi : Integrable A ρ := by
    refine (integrable_finsetSum _ fun i _ => ?_).add (integrable_finsetSum _ fun k _ => ?_)
    · exact ((integrable_const _).sub ((hmom _).div_const _)).const_mul _
    · exact ((integrable_const _).sub (hmom _)).const_mul _
  have hBi : Integrable B ρ := by
    refine (integrable_finsetSum _ fun i _ => ?_).add (integrable_finsetSum _ fun k _ => ?_)
    · exact ((hmom _).div_const _).const_mul _
    · exact (hmom _).const_mul _
  have hg'c : Continuous (deriv g) := hg.continuous_deriv one_le_two
  have hg''c : Continuous (deriv (deriv g)) := by
    have h : ContDiff ℝ (1 + 1) g := by simpa [one_add_one_eq_two] using hg
    exact ((contDiff_succ_iff_deriv.1 h).2.2).continuous_deriv le_rfl
  let F : ℕ → (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ := fun N z =>
    deriv g (K z / ((N : ℝ) + 1)) * A z + deriv (deriv g) (K z / ((N : ℝ) + 1)) / ((N : ℝ) + 1) * B z
  have hF0 : ∀ N, ∫ z, F N z ∂ρ = 0 := by
    intro N
    have hR : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h := hstat (fun z => ((N : ℝ) + 1) * g (K z / ((N : ℝ) + 1)))
      (contDiff_const.mul (hg.comp (hKc.div_const _)))
      (hasCompactSupport_truncated hmass hU.continuous hcoer hg2 hR)
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact (langevinGenerator_truncated hm (hU.differentiable two_ne_zero) γ_m γ_c kB T_mol T_cav
      hg hR z).symm
  have hlim : Filter.Tendsto (fun N => ∫ z, F N z ∂ρ) Filter.atTop (nhds (∫ z, A z ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |A z| + C * |B z|) ?_
      (hAi.abs.add (hBi.abs.const_mul C)) ?_ ?_
    · intro N
      refine (((hg'c.comp (hKc.continuous.div_const _)).aestronglyMeasurable).mul
        hAi.aestronglyMeasurable).add ?_
      exact (((hg''c.comp (hKc.continuous.div_const _)).div_const _).aestronglyMeasurable).mul
        hBi.aestronglyMeasurable
    · intro N
      refine Filter.Eventually.of_forall fun z => ?_
      have hR : (1 : ℝ) ≤ (N : ℝ) + 1 := by simp
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hg1 _)
      · rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (div_le_self (abs_nonneg _) hR).trans (hC _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hinv : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hq : Filter.Tendsto (fun N : ℕ => K z / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul (K z)
      have h1 := (hg'c.tendsto 0).comp hq
      have h2 := ((hg''c.tendsto 0).comp hq).mul hinv
      have h3 := (h1.mul_const (A z)).add (h2.mul_const (B z))
      simpa [F, hg0, div_eq_mul_inv, Function.comp_def] using h3
  simp only [hF0] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- **Proposition 3.4(ii), steady-state energy balance and heating bounds.** `n` molecular coordinates
with friction `γ_m` at temperature `T_mol` and `M` cavity modes with friction `γ_c` at `T_cav` move in
a `C²` potential `U` with bounded sublevel sets. Let `ρ` be a stationary
probability law, meaning `∫ L f dρ = 0` for every compactly supported `C²` test function `f`, with
finite kinetic second moments. With the kinetic temperatures `k_B T_i = ⟨p_i²/m_i⟩` and
`k_B T_{c,k} = ⟨p_{c,k}²⟩`, the exact energy balance holds, and the average heating of the `n` coordinates is at most
`(M γ_c)/(n γ_m) T_cav`, and at most `(M γ_c)/(n γ_m) (T_cav - T_mol)` when all `T_{c,k} ≥ T_mol`. -/
theorem steady_state_balance {n M : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (U : (Fin n ⊕ Fin M → ℝ) → ℝ) (hU : ContDiff ℝ 2 U)
    (hcoer : ∀ R : ℝ, Bornology.IsBounded {x | U x ≤ R})
    (γ_m γ_c kB T_mol T_cav : ℝ) (hγm : 0 < γ_m) (hγc : 0 ≤ γ_c) (hkB : 0 < kB)
    (hTm : 0 ≤ T_mol) (hTc : 0 ≤ T_cav)
    (ρ : Measure ((Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ))) [IsProbabilityMeasure ρ]
    (hstat : ∀ f : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) → ℝ, ContDiff ℝ 2 f →
      HasCompactSupport f → ∫ z, langevinGenerator m U γ_m γ_c kB T_mol T_cav f z ∂ρ = 0)
    (hmom : ∀ a, Integrable (fun z => z.2 a ^ 2) ρ) :
    let T : Fin n → ℝ := fun i => (∫ z, z.2 (Sum.inl i) ^ 2 / m i ∂ρ) / kB
    let Tc : Fin M → ℝ := fun k => (∫ z, z.2 (Sum.inr k) ^ 2 ∂ρ) / kB
    ∑ i, γ_m * kB * (T i - T_mol) = ∑ k, γ_c * kB * (T_cav - Tc k) ∧
      (1 / (n : ℝ)) * ∑ i, (T i - T_mol) ≤ M * γ_c / (n * γ_m) * T_cav ∧
      ((∀ k, T_mol ≤ Tc k) →
        (1 / (n : ℝ)) * ∑ i, (T i - T_mol) ≤ M * γ_c / (n * γ_m) * (T_cav - T_mol)) := by
  intro T Tc
  have hbal : ∑ i, γ_m * kB * (T i - T_mol) = ∑ k, γ_c * kB * (T_cav - Tc k) := by
    have h := stationary_power hm hU hcoer γ_m γ_c kB T_mol T_cav ρ hstat hmom
    have hi1 : ∀ i, Integrable (fun z : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) =>
        γ_m * (kB * T_mol - z.2 (Sum.inl i) ^ 2 / m i)) ρ := fun i =>
      ((integrable_const _).sub ((hmom _).div_const _)).const_mul _
    have hi2 : ∀ k, Integrable (fun z : (Fin n ⊕ Fin M → ℝ) × (Fin n ⊕ Fin M → ℝ) =>
        γ_c * (kB * T_cav - z.2 (Sum.inr k) ^ 2)) ρ := fun k =>
      ((integrable_const _).sub (hmom _)).const_mul _
    rw [integral_add (integrable_finsetSum _ fun i _ => hi1 i)
      (integrable_finsetSum _ fun k _ => hi2 k), integral_finsetSum _ fun i _ => hi1 i,
      integral_finsetSum _ fun k _ => hi2 k] at h
    have e1 : ∀ i, ∫ z, γ_m * (kB * T_mol - z.2 (Sum.inl i) ^ 2 / m i) ∂ρ =
        -(γ_m * kB * (T i - T_mol)) := fun i => by
      rw [integral_const_mul, integral_sub (integrable_const _) ((hmom _).div_const _)]
      simp only [integral_const, probReal_univ, one_smul, T]
      field_simp
      ring
    have e2 : ∀ k, ∫ z, γ_c * (kB * T_cav - z.2 (Sum.inr k) ^ 2) ∂ρ =
        γ_c * kB * (T_cav - Tc k) := fun k => by
      rw [integral_const_mul, integral_sub (integrable_const _) (hmom _)]
      simp only [integral_const, probReal_univ, one_smul, Tc]
      field_simp
    simp only [e1, e2, Finset.sum_neg_distrib] at h
    linarith
  -- A common lower bound `t` on the cavity temperatures bounds the heating by `T_cav - t`.
  have hbound : ∀ t : ℝ, (∀ k, t ≤ Tc k) →
      (1 / (n : ℝ)) * ∑ i, (T i - T_mol) ≤ M * γ_c / (n * γ_m) * (T_cav - t) := by
    intro t ht
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsum : ∑ k, γ_c * kB * (T_cav - Tc k) ≤ M * (γ_c * kB * (T_cav - t)) := by
      refine (Finset.sum_le_sum (g := fun _ => γ_c * kB * (T_cav - t)) fun k _ => ?_).trans_eq
        (by simp)
      exact mul_le_mul_of_nonneg_left (by linarith [ht k]) (mul_nonneg hγc hkB.le)
    rw [← hbal, ← Finset.mul_sum] at hsum
    have hS : γ_m * ∑ i, (T i - T_mol) ≤ M * γ_c * (T_cav - t) := by
      refine le_of_mul_le_mul_left ?_ hkB
      linarith
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff₀ hn' (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hS hn'.le]
  refine ⟨hbal, ?_, hbound T_mol⟩
  have h0 : ∀ k, 0 ≤ Tc k := fun k =>
    div_nonneg (integral_nonneg fun z => sq_nonneg _) hkB.le
  simpa using hbound 0 h0

end OpticalCavityChemistryParadox
