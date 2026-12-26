-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Loops
import OpticalCavityChemistryParadox.Phys.LoopEquilibrium.Averages
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- Parseval on the imaginary-time circle for a continuous dipole path. -/
theorem loop_parseval (f : AddCircle (β * hbar) → ℝ) (hf : Continuous f) :
    HasSum (fun n : ℤ => ‖matsubaraCoeff f n‖ ^ 2) (∫ t, f t ^ 2 ∂AddCircle.haarAddCircle) :=
  LoopAux.parseval f hf

/-- **Theorem 3.1(b), Eqs. (5)--(6), continuous imaginary time.** For every matter loop, averaging
the light--matter weight over the free cavity loops gives `exp(-ΔS_eff / ħ)`. -/
theorem loop_matsubara_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    (w : X.Ω) :
    Integrable (fun v => Real.exp (-couplingExponent X Q (w, v))) Q.law ∧
      ∫ v, Real.exp (-couplingExponent X Q (w, v)) ∂Q.law =
        Real.exp (-(loopEffectiveAction X w) / hbar) := by
  let g : Fin S.M → C(AddCircle (β * hbar), ℝ) := fun k =>
    ⟨fun t => -(β * S.ω k * S.lam k) * X.dipPath k w t,
      continuous_const.mul (LoopAux.continuous_dipPath hdip X k w)⟩
  obtain ⟨h1, h2⟩ := LoopAux.exp_linear hS hβ Q g
  set c := β / 2 * ∑ k, S.lam k ^ 2 * ∫ t, X.dipPath k w t ^ 2 ∂AddCircle.haarAddCircle with hc
  have h3 : ∀ v, Real.exp (-couplingExponent X Q (w, v)) =
      Real.exp (∑ j, ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle) * Real.exp (-c) := by
    intro v
    rw [LoopAux.couplingExponent_eq hS hdip, sub_eq_add_neg, Real.exp_add]
    rfl
  simp only [h3]
  refine ⟨h1.mul_const _, ?_⟩
  rw [integral_mul_const, h2, ← Real.exp_add, LoopAux.effectiveAction_eq hS hβ hħ hdip X w]
  rfl

/-! ### Measurability and integrability of the weights -/

private lemma action_nonneg (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (w : X.Ω) : 0 ≤ loopEffectiveAction X w := by
  unfold loopEffectiveAction
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
    (tsum_nonneg fun n => mul_nonneg (LoopAux.loopWeight_nonneg hS k n) (sq_nonneg _)))

private lemma weight_le_one (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (X : S.MatterLoops β hbar) (w : X.Ω) :
    Real.exp (-(loopEffectiveAction X w) / hbar) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
  exact div_nonneg (action_nonneg hS hβ hħ X w) hħ.le

private lemma measurable_boltzmann (hS : S.IsPhysical) (hdip : ∀ k, Continuous (S.dip k))
    (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) :
    Measurable fun z => Real.exp (-couplingExponent X Q z) :=
  Real.measurable_exp.comp (LoopAux.measurable_couplingExponent hS hdip X Q).neg

private lemma stronglyMeasurable_weight (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) :
    StronglyMeasurable fun w => Real.exp (-(loopEffectiveAction X w) / hbar) := by
  have h := (measurable_boltzmann hS hdip X Q).stronglyMeasurable.integral_prod_right'
    (ν := Q.law)
  have h2 : (fun w => Real.exp (-(loopEffectiveAction X w) / hbar)) =
      fun w => ∫ v, Real.exp (-couplingExponent X Q (w, v)) ∂Q.law := by
    ext w
    exact (loop_matsubara_identity hS hβ hħ hdip X Q w).2.symm
  rw [h2]
  exact h

private lemma integrable_weight (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) :
    Integrable (fun w => Real.exp (-(loopEffectiveAction X w) / hbar)) X.law := by
  refine (integrable_const (1 : ℝ)).mono'
    (stronglyMeasurable_weight hS hβ hħ hdip X Q).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact weight_le_one hS hβ hħ X w

private lemma integrable_boltzmann (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) :
    Integrable (fun z => Real.exp (-couplingExponent X Q z)) (X.law.prod Q.law) := by
  refine (integrable_prod_iff (measurable_boltzmann hS hdip X Q).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun w => (loop_matsubara_identity hS hβ hħ hdip X Q w).1, ?_⟩
  refine (integrable_weight hS hβ hħ hdip X Q).congr (ae_of_all _ fun w => ?_)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (loop_matsubara_identity hS hβ hħ hdip X Q w).2.symm

/-- **Theorem 3.1(b), Eq. (5), continuous imaginary time.** `Z_PF/(Z_mat Z_{cav,free})`, restricted to
any event of matter paths, is the bare matter average of `e^{-ΔS_eff/ħ}` over that event. -/
theorem loop_partition_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) :
    (∀ w, 0 ≤ loopEffectiveAction X w) ∧
      loopZRatio X Q = ∫ w, Real.exp (-(loopEffectiveAction X w) / hbar) ∂X.law ∧
      ∀ E, MeasurableSet E →
        loopZRatioOn X Q E = ∫ w in E, Real.exp (-(loopEffectiveAction X w) / hbar) ∂X.law := by
  have hi := integrable_boltzmann hS hβ hħ hdip X Q
  refine ⟨action_nonneg hS hβ hħ X, ?_, fun E _ => ?_⟩
  · unfold loopZRatio
    rw [integral_prod _ hi]
    simp only [(loop_matsubara_identity hS hβ hħ hdip X Q _).2]
  · have hr : (X.law.prod Q.law).restrict (E ×ˢ Set.univ) = (X.law.restrict E).prod Q.law := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hi2 : Integrable (fun z => Real.exp (-couplingExponent X Q z))
        ((X.law.restrict E).prod Q.law) := by
      rw [← hr]
      exact hi.restrict
    unfold loopZRatioOn
    rw [hr, integral_prod _ hi2]
    simp only [(loop_matsubara_identity hS hβ hħ hdip X Q _).2]

/-- The fluctuation hypothesis from equal-time fluctuations with a finite second moment, continuous
imaginary time. -/
theorem loop_parseval_bound (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (k : Fin S.M)
    (t : AddCircle (β * hbar)) (hint : Integrable (fun w => X.dipPath k w t ^ 2) X.law) :
    (∀ n, Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law) ∧
      Summable (fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
        ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law) ∧
      ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤
        (∫ w, X.dipPath k w t ^ 2 ∂X.law) -
          ∫ w, (∫ t', X.dipPath k w t' ∂AddCircle.haarAddCircle) ^ 2 ∂X.law := by
  obtain ⟨hprod, hconst⟩ := LoopAux.integrable_prod_of_time hS hdip X k
    (φ := fun x => x ^ 2) (continuous_pow 2) t hint
  have hpar : ∀ w, HasSum (fun n : ℤ => ‖X.dipMode k n w‖ ^ 2)
      (∫ t', X.dipPath k w t' ^ 2 ∂AddCircle.haarAddCircle) := fun w =>
    loop_parseval (X.dipPath k w) (LoopAux.continuous_dipPath hdip X k w)
  have hP : Integrable (fun w => ∫ t', X.dipPath k w t' ^ 2 ∂AddCircle.haarAddCircle) X.law :=
    hprod.integral_prod_left
  have hPval : ∫ w, ∫ t', X.dipPath k w t' ^ 2 ∂AddCircle.haarAddCircle ∂X.law =
      ∫ w, X.dipPath k w t ^ 2 ∂X.law := by
    rw [integral_integral_swap (f := fun w t' => X.dipPath k w t' ^ 2) hprod]
    simp only [hconst]
    simp
  have hmode : ∀ n, Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law := by
    intro n
    refine hP.mono' ((LoopAux.stronglyMeasurable_dipMode hS hdip X k n).norm.pow 2
      ).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_hasSum (hpar w) n fun m _ => sq_nonneg _
  have hzero : ∀ w, ‖X.dipMode k 0 w‖ ^ 2 =
      (∫ t', X.dipPath k w t' ∂AddCircle.haarAddCircle) ^ 2 := by
    intro w
    unfold MatterLoops.dipMode
    rw [LoopAux.matsubaraCoeff_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hC : Integrable (fun w => (∫ t', X.dipPath k w t' ∂AddCircle.haarAddCircle) ^ 2) X.law := by
    simpa only [hzero] using hmode 0
  have hfin : ∀ s : Finset {n : ℤ // n ≠ 0}, ∑ n ∈ s, S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤ (∫ w, X.dipPath k w t ^ 2 ∂X.law) -
        ∫ w, (∫ t', X.dipPath k w t' ∂AddCircle.haarAddCircle) ^ 2 ∂X.law := by
    intro s
    have h1 : ∑ n ∈ s, S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤
        ∑ n ∈ s, ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law := by
      refine Finset.sum_le_sum fun n _ => ?_
      exact mul_le_of_le_one_left (integral_nonneg fun w => sq_nonneg _)
        (LoopAux.loopWeight_le_one hS hβ k n)
    refine h1.trans ?_
    have hsi : ∀ n ∈ s, Integrable (fun w => ‖X.dipMode k (n : ℤ) w‖ ^ 2) X.law :=
      fun n _ => hmode n
    rw [← integral_finsetSum s hsi, ← hPval, ← integral_sub hP hC]
    refine integral_mono (integrable_finsetSum s hsi) (hP.sub hC) fun w => ?_
    show ∑ n ∈ s, ‖X.dipMode k n w‖ ^ 2 ≤ _ - _
    have h2 := sum_le_hasSum (insert 0 (s.map (Function.Embedding.subtype _)))
      (fun n _ => sq_nonneg _) (hpar w)
    rw [Finset.sum_insert (by simp), Finset.sum_map, hzero] at h2
    simp only [Function.Embedding.coe_subtype] at h2
    linarith
  have hnn : ∀ n : {n : ℤ // n ≠ 0},
      0 ≤ S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law := fun n =>
    mul_nonneg (LoopAux.loopWeight_nonneg hS k n) (integral_nonneg fun w => sq_nonneg _)
  have hsum := summable_of_sum_le hnn hfin
  exact ⟨hmode, hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Mean effective action under the fluctuation hypothesis. -/
private lemma integral_action (hS : S.IsPhysical) (hħ : 0 < hbar) (X : S.MatterLoops β hbar)
    (hint : ∀ k (n : ℤ), n ≠ 0 → Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law)
    (hsum : ∀ k, Summable (fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law)) :
    Integrable (fun w => loopEffectiveAction X w / hbar) X.law ∧
      ∫ w, loopEffectiveAction X w / hbar ∂X.law =
        β / 2 * ∑ k, S.lam k ^ 2 * ∑' n : {n : ℤ // n ≠ 0},
          S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law := by
  have hterm := fun k => LoopAux.integrable_tsum_of_nonneg (μ := X.law)
    (F := fun (n : {n : ℤ // n ≠ 0}) w => S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2)
    (fun n w => mul_nonneg (LoopAux.loopWeight_nonneg hS k n) (sq_nonneg _))
    (fun n => (hint k n n.2).const_mul _)
    (by simpa only [integral_const_mul] using hsum k)
  have hform : ∀ w, loopEffectiveAction X w / hbar = β / 2 * ∑ k, S.lam k ^ 2 *
      ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2 := by
    intro w
    unfold loopEffectiveAction
    field_simp
  simp only [hform]
  refine ⟨(integrable_finsetSum _ fun k _ => (hterm k).1.const_mul _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun k _ => (hterm k).1.const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, (hterm k).2]
  simp only [integral_const_mul]

/-- **Theorem 3.1(b), Eq. (7), continuous imaginary time.** Let `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`, and let the weighted Matsubara sum of the bare dipole fluctuations be at most
`C_mat N` for every mode. Then the free-energy shift obeys
`0 ≤ ΔF_PF ≤ ½ C_mat ∑_k α_k ≤ ½ C_mat α_max M`. The middle steps are part of the statement. -/
theorem loop_free_energy_bound (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : ℤ), n ≠ 0 → Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law)
    (hsum : ∀ k, Summable (fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law))
    (hfluct : ∀ k, ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤ C_mat * S.N) :
    0 < loopZRatio X Q ∧ 0 ≤ loopΔF X Q ∧
      loopΔF X Q ≤ 1 / 2 * ∑ k, S.lam k ^ 2 * ∑' n : {n : ℤ // n ≠ 0},
        S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ∧
      1 / 2 * ∑ k, S.lam k ^ 2 * ∑' n : {n : ℤ // n ≠ 0},
        S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤ C_mat / 2 * ∑ k, α k ∧
      C_mat / 2 * ∑ k, α k ≤ C_mat * α_max / 2 * S.M := by
  obtain ⟨hA, hAval⟩ := integral_action hS hħ X hint hsum
  have hw := integrable_weight hS hβ hħ hdip X Q
  have hZ := (loop_partition_identity hS hβ hħ hdip X Q).2.1
  have hN : (0 : ℝ) < S.N := Nat.cast_pos.mpr hscal.N_pos
  set T := ∑ k, S.lam k ^ 2 * ∑' n : {n : ℤ // n ≠ 0},
    S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law with hT
  have hjensen : Real.exp (-(β / 2 * T)) ≤ loopZRatio X Q := by
    rw [hZ, ← hAval]
    simp only [neg_div] at hw ⊢
    exact LoopAux.exp_neg_integral_le hA hw
  have hZpos : 0 < loopZRatio X Q := (Real.exp_pos _).trans_le hjensen
  have hZle : loopZRatio X Q ≤ 1 := by
    rw [hZ]
    refine (integral_mono hw (integrable_const (1 : ℝ)) fun w =>
      weight_le_one hS hβ hħ X w).trans (le_of_eq ?_)
    simp
  have hlog : -(β / 2 * T) ≤ Real.log (loopZRatio X Q) :=
    (Real.le_log_iff_exp_le hZpos).mpr hjensen
  refine ⟨hZpos, ?_, ?_, ?_, ?_⟩
  · unfold loopΔF
    have h1 := Real.log_nonpos hZpos.le hZle
    have h2 : 0 < 1 / β := by positivity
    nlinarith
  · unfold loopΔF
    have h2 : (0 : ℝ) ≤ 1 / β := by positivity
    have h3 := mul_le_mul_of_nonneg_left hlog h2
    have h4 : 1 / β * -(β / 2 * T) = -(1 / 2 * T) := by
      field_simp
    rw [h4] at h3
    linarith
  · have h5 : T ≤ ∑ k, C_mat * α k := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine (mul_le_mul_of_nonneg_left (hfluct k) (sq_nonneg _)).trans (le_of_eq ?_)
      rw [hscal.lam_sq k]
      field_simp
    rw [← Finset.mul_sum] at h5
    linarith
  · rcases Nat.eq_zero_or_pos S.M with h0 | hpos
    · have h6 : ∑ k, α k = 0 :=
        Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
      rw [h6, h0]
      simp
    · have h7 : 0 ≤ C_mat * S.N := by
        refine le_trans ?_ (hfluct ⟨0, hpos⟩)
        exact tsum_nonneg fun n => mul_nonneg (LoopAux.loopWeight_nonneg hS ⟨0, hpos⟩ n)
          (integral_nonneg fun w => sq_nonneg _)
      have h8 : 0 ≤ C_mat := nonneg_of_mul_nonneg_left h7 hN
      have h9 : ∑ k, α k ≤ S.M * α_max := by
        refine (Finset.sum_le_sum fun k _ => hscal.α_le k).trans (le_of_eq ?_)
        simp
      have h10 := mul_le_mul_of_nonneg_left h9 h8
      linarith

/-- **Theorem 3.1(b), continuous imaginary time.** For integrable dipoles, the shifted displacement
has mean zero in the full equilibrium. It is stated for every smeared displacement
`∫ q̃_k(τ) f(τ) dτ` with continuous `f`. That the mean is then zero at almost every imaginary time
is a remark and not part of the statement. -/
theorem loop_shifted_displacement_mean (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    (k : Fin S.M) (hint : ∀ t, Integrable (fun w => X.dipPath k w t) X.law)
    (f : C(AddCircle (β * hbar), ℝ)) :
    Integrable (fun z => (∫ t, (Q.path k z.2 t + S.lam k / S.ω k * X.dipPath k z.1 t) * f t
        ∂AddCircle.haarAddCircle) * Real.exp (-couplingExponent X Q z)) (X.law.prod Q.law) ∧
      ∫ z, (∫ t, (Q.path k z.2 t + S.lam k / S.ω k * X.dipPath k z.1 t) * f t
        ∂AddCircle.haarAddCircle) * Real.exp (-couplingExponent X Q z) ∂(X.law.prod Q.law) = 0 := by
  -- the smeared displacement and the weight are jointly measurable
  have hq : Measurable fun y : (X.Ω × Q.Ω) × AddCircle (β * hbar) => Q.path k y.1.2 y.2 :=
    (Q.measurable_path k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hd : Measurable fun y : (X.Ω × Q.Ω) × AddCircle (β * hbar) => X.dipPath k y.1.1 y.2 :=
    (LoopAux.measurable_dipPath hS hdip X k).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hf2 : Measurable fun y : (X.Ω × Q.Ω) × AddCircle (β * hbar) => f y.2 :=
    f.continuous.measurable.comp measurable_snd
  have hFm : Measurable fun z : X.Ω × Q.Ω =>
      ∫ t, (Q.path k z.2 t + S.lam k / S.ω k * X.dipPath k z.1 t) * f t
        ∂AddCircle.haarAddCircle := by
    have h : Measurable fun y : (X.Ω × Q.Ω) × AddCircle (β * hbar) =>
        (Q.path k y.1.2 y.2 + S.lam k / S.ω k * X.dipPath k y.1.1 y.2) * f y.2 :=
      (hq.add (hd.const_mul _)).mul hf2
    exact (h.stronglyMeasurable.integral_prod_right' (ν := AddCircle.haarAddCircle)).measurable
  have hcm := LoopAux.measurable_couplingExponent hS hdip X Q
  have hGm := hFm.mul (measurable_boltzmann hS hdip X Q)
  -- average over the cavity loops at a fixed matter loop
  set V := ∑' n, LoopAux.cavVar S β hbar k n * ‖matsubaraCoeff f n‖ ^ 2 with hV
  have hfib := fun w => LoopAux.first_moment (μ := Q.law)
    (F := fun v => ∫ t, (Q.path k v t + S.lam k / S.ω k * X.dipPath k w t) * f t
      ∂AddCircle.haarAddCircle)
    (W := fun v => -couplingExponent X Q (w, v))
    (hFm.comp measurable_prodMk_left).aestronglyMeasurable
    (hcm.neg.comp measurable_prodMk_left).aestronglyMeasurable
    (LoopAux.meanDisp X k f w) V (-(loopEffectiveAction X w) / hbar)
    (LoopAux.exp_shifted hS hβ hħ hdip X Q k f w)
  -- the matter side
  set H := LoopAux.screened S β hbar k f with hH
  have hHc : Continuous H := LoopAux.continuous_screened hS hβ hħ k f.continuous
  obtain ⟨CH, hCH⟩ := isCompact_univ.exists_bound_of_continuousOn hHc.continuousOn
  have hDprod : Integrable (fun z : X.Ω × AddCircle (β * hbar) => X.dipPath k z.1 z.2)
      (X.law.prod AddCircle.haarAddCircle) :=
    (LoopAux.integrable_prod_of_time hS hdip X k (φ := fun x => x) continuous_id 0 (hint 0)).1
  have hDH : Integrable (fun z : X.Ω × AddCircle (β * hbar) => X.dipPath k z.1 z.2 * H z.2)
      (X.law.prod AddCircle.haarAddCircle) :=
    hDprod.mul_bdd (c := CH) (hHc.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => hCH z.2 (Set.mem_univ _))
  have hL : Integrable (LoopAux.meanDisp X k f) X.law := hDH.integral_prod_left.const_mul _
  have hEm := stronglyMeasurable_weight hS hβ hħ hdip X Q
  have hEb : ∀ w, ‖Real.exp (-(loopEffectiveAction X w) / hbar)‖ ≤ 1 := fun w => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact weight_le_one hS hβ hħ X w
  have hGi : Integrable (fun z => (∫ t, (Q.path k z.2 t + S.lam k / S.ω k * X.dipPath k z.1 t) *
      f t ∂AddCircle.haarAddCircle) * Real.exp (-couplingExponent X Q z)) (X.law.prod Q.law) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun w => (hfib w).1, ?_⟩
    refine (hL.abs.add (integrable_const (2 * Real.exp (V / 2)))).mono'
      hGm.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
    refine (hfib w).2.2.trans ?_
    exact mul_le_of_le_one_right (by positivity) (weight_le_one hS hβ hħ X w)
  refine ⟨hGi, ?_⟩
  rw [integral_prod _ hGi]
  have h1 : ∀ w, ∫ v, (∫ t, (Q.path k v t + S.lam k / S.ω k * X.dipPath k w t) * f t
      ∂AddCircle.haarAddCircle) * Real.exp (-couplingExponent X Q (w, v)) ∂Q.law =
      S.lam k / S.ω k * ∫ t, X.dipPath k w t * H t *
        Real.exp (-(loopEffectiveAction X w) / hbar) ∂AddCircle.haarAddCircle := by
    intro w
    rw [(hfib w).2.1, integral_mul_const, ← mul_assoc]
    rfl
  simp only [h1]
  rw [integral_const_mul]
  have hDHE : Integrable (fun z : X.Ω × AddCircle (β * hbar) => X.dipPath k z.1 z.2 * H z.2 *
      Real.exp (-(loopEffectiveAction X z.1) / hbar)) (X.law.prod AddCircle.haarAddCircle) :=
    hDH.mul_bdd (c := 1) (hEm.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hEb z.1)
  rw [integral_integral_swap (f := fun w t => X.dipPath k w t * H t *
    Real.exp (-(loopEffectiveAction X w) / hbar)) hDHE]
  -- the weighted mean dipole does not depend on imaginary time
  have h2 : ∀ t, ∫ w, X.dipPath k w t * H t * Real.exp (-(loopEffectiveAction X w) / hbar)
      ∂X.law = (∫ w, X.dipPath k w 0 * Real.exp (-(loopEffectiveAction X w) / hbar) ∂X.law) *
        H t := by
    intro t
    have hm0 : AEStronglyMeasurable
        (fun w => X.dipPath k w 0 * Real.exp (-(loopEffectiveAction X w) / hbar)) X.law :=
      (hint 0).aestronglyMeasurable.mul hEm.aestronglyMeasurable
    rw [← LoopAux.integral_rot X t hm0, ← integral_mul_const]
    congr 1
    ext w
    rw [LoopAux.effectiveAction_rot, LoopAux.dipPath_rot, zero_add]
    ring
  simp only [h2]
  rw [integral_const_mul, hH, LoopAux.integral_screened hS hβ hħ k f.continuous, mul_zero,
    mul_zero]

/-- **Theorem 3.1(b), conditioned bound and first inequality of Eq. (8), continuous imaginary
time.** In the last inequality the bound `½ C_mat ∑_k α_k` of Eq. (7) stands in place of `ΔF_PF`.
The hypotheses are those of `loop_free_energy_bound`: `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`,
and the bound `C_mat N` on the weighted bare dipole fluctuations of every mode. For an event `E` of
matter paths with positive probability, `-β⁻¹ ln P_mat(E) = F_mat(E) - F_mat`, and
`-β⁻¹ ln (loopZRatioOn E / loopZRatio) = F_PF(E) - F_PF`. -/
theorem loop_condensation_inequality (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar)
    {α : Fin S.M → ℝ} {α_max : ℝ} (hscal : S.HasScaling α α_max) {C_mat : ℝ}
    (hint : ∀ k (n : ℤ), n ≠ 0 → Integrable (fun w => ‖X.dipMode k n w‖ ^ 2) X.law)
    (hsum : ∀ k, Summable (fun n : {n : ℤ // n ≠ 0} => S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law))
    (hfluct : ∀ k, ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n *
      ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law ≤ C_mat * S.N)
    (E : Set X.Ω) (hE : MeasurableSet E) (hE0 : X.law E ≠ 0) :
    0 < loopZRatioOn X Q E ∧
      -(1 / β) * Real.log (X.law.real E) ≤ -(1 / β) * Real.log (loopZRatioOn X Q E) ∧
      (-(1 / β) * Real.log (X.law.real E)) / S.N - C_mat * (∑ k, α k) / (2 * S.N) ≤
        (-(1 / β) * Real.log (loopZRatioOn X Q E / loopZRatio X Q)) / S.N := by
  obtain ⟨hZpos, _, hF1, hF2, _⟩ :=
    loop_free_energy_bound hS hβ hħ hdip X Q hscal hint hsum hfluct
  have hw := integrable_weight hS hβ hħ hdip X Q
  have hZE := (loop_partition_identity hS hβ hħ hdip X Q).2.2 E hE
  have hN : (0 : ℝ) < S.N := Nat.cast_pos.mpr hscal.N_pos
  have hβ' : (0 : ℝ) ≤ 1 / β := by positivity
  have hpos : 0 < loopZRatioOn X Q E := by
    rw [hZE]
    have : NeZero (X.law.restrict E) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
    exact integral_exp_pos hw.restrict
  have hle : loopZRatioOn X Q E ≤ X.law.real E := by
    rw [hZE]
    refine (integral_mono hw.restrict (integrable_const (1 : ℝ)) fun w =>
      weight_le_one hS hβ hħ X w).trans (le_of_eq ?_)
    simp
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) hβ'
  refine ⟨hpos, by linarith, ?_⟩
  unfold loopΔF at hF1
  rw [Real.log_div hpos.ne' hZpos.ne', div_sub_div _ _ hN.ne' (by positivity),
    div_le_div_iff₀ (by positivity) hN]
  have hF := hF1.trans hF2
  have h3 : -(1 / β) * Real.log (X.law.real E) - C_mat / 2 * ∑ k, α k ≤
      -(1 / β) * (Real.log (loopZRatioOn X Q E) - Real.log (loopZRatio X Q)) := by
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * S.N * S.N)
  linarith

end OpticalCavityChemistryParadox
