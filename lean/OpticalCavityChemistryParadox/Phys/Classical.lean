-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.System
import OpticalCavityChemistryParadox.Phys.Classical.Cavity
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory ClassicalGibbs

/-- The free cavity partition function, baths included, is positive and finite. -/
theorem classical_cavity_partition (S : PFSystem) (hω : ∀ k, 0 < S.ω k)
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical) (β : ℝ) (hβ : 0 < β) :
    gibbsMeasure β (S.classicalHcav bath 0) Set.univ ≠ 0 ∧
      gibbsMeasure β (S.classicalHcav bath 0) Set.univ ≠ ∞ := by
  constructor
  · have hH : Measurable fun c : S.CavityPhase bath => S.classicalHcav bath 0 c :=
      measurable_classicalHcav S bath (fun _ => 0) (fun _ => measurable_const) (fun c => c)
        measurable_id
    have hρ : Measurable fun c : S.CavityPhase bath =>
        ENNReal.ofReal (Real.exp (-β * S.classicalHcav bath 0 c)) := by fun_prop
    rw [gibbsMeasure, Ne, withDensity_apply_eq_zero hρ]
    have huniv : {c : S.CavityPhase bath |
        ENNReal.ofReal (Real.exp (-β * S.classicalHcav bath 0 c)) ≠ 0} ∩ Set.univ = Set.univ := by
      ext c
      simp [Real.exp_pos]
    have hbathpos : (volume : Measure (PFSystem.BathConf bath)).IsOpenPosMeasure :=
      Measure.pi.isOpenPosMeasure fun k => (volume : Measure (Fin (bath k).B → ℝ))
    have hbathpos2 : (volume :
        Measure (PFSystem.BathConf bath × PFSystem.BathConf bath)).IsOpenPosMeasure :=
      Measure.prod.instIsOpenPosMeasure
    have hcavpos : (volume : Measure ((Fin S.M → ℝ) × (Fin S.M → ℝ))).IsOpenPosMeasure :=
      Measure.prod.instIsOpenPosMeasure
    have hpos : (volume : Measure (S.CavityPhase bath)).IsOpenPosMeasure :=
      Measure.prod.instIsOpenPosMeasure
    rw [huniv]
    exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty
  · rw [gibbs_cavity_univ]
    exact ENNReal.mul_ne_top (gaussQ_one_ne_top S hω β hβ)
      (ENNReal.mul_ne_top (gaussP_ne_top S β hβ) (bathW_ne_top β hβ bath hbath))

/-- **Theorem 3.1(a), Eq. (4), measure form.** The matter marginal of the classical Gibbs measure of
the full Hamiltonian (1) is the bare matter Gibbs measure times the free cavity partition function,
for arbitrary molecular Hamiltonians, interactions, dipoles and couplings. -/
theorem classical_marginal (S : PFSystem) (hω : ∀ k, 0 < S.ω k)
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (hH : Measurable (S.classicalHmat Hmol)) (hdip : ∀ k, Measurable (S.dip k))
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical) (β : ℝ) (hβ : 0 < β) :
    (gibbsMeasure β (S.classicalHPF Hmol bath)).map Prod.fst =
      gibbsMeasure β (S.classicalHcav bath 0) Set.univ • gibbsMeasure β (S.classicalHmat Hmol) := by
  ext A hA
  have h := gibbs_lintegral S Hmol hH hdip bath β (A.indicator 1) (measurable_one.indicator hA)
    (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [lintegral_indicator_one hA] at h
  rw [Measure.map_apply measurable_fst hA, Measure.smul_apply, smul_eq_mul, gibbs_cavity_univ,
    mul_comm _ (gibbsMeasure β (S.classicalHmat Hmol) A), ← h,
    ← lintegral_indicator_one (measurable_fst hA)]
  rfl

/-- **Theorem 3.1(a), Eq. (4).** Let the bare matter partition function be finite and positive. Then
the normalized matter marginal is unchanged, and `F_PF = F_mat + F_{cav,free}`: the cavity shift of
the free energy vanishes after subtracting the free cavity contribution. The free-energy difference
between any two measurable events of positive bare weight is unchanged, and so is every barrier
between such events. -/
theorem classical_invariance (S : PFSystem) (hω : ∀ k, 0 < S.ω k)
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (hH : Measurable (S.classicalHmat Hmol)) (hdip : ∀ k, Measurable (S.dip k))
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical) (β : ℝ) (hβ : 0 < β)
    (hZ0 : gibbsMeasure β (S.classicalHmat Hmol) Set.univ ≠ 0)
    (hZ : gibbsMeasure β (S.classicalHmat Hmol) Set.univ ≠ ∞) :
    let ZPF := gibbsMeasure β (S.classicalHPF Hmol bath) Set.univ
    let Zmat := gibbsMeasure β (S.classicalHmat Hmol) Set.univ
    let Zcav := gibbsMeasure β (S.classicalHcav bath 0) Set.univ
    (ZPF⁻¹ • gibbsMeasure β (S.classicalHPF Hmol bath)).map Prod.fst =
        Zmat⁻¹ • gibbsMeasure β (S.classicalHmat Hmol) ∧
      freeEnergy β ZPF - (freeEnergy β Zmat + freeEnergy β Zcav) = 0 ∧
      ∀ A B : Set S.MatterPhase, MeasurableSet A → MeasurableSet B →
        gibbsMeasure β (S.classicalHmat Hmol) A ≠ 0 → gibbsMeasure β (S.classicalHmat Hmol) B ≠ 0 →
        (freeEnergy β (gibbsMeasure β (S.classicalHPF Hmol bath) (Prod.fst ⁻¹' B)) -
            freeEnergy β (gibbsMeasure β (S.classicalHPF Hmol bath) (Prod.fst ⁻¹' A))) -
          (freeEnergy β (gibbsMeasure β (S.classicalHmat Hmol) B) -
            freeEnergy β (gibbsMeasure β (S.classicalHmat Hmol) A)) = 0 := by
  intro ZPF Zmat Zcav
  obtain ⟨hC0, hC⟩ := classical_cavity_partition S hω bath hbath β hβ
  have hmarg := classical_marginal S hω Hmol hH hdip bath hbath β hβ
  have hset : ∀ A : Set S.MatterPhase, MeasurableSet A →
      gibbsMeasure β (S.classicalHPF Hmol bath) (Prod.fst ⁻¹' A) =
        Zcav * gibbsMeasure β (S.classicalHmat Hmol) A := by
    intro A hA
    rw [← Measure.map_apply measurable_fst hA, hmarg, Measure.smul_apply, smul_eq_mul]
  have hZPF : ZPF = Zcav * Zmat := by
    simpa only [Set.preimage_univ] using hset Set.univ MeasurableSet.univ
  have hfree : ∀ W : ℝ≥0∞, W ≠ 0 → W ≠ ∞ →
      freeEnergy β (Zcav * W) = freeEnergy β Zcav + freeEnergy β W := by
    intro W hW0 hW
    rw [freeEnergy, freeEnergy, freeEnergy, ENNReal.toReal_mul,
      Real.log_mul (ENNReal.toReal_ne_zero.2 ⟨hC0, hC⟩) (ENNReal.toReal_ne_zero.2 ⟨hW0, hW⟩)]
    ring
  have hfin : ∀ A : Set S.MatterPhase, gibbsMeasure β (S.classicalHmat Hmol) A ≠ ∞ := fun A =>
    ne_top_of_le_ne_top hZ (measure_mono (Set.subset_univ A))
  refine ⟨?_, ?_, ?_⟩
  · have hc : ZPF⁻¹ * Zcav = Zmat⁻¹ := by
      rw [hZPF, ENNReal.mul_inv (Or.inl hC0) (Or.inl hC), mul_right_comm,
        ENNReal.inv_mul_cancel hC0 hC, one_mul]
    rw [Measure.map_smul _ measurable_fst.aemeasurable, hmarg, smul_smul, hc]
  · rw [hZPF, hfree Zmat hZ0 hZ]
    ring
  · intro A B hA hB hA0 hB0
    rw [hset A hA, hset B hB, hfree _ hA0 (hfin A), hfree _ hB0 (hfin B)]
    ring

/-- Classical equipartition of the shifted displacement `q̃_k = q_k + (λ_k/ω_k) M_k(x)` in the full
Pauli--Fierz equilibrium: `⟨q̃_k²⟩ = 1/(β ω_k²)`, for every matter system with a finite and positive
bare partition function (Proposition 3.4(ii)). -/
theorem classical_equipartition (S : PFSystem) (hω : ∀ k, 0 < S.ω k)
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (hH : Measurable (S.classicalHmat Hmol)) (hdip : ∀ k, Measurable (S.dip k))
    (bath : Fin S.M → CavityBathMode) (hbath : ∀ k, (bath k).IsPhysical) (β : ℝ) (hβ : 0 < β)
    (hZ0 : gibbsMeasure β (S.classicalHmat Hmol) Set.univ ≠ 0)
    (hZ : gibbsMeasure β (S.classicalHmat Hmol) Set.univ ≠ ∞) (k : Fin S.M) :
    let G := gibbsMeasure β (S.classicalHPF Hmol bath)
    Integrable (fun z => (z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1) ^ 2) ((G Set.univ)⁻¹ • G) ∧
      ∫ z, (z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1) ^ 2 ∂((G Set.univ)⁻¹ • G) =
        1 / (β * S.ω k ^ 2) := by
  intro G
  obtain ⟨hC0, hC⟩ := classical_cavity_partition S hω bath hbath β hβ
  have hk := hω k
  have hG : G Set.univ = gibbsMeasure β (S.classicalHmat Hmol) Set.univ *
      gibbsMeasure β (S.classicalHcav bath 0) Set.univ := by
    have h := congrArg (fun μ => μ Set.univ)
      (classical_marginal S hω Hmol hH hdip bath hbath β hβ)
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      Measure.smul_apply, smul_eq_mul] at h
    rw [mul_comm, ← h]
  have hG0 : G Set.univ ≠ 0 := by
    rw [hG]
    exact mul_ne_zero hZ0 hC0
  have hGtop : G Set.univ ≠ ∞ := by
    rw [hG]
    exact ENNReal.mul_ne_top hZ hC
  have hdip' : Measurable fun z : S.MatterPhase × S.CavityPhase bath => S.dip k z.1.1 :=
    (hdip k).comp (measurable_fst.comp measurable_fst)
  have hmeas : Measurable fun z : S.MatterPhase × S.CavityPhase bath =>
      (z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1) ^ 2 := by fun_prop
  have hlin : ∫⁻ z, ENNReal.ofReal ((z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1) ^ 2)
      ∂((G Set.univ)⁻¹ • G) = ENNReal.ofReal (1 / (β * S.ω k ^ 2)) := by
    have h := gibbs_lintegral S Hmol hH hdip bath β (fun _ => 1) measurable_const
      (fun q => ENNReal.ofReal (q k ^ 2)) (by fun_prop)
    simp only [one_mul, lintegral_one] at h
    rw [gaussQ_sq S hω β hβ k, mul_assoc, ← gibbs_cavity_univ, mul_left_comm, ← hG] at h
    rw [lintegral_smul_measure, smul_eq_mul, h, mul_left_comm, ENNReal.inv_mul_cancel hG0 hGtop,
      mul_one]
  have hnn : 0 ≤ᵐ[(G Set.univ)⁻¹ • G] fun z : S.MatterPhase × S.CavityPhase bath =>
      (z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1) ^ 2 :=
    Filter.Eventually.of_forall fun z => sq_nonneg _
  constructor
  · refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hlin]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, hlin,
      ENNReal.toReal_ofReal (by positivity)]

end OpticalCavityChemistryParadox
