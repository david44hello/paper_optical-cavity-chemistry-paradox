-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.System
import OpticalCavityChemistryParadox.Phys.Classical.Gaussian
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox.ClassicalGibbs

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Integrating out the cavity and its baths -/

/-- Integral of `f` against the Gaussian weight `e^{-β ∑ ω_k² q_k² / 2}` of the shifted cavity
displacements. -/
noncomputable def gaussQ (S : PFSystem) (β : ℝ) (f : (Fin S.M → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q : Fin S.M → ℝ, f q * ENNReal.ofReal (Real.exp (-∑ k, β * (S.ω k ^ 2 / 2) * q k ^ 2))

/-- Weight of the cavity momenta. -/
noncomputable def gaussP (S : PFSystem) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Fin S.M → ℝ, ENNReal.ofReal (Real.exp (-∑ k, β / 2 * p k ^ 2))

/-- Weight of the uncoupled baths. -/
noncomputable def bathW (β : ℝ) {M : ℕ} (bath : Fin M → CavityBathMode) : ℝ≥0∞ :=
  ∫⁻ b : PFSystem.BathConf bath × PFSystem.BathConf bath,
    ENNReal.ofReal (Real.exp (-β * ∑ k, bathHamiltonian (bath k) 0 (b.1 k) (b.2 k)))

lemma measurable_bathSum {M : ℕ} (bath : Fin M → CavityBathMode) (q : Fin M → ℝ) :
    Measurable fun b : PFSystem.BathConf bath × PFSystem.BathConf bath =>
      ∑ k, bathHamiltonian (bath k) (q k) (b.1 k) (b.2 k) := by
  unfold bathHamiltonian
  fun_prop

/-- Lebesgue measure on the bath phase space is translation invariant. -/
lemma bath_lintegral_translate {M : ℕ} (bath : Fin M → CavityBathMode)
    (f : PFSystem.BathConf bath × PFSystem.BathConf bath → ℝ≥0∞)
    (s : PFSystem.BathConf bath × PFSystem.BathConf bath) :
    ∫⁻ b, f (b + s) = ∫⁻ b, f b := by
  have h1 : (volume : Measure (PFSystem.BathConf bath)).IsAddRightInvariant :=
    Measure.pi.isAddRightInvariant fun k => (volume : Measure (Fin (bath k).B → ℝ))
  have h2 : (volume :
      Measure (PFSystem.BathConf bath × PFSystem.BathConf bath)).IsAddRightInvariant :=
    Measure.prod.instIsAddRightInvariant
  exact lintegral_add_right_eq_self f s

/-- The bath integral does not depend on the cavity displacement. -/
lemma bath_lintegral (β : ℝ) {M : ℕ} (bath : Fin M → CavityBathMode) (q : Fin M → ℝ) :
    ∫⁻ b : PFSystem.BathConf bath × PFSystem.BathConf bath,
      ENNReal.ofReal (Real.exp (-β * ∑ k, bathHamiltonian (bath k) (q k) (b.1 k) (b.2 k))) =
        bathW β bath := by
  let s : PFSystem.BathConf bath × PFSystem.BathConf bath :=
    (fun k a => (bath k).c a / ((bath k).m a * (bath k).ω a ^ 2) * q k, 0)
  rw [← bath_lintegral_translate bath _ s, bathW]
  refine lintegral_congr fun b => ?_
  have hk : ∀ k, bathHamiltonian (bath k) (q k) ((b + s).1 k) ((b + s).2 k) =
      bathHamiltonian (bath k) 0 (b.1 k) (b.2 k) := by
    intro k
    simp only [bathHamiltonian, s, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply,
      add_zero, mul_zero, sub_zero, add_sub_cancel_right]
  simp only [hk]

lemma bathW_ne_top (β : ℝ) (hβ : 0 < β) {M : ℕ} (bath : Fin M → CavityBathMode)
    (hbath : ∀ k, (bath k).IsPhysical) : bathW β bath ≠ ∞ := by
  have hy := integrable_gaussian_pi_pi
    (fun (k : Fin M) (a : Fin (bath k).B) => β * ((1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2))
    (fun k a => by
      have hm := (hbath k).1 a
      have hw := (hbath k).2 a
      positivity)
  have hp := integrable_gaussian_pi_pi
    (fun (k : Fin M) (a : Fin (bath k).B) => β / (2 * (bath k).m a))
    (fun k a => by
      have hm := (hbath k).1 a
      positivity)
  have hfin := (hy.mul_prod hp).lintegral_lt_top
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) hfin)
  rw [bathW]
  refine lintegral_congr fun b => ?_
  congr 1
  rw [← Real.exp_add]
  congr 1
  rw [← neg_add, ← Finset.sum_add_distrib, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bathHamiltonian, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma gaussP_ne_top (S : PFSystem) (β : ℝ) (hβ : 0 < β) : gaussP S β ≠ ∞ :=
  (integrable_gaussian_pi (fun _ : Fin S.M => β / 2) fun _ => by positivity).lintegral_lt_top.ne

lemma gaussQ_one_ne_top (S : PFSystem) (hω : ∀ k, 0 < S.ω k) (β : ℝ) (hβ : 0 < β) :
    gaussQ S β (fun _ => 1) ≠ ∞ := by
  simp only [gaussQ, one_mul]
  exact (integrable_gaussian_pi (fun k => β * (S.ω k ^ 2 / 2)) fun k => by
    have := hω k
    positivity).lintegral_lt_top.ne

/-- The second moment of one shifted displacement is `1/(β ω_k²)` times the total weight. -/
lemma gaussQ_sq (S : PFSystem) (hω : ∀ k, 0 < S.ω k) (β : ℝ) (hβ : 0 < β) (k : Fin S.M) :
    gaussQ S β (fun q => ENNReal.ofReal (q k ^ 2)) =
      ENNReal.ofReal (1 / (β * S.ω k ^ 2)) * gaussQ S β (fun _ => 1) := by
  have hb : ∀ j, 0 < β * (S.ω j ^ 2 / 2) := fun j => by
    have := hω j
    positivity
  obtain ⟨hint, hval⟩ := second_moment_pi (fun j => β * (S.ω j ^ 2 / 2)) hb k
  have hk := hω k
  simp only [gaussQ, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussian_pi (fun j => β * (S.ω j ^ 2 / 2)) hb)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity)]
  have hcoef : (2 * (β * (S.ω k ^ 2 / 2)))⁻¹ = 1 / (β * S.ω k ^ 2) := by
    field_simp
  rw [← hcoef, ← hval, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  refine lintegral_congr fun q => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _)]

lemma measurable_classicalHcav (S : PFSystem) (bath : Fin S.M → CavityBathMode)
    {α : Type*} [MeasurableSpace α] (D : α → Fin S.M → ℝ) (hD : ∀ k, Measurable fun a => D a k)
    (c : α → S.CavityPhase bath) (hc : Measurable c) :
    Measurable fun a => S.classicalHcav bath (D a) (c a) := by
  unfold PFSystem.classicalHcav cavityModeHamiltonian bathHamiltonian
  fun_prop

/-- The Boltzmann factor of the cavity and its baths, written in the shifted displacements. -/
lemma exp_classicalHcav (S : PFSystem) (bath : Fin S.M → CavityBathMode) (β : ℝ)
    (D : Fin S.M → ℝ) (a : (Fin S.M → ℝ) × (Fin S.M → ℝ))
    (b : PFSystem.BathConf bath × PFSystem.BathConf bath) :
    Real.exp (-β * S.classicalHcav bath D (a, b)) =
      Real.exp (-∑ k, β * (S.ω k ^ 2 / 2) * (a.1 k + S.lam k / S.ω k * D k) ^ 2) *
        Real.exp (-∑ k, β / 2 * a.2 k ^ 2) *
        Real.exp (-β * ∑ k, bathHamiltonian (bath k) (a.1 k) (b.1 k) (b.2 k)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [PFSystem.classicalHcav, Finset.sum_add_distrib, mul_add]
  congr 1
  rw [← neg_add, ← Finset.sum_add_distrib, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cavityModeHamiltonian]
  ring

/-- Tonelli and the two translations of the proof of Theorem 3.1(a): the cavity and bath integral of
a function of the shifted displacements does not depend on the dipoles `D`. -/
lemma cavity_lintegral (S : PFSystem) (bath : Fin S.M → CavityBathMode) (β : ℝ)
    (D : Fin S.M → ℝ) (f : (Fin S.M → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ c : S.CavityPhase bath, f (fun k => c.1.1 k + S.lam k / S.ω k * D k) *
        ENNReal.ofReal (Real.exp (-β * S.classicalHcav bath D c)) =
      gaussQ S β f * (gaussP S β * bathW β bath) := by
  let s : (Fin S.M → ℝ) × (Fin S.M → ℝ) := (fun k => S.lam k / S.ω k * D k, 0)
  let gq : (Fin S.M → ℝ) → ℝ≥0∞ := fun q =>
    f q * ENNReal.ofReal (Real.exp (-∑ k, β * (S.ω k ^ 2 / 2) * q k ^ 2))
  let gp : (Fin S.M → ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (-∑ k, β / 2 * p k ^ 2))
  let g : (Fin S.M → ℝ) × (Fin S.M → ℝ) → ℝ≥0∞ := fun a => gq a.1 * gp a.2
  have hgq : Measurable gq := by fun_prop
  have hgp : Measurable gp := by fun_prop
  have hg : Measurable g := by fun_prop
  have hH : Measurable fun c : S.CavityPhase bath => S.classicalHcav bath D c :=
    measurable_classicalHcav S bath (fun _ => D) (fun _ => measurable_const) (fun c => c)
      measurable_id
  have hm : Measurable fun c : S.CavityPhase bath =>
      f (fun k => c.1.1 k + S.lam k / S.ω k * D k) *
        ENNReal.ofReal (Real.exp (-β * S.classicalHcav bath D c)) :=
    Measurable.mul (by fun_prop) (by fun_prop)
  have hsplit : ∀ (a : (Fin S.M → ℝ) × (Fin S.M → ℝ))
      (b : PFSystem.BathConf bath × PFSystem.BathConf bath),
      f (fun k => a.1 k + S.lam k / S.ω k * D k) *
        ENNReal.ofReal (Real.exp (-β * S.classicalHcav bath D (a, b))) =
      g (a + s) * ENNReal.ofReal
        (Real.exp (-β * ∑ k, bathHamiltonian (bath k) (a.1 k) (b.1 k) (b.2 k))) := by
    intro a b
    have hg' : g (a + s) = f (fun k => a.1 k + S.lam k / S.ω k * D k) *
        ENNReal.ofReal
          (Real.exp (-∑ k, β * (S.ω k ^ 2 / 2) * (a.1 k + S.lam k / S.ω k * D k) ^ 2)) *
        ENNReal.ofReal (Real.exp (-∑ k, β / 2 * a.2 k ^ 2)) := by
      have h2 : (a + s).2 = a.2 := add_zero a.2
      simp only [g, gq, gp, h2]
      rfl
    rw [exp_classicalHcav, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      hg']
    ring
  have hinner : ∀ a : (Fin S.M → ℝ) × (Fin S.M → ℝ),
      ∫⁻ b : PFSystem.BathConf bath × PFSystem.BathConf bath,
        f (fun k => a.1 k + S.lam k / S.ω k * D k) *
          ENNReal.ofReal (Real.exp (-β * S.classicalHcav bath D (a, b))) =
      g (a + s) * bathW β bath := by
    intro a
    have hmb := measurable_bathSum bath a.1
    rw [lintegral_congr (hsplit a), lintegral_const_mul _ (by fun_prop), bath_lintegral]
  calc _ = ∫⁻ a : (Fin S.M → ℝ) × (Fin S.M → ℝ),
        ∫⁻ b : PFSystem.BathConf bath × PFSystem.BathConf bath,
          f (fun k => a.1 k + S.lam k / S.ω k * D k) *
            ENNReal.ofReal (Real.exp (-β * S.classicalHcav bath D (a, b))) :=
        lintegral_prod _ hm.aemeasurable
    _ = ∫⁻ a : (Fin S.M → ℝ) × (Fin S.M → ℝ), g (a + s) * bathW β bath := lintegral_congr hinner
    _ = (∫⁻ a : (Fin S.M → ℝ) × (Fin S.M → ℝ), g (a + s)) * bathW β bath :=
        lintegral_mul_const _ (by fun_prop)
    _ = (∫⁻ a : (Fin S.M → ℝ) × (Fin S.M → ℝ), g a) * bathW β bath := by
        have : (volume : Measure ((Fin S.M → ℝ) × (Fin S.M → ℝ))).IsAddRightInvariant :=
          Measure.prod.instIsAddRightInvariant
        rw [lintegral_add_right_eq_self g s]
    _ = (gaussQ S β f * gaussP S β) * bathW β bath := by
        congr 1
        exact lintegral_prod_mul hgq.aemeasurable hgp.aemeasurable
    _ = gaussQ S β f * (gaussP S β * bathW β bath) := mul_assoc _ _ _

lemma measurable_classicalHPF (S : PFSystem)
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (hH : Measurable (S.classicalHmat Hmol)) (hdip : ∀ k, Measurable (S.dip k))
    (bath : Fin S.M → CavityBathMode) : Measurable (S.classicalHPF Hmol bath) := by
  have h1 : Measurable fun z : S.MatterPhase × S.CavityPhase bath => S.classicalHmat Hmol z.1 :=
    hH.comp measurable_fst
  have h2 : Measurable fun z : S.MatterPhase × S.CavityPhase bath =>
      S.classicalHcav bath (fun k => S.dip k z.1.1) z.2 :=
    measurable_classicalHcav S bath (fun z : S.MatterPhase × S.CavityPhase bath =>
      fun k => S.dip k z.1.1) (fun k => (hdip k).comp (measurable_fst.comp measurable_fst))
      (fun z => z.2) measurable_snd
  exact h1.add h2

/-- Total weight of the free cavity and its baths. -/
lemma gibbs_cavity_univ (S : PFSystem) (bath : Fin S.M → CavityBathMode) (β : ℝ) :
    gibbsMeasure β (S.classicalHcav bath 0) Set.univ =
      gaussQ S β (fun _ => 1) * (gaussP S β * bathW β bath) := by
  rw [← cavity_lintegral S bath β 0 (fun _ => 1) measurable_const, gibbsMeasure,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [one_mul]

/-- In the full Gibbs measure the matter and the shifted cavity displacements are independent. -/
lemma gibbs_lintegral (S : PFSystem)
    (Hmol : (i : Fin S.N) → (Fin (S.d i) → ℝ) → (Fin (S.d i) → ℝ) → ℝ)
    (hH : Measurable (S.classicalHmat Hmol)) (hdip : ∀ k, Measurable (S.dip k))
    (bath : Fin S.M → CavityBathMode) (β : ℝ)
    (g : S.MatterPhase → ℝ≥0∞) (hg : Measurable g)
    (f : (Fin S.M → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, g z.1 * f (fun k => z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1)
        ∂(gibbsMeasure β (S.classicalHPF Hmol bath)) =
      (∫⁻ m, g m ∂(gibbsMeasure β (S.classicalHmat Hmol))) *
        (gaussQ S β f * (gaussP S β * bathW β bath)) := by
  have hHPF := measurable_classicalHPF S Hmol hH hdip bath
  have hdip' : ∀ k, Measurable fun z : S.MatterPhase × S.CavityPhase bath => S.dip k z.1.1 :=
    fun k => (hdip k).comp (measurable_fst.comp measurable_fst)
  have hF : Measurable fun z : S.MatterPhase × S.CavityPhase bath =>
      g z.1 * f (fun k => z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1) :=
    Measurable.mul (by fun_prop) (hf.comp (by fun_prop))
  have hρ : Measurable fun z : S.MatterPhase × S.CavityPhase bath =>
      ENNReal.ofReal (Real.exp (-β * S.classicalHPF Hmol bath z)) := by fun_prop
  have hρm : Measurable fun m : S.MatterPhase =>
      ENNReal.ofReal (Real.exp (-β * S.classicalHmat Hmol m)) := by fun_prop
  have hin : ∀ m : S.MatterPhase, ∫⁻ c : S.CavityPhase bath,
      ENNReal.ofReal (Real.exp (-β * S.classicalHPF Hmol bath (m, c))) *
        (g m * f (fun k => c.1.1 k + S.lam k / S.ω k * S.dip k m.1)) =
      ENNReal.ofReal (Real.exp (-β * S.classicalHmat Hmol m)) * g m *
        (gaussQ S β f * (gaussP S β * bathW β bath)) := by
    intro m
    have hHc : Measurable fun c : S.CavityPhase bath =>
        S.classicalHcav bath (fun k => S.dip k m.1) c :=
      measurable_classicalHcav S bath (fun _ k => S.dip k m.1) (fun _ => measurable_const)
        (fun c => c) measurable_id
    have hmc : Measurable fun c : S.CavityPhase bath =>
        f (fun k => c.1.1 k + S.lam k / S.ω k * S.dip k m.1) *
          ENNReal.ofReal (Real.exp (-β * S.classicalHcav bath (fun k => S.dip k m.1) c)) :=
      Measurable.mul (hf.comp (by fun_prop)) (by fun_prop)
    rw [← cavity_lintegral S bath β (fun k => S.dip k m.1) f hf, ← lintegral_const_mul _ hmc]
    refine lintegral_congr fun c => ?_
    have hE : Real.exp (-β * S.classicalHPF Hmol bath (m, c)) =
        Real.exp (-β * S.classicalHmat Hmol m) *
          Real.exp (-β * S.classicalHcav bath (fun k => S.dip k m.1) c) := by
      rw [← Real.exp_add, ← mul_add]
      rfl
    rw [hE, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  calc _ = ∫⁻ z : S.MatterPhase × S.CavityPhase bath,
        ENNReal.ofReal (Real.exp (-β * S.classicalHPF Hmol bath z)) *
          (g z.1 * f (fun k => z.2.1.1 k + S.lam k / S.ω k * S.dip k z.1.1)) :=
        lintegral_withDensity_eq_lintegral_mul _ hρ hF
    _ = ∫⁻ m : S.MatterPhase, ∫⁻ c : S.CavityPhase bath,
        ENNReal.ofReal (Real.exp (-β * S.classicalHPF Hmol bath (m, c))) *
          (g m * f (fun k => c.1.1 k + S.lam k / S.ω k * S.dip k m.1)) :=
        lintegral_prod _ (hρ.mul hF).aemeasurable
    _ = ∫⁻ m : S.MatterPhase, ENNReal.ofReal (Real.exp (-β * S.classicalHmat Hmol m)) * g m *
        (gaussQ S β f * (gaussP S β * bathW β bath)) := lintegral_congr hin
    _ = (∫⁻ m : S.MatterPhase, ENNReal.ofReal (Real.exp (-β * S.classicalHmat Hmol m)) * g m) *
        (gaussQ S β f * (gaussP S β * bathW β bath)) := lintegral_mul_const _ (hρm.mul hg)
    _ = _ := by
        congr 1
        exact (lintegral_withDensity_eq_lintegral_mul _ hρm hg).symm

end OpticalCavityChemistryParadox.ClassicalGibbs
