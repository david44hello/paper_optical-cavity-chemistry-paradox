-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.System

import Mathlib

@[expose] public section

/-! # Mixing two independent matter paths

Under cavity-only coupling the bare matter path law is a product over the reacting unit `C` and the
environment `Cᶜ`. The product structure is used in the following form: if `x` and `x'` are two
independent matter paths, then the path that takes the coordinates of `C` from `x` and the remaining
ones from `x'` is again distributed according to the bare matter path law. -/

namespace OpticalCavityChemistryParadox.BeadBarrier

open scoped BigOperators ENNReal
open MeasureTheory

section Swap

/-- Exchanging the second factors of two copies of a product measure. -/
lemma measurePreserving_swapSnd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun p : (A × B) × (A × B) => ((p.1.1, p.2.2), (p.2.1, p.1.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have h1 := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have h2 : MeasurePreserving Prod.swap (ν.prod (μ.prod ν)) ((μ.prod ν).prod ν) :=
    Measure.measurePreserving_swap
  have h3 : MeasurePreserving (Prod.map Prod.swap id) ((μ.prod ν).prod ν) ((ν.prod μ).prod ν) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)
  have h4 := measurePreserving_prodAssoc ν μ ν
  have h5 := (MeasurePreserving.id μ).prod (h4.comp (h3.comp h2))
  have h6 := (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm
  exact h6.comp (h5.comp h1)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : ι → Type*}
  [∀ i, MeasureSpace (E i)] [∀ i, SigmaFinite (volume : Measure (E i))]

/-- Exchanging the coordinates outside `C` between two points of a finite product. -/
lemma volume_preserving_piecewise (C : Finset ι) :
    MeasurePreserving (fun p : ((i : ι) → E i) × ((i : ι) → E i) =>
      (C.piecewise p.1 p.2, C.piecewise p.2 p.1)) volume volume := by
  have he := volume_preserving_piEquivPiSubtypeProd E (fun i => i ∈ C)
  have hee := he.prod he
  have hinv := (he.symm _).prod (he.symm _)
  have hcomp := hinv.comp ((measurePreserving_swapSnd _ _).comp hee)
  convert hcomp using 1
  funext p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · by_cases hi : i ∈ C <;>
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, Finset.piecewise, hi]

/-- Exchanging the coordinates outside `C` between two paths, bead by bead. -/
lemma volume_preserving_pathPiecewise (C : Finset ι) :
    MeasurePreserving (fun p : (κ → (i : ι) → E i) × (κ → (i : ι) → E i) =>
      (fun s => C.piecewise (p.1 s) (p.2 s), fun s => C.piecewise (p.2 s) (p.1 s)))
        volume volume := by
  have he := volume_measurePreserving_arrowProdEquivProdArrow ((i : ι) → E i) ((i : ι) → E i) κ
  have hpi : MeasurePreserving (fun (a : κ → ((i : ι) → E i) × ((i : ι) → E i)) s =>
      (C.piecewise (a s).1 (a s).2, C.piecewise (a s).2 (a s).1)) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      fun _ => volume_preserving_piecewise (E := E) C
  exact he.comp (hpi.comp (he.symm _))

/-- Cyclic relabeling of the beads preserves the volume. -/
lemma volume_preserving_shift {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {P : ℕ} [NeZero P] :
    MeasurePreserving (fun (x : Fin P → X) s => x (s + 1)) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin P => X) (Equiv.addRight (1 : Fin P)).symm
  convert h using 1
  funext x s
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin P => X) (Equiv.addRight (1 : Fin P)).symm x (s + 1)
  rw [MeasurableEquiv.coe_piCongrLeft]
  simpa using this.symm

/-- A measure-preserving map stays measure preserving for compatible densities. -/
lemma measurePreserving_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν) {g : X → ℝ≥0∞}
    {h : Y → ℝ≥0∞} (hh : Measurable h) (hg : ∀ x, g x = h (f x)) :
    MeasurePreserving f (μ.withDensity g) (ν.withDensity h) := by
  refine ⟨hf.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← hf.setLIntegral_comp_preimage hs hh]
  exact lintegral_congr fun x => hg x

end Swap

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-- The path with the coordinates of `C` taken from `x` and all others from `x'`. -/
def mixPath (S : PFSystem) (P : ℕ) (C : Finset (Fin S.N)) (x x' : Fin P → S.Conf) :
    Fin P → S.Conf := fun s => C.piecewise (x s) (x' s)

section Law

variable (S : PFSystem)

lemma measurable_springExponent (m : ℝ) :
    Measurable (springExponent β hbar P m) := by
  unfold springExponent
  fun_prop

lemma measurable_matterExponent (hS : S.IsPhysical) : Measurable (S.matterExponent β hbar P) := by
  unfold PFSystem.matterExponent
  refine Measurable.add ?_ ?_
  · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun a _ => ?_
    refine (measurable_springExponent (S.mass i a)).comp ?_
    fun_prop
  · refine measurable_const.mul (Finset.measurable_sum _ fun s _ => ?_)
    exact hS.measurable_V.comp (measurable_pi_apply s)

lemma measurable_matterDensity (hS : S.IsPhysical) :
    Measurable fun x : Fin P → S.Conf => ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x)) :=
  (Real.measurable_exp.comp (measurable_matterExponent S hS).neg).ennreal_ofReal

lemma matterLaw_eq_smul :
    ∃ c : ℝ≥0∞, S.matterLaw β hbar P =
      c • volume.withDensity fun x => ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x)) :=
  ⟨_, by rw [PFSystem.matterLaw, PFSystem.matterMeasure, smul_smul]⟩

lemma isProbabilityMeasure_matterLaw (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) :
    IsProbabilityMeasure (S.matterLaw β hbar P) := by
  refine ⟨?_⟩
  rw [PFSystem.matterLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hZ0 hZ

lemma matterMeasure_eq_smul_law (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞) :
    S.matterMeasure β hbar P = S.Zmat β hbar P • S.matterLaw β hbar P := by
  rw [PFSystem.matterLaw, smul_smul, ENNReal.mul_inv_cancel hZ0 hZ, one_smul]

/-- Cyclic relabeling of the beads leaves the exponent of the matter ring polymer unchanged. -/
lemma matterExponent_shift (x : Fin P → S.Conf) :
    S.matterExponent β hbar P (fun s => x (s + 1)) = S.matterExponent β hbar P x := by
  unfold PFSystem.matterExponent springExponent
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin P)) fun s => (x (s + 1) i a - x s i a) ^ 2
  · congr 1
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin P)) fun s => S.V (x s)

/-- The bare matter path law is invariant under cyclic relabeling of the beads. -/
lemma matterLaw_shift (hS : S.IsPhysical) :
    MeasurePreserving (fun (x : Fin P → S.Conf) s => x (s + 1))
      (S.matterLaw β hbar P) (S.matterLaw β hbar P) := by
  obtain ⟨c, hc⟩ := matterLaw_eq_smul (β := β) (hbar := hbar) (P := P) S
  rw [hc]
  refine (measurePreserving_withDensity volume_preserving_shift
    (measurable_matterDensity S hS) fun x => ?_).smul_measure c
  rw [matterExponent_shift]

/-- Under cavity-only coupling, exchanging the environments of two paths does not change the sum of
their exponents. -/
lemma matterExponent_mix {C : Finset (Fin S.N)} (hC : S.CavityOnlyCoupling C)
    (x x' : Fin P → S.Conf) :
    S.matterExponent β hbar P (mixPath S P C x x') + S.matterExponent β hbar P (mixPath S P C x' x) =
      S.matterExponent β hbar P x + S.matterExponent β hbar P x' := by
  obtain ⟨VC, VE, -, -, hVC, hVE, hV⟩ := hC
  have hspring : ∀ i a,
      springExponent β hbar P (S.mass i a) (fun s => mixPath S P C x x' s i a) +
        springExponent β hbar P (S.mass i a) (fun s => mixPath S P C x' x s i a) =
      springExponent β hbar P (S.mass i a) (fun s => x s i a) +
        springExponent β hbar P (S.mass i a) (fun s => x' s i a) := by
    intro i a
    by_cases hi : i ∈ C
    · simp [mixPath, hi]
    · simp [mixPath, hi, add_comm]
  have hpot : ∀ s, S.V (mixPath S P C x x' s) + S.V (mixPath S P C x' x s) =
      S.V (x s) + S.V (x' s) := by
    intro s
    have h1 : ∀ y y' : Fin P → S.Conf, VC (mixPath S P C y y' s) = VC (y s) := fun y y' =>
      hVC fun i hi => by simp [mixPath, Finset.mem_coe.mp hi]
    have h2 : ∀ y y' : Fin P → S.Conf, VE (mixPath S P C y y' s) = VE (y' s) := fun y y' =>
      hVE fun i hi => by
        have : i ∉ C := fun h => hi (Finset.mem_coe.mpr h)
        simp [mixPath, this]
    rw [hV, hV, hV, hV, h1, h1, h2, h2]
    ring
  unfold PFSystem.matterExponent
  have e1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hspring i a
  have e2 := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => hpot s
  simp only [Finset.sum_add_distrib] at e1 e2
  linear_combination e1 + β / P * e2

/-- **Product structure of the bare matter path law under cavity-only coupling.** -/
lemma matterLaw_mix (hS : S.IsPhysical) (hZ0 : S.Zmat β hbar P ≠ 0) (hZ : S.Zmat β hbar P ≠ ∞)
    {C : Finset (Fin S.N)} (hC : S.CavityOnlyCoupling C) :
    MeasurePreserving (fun p : (Fin P → S.Conf) × (Fin P → S.Conf) => mixPath S P C p.1 p.2)
      ((S.matterLaw β hbar P).prod (S.matterLaw β hbar P)) (S.matterLaw β hbar P) := by
  have := isProbabilityMeasure_matterLaw S hZ0 hZ
  have hswap : MeasurePreserving (fun p : (Fin P → S.Conf) × (Fin P → S.Conf) =>
      (mixPath S P C p.1 p.2, mixPath S P C p.2 p.1))
      ((S.matterLaw β hbar P).prod (S.matterLaw β hbar P))
      ((S.matterLaw β hbar P).prod (S.matterLaw β hbar P)) := by
    obtain ⟨c, hc⟩ := matterLaw_eq_smul (β := β) (hbar := hbar) (P := P) S
    have hρ := measurable_matterDensity (β := β) (hbar := hbar) (P := P) S hS
    rw [hc, Measure.prod_smul_left, Measure.prod_smul_right, prod_withDensity hρ hρ]
    refine (MeasurePreserving.smul_measure ?_ c).smul_measure c
    refine measurePreserving_withDensity (volume_preserving_pathPiecewise C)
      ((hρ.comp measurable_fst).mul (hρ.comp measurable_snd)) fun p => ?_
    have hE := matterExponent_mix (β := β) (hbar := hbar) S hC p.1 p.2
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    have h1 : (fun s => C.piecewise (p.1 s) (p.2 s)) = mixPath S P C p.1 p.2 := rfl
    have h2 : (fun s => C.piecewise (p.2 s) (p.1 s)) = mixPath S P C p.2 p.1 := rfl
    rw [h1, h2]
    linarith
  exact measurePreserving_fst.comp hswap

end Law

end OpticalCavityChemistryParadox.BeadBarrier
