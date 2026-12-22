-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.BeadBarrier

import OpticalCavityChemistryParadox.Phys.BeadPartition.Fourier
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal Pointwise Matrix ComplexOrder
open MeasureTheory Filter

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### Splitting a bead path into the reacting unit and the environment -/

/-- Bead paths of the molecules in `C`. -/
private abbrev UnitPath (S : PFSystem) (P : ℕ) (C : Finset (Fin S.N)) : Type :=
  Fin P → (i : {i : Fin S.N // i ∈ C}) → Fin (S.d i) → ℝ

/-- Bead paths of the molecules outside `C`. -/
private abbrev EnvPath (S : PFSystem) (P : ℕ) (C : Finset (Fin S.N)) : Type :=
  Fin P → (i : {i : Fin S.N // i ∉ C}) → Fin (S.d i) → ℝ

/-- The path of the molecules in `C` inside a bead path. -/
private def unitPart (S : PFSystem) (P : ℕ) (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    UnitPath S P C := fun s i => x s i.1

/-- The path of the molecules outside `C` inside a bead path. -/
private def envPart (S : PFSystem) (P : ℕ) (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    EnvPath S P C := fun s i => x s i.1

/-- Extend a configuration of the molecules outside `C` by zero to all molecules. -/
private def envExt (S : PFSystem) (C : Finset (Fin S.N))
    (xE : (i : {i : Fin S.N // i ∉ C}) → Fin (S.d i) → ℝ) : S.Conf :=
  fun i => if h : i ∉ C then xE ⟨i, h⟩ else 0

/-- Unnormalized path density of the isolated reacting unit. -/
private noncomputable def unitDensity (S : PFSystem) (β hbar : ℝ) (P : ℕ) [NeZero P]
    (C : Finset (Fin S.N)) (VC : S.Conf → ℝ) (xC : UnitPath S P C) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((∑ i, ∑ a, springExponent β hbar P (S.mass i.1 a) fun s => xC s i a) +
    β / P * ∑ s, VC (S.extendConf C (xC s)))))

/-- Unnormalized path density of the isolated environment. -/
private noncomputable def envDensity (S : PFSystem) (β hbar : ℝ) (P : ℕ) [NeZero P]
    (C : Finset (Fin S.N)) (VE : S.Conf → ℝ) (xE : EnvPath S P C) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((∑ i, ∑ a, springExponent β hbar P (S.mass i.1 a) fun s => xE s i a) +
    β / P * ∑ s, VE (envExt S C (xE s)))))

/-- Squared length `|x_C|²` of the coordinates of the molecules in `C`. -/
private def unitSq (S : PFSystem) (C : Finset (Fin S.N)) (x : S.Conf) : ℝ :=
  ∑ i ∈ C, ∑ j, x i j ^ 2

omit [NeZero P] in
private lemma split_preserving (S : PFSystem) (C : Finset (Fin S.N)) :
    MeasurePreserving (fun x : Fin P → S.Conf => (unitPart S P C x, envPart S P C x)) := by
  have h1 : MeasurePreserving (fun (x : Fin P → S.Conf) (s : Fin P) =>
      MeasurableEquiv.piEquivPiSubtypeProd (fun i => Fin (S.d i) → ℝ) (· ∈ C) (x s)) :=
    volume_preserving_pi fun _ => by
      convert volume_preserving_piEquivPiSubtypeProd (fun i => Fin (S.d i) → ℝ) (· ∈ C)
  exact (volume_measurePreserving_arrowProdEquivProdArrow _ _ (Fin P)).comp h1

omit [NeZero P] in
private lemma measurable_unitPart (S : PFSystem) (C : Finset (Fin S.N)) :
    Measurable (unitPart S P C) :=
  measurable_fst.comp (split_preserving (P := P) S C).measurable

@[local fun_prop]
private lemma measurable_extendConf(S : PFSystem) (C : Finset (Fin S.N)) :
    Measurable (S.extendConf C) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i ∈ C
  · simp only [PFSystem.extendConf, h, dite_true]
    exact measurable_pi_apply _
  · simp only [PFSystem.extendConf, h, dite_false]
    exact measurable_const

@[local fun_prop]
private lemma measurable_envExt(S : PFSystem) (C : Finset (Fin S.N)) :
    Measurable (envExt S C) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i ∉ C
  · simp only [envExt, h, dite_true, not_false_eq_true]
    exact measurable_pi_apply _
  · simp only [envExt, h, dite_false]
    exact measurable_const

private lemma measurable_unitDensity (S : PFSystem) (β hbar : ℝ) (C : Finset (Fin S.N))
    {VC : S.Conf → ℝ} (hVC : Measurable VC) : Measurable (unitDensity S β hbar P C VC) := by
  unfold unitDensity springExponent
  have h1 : ∀ s, Measurable fun xC : UnitPath S P C => VC (S.extendConf C (xC s)) := fun s =>
    hVC.comp ((measurable_extendConf S C).comp (measurable_pi_apply s))
  fun_prop

private lemma measurable_envDensity (S : PFSystem) (β hbar : ℝ) (C : Finset (Fin S.N))
    {VE : S.Conf → ℝ} (hVE : Measurable VE) : Measurable (envDensity S β hbar P C VE) := by
  unfold envDensity springExponent
  have h1 : ∀ s, Measurable fun xE : EnvPath S P C => VE (envExt S C (xE s)) := fun s =>
    hVE.comp ((measurable_envExt S C).comp (measurable_pi_apply s))
  fun_prop

omit [NeZero P] in
/-- A function of the coordinates in `C` does not see the coordinates outside `C`. -/
private lemma eq_extendConf {S : PFSystem} {C : Finset (Fin S.N)} {f : S.Conf → ℝ}
    (hf : DependsOn f (C : Set (Fin S.N))) (x : Fin P → S.Conf) (s : Fin P) :
    f (S.extendConf C (unitPart S P C x s)) = f (x s) :=
  hf fun i hi => by
    have hi' : i ∈ C := hi
    simp [PFSystem.extendConf, unitPart, hi']

omit [NeZero P] in
private lemma eq_envExt {S : PFSystem} {C : Finset (Fin S.N)} {f : S.Conf → ℝ}
    (hf : DependsOn f ((C : Set (Fin S.N))ᶜ)) (x : Fin P → S.Conf) (s : Fin P) :
    f (envExt S C (envPart S P C x s)) = f (x s) :=
  hf fun i hi => by
    have hi' : i ∉ C := hi
    simp [envExt, envPart, hi']

/-- Without interaction between the two groups the matter density is a product. -/
private lemma matter_density_split {S : PFSystem} (β hbar : ℝ) {C : Finset (Fin S.N)}
    {VC VE : S.Conf → ℝ} (hVC : DependsOn VC (C : Set (Fin S.N)))
    (hVE : DependsOn VE ((C : Set (Fin S.N))ᶜ)) (hV : ∀ x, S.V x = VC x + VE x)
    (x : Fin P → S.Conf) :
    ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x)) =
      unitDensity S β hbar P C VC (unitPart S P C x) *
        envDensity S β hbar P C VE (envPart S P C x) := by
  have h1 : ∑ s, S.V (x s) = ∑ s, VC (S.extendConf C (unitPart S P C x s)) +
      ∑ s, VE (envExt S C (envPart S P C x s)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [eq_extendConf hVC, eq_envExt hVE, hV]
  have h2 : (∑ i : {i : Fin S.N // i ∈ C}, ∑ a, springExponent β hbar P (S.mass i.1 a)
        fun s => x s i.1 a) +
      ∑ i : {i : Fin S.N // i ∉ C}, ∑ a, springExponent β hbar P (S.mass i.1 a)
        (fun s => x s i.1 a) =
      ∑ i, ∑ a, springExponent β hbar P (S.mass i a) fun s => x s i a := by
    convert Fintype.sum_subtype_add_sum_subtype (· ∈ C)
      fun i => ∑ a, springExponent β hbar P (S.mass i a) fun s => x s i a
  rw [unitDensity, envDensity, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  rw [PFSystem.matterExponent, h1, ← h2]
  simp only [unitPart, envPart]
  ring

/-- Integrals over bare matter paths of a function of the reacting unit factor. -/
private lemma lintegral_matter {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ)
    {C : Finset (Fin S.N)} {VC VE : S.Conf → ℝ} (hVCm : Measurable VC) (hVEm : Measurable VE)
    (hVC : DependsOn VC (C : Set (Fin S.N))) (hVE : DependsOn VE ((C : Set (Fin S.N))ᶜ))
    (hV : ∀ x, S.V x = VC x + VE x) {E : Set (UnitPath S P C)} (hE : MeasurableSet E)
    {g : UnitPath S P C → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in unitPart S P C ⁻¹' E, g (unitPart S P C x) ∂S.matterMeasure β hbar P =
      ENNReal.ofReal (∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a)) *
        ((∫⁻ xC in E, unitDensity S β hbar P C VC xC * g xC) *
          ∫⁻ xE, envDensity S β hbar P C VE xE) := by
  have hr := measurable_unitPart (P := P) S C
  have hu := measurable_unitDensity (P := P) S β hbar C hVCm
  have he := measurable_envDensity (P := P) S β hbar C hVEm
  have hd : Measurable fun x : Fin P → S.Conf =>
      ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x)) := by
    unfold PFSystem.matterExponent springExponent
    have := hS.measurable_V
    fun_prop
  have hG : Measurable (E.indicator g) := hg.indicator hE
  have h1 : ∀ x, (unitPart S P C ⁻¹' E).indicator (fun x => g (unitPart S P C x)) x =
      E.indicator g (unitPart S P C x) := fun x => rfl
  have h2 : ∀ xC, unitDensity S β hbar P C VC xC * E.indicator g xC =
      E.indicator (fun xC => unitDensity S β hbar P C VC xC * g xC) xC := fun xC => by
    by_cases h : xC ∈ E <;> simp [h]
  rw [← lintegral_indicator (hr hE), PFSystem.matterMeasure, lintegral_smul_measure, smul_eq_mul]
  congr 1
  simp_rw [h1]
  refine (lintegral_withDensity_eq_lintegral_mul _ hd (hG.comp hr)).trans ?_
  have hF : Measurable fun z : UnitPath S P C × EnvPath S P C =>
      (unitDensity S β hbar P C VC z.1 * E.indicator g z.1) * envDensity S β hbar P C VE z.2 := by
    fun_prop
  calc ∫⁻ x, ((fun x => ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x))) *
          fun x => E.indicator g (unitPart S P C x)) x
      = ∫⁻ x, (fun z : UnitPath S P C × EnvPath S P C =>
          (unitDensity S β hbar P C VC z.1 * E.indicator g z.1) * envDensity S β hbar P C VE z.2)
            (unitPart S P C x, envPart S P C x) := by
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply]
        rw [matter_density_split β hbar hVC hVE hV, mul_right_comm]
    _ = ∫⁻ z : UnitPath S P C × EnvPath S P C,
          (unitDensity S β hbar P C VC z.1 * E.indicator g z.1) * envDensity S β hbar P C VE z.2 :=
        (split_preserving (P := P) S C).lintegral_comp hF
    _ = _ := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul
          (f := fun xC => unitDensity S β hbar P C VC xC * E.indicator g xC)
          (hu.mul hG).aemeasurable he.aemeasurable]
        simp_rw [h2]
        rw [lintegral_indicator hE]

/-! ### The conditional average -/

/-- A bound `∫_E f dμ ≤ K μ(E)` passes to the conditional law, for any normalization of `μ`. -/
private lemma lintegral_cond_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {E : Set X}
    {f : X → ℝ≥0∞} {K : ℝ≥0∞} (h : ∫⁻ x in E, f x ∂μ ≤ K * μ E) (z : ℝ≥0∞) :
    ∫⁻ x, f x ∂(ProbabilityTheory.cond (z • μ) E) ≤ K := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, Measure.restrict_smul, lintegral_smul_measure,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc (z * μ E)⁻¹ * (z * ∫⁻ x in E, f x ∂μ) ≤ (z * μ E)⁻¹ * (z * (K * μ E)) := by gcongr
    _ = K * ((z * μ E)⁻¹ * (z * μ E)) := by ring
    _ ≤ K * 1 := by gcongr; exact ENNReal.inv_mul_le_one _
    _ = K := mul_one K

/-- The conditional average of a function of the reacting unit is bounded by its integral against the
unit density, divided by a lower bound for the weight of the window. The environment cancels. -/
private lemma cond_moment_le {S : PFSystem} (hS : S.IsPhysical) (β hbar : ℝ)
    {C : Finset (Fin S.N)} {VC VE Q : S.Conf → ℝ} (hVCm : Measurable VC) (hVEm : Measurable VE)
    (hQm : Measurable Q) (hVC : DependsOn VC (C : Set (Fin S.N)))
    (hVE : DependsOn VE ((C : Set (Fin S.N))ᶜ)) (hQ : DependsOn Q (C : Set (Fin S.N)))
    (hV : ∀ x, S.V x = VC x + VE x) {I : Set ℝ} (hI : MeasurableSet I) {z0 J : ℝ} (hz0 : 0 < z0)
    (hJ0 : 0 ≤ J) (hI0 : ENNReal.ofReal z0 ≤ S.unitWeight β hbar P C VC Q I)
    {g : UnitPath S P C → ℝ≥0∞} (hg : Measurable g)
    (hJ : ∫⁻ xC, unitDensity S β hbar P C VC xC * g xC ≤ ENNReal.ofReal J) :
    ∫⁻ x, g (unitPart S P C x)
        ∂(ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) ≤
      ENNReal.ofReal (J / z0) := by
  set E : Set (UnitPath S P C) := {xC | (P : ℝ)⁻¹ * ∑ s, Q (S.extendConf C (xC s)) ∈ I} with hEdef
  have hE : MeasurableSet E := by
    have h1 : ∀ s, Measurable fun xC : UnitPath S P C => Q (S.extendConf C (xC s)) := fun s =>
      hQm.comp ((measurable_extendConf S C).comp (measurable_pi_apply s))
    have h2 : Measurable fun xC : UnitPath S P C => (P : ℝ)⁻¹ * ∑ s, Q (S.extendConf C (xC s)) := by
      fun_prop
    exact h2 hI
  have hev : S.centroidEvent P Q I = unitPart S P C ⁻¹' E := by
    ext x
    simp only [PFSystem.centroidEvent, hEdef, Set.mem_ofPred_eq,Set.mem_preimage, eq_extendConf hQ]
  have hU : S.unitWeight β hbar P C VC Q I = ∫⁻ xC in E, unitDensity S β hbar P C VC xC * 1 := by
    simp only [mul_one]
    rfl
  rw [PFSystem.matterLaw, hev]
  refine lintegral_cond_le ?_ _
  have hm : S.matterMeasure β hbar P (unitPart S P C ⁻¹' E) =
      ∫⁻ x in unitPart S P C ⁻¹' E, (fun _ => 1) (unitPart S P C x) ∂S.matterMeasure β hbar P := by
    simp
  rw [hm, lintegral_matter hS β hbar hVCm hVEm hVC hVE hV hE hg,
    lintegral_matter hS β hbar hVCm hVEm hVC hVE hV hE measurable_const, ← hU]
  have hJz : ENNReal.ofReal J = ENNReal.ofReal (J / z0) * ENNReal.ofReal z0 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hz0.ne']
  calc _ ≤ ENNReal.ofReal (∏ i, ∏ a, beadPrefactor β hbar P (S.mass i a)) *
        ((ENNReal.ofReal (J / z0) * S.unitWeight β hbar P C VC Q I) *
          ∫⁻ xE, envDensity S β hbar P C VE xE) := by
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans (hJ.trans ?_)
        rw [hJz]
        gcongr
    _ = _ := by ring

/-! ### The explicit integral over the reacting unit -/

private lemma spring_nonneg (hβ : 0 < β) {m : ℝ} (hm : 0 < m) (hbar : ℝ) (z : Fin P → ℝ) :
    0 ≤ springExponent β hbar P m z := by
  unfold springExponent
  positivity

/-- A quadratic exponent is dominated by a quartic one, up to a constant, with a Gaussian to spare. -/
private lemma quartic_dominates {A : ℝ} (hA : 0 < A) (B u : ℝ) :
    B * u - A * u ^ 2 ≤ (B + 1) ^ 2 / (4 * A) - u := by
  have h1 : (B + 1) ^ 2 / (4 * A) - u - (B * u - A * u ^ 2) = (2 * A * u - (B + 1)) ^ 2 / (4 * A) := by
    field_simp
    ring
  have h2 : 0 ≤ (2 * A * u - (B + 1)) ^ 2 / (4 * A) := by positivity
  linarith

omit [NeZero P] in
/-- The Gaussian integral over all bead coordinates of the reacting unit depends on its number of
coordinates only. -/
private lemma unit_gaussian (S : PFSystem) (C : Finset (Fin S.N)) :
    Integrable (fun xC : UnitPath S P C => ∏ s, ∏ i, ∏ j, Real.exp (-1 * xC s i j ^ 2)) ∧
      ∫ xC : UnitPath S P C, ∏ s, ∏ i, ∏ j, Real.exp (-1 * xC s i j ^ 2) =
        (√Real.pi ^ ∑ i ∈ C, S.d i) ^ P := by
  constructor
  · exact Integrable.fintype_prod
      (f := fun (_ : Fin P) (x : (i : {i : Fin S.N // i ∈ C}) → Fin (S.d i) → ℝ) =>
        ∏ i, ∏ j, Real.exp (-1 * x i j ^ 2)) fun _ =>
      Integrable.fintype_prod_dep
        (f := fun (i : {i : Fin S.N // i ∈ C}) (x : Fin (S.d i) → ℝ) =>
          ∏ j, Real.exp (-1 * x j ^ 2)) fun i =>
        Integrable.fintype_prod
          (f := fun (_ : Fin (S.d i)) (x : ℝ) => Real.exp (-1 * x ^ 2)) fun _ =>
          integrable_exp_neg_mul_sq one_pos
  · have h1 : ∀ i : {i : Fin S.N // i ∈ C},
        ∫ x : Fin (S.d i) → ℝ, ∏ j, Real.exp (-1 * x j ^ 2) = √Real.pi ^ S.d i := fun i => by
      rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-1 * x ^ 2)),
        integral_gaussian, div_one, Fintype.card_fin]
    rw [integral_fintype_prod_volume_eq_pow
      (fun x : (i : {i : Fin S.N // i ∈ C}) → Fin (S.d i) → ℝ => ∏ i, ∏ j, Real.exp (-1 * x i j ^ 2)),
      Fintype.card_fin, integral_fintype_prod_volume_eq_prod
        (fun (i : {i : Fin S.N // i ∈ C}) (x : Fin (S.d i) → ℝ) => ∏ j, Real.exp (-1 * x j ^ 2))]
    simp_rw [h1]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort C S.d]

/-- The constant in the exponent, per bead. -/
private noncomputable def beadConst (β : ℝ) (P : ℕ) (a b c : ℝ) : ℝ :=
  (c + β * b) / P + (c / P + 1) ^ 2 / (4 * (β * a / P))

/-- `J`: bound for the exponential moment of the isolated unit. -/
private noncomputable def momentBound (β : ℝ) (P D : ℕ) (a b c : ℝ) : ℝ :=
  Real.exp (P * beadConst β P a b c) * (√Real.pi ^ D) ^ P

/-- `Y = (c/P) ∑_s (|x_{C,s}|² + 1)`. -/
private noncomputable def unitMoment (S : PFSystem) (P : ℕ) (C : Finset (Fin S.N)) (c : ℝ)
    (xC : UnitPath S P C) : ℝ :=
  c / P * ∑ s, ((∑ i, ∑ j, xC s i j ^ 2) + 1)

omit [NeZero P] in
private lemma unitMoment_unitPart (S : PFSystem) (C : Finset (Fin S.N)) (c : ℝ)
    (x : Fin P → S.Conf) :
    unitMoment S P C c (unitPart S P C x) = c / P * ∑ s, (unitSq S C (x s) + 1) := by
  unfold unitMoment unitSq unitPart
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_coe_sort C fun i => ∑ j, x s i j ^ 2]

private lemma unitSq_extendConf (S : PFSystem) (C : Finset (Fin S.N))
    (y : (i : {i : Fin S.N // i ∈ C}) → Fin (S.d i) → ℝ) :
    ∑ i ∈ C, ∑ j, S.extendConf C y i j ^ 2 = ∑ i, ∑ j, y i j ^ 2 := by
  rw [← Finset.sum_coe_sort C fun i => ∑ j, S.extendConf C y i j ^ 2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [PFSystem.extendConf, i.2]

/-- The exponential moment of the isolated unit is bounded by an explicit constant that depends on
`β`, `P`, `a`, `b`, `c` and the number of coordinates only. -/
private lemma unit_moment_le {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hbar : ℝ)
    {C : Finset (Fin S.N)} {VC : S.Conf → ℝ} {a b : ℝ} (ha : 0 < a)
    (hquart : ∀ x : S.Conf, a * (∑ i ∈ C, ∑ j, x i j ^ 2) ^ 2 - b ≤ VC x) (c : ℝ) :
    ∫⁻ xC, unitDensity S β hbar P C VC xC * ENNReal.ofReal (Real.exp (unitMoment S P C c xC)) ≤
      ENNReal.ofReal (momentBound β P (∑ i ∈ C, S.d i) a b c) := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hA : 0 < β * a / P := by positivity
  obtain ⟨hint, hval⟩ := unit_gaussian (P := P) S C
  have hpt : ∀ xC : UnitPath S P C,
      unitDensity S β hbar P C VC xC * ENNReal.ofReal (Real.exp (unitMoment S P C c xC)) ≤
        ENNReal.ofReal (Real.exp (P * beadConst β P a b c) *
          ∏ s, ∏ i, ∏ j, Real.exp (-1 * xC s i j ^ 2)) := fun xC => by
    rw [unitDensity, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [← Real.exp_sum]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 0 ≤ ∑ i : {i : Fin S.N // i ∈ C}, ∑ a, springExponent β hbar P (S.mass i.1 a)
        fun s => xC s i a :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
        spring_nonneg hβ (hS.mass_pos i.1 a) hbar _
    have h2 : ∀ s, c / P * ((∑ i, ∑ j, xC s i j ^ 2) + 1) - β / P * VC (S.extendConf C (xC s)) ≤
        beadConst β P a b c - ∑ i, ∑ j, xC s i j ^ 2 := fun s => by
      have h3 := hquart (S.extendConf C (xC s))
      rw [unitSq_extendConf] at h3
      generalize (∑ i, ∑ j, xC s i j ^ 2) = u at h3 ⊢
      have h4 : β / P * (a * u ^ 2 - b) ≤ β / P * VC (S.extendConf C (xC s)) := by gcongr
      have h5 := quartic_dominates hA (c / P) u
      have h6 : β / P * (a * u ^ 2 - b) = β * a / P * u ^ 2 - β * b / P := by ring
      have h7 : beadConst β P a b c =
          c / P + β * b / P + (c / P + 1) ^ 2 / (4 * (β * a / P)) := by
        unfold beadConst
        ring
      rw [h7]
      linarith
    have h8 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h2 s
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h8
    simp only [neg_mul, one_mul, Finset.sum_neg_distrib, unitMoment]
    linarith
  calc _ ≤ ∫⁻ xC : UnitPath S P C, ENNReal.ofReal (Real.exp (P * beadConst β P a b c) *
          ∏ s, ∏ i, ∏ j, Real.exp (-1 * xC s i j ^ 2)) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ xC : UnitPath S P C, Real.exp (P * beadConst β P a b c) *
          ∏ s, ∏ i, ∏ j, Real.exp (-1 * xC s i j ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (ae_of_all _ fun xC => by
          positivity)).symm
    _ = _ := by rw [integral_const_mul, hval, momentBound]

/-! ### The action of the reacting unit is of order `1/N` -/

private lemma beadWeight_mem {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (k : Fin S.M) (n : Fin P) :
    0 ≤ S.beadWeight β hbar P k n ∧ S.beadWeight β hbar P k n ≤ 1 := by
  have h1 := BeadFourier.freq_nonneg (P := P) hβ hħ n
  have h2 := hS.γhat_nonneg k _ h1
  have h3 := hS.ω_pos k
  unfold PFSystem.beadWeight matsubaraWeight
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  nlinarith [sq_nonneg (S.ω k)]

/-- `∑_{n ≠ 0} |A_k^{(n)}|² ≤ (β/2) λ_k² P⁻¹ ∑_s M_{k,C}(x_s)²`. -/
private lemma mode_action_le {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (C : Finset (Fin S.N)) (k : Fin S.M) (x : Fin P → S.Conf) :
    ∑ n ∈ Finset.univ.erase (0 : Fin P), ‖S.scaledMode β hbar P C k n x‖ ^ 2 ≤
      β / 2 * S.lam k ^ 2 * ((P : ℝ)⁻¹ * ∑ s, S.dipOn C k (x s) ^ 2) := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [BeadFourier.parseval fun s => S.dipOn C k (x s), inv_mul_cancel_left₀ hP, Finset.mul_sum]
  calc _ ≤ ∑ n, ‖S.scaledMode β hbar P C k n x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := Finset.sum_le_sum fun n _ => by
        obtain ⟨h0, h1⟩ := beadWeight_mem hS hβ hħ k n
        have h2 : 0 ≤ β / 2 * S.lam k ^ 2 * S.beadWeight β hbar P k n := by positivity
        rw [PFSystem.scaledMode, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt h2]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_of_le_one_right (by positivity) h1

/-- The constant `c` in `a₀ 𝒜 ≤ Y / N`. -/
private noncomputable def actionConst (β : ℝ) (M : ℕ) (c1 c0 α_max a0 : ℝ) : ℝ :=
  a0 * (β * M * max α_max 0 * (c1 ^ 2 + c0 ^ 2))

private lemma action_le {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    {C : Finset (Fin S.N)} {α : Fin S.M → ℝ} {α_max c1 c0 a0 : ℝ} (hα : S.HasScaling α α_max)
    (ha0 : 0 < a0)
    (hdip : ∀ k (x : S.Conf), |S.dipOn C k x| ≤ c1 * Real.sqrt (∑ i ∈ C, ∑ j, x i j ^ 2) + c0)
    (x : Fin P → S.Conf) :
    a0 * S.quadAction β hbar P C x ≤
      1 / S.N * (actionConst β S.M c1 c0 α_max a0 / P * ∑ s, (unitSq S C (x s) + 1)) := by
  have hN : (0 : ℝ) < S.N := Nat.cast_pos.mpr hα.N_pos
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hsq : ∀ k s, S.dipOn C k (x s) ^ 2 ≤ 2 * (c1 ^ 2 + c0 ^ 2) * (unitSq S C (x s) + 1) :=
    fun k s => by
      have hu : 0 ≤ unitSq S C (x s) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have h1 := hdip k (x s)
      have h2 : Real.sqrt (∑ i ∈ C, ∑ j, x s i j ^ 2) ^ 2 = unitSq S C (x s) := Real.sq_sqrt hu
      rw [← sq_abs]
      calc |S.dipOn C k (x s)| ^ 2
          ≤ (c1 * Real.sqrt (∑ i ∈ C, ∑ j, x s i j ^ 2) + c0) ^ 2 := by gcongr
        _ ≤ 2 * (c1 ^ 2 * Real.sqrt (∑ i ∈ C, ∑ j, x s i j ^ 2) ^ 2 + c0 ^ 2) := by
            nlinarith [sq_nonneg (c1 * Real.sqrt (∑ i ∈ C, ∑ j, x s i j ^ 2) - c0)]
        _ ≤ _ := by
            rw [h2]
            nlinarith [mul_nonneg (sq_nonneg c0) hu, sq_nonneg c1]
  have hmode : ∀ k, ∑ n ∈ Finset.univ.erase (0 : Fin P), ‖S.scaledMode β hbar P C k n x‖ ^ 2 ≤
      β / 2 * (max α_max 0 / S.N) *
        ((P : ℝ)⁻¹ * ∑ s, 2 * (c1 ^ 2 + c0 ^ 2) * (unitSq S C (x s) + 1)) := fun k => by
    refine (mode_action_le hS hβ hħ C k x).trans ?_
    rw [hα.lam_sq k]
    have h1 : α k ≤ max α_max 0 := (hα.α_le k).trans (le_max_left _ _)
    have h2 : 0 ≤ α k := hα.α_nonneg k
    have h3 : ∑ s, S.dipOn C k (x s) ^ 2 ≤
        ∑ s, 2 * (c1 ^ 2 + c0 ^ 2) * (unitSq S C (x s) + 1) :=
      Finset.sum_le_sum fun s _ => hsq k s
    have h4 : 0 ≤ ∑ s, S.dipOn C k (x s) ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
    gcongr
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hmode k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h5
  calc a0 * S.quadAction β hbar P C x ≤ a0 * _ := mul_le_mul_of_nonneg_left h5 ha0.le
    _ = _ := by
        unfold actionConst
        field_simp

/-- `e^{t y} ≤ 1 + t e^y` for `0 ≤ t ≤ 1`. -/
private lemma exp_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : ℝ) :
    Real.exp (t * y) ≤ 1 + t * Real.exp y := by
  have h := convexOn_exp.2 (Set.mem_univ y) (Set.mem_univ 0) ht0 (sub_nonneg.mpr ht1)
    (add_sub_cancel t 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  linarith

private lemma measurable_quadAction(S : PFSystem) (β hbar : ℝ) (C : Finset (Fin S.N))
    (hdip : ∀ k, Measurable (S.dipOn C k)) : Measurable (S.quadAction β hbar P C) := by
  unfold PFSystem.quadAction PFSystem.scaledMode dftCoeff
  have h1 : ∀ k s, Measurable fun x : Fin P → S.Conf => ((S.dipOn C k (x s) : ℝ) : ℂ) := fun k s =>
    Complex.measurable_ofReal.comp ((hdip k).comp (measurable_pi_apply s))
  fun_prop

/-- From `f ≤ 1 + t g` and `∫ g ≤ K₁` under a law of mass at most one to the logarithm. -/
private lemma log_moment_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsZeroOrProbabilityMeasure μ] {f : X → ℝ} {g : X → ℝ≥0∞} {t K₁ : ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hg : Measurable g) (ht : 0 ≤ t) (hK : 0 ≤ K₁)
    (hfg : ∀ x, ENNReal.ofReal (f x) ≤ 1 + ENNReal.ofReal t * g x)
    (hgK : ∫⁻ x, g x ∂μ ≤ ENNReal.ofReal K₁) :
    Integrable f μ ∧ Real.log (∫ x, f x ∂μ) ≤ t * K₁ := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal (1 + t * K₁) := by
    calc _ ≤ ∫⁻ x, (1 + ENNReal.ofReal t * g x) ∂μ := lintegral_mono hfg
      _ = μ Set.univ + ENNReal.ofReal t * ∫⁻ x, g x ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ hg, lintegral_const, one_mul]
      _ ≤ 1 + ENNReal.ofReal t * ENNReal.ofReal K₁ := by
          gcongr
          exact prob_le_one
      _ = _ := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul ht]
  have hint : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hf0)).mp
      (h1.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, ?_⟩
  have h2 : ∫ x, f x ∂μ ≤ 1 + t * K₁ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  rcases (integral_nonneg hf0 : 0 ≤ ∫ x, f x ∂μ).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    positivity
  · linarith [Real.log_le_sub_one_of_pos h0]

/-- **Theorem 3.1(c), exponential-moment hypothesis for quartic wells.** Let the reacting unit `C`
have a potential that confines at least like a quartic, `V_C(x) ≥ a |x_C|⁴ - b`, as a sum of double
wells `E_b (q² - 1)²` with any interaction bounded below does, and dipoles that grow at most
linearly. Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`. Then for fixed mode number `M`, fixed size of
the reacting unit and any fixed exponent `a₀ > 0`, the exponential moment is finite for large `N`
and `Λ_Q(a₀) ≤ K/N`. The number `P` of beads, `β`, `ħ` and `α_max` are fixed. The reacting unit
enters `K` only through `a`, `b`, `c₁`, `c₀`, its number `D` of coordinates and a lower bound `z₀`
for its weight on the centroid window. The matter potential must split as `V = V_C + V_env`, where
`V_C` and the reaction coordinate depend on `x_C` only and `V_env` depends on the other coordinates
only. Apart from this the environment is arbitrary, and `K` does not depend on it or on `N`. -/
theorem quartic_cumulant_bound (hβ : 0 < β) (hħ : 0 < hbar) (M D : ℕ) {a b c1 c0 α_max z0 a0 : ℝ}
    (ha : 0 < a) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0) (hz0 : 0 < z0) (ha0 : 0 < a0) :
    ∃ (K : ℝ) (N0 : ℕ), ∀ (S : PFSystem) (C : Finset (Fin S.N)), S.IsPhysical → S.M = M →
      ∑ i ∈ C, S.d i = D → N0 ≤ S.N → ∀ α : Fin S.M → ℝ, S.HasScaling α α_max →
      S.Zmat β hbar P ≠ 0 → S.Zmat β hbar P ≠ ∞ → (∀ k, Measurable (S.dipOn C k)) →
      ∀ VC VE Q : S.Conf → ℝ, Measurable VC → Measurable VE → Measurable Q →
      DependsOn VC (C : Set (Fin S.N)) → DependsOn VE ((C : Set (Fin S.N))ᶜ) →
      DependsOn Q (C : Set (Fin S.N)) → (∀ x, S.V x = VC x + VE x) →
      (∀ x : S.Conf, a * (∑ i ∈ C, ∑ j, x i j ^ 2) ^ 2 - b ≤ VC x) →
      (∀ k (x : S.Conf), |S.dipOn C k x| ≤ c1 * Real.sqrt (∑ i ∈ C, ∑ j, x i j ^ 2) + c0) →
      ∀ I : Set ℝ, MeasurableSet I → ENNReal.ofReal z0 ≤ S.unitWeight β hbar P C VC Q I →
      Integrable (fun x => Real.exp (a0 * S.quadAction β hbar P C x))
          (ProbabilityTheory.cond (S.matterLaw β hbar P) (S.centroidEvent P Q I)) ∧
        S.condCumulant β hbar P C Q I a0 ≤ K / S.N := by
  refine ⟨1 / β * (momentBound β P D a b (actionConst β M c1 c0 α_max a0) / z0), 0, ?_⟩
  intro S C hS hM hD _ α hα _ _ hdm VC VE Q hVCm hVEm hQm hVC hVE hQ hV hquart hdip I hI hI0
  have hN1 : (1 : ℝ) ≤ S.N := Nat.one_le_cast.mpr hα.N_pos
  have hN : (0 : ℝ) < S.N := one_pos.trans_le hN1
  subst hM
  subst hD
  set c := actionConst β S.M c1 c0 α_max a0 with hc
  have hJ0 : 0 ≤ momentBound β P (∑ i ∈ C, S.d i) a b c := by
    unfold momentBound
    positivity
  have hYm : Measurable (unitMoment S P C c) := by
    unfold unitMoment
    fun_prop
  have hgm : Measurable fun xC => ENNReal.ofReal (Real.exp (unitMoment S P C c xC)) := by
    fun_prop
  have hgK := cond_moment_le hS β hbar hVCm hVEm hQm hVC hVE hQ hV hI hz0 hJ0 hI0 hgm
    (unit_moment_le hS hβ hbar ha hquart c)
  have hfm : Measurable fun x => Real.exp (a0 * S.quadAction β hbar P C x) :=
    ((measurable_quadAction S β hbar C hdm).const_mul a0).exp
  have hfg : ∀ x, ENNReal.ofReal (Real.exp (a0 * S.quadAction β hbar P C x)) ≤
      1 + ENNReal.ofReal (1 / S.N) *
        ENNReal.ofReal (Real.exp (unitMoment S P C c (unitPart S P C x))) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.exp_le_exp.mpr ?_).trans
      (exp_mul_le (by positivity) (div_le_one_of_le₀ hN1 hN.le) _)
    rw [unitMoment_unitPart]
    exact action_le hS hβ hħ hα ha0 hdip x
  obtain ⟨h1, h2⟩ := log_moment_le hfm (fun x => (Real.exp_pos _).le)
    (hgm.comp (measurable_unitPart S C)) (by positivity : (0 : ℝ) ≤ 1 / S.N) (by positivity)
    hfg hgK
  refine ⟨h1, ?_⟩
  unfold PFSystem.condCumulant PFSystem.condAvg
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

end OpticalCavityChemistryParadox
