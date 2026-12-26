-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Loops

import Mathlib
import OpticalCavityChemistryParadox.Phys.LoopBarrier.Modes

@[expose] public section

/-! # Independent paths of the reacting unit and of the environment

`MatterLoops.CavityOnlyCoupling` follows from `V_int(x_C, x_env) = 0` for a matter law of the
Feynman--Kac form: the Boltzmann factor of the potential splits into a function of the paths of `C`
and a function of the paths of the environment, and the reference measure is a product. -/

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory PFSystem

/-- If the pair `(f, g)` has a product law under `W`, and `μ = c a(f) b(g) W` is a probability
measure, then `f` and `g` are independent under `μ`. -/
private lemma indepFun_of_product_density {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {W μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → E} {g : Ω → F}
    (hf : Measurable f) (hg : Measurable g) (WE : Measure E) (WF : Measure F) [SFinite WE]
    [SFinite WF] (hW : W.map (fun w => (f w, g w)) = WE.prod WF) {a : E → ℝ≥0∞} {b : F → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (c : ℝ≥0∞)
    (hμ : μ = c • W.withDensity fun w => a (f w) * b (g w)) : IndepFun f g μ := by
  have key : ∀ s t, MeasurableSet s → MeasurableSet t →
      μ (f ⁻¹' s ∩ g ⁻¹' t) = c * ((∫⁻ x in s, a x ∂WE) * ∫⁻ y in t, b y ∂WF) := by
    intro s t hs ht
    have h1 : ∀ w, (f ⁻¹' s ∩ g ⁻¹' t).indicator (fun w => a (f w) * b (g w)) w =
        s.indicator a (f w) * t.indicator b (g w) := by
      intro w
      by_cases h : f w ∈ s <;> by_cases h' : g w ∈ t <;> simp [Set.indicator, h, h']
    have h2 : Measurable fun z : E × F => s.indicator a z.1 * t.indicator b z.2 :=
      ((ha.indicator hs).comp measurable_fst).mul ((hb.indicator ht).comp measurable_snd)
    rw [hμ, Measure.smul_apply, smul_eq_mul, withDensity_apply _ ((hf hs).inter (hg ht)),
      ← lintegral_indicator ((hf hs).inter (hg ht)), lintegral_congr h1,
      ← lintegral_map (f := fun z : E × F => s.indicator a z.1 * t.indicator b z.2) h2
        (hf.prodMk hg), hW,
      lintegral_prod_mul (ha.indicator hs).aemeasurable (hb.indicator ht).aemeasurable,
      lintegral_indicator hs, lintegral_indicator ht]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h0 := key _ _ MeasurableSet.univ MeasurableSet.univ
  have h1 := key _ _ hs MeasurableSet.univ
  have h2 := key _ _ MeasurableSet.univ ht
  simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter, measure_univ] at h0 h1 h2
  rw [key s t hs ht, h1, h2]
  calc c * ((∫⁻ x in s, a x ∂WE) * ∫⁻ y in t, b y ∂WF)
      = c * ((∫⁻ x in s, a x ∂WE) * ∫⁻ y in t, b y ∂WF) *
        (c * ((∫⁻ x in Set.univ, a x ∂WE) * ∫⁻ y in Set.univ, b y ∂WF)) := by
        rw [← h0, mul_one]
    _ = _ := by ring

/-- **Theorem 3.1(c), cavity-only coupling in continuous imaginary time.** Let the bare matter law
have the Feynman--Kac form `dμ = c e^{-β ∫ V(x(t)) dt} dW`, where under the reference measure `W`
the pair of the paths of `C` and of the environment has a product measure. If `V = V_C + V_env` with
continuous `V_C`, `V_env` that depend on the coordinates of `C` and of the environment only, then
both paths are independent under `μ`. -/
theorem cavityOnlyCoupling_of_feynmanKac {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]
    (X : S.MatterLoops β hbar) (C : Finset (Fin S.N)) {VC VE : S.Conf → ℝ} (hVC : Continuous VC)
    (hVE : Continuous VE) (hC : DependsOn VC (C : Set (Fin S.N)))
    (hE : DependsOn VE ((C : Set (Fin S.N))ᶜ)) (hV : ∀ x, S.V x = VC x + VE x) (W : Measure X.Ω)
    (WC : Measure ((i : {i : Fin S.N // i ∈ C}) → AddCircle (β * hbar) → Fin (S.d i) → ℝ))
    (WE : Measure ((i : {i : Fin S.N // i ∈ Cᶜ}) → AddCircle (β * hbar) → Fin (S.d i) → ℝ))
    [SFinite WC] [SFinite WE]
    (hW : W.map (fun w => (X.pathOn C w, X.pathOn Cᶜ w)) = WC.prod WE)
    (c : ℝ≥0∞) (hlaw : X.law = c • W.withDensity fun w =>
      ENNReal.ofReal (Real.exp (-β * ∫ t, S.V (X.path w t) ∂AddCircle.haarAddCircle))) :
    X.CavityOnlyCoupling C := by
  have hpath : ∀ D : Finset (Fin S.N), Measurable (X.pathOn D) := fun D =>
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply (i : Fin S.N)).comp (X.measurable_path t)
  have hE' : DependsOn VE ((Cᶜ : Finset (Fin S.N)) : Set (Fin S.N)) := by
    rwa [Finset.coe_compl]
  obtain ⟨a, ha, haC⟩ :=
    (LoopModes.measurable_centroid_comap X C VC hVC hC).exists_eq_measurable_comp
  obtain ⟨b, hb, hbE⟩ :=
    (LoopModes.measurable_centroid_comap X Cᶜ VE hVE hE').exists_eq_measurable_comp
  have hint : ∀ {G : S.Conf → ℝ}, Continuous G → ∀ w,
      Integrable (fun t => G (X.path w t)) AddCircle.haarAddCircle := fun hG w =>
    (hG.comp (X.continuous_path w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp : ∀ {E : Type} [MeasurableSpace E] {r : E → ℝ}, Measurable r →
      Measurable fun p => ENNReal.ofReal (Real.exp (-β * r p)) := fun hr =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hr.const_mul _))
  refine indepFun_of_product_density (hpath C) (hpath Cᶜ) WC WE hW (hexp ha) (hexp hb) c ?_
  rw [hlaw]
  congr 2
  funext w
  have h1 : ∫ t, VC (X.path w t) ∂AddCircle.haarAddCircle = a (X.pathOn C w) := congrFun haC w
  have h2 : ∫ t, VE (X.path w t) ∂AddCircle.haarAddCircle = b (X.pathOn Cᶜ w) := congrFun hbE w
  simp_rw [hV]
  rw [integral_add (hint hVC w) (hint hVE w), h1, h2, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

end OpticalCavityChemistryParadox
