-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib
import OpticalCavityChemistryParadox.Proofs.Escape

@[expose] public section

/-! # Section 4.3: `ln Z_t` is convex and its derivative is the susceptibility

`Z_t = E_0[exp(t D²/N)]` is the moment generating function of `D²/N`. Its logarithm is convex on
`t ≥ 0`, and the derivative at `t > 0` is the mean of `D²/N` under the weight `exp(t D²/N)`. -/

namespace OpticalCavityChemistryParadox

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- The cumulant generating function is convex on every convex set on which the exponential moments
are finite. -/
private lemma convexOn_cgf_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hX : ∀ t ∈ s, Integrable (fun w => Real.exp (t * X w)) P) : ConvexOn ℝ s (cgf X P) := by
  refine ⟨hs, fun t ht u hu a b ha hb hab => ?_⟩
  have hshift : ∀ v ∈ s, Integrable (fun w => Real.exp (v * X w - cgf X P v)) P ∧
      ∫ w, Real.exp (v * X w - cgf X P v) ∂P = 1 := by
    intro v hv
    have hpos : 0 < mgf X P v := mgf_pos (hX v hv)
    have h1 : (fun w => Real.exp (v * X w - cgf X P v)) =
        fun w => Real.exp (v * X w) * (mgf X P v)⁻¹ := by
      funext w
      rw [Real.exp_sub, exp_cgf (hX v hv), div_eq_mul_inv]
    rw [h1]
    refine ⟨(hX v hv).mul_const _, ?_⟩
    rw [integral_mul_const]
    exact mul_inv_cancel₀ hpos.ne'
  have hmem : a • t + b • u ∈ s := hs ht hu ha hb hab
  have hpt : ∀ w, Real.exp ((a • t + b • u) * X w) *
      Real.exp (-(a • cgf X P t + b • cgf X P u)) ≤
      a * Real.exp (t * X w - cgf X P t) + b * Real.exp (u * X w - cgf X P u) := by
    intro w
    have h := convexOn_exp.2 (Set.mem_univ (t * X w - cgf X P t))
      (Set.mem_univ (u * X w - cgf X P u)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [← Real.exp_add]
    refine le_trans (le_of_eq ?_) h
    congr 1
    ring
  have hle : mgf X P (a • t + b • u) * Real.exp (-(a • cgf X P t + b • cgf X P u)) ≤ 1 := by
    have h := integral_mono ((hX _ hmem).mul_const _)
      (((hshift t ht).1.const_mul a).add ((hshift u hu).1.const_mul b)) hpt
    simp only [Pi.add_apply] at h
    rw [integral_mul_const, integral_add ((hshift t ht).1.const_mul a)
      ((hshift u hu).1.const_mul b), integral_const_mul, integral_const_mul, (hshift t ht).2,
      (hshift u hu).2, mul_one, mul_one, hab] at h
    exact h
  rw [← exp_cgf (hX _ hmem), ← Real.exp_add, Real.exp_le_one_iff] at hle
  linarith

/-- **Section 4.3, zero-DSE lower bound for the susceptibility.** Let `μ₀(0,∞) = 1/2`,
`∫_{q>0} q dμ₀ = a/2`, and let `Z_t = E_0[exp(t D²/N)]` with `D = ∑ q_i` be finite for all `t ≥ 0`.
Then `ln Z_t` is convex on `t ≥ 0`, its derivative at `t > 0` is `χ_D(t) = E_t[D²]/N`, and
`χ_D(Ω_R²/2) ≥ max(0, N (a² - 2 ln 2 / Ω_R²))`. -/
theorem zero_dse_susceptibility_bound (N : ℕ) (hN : 0 < N) (μ0 : Measure ℝ)
    [IsProbabilityMeasure μ0] (a ΩR : ℝ) (hΩ : 0 < ΩR)
    (hhalf : μ0 (Set.Ioi (0 : ℝ)) = ENNReal.ofReal (1 / 2 : ℝ))
    (ha : (∫ q in Set.Ioi (0 : ℝ), q ∂μ0) = a / 2)
    (hq : IntegrableOn (fun q : ℝ => q) (Set.Ioi (0 : ℝ)) μ0)
    (hZ : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x : Fin N → ℝ => Real.exp (t * (∑ i, x i) ^ 2 / (N : ℝ)))
        (Measure.pi fun _ : Fin N => μ0)) :
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ => μ0
    let Z : ℝ → ℝ := fun t => ∫ x, Real.exp (t * (∑ i, x i) ^ 2 / (N : ℝ)) ∂P
    let χ : ℝ → ℝ := fun t =>
      (∫ x, (∑ i, x i) ^ 2 / (N : ℝ) * Real.exp (t * (∑ i, x i) ^ 2 / (N : ℝ)) ∂P) / Z t
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => Real.log (Z t)) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun s => Real.log (Z s)) (χ t) t) ∧
      max 0 ((N : ℝ) * (a ^ 2 - 2 * Real.log 2 / ΩR ^ 2)) ≤ χ (ΩR ^ 2 / 2) := by
  intro P Z χ
  let X : (Fin N → ℝ) → ℝ := fun x => (∑ i, x i) ^ 2 / (N : ℝ)
  have hX : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => Real.exp (t * X x)) P := by
    intro t ht
    have h := hZ t ht
    simp only [mul_div_assoc] at h
    exact h
  have hZX : Z = mgf X P := by
    funext t
    simp only [Z, X, mgf, mul_div_assoc]
  have hχX : ∀ t, χ t = (∫ x, X x * Real.exp (t * X x) ∂P) / mgf X P t := by
    intro t
    simp only [χ, hZX, X, mul_div_assoc]
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < Z t := by
    intro t ht
    rw [hZX]
    exact mgf_pos (hX t ht)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => Real.log (Z t)) := by
    rw [hZX]
    exact convexOn_cgf_of_integrable (convex_Ici 0) fun t ht => hX t ht
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt (fun s => Real.log (Z s)) (χ t) t := by
    intro t ht
    have hint : t ∈ interior (integrableExpSet X P) :=
      mem_interior.2 ⟨Set.Ioi 0, fun s hs => hX s (le_of_lt hs), isOpen_Ioi, ht⟩
    have hne : mgf X P t ≠ 0 := (mgf_pos (hX t ht.le)).ne'
    rw [hχX, hZX]
    exact (hasDerivAt_mgf hint).log hne
  have ht0 : 0 < ΩR ^ 2 / 2 := by positivity
  refine ⟨hconv, hderiv, ?_⟩
  refine Proofs.sec4_3_zero_dse_condensation_lower_bound.2 N a ΩR Z χ hN hΩ ?_ hpos ?_ hconv
    (hderiv _ ht0) ?_
  · rw [hZX]
    exact mgf_zero
  · exact div_nonneg (integral_nonneg fun x => by positivity) (hpos _ ht0.le).le
  · exact Proofs.sec4_3_zero_dse_condensation_lower_bound.1 N μ0 (ΩR ^ 2 / 2) a hN ht0.le hhalf ha
      hq (hZ _ ht0.le)

end OpticalCavityChemistryParadox
