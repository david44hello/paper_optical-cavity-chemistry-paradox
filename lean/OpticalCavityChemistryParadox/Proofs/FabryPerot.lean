-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Core
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace OpticalCavityChemistryParadox.Proofs

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ### Part A: Closed-Form 3D Fabry--Pérot Mode-Density Integrals (Eqs. (18)--(20) + GH) -/

private lemma setIntegral_Ioi_eq_intervalIntegral_of_eq_zero {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hzero : ∀ x, b < x → f x = 0) :
    ∫ x in Set.Ioi a, f x = ∫ x in a..b, f x := by
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt.mpr hx1.2 hx2
  rw [intervalIntegral.integral_of_le hab]
  have h0 : ∫ x in Set.Ioi b, f x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => hzero x hx
  by_cases hint : IntegrableOn f (Set.Ioc a b)
  · have hint2 : IntegrableOn f (Set.Ioi b) :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi b)).congr_fun
        (fun x hx => (hzero x hx).symm) measurableSet_Ioi
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint hint2, h0, add_zero]
  · have hnot : ¬ IntegrableOn f (Set.Ioi a) := fun h => hint (h.mono_set Set.Ioc_subset_Ioi_self)
    rw [integral_undef hint, integral_undef hnot]

theorem thm_3_3c_closed_form_integrals
    (nr I_pol ρ Lz c_light lam_IR : ℝ)
    (hnr : 0 < nr) (hρ : 0 < ρ) (hLz : 0 < Lz) (hc : 0 < c_light) (hlam_IR : 0 < lam_IR) :
    let ω0 : ℝ := 2 * Real.pi * c_light / lam_IR
    let prefactor : ℝ := 4 * Real.pi * nr ^ 2 * I_pol / (ρ * Lz * lam_IR ^ 2)
    (∀ Δω : ℝ, 0 ≤ Δω →
      fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 (fpWeightBox ω0 Δω) =
        prefactor * (Δω / ω0 + (1 / 2 : ℝ) * (Δω / ω0) ^ 2)) ∧
    (∀ Γ ωmax : ℝ, 0 < Γ → ω0 ≤ ωmax →
      fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 (fpWeightLor ω0 Γ ωmax) =
        prefactor *
          ((Γ / ω0) * Real.arctan ((ωmax - ω0) / Γ) +
            (Γ ^ 2 / (2 * ω0 ^ 2)) * Real.log (1 + ((ωmax - ω0) / Γ) ^ 2))) ∧
    (∀ ωUV : ℝ, ω0 ≤ ωUV →
      fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 (fpWeightFB ω0 ωUV) =
        prefactor * Real.log (ωUV / ω0)) ∧
    (∀ a ωUV : ℝ, 0 < a → ω0 ≤ ωUV →
      fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 (fpWeightGH ω0 a ωUV) =
        (prefactor / 2) * (a ^ 2 / ω0 ^ 2) * Real.log ((ωUV ^ 2 + a ^ 2) / (ω0 ^ 2 + a ^ 2))) := by
  dsimp only
  set ω0 : ℝ := 2 * Real.pi * c_light / lam_IR
  set prefactor : ℝ := 4 * Real.pi * nr ^ 2 * I_pol / (ρ * Lz * lam_IR ^ 2)
  have hω0 : 0 < ω0 := by positivity
  have hω0_ne : ω0 ≠ 0 := ne_of_gt hω0
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hc_ne : c_light ≠ 0 := ne_of_gt hc
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
  have hLz_ne : Lz ≠ 0 := ne_of_gt hLz
  have hlam_ne : lam_IR ≠ 0 := ne_of_gt hlam_IR
  have hpre_rel : (nr ^ 2 * I_pol / (Real.pi * ρ * Lz * c_light ^ 2)) * ω0 ^ 2 = prefactor := by
    simp only [ω0, prefactor]
    field_simp [hpi_ne, hρ_ne, hLz_ne, hc_ne, hlam_ne]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Resonant box weight (Eq. (18))
    intro Δω hΔω
    unfold fpModeDensityIntegral
    have hle : ω0 ≤ ω0 + Δω := by linarith
    have hint : ∫ ω in Set.Ioi ω0, ω * fpWeightBox ω0 Δω ω =
        ω0 ^ 2 * (Δω / ω0 + (1 / 2 : ℝ) * (Δω / ω0) ^ 2) := by
      rw [setIntegral_Ioi_eq_intervalIntegral_of_eq_zero hle _
        (fun x hx => by simp [fpWeightBox, not_le.mpr hx])]
      have hcongr : ∫ x in ω0..(ω0 + Δω), x * fpWeightBox ω0 Δω x = ∫ x in ω0..(ω0 + Δω), x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hle] at hx
        simp [fpWeightBox, hx.1, hx.2]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => x ^ 2 / 2) (f' := fun x : ℝ => x)
        (fun x _ => by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)
        (continuous_id.intervalIntegrable ω0 (ω0 + Δω))
      rw [hftc]
      field_simp [hω0_ne]; ring
    rw [hint, ← mul_assoc, hpre_rel]
  · -- (2) UV-cutoff Lorentzian weight (Eq. (19))
    intro Γ ωmax hΓ hle
    unfold fpModeDensityIntegral
    have hΓne : Γ ≠ 0 := ne_of_gt hΓ
    have hint : ∫ ω in Set.Ioi ω0, ω * fpWeightLor ω0 Γ ωmax ω =
        ω0 ^ 2 * ((Γ / ω0) * Real.arctan ((ωmax - ω0) / Γ) +
          (Γ ^ 2 / (2 * ω0 ^ 2)) * Real.log (1 + ((ωmax - ω0) / Γ) ^ 2)) := by
      rw [setIntegral_Ioi_eq_intervalIntegral_of_eq_zero hle _
        (fun x hx => by simp [fpWeightLor, not_le.mpr hx])]
      have hcongr : ∫ x in ω0..ωmax, x * fpWeightLor ω0 Γ ωmax x =
          ∫ x in ω0..ωmax, x * (Γ ^ 2 / ((x - ω0) ^ 2 + Γ ^ 2)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hle] at hx
        simp [fpWeightLor, hx.1, hx.2]
      rw [hcongr]
      let F : ℝ → ℝ := fun x =>
        ω0 * Γ * Real.arctan ((x - ω0) / Γ) + (Γ ^ 2 / 2) * Real.log (1 + ((x - ω0) / Γ) ^ 2)
      have hderiv : ∀ x ∈ Set.uIcc ω0 ωmax,
          HasDerivAt F (x * (Γ ^ 2 / ((x - ω0) ^ 2 + Γ ^ 2))) x := by
        intro x _
        have hu : HasDerivAt (fun t : ℝ => (t - ω0) / Γ) (1 / Γ) x :=
          ((hasDerivAt_id x).sub_const ω0).div_const Γ
        have h1 : HasDerivAt (fun t : ℝ => ω0 * Γ * Real.arctan ((t - ω0) / Γ))
            (ω0 * Γ * (1 / (1 + ((x - ω0) / Γ) ^ 2) * (1 / Γ))) x :=
          ((Real.hasDerivAt_arctan ((x - ω0) / Γ)).comp x hu).const_mul (ω0 * Γ)
        have hpos_arg : 1 + ((x - ω0) / Γ) ^ 2 ≠ 0 := by positivity
        have hsq : HasDerivAt (fun t : ℝ => ((t - ω0) / Γ) ^ 2)
            (2 * ((x - ω0) / Γ) * (1 / Γ)) x := by
          convert hu.pow 2 using 1
          ring
        have harg : HasDerivAt (fun t : ℝ => 1 + ((t - ω0) / Γ) ^ 2)
            (2 * ((x - ω0) / Γ) * (1 / Γ)) x := hsq.const_add 1
        have h2 : HasDerivAt (fun t : ℝ => (Γ ^ 2 / 2) * Real.log (1 + ((t - ω0) / Γ) ^ 2))
            ((Γ ^ 2 / 2) * ((2 * ((x - ω0) / Γ) * (1 / Γ)) / (1 + ((x - ω0) / Γ) ^ 2))) x :=
          (harg.log hpos_arg).const_mul (Γ ^ 2 / 2)
        convert h1.add h2 using 1
        have hden : (x - ω0) ^ 2 + Γ ^ 2 ≠ 0 := by positivity
        field_simp [hΓne, hpos_arg, hden]; ring
      have hcont : Continuous (fun x : ℝ => x * (Γ ^ 2 / ((x - ω0) ^ 2 + Γ ^ 2))) :=
        continuous_id.mul (continuous_const.div
          (((continuous_id.sub continuous_const).pow 2).add continuous_const)
          fun x => by positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable ω0 ωmax)]
      simp only [F, sub_self, zero_div, Real.arctan_zero, mul_zero, zero_pow two_ne_zero,
        add_zero, Real.log_one, sub_zero]
      field_simp [hω0_ne]
    rw [hint, ← mul_assoc, hpre_rel]
  · -- (3) Full-band ω^{-2} weight (Eq. (20))
    intro ωUV hle
    unfold fpModeDensityIntegral
    have hωUV_pos : 0 < ωUV := lt_of_lt_of_le hω0 hle
    have hint : ∫ ω in Set.Ioi ω0, ω * fpWeightFB ω0 ωUV ω = ω0 ^ 2 * Real.log (ωUV / ω0) := by
      rw [setIntegral_Ioi_eq_intervalIntegral_of_eq_zero hle _
        (fun x hx => by simp [fpWeightFB, not_le.mpr hx])]
      have hcongr : ∫ x in ω0..ωUV, x * fpWeightFB ω0 ωUV x =
          ∫ x in ω0..ωUV, x * (ω0 / x) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hle] at hx
        simp [fpWeightFB, hx.1, hx.2]
      rw [hcongr]
      have hderiv : ∀ x ∈ Set.uIcc ω0 ωUV,
          HasDerivAt (fun t : ℝ => ω0 ^ 2 * Real.log t) (x * (ω0 / x) ^ 2) x := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        have hxpos : 0 < x := lt_of_lt_of_le hω0 hx.1
        have hxne : x ≠ 0 := ne_of_gt hxpos
        convert (Real.hasDerivAt_log hxne).const_mul (ω0 ^ 2) using 1
        field_simp [hxne]
      have hcont : ContinuousOn (fun x : ℝ => x * (ω0 / x) ^ 2) (Set.uIcc ω0 ωUV) := by
        rw [Set.uIcc_of_le hle]
        refine continuousOn_id.mul ((continuousOn_const.div continuousOn_id fun x hx =>
          ne_of_gt (lt_of_lt_of_le hω0 hx.1)).pow 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      rw [← mul_sub, ← Real.log_div (ne_of_gt hωUV_pos) hω0_ne]
    rw [hint, ← mul_assoc, hpre_rel]
  · -- (4) Grote--Hynes weight W_GH (unnumbered adjacent Eq. (20))
    intro a ωUV ha hle
    unfold fpModeDensityIntegral
    have hint : ∫ ω in Set.Ioi ω0, ω * fpWeightGH ω0 a ωUV ω =
        (a ^ 2 / 2) * Real.log ((ωUV ^ 2 + a ^ 2) / (ω0 ^ 2 + a ^ 2)) := by
      rw [setIntegral_Ioi_eq_intervalIntegral_of_eq_zero hle _
        (fun x hx => by simp [fpWeightGH, not_le.mpr hx])]
      have hcongr : ∫ x in ω0..ωUV, x * fpWeightGH ω0 a ωUV x =
          ∫ x in ω0..ωUV, x * (a ^ 2 / (x ^ 2 + a ^ 2)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hle] at hx
        simp [fpWeightGH, hx.1, hx.2]
      rw [hcongr]
      have hderiv : ∀ x ∈ Set.uIcc ω0 ωUV,
          HasDerivAt (fun t : ℝ => (a ^ 2 / 2) * Real.log (t ^ 2 + a ^ 2))
            (x * (a ^ 2 / (x ^ 2 + a ^ 2))) x := by
        intro x _
        have hpos : x ^ 2 + a ^ 2 ≠ 0 := by positivity
        have harg : HasDerivAt (fun t : ℝ => t ^ 2 + a ^ 2) (2 * x) x := by
          simpa [pow_one] using (hasDerivAt_pow 2 x).add_const (a ^ 2)
        convert (harg.log hpos).const_mul (a ^ 2 / 2) using 1
        field_simp [hpos]
      have hcont : Continuous (fun x : ℝ => x * (a ^ 2 / (x ^ 2 + a ^ 2))) :=
        continuous_id.mul (continuous_const.div ((continuous_pow 2).add continuous_const)
          fun x => by positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable ω0 ωUV)]
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    rw [hint]
    have hpre_div : (nr ^ 2 * I_pol / (Real.pi * ρ * Lz * c_light ^ 2)) * (a ^ 2 / 2) =
        (prefactor / 2) * (a ^ 2 / ω0 ^ 2) := by
      rw [← hpre_rel]; field_simp [hω0_ne]
    rw [← mul_assoc, hpre_div]

/-! ### Part B: 2D Lattice-Sum Convergence to the 3D Fabry--Pérot Continuum Integral (Eq. (17)) -/

/-- Shared 1D dispersion change-of-variables properties for `φ(r) = √(ω0² + (c/nr)² r²)`. -/
private lemma disp_cov_props (ω0 c_light nr : ℝ) (hω0 : 0 < ω0) (hc : 0 < c_light) (hnr : 0 < nr) :
    let v : ℝ := c_light / nr
    let φ : ℝ → ℝ := fun r => fpDispersion ω0 c_light nr (r ^ 2)
    (∀ r : ℝ, 0 < φ r) ∧
    (φ '' Set.Ioi (0 : ℝ) = Set.Ioi ω0) ∧
    Set.InjOn φ (Set.Ioi (0 : ℝ)) ∧
    (∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (v ^ 2 * r / φ r) (Set.Ioi 0) r) := by
  dsimp only
  set v : ℝ := c_light / nr
  have hv : 0 < v := div_pos hc hnr
  have hvne : v ≠ 0 := ne_of_gt hv
  let φ : ℝ → ℝ := fun r => fpDispersion ω0 c_light nr (r ^ 2)
  have hφ_pos : ∀ r : ℝ, 0 < φ r := fun r => by unfold φ fpDispersion; exact Real.sqrt_pos.mpr (by positivity)
  have hφ_im : φ '' Set.Ioi (0 : ℝ) = Set.Ioi ω0 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, φ, fpDispersion]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hlt : ω0 ^ 2 < ω0 ^ 2 + (c_light / nr) ^ 2 * r ^ 2 := by
        have : 0 < v ^ 2 * r ^ 2 := mul_pos (sq_pos_of_pos hv) (sq_pos_of_pos hr)
        linarith
      calc ω0 = Real.sqrt (ω0 ^ 2) := (Real.sqrt_sq (le_of_lt hω0)).symm
        _ < Real.sqrt (ω0 ^ 2 + (c_light / nr) ^ 2 * r ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    · intro hu
      refine ⟨Real.sqrt ((u ^ 2 - ω0 ^ 2) / v ^ 2),
        Real.sqrt_pos.mpr (div_pos (by nlinarith) (sq_pos_of_pos hv)), ?_⟩
      rw [Real.sq_sqrt (div_nonneg (by nlinarith) (sq_nonneg v)),
        mul_div_cancel₀ _ (pow_ne_zero 2 hvne), add_sub_cancel,
        Real.sqrt_sq (le_of_lt (lt_trans hω0 hu))]
  have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro r1 hr1 r2 hr2 hEq
    have hsq := congr_arg (fun t => t ^ 2) hEq
    simp only [φ, fpDispersion] at hsq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have : r1 ^ 2 = r2 ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hvne) (by linarith)
    nlinarith [Set.mem_Ioi.mp hr1, Set.mem_Ioi.mp hr2]
  have hφ_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (v ^ 2 * r / φ r) (Set.Ioi 0) r := by
    intro r _
    have hsq : HasDerivAt (fun t : ℝ => v ^ 2 * t ^ 2) (2 * v ^ 2 * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul (v ^ 2) using 1; ring
    have hinner : HasDerivAt (fun t : ℝ => ω0 ^ 2 + v ^ 2 * t ^ 2) (2 * v ^ 2 * r) r :=
      hsq.const_add (ω0 ^ 2)
    have hne : ω0 ^ 2 + v ^ 2 * r ^ 2 ≠ 0 := by positivity
    have h := (hinner.sqrt hne).hasDerivWithinAt (s := Set.Ioi 0)
    show HasDerivWithinAt (fun y : ℝ => Real.sqrt (ω0 ^ 2 + v ^ 2 * y ^ 2))
      (v ^ 2 * r / Real.sqrt (ω0 ^ 2 + v ^ 2 * r ^ 2)) (Set.Ioi 0) r
    convert h using 1
    have hsqrt_ne : Real.sqrt (ω0 ^ 2 + v ^ 2 * r ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [hsqrt_ne]
  exact ⟨hφ_pos, hφ_im, hφ_inj, hφ_deriv⟩

private lemma fpDispersion_ge (ω0 c_light nr k_sq : ℝ) (hω0 : 0 < ω0) (hk : 0 ≤ k_sq) :
    ω0 ≤ fpDispersion ω0 c_light nr k_sq := by
  unfold fpDispersion
  calc ω0 = Real.sqrt (ω0 ^ 2) := (Real.sqrt_sq (le_of_lt hω0)).symm
    _ ≤ Real.sqrt (ω0 ^ 2 + (c_light / nr) ^ 2 * k_sq) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c_light / nr)])

/-- Exact 2D radial change of variables:
`∫_{ℝ²} f(fpDispersion ω0 c nr (x² + y²)) dx dy = (2 π nr² / c²) ∫_{ω0}^∞ ω f(ω) dω`. -/
private lemma integral_2d_radial_dispersion
    (ω0 c_light nr : ℝ) (hω0 : 0 < ω0) (hc : 0 < c_light) (hnr : 0 < nr)
    (f : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) =
      (2 * Real.pi * nr ^ 2 / c_light ^ 2) * ∫ ω in Set.Ioi ω0, ω * f ω := by
  set v : ℝ := c_light / nr
  have hv : 0 < v := div_pos hc hnr
  have hvne : v ≠ 0 := ne_of_gt hv
  have hpol : ∫ p : ℝ × ℝ, f (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * f (fpDispersion ω0 c_light nr (p.1 ^ 2)) := by
    rw [← integral_comp_polarCoord_symm, polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
    simp only [polarCoord_symm_apply, smul_eq_mul]
    congr 2
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have h := Real.cos_sq_add_sin_sq p.2
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [h, mul_one]
    rw [htrig]
  rw [hpol]
  have hprod : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 * f (fpDispersion ω0 c_light nr (p.1 ^ 2)) =
      (∫ r in Set.Ioi (0 : ℝ), r * f (fpDispersion ω0 c_light nr (r ^ 2))) *
      (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun r : ℝ => r * f (fpDispersion ω0 c_light nr (r ^ 2)))
      (g := fun _ : ℝ => (1 : ℝ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
    simpa [Measure.volume_eq_prod, mul_one] using h
  rw [hprod]
  have hθ : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [hθ]
  obtain ⟨hφ_pos, hφ_im, hφ_inj, hφ_deriv⟩ := disp_cov_props ω0 c_light nr hω0 hc hnr
  have hcov : ∫ ω in Set.Ioi ω0, ω * f ω =
      v ^ 2 * ∫ r in Set.Ioi (0 : ℝ), r * f (fpDispersion ω0 c_light nr (r ^ 2)) := by
    rw [← hφ_im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr_pos : 0 < r := hr
    have hpos_d : 0 ≤ v ^ 2 * r / fpDispersion ω0 c_light nr (r ^ 2) :=
      div_nonneg (by positivity) (le_of_lt (hφ_pos r))
    rw [smul_eq_mul, abs_of_nonneg hpos_d]
    field_simp [ne_of_gt (hφ_pos r)]
  rw [hcov]
  simp only [v]
  field_simp [ne_of_gt hc, ne_of_gt hnr]

/-- 2D Riemann sum convergence for continuous compactly supported functions on `ℝ × ℝ`. -/
private lemma tendsto_riemann_sum_2d_of_continuous_compactSupport
    (F : ℝ × ℝ → ℝ) (hF_cont : Continuous F)
    (B : ℝ) (hB : 0 < B)
    (hF_supp : ∀ p : ℝ × ℝ, B ≤ max |p.1| |p.2| → F p = 0) :
    Tendsto
      (fun Lxy : ℝ =>
        (2 * Real.pi / Lxy) ^ 2 *
          ∑' n : ℤ × ℤ, F ((2 * Real.pi / Lxy) * (n.1 : ℝ), (2 * Real.pi / Lxy) * (n.2 : ℝ)))
      atTop
      (nhds (∫ p : ℝ × ℝ, F p)) := by
  have hF_int : Integrable F := by
    refine hF_cont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -B) (b := B)).prod (isCompact_Icc (a := -B) (b := B))) ?_
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    have hlt : max |p.1| |p.2| < B := by
      by_contra hge; push Not at hge; exact hp (hF_supp p hge)
    exact ⟨abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlt)),
      abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hlt))⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : Set (ℝ × ℝ) := Set.Icc (-(B + 2)) (B + 2) ×ˢ Set.Icc (-(B + 2)) (B + 2)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn
  set ε0 : ℝ := ε / (2 * (2 * B + 6) ^ 2)
  have hε0 : 0 < ε0 := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε0 hε0
  set h_max : ℝ := min 1 (δ / 2)
  have hh_max : 0 < h_max := lt_min one_pos (by linarith)
  refine ⟨2 * Real.pi / h_max + 1, fun Lxy hLxy => ?_⟩
  have hLxy_pos : 0 < Lxy := by
    have : 0 < 2 * Real.pi / h_max := div_pos (by positivity) hh_max
    linarith
  set h : ℝ := 2 * Real.pi / Lxy
  have hh_pos : 0 < h := div_pos (by positivity) hLxy_pos
  have hh_lt : h < h_max := by
    have h1 : 2 * Real.pi / h_max < Lxy := by linarith
    rw [show h = 2 * Real.pi / Lxy from rfl, div_lt_iff₀ hLxy_pos]
    have h2 := (div_lt_iff₀ hh_max).mp h1
    linarith
  have hh_le1 : h ≤ 1 := le_of_lt (lt_of_lt_of_le hh_lt (min_le_left _ _))
  have hh_ltδ : h < δ := lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (by linarith))
  let M_int : ℤ := ⌈(B + 1) / h⌉
  have hM_ge : (B + 1) / h ≤ (M_int : ℝ) := Int.le_ceil _
  have hM_lt : (M_int : ℝ) < (B + 1) / h + 1 := Int.ceil_lt_add_one _
  have hM_nn_r : (0 : ℝ) ≤ (M_int : ℝ) := le_trans (by positivity) hM_ge
  have hM_pos : 0 ≤ M_int := by exact_mod_cast hM_nn_r
  have hMh_lo : B + 1 ≤ h * (M_int : ℝ) := by
    have := (div_le_iff₀ hh_pos).mp hM_ge; linarith
  have hMh_hi : h * (M_int : ℝ) ≤ B + 2 := by
    have h1 := mul_lt_mul_of_pos_left hM_lt hh_pos
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hh_pos), mul_one] at h1
    linarith
  let I_box : Finset ℤ := Finset.Icc (-M_int) (M_int - 1)
  let S_box : Finset (ℤ × ℤ) := I_box ×ˢ I_box
  have htsum_eq : ∑' n : ℤ × ℤ, F (h * (n.1 : ℝ), h * (n.2 : ℝ)) =
      ∑ n ∈ S_box, F (h * (n.1 : ℝ), h * (n.2 : ℝ)) := by
    refine tsum_eq_sum fun n hn => ?_
    apply hF_supp
    have hnot : ¬ (-M_int ≤ n.1 ∧ n.1 ≤ M_int - 1 ∧ -M_int ≤ n.2 ∧ n.2 ≤ M_int - 1) := by
      intro hmem
      exact hn (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩, Finset.mem_Icc.mpr ⟨hmem.2.2.1, hmem.2.2.2⟩⟩)
    have hcoord : ∀ k : ℤ, (k < -M_int ∨ M_int - 1 < k) → B ≤ |h * (k : ℝ)| := by
      intro k hk
      rw [abs_mul, abs_of_pos hh_pos]
      rcases hk with hlt | hgt
      · have hle : (k : ℝ) ≤ -(M_int : ℝ) := by exact_mod_cast le_of_lt hlt
        have habs : (M_int : ℝ) ≤ |(k : ℝ)| := by rw [abs_of_nonpos (by linarith)]; linarith
        have := mul_le_mul_of_nonneg_left habs (le_of_lt hh_pos)
        linarith
      · have hge : (M_int : ℝ) ≤ (k : ℝ) := by
          have : M_int ≤ k := by omega
          exact_mod_cast this
        have habs : (M_int : ℝ) ≤ |(k : ℝ)| := by rw [abs_of_nonneg (by linarith)]; linarith
        have := mul_le_mul_of_nonneg_left habs (le_of_lt hh_pos)
        linarith
    by_cases h1 : n.1 < -M_int ∨ M_int - 1 < n.1
    · exact le_trans (hcoord n.1 h1) (le_max_left _ _)
    · push Not at h1
      have h2 : n.2 < -M_int ∨ M_int - 1 < n.2 := by
        by_contra h2'; push Not at h2'; exact hnot ⟨h1.1, h1.2, h2'.1, h2'.2⟩
      exact le_trans (hcoord n.2 h2) (le_max_right _ _)
  let Q : ℤ × ℤ → Set (ℝ × ℝ) := fun n =>
    Set.Ico (h * (n.1 : ℝ)) (h * ((n.1 : ℝ) + 1)) ×ˢ Set.Ico (h * (n.2 : ℝ)) (h * ((n.2 : ℝ) + 1))
  have hQ_meas : ∀ n : ℤ × ℤ, MeasurableSet (Q n) := fun _ =>
    measurableSet_Ico.prod measurableSet_Ico
  have hQ_vol : ∀ n : ℤ × ℤ, (volume (Q n)).toReal = h ^ 2 := by
    intro n
    simp only [Q, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by nlinarith : 0 ≤ h * ((n.1 : ℝ) + 1) - h * (n.1 : ℝ)),
      ENNReal.toReal_ofReal (by nlinarith : 0 ≤ h * ((n.2 : ℝ) + 1) - h * (n.2 : ℝ))]
    ring
  have hQ_disj : Set.PairwiseDisjoint (S_box : Set (ℤ × ℤ)) Q := by
    intro n1 _ n2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    apply hne
    have hcoord_eq : ∀ a b : ℤ, ∀ x : ℝ,
        h * (a : ℝ) ≤ x → x < h * ((a : ℝ) + 1) →
        h * (b : ℝ) ≤ x → x < h * ((b : ℝ) + 1) → a = b := by
      intro a b x ha1 ha2 hb1 hb2
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hh_pos)
        linarith
      · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hh_pos)
        linarith
    exact Prod.ext (hcoord_eq n1.1 n2.1 p.1 hp1.1.1 hp1.1.2 hp2.1.1 hp2.1.2)
      (hcoord_eq n1.2 n2.2 p.2 hp1.2.1 hp1.2.2 hp2.2.1 hp2.2.2)
  have hInt_eq : ∫ p : ℝ × ℝ, F p = ∑ n ∈ S_box, ∫ p in Q n, F p := by
    have hunion : ∫ p in (⋃ n ∈ S_box, Q n), F p = ∑ n ∈ S_box, ∫ p in Q n, F p :=
      integral_biUnion_finset S_box (fun n _ => hQ_meas n) hQ_disj (fun n _ => hF_int.integrableOn)
    rw [← hunion]
    have hsupp_sub : Function.support F ⊆ ⋃ n ∈ S_box, Q n := by
      intro p hp
      have hlt : max |p.1| |p.2| < B := by
        by_contra hge; push Not at hge; exact hp (hF_supp p hge)
      have hfloor_mem : ∀ x : ℝ, |x| < B →
          ⌊x / h⌋ ∈ I_box ∧ h * (⌊x / h⌋ : ℝ) ≤ x ∧ x < h * ((⌊x / h⌋ : ℝ) + 1) := by
        intro x hx
        have hlo : h * (⌊x / h⌋ : ℝ) ≤ x := by
          have := (le_div_iff₀ hh_pos).mp (Int.floor_le (x / h)); linarith
        have hhi : x < h * ((⌊x / h⌋ : ℝ) + 1) := by
          have := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (x / h)); linarith
        have hm1 : -(M_int : ℝ) < (⌊x / h⌋ : ℝ) + 1 := by
          have h1 : -(h * (M_int : ℝ)) < h * ((⌊x / h⌋ : ℝ) + 1) := by linarith [(abs_lt.mp hx).1]
          have h2 : h * (-(M_int : ℝ)) < h * ((⌊x / h⌋ : ℝ) + 1) := by linarith
          exact (mul_lt_mul_iff_right₀ hh_pos).mp h2
        have hm2 : (⌊x / h⌋ : ℝ) < (M_int : ℝ) := by
          have h1 : h * (⌊x / h⌋ : ℝ) < h * (M_int : ℝ) := by linarith [(abs_lt.mp hx).2]
          exact (mul_lt_mul_iff_right₀ hh_pos).mp h1
        have hm1' : -M_int ≤ ⌊x / h⌋ := by
          have : (-M_int : ℤ) < ⌊x / h⌋ + 1 := by exact_mod_cast hm1
          omega
        have hm2' : ⌊x / h⌋ ≤ M_int - 1 := by
          have : ⌊x / h⌋ < M_int := by exact_mod_cast hm2
          omega
        exact ⟨Finset.mem_Icc.mpr ⟨hm1', hm2'⟩, hlo, hhi⟩
      obtain ⟨hk1_mem, hk1_lo, hk1_hi⟩ := hfloor_mem p.1 (lt_of_le_of_lt (le_max_left _ _) hlt)
      obtain ⟨hk2_mem, hk2_lo, hk2_hi⟩ := hfloor_mem p.2 (lt_of_le_of_lt (le_max_right _ _) hlt)
      refine Set.mem_biUnion (x := (⌊p.1 / h⌋, ⌊p.2 / h⌋))
        (Finset.mem_product.mpr ⟨hk1_mem, hk2_mem⟩) ⟨⟨hk1_lo, hk1_hi⟩, ⟨hk2_lo, hk2_hi⟩⟩
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
      Function.notMem_support.mp fun hsup => hp (hsupp_sub hsup)).symm
  have hcell_err : ∀ n ∈ S_box,
      |h ^ 2 * F (h * (n.1 : ℝ), h * (n.2 : ℝ)) - ∫ p in Q n, F p| ≤ ε0 * h ^ 2 := by
    intro n hn
    have hconst : h ^ 2 * F (h * (n.1 : ℝ), h * (n.2 : ℝ)) =
        ∫ _p in Q n, F (h * (n.1 : ℝ), h * (n.2 : ℝ)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol n]
    have hfin_vol : volume (Q n) < ⊤ := by
      simp only [Q, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [hconst, ← integral_sub (integrableOn_const hfin_vol.ne) hF_int.integrableOn]
    have hpt : ∀ p ∈ Q n, |F (h * (n.1 : ℝ), h * (n.2 : ℝ)) - F p| ≤ ε0 := by
      intro p hp
      have hbounds_int : ∀ k : ℤ, k ∈ I_box →
          -(B + 2) ≤ h * (k : ℝ) ∧ h * ((k : ℝ) + 1) ≤ B + 2 := by
        intro k hk
        have hkm := Finset.mem_Icc.mp hk
        have hlo : -(M_int : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkm.1
        have hhi : (k : ℝ) + 1 ≤ (M_int : ℝ) := by
          have : k + 1 ≤ M_int := by omega
          exact_mod_cast this
        have h1 : h * (-(M_int : ℝ)) ≤ h * (k : ℝ) := mul_le_mul_of_nonneg_left hlo (le_of_lt hh_pos)
        have h2 : h * ((k : ℝ) + 1) ≤ h * (M_int : ℝ) := mul_le_mul_of_nonneg_left hhi (le_of_lt hh_pos)
        exact ⟨by linarith, by linarith⟩
      obtain ⟨h1_lo, h1_hi⟩ := hbounds_int n.1 (Finset.mem_product.mp hn).1
      obtain ⟨h2_lo, h2_hi⟩ := hbounds_int n.2 (Finset.mem_product.mp hn).2
      have hcornerK : (h * (n.1 : ℝ), h * (n.2 : ℝ)) ∈ K :=
        ⟨⟨h1_lo, by linarith⟩, ⟨h2_lo, by linarith⟩⟩
      have hpK : p ∈ K :=
        ⟨⟨le_trans h1_lo hp.1.1, le_trans (le_of_lt hp.1.2) h1_hi⟩,
         ⟨le_trans h2_lo hp.2.1, le_trans (le_of_lt hp.2.2) h2_hi⟩⟩
      have hdist : dist (h * (n.1 : ℝ), h * (n.2 : ℝ)) p < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        constructor
        · rw [abs_of_nonpos (by linarith [hp.1.1])]; linarith [hp.1.2]
        · rw [abs_of_nonpos (by linarith [hp.2.1])]; linarith [hp.2.2]
      have h := hδ (h * (n.1 : ℝ), h * (n.2 : ℝ)) hcornerK p hpK hdist
      rw [Real.dist_eq] at h
      exact le_of_lt h
    calc
      |∫ p in Q n, (F (h * (n.1 : ℝ), h * (n.2 : ℝ)) - F p)|
          ≤ ∫ p in Q n, |F (h * (n.1 : ℝ), h * (n.2 : ℝ)) - F p| := abs_integral_le_integral_abs
      _ ≤ ∫ _p in Q n, ε0 := setIntegral_mono_on
            ((integrableOn_const hfin_vol.ne).sub hF_int.integrableOn).abs
            (integrableOn_const hfin_vol.ne) (hQ_meas n) hpt
      _ = ε0 * h ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol n, mul_comm]
  rw [Real.dist_eq, htsum_eq, hInt_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcard : (S_box.card : ℝ) * h ^ 2 ≤ (2 * B + 6) ^ 2 := by
    have hI_card : (I_box.card : ℝ) ≤ 2 * (M_int : ℝ) := by
      have hc : I_box.card = (2 * M_int).toNat := by
        simp only [I_box, Int.card_Icc]; congr 1; omega
      rw [hc]
      have h2nn : 0 ≤ 2 * M_int := by omega
      have : ((2 * M_int).toNat : ℤ) = 2 * M_int := Int.toNat_of_nonneg h2nn
      exact_mod_cast le_of_eq this
    have hS_card : (S_box.card : ℝ) = (I_box.card : ℝ) ^ 2 := by
      simp [S_box, Finset.card_product, sq]
    rw [hS_card, ← mul_pow]
    have hle_side : (I_box.card : ℝ) * h ≤ 2 * B + 6 := by
      have h1 : (I_box.card : ℝ) * h ≤ (2 * (M_int : ℝ)) * h :=
        mul_le_mul_of_nonneg_right hI_card (le_of_lt hh_pos)
      linarith
    exact pow_le_pow_left₀ (by positivity) hle_side 2
  calc
    |∑ n ∈ S_box, (h ^ 2 * F (h * (n.1 : ℝ), h * (n.2 : ℝ)) - ∫ p in Q n, F p)|
        ≤ ∑ n ∈ S_box, |h ^ 2 * F (h * (n.1 : ℝ), h * (n.2 : ℝ)) - ∫ p in Q n, F p| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S_box, ε0 * h ^ 2 := Finset.sum_le_sum hcell_err
    _ = ε0 * ((S_box.card : ℝ) * h ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ε0 * (2 * B + 6) ^ 2 := mul_le_mul_of_nonneg_left hcard (le_of_lt hε0)
    _ = ε / 2 := by simp only [ε0]; field_simp [show (2 * B + 6 : ℝ) ^ 2 ≠ 0 by positivity]
    _ < ε := by linarith

/-- Helper: radial integrability of `r ↦ r * Wbar(ω(r))` on `Set.Ioi 0`. -/
private lemma integrableOn_r_mul_Wbar
    (ω0 c_light nr : ℝ) (hω0 : 0 < ω0) (hc : 0 < c_light) (hnr : 0 < nr)
    (Wbar : ℝ → ℝ) (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0)) :
    IntegrableOn (fun r : ℝ => r * Wbar (fpDispersion ω0 c_light nr (r ^ 2))) (Set.Ioi 0) := by
  set v : ℝ := c_light / nr
  have hv : 0 < v := div_pos hc hnr
  have hvne : v ≠ 0 := ne_of_gt hv
  obtain ⟨hφ_pos, hφ_im, hφ_inj, hφ_deriv⟩ := disp_cov_props ω0 c_light nr hω0 hc hnr
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
    (fun ω => ω * Wbar ω)).mp (by rwa [hφ_im])
  have h3 : IntegrableOn (fun r : ℝ => v ^ 2 * (r * Wbar (fpDispersion ω0 c_light nr (r ^ 2)))) (Set.Ioi 0) := by
    refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr_pos : 0 < r := hr
    dsimp only
    rw [smul_eq_mul, abs_of_nonneg (div_nonneg (by positivity) (le_of_lt (hφ_pos r)))]
    simp only [v]
    field_simp [ne_of_gt (hφ_pos r), ne_of_gt hnr]
  exact IntegrableOn.congr_fun (h3.const_mul (v ^ 2)⁻¹)
    (fun r _ => by field_simp [hvne]) measurableSet_Ioi

/-- Helper: 1D integrability of `t ↦ Wbar(ω(t))` on `Set.Ioi 0`. -/
private lemma integrableOn_Wbar_1d
    (ω0 c_light nr : ℝ) (hω0 : 0 < ω0) (hc : 0 < c_light) (hnr : 0 < nr)
    (Wbar : ℝ → ℝ)
    (hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0)) :
    IntegrableOn (fun t : ℝ => Wbar (fpDispersion ω0 c_light nr (t ^ 2))) (Set.Ioi 0) := by
  have htail_r := integrableOn_r_mul_Wbar ω0 c_light nr hω0 hc hnr Wbar hWbar_int
  have h1d_meas : AEStronglyMeasurable (fun t : ℝ => Wbar (fpDispersion ω0 c_light nr (t ^ 2)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    let g_ext : ℝ → ℝ := fun t => Wbar (fpDispersion ω0 c_light nr ((max 0 t) ^ 2))
    have hg_anti : Antitone g_ext := by
      intro t1 t2 h12
      have hm12 : max 0 t1 ≤ max 0 t2 := max_le_max_left 0 h12
      have h1 : ω0 ≤ fpDispersion ω0 c_light nr ((max 0 t1) ^ 2) :=
        fpDispersion_ge ω0 c_light nr _ hω0 (sq_nonneg _)
      have h2 : ω0 ≤ fpDispersion ω0 c_light nr ((max 0 t2) ^ 2) :=
        fpDispersion_ge ω0 c_light nr _ hω0 (sq_nonneg _)
      have hle : fpDispersion ω0 c_light nr ((max 0 t1) ^ 2) ≤
          fpDispersion ω0 c_light nr ((max 0 t2) ^ 2) := by
        unfold fpDispersion
        refine Real.sqrt_le_sqrt ?_
        have hsq : (max 0 t1) ^ 2 ≤ (max 0 t2) ^ 2 := pow_le_pow_left₀ (le_max_left 0 t1) hm12 2
        nlinarith [sq_nonneg (c_light / nr)]
      exact hWbar_anti h1 h2 hle
    refine hg_anti.measurable.aestronglyMeasurable.congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    simp [g_ext, max_eq_right (le_of_lt (Set.mem_Ioi.mp ht))]
  have hIoc : IntegrableOn (fun t : ℝ => Wbar (fpDispersion ω0 c_light nr (t ^ 2))) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := Wbar ω0) (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)).mono'
      (h1d_meas.mono_set Set.Ioc_subset_Ioi_self) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => ?_
    have hge := fpDispersion_ge ω0 c_light nr (t ^ 2) hω0 (sq_nonneg t)
    rw [Real.norm_eq_abs, abs_of_nonneg (hWbar_nn _ hge)]
    exact hWbar_anti (le_refl ω0) hge hge
  have hIoi1 : IntegrableOn (fun t : ℝ => Wbar (fpDispersion ω0 c_light nr (t ^ 2))) (Set.Ioi 1) := by
    refine (htail_r.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono'
      (h1d_meas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hge := fpDispersion_ge ω0 c_light nr (t ^ 2) hω0 (sq_nonneg t)
    have hnn := hWbar_nn _ hge
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    nlinarith [Set.mem_Ioi.mp ht]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

/-- Helper: 2D integrability of `(x, y) ↦ Wbar(ω(x² + y²))` via polar coordinates. -/
private lemma integrable_Wbar_2d
    (ω0 c_light nr : ℝ) (hω0 : 0 < ω0) (hc : 0 < c_light) (hnr : 0 < nr)
    (Wbar : ℝ → ℝ)
    (hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0)) :
    Integrable (fun p : ℝ × ℝ => Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2))) := by
  have htail_r := integrableOn_r_mul_Wbar ω0 c_light nr hω0 hc hnr Wbar hWbar_int
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2))) := by
    let g_rad : ℝ → ℝ := fun u => Wbar (fpDispersion ω0 c_light nr (max 0 u))
    have hg_anti : Antitone g_rad := by
      intro u1 u2 h12
      have h1 := fpDispersion_ge ω0 c_light nr (max 0 u1) hω0 (le_max_left _ _)
      have h2 := fpDispersion_ge ω0 c_light nr (max 0 u2) hω0 (le_max_left _ _)
      have hle : fpDispersion ω0 c_light nr (max 0 u1) ≤ fpDispersion ω0 c_light nr (max 0 u2) := by
        unfold fpDispersion
        refine Real.sqrt_le_sqrt ?_
        have := max_le_max_left (0 : ℝ) h12
        nlinarith [sq_nonneg (c_light / nr)]
      exact hWbar_anti h1 h2 hle
    have hcomp : Measurable (fun p : ℝ × ℝ => g_rad (p.1 ^ 2 + p.2 ^ 2)) :=
      hg_anti.measurable.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable
    refine hcomp.aestronglyMeasurable.congr (ae_of_all _ fun p => ?_)
    simp only [g_rad, max_eq_right (by positivity : (0 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2)]
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  rw [← lintegral_comp_polarCoord_symm (fun p => ‖Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2))‖ₑ)]
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ =>
      (p.1 * Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2))) * (1 : ℝ))
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact htail_r.mul_prod (integrableOn_const (C := (1 : ℝ)) (s := Set.Ioo (-Real.pi) Real.pi)
      (μ := volume) (by simp))
  have hEq : ∫⁻ (p : ℝ × ℝ) in polarCoord.target,
      ENNReal.ofReal p.1 • ‖Wbar (fpDispersion ω0 c_light nr
        ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))‖ₑ =
      ∫⁻ (p : ℝ × ℝ) in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ‖(p.1 * Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2))) * (1 : ℝ)‖ₑ := by
    rw [polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : 0 ≤ p.1 := le_of_lt hp.1
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have h := Real.cos_sq_add_sin_sq p.2
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [h, mul_one]
    have hWnn : 0 ≤ Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2)) :=
      hWbar_nn _ (fpDispersion_ge ω0 c_light nr (p.1 ^ 2) hω0 (sq_nonneg p.1))
    simp only [polarCoord_symm_apply, htrig, smul_eq_mul, mul_one,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg hWnn, abs_of_nonneg (mul_nonneg hp1 hWnn)]
    rw [ENNReal.ofReal_mul hp1]
  rw [hEq]
  exact hprod_int.hasFiniteIntegral

/-- Helper: tail integral `∫_{ω > u} ω Wbar(ω)` vanishes as `u → ∞`. -/
private lemma tendsto_tail_integral_Wbar
    (ω0 : ℝ) (hω0 : 0 < ω0) (Wbar : ℝ → ℝ)
    (hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω)
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0)) :
    Tendsto (fun u : ℝ => ∫ ω in Set.Ioi u, ω * Wbar ω) atTop (nhds 0) := by
  have hanti : Antitone (fun n : ℕ => Set.Ioi (ω0 + (n : ℝ))) := fun m n hmn =>
    Set.Ioi_subset_Ioi (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
  have h := tendsto_setIntegral_of_antitone (f := fun ω : ℝ => ω * Wbar ω) (μ := volume)
    (s := fun n : ℕ => Set.Ioi (ω0 + (n : ℝ)))
    (fun _ => measurableSet_Ioi) hanti ⟨0, by simpa using hWbar_int⟩
  have hempty : (⋂ n : ℕ, Set.Ioi (ω0 + (n : ℝ))) = ∅ := by
    ext ω; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    push Not; obtain ⟨n, hn⟩ := exists_nat_gt (ω - ω0); exact ⟨n, by linarith⟩
  rw [hempty, setIntegral_empty] at h
  rw [Metric.tendsto_atTop] at h ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨ω0 + (N : ℝ), fun u hu => ?_⟩
  have hnn : 0 ≤ ∫ ω in Set.Ioi u, ω * Wbar ω :=
    setIntegral_nonneg measurableSet_Ioi fun ω hω =>
      mul_nonneg (by linarith [Set.mem_Ioi.mp hω]) (hWbar_nn ω (by linarith [Set.mem_Ioi.mp hω]))
  have hle : ∫ ω in Set.Ioi u, ω * Wbar ω ≤ ∫ ω in Set.Ioi (ω0 + (N : ℝ)), ω * Wbar ω := by
    refine setIntegral_mono_set (hWbar_int.mono_set (Set.Ioi_subset_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) N]))) ?_
      (Eventually.of_forall (Set.Ioi_subset_Ioi hu))
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω =>
      mul_nonneg (by linarith [Set.mem_Ioi.mp hω]) (hWbar_nn ω (by linarith [Set.mem_Ioi.mp hω]))
  have hlt := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun ω hω =>
    mul_nonneg (by linarith [Set.mem_Ioi.mp hω]) (hWbar_nn ω (by linarith [Set.mem_Ioi.mp hω])))] at hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact lt_of_le_of_lt hle hlt

/-- Helper: 1D axis lattice sum is bounded by the 1D radial integral. -/
private lemma axis_sum_le_1d
    (ω0 c_light nr h : ℝ) (hω0 : 0 < ω0) (hh_pos : 0 < h)
    (Wbar : ℝ → ℝ)
    (hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (h1d_int : IntegrableOn (fun t : ℝ => Wbar (fpDispersion ω0 c_light nr (t ^ 2))) (Set.Ioi 0)) :
    Summable (fun m : ℕ => Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))) ∧
      h * ∑' m : ℕ, Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Wbar (fpDispersion ω0 c_light nr (t ^ 2)) := by
  have hcell : ∀ m : ℕ,
      h * Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
        ∫ t in Set.Ioc (h * (m : ℝ)) (h * ((m + 1 : ℕ) : ℝ)),
          Wbar (fpDispersion ω0 c_light nr (t ^ 2)) := by
    intro m
    have hvol : (volume (Set.Ioc (h * (m : ℝ)) (h * ((m + 1 : ℕ) : ℝ)))).toReal = h := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by push_cast; nlinarith)]
      push_cast; ring
    have hconst : h * Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) =
        ∫ _t in Set.Ioc (h * (m : ℝ)) (h * ((m + 1 : ℕ) : ℝ)),
          Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
      (h1d_int.mono_set fun t ht => lt_of_le_of_lt (by positivity) ht.1)
      measurableSet_Ioc fun t ht => ?_
    have ht_nn : 0 ≤ t := le_of_lt (lt_of_le_of_lt (by positivity) ht.1)
    have h1 := fpDispersion_ge ω0 c_light nr (t ^ 2) hω0 (sq_nonneg t)
    have h2 := fpDispersion_ge ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) hω0 (by positivity)
    have hle : fpDispersion ω0 c_light nr (t ^ 2) ≤
        fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      unfold fpDispersion
      refine Real.sqrt_le_sqrt ?_
      have hsq : t ^ 2 ≤ h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ ht_nn ht.2 2
      nlinarith [sq_nonneg (c_light / nr)]
    exact hWbar_anti h1 h2 hle
  have hfin : ∀ F : Finset ℕ,
      ∑ m ∈ F, h * Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
        ∫ t in Set.Ioi (0 : ℝ), Wbar (fpDispersion ω0 c_light nr (t ^ 2)) := by
    intro F
    have hdisj : Set.PairwiseDisjoint (F : Set ℕ)
        (fun m => Set.Ioc (h * (m : ℝ)) (h * ((m + 1 : ℕ) : ℝ))) := by
      intro m1 _ m2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro t ht1 ht2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((m1 + 1 : ℕ) : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hlt
        have := mul_le_mul_of_nonneg_left this (le_of_lt hh_pos)
        linarith [ht1.2, ht2.1]
      · have : ((m2 + 1 : ℕ) : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hgt
        have := mul_le_mul_of_nonneg_left this (le_of_lt hh_pos)
        linarith [ht2.2, ht1.1]
    calc
      ∑ m ∈ F, h * Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))
          ≤ ∑ m ∈ F, ∫ t in Set.Ioc (h * (m : ℝ)) (h * ((m + 1 : ℕ) : ℝ)),
              Wbar (fpDispersion ω0 c_light nr (t ^ 2)) := Finset.sum_le_sum fun m _ => hcell m
      _ = ∫ t in (⋃ m ∈ F, Set.Ioc (h * (m : ℝ)) (h * ((m + 1 : ℕ) : ℝ))),
            Wbar (fpDispersion ω0 c_light nr (t ^ 2)) :=
          (integral_biUnion_finset F (fun _ _ => measurableSet_Ioc) hdisj
            (fun m _ => h1d_int.mono_set fun t ht => lt_of_le_of_lt (by positivity) ht.1)).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), Wbar (fpDispersion ω0 c_light nr (t ^ 2)) := by
          refine setIntegral_mono_set h1d_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ =>
              hWbar_nn _ (fpDispersion_ge ω0 c_light nr (t ^ 2) hω0 (sq_nonneg t)))
            (Eventually.of_forall fun t ht => by
              rcases Set.mem_iUnion₂.mp ht with ⟨m, _, htm⟩
              exact lt_of_le_of_lt (by positivity) htm.1)
  have hsumm_h : Summable (fun m : ℕ =>
      h * Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))) :=
    summable_of_sum_le (fun m => mul_nonneg (le_of_lt hh_pos)
      (hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) hω0 (by positivity)))) hfin
  refine ⟨(hsumm_h.mul_left h⁻¹).congr fun m => by field_simp [ne_of_gt hh_pos], ?_⟩
  rw [← tsum_mul_left]
  exact hsumm_h.tsum_le_of_sum_le hfin

/-- Helper: 2D positive-quadrant cell inequality and pairwise disjointness. -/
private lemma quadrant_cell_le_2d
    (ω0 c_light nr h : ℝ) (hω0 : 0 < ω0) (hh_pos : 0 < h)
    (Wbar : ℝ → ℝ)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (h2d_int : Integrable (fun p : ℝ × ℝ => Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2))))
    (q : ℕ × ℕ) :
    h ^ 2 * Wbar (fpDispersion ω0 c_light nr
      (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))) ≤
    ∫ p in Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
           Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ)),
      Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) := by
  set C : Set (ℝ × ℝ) :=
    Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
    Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ))
  have hvol : (volume C).toReal = h ^ 2 := by
    simp only [C, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by push_cast; nlinarith : 0 ≤ h * ((q.1 + 1 : ℕ) : ℝ) - h * (q.1 : ℝ)),
      ENNReal.toReal_ofReal (by push_cast; nlinarith : 0 ≤ h * ((q.2 + 1 : ℕ) : ℝ) - h * (q.2 : ℝ))]
    push_cast; ring
  have hconst : h ^ 2 * Wbar (fpDispersion ω0 c_light nr
      (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))) =
      ∫ _p in C, Wbar (fpDispersion ω0 c_light nr
        (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
  rw [hconst]
  refine setIntegral_mono_on
    (integrableOn_const (by
      simp only [C, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
    h2d_int.integrableOn (measurableSet_Ico.prod measurableSet_Ico) fun p hp => ?_
  have hp1_nn : 0 ≤ p.1 := le_trans (by positivity) hp.1.1
  have hp2_nn : 0 ≤ p.2 := le_trans (by positivity) hp.2.1
  have h1 := fpDispersion_ge ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2) hω0 (by positivity)
  have h2 := fpDispersion_ge ω0 c_light nr
    (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)) hω0 (by positivity)
  have hle : fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2) ≤
      fpDispersion ω0 c_light nr (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)) := by
    unfold fpDispersion
    refine Real.sqrt_le_sqrt ?_
    have hs1 : p.1 ^ 2 ≤ (h * ((q.1 + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ hp1_nn (le_of_lt hp.1.2) 2
    have hs2 : p.2 ^ 2 ≤ (h * ((q.2 + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ hp2_nn (le_of_lt hp.2.2) 2
    have hsum : p.1 ^ 2 + p.2 ^ 2 ≤ h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2) := by
      nlinarith [mul_pow h ((q.1 + 1 : ℕ) : ℝ) 2, mul_pow h ((q.2 + 1 : ℕ) : ℝ) 2]
    nlinarith [sq_nonneg (c_light / nr)]
  exact hWbar_anti h1 h2 hle

private lemma quadrant_cells_pairwiseDisjoint (h : ℝ) (hh_pos : 0 < h) :
    Set.PairwiseDisjoint (Set.univ : Set (ℕ × ℕ))
      (fun q => Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
        Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ))) := by
  intro q1 _ q2 _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp1 hp2
  apply hne
  have hceq : ∀ a b : ℕ, ∀ x : ℝ,
      h * (a : ℝ) ≤ x → x < h * ((a + 1 : ℕ) : ℝ) →
      h * (b : ℝ) ≤ x → x < h * ((b + 1 : ℕ) : ℝ) → a = b := by
    intro a b x ha1 ha2 hb1 hb2
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_left this (le_of_lt hh_pos)
      linarith
    · have : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hgt
      have := mul_le_mul_of_nonneg_left this (le_of_lt hh_pos)
      linarith
  exact Prod.ext (hceq q1.1 q2.1 p.1 hp1.1.1 hp1.1.2 hp2.1.1 hp2.1.2)
    (hceq q1.2 q2.2 p.2 hp1.2.1 hp1.2.2 hp2.2.1 hp2.2.2)

/-- Helper: exact decomposition of a finite sum over `ℤ × ℤ` into origin, 4 half-axes, and 4 quadrants. -/
private lemma finset_sum_z2_split (g : ℤ × ℤ → ℝ) (F : Finset (ℤ × ℤ)) :
    ∑ n ∈ F, g n =
      (∑ n ∈ F.filter (fun n => n.1 = 0 ∧ n.2 = 0), g n) +
      (∑ n ∈ F.filter (fun n => 0 < n.1 ∧ n.2 = 0), g n) +
      (∑ n ∈ F.filter (fun n => n.1 < 0 ∧ n.2 = 0), g n) +
      (∑ n ∈ F.filter (fun n => n.1 = 0 ∧ 0 < n.2), g n) +
      (∑ n ∈ F.filter (fun n => n.1 = 0 ∧ n.2 < 0), g n) +
      (∑ n ∈ F.filter (fun n => 0 < n.1 ∧ 0 < n.2), g n) +
      (∑ n ∈ F.filter (fun n => 0 < n.1 ∧ n.2 < 0), g n) +
      (∑ n ∈ F.filter (fun n => n.1 < 0 ∧ 0 < n.2), g n) +
      (∑ n ∈ F.filter (fun n => n.1 < 0 ∧ n.2 < 0), g n) := by
  simp only [Finset.sum_filter]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases lt_trichotomy n.1 0 with h1 | h1 | h1 <;>
    rcases lt_trichotomy n.2 0 with h2 | h2 | h2
  · have h1' : ¬ 0 < n.1 := not_lt.mpr (le_of_lt h1)
    have h1z : n.1 ≠ 0 := ne_of_lt h1
    have h2' : ¬ 0 < n.2 := not_lt.mpr (le_of_lt h2)
    have h2z : n.2 ≠ 0 := ne_of_lt h2
    simp [h1, h1', h1z, h2, h2', h2z]
  · have h1' : ¬ 0 < n.1 := not_lt.mpr (le_of_lt h1)
    have h1z : n.1 ≠ 0 := ne_of_lt h1
    simp [h1, h1', h1z, h2]
  · have h1' : ¬ 0 < n.1 := not_lt.mpr (le_of_lt h1)
    have h1z : n.1 ≠ 0 := ne_of_lt h1
    have h2' : ¬ n.2 < 0 := not_lt.mpr (le_of_lt h2)
    have h2z : n.2 ≠ 0 := ne_of_gt h2
    simp [h1, h1', h1z, h2, h2', h2z]
  · have h2' : ¬ 0 < n.2 := not_lt.mpr (le_of_lt h2)
    have h2z : n.2 ≠ 0 := ne_of_lt h2
    simp [h1, h2, h2', h2z]
  · simp [h1, h2]
  · have h2' : ¬ n.2 < 0 := not_lt.mpr (le_of_lt h2)
    have h2z : n.2 ≠ 0 := ne_of_gt h2
    simp [h1, h2, h2', h2z]
  · have h1' : ¬ n.1 < 0 := not_lt.mpr (le_of_lt h1)
    have h1z : n.1 ≠ 0 := ne_of_gt h1
    have h2' : ¬ 0 < n.2 := not_lt.mpr (le_of_lt h2)
    have h2z : n.2 ≠ 0 := ne_of_lt h2
    simp [h1, h1', h1z, h2, h2', h2z]
  · have h1' : ¬ n.1 < 0 := not_lt.mpr (le_of_lt h1)
    have h1z : n.1 ≠ 0 := ne_of_gt h1
    simp [h1, h1', h1z, h2]
  · have h1' : ¬ n.1 < 0 := not_lt.mpr (le_of_lt h1)
    have h1z : n.1 ≠ 0 := ne_of_gt h1
    have h2' : ¬ n.2 < 0 := not_lt.mpr (le_of_lt h2)
    have h2z : n.2 ≠ 0 := ne_of_gt h2
    simp [h1, h1', h1z, h2, h2', h2z]

/-- Helper: full 2D lattice summability of `Wbar(ω(h² (n₁² + n₂²)))`. -/
private lemma lattice_full_summable
    (ω0 c_light nr h : ℝ) (hω0 : 0 < ω0) (hh_pos : 0 < h)
    (Wbar : ℝ → ℝ)
    (hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω)
    (haxis_summ : Summable (fun m : ℕ => Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))))
    (hquad_summ : Summable (fun q : ℕ × ℕ =>
      Wbar (fpDispersion ω0 c_light nr (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))))) :
    Summable (fun n : ℤ × ℤ =>
      Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))) := by
  let g : ℤ × ℤ → ℝ := fun n =>
    Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))
  have hg_nn : ∀ n, 0 ≤ g n := fun n =>
    hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))
  set A_sum : ℝ := ∑' m : ℕ, Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))
  set Q_sum : ℝ := ∑' q : ℕ × ℕ, Wbar (fpDispersion ω0 c_light nr
    (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)))
  refine summable_of_sum_le (c := Wbar ω0 + 4 * A_sum + 4 * Q_sum) hg_nn fun F => ?_
  let S0 : Finset (ℤ × ℤ) := F.filter fun n => n.1 = 0 ∧ n.2 = 0
  let SxP : Finset (ℤ × ℤ) := F.filter fun n => 0 < n.1 ∧ n.2 = 0
  let SxN : Finset (ℤ × ℤ) := F.filter fun n => n.1 < 0 ∧ n.2 = 0
  let SyP : Finset (ℤ × ℤ) := F.filter fun n => n.1 = 0 ∧ 0 < n.2
  let SyN : Finset (ℤ × ℤ) := F.filter fun n => n.1 = 0 ∧ n.2 < 0
  let QPP : Finset (ℤ × ℤ) := F.filter fun n => 0 < n.1 ∧ 0 < n.2
  let QPN : Finset (ℤ × ℤ) := F.filter fun n => 0 < n.1 ∧ n.2 < 0
  let QNP : Finset (ℤ × ℤ) := F.filter fun n => n.1 < 0 ∧ 0 < n.2
  let QNN : Finset (ℤ × ℤ) := F.filter fun n => n.1 < 0 ∧ n.2 < 0
  have hsum_split : ∑ n ∈ F, g n =
      (∑ n ∈ S0, g n) + (∑ n ∈ SxP, g n) + (∑ n ∈ SxN, g n) +
      (∑ n ∈ SyP, g n) + (∑ n ∈ SyN, g n) +
      (∑ n ∈ QPP, g n) + (∑ n ∈ QPN, g n) + (∑ n ∈ QNP, g n) + (∑ n ∈ QNN, g n) :=
    finset_sum_z2_split g F
  have hS0 : ∑ n ∈ S0, g n ≤ Wbar ω0 := by
    by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈ F
    · have hEq : S0 = {((0 : ℤ), (0 : ℤ))} := by
        ext ⟨a, b⟩; simp [S0]
        rintro rfl rfl; exact h0
      rw [hEq, Finset.sum_singleton]
      simp only [g, Int.cast_zero, zero_pow two_ne_zero, add_zero, mul_zero, fpDispersion,
        Real.sqrt_sq (le_of_lt hω0), le_refl]
    · have hEq : S0 = ∅ := by
        ext ⟨a, b⟩; simp [S0]; rintro hmem rfl rfl; exact h0 hmem
      rw [hEq, Finset.sum_empty]; exact hWbar_nn ω0 (le_refl ω0)
  have haxis_le : ∀ (T : Finset (ℤ × ℤ)) (emb : ℤ × ℤ → ℕ),
      Set.InjOn emb (T : Set (ℤ × ℤ)) →
      (∀ n ∈ T, g n = Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((emb n + 1 : ℕ) : ℝ) ^ 2))) →
      ∑ n ∈ T, g n ≤ A_sum := by
    intro T emb hinj hval
    rw [Finset.sum_congr rfl hval, ← Finset.sum_image (f := fun m : ℕ =>
      Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))) hinj]
    exact haxis_summ.sum_le_tsum _ fun m _ =>
      hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) hω0 (by positivity))
  have hquad_le : ∀ (T : Finset (ℤ × ℤ)) (emb : ℤ × ℤ → ℕ × ℕ),
      Set.InjOn emb (T : Set (ℤ × ℤ)) →
      (∀ n ∈ T, g n = Wbar (fpDispersion ω0 c_light nr
        (h ^ 2 * ((((emb n).1 + 1 : ℕ) : ℝ) ^ 2 + (((emb n).2 + 1 : ℕ) : ℝ) ^ 2)))) →
      ∑ n ∈ T, g n ≤ Q_sum := by
    intro T emb hinj hval
    rw [Finset.sum_congr rfl hval, ← Finset.sum_image (f := fun q : ℕ × ℕ =>
      Wbar (fpDispersion ω0 c_light nr (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)))) hinj]
    exact hquad_summ.sum_le_tsum _ fun q _ =>
      hWbar_nn _ (fpDispersion_ge ω0 c_light nr
        (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)) hω0 (by positivity))
  have h1 := haxis_le SxP (fun n => (n.1 - 1).toNat)
    (fun a ha b hb hEq => by dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hcast : (((n.1 - 1).toNat + 1 : ℕ) : ℝ) = (n.1 : ℝ) := by
        have : ((n.1 - 1).toNat + 1 : ℤ) = n.1 := by omega
        exact_mod_cast this
      simp only [g, h'.2, Int.cast_zero, zero_pow two_ne_zero, add_zero, hcast])
  have h2 := haxis_le SxN (fun n => (-n.1 - 1).toNat)
    (fun a ha b hb hEq => by dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hcast : (((-n.1 - 1).toNat + 1 : ℕ) : ℝ) = -(n.1 : ℝ) := by
        have : ((-n.1 - 1).toNat + 1 : ℤ) = -n.1 := by omega
        exact_mod_cast this
      simp only [g, h'.2, Int.cast_zero, zero_pow two_ne_zero, add_zero, hcast, neg_sq])
  have h3 := haxis_le SyP (fun n => (n.2 - 1).toNat)
    (fun a ha b hb hEq => by dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hcast : (((n.2 - 1).toNat + 1 : ℕ) : ℝ) = (n.2 : ℝ) := by
        have : ((n.2 - 1).toNat + 1 : ℤ) = n.2 := by omega
        exact_mod_cast this
      simp only [g, h'.1, Int.cast_zero, zero_pow two_ne_zero, zero_add, hcast])
  have h4 := haxis_le SyN (fun n => (-n.2 - 1).toNat)
    (fun a ha b hb hEq => by dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hcast : (((-n.2 - 1).toNat + 1 : ℕ) : ℝ) = -(n.2 : ℝ) := by
        have : ((-n.2 - 1).toNat + 1 : ℤ) = -n.2 := by omega
        exact_mod_cast this
      simp only [g, h'.1, Int.cast_zero, zero_pow two_ne_zero, zero_add, hcast, neg_sq])
  have h5 := hquad_le QPP (fun n => ((n.1 - 1).toNat, (n.2 - 1).toNat))
    (fun a ha b hb hEq => by
      dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congr_arg Prod.fst hEq; have h2 := congr_arg Prod.snd hEq; dsimp only at h1 h2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hc1 : (((n.1 - 1).toNat + 1 : ℕ) : ℝ) = (n.1 : ℝ) := by
        have : ((n.1 - 1).toNat + 1 : ℤ) = n.1 := by omega
        exact_mod_cast this
      have hc2 : (((n.2 - 1).toNat + 1 : ℕ) : ℝ) = (n.2 : ℝ) := by
        have : ((n.2 - 1).toNat + 1 : ℤ) = n.2 := by omega
        exact_mod_cast this
      simp only [g, hc1, hc2])
  have h6 := hquad_le QPN (fun n => ((n.1 - 1).toNat, (-n.2 - 1).toNat))
    (fun a ha b hb hEq => by
      dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congr_arg Prod.fst hEq; have h2 := congr_arg Prod.snd hEq; dsimp only at h1 h2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hc1 : (((n.1 - 1).toNat + 1 : ℕ) : ℝ) = (n.1 : ℝ) := by
        have : ((n.1 - 1).toNat + 1 : ℤ) = n.1 := by omega
        exact_mod_cast this
      have hc2 : (((-n.2 - 1).toNat + 1 : ℕ) : ℝ) = -(n.2 : ℝ) := by
        have : ((-n.2 - 1).toNat + 1 : ℤ) = -n.2 := by omega
        exact_mod_cast this
      simp only [g, hc1, hc2, neg_sq])
  have h7 := hquad_le QNP (fun n => ((-n.1 - 1).toNat, (n.2 - 1).toNat))
    (fun a ha b hb hEq => by
      dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congr_arg Prod.fst hEq; have h2 := congr_arg Prod.snd hEq; dsimp only at h1 h2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hc1 : (((-n.1 - 1).toNat + 1 : ℕ) : ℝ) = -(n.1 : ℝ) := by
        have : ((-n.1 - 1).toNat + 1 : ℤ) = -n.1 := by omega
        exact_mod_cast this
      have hc2 : (((n.2 - 1).toNat + 1 : ℕ) : ℝ) = (n.2 : ℝ) := by
        have : ((n.2 - 1).toNat + 1 : ℤ) = n.2 := by omega
        exact_mod_cast this
      simp only [g, hc1, hc2, neg_sq])
  have h8 := hquad_le QNN (fun n => ((-n.1 - 1).toNat, (-n.2 - 1).toNat))
    (fun a ha b hb hEq => by
      dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congr_arg Prod.fst hEq; have h2 := congr_arg Prod.snd hEq; dsimp only at h1 h2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hc1 : (((-n.1 - 1).toNat + 1 : ℕ) : ℝ) = -(n.1 : ℝ) := by
        have : ((-n.1 - 1).toNat + 1 : ℤ) = -n.1 := by omega
        exact_mod_cast this
      have hc2 : (((-n.2 - 1).toNat + 1 : ℕ) : ℝ) = -(n.2 : ℝ) := by
        have : ((-n.2 - 1).toNat + 1 : ℤ) = -n.2 := by omega
        exact_mod_cast this
      simp only [g, hc1, hc2, neg_sq])
  linarith

/-- Helper: positive-quadrant tail sum bound against the 2D radial tail integral. -/
private lemma quadrant_tail_sum_le
    (ω0 c_light nr U h : ℝ) (hω0 : 0 < ω0) (hc : 0 < c_light) (hnr : 0 < nr)
    (hU_gt : ω0 < U) (hh_pos : 0 < h)
    (Wbar : ℝ → ℝ)
    (hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0))
    (h2d_int : Integrable (fun p : ℝ × ℝ => Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2))))
    (hh_R : h < Real.sqrt ((U ^ 2 - ω0 ^ 2) / (c_light / nr) ^ 2) / 2)
    (F : Finset (ℕ × ℕ))
    (hF_gt : ∀ q ∈ F,
      fpDispersion ω0 c_light nr ((2 * Real.sqrt ((U ^ 2 - ω0 ^ 2) / (c_light / nr) ^ 2)) ^ 2) <
        fpDispersion ω0 c_light nr (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))) :
    ∑ q ∈ F, h ^ 2 * Wbar (fpDispersion ω0 c_light nr
      (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))) ≤
    (2 * Real.pi / (c_light / nr) ^ 2) * ∫ ω in Set.Ioi U, ω * Wbar ω := by
  set v : ℝ := c_light / nr
  have hv : 0 < v := div_pos hc hnr
  have hvne : v ≠ 0 := ne_of_gt hv
  set R_half : ℝ := Real.sqrt ((U ^ 2 - ω0 ^ 2) / v ^ 2)
  have hR_half_pos : 0 < R_half := Real.sqrt_pos.mpr (div_pos (by nlinarith) (sq_pos_of_pos hv))
  set R_Λ : ℝ := 2 * R_half
  let W_U : ℝ → ℝ := fun ω => if U < ω then Wbar ω else 0
  have hWU_eq : ∫ p : ℝ × ℝ, W_U (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) =
      (2 * Real.pi / v ^ 2) * ∫ ω in Set.Ioi U, ω * Wbar ω := by
    rw [integral_2d_radial_dispersion ω0 c_light nr hω0 hc hnr W_U]
    have hv_eq : 2 * Real.pi * nr ^ 2 / c_light ^ 2 = 2 * Real.pi / v ^ 2 := by
      simp only [v]; field_simp [ne_of_gt hc, ne_of_gt hnr]
    rw [hv_eq]
    congr 1
    have hunion : Set.Ioi ω0 = Set.Ioc ω0 U ∪ Set.Ioi U :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hU_gt)).symm
    have hdisj : Disjoint (Set.Ioc ω0 U) (Set.Ioi U) := by
      rw [Set.disjoint_left]; intro x h1 h2; exact not_lt.mpr h1.2 h2
    have hzero_int : IntegrableOn (fun ω => ω * W_U ω) (Set.Ioc ω0 U) :=
      IntegrableOn.congr_fun (f := fun _ : ℝ => (0 : ℝ)) (g := fun ω => ω * W_U ω)
        integrableOn_zero (fun ω hω => by simp [W_U, not_lt.mpr hω.2]) measurableSet_Ioc
    have hhi_int : IntegrableOn (fun ω => ω * W_U ω) (Set.Ioi U) :=
      (hWbar_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hU_gt))).congr_fun
        (fun ω hω => by simp [W_U, Set.mem_Ioi.mp hω]) measurableSet_Ioi
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hzero_int hhi_int,
      setIntegral_eq_zero_of_forall_eq_zero (fun ω hω => by simp [W_U, not_lt.mpr hω.2]),
      zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω hω => by simp [W_U, Set.mem_Ioi.mp hω]
  have hWU_int : Integrable (fun p : ℝ × ℝ => W_U (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2))) := by
    refine h2d_int.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hopen : MeasurableSet {p : ℝ × ℝ | U < fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)} :=
        (isOpen_lt continuous_const (by unfold fpDispersion; fun_prop)).measurableSet
      have hEq : (fun p : ℝ × ℝ => W_U (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2))) =
          Set.indicator {p : ℝ × ℝ | U < fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)}
            (fun p => Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2))) := by
        ext p; simp [W_U, Set.indicator]
      rw [hEq]; exact h2d_int.aestronglyMeasurable.indicator hopen
    · simp only [W_U]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (hWbar_nn _ (fpDispersion_ge ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2) hω0 (by positivity)))]
      · rw [norm_zero]; exact hWbar_nn _ (fpDispersion_ge ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2) hω0 (by positivity))
  have hcell_U : ∀ q ∈ F,
      ∫ p in Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
             Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ)),
        Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) =
      ∫ p in Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
             Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ)),
        W_U (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) := by
    intro q hq
    refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p hp => ?_
    have hgt_R : R_Λ ^ 2 < h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2) := by
      have hlt := hF_gt q hq
      unfold fpDispersion at hlt
      have hsq : ω0 ^ 2 + v ^ 2 * R_Λ ^ 2 <
          ω0 ^ 2 + v ^ 2 * (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)) := by
        by_contra hle; push Not at hle
        exact not_le.mpr hlt (Real.sqrt_le_sqrt hle)
      nlinarith [sq_pos_of_pos hv]
    have hnorm_p : R_half ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
      have hx : h * ((q.1 + 1 : ℕ) : ℝ) ≤ p.1 + h := by push_cast; linarith [hp.1.1]
      have hy : h * ((q.2 + 1 : ℕ) : ℝ) ≤ p.2 + h := by push_cast; linarith [hp.2.1]
      have hp1_nn : 0 ≤ p.1 := le_trans (by positivity) hp.1.1
      have hp2_nn : 0 ≤ p.2 := le_trans (by positivity) hp.2.1
      have hsq_sum : h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2) ≤
          (p.1 + h) ^ 2 + (p.2 + h) ^ 2 := by
        have hs1 := pow_le_pow_left₀ (by positivity) hx 2
        have hs2 := pow_le_pow_left₀ (by positivity) hy 2
        have : (h * ((q.1 + 1 : ℕ) : ℝ)) ^ 2 + (h * ((q.2 + 1 : ℕ) : ℝ)) ^ 2 =
            h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2) := by ring
        linarith
      have htri : Real.sqrt ((p.1 + h) ^ 2 + (p.2 + h) ^ 2) ≤
          Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + 2 * h := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have h1 : p.1 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
          calc p.1 = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq hp1_nn).symm
            _ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])
        have h2 : p.2 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
          calc p.2 = Real.sqrt (p.2 ^ 2) := (Real.sqrt_sq hp2_nn).symm
            _ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])
        have hsq_rhs : (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + 2 * h) ^ 2 =
            (p.1 ^ 2 + p.2 ^ 2) + 4 * h * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + 4 * h ^ 2 := by
          rw [add_sq, Real.sq_sqrt (by positivity)]; ring
        nlinarith
      have hbig : 2 * R_half < Real.sqrt ((p.1 + h) ^ 2 + (p.2 + h) ^ 2) := by
        calc 2 * R_half = Real.sqrt (R_Λ ^ 2) := by
              simp only [R_Λ]; exact (Real.sqrt_sq (by linarith)).symm
          _ < Real.sqrt ((p.1 + h) ^ 2 + (p.2 + h) ^ 2) :=
              Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hgt_R hsq_sum)
      have hr_gt : R_half < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by linarith
      have hpow := pow_lt_pow_left₀ hr_gt (le_of_lt hR_half_pos) two_ne_zero
      have hsq_p : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
      linarith
    have hU_lt : U < fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2) := by
      unfold fpDispersion
      have hsq : R_half ^ 2 = (U ^ 2 - ω0 ^ 2) / v ^ 2 :=
        Real.sq_sqrt (div_nonneg (by nlinarith) (sq_nonneg v))
      have h1 : U ^ 2 < ω0 ^ 2 + v ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
        have := mul_lt_mul_of_pos_left hnorm_p (sq_pos_of_pos hv)
        rw [hsq, mul_div_cancel₀ _ (pow_ne_zero 2 hvne)] at this
        linarith
      calc U = Real.sqrt (U ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt (ω0 ^ 2 + v ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) h1
    simp [W_U, hU_lt]
  rw [← hWU_eq]
  calc
    ∑ q ∈ F, h ^ 2 * Wbar (fpDispersion ω0 c_light nr
        (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)))
        ≤ ∑ q ∈ F, ∫ p in
            Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
            Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ)),
            W_U (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) :=
          Finset.sum_le_sum fun q hq =>
            (quadrant_cell_le_2d ω0 c_light nr h hω0 hh_pos Wbar hWbar_anti h2d_int q).trans_eq (hcell_U q hq)
    _ = ∫ p in (⋃ q ∈ F,
          Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
          Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ))),
          W_U (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) :=
        (integral_biUnion_finset F (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)
          ((quadrant_cells_pairwiseDisjoint h hh_pos).subset (Set.subset_univ _))
          (fun _ _ => hWU_int.integrableOn)).symm
    _ ≤ ∫ p : ℝ × ℝ, W_U (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) :=
        setIntegral_le_integral hWU_int (ae_of_all _ fun p => by
          simp only [W_U]; split_ifs
          · exact hWbar_nn _ (fpDispersion_ge ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2) hω0 (by positivity))
          · exact le_refl 0)

/-- Helper: positive-quadrant summability of `Wbar(ω(h² ((q₁+1)² + (q₂+1)²)))`. -/
private lemma quadrant_summable
    (ω0 c_light nr h : ℝ) (hω0 : 0 < ω0) (hh_pos : 0 < h)
    (Wbar : ℝ → ℝ)
    (hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (h2d_int : Integrable (fun p : ℝ × ℝ => Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)))) :
    Summable (fun q : ℕ × ℕ =>
      Wbar (fpDispersion ω0 c_light nr
        (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)))) := by
  have hfin : ∀ F : Finset (ℕ × ℕ),
      ∑ q ∈ F, h ^ 2 * Wbar (fpDispersion ω0 c_light nr
        (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))) ≤
      ∫ p : ℝ × ℝ, Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) := by
    intro F
    calc
      ∑ q ∈ F, h ^ 2 * Wbar (fpDispersion ω0 c_light nr
          (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)))
          ≤ ∑ q ∈ F, ∫ p in
              Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
              Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ)),
              Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) :=
            Finset.sum_le_sum fun q _ =>
              quadrant_cell_le_2d ω0 c_light nr h hω0 hh_pos Wbar hWbar_anti h2d_int q
      _ = ∫ p in (⋃ q ∈ F,
            Set.Ico (h * (q.1 : ℝ)) (h * ((q.1 + 1 : ℕ) : ℝ)) ×ˢ
            Set.Ico (h * (q.2 : ℝ)) (h * ((q.2 + 1 : ℕ) : ℝ))),
            Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) :=
          (integral_biUnion_finset F (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)
            ((quadrant_cells_pairwiseDisjoint h hh_pos).subset (Set.subset_univ _))
            (fun _ _ => h2d_int.integrableOn)).symm
      _ ≤ ∫ p : ℝ × ℝ, Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) :=
          setIntegral_le_integral h2d_int (ae_of_all _ fun p =>
            hWbar_nn _ (fpDispersion_ge ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2) hω0 (by positivity)))
  have hfin2 : ∀ F : Finset (ℕ × ℕ),
      ∑ q ∈ F, Wbar (fpDispersion ω0 c_light nr
        (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))) ≤
      (h ^ 2)⁻¹ * ∫ p : ℝ × ℝ, Wbar (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) := by
    intro F
    have h1 := hfin F
    rw [← Finset.mul_sum] at h1
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hh_pos)).mpr h1
  exact summable_of_sum_le (fun q =>
    hWbar_nn _ (fpDispersion_ge ω0 c_light nr
      (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2)) hω0 (by positivity))) hfin2

/-- Uniform 2D lattice tail bound for radially non-increasing integrable envelope `Wbar`. -/
private lemma lattice_sum_tail_le
    (ω0 c_light nr : ℝ) (hω0 : 0 < ω0) (hc : 0 < c_light) (hnr : 0 < nr)
    (Wbar : ℝ → ℝ)
    (hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ Λ : ℝ, ω0 < Λ ∧
        (∫ ω in Set.Ioi Λ, ω * Wbar ω) < ε ∧
        ∃ h0 : ℝ, 0 < h0 ∧ ∀ h : ℝ, 0 < h → h < h0 →
          Summable (fun n : ℤ × ℤ =>
            Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))) ∧
          h ^ 2 * ∑' n : ℤ × ℤ,
            (if Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
              then Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))
              else 0) ≤ ε := by
  intro ε hε
  set v : ℝ := c_light / nr
  have hv : 0 < v := div_pos hc hnr
  have hvne : v ≠ 0 := ne_of_gt hv
  have h1d_int := integrableOn_Wbar_1d ω0 c_light nr hω0 hc hnr Wbar hWbar_nn hWbar_anti hWbar_int
  have h2d_int := integrable_Wbar_2d ω0 c_light nr hω0 hc hnr Wbar hWbar_nn hWbar_anti hWbar_int
  have htail_tendsto := tendsto_tail_integral_Wbar ω0 hω0 Wbar hWbar_nn hWbar_int
  set δ_tail : ℝ := min ε (ε / (1 + 8 * Real.pi / v ^ 2))
  have hδ_tail : 0 < δ_tail := lt_min hε (div_pos hε (by positivity))
  rw [Metric.tendsto_atTop] at htail_tendsto
  obtain ⟨U0, hU0⟩ := htail_tendsto (δ_tail / 2) (by linarith)
  set U : ℝ := max (ω0 + 1) U0
  have hU_gt : ω0 < U := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hU_tail : ∫ ω in Set.Ioi U, ω * Wbar ω < δ_tail / 2 := by
    have h := hU0 U (le_max_right _ _)
    have hnn : 0 ≤ ∫ ω in Set.Ioi U, ω * Wbar ω :=
      setIntegral_nonneg measurableSet_Ioi fun ω hω =>
        mul_nonneg (by linarith [Set.mem_Ioi.mp hω]) (hWbar_nn ω (by linarith [Set.mem_Ioi.mp hω]))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  set R_half : ℝ := Real.sqrt ((U ^ 2 - ω0 ^ 2) / v ^ 2)
  have hR_half_pos : 0 < R_half := Real.sqrt_pos.mpr (div_pos (by nlinarith) (sq_pos_of_pos hv))
  set R_Λ : ℝ := 2 * R_half
  set Λ : ℝ := fpDispersion ω0 c_light nr (R_Λ ^ 2)
  have hΛ_ge_U : U ≤ Λ := by
    have h1 : U ^ 2 ≤ ω0 ^ 2 + v ^ 2 * R_Λ ^ 2 := by
      have hsq : R_half ^ 2 = (U ^ 2 - ω0 ^ 2) / v ^ 2 :=
        Real.sq_sqrt (div_nonneg (by nlinarith) (sq_nonneg v))
      have hR2 : R_Λ ^ 2 = 4 * R_half ^ 2 := by simp only [R_Λ]; ring
      rw [hR2, hsq]
      have hmul : v ^ 2 * (4 * ((U ^ 2 - ω0 ^ 2) / v ^ 2)) = 4 * (U ^ 2 - ω0 ^ 2) := by
        field_simp [hvne]
      rw [hmul]; nlinarith
    calc U = Real.sqrt (U ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (ω0 ^ 2 + v ^ 2 * R_Λ ^ 2) := Real.sqrt_le_sqrt h1
  have hΛ_gt : ω0 < Λ := lt_of_lt_of_le hU_gt hΛ_ge_U
  have hΛ_tail : ∫ ω in Set.Ioi Λ, ω * Wbar ω < ε := by
    have hle : ∫ ω in Set.Ioi Λ, ω * Wbar ω ≤ ∫ ω in Set.Ioi U, ω * Wbar ω := by
      refine setIntegral_mono_set (hWbar_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hU_gt))) ?_
        (Eventually.of_forall (Set.Ioi_subset_Ioi hΛ_ge_U))
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω =>
        mul_nonneg (by linarith [Set.mem_Ioi.mp hω]) (hWbar_nn ω (by linarith [Set.mem_Ioi.mp hω]))
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hU_tail
      (by linarith [min_le_left ε (ε / (1 + 8 * Real.pi / v ^ 2))]))
  refine ⟨Λ, hΛ_gt, hΛ_tail, ?_⟩
  set I1d : ℝ := ∫ t in Set.Ioi (0 : ℝ), Wbar (fpDispersion ω0 c_light nr (t ^ 2))
  have hI1d_nn : 0 ≤ I1d := setIntegral_nonneg measurableSet_Ioi fun t _ =>
    hWbar_nn _ (fpDispersion_ge ω0 c_light nr (t ^ 2) hω0 (sq_nonneg t))
  set h0 : ℝ := min (R_half / 2) (ε / (2 * (4 * I1d + 1)))
  have hh0 : 0 < h0 := lt_min (by linarith) (div_pos hε (by positivity))
  refine ⟨h0, hh0, fun h hh_pos hh_lt => ?_⟩
  have hh_R : h < R_half / 2 := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have haxis_sum := axis_sum_le_1d ω0 c_light nr h hω0 hh_pos Wbar hWbar_nn hWbar_anti h1d_int
  have hquad_summ := quadrant_summable ω0 c_light nr h hω0 hh_pos Wbar hWbar_nn hWbar_anti h2d_int
  have hfull_summ := lattice_full_summable ω0 c_light nr h hω0 hh_pos Wbar hWbar_nn haxis_sum.1 hquad_summ
  refine ⟨hfull_summ, ?_⟩
  let f_tail : ℤ × ℤ → ℝ := fun n =>
    if Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
    then Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))
    else 0
  have hft_nn : ∀ n, 0 ≤ f_tail n := fun n => by
    simp only [f_tail]; split_ifs
    · exact hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))
    · exact le_refl 0
  have hft_summ : Summable f_tail :=
    Summable.of_nonneg_of_le hft_nn (fun n => by
      simp only [f_tail]; split_ifs
      · exact le_refl _
      · exact hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))) hfull_summ
  rw [← tsum_mul_left]
  refine (hft_summ.mul_left (h ^ 2)).tsum_le_of_sum_le fun F => ?_
  let SxP : Finset (ℤ × ℤ) := F.filter fun n => 0 < n.1 ∧ n.2 = 0
  let SxN : Finset (ℤ × ℤ) := F.filter fun n => n.1 < 0 ∧ n.2 = 0
  let SyP : Finset (ℤ × ℤ) := F.filter fun n => n.1 = 0 ∧ 0 < n.2
  let SyN : Finset (ℤ × ℤ) := F.filter fun n => n.1 = 0 ∧ n.2 < 0
  let QPP : Finset (ℤ × ℤ) := F.filter fun n =>
    0 < n.1 ∧ 0 < n.2 ∧ Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
  let QPN : Finset (ℤ × ℤ) := F.filter fun n =>
    0 < n.1 ∧ n.2 < 0 ∧ Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
  let QNP : Finset (ℤ × ℤ) := F.filter fun n =>
    n.1 < 0 ∧ 0 < n.2 ∧ Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
  let QNN : Finset (ℤ × ℤ) := F.filter fun n =>
    n.1 < 0 ∧ n.2 < 0 ∧ Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
  have hzero_orig : f_tail (0, 0) = 0 := by
    simp only [f_tail, Int.cast_zero, zero_pow two_ne_zero, add_zero, mul_zero, fpDispersion,
      Real.sqrt_sq (le_of_lt hω0), not_lt.mpr (le_of_lt hΛ_gt), ↓reduceIte]
  have hsum_le : ∑ n ∈ F, h ^ 2 * f_tail n ≤
      (∑ n ∈ SxP, h ^ 2 * f_tail n) + (∑ n ∈ SxN, h ^ 2 * f_tail n) +
      (∑ n ∈ SyP, h ^ 2 * f_tail n) + (∑ n ∈ SyN, h ^ 2 * f_tail n) +
      (∑ n ∈ QPP, h ^ 2 * f_tail n) + (∑ n ∈ QPN, h ^ 2 * f_tail n) +
      (∑ n ∈ QNP, h ^ 2 * f_tail n) + (∑ n ∈ QNN, h ^ 2 * f_tail n) := by
    have hsplit := finset_sum_z2_split (fun n => h ^ 2 * f_tail n) F
    have hS0_zero : ∑ n ∈ F.filter (fun n => n.1 = 0 ∧ n.2 = 0), h ^ 2 * f_tail n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have h' := (Finset.mem_filter.mp hn).2
        have h0 : n = (0, 0) := Prod.ext h'.1 h'.2
        rw [h0, hzero_orig, mul_zero]
    have hq_eq : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P],
        ∑ n ∈ F.filter P, h ^ 2 * f_tail n =
        ∑ n ∈ F.filter (fun n => P n ∧ Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))),
          h ^ 2 * f_tail n := by
      intro P _
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hP : P n
      · by_cases hL : Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
        · simp [hP, hL]
        · simp [hP, hL, f_tail]
      · simp [hP]
    have hQPP : ∑ n ∈ F.filter (fun n => 0 < n.1 ∧ 0 < n.2), h ^ 2 * f_tail n =
        ∑ n ∈ QPP, h ^ 2 * f_tail n := by
      rw [hq_eq]; simp only [QPP, and_assoc]
    have hQPN : ∑ n ∈ F.filter (fun n => 0 < n.1 ∧ n.2 < 0), h ^ 2 * f_tail n =
        ∑ n ∈ QPN, h ^ 2 * f_tail n := by
      rw [hq_eq]; simp only [QPN, and_assoc]
    have hQNP : ∑ n ∈ F.filter (fun n => n.1 < 0 ∧ 0 < n.2), h ^ 2 * f_tail n =
        ∑ n ∈ QNP, h ^ 2 * f_tail n := by
      rw [hq_eq]; simp only [QNP, and_assoc]
    have hQNN : ∑ n ∈ F.filter (fun n => n.1 < 0 ∧ n.2 < 0), h ^ 2 * f_tail n =
        ∑ n ∈ QNN, h ^ 2 * f_tail n := by
      rw [hq_eq]; simp only [QNN, and_assoc]
    rw [hsplit, hS0_zero, zero_add, hQPP, hQPN, hQNP, hQNN]
  have hax_bound : ∀ (T : Finset (ℤ × ℤ)) (emb : ℤ × ℤ → ℕ),
      Set.InjOn emb (T : Set (ℤ × ℤ)) →
      (∀ n ∈ T, f_tail n ≤ Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((emb n + 1 : ℕ) : ℝ) ^ 2))) →
      ∑ n ∈ T, h ^ 2 * f_tail n ≤ h * I1d := by
    intro T emb hinj hle
    calc
      ∑ n ∈ T, h ^ 2 * f_tail n
          ≤ ∑ n ∈ T, h ^ 2 * Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((emb n + 1 : ℕ) : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hle n hn) (sq_nonneg h)
      _ = h * (h * ∑ n ∈ T, Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((emb n + 1 : ℕ) : ℝ) ^ 2))) := by
            rw [← Finset.mul_sum]; ring
      _ = h * (h * ∑ m ∈ T.image emb, Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))) := by
            rw [Finset.sum_image hinj]
      _ ≤ h * (h * ∑' m : ℕ, Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (haxis_sum.1.sum_le_tsum _ fun m _ =>
                hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) hω0 (by positivity)))
              (le_of_lt hh_pos)) (le_of_lt hh_pos)
      _ ≤ h * I1d := mul_le_mul_of_nonneg_left haxis_sum.2 (le_of_lt hh_pos)
  have hqd_bound : ∀ (T : Finset (ℤ × ℤ)) (emb : ℤ × ℤ → ℕ × ℕ),
      Set.InjOn emb (T : Set (ℤ × ℤ)) →
      (∀ n ∈ T, Λ < fpDispersion ω0 c_light nr
          (h ^ 2 * ((((emb n).1 + 1 : ℕ) : ℝ) ^ 2 + (((emb n).2 + 1 : ℕ) : ℝ) ^ 2)) ∧
        f_tail n = Wbar (fpDispersion ω0 c_light nr
          (h ^ 2 * ((((emb n).1 + 1 : ℕ) : ℝ) ^ 2 + (((emb n).2 + 1 : ℕ) : ℝ) ^ 2)))) →
      ∑ n ∈ T, h ^ 2 * f_tail n ≤ (2 * Real.pi / v ^ 2) * ∫ ω in Set.Ioi U, ω * Wbar ω := by
    intro T emb hinj hspec
    have hEq : ∑ n ∈ T, h ^ 2 * f_tail n =
        ∑ q ∈ T.image emb, h ^ 2 * Wbar (fpDispersion ω0 c_light nr
          (h ^ 2 * (((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2))) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun n hn => by rw [(hspec n hn).2]
    rw [hEq]
    refine quadrant_tail_sum_le ω0 c_light nr U h hω0 hc hnr hU_gt hh_pos Wbar hWbar_nn hWbar_anti
      hWbar_int h2d_int hh_R (T.image emb) fun q hq => ?_
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    exact (hspec n hn).1
  have hax_le_W : ∀ n : ℤ × ℤ, f_tail n ≤
      Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) := fun n => by
    simp only [f_tail]; split_ifs
    · exact le_refl _
    · exact hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))
  have ha1 := hax_bound SxP (fun n => (n.1 - 1).toNat)
    (fun a ha b hb hEq => by dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hcast : (((n.1 - 1).toNat + 1 : ℕ) : ℝ) = (n.1 : ℝ) := by
        have : ((n.1 - 1).toNat + 1 : ℤ) = n.1 := by omega
        exact_mod_cast this
      have hw := hax_le_W n
      rw [h'.2, Int.cast_zero, zero_pow two_ne_zero, add_zero] at hw
      rwa [hcast])
  have ha2 := hax_bound SxN (fun n => (-n.1 - 1).toNat)
    (fun a ha b hb hEq => by dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hcast : (((-n.1 - 1).toNat + 1 : ℕ) : ℝ) = -(n.1 : ℝ) := by
        have : ((-n.1 - 1).toNat + 1 : ℤ) = -n.1 := by omega
        exact_mod_cast this
      have hw := hax_le_W n
      rw [h'.2, Int.cast_zero, zero_pow two_ne_zero, add_zero] at hw
      rwa [hcast, neg_sq])
  have ha3 := hax_bound SyP (fun n => (n.2 - 1).toNat)
    (fun a ha b hb hEq => by dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hcast : (((n.2 - 1).toNat + 1 : ℕ) : ℝ) = (n.2 : ℝ) := by
        have : ((n.2 - 1).toNat + 1 : ℤ) = n.2 := by omega
        exact_mod_cast this
      have hw := hax_le_W n
      rw [h'.1, Int.cast_zero, zero_pow two_ne_zero, zero_add] at hw
      rwa [hcast])
  have ha4 := hax_bound SyN (fun n => (-n.2 - 1).toNat)
    (fun a ha b hb hEq => by dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hcast : (((-n.2 - 1).toNat + 1 : ℕ) : ℝ) = -(n.2 : ℝ) := by
        have : ((-n.2 - 1).toNat + 1 : ℤ) = -n.2 := by omega
        exact_mod_cast this
      have hw := hax_le_W n
      rw [h'.1, Int.cast_zero, zero_pow two_ne_zero, zero_add] at hw
      rwa [hcast, neg_sq])
  have hq1 := hqd_bound QPP (fun n => ((n.1 - 1).toNat, (n.2 - 1).toNat))
    (fun a ha b hb hEq => by
      dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congr_arg Prod.fst hEq; have h2 := congr_arg Prod.snd hEq; dsimp only at h1 h2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hc1 : (((n.1 - 1).toNat + 1 : ℕ) : ℝ) = (n.1 : ℝ) := by
        have : ((n.1 - 1).toNat + 1 : ℤ) = n.1 := by omega
        exact_mod_cast this
      have hc2 : (((n.2 - 1).toNat + 1 : ℕ) : ℝ) = (n.2 : ℝ) := by
        have : ((n.2 - 1).toNat + 1 : ℤ) = n.2 := by omega
        exact_mod_cast this
      dsimp only
      rw [hc1, hc2]
      exact ⟨h'.2.2, by simp only [f_tail, h'.2.2, ↓reduceIte]⟩)
  have hq2 := hqd_bound QPN (fun n => ((n.1 - 1).toNat, (-n.2 - 1).toNat))
    (fun a ha b hb hEq => by
      dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congr_arg Prod.fst hEq; have h2 := congr_arg Prod.snd hEq; dsimp only at h1 h2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hc1 : (((n.1 - 1).toNat + 1 : ℕ) : ℝ) = (n.1 : ℝ) := by
        have : ((n.1 - 1).toNat + 1 : ℤ) = n.1 := by omega
        exact_mod_cast this
      have hc2 : (((-n.2 - 1).toNat + 1 : ℕ) : ℝ) = -(n.2 : ℝ) := by
        have : ((-n.2 - 1).toNat + 1 : ℤ) = -n.2 := by omega
        exact_mod_cast this
      dsimp only
      rw [hc1, hc2, neg_sq]
      exact ⟨h'.2.2, by simp only [f_tail, h'.2.2, ↓reduceIte]⟩)
  have hq3 := hqd_bound QNP (fun n => ((-n.1 - 1).toNat, (n.2 - 1).toNat))
    (fun a ha b hb hEq => by
      dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congr_arg Prod.fst hEq; have h2 := congr_arg Prod.snd hEq; dsimp only at h1 h2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hc1 : (((-n.1 - 1).toNat + 1 : ℕ) : ℝ) = -(n.1 : ℝ) := by
        have : ((-n.1 - 1).toNat + 1 : ℤ) = -n.1 := by omega
        exact_mod_cast this
      have hc2 : (((n.2 - 1).toNat + 1 : ℕ) : ℝ) = (n.2 : ℝ) := by
        have : ((n.2 - 1).toNat + 1 : ℤ) = n.2 := by omega
        exact_mod_cast this
      dsimp only
      rw [hc1, hc2, neg_sq]
      exact ⟨h'.2.2, by simp only [f_tail, h'.2.2, ↓reduceIte]⟩)
  have hq4 := hqd_bound QNN (fun n => ((-n.1 - 1).toNat, (-n.2 - 1).toNat))
    (fun a ha b hb hEq => by
      dsimp only at hEq; have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congr_arg Prod.fst hEq; have h2 := congr_arg Prod.snd hEq; dsimp only at h1 h2; ext <;> omega)
    (fun n hn => by
      have h' := (Finset.mem_filter.mp hn).2
      have hc1 : (((-n.1 - 1).toNat + 1 : ℕ) : ℝ) = -(n.1 : ℝ) := by
        have : ((-n.1 - 1).toNat + 1 : ℤ) = -n.1 := by omega
        exact_mod_cast this
      have hc2 : (((-n.2 - 1).toNat + 1 : ℕ) : ℝ) = -(n.2 : ℝ) := by
        have : ((-n.2 - 1).toNat + 1 : ℤ) = -n.2 := by omega
        exact_mod_cast this
      dsimp only
      rw [hc1, hc2, neg_sq, neg_sq]
      exact ⟨h'.2.2, by simp only [f_tail, h'.2.2, ↓reduceIte]⟩)
  have hax_tot : 4 * (h * I1d) ≤ ε / 2 := by
    have hh_e : h < ε / (2 * (4 * I1d + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (4 * I1d + 1))).mp hh_e
    nlinarith
  have hqd_tot : 4 * ((2 * Real.pi / v ^ 2) * ∫ ω in Set.Ioi U, ω * Wbar ω) ≤ ε / 2 := by
    have hδ_le : δ_tail ≤ ε / (1 + 8 * Real.pi / v ^ 2) := min_le_right _ _
    have h42 : 4 * ((2 * Real.pi / v ^ 2) * ∫ ω in Set.Ioi U, ω * Wbar ω) =
        (8 * Real.pi / v ^ 2) * ∫ ω in Set.Ioi U, ω * Wbar ω := by ring
    have h1 : (8 * Real.pi / v ^ 2) * ∫ ω in Set.Ioi U, ω * Wbar ω ≤
        (8 * Real.pi / v ^ 2) * (δ_tail / 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hU_tail) (by positivity)
    have h2 : (8 * Real.pi / v ^ 2) * (δ_tail / 2) ≤ ε / 2 := by
      have hfrac : (8 * Real.pi / v ^ 2) * (ε / (1 + 8 * Real.pi / v ^ 2)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 1 + 8 * Real.pi / v ^ 2)]
        nlinarith
      nlinarith
    linarith
  linarith

/-- Helper: a bounded Riemann-integrable weight `W ≤ Wbar` gives integrable `ω ↦ ω * W ω` on `(ω0, ∞)`. -/
private lemma integrableOn_mul_W_of_riemann
    (ω0 : ℝ) (hω0 : 0 < ω0)
    (W Wbar : ℝ → ℝ)
    (hW_bounds : ∀ ω : ℝ, ω0 ≤ ω → 0 ≤ W ω ∧ W ω ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0))
    (hW_riem : ∀ Λ : ℝ, ω0 < Λ → IsRiemannIntegrableOn W ω0 Λ) :
    IntegrableOn (fun ω : ℝ => ω * W ω) (Set.Ioi ω0) := by
  have hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω := fun ω hω =>
    le_trans (hW_bounds ω hω).1 (hW_bounds ω hω).2
  refine hWbar_int.mono' ?_ ?_
  · have hmeas_n : ∀ m : ℕ, AEStronglyMeasurable (fun ω : ℝ => ω * W ω)
        (volume.restrict (Set.Ioc ω0 (ω0 + (m + 1 : ℕ)))) := by
      intro m
      have hΛ : ω0 < ω0 + ((m + 1 : ℕ) : ℝ) := by
        linarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity]
      have hseq : ∀ k : ℕ, ∃ g_lo g_hi : ℝ → ℝ,
          ContinuousOn g_lo (Set.Icc ω0 (ω0 + (m + 1 : ℕ))) ∧
          ContinuousOn g_hi (Set.Icc ω0 (ω0 + (m + 1 : ℕ))) ∧
          (∀ x ∈ Set.Icc ω0 (ω0 + (m + 1 : ℕ)), g_lo x ≤ W x ∧ W x ≤ g_hi x) ∧
          (∫ x in ω0..(ω0 + (m + 1 : ℕ)), (g_hi x - g_lo x)) < ((k + 1 : ℕ) : ℝ)⁻¹ :=
        fun k => hW_riem (ω0 + (m + 1 : ℕ)) hΛ ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
      choose g_lo g_hi hlo_c hhi_c hbrack hgap using hseq
      let cl : ℝ → ℝ := fun x => max ω0 (min (ω0 + (m + 1 : ℕ)) x)
      have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
      have hcl_mem : ∀ x, cl x ∈ Set.Icc ω0 (ω0 + (m + 1 : ℕ)) := fun x =>
        ⟨le_max_left _ _, max_le (le_of_lt hΛ) (min_le_left _ _)⟩
      have hcl_id : ∀ x ∈ Set.Icc ω0 (ω0 + (m + 1 : ℕ)), cl x = x := fun x hx => by
        simp only [cl, min_eq_right hx.2, max_eq_right hx.1]
      let u_lo : ℝ → ℝ := fun x => ⨆ k : ℕ, max (0 : ℝ) (g_lo k (cl x))
      let u_hi : ℝ → ℝ := fun x => ⨅ k : ℕ, min (Wbar ω0) (g_hi k (cl x))
      have hlo_meas : ∀ k, Measurable (fun x => max (0 : ℝ) (g_lo k (cl x))) := fun k =>
        (continuous_const.max ((hlo_c k).comp_continuous hcl_cont hcl_mem)).measurable
      have hhi_meas : ∀ k, Measurable (fun x => min (Wbar ω0) (g_hi k (cl x))) := fun k =>
        (continuous_const.min ((hhi_c k).comp_continuous hcl_cont hcl_mem)).measurable
      have hu_lo_meas : AEStronglyMeasurable u_lo (volume.restrict (Set.Ioc ω0 (ω0 + (m + 1 : ℕ)))) :=
        (Measurable.iSup hlo_meas).aestronglyMeasurable
      have hu_hi_meas : AEStronglyMeasurable u_hi (volume.restrict (Set.Ioc ω0 (ω0 + (m + 1 : ℕ)))) :=
        (Measurable.iInf hhi_meas).aestronglyMeasurable
      have hbounds : ∀ x ∈ Set.Ioc ω0 (ω0 + (m + 1 : ℕ)),
          u_lo x ≤ W x ∧ W x ≤ u_hi x ∧ 0 ≤ u_lo x ∧ u_hi x ≤ Wbar ω0 := by
        intro x hx
        have hxIcc : x ∈ Set.Icc ω0 (ω0 + (m + 1 : ℕ)) := Set.Ioc_subset_Icc_self hx
        have hWx_nn : 0 ≤ W x := (hW_bounds x hxIcc.1).1
        have hWx_le : W x ≤ Wbar ω0 :=
          (hW_bounds x hxIcc.1).2.trans (hWbar_anti (le_refl ω0) hxIcc.1 hxIcc.1)
        have h1 : u_lo x ≤ W x := ciSup_le fun k => by
          rw [hcl_id x hxIcc]; exact max_le hWx_nn (hbrack k x hxIcc).1
        have h2 : W x ≤ u_hi x := le_ciInf fun k => by
          rw [hcl_id x hxIcc]; exact le_min hWx_le (hbrack k x hxIcc).2
        have h3 : 0 ≤ u_lo x := le_ciSup_of_le
          ⟨W x, by rintro _ ⟨k, rfl⟩; rw [hcl_id x hxIcc]; exact max_le hWx_nn (hbrack k x hxIcc).1⟩
          0 (le_max_left _ _)
        have h4 : u_hi x ≤ Wbar ω0 := ciInf_le_of_le
          ⟨0, by rintro _ ⟨k, rfl⟩; rw [hcl_id x hxIcc]; exact le_min (hWbar_nn ω0 (le_refl _)) (le_trans hWx_nn (hbrack k x hxIcc).2)⟩
          0 (min_le_left _ _)
        exact ⟨h1, h2, h3, h4⟩
      have hint_u : IntegrableOn (fun x => u_hi x - u_lo x) (Set.Ioc ω0 (ω0 + (m + 1 : ℕ))) := by
        refine (integrableOn_const (C := Wbar ω0) (by simp [Real.volume_Ioc])).mono'
          (hu_hi_meas.sub hu_lo_meas) ?_
        exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
          have hb := hbounds x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
      have hdiff_zero : ∫ x in Set.Ioc ω0 (ω0 + (m + 1 : ℕ)), (u_hi x - u_lo x) = 0 := by
        have hnn : 0 ≤ ∫ x in Set.Ioc ω0 (ω0 + (m + 1 : ℕ)), (u_hi x - u_lo x) :=
          setIntegral_nonneg measurableSet_Ioc fun x hx => by have hb := hbounds x hx; linarith
        refine le_antisymm ?_ hnn
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        rw [zero_add]
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        have hle_k : ∫ x in Set.Ioc ω0 (ω0 + (m + 1 : ℕ)), (u_hi x - u_lo x) ≤
            ∫ x in Set.Ioc ω0 (ω0 + (m + 1 : ℕ)), (g_hi k x - g_lo k x) := by
          have hint_g : IntegrableOn (fun x => g_hi k x - g_lo k x) (Set.Ioc ω0 (ω0 + (m + 1 : ℕ))) :=
            ((hhi_c k).sub (hlo_c k)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          refine setIntegral_mono_on hint_u hint_g measurableSet_Ioc fun x hx => ?_
          have hxIcc := Set.Ioc_subset_Icc_self hx
          have hWx_nn := (hW_bounds x hxIcc.1).1
          have hhi_le : u_hi x ≤ g_hi k x := by
            have hb_lo : BddBelow (Set.range fun j : ℕ => min (Wbar ω0) (g_hi j (cl x))) :=
              ⟨0, by rintro _ ⟨j, rfl⟩; rw [hcl_id x hxIcc]; exact le_min (hWbar_nn ω0 (le_refl _)) (le_trans hWx_nn (hbrack j x hxIcc).2)⟩
            calc u_hi x ≤ min (Wbar ω0) (g_hi k (cl x)) := ciInf_le hb_lo k
              _ ≤ g_hi k (cl x) := min_le_right _ _
              _ = g_hi k x := by rw [hcl_id x hxIcc]
          have hlo_ge : g_lo k x ≤ u_lo x := by
            have hb_hi : BddAbove (Set.range fun j : ℕ => max (0 : ℝ) (g_lo j (cl x))) :=
              ⟨W x, by rintro _ ⟨j, rfl⟩; rw [hcl_id x hxIcc]; exact max_le hWx_nn (hbrack j x hxIcc).1⟩
            calc g_lo k x = g_lo k (cl x) := by rw [hcl_id x hxIcc]
              _ ≤ max (0 : ℝ) (g_lo k (cl x)) := le_max_right _ _
              _ ≤ u_lo x := le_ciSup hb_hi k
          linarith
        have hgap_k := hgap k
        rw [intervalIntegral.integral_of_le (le_of_lt hΛ)] at hgap_k
        have h1 : ((k + 1 : ℕ) : ℝ)⁻¹ = 1 / ((k : ℝ) + 1) := by push_cast; rw [one_div]
        linarith
      have hae_eq : ∀ᵐ x ∂(volume.restrict (Set.Ioc ω0 (ω0 + (m + 1 : ℕ)))), u_lo x = W x := by
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
            have hb := hbounds x hx
            show (0 : ℝ) ≤ u_hi x - u_lo x
            linarith)
          hint_u).mp hdiff_zero
        filter_upwards [hae0, ae_restrict_mem measurableSet_Ioc] with x hx0 hx
        have hb := hbounds x hx
        simp only [Pi.zero_apply] at hx0
        linarith
      exact continuous_id.aestronglyMeasurable.mul (hu_lo_meas.congr hae_eq)
    have hunion : Set.Ioi ω0 = ⋃ m : ℕ, Set.Ioc ω0 (ω0 + (m + 1 : ℕ)) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hx; obtain ⟨m, hm⟩ := exists_nat_gt (x - ω0); exact ⟨m, hx, by push_cast; linarith⟩
      · rintro ⟨m, hx, _⟩; exact hx
    rw [hunion]
    exact aestronglyMeasurable_iUnion_iff.mpr hmeas_n
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω => ?_
    have hω_le : ω0 ≤ ω := le_of_lt hω
    have hω_pos : 0 < ω := lt_trans hω0 hω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hω_pos) (hW_bounds ω hω_le).1)]
    exact mul_le_mul_of_nonneg_left (hW_bounds ω hω_le).2 (le_of_lt hω_pos)

/-- Helper: lower continuous ramp approximation gap bound on `(ω0, ∞)`. -/
private lemma integral_gap_lo_le
    (ω0 Λ η δ_riem ε1 : ℝ) (hω0 : 0 < ω0) (hΛ_gt : ω0 < Λ) (hη_pos : 0 < η)
    (hη_le : η ≤ (Λ - ω0) / 2)
    (W Wbar g_lo g_hi : ℝ → ℝ)
    (hW_bounds : ∀ ω : ℝ, ω0 ≤ ω → 0 ≤ W ω ∧ W ω ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0))
    (hW_int : IntegrableOn (fun ω : ℝ => ω * W ω) (Set.Ioi ω0))
    (hΛ_tail_int : (∫ ω in Set.Ioi Λ, ω * Wbar ω) < ε1)
    (hlo_c : ContinuousOn g_lo (Set.Icc ω0 (Λ + 1)))
    (hhi_c : ContinuousOn g_hi (Set.Icc ω0 (Λ + 1)))
    (hbrack : ∀ x ∈ Set.Icc ω0 (Λ + 1), g_lo x ≤ W x ∧ W x ≤ g_hi x)
    (hgap : (∫ x in ω0..(Λ + 1), (g_hi x - g_lo x)) < δ_riem) :
    let clamp_ω : ℝ → ℝ := fun ω => max ω0 (min (Λ + 1) ω)
    let χ_lo : ℝ → ℝ := fun ω => max 0 (min 1 ((Λ - ω) / η))
    let f_lo : ℝ → ℝ := fun ω => max 0 (min (Wbar ω0) (g_lo (clamp_ω ω))) * χ_lo ω
    (∫ ω in Set.Ioi ω0, ω * W ω) - (∫ ω in Set.Ioi ω0, ω * f_lo ω) ≤
      (Λ + 1) * δ_riem + (Λ + 1) * (Wbar ω0 + 1) * η + ε1 := by
  dsimp only
  have hΛ1_gt : ω0 < Λ + 1 := by linarith
  set M_W : ℝ := Wbar ω0 + 1
  let clamp_ω : ℝ → ℝ := fun ω => max ω0 (min (Λ + 1) ω)
  have hclamp_cont : Continuous clamp_ω := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ ω, clamp_ω ω ∈ Set.Icc ω0 (Λ + 1) := fun ω =>
    ⟨le_max_left _ _, max_le (le_of_lt hΛ1_gt) (min_le_left _ _)⟩
  have hclamp_id : ∀ ω ∈ Set.Icc ω0 (Λ + 1), clamp_ω ω = ω := fun ω hω => by
    simp only [clamp_ω, min_eq_right hω.2, max_eq_right hω.1]
  let χ_lo : ℝ → ℝ := fun ω => max 0 (min 1 ((Λ - ω) / η))
  let f_lo : ℝ → ℝ := fun ω => max 0 (min (Wbar ω0) (g_lo (clamp_ω ω))) * χ_lo ω
  have hflo_cont : Continuous f_lo :=
    (continuous_const.max (continuous_const.min (hlo_c.comp_continuous hclamp_cont hclamp_mem))).mul
      (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const η)))
  have hflo_le_W : ∀ ω, ω0 ≤ ω → f_lo ω ≤ W ω := by
    intro ω hω
    by_cases hle : ω ≤ Λ
    · have hIcc : ω ∈ Set.Icc ω0 (Λ + 1) := ⟨hω, by linarith⟩
      have hχ_le1 : χ_lo ω ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hg_le : max 0 (min (Wbar ω0) (g_lo (clamp_ω ω))) ≤ W ω := by
        rw [hclamp_id ω hIcc]
        exact max_le (hW_bounds ω hω).1 ((min_le_right _ _).trans (hbrack ω hIcc).1)
      exact (mul_le_mul_of_nonneg_left hχ_le1 (le_max_left _ _)).trans (by simpa using hg_le)
    · have hneg : (Λ - ω) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη_pos)
      have hχ0 : χ_lo ω = 0 := by
        simp only [χ_lo, min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg]
      simp only [f_lo, hχ0, mul_zero]; exact (hW_bounds ω hω).1
  have hflo_int : IntegrableOn (fun ω => ω * f_lo ω) (Set.Ioi ω0) := by
    refine hW_int.mono' (continuous_id.mul hflo_cont).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω => ?_
    have hnn : 0 ≤ ω * f_lo ω := mul_nonneg (by linarith [Set.mem_Ioi.mp hω])
      (mul_nonneg (le_max_left _ _) (le_max_left _ _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hflo_le_W ω (le_of_lt hω)) (by linarith [Set.mem_Ioi.mp hω])
  have hd_int : IntegrableOn (fun ω => ω * (W ω - f_lo ω)) (Set.Ioi ω0) :=
    IntegrableOn.congr_fun (hW_int.sub hflo_int) (fun ω _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hdiff_split : (∫ ω in Set.Ioi ω0, ω * W ω) - (∫ ω in Set.Ioi ω0, ω * f_lo ω) =
      ∫ ω in Set.Ioi ω0, ω * (W ω - f_lo ω) := by
    rw [← integral_sub hW_int hflo_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω _ => by ring
  have h1 : ∫ ω in Set.Ioi ω0, ω * (W ω - f_lo ω) =
      (∫ ω in Set.Ioc ω0 (Λ - η), ω * (W ω - f_lo ω)) +
      (∫ ω in Set.Ioc (Λ - η) Λ, ω * (W ω - f_lo ω)) +
      (∫ ω in Set.Ioi Λ, ω * (W ω - f_lo ω)) := by
    have hU1 : Set.Ioi ω0 = Set.Ioc ω0 Λ ∪ Set.Ioi Λ := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hΛ_gt)).symm
    have hU2 : Set.Ioc ω0 Λ = Set.Ioc ω0 (Λ - η) ∪ Set.Ioc (Λ - η) Λ :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hd1 : Disjoint (Set.Ioc ω0 Λ) (Set.Ioi Λ) := by
      rw [Set.disjoint_left]; intro x h1 h2; exact not_lt.mpr h1.2 h2
    have hd2 : Disjoint (Set.Ioc ω0 (Λ - η)) (Set.Ioc (Λ - η) Λ) := by
      rw [Set.disjoint_left]; intro x h1 h2; exact not_lt.mpr h1.2 h2.1
    rw [hU1, setIntegral_union hd1 measurableSet_Ioi
      (hd_int.mono_set Set.Ioc_subset_Ioi_self)
      (hd_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hΛ_gt))),
      hU2, setIntegral_union hd2 measurableSet_Ioc
      (hd_int.mono_set Set.Ioc_subset_Ioi_self)
      (hd_int.mono_set fun x hx => lt_trans (by linarith) hx.1)]
  have hp1 : ∫ ω in Set.Ioc ω0 (Λ - η), ω * (W ω - f_lo ω) ≤ (Λ + 1) * δ_riem := by
    have hg_int : IntegrableOn (fun ω => (Λ + 1) * (g_hi ω - g_lo ω)) (Set.Ioc ω0 (Λ + 1)) :=
      ((hhi_c.sub hlo_c).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul (Λ + 1)
    calc
      ∫ ω in Set.Ioc ω0 (Λ - η), ω * (W ω - f_lo ω)
          ≤ ∫ ω in Set.Ioc ω0 (Λ - η), (Λ + 1) * (g_hi ω - g_lo ω) := by
            refine setIntegral_mono_on (hd_int.mono_set Set.Ioc_subset_Ioi_self)
              (hg_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith))) measurableSet_Ioc fun ω hω => ?_
            have hIcc : ω ∈ Set.Icc ω0 (Λ + 1) := ⟨le_of_lt hω.1, by linarith [hω.2]⟩
            have hχ1 : χ_lo ω = 1 := by
              have : 1 ≤ (Λ - ω) / η := by rw [one_le_div hη_pos]; linarith [hω.2]
              simp only [χ_lo, min_eq_left this, max_eq_right zero_le_one]
            have hflo_ge : g_lo ω ≤ f_lo ω := by
              simp only [f_lo, hχ1, mul_one, hclamp_id ω hIcc]
              have hle_Wbar : g_lo ω ≤ Wbar ω0 :=
                (hbrack ω hIcc).1.trans ((hW_bounds ω hIcc.1).2.trans (hWbar_anti (le_refl ω0) hIcc.1 hIcc.1))
              rw [min_eq_right hle_Wbar]; exact le_max_right _ _
            have hsub_le : W ω - f_lo ω ≤ g_hi ω - g_lo ω := by linarith [(hbrack ω hIcc).2]
            have hsub_nn : 0 ≤ W ω - f_lo ω := sub_nonneg.mpr (hflo_le_W ω hIcc.1)
            exact mul_le_mul hIcc.2 hsub_le hsub_nn (by linarith)
      _ ≤ ∫ ω in Set.Ioc ω0 (Λ + 1), (Λ + 1) * (g_hi ω - g_lo ω) :=
            setIntegral_mono_set hg_int
              (ae_restrict_of_forall_mem measurableSet_Ioc fun ω hω =>
                mul_nonneg (by linarith) (by linarith [hbrack ω (Set.Ioc_subset_Icc_self hω)]))
              (Eventually.of_forall (Set.Ioc_subset_Ioc_right (by linarith)))
      _ = (Λ + 1) * ∫ ω in ω0..(Λ + 1), (g_hi ω - g_lo ω) := by
            rw [integral_const_mul, intervalIntegral.integral_of_le (le_of_lt hΛ1_gt)]
      _ ≤ (Λ + 1) * δ_riem := mul_le_mul_of_nonneg_left (le_of_lt hgap) (by linarith)
  have hp2 : ∫ ω in Set.Ioc (Λ - η) Λ, ω * (W ω - f_lo ω) ≤ (Λ + 1) * M_W * η := by
    calc
      ∫ ω in Set.Ioc (Λ - η) Λ, ω * (W ω - f_lo ω)
          ≤ ∫ _ω in Set.Ioc (Λ - η) Λ, (Λ + 1) * M_W := by
            refine setIntegral_mono_on (hd_int.mono_set fun ω hω => lt_trans (by linarith) hω.1)
              (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun ω hω => ?_
            have hω_gt : ω0 ≤ ω := by linarith [hω.1]
            have hflo_nn : 0 ≤ f_lo ω := mul_nonneg (le_max_left _ _) (le_max_left _ _)
            have hW_le : W ω - f_lo ω ≤ M_W := by
              have := (hW_bounds ω hω_gt).2.trans (hWbar_anti (le_refl ω0) hω_gt hω_gt)
              linarith
            exact mul_le_mul (by linarith [hω.2]) hW_le (sub_nonneg.mpr (hflo_le_W ω hω_gt)) (by linarith)
      _ = (Λ + 1) * M_W * η := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
  have hp3 : ∫ ω in Set.Ioi Λ, ω * (W ω - f_lo ω) ≤ ε1 := by
    calc
      ∫ ω in Set.Ioi Λ, ω * (W ω - f_lo ω)
          ≤ ∫ ω in Set.Ioi Λ, ω * Wbar ω := by
            refine setIntegral_mono_on (hd_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hΛ_gt)))
              (hWbar_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hΛ_gt))) measurableSet_Ioi fun ω hω => ?_
            have hω_le : ω0 ≤ ω := by linarith [Set.mem_Ioi.mp hω]
            have hflo_nn : 0 ≤ f_lo ω := mul_nonneg (le_max_left _ _) (le_max_left _ _)
            exact mul_le_mul_of_nonneg_left (by linarith [(hW_bounds ω hω_le).2]) (by linarith)
      _ ≤ ε1 := le_of_lt hΛ_tail_int
  rw [hdiff_split, h1]
  linarith

/-- Helper: upper continuous ramp approximation gap bound on `(ω0, ∞)`. -/
private lemma integral_gap_hi_le
    (ω0 Λ η δ_riem : ℝ) (hω0 : 0 < ω0) (hΛ_gt : ω0 < Λ) (hη_pos : 0 < η)
    (hη_le1 : η ≤ 1 / 2)
    (W Wbar g_lo g_hi : ℝ → ℝ)
    (hW_bounds : ∀ ω : ℝ, ω0 ≤ ω → 0 ≤ W ω ∧ W ω ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hW_int : IntegrableOn (fun ω : ℝ => ω * W ω) (Set.Ioi ω0))
    (hlo_c : ContinuousOn g_lo (Set.Icc ω0 (Λ + 1)))
    (hhi_c : ContinuousOn g_hi (Set.Icc ω0 (Λ + 1)))
    (hbrack : ∀ x ∈ Set.Icc ω0 (Λ + 1), g_lo x ≤ W x ∧ W x ≤ g_hi x)
    (hgap : (∫ x in ω0..(Λ + 1), (g_hi x - g_lo x)) < δ_riem) :
    let clamp_ω : ℝ → ℝ := fun ω => max ω0 (min (Λ + 1) ω)
    let χ_hi : ℝ → ℝ := fun ω => max 0 (min 1 ((Λ + η - ω) / η))
    let f_hi : ℝ → ℝ := fun ω => max 0 (min (Wbar ω0) (g_hi (clamp_ω ω))) * χ_hi ω
    (∫ ω in Set.Ioi ω0, ω * f_hi ω) - (∫ ω in Set.Ioi ω0, ω * W ω) ≤
      (Λ + 1) * δ_riem + (Λ + 1) * (Wbar ω0 + 1) * η := by
  dsimp only
  have hΛ1_gt : ω0 < Λ + 1 := by linarith
  have hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω := fun ω hω =>
    le_trans (hW_bounds ω hω).1 (hW_bounds ω hω).2
  set M_W : ℝ := Wbar ω0 + 1
  have hMW_pos : 0 < M_W := by linarith [hWbar_nn ω0 (le_refl ω0)]
  let clamp_ω : ℝ → ℝ := fun ω => max ω0 (min (Λ + 1) ω)
  have hclamp_cont : Continuous clamp_ω := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ ω, clamp_ω ω ∈ Set.Icc ω0 (Λ + 1) := fun ω =>
    ⟨le_max_left _ _, max_le (le_of_lt hΛ1_gt) (min_le_left _ _)⟩
  have hclamp_id : ∀ ω ∈ Set.Icc ω0 (Λ + 1), clamp_ω ω = ω := fun ω hω => by
    simp only [clamp_ω, min_eq_right hω.2, max_eq_right hω.1]
  let χ_hi : ℝ → ℝ := fun ω => max 0 (min 1 ((Λ + η - ω) / η))
  let f_hi : ℝ → ℝ := fun ω => max 0 (min (Wbar ω0) (g_hi (clamp_ω ω))) * χ_hi ω
  have hfhi_cont : Continuous f_hi :=
    (continuous_const.max (continuous_const.min (hhi_c.comp_continuous hclamp_cont hclamp_mem))).mul
      (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const η)))
  have hfhi_int : IntegrableOn (fun ω => ω * f_hi ω) (Set.Ioi ω0) := by
    have h0 : ∀ ω, Λ + η < ω → ω * f_hi ω = 0 := fun ω hω => by
      simp only [f_hi, χ_hi]
      have hneg : (Λ + η - ω) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη_pos)
      rw [min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg, mul_zero, mul_zero]
    rw [(Set.Ioc_union_Ioi_eq_Ioi (by linarith : ω0 ≤ Λ + η)).symm]
    refine IntegrableOn.union
      ((continuous_id.mul hfhi_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
    exact IntegrableOn.congr_fun (f := fun _ : ℝ => (0 : ℝ)) (g := fun ω => ω * f_hi ω)
      integrableOn_zero (fun ω hω => (h0 ω hω).symm) measurableSet_Ioi
  have hd_int : IntegrableOn (fun ω => ω * (f_hi ω - W ω)) (Set.Ioi ω0) :=
    IntegrableOn.congr_fun (hfhi_int.sub hW_int) (fun ω _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hdiff_split : (∫ ω in Set.Ioi ω0, ω * f_hi ω) - (∫ ω in Set.Ioi ω0, ω * W ω) =
      ∫ ω in Set.Ioi ω0, ω * (f_hi ω - W ω) := by
    rw [← integral_sub hfhi_int hW_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω _ => by ring
  have h1 : ∫ ω in Set.Ioi ω0, ω * (f_hi ω - W ω) =
      (∫ ω in Set.Ioc ω0 Λ, ω * (f_hi ω - W ω)) +
      (∫ ω in Set.Ioc Λ (Λ + η), ω * (f_hi ω - W ω)) +
      (∫ ω in Set.Ioi (Λ + η), ω * (f_hi ω - W ω)) := by
    have hU1 : Set.Ioi ω0 = Set.Ioc ω0 (Λ + η) ∪ Set.Ioi (Λ + η) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hU2 : Set.Ioc ω0 (Λ + η) = Set.Ioc ω0 Λ ∪ Set.Ioc Λ (Λ + η) :=
      (Set.Ioc_union_Ioc_eq_Ioc (le_of_lt hΛ_gt) (by linarith)).symm
    have hd1 : Disjoint (Set.Ioc ω0 (Λ + η)) (Set.Ioi (Λ + η)) := by
      rw [Set.disjoint_left]; intro x h1 h2; exact not_lt.mpr h1.2 h2
    have hd2 : Disjoint (Set.Ioc ω0 Λ) (Set.Ioc Λ (Λ + η)) := by
      rw [Set.disjoint_left]; intro x h1 h2; exact not_lt.mpr h1.2 h2.1
    rw [hU1, setIntegral_union hd1 measurableSet_Ioi
      (hd_int.mono_set Set.Ioc_subset_Ioi_self)
      (hd_int.mono_set (Set.Ioi_subset_Ioi (by linarith))),
      hU2, setIntegral_union hd2 measurableSet_Ioc
      (hd_int.mono_set Set.Ioc_subset_Ioi_self)
      (hd_int.mono_set fun x hx => lt_trans hΛ_gt hx.1)]
  have hp1 : ∫ ω in Set.Ioc ω0 Λ, ω * (f_hi ω - W ω) ≤ (Λ + 1) * δ_riem := by
    have hg_int : IntegrableOn (fun ω => (Λ + 1) * (g_hi ω - g_lo ω)) (Set.Ioc ω0 (Λ + 1)) :=
      ((hhi_c.sub hlo_c).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul (Λ + 1)
    calc
      ∫ ω in Set.Ioc ω0 Λ, ω * (f_hi ω - W ω)
          ≤ ∫ ω in Set.Ioc ω0 Λ, (Λ + 1) * (g_hi ω - g_lo ω) := by
            refine setIntegral_mono_on (hd_int.mono_set Set.Ioc_subset_Ioi_self)
              (hg_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith))) measurableSet_Ioc fun ω hω => ?_
            have hIcc : ω ∈ Set.Icc ω0 (Λ + 1) := ⟨le_of_lt hω.1, by linarith [hω.2]⟩
            have hχ1 : χ_hi ω = 1 := by
              have : 1 ≤ (Λ + η - ω) / η := by rw [one_le_div hη_pos]; linarith [hω.2]
              simp only [χ_hi, min_eq_left this, max_eq_right zero_le_one]
            have hfhi_le : f_hi ω ≤ g_hi ω := by
              simp only [f_hi, hχ1, mul_one, hclamp_id ω hIcc]
              exact max_le (le_trans (hW_bounds ω hIcc.1).1 (hbrack ω hIcc).2) (min_le_right _ _)
            have hfhi_ge : W ω ≤ f_hi ω := by
              simp only [f_hi, hχ1, mul_one, hclamp_id ω hIcc]
              exact le_max_of_le_right
                (le_min ((hW_bounds ω hIcc.1).2.trans (hWbar_anti (le_refl ω0) hIcc.1 hIcc.1))
                  (hbrack ω hIcc).2)
            have hsub_le : f_hi ω - W ω ≤ g_hi ω - g_lo ω := by linarith [(hbrack ω hIcc).1]
            have hsub_nn : 0 ≤ f_hi ω - W ω := by linarith
            exact mul_le_mul hIcc.2 hsub_le hsub_nn (by linarith)
      _ ≤ ∫ ω in Set.Ioc ω0 (Λ + 1), (Λ + 1) * (g_hi ω - g_lo ω) :=
            setIntegral_mono_set hg_int
              (ae_restrict_of_forall_mem measurableSet_Ioc fun ω hω =>
                mul_nonneg (by linarith) (by linarith [hbrack ω (Set.Ioc_subset_Icc_self hω)]))
              (Eventually.of_forall (Set.Ioc_subset_Ioc_right (by linarith)))
      _ = (Λ + 1) * ∫ ω in ω0..(Λ + 1), (g_hi ω - g_lo ω) := by
            rw [integral_const_mul, intervalIntegral.integral_of_le (le_of_lt hΛ1_gt)]
      _ ≤ (Λ + 1) * δ_riem := mul_le_mul_of_nonneg_left (le_of_lt hgap) (by linarith)
  have hp2 : ∫ ω in Set.Ioc Λ (Λ + η), ω * (f_hi ω - W ω) ≤ (Λ + 1) * M_W * η := by
    calc
      ∫ ω in Set.Ioc Λ (Λ + η), ω * (f_hi ω - W ω)
          ≤ ∫ _ω in Set.Ioc Λ (Λ + η), (Λ + 1) * M_W := by
            refine setIntegral_mono_on (hd_int.mono_set fun ω hω => lt_trans hΛ_gt hω.1)
              (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun ω hω => ?_
            have hω_ge : ω0 ≤ ω := by linarith [hω.1]
            have hχ_le1 : χ_hi ω ≤ 1 := max_le zero_le_one (min_le_left _ _)
            have hfhi_le : f_hi ω ≤ Wbar ω0 := by
              simp only [f_hi]
              have h1 : max 0 (min (Wbar ω0) (g_hi (clamp_ω ω))) ≤ Wbar ω0 :=
                max_le (hWbar_nn ω0 (le_refl _)) (min_le_left _ _)
              exact (mul_le_mul_of_nonneg_left hχ_le1 (le_max_left _ _)).trans (by simpa using h1)
            have hW_nn : 0 ≤ W ω := (hW_bounds ω hω_ge).1
            have hdiff_le : f_hi ω - W ω ≤ M_W := by linarith
            have hω_pos : 0 ≤ ω := by linarith
            have hω_le : ω ≤ Λ + 1 := by linarith [hω.2, hη_le1]
            calc ω * (f_hi ω - W ω) ≤ ω * M_W := mul_le_mul_of_nonneg_left hdiff_le hω_pos
              _ ≤ (Λ + 1) * M_W := mul_le_mul_of_nonneg_right hω_le (le_of_lt hMW_pos)
      _ = (Λ + 1) * M_W * η := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
  have hp3 : ∫ ω in Set.Ioi (Λ + η), ω * (f_hi ω - W ω) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun ω hω => ?_
    have hω_gt : Λ + η < ω := hω
    have hf0 : f_hi ω = 0 := by
      simp only [f_hi, χ_hi]
      have hneg : (Λ + η - ω) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη_pos)
      rw [min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg, mul_zero]
    rw [hf0, zero_sub]
    have hW_nn := (hW_bounds ω (by linarith)).1
    nlinarith
  rw [hdiff_split, h1]
  linarith

theorem thm_3_3c_lattice_sum_limit
    (nr I_pol ρ Lz c_light ω0 : ℝ)
    (hnr : 0 < nr) (hI : 0 ≤ I_pol) (hρ : 0 < ρ) (hLz : 0 < Lz)
    (hc : 0 < c_light) (hω0 : 0 < ω0)
    (W Wbar : ℝ → ℝ)
    (hW_bounds : ∀ ω : ℝ, ω0 ≤ ω → 0 ≤ W ω ∧ W ω ≤ Wbar ω)
    (hWbar_anti : AntitoneOn Wbar (Set.Ici ω0))
    (hWbar_int : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0))
    (hW_riem : ∀ Λ : ℝ, ω0 < Λ → IsRiemannIntegrableOn W ω0 Λ) :
    Tendsto
      (fun Lxy : ℝ =>
        (2 * I_pol / (ρ * Lxy ^ 2 * Lz)) *
          ∑' n : ℤ × ℤ,
            W (fpDispersion ω0 c_light nr
              ((2 * Real.pi / Lxy) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))))
      atTop
      (nhds (fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 W)) := by
  by_cases hI0 : I_pol = 0
  · subst hI0; simp [fpModeDensityIntegral]
  have hI_pos : 0 < I_pol := lt_of_le_of_ne hI (Ne.symm hI0)
  have hWbar_nn : ∀ ω, ω0 ≤ ω → 0 ≤ Wbar ω := fun ω hω =>
    le_trans (hW_bounds ω hω).1 (hW_bounds ω hω).2
  set C_pref : ℝ := I_pol / (2 * Real.pi ^ 2 * ρ * Lz)
  have hC_pos : 0 < C_pref := by positivity
  set v : ℝ := c_light / nr
  have hv : 0 < v := div_pos hc hnr
  have hW_int := integrableOn_mul_W_of_riemann ω0 hω0 W Wbar hW_bounds hWbar_anti hWbar_int hW_riem
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε1 : ℝ := ε / (8 * (C_pref + 1) * (1 + 2 * Real.pi / v ^ 2))
  have hε1 : 0 < ε1 := div_pos hε (by positivity)
  obtain ⟨Λ, hΛ_gt, hΛ_tail_int, h0, hh0, htail_all⟩ :=
    lattice_sum_tail_le ω0 c_light nr hω0 hc hnr Wbar hWbar_nn hWbar_anti hWbar_int ε1 hε1
  have hΛ_pos : 0 < Λ := lt_trans hω0 hΛ_gt
  have hΛ1_gt : ω0 < Λ + 1 := by linarith
  set δ_riem : ℝ := ε / (8 * (C_pref + 1) * (2 * Real.pi / v ^ 2) * (Λ + 1))
  have hδ_riem : 0 < δ_riem := div_pos hε (by positivity)
  obtain ⟨g_lo, g_hi, hlo_c, hhi_c, hbrack, hgap⟩ := hW_riem (Λ + 1) hΛ1_gt δ_riem hδ_riem
  set M_W : ℝ := Wbar ω0 + 1
  have hMW_pos : 0 < M_W := by linarith [hWbar_nn ω0 (le_refl ω0)]
  set η : ℝ := min (min (1 / 2 : ℝ) ((Λ - ω0) / 2))
    (ε / (16 * (C_pref + 1) * (2 * Real.pi / v ^ 2) * (Λ + 1) * M_W))
  have hη_pos : 0 < η := lt_min (lt_min (by norm_num) (by linarith)) (div_pos hε (by positivity))
  have hη_le : η ≤ (Λ - ω0) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_le1 : η ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  let clamp_ω : ℝ → ℝ := fun ω => max ω0 (min (Λ + 1) ω)
  have hclamp_cont : Continuous clamp_ω := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ ω, clamp_ω ω ∈ Set.Icc ω0 (Λ + 1) := fun ω =>
    ⟨le_max_left _ _, max_le (le_of_lt hΛ1_gt) (min_le_left _ _)⟩
  have hclamp_id : ∀ ω ∈ Set.Icc ω0 (Λ + 1), clamp_ω ω = ω := fun ω hω => by
    simp only [clamp_ω, min_eq_right hω.2, max_eq_right hω.1]
  let χ_lo : ℝ → ℝ := fun ω => max 0 (min 1 ((Λ - ω) / η))
  let χ_hi : ℝ → ℝ := fun ω => max 0 (min 1 ((Λ + η - ω) / η))
  let f_lo : ℝ → ℝ := fun ω => max 0 (min (Wbar ω0) (g_lo (clamp_ω ω))) * χ_lo ω
  let f_hi : ℝ → ℝ := fun ω => max 0 (min (Wbar ω0) (g_hi (clamp_ω ω))) * χ_hi ω
  have hflo_cont : Continuous f_lo :=
    (continuous_const.max (continuous_const.min (hlo_c.comp_continuous hclamp_cont hclamp_mem))).mul
      (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const η)))
  have hfhi_cont : Continuous f_hi :=
    (continuous_const.max (continuous_const.min (hhi_c.comp_continuous hclamp_cont hclamp_mem))).mul
      (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const η)))
  have hflo_le_W : ∀ ω, ω0 ≤ ω → f_lo ω ≤ W ω := by
    intro ω hω
    by_cases hle : ω ≤ Λ
    · have hIcc : ω ∈ Set.Icc ω0 (Λ + 1) := ⟨hω, by linarith⟩
      have hχ_le1 : χ_lo ω ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hg_le : max 0 (min (Wbar ω0) (g_lo (clamp_ω ω))) ≤ W ω := by
        rw [hclamp_id ω hIcc]
        exact max_le (hW_bounds ω hω).1 ((min_le_right _ _).trans (hbrack ω hIcc).1)
      exact (mul_le_mul_of_nonneg_left hχ_le1 (le_max_left _ _)).trans (by simpa using hg_le)
    · have hneg : (Λ - ω) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη_pos)
      have hχ0 : χ_lo ω = 0 := by
        simp only [χ_lo, min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg]
      simp only [f_lo, hχ0, mul_zero]; exact (hW_bounds ω hω).1
  have hW_le_fhi : ∀ ω, ω0 ≤ ω → W ω ≤ f_hi ω + (if Λ < ω then Wbar ω else 0) := by
    intro ω hω
    by_cases hle : ω ≤ Λ
    · have hIcc : ω ∈ Set.Icc ω0 (Λ + 1) := ⟨hω, by linarith⟩
      have hχ1 : χ_hi ω = 1 := by
        have hge : 1 ≤ (Λ + η - ω) / η := by rw [one_le_div hη_pos]; linarith
        simp only [χ_hi, min_eq_left hge, max_eq_right zero_le_one]
      have hnot : ¬ Λ < ω := not_lt.mpr hle
      simp only [f_hi, hχ1, mul_one, hnot, ↓reduceIte, add_zero, hclamp_id ω hIcc]
      exact le_max_of_le_right (le_min ((hW_bounds ω hω).2.trans (hWbar_anti (le_refl ω0) hω hω)) (hbrack ω hIcc).2)
    · push Not at hle
      simp only [hle, ↓reduceIte]
      have hfhi_nn : 0 ≤ f_hi ω := mul_nonneg (le_max_left _ _) (le_max_left _ _)
      linarith [(hW_bounds ω hω).2]
  set B_k : ℝ := Real.sqrt (((Λ + 1) ^ 2 - ω0 ^ 2) / v ^ 2) + 1
  have hBk_pos : 0 < B_k := by positivity
  have hB_to_disp : ∀ p : ℝ × ℝ, B_k ≤ max |p.1| |p.2| →
      Λ + 1 ≤ fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2) := by
    intro p hp
    have hmax_sq : (B_k - 1) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
      have h1 : B_k - 1 ≤ max |p.1| |p.2| := by linarith
      have hB1_nn : 0 ≤ B_k - 1 := by simp only [B_k, add_sub_cancel_right]; positivity
      have hsq := pow_le_pow_left₀ hB1_nn h1 2
      rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, sq_abs] at hsq; linarith [sq_nonneg p.2]
      · rw [hm, sq_abs] at hsq; linarith [sq_nonneg p.1]
    have hsq_val : (B_k - 1) ^ 2 = ((Λ + 1) ^ 2 - ω0 ^ 2) / v ^ 2 := by
      simp only [B_k, add_sub_cancel_right]
      exact Real.sq_sqrt (div_nonneg (by nlinarith) (sq_nonneg v))
    rw [hsq_val] at hmax_sq
    have hmul := mul_le_mul_of_nonneg_left hmax_sq (sq_nonneg v)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hv))] at hmul
    unfold fpDispersion
    calc Λ + 1 = Real.sqrt ((Λ + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (ω0 ^ 2 + v ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) := Real.sqrt_le_sqrt (by linarith)
  have hsupp_lo : ∀ p : ℝ × ℝ, B_k ≤ max |p.1| |p.2| →
      f_lo (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) = 0 := fun p hp => by
    have hge := hB_to_disp p hp
    simp only [f_lo, χ_lo]
    have hneg : (Λ - fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) / η ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη_pos)
    rw [min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg, mul_zero]
  have hsupp_hi : ∀ p : ℝ × ℝ, B_k ≤ max |p.1| |p.2| →
      f_hi (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) = 0 := fun p hp => by
    have hge := hB_to_disp p hp
    simp only [f_hi, χ_hi]
    have hneg : (Λ + η - fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) / η ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη_pos)
    rw [min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg, mul_zero]
  have hdisp_cont : Continuous (fun p : ℝ × ℝ => fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)) := by
    unfold fpDispersion; fun_prop
  have ht_lo := tendsto_riemann_sum_2d_of_continuous_compactSupport
    (fun p => f_lo (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)))
    (hflo_cont.comp hdisp_cont) B_k hBk_pos hsupp_lo
  have ht_hi := tendsto_riemann_sum_2d_of_continuous_compactSupport
    (fun p => f_hi (fpDispersion ω0 c_light nr (p.1 ^ 2 + p.2 ^ 2)))
    (hfhi_cont.comp hdisp_cont) B_k hBk_pos hsupp_hi
  rw [integral_2d_radial_dispersion ω0 c_light nr hω0 hc hnr f_lo] at ht_lo
  rw [integral_2d_radial_dispersion ω0 c_light nr hω0 hc hnr f_hi] at ht_hi
  have hK_eq : 2 * Real.pi * nr ^ 2 / c_light ^ 2 = 2 * Real.pi / v ^ 2 := by
    simp only [v]; field_simp [ne_of_gt hc, ne_of_gt hnr]
  have hC_le : C_pref ≤ C_pref + 1 := by linarith
  have ht_riem : C_pref * (2 * Real.pi / v ^ 2) * ((Λ + 1) * δ_riem) ≤ ε / 8 := by
    have : C_pref * (2 * Real.pi / v ^ 2) * ((Λ + 1) * δ_riem) ≤
        (C_pref + 1) * (2 * Real.pi / v ^ 2) * ((Λ + 1) * δ_riem) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity)
    refine this.trans_eq ?_
    simp only [δ_riem]
    field_simp [show (C_pref + 1 : ℝ) ≠ 0 by positivity, show (2 * Real.pi / v ^ 2 : ℝ) ≠ 0 by positivity,
      show (Λ + 1 : ℝ) ≠ 0 by positivity]
  have ht_ramp : C_pref * (2 * Real.pi / v ^ 2) * ((Λ + 1) * M_W * η) ≤ ε / 16 := by
    have hη_e : η ≤ ε / (16 * (C_pref + 1) * (2 * Real.pi / v ^ 2) * (Λ + 1) * M_W) := min_le_right _ _
    have h1 : C_pref * (2 * Real.pi / v ^ 2) * ((Λ + 1) * M_W * η) ≤
        (C_pref + 1) * (2 * Real.pi / v ^ 2) * ((Λ + 1) * M_W *
          (ε / (16 * (C_pref + 1) * (2 * Real.pi / v ^ 2) * (Λ + 1) * M_W))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity))
        (mul_le_mul_of_nonneg_left hη_e (by positivity)) (by positivity) (by positivity)
    refine h1.trans_eq ?_
    field_simp [show (C_pref + 1 : ℝ) ≠ 0 by positivity, show (2 * Real.pi / v ^ 2 : ℝ) ≠ 0 by positivity,
      show (Λ + 1 : ℝ) ≠ 0 by positivity, ne_of_gt hMW_pos]
  have ht_tail : C_pref * (2 * Real.pi / v ^ 2) * ε1 ≤ ε / 8 := by
    have hv_le : 2 * Real.pi / v ^ 2 ≤ 1 + 2 * Real.pi / v ^ 2 := by linarith
    have h1 : C_pref * (2 * Real.pi / v ^ 2) * ε1 ≤
        (C_pref + 1) * (1 + 2 * Real.pi / v ^ 2) * ε1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC_le hv_le (by positivity) (by positivity)) (le_of_lt hε1)
    refine h1.trans_eq ?_
    simp only [ε1]
    field_simp [show (C_pref + 1 : ℝ) ≠ 0 by positivity, show (1 + 2 * Real.pi / v ^ 2 : ℝ) ≠ 0 by positivity]
  have hI_lo_gap : C_pref * ((2 * Real.pi * nr ^ 2 / c_light ^ 2) *
      ((∫ ω in Set.Ioi ω0, ω * W ω) - (∫ ω in Set.Ioi ω0, ω * f_lo ω))) < ε / 2 := by
    have hgap_lo := integral_gap_lo_le ω0 Λ η δ_riem ε1 hω0 hΛ_gt hη_pos hη_le
      W Wbar g_lo g_hi hW_bounds hWbar_anti hWbar_int hW_int hΛ_tail_int hlo_c hhi_c hbrack hgap
    rw [hK_eq, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hgap_lo (by positivity : 0 ≤ C_pref * (2 * Real.pi / v ^ 2))
    rw [mul_add, mul_add] at hmul
    linarith
  have hI_hi_gap : C_pref * ((2 * Real.pi * nr ^ 2 / c_light ^ 2) *
      ((∫ ω in Set.Ioi ω0, ω * f_hi ω) - (∫ ω in Set.Ioi ω0, ω * W ω))) < ε / 4 := by
    have hgap_hi := integral_gap_hi_le ω0 Λ η δ_riem hω0 hΛ_gt hη_pos hη_le1
      W Wbar g_lo g_hi hW_bounds hWbar_anti hW_int hlo_c hhi_c hbrack hgap
    rw [hK_eq, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hgap_hi (by positivity : 0 ≤ C_pref * (2 * Real.pi / v ^ 2))
    rw [mul_add] at hmul
    linarith
  -- Combine Riemann sum limits of f_lo and f_hi with the uniform tail bound
  rw [Metric.tendsto_atTop] at ht_lo ht_hi
  obtain ⟨L1, hL1⟩ := ht_lo (ε / (4 * (C_pref + 1))) (div_pos hε (by positivity))
  obtain ⟨L2, hL2⟩ := ht_hi (ε / (4 * (C_pref + 1))) (div_pos hε (by positivity))
  refine ⟨max (max L1 L2) (2 * Real.pi / h0 + 1), fun Lxy hLxy => ?_⟩
  have hLxy1 : L1 ≤ Lxy := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLxy
  have hLxy2 : L2 ≤ Lxy := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLxy
  have hLxy_h0 : 2 * Real.pi / h0 + 1 ≤ Lxy := le_trans (le_max_right _ _) hLxy
  have hLxy_pos : 0 < Lxy := by
    have : 0 < 2 * Real.pi / h0 := div_pos (by positivity) hh0
    linarith
  set h : ℝ := 2 * Real.pi / Lxy
  have hh_pos : 0 < h := div_pos (by positivity) hLxy_pos
  have hh_lt0 : h < h0 := by
    rw [show h = 2 * Real.pi / Lxy from rfl, div_lt_iff₀ hLxy_pos]
    have := (div_lt_iff₀ hh0).mp (by linarith : 2 * Real.pi / h0 < Lxy)
    linarith
  obtain ⟨hWbar_summ, htail_le⟩ := htail_all h hh_pos hh_lt0
  have hW_summ : Summable (fun n : ℤ × ℤ =>
      W (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))) :=
    Summable.of_nonneg_of_le
      (fun n => (hW_bounds _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))).1)
      (fun n => (hW_bounds _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))).2)
      hWbar_summ
  have hflo_summ : Summable (fun n : ℤ × ℤ =>
      f_lo (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (le_max_left _ _) (le_max_left _ _))
      (fun n => hflo_le_W _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))) hW_summ
  have hfhi_summ : Summable (fun n : ℤ × ℤ =>
      f_hi (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))) := by
    let M_b : ℤ := ⌈B_k / h⌉
    have hMb_nn : (0 : ℝ) ≤ (M_b : ℝ) :=
      le_trans (by positivity : (0 : ℝ) ≤ B_k / h) (Int.le_ceil _)
    have hMb_h : B_k ≤ h * (M_b : ℝ) := by
      have := (div_le_iff₀ hh_pos).mp (Int.le_ceil (B_k / h)); linarith
    refine summable_of_ne_finset_zero (s := (Finset.Icc (-M_b) M_b) ×ˢ (Finset.Icc (-M_b) M_b)) fun n hn => ?_
    have hrew : h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) = (h * (n.1 : ℝ)) ^ 2 + (h * (n.2 : ℝ)) ^ 2 := by ring
    rw [hrew]
    apply hsupp_hi (h * (n.1 : ℝ), h * (n.2 : ℝ))
    have hcoord : ∀ k : ℤ, ¬ (-M_b ≤ k ∧ k ≤ M_b) → B_k ≤ |h * (k : ℝ)| := by
      intro k hk
      rw [abs_mul, abs_of_pos hh_pos]
      have habs : (M_b : ℝ) ≤ |(k : ℝ)| := by
        by_cases hlt : k < -M_b
        · have hle : (k : ℝ) ≤ -(M_b : ℝ) := by exact_mod_cast le_of_lt hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hgt : M_b < k := by omega
          have hge : (M_b : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_left habs (le_of_lt hh_pos)
      linarith
    by_cases h1 : ¬ (-M_b ≤ n.1 ∧ n.1 ≤ M_b)
    · exact le_trans (hcoord n.1 h1) (le_max_left _ _)
    · push Not at h1
      have h2 : ¬ (-M_b ≤ n.2 ∧ n.2 ≤ M_b) := fun h2' =>
        hn (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1, Finset.mem_Icc.mpr h2'⟩)
      exact le_trans (hcoord n.2 h2) (le_max_right _ _)
  have htail_summ : Summable (fun n : ℤ × ℤ =>
      if Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
      then Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) else 0) :=
    Summable.of_nonneg_of_le
      (fun n => by
        split_ifs
        · exact hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))
        · exact le_refl 0)
      (fun n => by
        split_ifs
        · exact le_refl _
        · exact hWbar_nn _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity)))
      hWbar_summ
  have hsum_lo_le : h ^ 2 * ∑' n : ℤ × ℤ, f_lo (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) ≤
      h ^ 2 * ∑' n : ℤ × ℤ, W (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) :=
    mul_le_mul_of_nonneg_left (hflo_summ.tsum_le_tsum (fun n => hflo_le_W _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity))) hW_summ) (sq_nonneg h)
  have hsum_hi_ge : h ^ 2 * ∑' n : ℤ × ℤ, W (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) ≤
      h ^ 2 * ∑' n : ℤ × ℤ, f_hi (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) + ε1 := by
    have h1 : ∑' n : ℤ × ℤ, W (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) ≤
        (∑' n : ℤ × ℤ, f_hi (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)))) +
        (∑' n : ℤ × ℤ,
          if Λ < fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
          then Wbar (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) else 0) := by
      rw [← hfhi_summ.tsum_add htail_summ]
      exact hW_summ.tsum_le_tsum
        (fun n => hW_le_fhi _ (fpDispersion_ge ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) hω0 (by positivity)))
        (hfhi_summ.add htail_summ)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
    rw [mul_add] at h2
    linarith
  have hpref_eq : (2 * I_pol / (ρ * Lxy ^ 2 * Lz)) = C_pref * h ^ 2 := by
    simp only [C_pref, h]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hρ, ne_of_gt hLz, ne_of_gt hLxy_pos]
  have htarget_eq : fpModeDensityIntegral nr I_pol ρ Lz c_light ω0 W =
      C_pref * ((2 * Real.pi * nr ^ 2 / c_light ^ 2) * ∫ ω in Set.Ioi ω0, ω * W ω) := by
    unfold fpModeDensityIntegral
    simp only [C_pref]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hρ, ne_of_gt hLz, ne_of_gt hc]
  have hlo_dist := hL1 Lxy hLxy1
  have hhi_dist := hL2 Lxy hLxy2
  have hrew_lo : (2 * Real.pi / Lxy) ^ 2 * ∑' n : ℤ × ℤ,
      f_lo (fpDispersion ω0 c_light nr (((2 * Real.pi / Lxy) * (n.1 : ℝ)) ^ 2 + ((2 * Real.pi / Lxy) * (n.2 : ℝ)) ^ 2)) =
      h ^ 2 * ∑' n : ℤ × ℤ, f_lo (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) := by
    congr 1; apply tsum_congr; intro n; congr 2; simp only [h]; ring
  have hrew_hi : (2 * Real.pi / Lxy) ^ 2 * ∑' n : ℤ × ℤ,
      f_hi (fpDispersion ω0 c_light nr (((2 * Real.pi / Lxy) * (n.1 : ℝ)) ^ 2 + ((2 * Real.pi / Lxy) * (n.2 : ℝ)) ^ 2)) =
      h ^ 2 * ∑' n : ℤ × ℤ, f_hi (fpDispersion ω0 c_light nr (h ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))) := by
    congr 1; apply tsum_congr; intro n; congr 2; simp only [h]; ring
  rw [hrew_lo, Real.dist_eq] at hlo_dist
  rw [hrew_hi, Real.dist_eq] at hhi_dist
  have hCε : C_pref * (ε / (4 * (C_pref + 1))) < ε / 4 := by
    have h1 : C_pref / (C_pref + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hC_pos])
    have h2 : C_pref * (ε / (4 * (C_pref + 1))) = (C_pref / (C_pref + 1)) * (ε / 4) := by
      field_simp [show (C_pref + 1 : ℝ) ≠ 0 by positivity]
    rw [h2]; nlinarith only [h1, hε]
  have hCε1 : C_pref * ε1 ≤ ε / 8 := by
    have hv_nn : 0 ≤ 2 * Real.pi / v ^ 2 := by positivity
    have h1 : C_pref * ε1 ≤ (C_pref + 1) * (1 + 2 * Real.pi / v ^ 2) * ε1 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hC_pos, hv_nn]) (le_of_lt hε1)
    refine h1.trans_eq ?_
    simp only [ε1]
    field_simp [show (C_pref + 1 : ℝ) ≠ 0 by positivity, show (1 + 2 * Real.pi / v ^ 2 : ℝ) ≠ 0 by positivity]
  rw [Real.dist_eq, hpref_eq, htarget_eq, mul_assoc, abs_lt]
  constructor
  · have h1 := (abs_lt.mp hlo_dist).1
    have h2 := mul_lt_mul_of_pos_left h1 hC_pos
    have h3 := mul_le_mul_of_nonneg_left hsum_lo_le (le_of_lt hC_pos)
    linarith only [h2, h3, hI_lo_gap, hCε, hε]
  · have h1 := (abs_lt.mp hhi_dist).2
    have h2 := mul_lt_mul_of_pos_left h1 hC_pos
    have h3 := mul_le_mul_of_nonneg_left hsum_hi_ge (le_of_lt hC_pos)
    linarith only [h2, h3, hI_hi_gap, hCε, hCε1, hε]

end OpticalCavityChemistryParadox.Proofs
