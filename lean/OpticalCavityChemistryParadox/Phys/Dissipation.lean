-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.Separatrix
import OpticalCavityChemistryParadox.Proofs.PGHAccretivity
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators
open MeasureTheory Filter

private theorem integrableOn_pow_sech (n : ℕ) (hn : n = 2 ∨ n = 4) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ => w ^ n / Real.cosh (c * w) ^ 2) (Set.Ioi 0) := by
  have hM := Proofs.thm_3_3a_pgh_accretivity_bound (M := 0) (Nspec := 0) 1 1 one_pos one_pos
    Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun k => k.elim0) (fun k => k.elim0) Fin.elim0
    Fin.elim0 (fun j => j.elim0)
  have h2 := hM.2.1
  have h4 := hM.2.2.1
  have hbase : IntegrableOn (fun x : ℝ => x ^ n / Real.cosh x ^ 2) (Set.Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rcases hn with rfl | rfl
    · rw [h2]; positivity
    · rw [h4]; positivity
  have hscale := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => x ^ n / Real.cosh x ^ 2) 0 hc).mpr (by simpa using hbase)
  refine (hscale.const_mul ((c ^ n)⁻¹)).congr (Eventually.of_forall fun w => ?_)
  have : c ^ n ≠ 0 := pow_ne_zero _ hc.ne'
  simp only [mul_pow]
  field_simp

/-- **Theorem 3.3(a), Eq. (16), for the separatrix itself.** For damped modes, `γ_k > 0`, and
passive spectators with measurable response, the integrand of the dissipation functional is
integrable, and `0 ≤ δE ≤ q₀² ∑_k v_k²/(M_C ω_k²) (4/3 ω_b γ_k + 28/15 ω_b³/γ_k)`. The printed bound
is the case `q₀ = 1` of the unit-mass coordinate. The proof uses the pointwise bound (15) from
`thm_3_3a_pgh_accretivity_bound`, which is not part of this statement. -/
theorem separatrix_dissipation_bound {M J : ℕ} (q0 ω_b MC : ℝ) (hω_b : 0 < ω_b) (hMC : 0 < MC)
    (ω γ lam v : Fin M → ℝ) (hω : ∀ k, 0 < ω k) (hγ : ∀ k, 0 < γ k) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℝ → ℂ) (hχ : ∀ j, Measurable (χ j)) (hpassive : ∀ j w, 0 < w → 0 ≤ w * (χ j w).im) :
    IntegrableOn (fun w : ℝ => ‖separatrixVelFT q0 ω_b w‖ ^ 2 *
      (matrixDysonKernel MC v (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u fun j => χ j w) (-Complex.I * (w : ℂ))).re) (Set.Ioi 0) ∧
      0 ≤ separatrixDissipation q0 ω_b MC ω γ lam v u χ ∧
      separatrixDissipation q0 ω_b MC ω γ lam v u χ ≤
        q0 ^ 2 * ∑ k, v k ^ 2 / (MC * ω k ^ 2) *
          (4 / 3 * ω_b * γ k + 28 / 15 * ω_b ^ 3 / γ k) := by
  have hB := Proofs.thm_3_3a_pgh_accretivity_bound MC ω_b hMC hω_b ω γ lam v hω hγ u χ hpassive
  have hKm := dissipative_kernel_measurable MC ω γ lam v u χ hχ
  set K : ℝ → ℝ := fun w => (matrixDysonKernel MC v (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
    (spectatorLambda lam u fun j => χ j w) (-Complex.I * (w : ℂ))).re with hK
  have hpt := hB.1
  have hint := hB.2.2.2 hKm.aestronglyMeasurable
  have hvel : ∀ w, ‖separatrixVelFT q0 ω_b w‖ ^ 2 = q0 ^ 2 * separatrixVelSq ω_b w :=
    fun w => (separatrix_velocity_transform q0 ω_b hω_b w).2
  have hsepm : Measurable (separatrixVelSq ω_b) := by
    unfold separatrixVelSq
    fun_prop
  have hsep0 : ∀ w, 0 ≤ separatrixVelSq ω_b w := fun w => by
    unfold separatrixVelSq; positivity
  have hc : 0 < Real.pi / (2 * ω_b) := by positivity
  -- the dominating function
  have hdom : IntegrableOn (fun w : ℝ => separatrixVelSq ω_b w *
      (MC⁻¹ * ∑ k, v k ^ 2 * ((γ k ^ 2 + w ^ 2) / (γ k * ω k ^ 2)))) (Set.Ioi 0) := by
    have h : IntegrableOn (fun w : ℝ => ∑ k, (2 * Real.pi ^ 2 / ω_b ^ 2 * MC⁻¹ * v k ^ 2 /
        (γ k * ω k ^ 2)) * (γ k ^ 2 * (w ^ 2 / Real.cosh (Real.pi / (2 * ω_b) * w) ^ 2) +
          w ^ 4 / Real.cosh (Real.pi / (2 * ω_b) * w) ^ 2)) (Set.Ioi 0) := by
      refine integrable_finsetSum _ fun k _ => ?_
      exact (((integrableOn_pow_sech 2 (Or.inl rfl) hc).const_mul _).add
        (integrableOn_pow_sech 4 (Or.inr rfl) hc)).const_mul _
    refine h.congr (Eventually.of_forall fun w => ?_)
    have e : Real.pi * w / (2 * ω_b) = Real.pi / (2 * ω_b) * w := by ring
    simp only [separatrixVelSq, e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := (hγ k).ne'
    have h2 := (hω k).ne'
    have h3 := (Real.cosh_pos (Real.pi / (2 * ω_b) * w)).ne'
    field_simp
  have hbase : IntegrableOn (fun w => separatrixVelSq ω_b w * K w) (Set.Ioi 0) := by
    refine hdom.mono' (hsepm.mul hKm).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_)
    obtain ⟨-, h0, h1⟩ := hpt w hw
    rw [Real.norm_of_nonneg (mul_nonneg (hsep0 w) h0)]
    exact mul_le_mul_of_nonneg_left h1 (hsep0 w)
  have hfun : (fun w : ℝ => ‖separatrixVelFT q0 ω_b w‖ ^ 2 * K w) =
      fun w => q0 ^ 2 * (separatrixVelSq ω_b w * K w) := by
    funext w; rw [hvel, mul_assoc]
  have hδ : separatrixDissipation q0 ω_b MC ω γ lam v u χ =
      q0 ^ 2 * (1 / Real.pi * ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w * K w) := by
    unfold separatrixDissipation
    change 1 / Real.pi * ∫ w in Set.Ioi (0 : ℝ), ‖separatrixVelFT q0 ω_b w‖ ^ 2 * K w = _
    rw [hfun, integral_const_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change IntegrableOn (fun w : ℝ => ‖separatrixVelFT q0 ω_b w‖ ^ 2 * K w) (Set.Ioi 0)
    rw [hfun]
    exact hbase.const_mul _
  · rw [hδ]
    exact mul_nonneg (sq_nonneg _) hint.1
  · rw [hδ]
    exact mul_le_mul_of_nonneg_left hint.2 (sq_nonneg _)

end OpticalCavityChemistryParadox
