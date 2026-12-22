-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.Dyson
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators Matrix

/-- **Rank-1 collapse, Theorem 3.3(a).** For the uniform profile `u ≡ 1`, equal modes with damping
`γ ≥ 0` and `λ² = α/N`, and `N_TS` concerted dipoles, `|K̂(z)| ≤ C N_TS / N` with `C` independent of
`M`, at any `z ≠ 0` where `|∑ χ_j| ≥ c_χ N` with `c_χ > 0`, and `1 + M λ² 𝒟(z) χ_tot(z)` stays away
from zero. -/
theorem rank_one_collapse_general {M J N : ℕ} (hN : 0 < N) (ω_c γ_c α m0 μ0 c_χ δ : ℝ) (N_TS : ℕ)
    (hω : 0 < ω_c) (hγ : 0 ≤ γ_c) (hα : 0 < α) (hm0 : 0 < m0) (hc : 0 < c_χ) (hTS : 0 < N_TS)
    (hδ : 0 < δ) (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0) (hfloor : c_χ * N ≤ ‖∑ j, χ j‖)
    (hside : δ ≤ ‖1 + (M : ℂ) * (α / N : ℝ) * cavityDysonScalar ω_c γ_c z * ∑ j, χ j‖) :
    ‖matrixDysonKernel (M := M) (N_TS * m0) (fun _ => Real.sqrt (α / N) * (N_TS * μ0))
        (cavityDysonDiag (fun _ => ω_c) (fun _ => γ_c) z)
        (spectatorLambda (fun _ => Real.sqrt (α / N)) (fun _ _ => 1) χ) z‖ ≤
      (1 + 1 / δ) * μ0 ^ 2 / (‖z‖ * m0 * c_χ) * (N_TS / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT' : (0 : ℝ) < N_TS := by exact_mod_cast hTS
  have hαN : 0 ≤ α / N := (div_pos hα hN').le
  have hsq : Real.sqrt (α / N) * Real.sqrt (α / N) = α / N := Real.mul_self_sqrt hαN
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hXpos : 0 < ‖∑ j, χ j‖ := lt_of_lt_of_le (mul_pos hc hN') hfloor
  have hX0 : ∑ j, χ j ≠ 0 := norm_pos_iff.mp hXpos
  set x : ℂ := (M : ℂ) * (α / N : ℝ) * cavityDysonScalar ω_c γ_c z * ∑ j, χ j with hx
  have hx1 : 1 + x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hside)
  have hx2 : ‖x / (1 + x)‖ ≤ 1 + 1 / δ := by
    have e : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, norm_one]
    gcongr
  have hker := rank_one_kernel (M := M) (N_TS * m0) (Real.sqrt (α / N)) (N_TS * μ0) ω_c γ_c χ z
    (by rw [hsq]; exact hx1)
  rw [hsq, ← hx] at hker
  have hm0' : (m0 : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hT0 : (N_TS : ℂ) ≠ 0 := by exact_mod_cast hTS.ne'
  have hform : (z * ((N_TS * m0 : ℝ) : ℂ))⁻¹ * ((M : ℂ) * (α / N : ℝ) *
      cavityDysonScalar ω_c γ_c z * ((N_TS * μ0 : ℝ) : ℂ) ^ 2 / (1 + x)) =
      ((N_TS * μ0 ^ 2 / m0 : ℝ) : ℂ) * (z * ∑ j, χ j)⁻¹ * (x / (1 + x)) := by
    have hMd : (M : ℂ) * (α / N : ℝ) * cavityDysonScalar ω_c γ_c z = x * (∑ j, χ j)⁻¹ := by
      rw [hx, mul_inv_cancel_right₀ hX0]
    rw [hMd]
    push_cast
    field_simp
  rw [hker, hform, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_of_nonneg (by positivity)]
  have hinv : (‖z‖ * ‖∑ j, χ j‖)⁻¹ ≤ (‖z‖ * (c_χ * N))⁻¹ := by
    gcongr
  calc (N_TS * μ0 ^ 2 / m0) * (‖z‖ * ‖∑ j, χ j‖)⁻¹ * ‖x / (1 + x)‖
      ≤ (N_TS * μ0 ^ 2 / m0) * (‖z‖ * (c_χ * N))⁻¹ * (1 + 1 / δ) := by gcongr
    _ = (1 + 1 / δ) * μ0 ^ 2 / (‖z‖ * m0 * c_χ) * (N_TS / N) := by
      field_simp

private lemma shifted_inv_re_pos {ω γ : ℝ} (hω : 0 < ω) (hγ : 0 < γ) {z : ℂ} (hre : 0 ≤ z.re) :
    0 < (z + (ω : ℂ) ^ 2 / (z + γ)).re := by
  have h1 : 0 < (z + (γ : ℂ)).re := by simp; linarith
  have h0 : z + (γ : ℂ) ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have h2 : 0 < ((ω : ℂ) ^ 2 / (z + γ)).re := by
    rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos (pow_pos hω 2) (div_pos h1 (Complex.normSq_pos.mpr h0))
  rw [Complex.add_re]
  linarith

/-- The matrix `1 + D(z) Λ(z)` of Eq. (12) is invertible at every `z ≠ 0` with `Re z ≥ 0`, if the modes
are damped and the spectators are passive there, `Re (z χ_j(z)) ≥ 0`. This covers `z = λ > 0` and
`z = -iω`. -/
theorem dyson_isUnit_half_plane {M J : ℕ} (ω γ lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (hγ : ∀ k, 0 < γ k) (u : Fin M → Fin J → ℝ) (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hre : 0 ≤ z.re) (hχ : ∀ j, 0 ≤ (z * χ j).re) :
    IsUnit (1 + cavityDysonDiag ω γ z * spectatorLambda lam u χ) := by
  have hpos : ∀ k, 0 < (z + (ω k : ℂ) ^ 2 / (z + γ k)).re := fun k =>
    shifted_inv_re_pos (hω k) (hγ k) hre
  have hne : ∀ k, z + (γ k : ℂ) ≠ 0 := fun k h => by
    have := congrArg Complex.re h
    simp at this
    linarith [hγ k]
  have hden : ∀ k, z ^ 2 + z * γ k + (ω k : ℂ) ^ 2 =
      (z + γ k) * (z + (ω k : ℂ) ^ 2 / (z + γ k)) := fun k => by
    field_simp [hne k]
  have hden0 : ∀ k, z ^ 2 + z * γ k + (ω k : ℂ) ^ 2 ≠ 0 := fun k => by
    rw [hden k]
    refine mul_ne_zero (hne k) fun h => ?_
    have := hpos k
    rw [h] at this
    simp at this
  rw [← Matrix.mulVec_injective_iff_isUnit]
  rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro w hw
  rw [Matrix.mulVecLin_apply] at hw
  -- componentwise: `z w_k (z + ω²/(z+γ)) / ... `
  have hcomp : ∀ k, (z + (ω k : ℂ) ^ 2 / (z + γ k)) * w k =
      -(z * (spectatorLambda lam u χ).mulVec w k) := fun k => by
    have h := congrFun hw k
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
    simp only [Pi.add_apply, cavityDysonDiag, Matrix.mulVec_diagonal, Pi.zero_apply] at h
    have hw' : w k = -(cavityDysonScalar (ω k) (γ k) z *
        (spectatorLambda lam u χ).mulVec w k) := eq_neg_of_add_eq_zero_left h
    have hD : (z + (ω k : ℂ) ^ 2 / (z + γ k)) * cavityDysonScalar (ω k) (γ k) z = z := by
      unfold cavityDysonScalar
      rw [mul_div_assoc', div_eq_iff (hden0 k), hden k]
      ring
    calc (z + (ω k : ℂ) ^ 2 / (z + γ k)) * w k
        = -(((z + (ω k : ℂ) ^ 2 / (z + γ k)) * cavityDysonScalar (ω k) (γ k) z) *
            (spectatorLambda lam u χ).mulVec w k) := by
          conv_lhs => rw [hw']
          ring
      _ = _ := by rw [hD]
  set s : Fin J → ℂ := fun j => ∑ k, (lam k : ℂ) * u k j * w k with hs
  have hΛ : ∑ k, star (w k) * (spectatorLambda lam u χ).mulVec w k =
      ∑ j, χ j * ((‖s j‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ j, χ j * ((‖s j‖ ^ 2 : ℝ) : ℂ) =
        ∑ k, ∑ k', χ j * ((star ((lam k : ℂ) * u k j * w k)) * ((lam k' : ℂ) * u k' j * w k')) := by
      intro j
      have e : ((‖s j‖ ^ 2 : ℝ) : ℂ) = star (s j) * s j := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [e]
      change χ j * (star (∑ k, (lam k : ℂ) * u k j * w k) * ∑ k', (lam k' : ℂ) * u k' j * w k') = _
      rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    have h2 : ∀ k, star (w k) * (spectatorLambda lam u χ).mulVec w k =
        ∑ j, ∑ k', χ j * ((star ((lam k : ℂ) * u k j * w k)) * ((lam k' : ℂ) * u k' j * w k')) := by
      intro k
      rw [Finset.sum_comm]
      simp only [spectatorLambda, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_comm]
    exact (Finset.sum_congr rfl fun j _ => h1 j).symm
  have hsum : ∑ k, (z + (ω k : ℂ) ^ 2 / (z + γ k)) * ((‖w k‖ ^ 2 : ℝ) : ℂ) =
      -∑ j, z * χ j * ((‖s j‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ k, (z + (ω k : ℂ) ^ 2 / (z + γ k)) * ((‖w k‖ ^ 2 : ℝ) : ℂ) =
        -(z * (star (w k) * (spectatorLambda lam u χ).mulVec w k)) := fun k => by
      have e : ((‖w k‖ ^ 2 : ℝ) : ℂ) = star (w k) * w k := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      calc _ = star (w k) * ((z + (ω k : ℂ) ^ 2 / (z + γ k)) * w k) := by rw [e]; ring
        _ = _ := by rw [hcomp k]; ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_neg_distrib, ← Finset.mul_sum, hΛ,
      Finset.mul_sum]
    simp only [mul_assoc]
  have hre2 := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.neg_re, Complex.re_mul_ofReal] at hre2
  have hR : 0 ≤ ∑ j, (z * χ j).re * ‖s j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hχ j) (sq_nonneg _)
  have hL : ∀ k ∈ Finset.univ, 0 ≤ (z + (ω k : ℂ) ^ 2 / (z + γ k)).re * ‖w k‖ ^ 2 :=
    fun k _ => mul_nonneg (hpos k).le (sq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hL).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hL))
  funext k
  have h := hzero k (Finset.mem_univ k)
  have h2 : ‖w k‖ ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (hpos k).ne'
  simpa using h2

/-- Damped harmonic spectators with strength `f > 0` and damping `g > 0` are passive on the whole
closed right half-plane: `Re (z f/(z² + z g + Ω²)) ≥ 0` for `Re z ≥ 0`. -/
theorem damped_oscillator_passive_half_plane (f g Ω : ℝ) (hf : 0 < f) (hg : 0 < g) (hΩ : 0 < Ω)
    (z : ℂ) (hre : 0 ≤ z.re) : 0 ≤ (z * ((f : ℂ) / (z ^ 2 + z * g + (Ω : ℂ) ^ 2))).re := by
  by_cases hz : z = 0
  · simp [hz]
  have hg' : z + (g : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hq : 0 < (g + z + (Ω : ℂ) ^ 2 / z).re := by
    have h1 : 0 ≤ ((Ω : ℂ) ^ 2 / z).re := by
      rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
      exact mul_nonneg (sq_nonneg _) (div_nonneg hre (Complex.normSq_nonneg _))
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hq0 : (g + z + (Ω : ℂ) ^ 2 / z) ≠ 0 := fun h => by rw [h] at hq; simp at hq
  have e : z * ((f : ℂ) / (z ^ 2 + z * g + (Ω : ℂ) ^ 2)) = (f : ℂ) * (g + z + (Ω : ℂ) ^ 2 / z)⁻¹ := by
    have h2 : z ^ 2 + z * g + (Ω : ℂ) ^ 2 = z * (g + z + (Ω : ℂ) ^ 2 / z) := by
      field_simp
      ring
    rw [h2, mul_div_assoc', mul_div_mul_left _ _ hz, div_eq_mul_inv]
  rw [e, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_nonneg hf.le (div_nonneg hq.le (Complex.normSq_nonneg _))

end OpticalCavityChemistryParadox
