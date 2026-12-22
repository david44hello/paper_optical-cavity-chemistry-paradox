-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics
import OpticalCavityChemistryParadox.Phys.DysonHalfPlane
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators Matrix

private lemma shifted_re_lower {ω γ ω_min γ_min γ_max : ℝ} (hωm : 0 < ω_min) (hγm : 0 < γ_min)
    (hω : ω_min ≤ ω) (hγ : γ_min ≤ γ) (hγ' : γ ≤ γ_max) {z : ℂ} (hre : 0 ≤ z.re) :
    ω_min ^ 2 * γ_min / (‖z‖ + γ_max) ^ 2 ≤ (z + (ω : ℂ) ^ 2 / (z + γ)).re := by
  have hγ0 : 0 < γ := hγm.trans_le hγ
  have h1 : γ_min ≤ (z + (γ : ℂ)).re := by simp; linarith
  have h0 : z + (γ : ℂ) ≠ 0 := fun h => by rw [h] at h1; simp at h1; linarith
  have hn : 0 < Complex.normSq (z + γ) := Complex.normSq_pos.mpr h0
  have hle : Complex.normSq (z + γ) ≤ (‖z‖ + γ_max) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
    rw [Complex.norm_of_nonneg hγ0.le]
    linarith
  have e : ((ω : ℂ) ^ 2 / (z + γ)).re = ω ^ 2 * ((z + (γ : ℂ)).re / Complex.normSq (z + γ)) := by
    rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  have h2 : ω_min ^ 2 * γ_min / (‖z‖ + γ_max) ^ 2 ≤
      ω ^ 2 * ((z + (γ : ℂ)).re / Complex.normSq (z + γ)) := by
    rw [mul_div_assoc]
    have hω2 : ω_min ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ hωm.le hω 2
    have h3 : γ_min / (‖z‖ + γ_max) ^ 2 ≤ (z + (γ : ℂ)).re / Complex.normSq (z + γ) :=
      div_le_div₀ (hγm.le.trans h1) h1 hn hle
    exact mul_le_mul hω2 h3 (by positivity) (sq_nonneg _)
  rw [Complex.add_re, e]
  linarith

/-- **Theorem 3.3(a), `O(M N_TS/N)` for every spectator profile on the closed right half-plane.**
Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, let the reacting unit consist of `N_TS` concerted dipoles
with a profile `|u_k(r_C)| ≤ u_max`, and let `ω_k ≥ ω_min > 0` and `γ_min ≤ γ_k ≤ γ_max` with
`γ_min > 0`. For spectators that are passive at `z`, `Re (z χ_j(z)) ≥ 0`, the dressed kernel obeys
`|K̂(z)| ≤ C(z) M N_TS/N` at every `z ≠ 0` with `Re z ≥ 0`, whatever the spectator Gram matrix is.
The constant depends on `z`, on these bounds, and on the dipole slope `μ₀` and the mass `m₀` per
molecule of the reacting unit. It does not depend on `M`, `N` or `N_TS`. This includes `z = λ > 0`
and `z = -iω`. -/
theorem kernel_half_plane_bound {M J N : ℕ} (hN : 0 < N) (N_TS : ℕ) (hTS : 0 < N_TS)
    (α_max u_max ω_min γ_min γ_max m0 μ0 : ℝ) (hωm : 0 < ω_min) (hγm : 0 < γ_min) (hm0 : 0 < m0)
    (α ω γ uC : Fin M → ℝ) (u : Fin M → Fin J → ℝ) (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hre : 0 ≤ z.re) (hα : ∀ k, 0 ≤ α k ∧ α k ≤ α_max) (hω : ∀ k, ω_min ≤ ω k)
    (hγ : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (huC : ∀ k, |uC k| ≤ u_max)
    (hχ : ∀ j, 0 ≤ (z * χ j).re) :
    ‖matrixDysonKernel (N_TS * m0) (fun k => Real.sqrt (α k / N) * (uC k * (N_TS * μ0)))
        (cavityDysonDiag ω γ z) (spectatorLambda (fun k => Real.sqrt (α k / N)) u χ) z‖ ≤
      α_max * u_max ^ 2 * μ0 ^ 2 * (‖z‖ + γ_max) ^ 2 / (m0 * ω_min ^ 2 * γ_min) *
        (M * N_TS / N) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT' : (0 : ℝ) < N_TS := by exact_mod_cast hTS
  have hω0 : ∀ k, 0 < ω k := fun k => hωm.trans_le (hω k)
  have hγ0 : ∀ k, 0 < γ k := fun k => hγm.trans_le (hγ k).1
  rcases isEmpty_or_nonempty (Fin M) with hM | ⟨⟨k0⟩⟩
  · have hM0 : M = 0 := by
      rcases Nat.eq_zero_or_pos M with h | h
      · exact h
      · exact (hM.false ⟨0, h⟩).elim
    subst hM0
    simp [matrixDysonKernel, dotProduct]
  have hγmax : 0 < γ_max := hγm.trans_le ((hγ k0).1.trans (hγ k0).2)
  set lam : Fin M → ℝ := fun k => Real.sqrt (α k / N) with hlam
  set v : Fin M → ℝ := fun k => lam k * (uC k * (N_TS * μ0)) with hv
  set D := cavityDysonDiag ω γ z with hD
  set Λ := spectatorLambda lam u χ with hΛ
  set c : ℝ := ω_min ^ 2 * γ_min / (‖z‖ + γ_max) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hunit : IsUnit (1 + D * Λ) := dyson_isUnit_half_plane ω γ lam hω0 hγ0 u χ z hz hre hχ
  set y : Fin M → ℂ := ((1 + D * Λ)⁻¹ * D).mulVec (fun k => (v k : ℂ)) with hy
  have hyeq : (1 + D * Λ).mulVec y = D.mulVec (fun k => (v k : ℂ)) := by
    rw [hy, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mul]
  have hne : ∀ k, z + (γ k : ℂ) ≠ 0 := fun k h => by
    have := congrArg Complex.re h
    simp at this
    linarith [hγ0 k]
  have hlow : ∀ k, c ≤ (z + (ω k : ℂ) ^ 2 / (z + γ k)).re := fun k =>
    shifted_re_lower hωm hγm (hω k) (hγ k).1 (hγ k).2 hre
  have hden : ∀ k, z ^ 2 + z * γ k + (ω k : ℂ) ^ 2 =
      (z + γ k) * (z + (ω k : ℂ) ^ 2 / (z + γ k)) := fun k => by field_simp [hne k]
  have hden0 : ∀ k, z ^ 2 + z * γ k + (ω k : ℂ) ^ 2 ≠ 0 := fun k => by
    rw [hden k]
    refine mul_ne_zero (hne k) fun h => ?_
    have := hcpos.trans_le (hlow k)
    rw [h] at this
    simp at this
  have hcomp : ∀ k, (z + (ω k : ℂ) ^ 2 / (z + γ k)) * y k =
      z * v k - z * Λ.mulVec y k := fun k => by
    have h := congrFun hyeq k
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
    simp only [Pi.add_apply, hD, cavityDysonDiag, Matrix.mulVec_diagonal] at h
    have hS : (z + (ω k : ℂ) ^ 2 / (z + γ k)) * cavityDysonScalar (ω k) (γ k) z = z := by
      unfold cavityDysonScalar
      rw [mul_div_assoc', div_eq_iff (hden0 k), hden k]
      ring
    have h' : y k = cavityDysonScalar (ω k) (γ k) z * v k -
        cavityDysonScalar (ω k) (γ k) z * Λ.mulVec y k := eq_sub_of_add_eq h
    calc (z + (ω k : ℂ) ^ 2 / (z + γ k)) * y k
        = ((z + (ω k : ℂ) ^ 2 / (z + γ k)) * cavityDysonScalar (ω k) (γ k) z) *
            (v k - Λ.mulVec y k) := by
          conv_lhs => rw [h']
          ring
      _ = _ := by rw [hS]; ring
  set s : Fin J → ℂ := fun j => ∑ k, (lam k : ℂ) * u k j * y k with hs
  have hquad : ∑ k, star (y k) * Λ.mulVec y k = ∑ j, χ j * ((‖s j‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ j, χ j * ((‖s j‖ ^ 2 : ℝ) : ℂ) =
        ∑ k, ∑ k', χ j * ((star ((lam k : ℂ) * u k j * y k)) * ((lam k' : ℂ) * u k' j * y k')) := by
      intro j
      have e : ((‖s j‖ ^ 2 : ℝ) : ℂ) = star (s j) * s j := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [e]
      change χ j * (star (∑ k, (lam k : ℂ) * u k j * y k) * ∑ k', (lam k' : ℂ) * u k' j * y k') = _
      rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    have h2 : ∀ k, star (y k) * Λ.mulVec y k =
        ∑ j, ∑ k', χ j * ((star ((lam k : ℂ) * u k j * y k)) * ((lam k' : ℂ) * u k' j * y k')) := by
      intro k
      rw [Finset.sum_comm]
      simp only [hΛ, spectatorLambda, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_comm]
    exact (Finset.sum_congr rfl fun j _ => h1 j).symm
  have hsum : ∑ k, (z + (ω k : ℂ) ^ 2 / (z + γ k)) * ((‖y k‖ ^ 2 : ℝ) : ℂ) =
      z * ∑ k, star (y k) * v k - ∑ j, z * χ j * ((‖s j‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ k, (z + (ω k : ℂ) ^ 2 / (z + γ k)) * ((‖y k‖ ^ 2 : ℝ) : ℂ) =
        z * (star (y k) * v k) - z * (star (y k) * Λ.mulVec y k) := fun k => by
      have e : ((‖y k‖ ^ 2 : ℝ) : ℂ) = star (y k) * y k := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      calc _ = star (y k) * ((z + (ω k : ℂ) ^ 2 / (z + γ k)) * y k) := by rw [e]; ring
        _ = _ := by rw [hcomp k]; ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hquad, Finset.mul_sum (f := fun j => χ j * ((‖s j‖ ^ 2 : ℝ) : ℂ))]
    simp only [mul_assoc]
  have hre2 := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.sub_re, Complex.re_mul_ofReal] at hre2
  have hR : 0 ≤ ∑ j, (z * χ j).re * ‖s j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hχ j) (sq_nonneg _)
  set Y : ℝ := ∑ k, ‖y k‖ ^ 2 with hY
  set V : ℝ := ∑ k, v k ^ 2 with hV
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun k _ => sq_nonneg _
  -- Cauchy--Schwarz for `∑ conj(y) v` and for `∑ v y`
  have hcs : ∀ f : Fin M → ℂ, (∀ k, ‖f k‖ = ‖y k‖) →
      ‖∑ k, f k * v k‖ ≤ Real.sqrt Y * Real.sqrt V := fun f hf => by
    refine (norm_sum_le _ _).trans ?_
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => ‖y k‖) (fun k => |v k|)
    simp only [sq_abs] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
    rw [norm_mul, hf k, Complex.norm_real, Real.norm_eq_abs]
  have hcY : c * Y ≤ ‖z‖ * (Real.sqrt Y * Real.sqrt V) := by
    have h1 : c * Y ≤ ∑ k, (z + (ω k : ℂ) ^ 2 / (z + γ k)).re * ‖y k‖ ^ 2 := by
      rw [hY, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hlow k) (sq_nonneg _)
    have h2 : (z * ∑ k, star (y k) * v k).re ≤ ‖z‖ * (Real.sqrt Y * Real.sqrt V) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hcs (fun k => star (y k)) fun k => norm_star _)
        (norm_nonneg _)
    linarith
  have hsqY : c * Real.sqrt Y ≤ ‖z‖ * Real.sqrt V := by
    rcases (Real.sqrt_nonneg Y).eq_or_lt with h | h
    · rw [← h]; simp; positivity
    · have h3 : c * Y = c * Real.sqrt Y * Real.sqrt Y := by
        rw [mul_assoc, Real.mul_self_sqrt hY0]
      refine le_of_mul_le_mul_right ?_ h
      calc c * Real.sqrt Y * Real.sqrt Y = c * Y := h3.symm
        _ ≤ _ := hcY
        _ = _ := by ring
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hvy : ‖∑ k, (v k : ℂ) * y k‖ ≤ ‖z‖ * V / c := by
    have h1 : ‖∑ k, (v k : ℂ) * y k‖ ≤ Real.sqrt Y * Real.sqrt V := by
      have := hcs y fun _ => rfl
      simpa only [mul_comm] using this
    refine h1.trans ?_
    rw [le_div_iff₀ hcpos]
    calc Real.sqrt Y * Real.sqrt V * c = (c * Real.sqrt Y) * Real.sqrt V := by ring
      _ ≤ (‖z‖ * Real.sqrt V) * Real.sqrt V :=
        mul_le_mul_of_nonneg_right hsqY (Real.sqrt_nonneg _)
      _ = ‖z‖ * V := by rw [mul_assoc, Real.mul_self_sqrt hV0]
  have hVle : V ≤ α_max * u_max ^ 2 * (N_TS * μ0) ^ 2 * (M / N) := by
    have h1 : ∀ k ∈ Finset.univ, v k ^ 2 ≤ α_max / N * (u_max ^ 2 * (N_TS * μ0) ^ 2) := by
      intro k _
      have h2 : v k ^ 2 = α k / N * (uC k ^ 2 * (N_TS * μ0) ^ 2) := by
        simp only [hv, hlam]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (hα k).1 hN'.le), mul_pow]
      rw [h2]
      have h3 : uC k ^ 2 ≤ u_max ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (huC k) 2
      have h4 : α k / N ≤ α_max / N := div_le_div_of_nonneg_right (hα k).2 hN'.le
      exact mul_le_mul h4 (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) (by positivity)
        (div_nonneg ((hα k).1.trans (hα k).2) hN'.le)
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hK : matrixDysonKernel (N_TS * m0) v D Λ z =
      (z * ((N_TS * m0 : ℝ) : ℂ))⁻¹ * ∑ k, (v k : ℂ) * y k := rfl
  rw [hK, norm_mul, norm_inv, norm_mul, Complex.norm_of_nonneg (by positivity)]
  calc (‖z‖ * (N_TS * m0))⁻¹ * ‖∑ k, (v k : ℂ) * y k‖
      ≤ (‖z‖ * (N_TS * m0))⁻¹ * (‖z‖ * (α_max * u_max ^ 2 * (N_TS * μ0) ^ 2 * (M / N)) / c) := by
        refine mul_le_mul_of_nonneg_left (hvy.trans ?_) (by positivity)
        gcongr
    _ = _ := by
        rw [hc]
        field_simp

end OpticalCavityChemistryParadox
