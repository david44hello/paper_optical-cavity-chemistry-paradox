-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators Matrix

/-! ### Two-sided bounds on an inverse quadratic form -/

/-- A positive definite `A` acts on `A⁻¹ v` by returning `v`. -/
private lemma mulVec_inv_mulVec {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef)
    (v : Fin M → ℝ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hA.det_pos.ne'),
    Matrix.one_mulVec]

/-- If `1 ≼ A`, then `vᵀ A⁻¹ v ≤ vᵀ v`. -/
private lemma inv_quad_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef)
    (hlow : ∀ w : Fin M → ℝ, w ⬝ᵥ w ≤ w ⬝ᵥ A *ᵥ w) (v : Fin M → ℝ) :
    v ⬝ᵥ A⁻¹ *ᵥ v ≤ v ⬝ᵥ v := by
  have hAx := mulVec_inv_mulVec hA v
  set x := A⁻¹ *ᵥ v
  have h1 := hlow x
  rw [hAx] at h1
  have h2 : 0 ≤ (x - v) ⬝ᵥ (x - v) := by
    simpa [dotProduct] using Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
      mul_self_nonneg (x k - v k)
  have h3 : (x - v) ⬝ᵥ (x - v) = x ⬝ᵥ x - 2 * (x ⬝ᵥ v) + v ⬝ᵥ v := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v x]
    ring
  rw [dotProduct_comm v x]
  linarith

/-- If `A ≼ c`, then `vᵀ v / c ≤ vᵀ A⁻¹ v`. This is the Cauchy--Schwarz inequality for `A`. -/
private lemma div_le_inv_quad {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 < c) (hup : ∀ w : Fin M → ℝ, w ⬝ᵥ A *ᵥ w ≤ c * (w ⬝ᵥ w)) (v : Fin M → ℝ) :
    v ⬝ᵥ v / c ≤ v ⬝ᵥ A⁻¹ *ᵥ v := by
  have hAx := mulVec_inv_mulVec hA v
  set x := A⁻¹ *ᵥ v
  have hsymm : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
  have hcross : x ⬝ᵥ A *ᵥ v = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hAx]
  have hnonneg : 0 ≤ (x - c⁻¹ • v) ⬝ᵥ A *ᵥ (x - c⁻¹ • v) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (x - c⁻¹ • v)
  have hexp : (x - c⁻¹ • v) ⬝ᵥ A *ᵥ (x - c⁻¹ • v) =
      v ⬝ᵥ x - 2 * c⁻¹ * (v ⬝ᵥ v) + c⁻¹ ^ 2 * (v ⬝ᵥ A *ᵥ v) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAx, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hcross,
      dotProduct_comm x v]
    simp only [smul_eq_mul]
    ring
  have hquad : c⁻¹ ^ 2 * (v ⬝ᵥ A *ᵥ v) ≤ c⁻¹ * (v ⬝ᵥ v) := by
    calc c⁻¹ ^ 2 * (v ⬝ᵥ A *ᵥ v) ≤ c⁻¹ ^ 2 * (c * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left (hup v) (sq_nonneg _)
      _ = c⁻¹ * (v ⬝ᵥ v) := by field_simp
  rw [div_eq_inv_mul]
  linarith

/-! ### The matrix `D⁻¹ + Λ` on the positive real axis -/

/-- The quadratic form of `Λ` is a sum of squares weighted by the spectator susceptibilities. -/
private lemma quad_spectatorLambdaReal {M J : ℕ} (lam : Fin M → ℝ) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℝ) (w : Fin M → ℝ) :
    w ⬝ᵥ spectatorLambdaReal lam u χ *ᵥ w =
      ∑ j, χ j * (∑ k, lam k * w k * u k j) ^ 2 := by
  have hright : ∀ j, χ j * (∑ k, lam k * w k * u k j) ^ 2 =
      ∑ k, ∑ k', χ j * ((lam k * w k * u k j) * (lam k' * w k' * u k' j)) := by
    intro j
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  simp only [hright, dotProduct, Matrix.mulVec, spectatorLambdaReal, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma cavityDysonScalarReal_pos {ω γ l : ℝ} (hγ : 0 ≤ γ) (hl : 0 < l) :
    0 < cavityDysonScalarReal ω γ l := by
  unfold cavityDysonScalarReal
  positivity

private lemma cavityDysonScalarReal_inv {ω γ l : ℝ} (hγ : 0 ≤ γ) (hl : 0 < l) :
    (cavityDysonScalarReal ω γ l)⁻¹ = 1 + ω ^ 2 / (l ^ 2 + l * γ) := by
  have hden : 0 < l ^ 2 + l * γ := by positivity
  unfold cavityDysonScalarReal
  rw [inv_div, add_div, div_self hden.ne']

private lemma one_le_inv_scalar {ω γ l : ℝ} (hγ : 0 ≤ γ) (hl : 0 < l) :
    1 ≤ (cavityDysonScalarReal ω γ l)⁻¹ := by
  rw [cavityDysonScalarReal_inv hγ hl]
  have : 0 ≤ ω ^ 2 / (l ^ 2 + l * γ) := by positivity
  linarith

private lemma inv_scalar_le {ω ω_max γ l : ℝ} (hω : 0 < ω) (hωm : ω ≤ ω_max) (hγ : 0 ≤ γ)
    (hl : 0 < l) : (cavityDysonScalarReal ω γ l)⁻¹ ≤ 1 + ω_max ^ 2 / l ^ 2 := by
  rw [cavityDysonScalarReal_inv hγ hl]
  have h1 : ω ^ 2 ≤ ω_max ^ 2 := pow_le_pow_left₀ hω.le hωm 2
  have h2 : l ^ 2 ≤ l ^ 2 + l * γ := le_add_of_nonneg_right (by positivity)
  have h3 : ω ^ 2 / (l ^ 2 + l * γ) ≤ ω_max ^ 2 / l ^ 2 :=
    div_le_div₀ (sq_nonneg _) h1 (by positivity) h2
  linarith

/-- The matrix `D⁻¹ + Λ`, whose inverse is the dressed propagator. -/
private noncomputable def dressedInv {M J : ℕ} (ω γ : Fin M → ℝ) (l : ℝ) (lam : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun k => (cavityDysonScalarReal (ω k) (γ k) l)⁻¹) + spectatorLambdaReal lam u χ

private lemma quad_dressedInv {M J : ℕ} (ω γ : Fin M → ℝ) (l : ℝ) (lam : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ) (w : Fin M → ℝ) :
    w ⬝ᵥ dressedInv ω γ l lam u χ *ᵥ w =
      ∑ k, (cavityDysonScalarReal (ω k) (γ k) l)⁻¹ * w k ^ 2 +
        ∑ j, χ j * (∑ k, lam k * w k * u k j) ^ 2 := by
  rw [dressedInv, Matrix.add_mulVec, dotProduct_add, quad_spectatorLambdaReal]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma dotProduct_self_eq {M : ℕ} (w : Fin M → ℝ) : w ⬝ᵥ w = ∑ k, w k ^ 2 :=
  Finset.sum_congr rfl fun k _ => (sq (w k)).symm

/-- `1 ≼ D⁻¹ + Λ`. -/
private lemma le_quad_dressedInv {M J : ℕ} {ω γ : Fin M → ℝ} {l : ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (hl : 0 < l) (lam : Fin M → ℝ) (u : Fin M → Fin J → ℝ) {χ : Fin J → ℝ} (hχ : ∀ j, 0 ≤ χ j)
    (w : Fin M → ℝ) : w ⬝ᵥ w ≤ w ⬝ᵥ dressedInv ω γ l lam u χ *ᵥ w := by
  rw [quad_dressedInv, dotProduct_self_eq]
  have h1 : ∑ k, w k ^ 2 ≤ ∑ k, (cavityDysonScalarReal (ω k) (γ k) l)⁻¹ * w k ^ 2 :=
    Finset.sum_le_sum fun k _ =>
      le_mul_of_one_le_left (sq_nonneg _) (one_le_inv_scalar (hγ k) hl)
  have h2 : 0 ≤ ∑ j, χ j * (∑ k, lam k * w k * u k j) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hχ j) (sq_nonneg _)
  linarith

private lemma posDef_dressedInv {M J : ℕ} {ω γ : Fin M → ℝ} {l : ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (hl : 0 < l) (lam : Fin M → ℝ) (u : Fin M → Fin J → ℝ) {χ : Fin J → ℝ} (hχ : ∀ j, 0 ≤ χ j) :
    (dressedInv ω γ l lam u χ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw => ?_⟩
  · refine Matrix.IsHermitian.add (Matrix.isHermitian_diagonal _) ?_
    ext k k'
    simp only [Matrix.conjTranspose_apply, star_trivial, spectatorLambdaReal, Matrix.of_apply]
    rw [mul_comm (lam k') (lam k)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [star_trivial]
    refine lt_of_lt_of_le ?_ (le_quad_dressedInv hγ hl lam u hχ w)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    rw [dotProduct_self_eq]
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by
      have : w k ≠ 0 := hk
      positivity⟩

/-- The kernel is the quadratic form of `(D⁻¹ + Λ)⁻¹`. -/
private lemma kernel_eq {M J : ℕ} {ω γ : Fin M → ℝ} {l : ℝ} (hγ : ∀ k, 0 ≤ γ k) (hl : 0 < l)
    (MC : ℝ) (v lam : Fin M → ℝ) (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ) :
    matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l) (spectatorLambdaReal lam u χ) l =
      (l * MC)⁻¹ * (v ⬝ᵥ (dressedInv ω γ l lam u χ)⁻¹ *ᵥ v) := by
  have hd : ∀ k, cavityDysonScalarReal (ω k) (γ k) l ≠ 0 := fun k =>
    (cavityDysonScalarReal_pos (hγ k) hl).ne'
  have hDD : cavityDysonDiagReal ω γ l *
      Matrix.diagonal (fun k => (cavityDysonScalarReal (ω k) (γ k) l)⁻¹) = 1 := by
    rw [cavityDysonDiagReal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hd k)
  have hdet : IsUnit (cavityDysonDiagReal ω γ l).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ hDD)
  have hfac : 1 + cavityDysonDiagReal ω γ l * spectatorLambdaReal lam u χ =
      cavityDysonDiagReal ω γ l * dressedInv ω γ l lam u χ := by
    rw [dressedInv, Matrix.mul_add, hDD]
  rw [matrixDysonKernelReal, hfac, Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Under the Gram bound, `D⁻¹ + Λ ≼ 1 + ω_max²/l² + α_max κ χ_max`. -/
private lemma quad_dressedInv_le {M J N : ℕ} (hN : 0 < N) {α_max κ χ_max ω_max l : ℝ}
    (hκ : 0 ≤ κ) (hl : 0 < l) {α ω γ : Fin M → ℝ} {u : Fin M → Fin J → ℝ} {χ : Fin J → ℝ}
    (hα0 : ∀ k, 0 ≤ α k) (hα : ∀ k, α k ≤ α_max) (hω : ∀ k, 0 < ω k ∧ ω k ≤ ω_max)
    (hγ : ∀ k, 0 ≤ γ k) (hχ : ∀ j, 0 ≤ χ j ∧ χ j ≤ χ_max) (hχm : 0 ≤ χ_max)
    (hG : ∀ w : Fin M → ℝ, ∑ j, (∑ k, w k * u k j) ^ 2 ≤ κ * N * ∑ k, w k ^ 2)
    (w : Fin M → ℝ) :
    w ⬝ᵥ dressedInv ω γ l (fun k => Real.sqrt (α k / N)) u χ *ᵥ w ≤
      (1 + ω_max ^ 2 / l ^ 2 + α_max * κ * χ_max) * (w ⬝ᵥ w) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [quad_dressedInv, dotProduct_self_eq]
  have h1 : ∑ k, (cavityDysonScalarReal (ω k) (γ k) l)⁻¹ * w k ^ 2 ≤
      (1 + ω_max ^ 2 / l ^ 2) * ∑ k, w k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (inv_scalar_le (hω k).1 (hω k).2 (hγ k) hl) (sq_nonneg _)
  have h2 : ∑ j, χ j * (∑ k, Real.sqrt (α k / N) * w k * u k j) ^ 2 ≤
      χ_max * ∑ j, (∑ k, Real.sqrt (α k / N) * w k * u k j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hχ j).2 (sq_nonneg _)
  have h3 : ∑ k, (Real.sqrt (α k / N) * w k) ^ 2 ≤ α_max / N * ∑ k, w k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hα0 k) hN'.le)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hα k) hN'.le) (sq_nonneg _)
  have h4 : ∑ j, (∑ k, Real.sqrt (α k / N) * w k * u k j) ^ 2 ≤
      κ * N * (α_max / N * ∑ k, w k ^ 2) :=
    (hG fun k => Real.sqrt (α k / N) * w k).trans
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ hN'.le))
  have h5 : χ_max * (κ * N * (α_max / N * ∑ k, w k ^ 2)) =
      α_max * κ * χ_max * ∑ k, w k ^ 2 := by
    field_simp
  have h6 := mul_le_mul_of_nonneg_left h4 hχm
  rw [h5] at h6
  rw [add_mul]
  linarith

/-! ### The scaling bounds -/

/-- **Theorem 3.3(a), `M N_TS/N` scaling for well-conditioned Gram matrices.** On the positive real
axis, let the largest eigenvalue of the spectator Gram matrix be at most `κ N`, let the couplings
obey `0 < α_min ≤ α_k ≤ α_max` and `λ_k² = α_k/N`, let the reacting unit consist of `N_TS` concerted
dipoles with slope `μ₀` and mass `m₀` each and a profile `u_min ≤ |u_k(r_C)| ≤ u_max`, and let the
frequencies, the dampings and the spectator responses obey `ω_k ≤ ω_max`, `γ_k ≥ 0` and
`0 ≤ χ_j ≤ χ_max`. Then the dressed kernel is at least `c M N_TS/N` and at most `C M N_TS/N`. The
numbers `c` and `C` do not depend on `M`, `N` or `N_TS`. Here `c > 0` if also `u_min > 0` and
`μ₀ ≠ 0`, and otherwise `c = 0`. The upper bound uses no condition on the Gram matrix. -/
theorem gram_scaling {M J N : ℕ} (hN : 0 < N) (N_TS : ℕ) (hTS : 0 < N_TS)
    (α_min α_max u_min u_max κ χ_max ω_max m0 μ0 l : ℝ) (hαm : 0 < α_min) (hum : 0 ≤ u_min)
    (hκ : 0 ≤ κ) (hm0 : 0 < m0) (hl : 0 < l) (α ω γ uC : Fin M → ℝ) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℝ) (hα : ∀ k, α_min ≤ α k ∧ α k ≤ α_max) (hω : ∀ k, 0 < ω k ∧ ω k ≤ ω_max)
    (hγ : ∀ k, 0 ≤ γ k) (huC : ∀ k, u_min ≤ |uC k| ∧ |uC k| ≤ u_max)
    (hχ : ∀ j, 0 ≤ χ j ∧ χ j ≤ χ_max) (hχm : 0 ≤ χ_max) :
    let lam : Fin M → ℝ := fun k => Real.sqrt (α k / N)
    let K := matrixDysonKernelReal (N_TS * m0) (fun k => lam k * (uC k * (N_TS * μ0)))
      (cavityDysonDiagReal ω γ l) (spectatorLambdaReal lam u χ) l
    K ≤ α_max * u_max ^ 2 * μ0 ^ 2 / (m0 * l) * (M * N_TS / N) ∧
      ((∀ w : Fin M → ℝ, ∑ j, (∑ k, w k * u k j) ^ 2 ≤ κ * N * ∑ k, w k ^ 2) →
        α_min * u_min ^ 2 * μ0 ^ 2 / (m0 * l * (1 + ω_max ^ 2 / l ^ 2 + α_max * κ * χ_max)) *
          (M * N_TS / N) ≤ K) := by
  intro lam K
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT' : (0 : ℝ) < N_TS := Nat.cast_pos.mpr hTS
  have hα0 : ∀ k, 0 ≤ α k := fun k => hαm.le.trans (hα k).1
  have hpre : 0 ≤ (l * (N_TS * m0))⁻¹ := by positivity
  have hposdef := posDef_dressedInv (ω := ω) hγ hl lam u fun j => (hχ j).1
  set v : Fin M → ℝ := fun k => lam k * (uC k * (N_TS * μ0)) with hv
  have hK : K = (l * (N_TS * m0))⁻¹ * (v ⬝ᵥ (dressedInv ω γ l lam u χ)⁻¹ *ᵥ v) :=
    kernel_eq hγ hl _ v lam u χ
  have hvsq : ∀ k, v k ^ 2 = α k / N * (|uC k| ^ 2 * (N_TS * μ0) ^ 2) := by
    intro k
    simp only [hv, lam]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hα0 k) hN'.le), mul_pow, sq_abs]
  constructor
  · have hsum : v ⬝ᵥ v ≤ M * (α_max / N * (u_max ^ 2 * (N_TS * μ0) ^ 2)) := by
      rw [dotProduct_self_eq]
      refine (Finset.sum_le_card_nsmul Finset.univ _
        (α_max / N * (u_max ^ 2 * (N_TS * μ0) ^ 2)) fun k _ => ?_).trans_eq (by simp)
      rw [hvsq k]
      have h1 : |uC k| ^ 2 ≤ u_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (huC k).2 2
      have h2 : α k / N ≤ α_max / N := div_le_div_of_nonneg_right (hα k).2 hN'.le
      exact mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (by positivity)
        ((div_nonneg (hα0 k) hN'.le).trans h2)
    calc K ≤ (l * (N_TS * m0))⁻¹ * (M * (α_max / N * (u_max ^ 2 * (N_TS * μ0) ^ 2))) := by
          rw [hK]
          exact mul_le_mul_of_nonneg_left ((inv_quad_le hposdef
            (le_quad_dressedInv hγ hl lam u fun j => (hχ j).1) v).trans hsum) hpre
      _ = α_max * u_max ^ 2 * μ0 ^ 2 / (m0 * l) * (M * N_TS / N) := by
          field_simp
  · intro hG
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      rw [hK]
      simp
    have hαM : 0 ≤ α_max := (hα0 ⟨0, hM⟩).trans (hα ⟨0, hM⟩).2
    set c := 1 + ω_max ^ 2 / l ^ 2 + α_max * κ * χ_max with hcdef
    have hc : 0 < c := by positivity
    have hsum : M * (α_min / N * (u_min ^ 2 * (N_TS * μ0) ^ 2)) ≤ v ⬝ᵥ v := by
      rw [dotProduct_self_eq]
      refine le_trans (le_of_eq (by simp)) (Finset.card_nsmul_le_sum Finset.univ _
        (α_min / N * (u_min ^ 2 * (N_TS * μ0) ^ 2)) fun k _ => ?_)
      rw [hvsq k]
      have h1 : u_min ^ 2 ≤ |uC k| ^ 2 := pow_le_pow_left₀ hum (huC k).1 2
      have h2 : α_min / N ≤ α k / N := div_le_div_of_nonneg_right (hα k).1 hN'.le
      exact mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (by positivity)
        (div_nonneg (hα0 k) hN'.le)
    have hquad : v ⬝ᵥ v / c ≤ v ⬝ᵥ (dressedInv ω γ l lam u χ)⁻¹ *ᵥ v :=
      div_le_inv_quad hposdef hc
        (quad_dressedInv_le hN hκ hl hα0 (fun k => (hα k).2) hω hγ hχ hχm hG) v
    calc α_min * u_min ^ 2 * μ0 ^ 2 / (m0 * l * c) * (M * N_TS / N)
        = (l * (N_TS * m0))⁻¹ * (M * (α_min / N * (u_min ^ 2 * (N_TS * μ0) ^ 2)) / c) := by
          field_simp
      _ ≤ K := by
          rw [hK]
          exact mul_le_mul_of_nonneg_left
            ((div_le_div_of_nonneg_right hsum hc.le).trans hquad) hpre

end OpticalCavityChemistryParadox
