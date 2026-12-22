-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Core
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace OpticalCavityChemistryParadox.Proofs

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ### Helper lemmas for Matrix Dyson, Frobenius bounds, and Loewner monotonicity -/

private lemma opNormLe_of_frobenius {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hF : frobeniusNormSq A ≤ B ^ 2) : OpNormLe A B := by
  refine ⟨hB, fun v => ?_⟩
  have hrow : ∀ k : Fin M,
      ‖A.mulVec v k‖ ^ 2 ≤ (∑ k' : Fin M, ‖A k k'‖ ^ 2) * (∑ k' : Fin M, ‖v k'‖ ^ 2) := by
    intro k
    have htri : ‖A.mulVec v k‖ ≤ ∑ k' : Fin M, ‖A k k'‖ * ‖v k'‖ := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        ‖∑ k' : Fin M, A k k' * v k'‖ ≤ ∑ k' : Fin M, ‖A k k' * v k'‖ := norm_sum_le _ _
        _ = ∑ k' : Fin M, ‖A k k'‖ * ‖v k'‖ :=
          Finset.sum_congr rfl fun k' _ => norm_mul _ _
    have hsq1 : ‖A.mulVec v k‖ ^ 2 ≤ (∑ k' : Fin M, ‖A k k'‖ * ‖v k'‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k' => ‖A k k'‖) (fun k' => ‖v k'‖))
  calc
    ∑ k : Fin M, ‖A.mulVec v k‖ ^ 2
        ≤ ∑ k : Fin M, (∑ k' : Fin M, ‖A k k'‖ ^ 2) * (∑ k' : Fin M, ‖v k'‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => hrow k
    _ = frobeniusNormSq A * (∑ k' : Fin M, ‖v k'‖ ^ 2) := by
          rw [← Finset.sum_mul]; rfl
    _ ≤ B ^ 2 * (∑ k' : Fin M, ‖v k'‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hF (Finset.sum_nonneg fun k' _ => sq_nonneg _)

private lemma norm_sq_sum_complex_real_coeff {N : ℕ} (c : Fin N → ℝ) (z : Fin N → ℂ) :
    ‖∑ j : Fin N, (c j : ℂ) * z j‖ ^ 2 =
      ∑ j : Fin N, ∑ j' : Fin N, c j * c j' * (star (z j) * z j').re := by
  have h1 : (‖∑ j : Fin N, (c j : ℂ) * z j‖ ^ 2 : ℝ) =
      (star (∑ j : Fin N, (c j : ℂ) * z j) * (∑ j' : Fin N, (c j' : ℂ) * z j')).re := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, star_sum, Finset.sum_mul]
  simp only [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun j' _ => ?_
  have hstar : star ((c j : ℂ) * z j) = (c j : ℂ) * star (z j) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [hstar]
  have hmul : (c j : ℂ) * star (z j) * ((c j' : ℂ) * z j') =
      ((c j * c j' : ℝ) : ℂ) * (star (z j) * z j') := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul]

private lemma posDef_isUnit_det_real {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef) :
    IsUnit A.det :=
  IsUnit.mk0 A.det (ne_of_gt hA.det_pos)

/-- Elementary 3-line Loewner inverse monotonicity for real symmetric positive-definite matrices:
`0 ≺ A ≼ B → vᵀ B⁻¹ v ≤ vᵀ A⁻¹ v`. -/
private lemma loewner_inv_le {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ x : Fin M → ℝ, x ⬝ᵥ A.mulVec x ≤ x ⬝ᵥ B.mulVec x)
    (v : Fin M → ℝ) :
    v ⬝ᵥ B⁻¹.mulVec v ≤ v ⬝ᵥ A⁻¹.mulVec v := by
  have hAu : A.mulVec (A⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (posDef_isUnit_det_real hA), Matrix.one_mulVec]
  have hBw : B.mulVec (B⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (posDef_isUnit_det_real hB), Matrix.one_mulVec]
  set u := A⁻¹.mulVec v
  set w := B⁻¹.mulVec v
  have hsymA : Aᵀ = A := by
    ext i j
    have h := congr_fun (congr_fun hA.isHermitian i) j
    simpa [Matrix.conjTranspose_apply] using h
  have hquad_nn : 0 ≤ (u - w) ⬝ᵥ A.mulVec (u - w) := by
    by_cases h0 : u - w = 0
    · simp [h0]
    · exact le_of_lt (by simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 h0)
  have hcross : u ⬝ᵥ A.mulVec w = w ⬝ᵥ v := by
    calc
      u ⬝ᵥ A.mulVec w = (u ᵥ* A) ⬝ᵥ w := Matrix.dotProduct_mulVec u A w
      _ = (Aᵀ.mulVec u) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
      _ = (A.mulVec u) ⬝ᵥ w := by rw [hsymA]
      _ = v ⬝ᵥ w := by rw [hAu]
      _ = w ⬝ᵥ v := dotProduct_comm _ _
  have hexp : (u - w) ⬝ᵥ A.mulVec (u - w) =
      u ⬝ᵥ v - 2 * (w ⬝ᵥ v) + w ⬝ᵥ A.mulVec w := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hAu, hcross]
    ring
  have hle : w ⬝ᵥ A.mulVec w ≤ w ⬝ᵥ v := by
    have := hAB w
    rwa [hBw] at this
  have huv : u ⬝ᵥ v = v ⬝ᵥ u := dotProduct_comm _ _
  have hwv : w ⬝ᵥ v = v ⬝ᵥ w := dotProduct_comm _ _
  linarith

private lemma posDef_of_diag_pos {M : ℕ} {d : Fin M → ℝ} (hd : ∀ k, 0 < d k) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro x hx
    obtain ⟨k0, hk0⟩ : ∃ k0, x k0 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
    · have : x k * (d k * x k) = d k * (x k) ^ 2 := by ring
      rw [this]; exact mul_nonneg (le_of_lt (hd k)) (sq_nonneg _)
    · have : x k0 * (d k0 * x k0) = d k0 * (x k0) ^ 2 := by ring
      rw [this]; exact mul_pos (hd k0) (sq_pos_of_ne_zero hk0)

private lemma posSemidef_spectatorLambdaReal {M Nspec : ℕ} (lam : Fin M → ℝ)
    (u : Fin M → Fin Nspec → ℝ) (χ : Fin Nspec → ℝ) (hχ : ∀ j, 0 ≤ χ j) :
    (spectatorLambdaReal lam u χ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext k k'
    simp only [Matrix.conjTranspose_apply, star_trivial, spectatorLambdaReal, Matrix.of_apply]
    have : ∑ j : Fin Nspec, u k' j * u k j * χ j = ∑ j : Fin Nspec, u k j * u k' j * χ j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  · intro x
    simp only [star_trivial, dotProduct, Matrix.mulVec, spectatorLambdaReal, Matrix.of_apply]
    have hrew : ∑ k : Fin M, x k * ∑ k' : Fin M,
        (lam k * lam k' * ∑ j : Fin Nspec, u k j * u k' j * χ j) * x k' =
        ∑ j : Fin Nspec, χ j * (∑ k : Fin M, lam k * u k j * x k) ^ 2 := by
      have hA : ∑ k : Fin M, x k * ∑ k' : Fin M,
          (lam k * lam k' * ∑ j : Fin Nspec, u k j * u k' j * χ j) * x k' =
          ∑ k : Fin M, ∑ k' : Fin M, ∑ j : Fin Nspec,
            χ j * (lam k * u k j * x k) * (lam k' * u k' j * x k') := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hB : ∑ j : Fin Nspec, χ j * (∑ k : Fin M, lam k * u k j * x k) ^ 2 =
          ∑ j : Fin Nspec, ∑ k : Fin M, ∑ k' : Fin M,
            χ j * (lam k * u k j * x k) * (lam k' * u k' j * x k') := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => by ring
      rw [hA, hB]
      trans ∑ k : Fin M, ∑ j : Fin Nspec, ∑ k' : Fin M,
          χ j * (lam k * u k j * x k) * (lam k' * u k' j * x k')
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hrew]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hχ j) (sq_nonneg _)

private lemma matrixDyson_eq_inv_sum {M : ℕ} (d : Fin M → ℝ) (hd : ∀ k, 0 < d k)
    (Λ : Matrix (Fin M) (Fin M) ℝ)
    (hpos : (Matrix.diagonal (fun k => (d k)⁻¹) + Λ).PosDef) :
    (1 + Matrix.diagonal d * Λ)⁻¹ * Matrix.diagonal d =
      (Matrix.diagonal (fun k => (d k)⁻¹) + Λ)⁻¹ := by
  set D := Matrix.diagonal d
  set Dinv := Matrix.diagonal (fun k => (d k)⁻¹)
  have hDinvD : Dinv * D = 1 := by
    ext i j
    simp only [Dinv, D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (ne_of_gt (hd i))]
    · simp [hij]
  have hDDinv : D * Dinv = 1 := by
    ext i j
    simp only [Dinv, D, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (ne_of_gt (hd i))]
    · simp [hij]
  have hfac : 1 + D * Λ = D * (Dinv + Λ) := by
    rw [Matrix.mul_add, hDDinv]
  have hmul : (1 + D * Λ) * ((Dinv + Λ)⁻¹ * Dinv) = 1 := by
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (Dinv + Λ),
      Matrix.mul_nonsing_inv _ (posDef_isUnit_det_real hpos), Matrix.one_mul, hDDinv]
  have hinv : (1 + D * Λ)⁻¹ = (Dinv + Λ)⁻¹ * Dinv := Matrix.inv_eq_right_inv hmul
  rw [hinv, Matrix.mul_assoc, hDinvD, Matrix.mul_one]

/-! ### Main Theorems of Theorem 3.3(a) Parts 1 & 2 -/

theorem thm_3_3a_matrix_dyson_and_screening :
    (∀ {M : ℕ} (MC : ℝ) (ω γ lam μ'_C : Fin M → ℝ) (z Q_C : ℂ) (Λ : Matrix (Fin M) (Fin M) ℂ)
      (q Penv E : Fin M → ℂ),
      (∀ k, z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2 ≠ 0) →
      (∀ k, (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) * q k =
        -(ω k : ℂ) * (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k)) →
      (∀ k, E k = (ω k : ℂ) * q k + (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k)) →
      (∀ k, (lam k : ℂ) * Penv k = -(Λ.mulVec E k)) →
      IsUnit (1 + cavityDysonDiag ω γ z * Λ) →
      E = ((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * cavityDysonDiag ω γ z).mulVec
        (fun k => ((lam k * μ'_C k : ℝ) : ℂ) * Q_C) ∧
      (z * (MC : ℂ))⁻¹ * (∑ k : Fin M, ((lam k * μ'_C k : ℝ) : ℂ) * E k) =
        matrixDysonKernel MC (fun k => lam k * μ'_C k) (cavityDysonDiag ω γ z) Λ z * Q_C) ∧
    (∀ {M Nspec : ℕ} (MC : ℝ) (ω γ lam v : Fin M → ℝ) (u : Fin M → Fin Nspec → ℝ)
      (z χ_env : ℂ),
      (∀ k k' : Fin M, k ≠ k' → ∑ j : Fin Nspec, u k j * u k' j = 0) →
      let χ_tot : Fin M → ℂ := fun k => ∑ j : Fin Nspec, ((u k j : ℝ) : ℂ) ^ 2 * χ_env
      (∀ k, 1 + cavityDysonScalar (ω k) (γ k) z * ((lam k : ℂ) ^ 2 * χ_tot k) ≠ 0) →
      spectatorLambda lam u (fun _ => χ_env) =
        Matrix.diagonal (fun k => (lam k : ℂ) ^ 2 * χ_tot k) ∧
      matrixDysonKernel MC v (cavityDysonDiag ω γ z) (spectatorLambda lam u (fun _ => χ_env)) z =
        (z * (MC : ℂ))⁻¹ * ∑ k : Fin M,
          ((v k : ℂ) ^ 2 * cavityDysonScalar (ω k) (γ k) z) /
            (1 + (lam k : ℂ) ^ 2 * cavityDysonScalar (ω k) (γ k) z * χ_tot k)) ∧
    (∀ {M N : ℕ} (α lam : Fin M → ℝ) (u : Fin M → Fin N → ℝ)
      (α_max u_max : ℝ) (S_C : Finset (Fin N)) (χ_bar : ℂ) (δχ : Fin N → ℂ),
      0 < N →
      (∀ k k' : Fin M, k ≠ k' → ∑ j : Fin N, u k j * u k' j = 0) →
      (∀ k, 0 ≤ α k ∧ α k ≤ α_max) →
      (∀ k, (lam k) ^ 2 = α k / (N : ℝ)) →
      (∀ k j, |u k j| ≤ u_max) → 0 ≤ u_max →
      let Λ_off : Matrix (Fin M) (Fin M) ℂ :=
        Matrix.of fun k k' =>
          if k = k' then 0
          else ((lam k * lam k' : ℝ) : ℂ) *
            ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) * (χ_bar + δχ j)
      let Λ_del : Matrix (Fin M) (Fin M) ℂ :=
        Matrix.of fun k k' =>
          if k = k' then 0
          else -((lam k * lam k' : ℝ) : ℂ) * χ_bar * ∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)
      let Λ_rand : Matrix (Fin M) (Fin M) ℂ :=
        Matrix.of fun k k' =>
          if k = k' then 0
          else ((lam k * lam k' : ℝ) : ℂ) *
            ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) * δχ j
      let B_del : ℝ := α_max * u_max ^ 2 * ‖χ_bar‖ * ((M : ℝ) * (S_C.card : ℝ) / (N : ℝ))
      Λ_off = Λ_del + Λ_rand ∧
      frobeniusNormSq Λ_del ≤ B_del ^ 2 ∧
      OpNormLe Λ_del B_del) ∧
    (∀ {M N Nspec : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (α lam : Fin M → ℝ) (u : Fin M → Fin Nspec → ℝ)
      (α_max u_max v_max : ℝ) (δχ : Fin Nspec → Ω → ℂ),
      0 < N → Nspec ≤ N →
      (∀ k, 0 ≤ α k ∧ α k ≤ α_max) →
      (∀ k, (lam k) ^ 2 = α k / (N : ℝ)) →
      (∀ k j, |u k j| ≤ u_max) → 0 ≤ u_max → 0 ≤ v_max →
      (∀ j j', Integrable (fun ω => (star (δχ j ω) * δχ j' ω).re) μ) →
      (∀ j j', j ≠ j' → ∫ ω, (star (δχ j ω) * δχ j' ω).re ∂μ = 0) →
      (∀ j, ∫ ω, ‖δχ j ω‖ ^ 2 ∂μ ≤ v_max) →
      let Λ_rand : Ω → Matrix (Fin M) (Fin M) ℂ := fun ω =>
        Matrix.of fun k k' =>
          if k = k' then 0
          else ((lam k * lam k' : ℝ) : ℂ) * ∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω
      (∫ ω, frobeniusNormSq (Λ_rand ω) ∂μ ≤
        (α_max * u_max ^ 2) ^ 2 * v_max * ((M : ℝ) ^ 2 / (N : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε →
        (μ {ω | ε ^ 2 ≤ frobeniusNormSq (Λ_rand ω)}).toReal ≤
          ((α_max * u_max ^ 2) ^ 2 * v_max * ((M : ℝ) ^ 2 / (N : ℝ))) / ε ^ 2)) ∧
    (∀ {M : ℕ} (MC ω_c γ_c lam v0 : ℝ) (z χ_tot : ℂ),
      let D : Matrix (Fin M) (Fin M) ℂ := cavityDysonDiag (fun _ => ω_c) (fun _ => γ_c) z
      let Λ : Matrix (Fin M) (Fin M) ℂ :=
        Matrix.of fun _ _ => (lam : ℂ) ^ 2 * χ_tot
      let d0 : ℂ := cavityDysonScalar ω_c γ_c z
      1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot ≠ 0 →
      matrixDysonKernel MC (fun _ => v0) D Λ z =
        (z * (MC : ℂ))⁻¹ * ((M : ℂ) * (v0 : ℂ) ^ 2 * d0) /
          (1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot) ∧
      (∀ (N : ℕ) (N_TS m0 μ0' α c_chi δ : ℝ),
        0 < N → 0 < MC → 0 < m0 → 0 < α → 0 < c_chi → 0 < δ → 0 < ‖z‖ →
        lam ^ 2 = α / (N : ℝ) →
        v0 ^ 2 / MC = (N_TS * μ0' ^ 2 / m0) * (α / (N : ℝ)) →
        c_chi * (N : ℝ) ≤ ‖χ_tot‖ →
        δ ≤ ‖1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot‖ →
        ‖matrixDysonKernel MC (fun _ => v0) D Λ z‖ ≤
          ((1 + 1 / δ) * (N_TS * μ0' ^ 2 / (‖z‖ * m0 * c_chi))) / (N : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Algebraic Matrix Dyson derivation & projected kernel (Eq. (12))
    intro M MC ω γ lam μ'_C z Q_C Λ q Penv E hden hq hE hP hunit
    have hvec : (1 + cavityDysonDiag ω γ z * Λ).mulVec E =
        (cavityDysonDiag ω γ z).mulVec (fun k => ((lam k * μ'_C k : ℝ) : ℂ) * Q_C) := by
      funext k
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec]
      simp only [cavityDysonDiag, Matrix.mulVec_diagonal]
      have hqk : q k = -(ω k : ℂ) * (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k) /
          (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) :=
        eq_div_of_mul_eq (hden k) (by rw [mul_comm]; exact hq k)
      have hEk : E k = cavityDysonScalar (ω k) (γ k) z *
          (((lam k * μ'_C k : ℝ) : ℂ) * Q_C + (lam k : ℂ) * Penv k) := by
        rw [hE k, hqk, cavityDysonScalar]
        have hd := hden k
        apply mul_right_cancel₀ hd
        push_cast
        calc
          ((ω k : ℂ) * (-(ω k : ℂ) * (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k) /
              (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2)) +
              (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k)) * (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2)
              = (ω k : ℂ) * (-(ω k : ℂ) * (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k)) +
                (lam k : ℂ) * ((μ'_C k : ℂ) * Q_C + Penv k) * (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) := by
                  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
          _ = (z ^ 2 + z * (γ k : ℂ)) * ((lam k : ℂ) * (μ'_C k : ℂ) * Q_C + (lam k : ℂ) * Penv k) := by ring
          _ = ((z ^ 2 + z * (γ k : ℂ)) / (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) *
                ((lam k : ℂ) * (μ'_C k : ℂ) * Q_C + (lam k : ℂ) * Penv k)) *
                (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) := by
                  have hc : (z ^ 2 + z * (γ k : ℂ)) / (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) *
                      (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) = z ^ 2 + z * (γ k : ℂ) :=
                    div_mul_cancel₀ _ hd
                  calc
                    (z ^ 2 + z * (γ k : ℂ)) * ((lam k : ℂ) * (μ'_C k : ℂ) * Q_C + (lam k : ℂ) * Penv k)
                        = ((z ^ 2 + z * (γ k : ℂ)) / (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) *
                            (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2)) *
                            ((lam k : ℂ) * (μ'_C k : ℂ) * Q_C + (lam k : ℂ) * Penv k) := by rw [hc]
                    _ = _ := by ring
      rw [hEk, hP k]
      ring
    have hdet : IsUnit (1 + cavityDysonDiag ω γ z * Λ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hEsol : E = ((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * cavityDysonDiag ω γ z).mulVec
        (fun k => ((lam k * μ'_C k : ℝ) : ℂ) * Q_C) := by
      calc
        E = (1 : Matrix (Fin M) (Fin M) ℂ).mulVec E := (Matrix.one_mulVec E).symm
        _ = ((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * (1 + cavityDysonDiag ω γ z * Λ)).mulVec E := by
            rw [Matrix.nonsing_inv_mul _ hdet]
        _ = (1 + cavityDysonDiag ω γ z * Λ)⁻¹.mulVec ((1 + cavityDysonDiag ω γ z * Λ).mulVec E) := by
            rw [Matrix.mulVec_mulVec]
        _ = (1 + cavityDysonDiag ω γ z * Λ)⁻¹.mulVec
              ((cavityDysonDiag ω γ z).mulVec (fun k => ((lam k * μ'_C k : ℝ) : ℂ) * Q_C)) := by
            rw [hvec]
        _ = ((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * cavityDysonDiag ω γ z).mulVec
              (fun k => ((lam k * μ'_C k : ℝ) : ℂ) * Q_C) := by
            rw [Matrix.mulVec_mulVec]
    refine ⟨hEsol, ?_⟩
    unfold matrixDysonKernel
    rw [hEsol]
    have hscale : (fun k : Fin M => ((lam k * μ'_C k : ℝ) : ℂ) * Q_C) =
        Q_C • (fun k : Fin M => ((lam k * μ'_C k : ℝ) : ℂ)) := by
      ext k; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hscale, Matrix.mulVec_smul]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    calc
      (z * (MC : ℂ))⁻¹ * ∑ k : Fin M,
          ((lam k * μ'_C k : ℝ) : ℂ) *
            (Q_C * (((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * cavityDysonDiag ω γ z).mulVec
              (fun k => ((lam k * μ'_C k : ℝ) : ℂ)) k))
          = (z * (MC : ℂ))⁻¹ * ∑ k : Fin M,
              Q_C * (((lam k * μ'_C k : ℝ) : ℂ) *
                (((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * cavityDysonDiag ω γ z).mulVec
                  (fun k => ((lam k * μ'_C k : ℝ) : ℂ)) k)) := by
            congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (z * (MC : ℂ))⁻¹ * (Q_C * ∑ k : Fin M,
            ((lam k * μ'_C k : ℝ) : ℂ) *
              (((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * cavityDysonDiag ω γ z).mulVec
                (fun k => ((lam k * μ'_C k : ℝ) : ℂ)) k)) := by
            rw [← Finset.mul_sum]
      _ = (z * (MC : ℂ))⁻¹ * (∑ k : Fin M,
            ((lam k * μ'_C k : ℝ) : ℂ) *
              (((1 + cavityDysonDiag ω γ z * Λ)⁻¹ * cavityDysonDiag ω γ z).mulVec
                (fun k => ((lam k * μ'_C k : ℝ) : ℂ)) k)) * Q_C := by ring
  · -- Part 2: Homogeneous diagonal Gram matrix -> scalar Dyson Eq. (13)
    intro M Nspec MC ω γ lam v u z χ_env hgram
    dsimp only
    intro hden
    set χ_tot : Fin M → ℂ := fun k => ∑ j : Fin Nspec, ((u k j : ℝ) : ℂ) ^ 2 * χ_env
    set d : Fin M → ℂ := fun k => (lam k : ℂ) ^ 2 * χ_tot k
    have hΛ_diag : spectatorLambda lam u (fun _ => χ_env) = Matrix.diagonal d := by
      ext k k'
      simp only [spectatorLambda, Matrix.of_apply, Matrix.diagonal_apply, d, χ_tot]
      by_cases hkk : k = k'
      · subst hkk
        simp only [↓reduceIte]
        have hsum : ∑ j : Fin Nspec, (u k j : ℂ) * (u k j : ℂ) * χ_env =
            ∑ j : Fin Nspec, (u k j : ℂ) ^ 2 * χ_env :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]; ring
      · simp only [hkk, ↓reduceIte]
        have h0 : ∑ j : Fin Nspec, (u k j : ℂ) * (u k' j : ℂ) * χ_env = 0 := by
          rw [← Finset.sum_mul]
          have hreal : ∑ j : Fin Nspec, (u k j : ℂ) * (u k' j : ℂ) = 0 := by
            have h := hgram k k' hkk
            calc
              ∑ j : Fin Nspec, (u k j : ℂ) * (u k' j : ℂ)
                  = ((∑ j : Fin Nspec, u k j * u k' j : ℝ) : ℂ) := by push_cast; rfl
              _ = 0 := by rw [h, Complex.ofReal_zero]
          rw [hreal, zero_mul]
        rw [h0, mul_zero]
    refine ⟨hΛ_diag, ?_⟩
    rw [hΛ_diag]
    set D := cavityDysonDiag ω γ z
    set A := (1 : Matrix (Fin M) (Fin M) ℂ) + D * Matrix.diagonal d
    set B := Matrix.diagonal (fun k => (1 + cavityDysonScalar (ω k) (γ k) z * d k)⁻¹)
    have hAB : A * B = 1 := by
      ext i j
      simp only [A, D, B, cavityDysonDiag, Matrix.mul_diagonal,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        exact mul_inv_cancel₀ (hden i)
      · simp [hij]
    have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
    unfold matrixDysonKernel
    rw [hinv]
    congr 1
    simp only [B, D, cavityDysonDiag, dotProduct]
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_diagonal, d]
    refine Finset.sum_congr rfl fun k _ => by ring
  · -- Part 3: Orthogonal-row deletion + centering split, Frobenius & operator-norm bound
    intro M N α lam u α_max u_max S_C χ_bar δχ hN horth hα hlam hu hu_nn
    dsimp only
    have hsplit : (Matrix.of fun k k' : Fin M =>
        if k = k' then (0 : ℂ)
        else ((lam k * lam k' : ℝ) : ℂ) *
          ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) * (χ_bar + δχ j)) =
        (Matrix.of fun k k' : Fin M =>
          if k = k' then (0 : ℂ)
          else -((lam k * lam k' : ℝ) : ℂ) * χ_bar * ∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)) +
        (Matrix.of fun k k' : Fin M =>
          if k = k' then (0 : ℂ)
          else ((lam k * lam k' : ℝ) : ℂ) *
            ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) * δχ j) := by
      ext k k'
      simp only [Matrix.add_apply, Matrix.of_apply]
      by_cases hkk : k = k'
      · simp [hkk]
      · simp only [hkk, ↓reduceIte]
        have hcomp : ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) =
            -(∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)) := by
          have htot : (∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ)) +
              (∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)) = 0 := by
            rw [Finset.sum_sdiff (Finset.subset_univ S_C)]
            calc
              ∑ j : Fin N, ((u k j * u k' j : ℝ) : ℂ)
                  = ((∑ j : Fin N, u k j * u k' j : ℝ) : ℂ) := by push_cast; rfl
              _ = 0 := by rw [horth k k' hkk, Complex.ofReal_zero]
          linear_combination htot
        have hsum_add : ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) * (χ_bar + δχ j) =
            (∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ)) * χ_bar +
            ∑ j ∈ Finset.univ \ S_C, ((u k j * u k' j : ℝ) : ℂ) * δχ j := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_add, hcomp]
        ring
    by_cases hM : M = 0
    · subst hM
      refine ⟨hsplit, ?_, ?_⟩
      · simp [frobeniusNormSq]
      · refine ⟨by simp, fun v => by simp⟩
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hα_max_nn : 0 ≤ α_max := le_trans (hα ⟨0, hMpos⟩).1 (hα ⟨0, hMpos⟩).2
    have hB_nn : 0 ≤ α_max * u_max ^ 2 * ‖χ_bar‖ * ((M : ℝ) * (S_C.card : ℝ) / (N : ℝ)) := by
      positivity
    have hentry : ∀ k k' : Fin M,
        ‖(if k = k' then (0 : ℂ)
          else -((lam k * lam k' : ℝ) : ℂ) * χ_bar *
            ∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ))‖ ^ 2 ≤
          (α_max * u_max ^ 2 * ‖χ_bar‖ * ((S_C.card : ℝ) / (N : ℝ))) ^ 2 := by
      intro k k'
      by_cases hkk : k = k'
      · simp [hkk]; positivity
      · simp only [hkk, ↓reduceIte, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlam_prod : |lam k| * |lam k'| ≤ α_max / (N : ℝ) := by
          rw [← abs_mul]
          have h1 : (lam k * lam k') ^ 2 ≤ (α_max / (N : ℝ)) ^ 2 := by
            calc
              (lam k * lam k') ^ 2 = (lam k) ^ 2 * (lam k') ^ 2 := by ring
              _ = (α k / (N : ℝ)) * (α k' / (N : ℝ)) := by rw [hlam k, hlam k']
              _ ≤ (α_max / (N : ℝ)) * (α_max / (N : ℝ)) :=
                  mul_le_mul (div_le_div_of_nonneg_right (hα k).2 (le_of_lt hNpos))
                    (div_le_div_of_nonneg_right (hα k').2 (le_of_lt hNpos))
                    (div_nonneg (hα k').1 (le_of_lt hNpos))
                    (div_nonneg hα_max_nn (le_of_lt hNpos))
              _ = (α_max / (N : ℝ)) ^ 2 := by ring
          exact abs_le_of_sq_le_sq h1 (div_nonneg hα_max_nn (le_of_lt hNpos))
        have hsum_le : ‖∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)‖ ≤ (S_C.card : ℝ) * u_max ^ 2 := by
          calc
            ‖∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)‖
                ≤ ∑ j ∈ S_C, ‖((u k j * u k' j : ℝ) : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ _j ∈ S_C, u_max ^ 2 := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sq]
                exact mul_le_mul (hu k j) (hu k' j) (abs_nonneg _) hu_nn
            _ = (S_C.card : ℝ) * u_max ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        have hnorm_le : |lam k| * |lam k'| * ‖χ_bar‖ * ‖∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)‖ ≤
            α_max * u_max ^ 2 * ‖χ_bar‖ * ((S_C.card : ℝ) / (N : ℝ)) := by
          calc
            |lam k| * |lam k'| * ‖χ_bar‖ * ‖∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)‖
                ≤ (α_max / (N : ℝ)) * ‖χ_bar‖ * ((S_C.card : ℝ) * u_max ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hlam_prod (norm_nonneg _))
                    hsum_le (norm_nonneg _) (mul_nonneg (div_nonneg hα_max_nn (le_of_lt hNpos)) (norm_nonneg _))
            _ = α_max * u_max ^ 2 * ‖χ_bar‖ * ((S_C.card : ℝ) / (N : ℝ)) := by ring
        exact pow_le_pow_left₀ (by positivity) hnorm_le 2
    have hF : frobeniusNormSq (Matrix.of fun k k' : Fin M =>
        if k = k' then (0 : ℂ)
        else -((lam k * lam k' : ℝ) : ℂ) * χ_bar * ∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)) ≤
        (α_max * u_max ^ 2 * ‖χ_bar‖ * ((M : ℝ) * (S_C.card : ℝ) / (N : ℝ))) ^ 2 := by
      unfold frobeniusNormSq
      calc
        ∑ k : Fin M, ∑ k' : Fin M, ‖(Matrix.of fun k k' : Fin M =>
            if k = k' then (0 : ℂ)
            else -((lam k * lam k' : ℝ) : ℂ) * χ_bar *
              ∑ j ∈ S_C, ((u k j * u k' j : ℝ) : ℂ)) k k'‖ ^ 2
            ≤ ∑ _k : Fin M, ∑ _k' : Fin M,
                (α_max * u_max ^ 2 * ‖χ_bar‖ * ((S_C.card : ℝ) / (N : ℝ))) ^ 2 :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => hentry k k'
        _ = (α_max * u_max ^ 2 * ‖χ_bar‖ * ((M : ℝ) * (S_C.card : ℝ) / (N : ℝ))) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact ⟨hsplit, hF, opNormLe_of_frobenius _ _ hB_nn hF⟩
  · -- Part 4: Disordered-spectator Frobenius expectation & Markov probability bound
    intro M N Nspec Ω _ μ α lam u α_max u_max v_max δχ hN hNspec hα hlam hu hu_nn hv_nn
      hint_cross hortho hvar
    dsimp only
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNspec_le : (Nspec : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNspec
    by_cases hM : M = 0
    · subst hM
      refine ⟨by simp [frobeniusNormSq], fun ε hε => ?_⟩
      have hempty : {ω : Ω | ε ^ 2 ≤ frobeniusNormSq
          (Matrix.of fun k k' : Fin 0 => if k = k' then (0 : ℂ) else
            ((lam k * lam k' : ℝ) : ℂ) * ∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω)} = ∅ := by
        ext ω; simp [frobeniusNormSq, not_le.mpr (sq_pos_of_pos hε)]
      rw [hempty, measure_empty, ENNReal.toReal_zero]
      simp
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hα_max_nn : 0 ≤ α_max := le_trans (hα ⟨0, hMpos⟩).1 (hα ⟨0, hMpos⟩).2
    have hentry_int : ∀ k k' : Fin M,
        Integrable (fun ω => ‖(if k = k' then (0 : ℂ)
          else ((lam k * lam k' : ℝ) : ℂ) *
            ∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω)‖ ^ 2) μ ∧
        (∫ ω, ‖(if k = k' then (0 : ℂ)
          else ((lam k * lam k' : ℝ) : ℂ) *
            ∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω)‖ ^ 2 ∂μ) ≤
          (α_max * u_max ^ 2) ^ 2 * v_max / (N : ℝ) := by
      intro k k'
      by_cases hkk : k = k'
      · simp only [hkk, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
        exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
      · simp only [hkk, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs]
        have hsum_eq : ∀ ω,
            ‖∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω‖ ^ 2 =
              ∑ j : Fin Nspec, ∑ j' : Fin Nspec,
                (u k j * u k' j) * (u k j' * u k' j') * (star (δχ j ω) * δχ j' ω).re :=
          fun ω => norm_sq_sum_complex_real_coeff (fun j => u k j * u k' j) (fun j => δχ j ω)
        have hint_sum : Integrable (fun ω =>
            ‖∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω‖ ^ 2) μ := by
          simp_rw [hsum_eq]
          exact integrable_finsetSum _ fun j _ =>
            integrable_finsetSum _ fun j' _ => (hint_cross j j').const_mul _
        refine ⟨hint_sum.const_mul _, ?_⟩
        rw [integral_const_mul]
        have hint_val : ∫ ω, ‖∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω‖ ^ 2 ∂μ =
            ∑ j : Fin Nspec, (u k j * u k' j) ^ 2 * ∫ ω, ‖δχ j ω‖ ^ 2 ∂μ := by
          simp_rw [hsum_eq]
          rw [integral_finsetSum _ fun j _ =>
            integrable_finsetSum _ fun j' _ => (hint_cross j j').const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun j' _ => (hint_cross j j').const_mul _]
          have hdiag : ∀ j' : Fin Nspec,
              ∫ ω, (u k j * u k' j) * (u k j' * u k' j') * (star (δχ j ω) * δχ j' ω).re ∂μ =
                if j' = j then (u k j * u k' j) ^ 2 * ∫ ω, ‖δχ j ω‖ ^ 2 ∂μ else 0 := by
            intro j'
            rw [integral_const_mul]
            by_cases hjj : j' = j
            · subst hjj
              simp only [↓reduceIte]
              have hre : ∀ ω, (star (δχ j' ω) * δχ j' ω).re = ‖δχ j' ω‖ ^ 2 := by
                intro ω
                rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
              simp_rw [hre]; ring
            · simp only [hjj, ↓reduceIte]
              rw [hortho j j' (Ne.symm hjj), mul_zero]
          simp_rw [hdiag]
          simp
        rw [hint_val]
        have hlam_le : lam k ^ 2 * lam k' ^ 2 ≤ (α_max / (N : ℝ)) ^ 2 := by
          calc
            lam k ^ 2 * lam k' ^ 2 = (α k / (N : ℝ)) * (α k' / (N : ℝ)) := by rw [hlam k, hlam k']
            _ ≤ (α_max / (N : ℝ)) * (α_max / (N : ℝ)) :=
                mul_le_mul (div_le_div_of_nonneg_right (hα k).2 (le_of_lt hNpos))
                  (div_le_div_of_nonneg_right (hα k').2 (le_of_lt hNpos))
                  (div_nonneg (hα k').1 (le_of_lt hNpos))
                  (div_nonneg hα_max_nn (le_of_lt hNpos))
            _ = (α_max / (N : ℝ)) ^ 2 := by ring
        have hinner_le : ∑ j : Fin Nspec, (u k j * u k' j) ^ 2 * ∫ ω, ‖δχ j ω‖ ^ 2 ∂μ ≤
            (N : ℝ) * u_max ^ 4 * v_max := by
          calc
            ∑ j : Fin Nspec, (u k j * u k' j) ^ 2 * ∫ ω, ‖δχ j ω‖ ^ 2 ∂μ
                ≤ ∑ _j : Fin Nspec, u_max ^ 4 * v_max := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have hu4 : (u k j * u k' j) ^ 2 ≤ u_max ^ 4 := by
                    have h1 : |u k j * u k' j| ≤ u_max ^ 2 := by
                      rw [abs_mul, sq]
                      exact mul_le_mul (hu k j) (hu k' j) (abs_nonneg _) hu_nn
                    calc
                      (u k j * u k' j) ^ 2 = |u k j * u k' j| ^ 2 := (sq_abs _).symm
                      _ ≤ (u_max ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
                      _ = u_max ^ 4 := by ring
                  exact mul_le_mul hu4 (hvar j)
                    (integral_nonneg fun _ => sq_nonneg _) (by positivity)
            _ = (Nspec : ℝ) * (u_max ^ 4 * v_max) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * (u_max ^ 4 * v_max) :=
                  mul_le_mul_of_nonneg_right hNspec_le (by positivity)
            _ = (N : ℝ) * u_max ^ 4 * v_max := by ring
        calc
          lam k ^ 2 * lam k' ^ 2 * ∑ j : Fin Nspec, (u k j * u k' j) ^ 2 * ∫ ω, ‖δχ j ω‖ ^ 2 ∂μ
              ≤ (α_max / (N : ℝ)) ^ 2 * ((N : ℝ) * u_max ^ 4 * v_max) :=
                mul_le_mul hlam_le hinner_le
                  (Finset.sum_nonneg fun j _ =>
                    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
                  (sq_nonneg _)
          _ = (α_max * u_max ^ 2) ^ 2 * v_max / (N : ℝ) := by
                have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
                field_simp [hNne]
          _ ≤ α_max ^ 2 * (u_max ^ 2) ^ 2 * v_max / (N : ℝ) := by
                rw [mul_pow]
    set F_fn : Ω → ℝ := fun ω => frobeniusNormSq (Matrix.of fun k k' : Fin M =>
      if k = k' then (0 : ℂ)
      else ((lam k * lam k' : ℝ) : ℂ) * ∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω)
    have hF_int : Integrable F_fn μ := by
      unfold F_fn frobeniusNormSq
      simp only [Matrix.of_apply]
      exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => (hentry_int k k').1
    have hF_exp : ∫ ω, F_fn ω ∂μ ≤ (α_max * u_max ^ 2) ^ 2 * v_max * ((M : ℝ) ^ 2 / (N : ℝ)) := by
      unfold F_fn frobeniusNormSq
      simp only [Matrix.of_apply]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => (hentry_int k k').1]
      calc
        ∑ k : Fin M, ∫ ω, ∑ k' : Fin M, ‖(if k = k' then (0 : ℂ)
            else ((lam k * lam k' : ℝ) : ℂ) *
              ∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω)‖ ^ 2 ∂μ
            = ∑ k : Fin M, ∑ k' : Fin M, ∫ ω, ‖(if k = k' then (0 : ℂ)
                else ((lam k * lam k' : ℝ) : ℂ) *
                  ∑ j : Fin Nspec, ((u k j * u k' j : ℝ) : ℂ) * δχ j ω)‖ ^ 2 ∂μ :=
              Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun k' _ => (hentry_int k k').1
        _ ≤ ∑ _k : Fin M, ∑ _k' : Fin M, (α_max * u_max ^ 2) ^ 2 * v_max / (N : ℝ) :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => (hentry_int k k').2
        _ = (α_max * u_max ^ 2) ^ 2 * v_max * ((M : ℝ) ^ 2 / (N : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    refine ⟨hF_exp, fun ε hε => ?_⟩
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => by unfold F_fn frobeniusNormSq; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hF_int (ε ^ 2)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rw [le_div_iff₀ hε2, mul_comm]
    exact hmarkov.trans hF_exp
  · -- Part 5: Rank-1 Sherman--Morrison formula & uniform-in-M collapse bound
    intro M MC ω_c γ_c lam v0 z χ_tot
    dsimp only
    intro hden
    set d0 : ℂ := cavityDysonScalar ω_c γ_c z
    set a : ℂ := d0 * (lam : ℂ) ^ 2 * χ_tot
    set D : Matrix (Fin M) (Fin M) ℂ := cavityDysonDiag (fun _ => ω_c) (fun _ => γ_c) z
    set Λ : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun _ _ => (lam : ℂ) ^ 2 * χ_tot
    have hden' : 1 + (M : ℂ) * a ≠ 0 := by
      convert hden using 1; simp only [a]; ring
    set B : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) - a / (1 + (M : ℂ) * a)
    have hA_entry : ∀ i j : Fin M,
        (1 + D * Λ) i j = (if i = j then (1 : ℂ) else 0) + a := by
      intro i j
      simp only [D, Λ, cavityDysonDiag, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_mul,
        Matrix.of_apply, a, d0]
      ring
    have hAB : (1 + D * Λ) * B = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.one_apply, hA_entry, B, Matrix.of_apply]
      set c : ℂ := a / (1 + (M : ℂ) * a)
      have hterm : ∀ k : Fin M,
          ((if i = k then (1 : ℂ) else 0) + a) * ((if k = j then (1 : ℂ) else 0) - c) =
            (if i = k then (if k = j then (1 : ℂ) else 0) else 0) -
            (if i = k then c else 0) +
            (if k = j then a else 0) - a * c := by
        intro k; split_ifs <;> ring
      calc
        ∑ k : Fin M, ((if i = k then (1 : ℂ) else 0) + a) * ((if k = j then (1 : ℂ) else 0) - c)
            = ∑ k : Fin M,
                ((if i = k then (if k = j then (1 : ℂ) else 0) else 0) -
                 (if i = k then c else 0) +
                 (if k = j then a else 0) - a * c) := Finset.sum_congr rfl fun k _ => hterm k
        _ = (if i = j then (1 : ℂ) else 0) - c + a - (M : ℂ) * (a * c) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ = if i = j then (1 : ℂ) else 0 := by
            have hzero : -c + a - (M : ℂ) * (a * c) = 0 := by
              apply mul_right_cancel₀ hden'
              simp only [c, zero_mul]
              calc
                (-(a / (1 + (M : ℂ) * a)) + a - (M : ℂ) * (a * (a / (1 + (M : ℂ) * a)))) *
                    (1 + (M : ℂ) * a)
                    = -a + a * (1 + (M : ℂ) * a) - (M : ℂ) * a * a := by
                      rw [sub_mul, add_mul, neg_mul, div_mul_cancel₀ _ hden',
                        mul_assoc (M : ℂ), mul_assoc a, div_mul_cancel₀ _ hden']
                      ring
                _ = 0 := by ring
            split_ifs <;> linear_combination hzero
    have hinv : (1 + D * Λ)⁻¹ = B := Matrix.inv_eq_right_inv hAB
    have hSM : matrixDysonKernel MC (fun _ => v0) D Λ z =
        (z * (MC : ℂ))⁻¹ * ((M : ℂ) * (v0 : ℂ) ^ 2 * d0) /
          (1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot) := by
      unfold matrixDysonKernel
      rw [hinv]
      have hquad : (fun _ : Fin M => (v0 : ℂ)) ⬝ᵥ (B * D).mulVec (fun _ => (v0 : ℂ)) =
          ((M : ℂ) * (v0 : ℂ) ^ 2 * d0) / (1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot) := by
        have hinner : ∀ i : Fin M,
            ∑ j : Fin M, ((if i = j then (1 : ℂ) else 0) - a / (1 + (M : ℂ) * a)) * (d0 * (v0 : ℂ)) =
              (d0 * (v0 : ℂ)) / (1 + (M : ℂ) * a) := by
          intro i
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          apply mul_right_cancel₀ hden'
          rw [div_mul_cancel₀ _ hden', mul_right_comm, sub_mul, one_mul,
            mul_assoc (M : ℂ), div_mul_cancel₀ _ hden']
          ring
        calc
          (fun _ : Fin M => (v0 : ℂ)) ⬝ᵥ (B * D).mulVec (fun _ => (v0 : ℂ))
              = ∑ i : Fin M, (v0 : ℂ) *
                  ∑ j : Fin M, ((if i = j then (1 : ℂ) else 0) - a / (1 + (M : ℂ) * a)) *
                    (d0 * (v0 : ℂ)) := by
                rw [← Matrix.mulVec_mulVec]
                have hDv : D.mulVec (fun _ => (v0 : ℂ)) = fun _ => d0 * (v0 : ℂ) := by
                  ext k; simp [D, cavityDysonDiag, Matrix.mulVec_diagonal, d0]
                rw [hDv]
                simp [dotProduct, Matrix.mulVec, B, Matrix.of_apply]
          _ = ∑ _i : Fin M, (v0 : ℂ) * ((d0 * (v0 : ℂ)) / (1 + (M : ℂ) * a)) :=
                Finset.sum_congr rfl fun i _ => by rw [hinner i]
          _ = ((M : ℂ) * (v0 : ℂ) ^ 2 * d0) / (1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a]
                have hEq : 1 + (M : ℂ) * (d0 * (lam : ℂ) ^ 2 * χ_tot) =
                    1 + (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot := by ring
                rw [hEq]; ring
      rw [hquad]
      ring
    refine ⟨hSM, fun N N_TS m0 μ0' α c_chi δ hN hMC hm0 hα hc_chi hδ hz hlam hv0 hχ_ge h1t_ge => ?_⟩
    rw [hSM]
    set t : ℂ := (M : ℂ) * (lam : ℂ) ^ 2 * d0 * χ_tot
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hχ_pos : 0 < ‖χ_tot‖ := lt_of_lt_of_le (mul_pos hc_chi hNpos) hχ_ge
    have hχ_ne : χ_tot ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hχ_pos)
    have hlam_ne : (lam : ℂ) ^ 2 ≠ 0 := by
      have : lam ^ 2 ≠ 0 := by rw [hlam]; exact ne_of_gt (div_pos hα hNpos)
      exact_mod_cast this
    have hlam1_ne : (lam : ℂ) ≠ 0 := fun h => hlam_ne (by simp [h])
    have hrew : (z * (MC : ℂ))⁻¹ * ((M : ℂ) * (v0 : ℂ) ^ 2 * d0) / (1 + t) =
        ((z * (MC : ℂ))⁻¹ * ((v0 : ℂ) ^ 2 / ((lam : ℂ) ^ 2 * χ_tot))) * (t / (1 + t)) := by
      simp only [t]
      field_simp [hden, hlam1_ne, hχ_ne]
    rw [hrew, norm_mul]
    have ht_bound : ‖t / (1 + t)‖ ≤ 1 + 1 / δ := by
      have h1 : t / (1 + t) = 1 - 1 / (1 + t) := by
        apply mul_right_cancel₀ hden
        rw [div_mul_cancel₀ _ hden, sub_mul, one_mul, div_mul_cancel₀ _ hden]
        ring
      rw [h1]
      calc
        ‖1 - 1 / (1 + t)‖ ≤ ‖(1 : ℂ)‖ + ‖1 / (1 + t)‖ := norm_sub_le _ _
        _ = 1 + 1 / ‖1 + t‖ := by simp
        _ ≤ 1 + 1 / δ := by
            linarith [div_le_div_of_nonneg_left zero_le_one hδ h1t_ge]
    have hpref_norm : ‖(z * (MC : ℂ))⁻¹ * ((v0 : ℂ) ^ 2 / ((lam : ℂ) ^ 2 * χ_tot))‖ ≤
        (N_TS * μ0' ^ 2 / (‖z‖ * m0 * c_chi)) / (N : ℝ) := by
      rw [norm_mul, norm_inv, norm_mul, norm_div, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hMC, sq_abs, sq_abs]
      have hval : (‖z‖ * MC)⁻¹ * (v0 ^ 2 / (lam ^ 2 * ‖χ_tot‖)) =
          (v0 ^ 2 / MC) / (lam ^ 2 * ‖z‖ * ‖χ_tot‖) := by
        field_simp [ne_of_gt hz, ne_of_gt hMC, ne_of_gt hχ_pos,
          show lam ^ 2 ≠ 0 by rw [hlam]; exact ne_of_gt (div_pos hα hNpos)]
      rw [hval, hv0, hlam]
      have hcancel : (N_TS * μ0' ^ 2 / m0) * (α / (N : ℝ)) / (α / (N : ℝ) * ‖z‖ * ‖χ_tot‖) =
          (N_TS * μ0' ^ 2 / (‖z‖ * m0)) / ‖χ_tot‖ := by
        field_simp [ne_of_gt hα, ne_of_gt hNpos, ne_of_gt hz, ne_of_gt hm0, ne_of_gt hχ_pos]
      rw [hcancel]
      have hnum_nn : 0 ≤ N_TS * μ0' ^ 2 / (‖z‖ * m0) := by
        have h1 : 0 ≤ (N_TS * μ0' ^ 2 / m0) * (α / (N : ℝ)) := by
          rw [← hv0]; exact div_nonneg (sq_nonneg v0) (le_of_lt hMC)
        have h2 : 0 ≤ N_TS * μ0' ^ 2 / m0 := nonneg_of_mul_nonneg_left h1 (div_pos hα hNpos)
        have h3 : 0 ≤ N_TS * μ0' ^ 2 := nonneg_of_mul_nonneg_left (by simpa [div_eq_mul_inv] using h2) (inv_pos.mpr hm0)
        exact div_nonneg h3 (mul_nonneg (le_of_lt hz) (le_of_lt hm0))
      calc
        (N_TS * μ0' ^ 2 / (‖z‖ * m0)) / ‖χ_tot‖
            ≤ (N_TS * μ0' ^ 2 / (‖z‖ * m0)) / (c_chi * (N : ℝ)) :=
              div_le_div_of_nonneg_left hnum_nn (mul_pos hc_chi hNpos) hχ_ge
        _ = (N_TS * μ0' ^ 2 / (‖z‖ * m0 * c_chi)) / (N : ℝ) := by
              field_simp [ne_of_gt hz, ne_of_gt hm0, ne_of_gt hc_chi, ne_of_gt hNpos]
    calc
      ‖(z * (MC : ℂ))⁻¹ * ((v0 : ℂ) ^ 2 / ((lam : ℂ) ^ 2 * χ_tot))‖ * ‖t / (1 + t)‖
          ≤ ((N_TS * μ0' ^ 2 / (‖z‖ * m0 * c_chi)) / (N : ℝ)) * (1 + 1 / δ) :=
            mul_le_mul hpref_norm ht_bound (norm_nonneg _) (le_trans (norm_nonneg _) hpref_norm)
      _ = ((1 + 1 / δ) * (N_TS * μ0' ^ 2 / (‖z‖ * m0 * c_chi))) / (N : ℝ) := by ring

theorem thm_3_3a_global_grote_hynes
    {M Nspec : ℕ} (MC ω_ts : ℝ) (hMC : 0 < MC) (hω_ts : 0 < ω_ts)
    (ω γ lam v : Fin M → ℝ) (hω : ∀ k, 0 < ω k) (hγ : ∀ k, 0 < γ k)
    (u : Fin M → Fin Nspec → ℝ)
    (χ : Fin Nspec → ℝ → ℝ)
    (hχ_pos : ∀ j l, 0 < l → 0 ≤ χ j l)
    (hχ_anti : ∀ j l1 l2, 0 < l1 → l1 ≤ l2 → χ j l2 ≤ χ j l1)
    (K_mat : ℝ → ℝ)
    (l0 lGH : ℝ) (hl0 : 0 < l0) (hlGH : 0 < lGH)
    (hroot0 : l0 ^ 2 + l0 * K_mat l0 = ω_ts ^ 2)
    (hrootGH : lGH ^ 2 + lGH * K_mat lGH +
      lGH * matrixDysonKernelReal MC v
        (cavityDysonDiagReal ω γ lGH)
        (spectatorLambdaReal lam u (fun j => χ j lGH)) lGH = ω_ts ^ 2) :
    let K_cav0 := matrixDysonKernelReal MC v
      (cavityDysonDiagReal ω γ l0) (spectatorLambdaReal lam u (fun j => χ j l0)) l0
    let κ0 := l0 / ω_ts
    let κGH := lGH / ω_ts
    ((∀ l1 l2, 0 < l1 → l1 ≤ l2 → l1 * K_mat l1 ≤ l2 * K_mat l2) →
      lGH ≤ l0 ∧
      0 ≤ (κ0 - κGH) / κ0 ∧
      (κ0 - κGH) / κ0 ≤ K_cav0 / l0 ∧
      K_cav0 / l0 ≤ (MC * l0 ^ 2)⁻¹ *
        ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2))) ∧
    ((∃ γ_m : ℝ, 0 ≤ γ_m ∧ ∀ l, K_mat l = γ_m) →
      0 ≤ (κ0 - κGH) / κ0 ∧
      (κ0 - κGH) / κ0 ≤ l0 * K_cav0 / ω_ts ^ 2 ∧
      l0 * K_cav0 / ω_ts ^ 2 ≤ (MC * ω_ts ^ 2)⁻¹ *
        ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2))) := by
  dsimp only
  have hd_pos : ∀ l : ℝ, 0 < l → ∀ k : Fin M, 0 < cavityDysonScalarReal (ω k) (γ k) l := by
    intro l hl k
    unfold cavityDysonScalarReal
    exact div_pos (by nlinarith [hγ k]) (by nlinarith [hγ k, sq_pos_of_pos (hω k)])
  have hM_posdef : ∀ l : ℝ, 0 < l →
      (Matrix.diagonal (fun k => (cavityDysonScalarReal (ω k) (γ k) l)⁻¹) +
        spectatorLambdaReal lam u (fun j => χ j l)).PosDef := by
    intro l hl
    have hDinv := posDef_of_diag_pos (fun k => inv_pos.mpr (hd_pos l hl k))
    have hΛ := posSemidef_spectatorLambdaReal lam u (fun j => χ j l) (fun j => hχ_pos j l hl)
    exact hDinv.add_posSemidef hΛ
  have hlK_eq : ∀ l : ℝ, 0 < l →
      l * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l)
          (spectatorLambdaReal lam u (fun j => χ j l)) l =
        MC⁻¹ * (v ⬝ᵥ (Matrix.diagonal (fun k => (cavityDysonScalarReal (ω k) (γ k) l)⁻¹) +
          spectatorLambdaReal lam u (fun j => χ j l))⁻¹.mulVec v) := by
    intro l hl
    unfold matrixDysonKernelReal cavityDysonDiagReal
    rw [matrixDyson_eq_inv_sum _ (hd_pos l hl) _ (hM_posdef l hl)]
    have hlne : l ≠ 0 := ne_of_gt hl
    have hMCne : MC ≠ 0 := ne_of_gt hMC
    field_simp [hlne, hMCne]
  have hlK_nn : ∀ l : ℝ, 0 < l →
      0 ≤ l * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l)
        (spectatorLambdaReal lam u (fun j => χ j l)) l := by
    intro l hl
    rw [hlK_eq l hl]
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hMC)) ?_
    have hinv_pd : (Matrix.diagonal (fun k => (cavityDysonScalarReal (ω k) (γ k) l)⁻¹) +
        spectatorLambdaReal lam u (fun j => χ j l))⁻¹.PosDef := (hM_posdef l hl).inv
    by_cases hv : v = 0
    · simp [hv]
    · exact le_of_lt (by simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hinv_pd).2 hv)
  have hlK_le_bare : ∀ l : ℝ, 0 < l →
      l * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l)
          (spectatorLambdaReal lam u (fun j => χ j l)) l ≤
        MC⁻¹ * ∑ k : Fin M, (v k) ^ 2 * cavityDysonScalarReal (ω k) (γ k) l := by
    intro l hl
    rw [hlK_eq l hl]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hMC))
    have hDinv_pd := posDef_of_diag_pos (fun k => inv_pos.mpr (hd_pos l hl k))
    have hΛ_psd := posSemidef_spectatorLambdaReal lam u (fun j => χ j l) (fun j => hχ_pos j l hl)
    have hle := loewner_inv_le hDinv_pd (hM_posdef l hl) (fun x => by
      rw [Matrix.add_mulVec, dotProduct_add]
      have hx : 0 ≤ x ⬝ᵥ (spectatorLambdaReal lam u (fun j => χ j l)).mulVec x := by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΛ_psd).2 x
      linarith) v
    have hinvD : (Matrix.diagonal (fun k => (cavityDysonScalarReal (ω k) (γ k) l)⁻¹))⁻¹ =
        Matrix.diagonal (fun k => cavityDysonScalarReal (ω k) (γ k) l) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (ne_of_gt (hd_pos l hl i))]
      · simp [hij]
    rw [hinvD] at hle
    refine hle.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hlK_mono : ∀ l1 l2 : ℝ, 0 < l1 → l1 ≤ l2 →
      l1 * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l1)
          (spectatorLambdaReal lam u (fun j => χ j l1)) l1 ≤
        l2 * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l2)
          (spectatorLambdaReal lam u (fun j => χ j l2)) l2 := by
    intro l1 l2 hl1 h12
    have hl2 : 0 < l2 := lt_of_lt_of_le hl1 h12
    rw [hlK_eq l1 hl1, hlK_eq l2 hl2]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hMC))
    refine loewner_inv_le (hM_posdef l2 hl2) (hM_posdef l1 hl1) (fun x => ?_) v
    simp only [Matrix.add_mulVec, dotProduct_add]
    have hD_le : x ⬝ᵥ (Matrix.diagonal (fun k => (cavityDysonScalarReal (ω k) (γ k) l2)⁻¹)).mulVec x ≤
        x ⬝ᵥ (Matrix.diagonal (fun k => (cavityDysonScalarReal (ω k) (γ k) l1)⁻¹)).mulVec x := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : x k * ((cavityDysonScalarReal (ω k) (γ k) l2)⁻¹ * x k) =
          (cavityDysonScalarReal (ω k) (γ k) l2)⁻¹ * (x k) ^ 2 := by ring
      have h2 : x k * ((cavityDysonScalarReal (ω k) (γ k) l1)⁻¹ * x k) =
          (cavityDysonScalarReal (ω k) (γ k) l1)⁻¹ * (x k) ^ 2 := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hden1 : 0 < l1 ^ 2 + l1 * γ k := by nlinarith [hγ k]
      have hden2 : 0 < l2 ^ 2 + l2 * γ k := by nlinarith [hγ k]
      have hden12 : l1 ^ 2 + l1 * γ k ≤ l2 ^ 2 + l2 * γ k := by nlinarith [hγ k]
      have hinv1 : (cavityDysonScalarReal (ω k) (γ k) l1)⁻¹ =
          1 + ω k ^ 2 / (l1 ^ 2 + l1 * γ k) := by
        unfold cavityDysonScalarReal
        rw [inv_div, add_div, div_self (ne_of_gt hden1)]
      have hinv2 : (cavityDysonScalarReal (ω k) (γ k) l2)⁻¹ =
          1 + ω k ^ 2 / (l2 ^ 2 + l2 * γ k) := by
        unfold cavityDysonScalarReal
        rw [inv_div, add_div, div_self (ne_of_gt hden2)]
      rw [hinv1, hinv2]
      linarith [div_le_div_of_nonneg_left (sq_nonneg (ω k)) hden1 hden12]
    have hΛ_le : x ⬝ᵥ (spectatorLambdaReal lam u (fun j => χ j l2)).mulVec x ≤
        x ⬝ᵥ (spectatorLambdaReal lam u (fun j => χ j l1)).mulVec x := by
      have hdiff_psd := posSemidef_spectatorLambdaReal lam u (fun j => χ j l1 - χ j l2)
        (fun j => sub_nonneg.mpr (hχ_anti j l1 l2 hl1 h12))
      have hmat : spectatorLambdaReal lam u (fun j => χ j l1 - χ j l2) =
          spectatorLambdaReal lam u (fun j => χ j l1) -
            spectatorLambdaReal lam u (fun j => χ j l2) := by
        ext k k'
        simp only [spectatorLambdaReal, Matrix.sub_apply, Matrix.of_apply]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hnn : 0 ≤ x ⬝ᵥ (spectatorLambdaReal lam u (fun j => χ j l1) -
          spectatorLambdaReal lam u (fun j => χ j l2)).mulVec x := by
        rw [← hmat]; simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff_psd).2 x
      rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
      linarith
    linarith
  have hratio : (l0 / ω_ts - lGH / ω_ts) / (l0 / ω_ts) = (l0 - lGH) / l0 := by
    field_simp [ne_of_gt hω_ts, ne_of_gt hl0]
  have hgeneral : (∀ l1 l2, 0 < l1 → l1 ≤ l2 → l1 * K_mat l1 ≤ l2 * K_mat l2) →
      lGH ≤ l0 ∧
      0 ≤ (l0 / ω_ts - lGH / ω_ts) / (l0 / ω_ts) ∧
      (l0 / ω_ts - lGH / ω_ts) / (l0 / ω_ts) ≤
        matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
          (spectatorLambdaReal lam u (fun j => χ j l0)) l0 / l0 ∧
      matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
          (spectatorLambdaReal lam u (fun j => χ j l0)) l0 / l0 ≤
        (MC * l0 ^ 2)⁻¹ *
          ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2)) := by
    intro hKmat
    have hle : lGH ≤ l0 := by
      by_contra hgt
      push Not at hgt
      have h1 : l0 ^ 2 < lGH ^ 2 := by nlinarith
      have h2 : l0 * K_mat l0 ≤ lGH * K_mat lGH := hKmat l0 lGH hl0 (le_of_lt hgt)
      have h3 := hlK_nn lGH hlGH
      linarith
    have hsub : (l0 - lGH) * (l0 + lGH) + (l0 * K_mat l0 - lGH * K_mat lGH) =
        lGH * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ lGH)
          (spectatorLambdaReal lam u (fun j => χ j lGH)) lGH := by linarith
    have hKdiff_nn : 0 ≤ l0 * K_mat l0 - lGH * K_mat lGH :=
      sub_nonneg.mpr (hKmat lGH l0 hlGH hle)
    have h1 : (l0 - lGH) * l0 ≤
        l0 * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
          (spectatorLambdaReal lam u (fun j => χ j l0)) l0 := by
      have hmono := hlK_mono lGH l0 hlGH hle
      nlinarith
    have hbound1 : (l0 - lGH) / l0 ≤
        matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
          (spectatorLambdaReal lam u (fun j => χ j l0)) l0 / l0 := by
      rw [div_le_div_iff_of_pos_right hl0]
      nlinarith
    have hbound2 : matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
          (spectatorLambdaReal lam u (fun j => χ j l0)) l0 / l0 ≤
        (MC * l0 ^ 2)⁻¹ *
          ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2)) := by
      have hbare := hlK_le_bare l0 hl0
      have hl0_sq : 0 < l0 ^ 2 := sq_pos_of_pos hl0
      calc
        matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
            (spectatorLambdaReal lam u (fun j => χ j l0)) l0 / l0
            = (l0 * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
                (spectatorLambdaReal lam u (fun j => χ j l0)) l0) / l0 ^ 2 := by
              field_simp [ne_of_gt hl0]
        _ ≤ (MC⁻¹ * ∑ k : Fin M, (v k) ^ 2 * cavityDysonScalarReal (ω k) (γ k) l0) / l0 ^ 2 :=
              div_le_div_of_nonneg_right hbare (le_of_lt hl0_sq)
        _ = (MC * l0 ^ 2)⁻¹ *
              ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2)) := by
              simp only [cavityDysonScalarReal, mul_inv]
              ring
    rw [hratio]
    exact ⟨hle, div_nonneg (sub_nonneg.mpr hle) (le_of_lt hl0), hbound1, hbound2⟩
  refine ⟨hgeneral, ?_⟩
  rintro ⟨γ_m, hγm_nn, hKmat_eq⟩
  have hKmat_mono : ∀ l1 l2, 0 < l1 → l1 ≤ l2 → l1 * K_mat l1 ≤ l2 * K_mat l2 := by
    intro l1 l2 _ h12
    rw [hKmat_eq l1, hKmat_eq l2]
    exact mul_le_mul_of_nonneg_right h12 hγm_nn
  have hle : lGH ≤ l0 := (hgeneral hKmat_mono).1
  rw [hKmat_eq l0] at hroot0
  rw [hKmat_eq lGH] at hrootGH
  have hsub : (l0 - lGH) * (l0 + lGH + γ_m) =
      lGH * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ lGH)
        (spectatorLambdaReal lam u (fun j => χ j lGH)) lGH := by linarith
  have hmono := hlK_mono lGH l0 hlGH hle
  have hprod : (l0 - lGH) * (ω_ts ^ 2 / l0) ≤
      l0 * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
        (spectatorLambdaReal lam u (fun j => χ j l0)) l0 := by
    have hω_eq : l0 + γ_m = ω_ts ^ 2 / l0 := by
      field_simp [ne_of_gt hl0]; linarith
    have hge : ω_ts ^ 2 / l0 ≤ l0 + lGH + γ_m := by linarith
    have h1 : (l0 - lGH) * (ω_ts ^ 2 / l0) ≤ (l0 - lGH) * (l0 + lGH + γ_m) :=
      mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hle)
    linarith
  have hbound1 : (l0 - lGH) / l0 ≤
      l0 * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
        (spectatorLambdaReal lam u (fun j => χ j l0)) l0 / ω_ts ^ 2 := by
    have hω2 : 0 < ω_ts ^ 2 := sq_pos_of_pos hω_ts
    rw [div_le_div_iff₀ hl0 hω2]
    have : (l0 - lGH) * ω_ts ^ 2 = ((l0 - lGH) * (ω_ts ^ 2 / l0)) * l0 := by
      field_simp [ne_of_gt hl0]
    rw [this]
    exact mul_le_mul_of_nonneg_right hprod (le_of_lt hl0)
  have hbound2 : l0 * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
        (spectatorLambdaReal lam u (fun j => χ j l0)) l0 / ω_ts ^ 2 ≤
      (MC * ω_ts ^ 2)⁻¹ *
        ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2)) := by
    have hbare := hlK_le_bare l0 hl0
    have hω2 : 0 < ω_ts ^ 2 := sq_pos_of_pos hω_ts
    calc
      l0 * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ l0)
          (spectatorLambdaReal lam u (fun j => χ j l0)) l0 / ω_ts ^ 2
          ≤ (MC⁻¹ * ∑ k : Fin M, (v k) ^ 2 * cavityDysonScalarReal (ω k) (γ k) l0) / ω_ts ^ 2 :=
            div_le_div_of_nonneg_right hbare (le_of_lt hω2)
      _ = (MC * ω_ts ^ 2)⁻¹ *
            ∑ k : Fin M, (v k) ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2)) := by
            simp only [cavityDysonScalarReal, mul_inv]
            ring
  rw [hratio]
  exact ⟨div_nonneg (sub_nonneg.mpr hle) (le_of_lt hl0), hbound1, hbound2⟩

end OpticalCavityChemistryParadox.Proofs
