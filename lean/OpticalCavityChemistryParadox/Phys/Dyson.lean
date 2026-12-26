-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators Matrix
open MeasureTheory Filter

/-! ### Rules for the Laplace transform -/

private lemma LaplaceConv.add {f g : ℝ → ℂ} {z : ℂ} (hf : LaplaceConv f z)
    (hg : LaplaceConv g z) : LaplaceConv (fun t => f t + g t) z := by
  have h := Integrable.add hf hg
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply]
  ring

private lemma LaplaceConv.const_mul {f : ℝ → ℂ} {z : ℂ} (hf : LaplaceConv f z) (a : ℂ) :
    LaplaceConv (fun t => a * f t) z := by
  have h := Integrable.const_mul hf a
  refine h.congr (Eventually.of_forall fun t => ?_)
  ring

private lemma LaplaceConv.sum {n : ℕ} {f : Fin n → ℝ → ℂ} {z : ℂ}
    (hf : ∀ i, LaplaceConv (f i) z) : LaplaceConv (fun t => ∑ i, f i t) z := by
  have h := integrable_finsetSum (μ := volume.restrict (Set.Ioi (0 : ℝ))) Finset.univ
    (f := fun i t => Complex.exp (-z * t) * f i t) fun i _ => hf i
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [Finset.mul_sum]

private lemma laplaceT_add {f g : ℝ → ℂ} {z : ℂ} (hf : LaplaceConv f z)
    (hg : LaplaceConv g z) :
    laplaceT (fun t => f t + g t) z = laplaceT f z + laplaceT g z := by
  unfold laplaceT
  rw [← integral_add hf hg]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_add _ _ _)

private lemma laplaceT_const_mul (f : ℝ → ℂ) (z a : ℂ) :
    laplaceT (fun t => a * f t) z = a * laplaceT f z := by
  unfold laplaceT
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_left_comm _ _ _)

private lemma laplaceT_sum {n : ℕ} {f : Fin n → ℝ → ℂ} {z : ℂ}
    (hf : ∀ i, LaplaceConv (f i) z) :
    laplaceT (fun t => ∑ i, f i t) z = ∑ i, laplaceT (f i) z := by
  unfold laplaceT
  rw [← integral_finsetSum Finset.univ fun i _ => hf i]
  exact integral_congr_ae (Eventually.of_forall fun t => Finset.mul_sum _ _ _)

/-- `L[f'] = z L[f] - f(0)`. -/
private lemma laplaceT_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) {z : ℂ}
    (h0 : LaplaceConv (fun t => (f t : ℂ)) z)
    (h1 : LaplaceConv (fun t => ((deriv f t : ℝ) : ℂ)) z) :
    laplaceT (fun t => ((deriv f t : ℝ) : ℂ)) z = z * laplaceT (fun t => (f t : ℂ)) z - f 0 := by
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-z * s) * (f s : ℂ))
      (Complex.exp (-z * t) * ((deriv f t : ℝ) : ℂ) - z * (Complex.exp (-z * t) * (f t : ℂ))) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-z * s)) (Complex.exp (-z * t) * (-z)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      exact hlin.cexp
    have hfc : HasDerivAt (fun s : ℝ => (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
      (hf t).hasDerivAt.ofReal_comp
    convert hexp.mul hfc using 1
    ring
  have h0z : IntegrableOn (fun t : ℝ => z * (Complex.exp (-z * t) * (f t : ℂ))) (Set.Ioi 0) :=
    Integrable.const_mul h0 z
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * ((deriv f t : ℝ) : ℂ) -
      z * (Complex.exp (-z * t) * (f t : ℂ))) (Set.Ioi 0) := Integrable.sub h1 h0z
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hder t) hint h0
  have hkey := integral_Ioi_of_hasDerivAt_of_tendsto (hder 0).continuousAt.continuousWithinAt
    (fun t _ => hder t) hint hlim
  rw [integral_sub h1 h0z, integral_const_mul] at hkey
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hkey
  unfold laplaceT
  linear_combination hkey

/-! ### The transformed equations of motion -/

/-- Transform of the matter polarisation `μ' Q + ∑_j u_j μ_j` seen by one mode. -/
private lemma laplace_source {J : ℕ} (a : ℝ) (b : Fin J → ℝ) {z : ℂ} {Q : ℝ → ℝ}
    {μs : Fin J → ℝ → ℝ} (hQc : LaplaceConv (fun t => (Q t : ℂ)) z)
    (hμc : ∀ j, LaplaceConv (fun t => (μs j t : ℂ)) z) :
    LaplaceConv (fun t => ((a * Q t + ∑ j, b j * μs j t : ℝ) : ℂ)) z ∧
      laplaceT (fun t => ((a * Q t + ∑ j, b j * μs j t : ℝ) : ℂ)) z =
        a * laplaceT (fun t => (Q t : ℂ)) z + ∑ j, b j * laplaceT (fun t => (μs j t : ℂ)) z := by
  have hfun : (fun t => ((a * Q t + ∑ j, b j * μs j t : ℝ) : ℂ)) =
      fun t => (a : ℂ) * (Q t : ℂ) + ∑ j, (b j : ℂ) * (μs j t : ℂ) := by
    funext t; push_cast; rfl
  have h1 := hQc.const_mul (a : ℂ)
  have h2 := fun j => (hμc j).const_mul (b j : ℂ)
  rw [hfun]
  refine ⟨h1.add (LaplaceConv.sum h2), ?_⟩
  rw [laplaceT_add h1 (LaplaceConv.sum h2), laplaceT_const_mul, laplaceT_sum h2]
  simp only [laplaceT_const_mul]

/-- Transform of `a f + b g` for real functions and constants. -/
private lemma laplace_comb (a b : ℝ) {z : ℂ} {f g : ℝ → ℝ}
    (hf : LaplaceConv (fun t => (f t : ℂ)) z) (hg : LaplaceConv (fun t => (g t : ℂ)) z) :
    LaplaceConv (fun t => ((a * f t + b * g t : ℝ) : ℂ)) z ∧
      laplaceT (fun t => ((a * f t + b * g t : ℝ) : ℂ)) z =
        a * laplaceT (fun t => (f t : ℂ)) z + b * laplaceT (fun t => (g t : ℂ)) z := by
  have hfun : (fun t => ((a * f t + b * g t : ℝ) : ℂ)) =
      fun t => (a : ℂ) * (f t : ℂ) + (b : ℂ) * (g t : ℂ) := by
    funext t; push_cast; rfl
  rw [hfun]
  refine ⟨(hf.const_mul _).add (hg.const_mul _), ?_⟩
  rw [laplaceT_add (hf.const_mul _) (hg.const_mul _), laplaceT_const_mul, laplaceT_const_mul]

/-- Transformed equation of motion of one damped driven mode. -/
private lemma laplace_mode_eq (ω γ lam : ℝ) {z : ℂ} {q S ξ : ℝ → ℝ} (hq : ContDiff ℝ 2 q)
    (hqc : LaplaceConv (fun t => (q t : ℂ)) z)
    (hq'c : LaplaceConv (fun t => ((deriv q t : ℝ) : ℂ)) z)
    (hq''c : LaplaceConv (fun t => ((deriv (deriv q) t : ℝ) : ℂ)) z)
    (hSc : LaplaceConv (fun t => (S t : ℂ)) z) (hξc : LaplaceConv (fun t => (ξ t : ℂ)) z)
    (heom : ∀ t > 0, deriv (deriv q) t + γ * deriv q t + ω ^ 2 * q t =
      -(ω * lam * S t) + ξ t) :
    (z ^ 2 + z * γ + (ω : ℂ) ^ 2) * laplaceT (fun t => (q t : ℂ)) z =
      -(ω * lam * laplaceT (fun t => (S t : ℂ)) z) +
        (laplaceT (fun t => (ξ t : ℂ)) z + (z + γ) * q 0 + ((deriv q 0 : ℝ) : ℂ)) := by
  have hd1 := laplaceT_deriv (hq.differentiable two_ne_zero) hqc hq'c
  have hd2 := laplaceT_deriv hq.differentiable_deriv_two hq'c hq''c
  have hL := laplace_comb γ (ω ^ 2) hq'c hqc
  have hL' := laplace_comb 1 1 hq''c hL.1
  have hR := laplace_comb (-(ω * lam)) 1 hSc hξc
  have hcongr : laplaceT (fun t => ((1 * deriv (deriv q) t +
      1 * (γ * deriv q t + ω ^ 2 * q t) : ℝ) : ℂ)) z =
      laplaceT (fun t => ((-(ω * lam) * S t + 1 * ξ t : ℝ) : ℂ)) z := by
    unfold laplaceT
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h := heom t ht
    have h' : 1 * deriv (deriv q) t + 1 * (γ * deriv q t + ω ^ 2 * q t) =
        -(ω * lam) * S t + 1 * ξ t := by linarith
    simp only [h']
  rw [hL'.2, hL.2, hR.2, hd2, hd1] at hcongr
  push_cast at hcongr
  linear_combination hcongr

/-- `Λ E` for the spectator matrix `Λ`, reorganised as a sum over spectators. -/
private lemma spectatorLambda_mulVec {M J : ℕ} (lam : Fin M → ℝ) (u : Fin M → Fin J → ℝ)
    (χ : Fin J → ℂ) (E : Fin M → ℂ) (k : Fin M) :
    (spectatorLambda lam u χ).mulVec E k =
      lam k * ∑ j, u k j * (χ j * ∑ k', (lam k' * u k' j : ℂ) * E k') := by
  simp only [Matrix.mulVec, dotProduct, spectatorLambda, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => ?_
  ring

/-- **Theorem 3.3(a), Eq. (12), from the equations of motion**, at a fixed `z` with `Re z > 0` where
the Laplace transforms converge, `z² + z γ_k + ω_k² ≠ 0` for every mode, and `1 + D Λ` is
invertible. The cavity modes obey `q̈_k + γ_k q̇_k + ω_k² q_k = -ω_k λ_k (μ'_k Q + P_k) + ξ_k(t)`,
and the `J` spectators respond linearly in Laplace space, `μ̂_j = -χ_j ∑_k λ_k u_{kj} Ê_k + η̂_j`,
to the field `E_k = ω_k q_k + λ_k (μ'_k Q + P_k)` with `P_k = ∑_j u_{kj} μ_j`. The force of the
cavity on the reacting unit is `-∑_k λ_k μ'_k E_k`. Its Laplace transform is `-M_C K̂(z) L[Q̇](z)`
with the matrix Dyson kernel (12), plus a term that contains only the noise sources and the initial
values. -/
theorem gle_kernel {M J : ℕ} (MC : ℝ) (hMC : 0 < MC) (ω γ lam μ' : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℂ) (z : ℂ) (hz : 0 < z.re)
    (hres : ∀ k, z ^ 2 + z * γ k + (ω k : ℂ) ^ 2 ≠ 0)
    (hdet : IsUnit (1 + cavityDysonDiag ω γ z * spectatorLambda lam u χ))
    (Q : ℝ → ℝ) (q ξ : Fin M → ℝ → ℝ) (μs η : Fin J → ℝ → ℝ)
    (hQ : Differentiable ℝ Q) (hq : ∀ k, ContDiff ℝ 2 (q k))
    (hQc : LaplaceConv (fun t => Q t) z) (hQ'c : LaplaceConv (fun t => ((deriv Q t : ℝ) : ℂ)) z)
    (hqc : ∀ k, LaplaceConv (fun t => q k t) z)
    (hq'c : ∀ k, LaplaceConv (fun t => ((deriv (q k) t : ℝ) : ℂ)) z)
    (hq''c : ∀ k, LaplaceConv (fun t => ((deriv (deriv (q k)) t : ℝ) : ℂ)) z)
    (hξc : ∀ k, LaplaceConv (fun t => ξ k t) z) (hμc : ∀ j, LaplaceConv (fun t => μs j t) z)
    (hηc : ∀ j, LaplaceConv (fun t => η j t) z)
    (heom : ∀ k, ∀ t > 0, deriv (deriv (q k)) t + γ k * deriv (q k) t + ω k ^ 2 * q k t =
      -(ω k * lam k * (μ' k * Q t + ∑ j, u k j * μs j t)) + ξ k t)
    (hresp : ∀ j, laplaceT (fun t => μs j t) z =
      -(χ j) * ∑ k, (lam k * u k j : ℂ) * laplaceT (fun t =>
        ((ω k * q k t + lam k * (μ' k * Q t + ∑ j', u k j' * μs j' t) : ℝ) : ℂ)) z +
        laplaceT (fun t => η j t) z) :
    laplaceT (fun t => ((-∑ k, lam k * μ' k *
        (ω k * q k t + lam k * (μ' k * Q t + ∑ j, u k j * μs j t)) : ℝ) : ℂ)) z =
      -(MC * matrixDysonKernel MC (fun k => lam k * μ' k) (cavityDysonDiag ω γ z)
          (spectatorLambda lam u χ) z) * laplaceT (fun t => ((deriv Q t : ℝ) : ℂ)) z -
        ((fun k => ((lam k * μ' k : ℝ) : ℂ)) ⬝ᵥ
          (1 + cavityDysonDiag ω γ z * spectatorLambda lam u χ)⁻¹.mulVec fun k =>
            cavityDysonScalar (ω k) (γ k) z * (lam k * μ' k) * Q 0 / z +
            ω k * (laplaceT (fun t => ξ k t) z + (z + γ k) * q k 0 + ((deriv (q k) 0 : ℝ) : ℂ)) /
              (z ^ 2 + z * γ k + (ω k : ℂ) ^ 2) +
            cavityDysonScalar (ω k) (γ k) z * lam k * ∑ j, u k j * laplaceT (fun t => η j t) z) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hMC0 : (MC : ℂ) ≠ 0 := by exact_mod_cast hMC.ne'
  -- transforms of the source and of the field
  have hS := fun k => laplace_source (μ' k) (u k) hQc hμc
  have hE := fun k => laplace_comb (ω k) (lam k) (hqc k) (hS k).1
  set E : Fin M → ℂ := fun k => laplaceT (fun t =>
    ((ω k * q k t + lam k * (μ' k * Q t + ∑ j, u k j * μs j t) : ℝ) : ℂ)) z with hEdef
  set v : Fin M → ℂ := fun k => ((lam k * μ' k : ℝ) : ℂ) with hvdef
  have hforce : laplaceT (fun t => ((-∑ k, lam k * μ' k *
      (ω k * q k t + lam k * (μ' k * Q t + ∑ j, u k j * μs j t)) : ℝ) : ℂ)) z = -(v ⬝ᵥ E) := by
    have hfun : (fun t => ((-∑ k, lam k * μ' k *
        (ω k * q k t + lam k * (μ' k * Q t + ∑ j, u k j * μs j t)) : ℝ) : ℂ)) =
        fun t => ∑ k, (-v k) * ((ω k * q k t +
          lam k * (μ' k * Q t + ∑ j, u k j * μs j t) : ℝ) : ℂ) := by
      funext t
      rw [Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_mul, neg_mul]
    rw [hfun, laplaceT_sum fun k => (hE k).1.const_mul (-v k)]
    rw [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [laplaceT_const_mul, neg_mul]
  -- the linear system for the field
  set A := 1 + cavityDysonDiag ω γ z * spectatorLambda lam u χ with hA
  set s : Fin M → ℂ := fun k =>
    cavityDysonScalar (ω k) (γ k) z * (lam k * μ' k) * Q 0 / z +
      ω k * (laplaceT (fun t => ξ k t) z + (z + γ k) * q k 0 + ((deriv (q k) 0 : ℝ) : ℂ)) /
        (z ^ 2 + z * γ k + (ω k : ℂ) ^ 2) +
      cavityDysonScalar (ω k) (γ k) z * lam k * ∑ j, u k j * laplaceT (fun t => η j t) z with hs
  set LQ' := laplaceT (fun t => ((deriv Q t : ℝ) : ℂ)) z with hLQ'
  have hsys : A.mulVec E = (LQ' / z) • (cavityDysonDiag ω γ z).mulVec v + s := by
    funext k
    have hmode := laplace_mode_eq (ω k) (γ k) (lam k) (hq k) (hqc k) (hq'c k) (hq''c k)
      (hS k).1 (hξc k) (heom k)
    have hQt := laplaceT_deriv hQ hQc hQ'c
    have hEk : E k = _ := (hE k).2
    have hΛ : (spectatorLambda lam u χ).mulVec E k =
        lam k * (∑ j, u k j * laplaceT (fun t => (η j t : ℂ)) z -
          ∑ j, u k j * laplaceT (fun t => (μs j t : ℂ)) z) := by
      rw [spectatorLambda_mulVec, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hresp j]
      ring
    have hlhs : A.mulVec E k =
        E k + cavityDysonScalar (ω k) (γ k) z * (spectatorLambda lam u χ).mulVec E k := by
      rw [hA, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
        cavityDysonDiag, Matrix.mulVec_diagonal]
    have hrhs : ((LQ' / z) • (cavityDysonDiag ω γ z).mulVec v + s) k =
        LQ' / z * (cavityDysonScalar (ω k) (γ k) z * v k) + s k := by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cavityDysonDiag, Matrix.mulVec_diagonal]
    rw [hlhs, hrhs, hΛ, hEk, (hS k).2]
    rw [(hS k).2] at hmode
    simp only [hs, hvdef]
    rw [← hLQ'] at hQt
    generalize laplaceT (fun t => (q k t : ℂ)) z = qh at *
    generalize laplaceT (fun t => (Q t : ℂ)) z = Qh at *
    generalize laplaceT (fun t => (ξ k t : ℂ)) z = ξh at *
    generalize ∑ j, (u k j : ℂ) * laplaceT (fun t => (μs j t : ℂ)) z = Ph at *
    generalize ∑ j, (u k j : ℂ) * laplaceT (fun t => (η j t : ℂ)) z = Nh at *
    have hden := hres k
    have hD : cavityDysonScalar (ω k) (γ k) z =
        1 - (ω k : ℂ) ^ 2 * (z ^ 2 + z * γ k + (ω k : ℂ) ^ 2)⁻¹ := by
      rw [eq_sub_iff_add_eq, cavityDysonScalar, div_eq_mul_inv, ← add_mul, mul_inv_cancel₀ hden]
    have hqh : qh = (z ^ 2 + z * γ k + (ω k : ℂ) ^ 2)⁻¹ *
        (-(ω k * lam k * (μ' k * Qh + Ph)) +
          (ξh + (z + γ k) * q k 0 + ((deriv (q k) 0 : ℝ) : ℂ))) := by
      rw [← hmode, inv_mul_cancel_left₀ hden]
    have hQh : Qh = (LQ' + Q 0) * z⁻¹ := by
      rw [hQt]
      field_simp
      ring
    rw [hD, hqh, hQh]
    generalize (z ^ 2 + z * γ k + (ω k : ℂ) ^ 2) = den at *
    push_cast
    ring
  have hE' : E = A⁻¹.mulVec ((LQ' / z) • (cavityDysonDiag ω γ z).mulVec v + s) := by
    rw [← hsys, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hdet), Matrix.one_mulVec]
  rw [hforce]
  conv_lhs => rw [hE']
  rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_smul, dotProduct_smul,
    Matrix.mulVec_mulVec, smul_eq_mul]
  have hK : (MC : ℂ) * matrixDysonKernel MC (fun k => lam k * μ' k) (cavityDysonDiag ω γ z)
      (spectatorLambda lam u χ) z = z⁻¹ * (v ⬝ᵥ (A⁻¹ * cavityDysonDiag ω γ z).mulVec v) := by
    unfold matrixDysonKernel
    rw [mul_inv, ← mul_assoc, mul_comm z⁻¹, ← mul_assoc, mul_inv_cancel₀ hMC0, one_mul]
  rw [hK]
  ring

private lemma spectatorLambdaReal_posSemidef {M J : ℕ} (lam : Fin M → ℝ)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ) (hχ : ∀ j, 0 ≤ χ j) :
    (spectatorLambdaReal lam u χ).PosSemidef := by
  have hd : (Matrix.diagonal χ).PosSemidef := Matrix.PosSemidef.diagonal hχ
  have h := hd.mul_mul_conjTranspose_same (Matrix.of fun (k : Fin M) j => lam k * u k j)
  convert h using 1
  ext k k'
  rw [Matrix.mul_apply]
  simp only [spectatorLambdaReal, Matrix.of_apply, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma cavityDysonScalarReal_pos {ω γ l : ℝ} (hω : 0 < ω) (hγ : 0 ≤ γ) (hl : 0 < l) :
    0 < cavityDysonScalarReal ω γ l := by
  unfold cavityDysonScalarReal
  have := mul_nonneg hl.le hγ
  positivity

/-- The matrix `1 + D Λ` is invertible at every `z = λ > 0`, for modes with damping `γ_k ≥ 0` and
spectators with `χ_j(λ) ≥ 0`. -/
theorem dyson_isUnit_real_axis {M J : ℕ} (ω γ lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (hγ : ∀ k, 0 ≤ γ k) (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ) (hχ : ∀ j, 0 ≤ χ j) (l : ℝ)
    (hl : 0 < l) :
    IsUnit (1 + cavityDysonDiagReal ω γ l * spectatorLambdaReal lam u χ) := by
  have hd := fun k => cavityDysonScalarReal_pos (hω k) (hγ k) hl
  have hDinv : (Matrix.diagonal fun k => (cavityDysonScalarReal (ω k) (γ k) l)⁻¹).PosDef :=
    Matrix.PosDef.diagonal fun k => inv_pos.mpr (hd k)
  have hD : (cavityDysonDiagReal ω γ l).PosDef := Matrix.PosDef.diagonal hd
  have hfac : 1 + cavityDysonDiagReal ω γ l * spectatorLambdaReal lam u χ =
      cavityDysonDiagReal ω γ l *
        ((Matrix.diagonal fun k => (cavityDysonScalarReal (ω k) (γ k) l)⁻¹) +
          spectatorLambdaReal lam u χ) := by
    rw [Matrix.mul_add, cavityDysonDiagReal, Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hd _).ne', Matrix.diagonal_one]
  rw [hfac]
  exact hD.isUnit.mul (hDinv.add_posSemidef (spectatorLambdaReal_posSemidef lam u χ hχ)).isUnit

/-- Damped harmonic spectators `χ(z) = f/(z² + z g + Ω²)` with positive strength and damping satisfy
the sign and monotonicity hypotheses of Theorem 3.3 on the spectator response: `χ(λ) > 0` and `χ`
non-increasing on `λ > 0`, and `ω Im χ(-iω) ≥ 0` for `ω > 0`. -/
theorem damped_oscillator_passive (f g Ω : ℝ) (hf : 0 < f) (hg : 0 < g) (hΩ : 0 < Ω) :
    (∀ l : ℝ, 0 < l → 0 < f / (l ^ 2 + l * g + Ω ^ 2)) ∧
      AntitoneOn (fun l : ℝ => f / (l ^ 2 + l * g + Ω ^ 2)) (Set.Ioi 0) ∧
      ∀ w : ℝ, 0 < w → 0 ≤ w * ((f : ℂ) / ((-Complex.I * w) ^ 2 + (-Complex.I * w) * g + Ω ^ 2)).im := by
  refine ⟨fun l hl => by positivity, fun a ha b hb hab => ?_, fun w hw => ?_⟩
  · have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    refine div_le_div_of_nonneg_left hf.le (by positivity) ?_
    gcongr
  · have hden : (-Complex.I * w) ^ 2 + (-Complex.I * w) * g + (Ω : ℂ) ^ 2 =
        ((Ω ^ 2 - w ^ 2 : ℝ) : ℂ) + ((-(w * g) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination (w : ℂ) ^ 2 * Complex.I_sq
    have him : ((f : ℂ) / ((-Complex.I * w) ^ 2 + (-Complex.I * w) * g + (Ω : ℂ) ^ 2)).im =
        f * (w * g) / Complex.normSq
          (((Ω ^ 2 - w ^ 2 : ℝ) : ℂ) + ((-(w * g) : ℝ) : ℂ) * Complex.I) := by
      rw [hden, Complex.div_im]
      simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re]
      ring
    rw [him]
    have := Complex.normSq_nonneg
      (((Ω ^ 2 - w ^ 2 : ℝ) : ℂ) + ((-(w * g) : ℝ) : ℂ) * Complex.I)
    positivity

/-- `(1 + c J)⁻¹` acts on constant vectors as division by `1 + M c`, for the all-ones matrix `J`. -/
private lemma rank_one_inv_mulVec {M : ℕ} (c w : ℂ) (h : 1 + M * c ≠ 0) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) + Matrix.of fun _ _ => c)⁻¹.mulVec (fun _ => w) =
      fun _ => w / (1 + M * c) := by
  have he : (1 + M * c) * (1 + M * c)⁻¹ = 1 := mul_inv_cancel₀ h
  have hinv : ((1 : Matrix (Fin M) (Fin M) ℂ) + Matrix.of fun _ _ => c) *
      (1 - Matrix.of fun _ _ => c / (1 + M * c)) = 1 := by
    have hsq : (Matrix.of fun _ _ => c : Matrix (Fin M) (Fin M) ℂ) *
        (Matrix.of fun _ _ => c / (1 + M * c)) = Matrix.of fun _ _ => M * (c * (c / (1 + M * c))) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, div_eq_mul_inv]
    linear_combination (-c) * he
  rw [Matrix.inv_eq_right_inv hinv, Matrix.sub_mulVec, Matrix.one_mulVec]
  funext k
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_eq_mul_inv]
  linear_combination (-w) * he

/-- `|x / (1 + x)| ≤ 2` for real `x ≥ 0` and for `|x| ≥ 2`. -/
private lemma norm_div_one_add_le {x : ℂ} (h : (∃ r : ℝ, 0 ≤ r ∧ x = r) ∨ 2 ≤ ‖x‖) :
    1 + x ≠ 0 ∧ ‖x / (1 + x)‖ ≤ 2 := by
  have hlow : 0 < ‖1 + x‖ ∧ ‖x‖ ≤ 2 * ‖1 + x‖ := by
    rcases h with ⟨r, hr, rfl⟩ | h
    · have h1 : ‖(1 : ℂ) + (r : ℂ)‖ = 1 + r := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith)]
      rw [h1, Complex.norm_of_nonneg hr]
      constructor <;> linarith
    · have h1 : ‖x‖ - 1 ≤ ‖1 + x‖ := by
        have := norm_sub_norm_le x (-1)
        rwa [norm_neg, norm_one, sub_neg_eq_add, add_comm x 1] at this
      constructor <;> linarith
  refine ⟨norm_pos_iff.mp hlow.1, ?_⟩
  rw [norm_div, div_le_iff₀ hlow.1]
  exact hlow.2

/-- Closed form of the kernel for equal modes and the uniform profile. -/
lemma rank_one_kernel {M J : ℕ} (MC a w : ℝ) (ω_c γ_c : ℝ) (χ : Fin J → ℂ) (z : ℂ)
    (h : 1 + (M : ℂ) * (a * a : ℝ) * cavityDysonScalar ω_c γ_c z * ∑ j, χ j ≠ 0) :
    matrixDysonKernel (M := M) MC (fun _ => a * w)
        (cavityDysonDiag (fun _ => ω_c) (fun _ => γ_c) z)
        (spectatorLambda (fun _ => a) (fun _ _ => 1) χ) z =
      (z * MC)⁻¹ * ((M : ℂ) * (a * a : ℝ) * cavityDysonScalar ω_c γ_c z * (w : ℂ) ^ 2 /
        (1 + (M : ℂ) * (a * a : ℝ) * cavityDysonScalar ω_c γ_c z * ∑ j, χ j)) := by
  set d := cavityDysonScalar ω_c γ_c z with hd
  set c : ℂ := d * ((a * a : ℝ) * ∑ j, χ j) with hc
  have hDΛ : cavityDysonDiag (fun _ : Fin M => ω_c) (fun _ => γ_c) z *
      spectatorLambda (fun _ => a) (fun _ _ => 1) χ = Matrix.of fun _ _ => c := by
    ext i j
    simp only [cavityDysonDiag, spectatorLambda, Matrix.diagonal_mul, Matrix.of_apply,
      Complex.ofReal_one, one_mul, hc, ← hd]
    push_cast
    ring
  have hcM : 1 + (M : ℂ) * (a * a : ℝ) * d * ∑ j, χ j = 1 + M * c := by rw [hc]; ring
  rw [hcM] at h ⊢
  have hDv : (cavityDysonDiag (fun _ : Fin M => ω_c) (fun _ => γ_c) z).mulVec
      (fun _ => ((a * w : ℝ) : ℂ)) = fun _ => d * ((a * w : ℝ) : ℂ) := by
    funext i
    rw [cavityDysonDiag, Matrix.mulVec_diagonal]
  unfold matrixDysonKernel
  rw [hDΛ, ← Matrix.mulVec_mulVec, hDv, rank_one_inv_mulVec c _ h]
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Rank-1 collapse.** For the uniform profile `u ≡ 1`, `N_TS`-fold concerted dipoles, equal modes
with damping `γ ≥ 0` and `λ² = α/N`, and a total susceptibility with `|∑ χ_j| ≥ c_χ N`, `c_χ > 0`,
one has `|K̂(z)| ≤ C N_TS / N` with `C` independent of `M`. This lower bound on the susceptibility
is assumed in both cases that are covered: the positive real axis with real `χ_j ≥ 0`, where the
denominator needs no separate margin, and any `z ≠ 0` with `|M λ² 𝒟(z) χ_tot(z)| ≥ 2`. -/
theorem rank_one_collapse {M J N : ℕ} (hN : 0 < N) (ω_c γ_c α m0 μ0 c_χ : ℝ) (N_TS : ℕ)
    (hω : 0 < ω_c) (hγ : 0 ≤ γ_c) (hα : 0 < α) (hm0 : 0 < m0) (hc : 0 < c_χ) (hTS : 0 < N_TS)
    (χ : Fin J → ℂ) (z : ℂ) (hz : z ≠ 0) (hfloor : c_χ * N ≤ ‖∑ j, χ j‖)
    (hside : (∃ l : ℝ, 0 < l ∧ z = l ∧ ∀ j, (χ j).im = 0 ∧ 0 ≤ (χ j).re) ∨
      2 ≤ ‖(M : ℂ) * (α / N : ℝ) * cavityDysonScalar ω_c γ_c z * ∑ j, χ j‖) :
    ‖matrixDysonKernel (M := M) (N_TS * m0) (fun _ => Real.sqrt (α / N) * (N_TS * μ0))
        (cavityDysonDiag (fun _ => ω_c) (fun _ => γ_c) z)
        (spectatorLambda (fun _ => Real.sqrt (α / N)) (fun _ _ => 1) χ) z‖ ≤
      2 * μ0 ^ 2 / (‖z‖ * m0 * c_χ) * (N_TS / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT' : (0 : ℝ) < N_TS := by exact_mod_cast hTS
  have hαN : 0 ≤ α / N := (div_pos hα hN').le
  have hsq : Real.sqrt (α / N) * Real.sqrt (α / N) = α / N := Real.mul_self_sqrt hαN
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hXpos : 0 < ‖∑ j, χ j‖ := lt_of_lt_of_le (mul_pos hc hN') hfloor
  have hX0 : ∑ j, χ j ≠ 0 := norm_pos_iff.mp hXpos
  set x : ℂ := (M : ℂ) * (α / N : ℝ) * cavityDysonScalar ω_c γ_c z * ∑ j, χ j with hx
  have hside' : (∃ r : ℝ, 0 ≤ r ∧ x = r) ∨ 2 ≤ ‖x‖ := by
    refine hside.imp ?_ id
    rintro ⟨l, hl, rfl, hχ⟩
    have hX : ∑ j, χ j = ((∑ j, (χ j).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => Complex.ext (by simp) (by simp [(hχ j).1])
    have hD : cavityDysonScalar ω_c γ_c (l : ℂ) = ((cavityDysonScalarReal ω_c γ_c l : ℝ) : ℂ) := by
      unfold cavityDysonScalar cavityDysonScalarReal
      push_cast
      rfl
    refine ⟨M * (α / N) * cavityDysonScalarReal ω_c γ_c l * ∑ j, (χ j).re, ?_, ?_⟩
    · have h1 := (cavityDysonScalarReal_pos hω hγ hl).le
      have h2 : 0 ≤ ∑ j, (χ j).re := Finset.sum_nonneg fun j _ => (hχ j).2
      positivity
    · rw [hx, hX, hD]
      push_cast
      ring
  obtain ⟨hx1, hx2⟩ := norm_div_one_add_le hside'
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
      ≤ (N_TS * μ0 ^ 2 / m0) * (‖z‖ * (c_χ * N))⁻¹ * 2 := by gcongr
    _ = 2 * μ0 ^ 2 / (‖z‖ * m0 * c_χ) * (N_TS / N) := by
      field_simp

end OpticalCavityChemistryParadox
