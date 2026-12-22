-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.System

import Mathlib

@[expose] public section

/-! # Discrete Fourier analysis on `P` beads

Orthogonality of characters, Parseval, the symbol of the cyclic difference, and real convolution
matrices with a prescribed even symbol, all for the coefficients `dftCoeff`. -/

namespace OpticalCavityChemistryParadox.BeadFourier

open scoped BigOperators ComplexConjugate

variable {P : ℕ} [NeZero P]

/-- The root of unity `e^{2πi/P}`. -/
noncomputable def zeta (P : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / P)

/-- The character `e^{2πi n s / P}`. -/
noncomputable def chi (n s : Fin P) : ℂ := zeta P ^ (n.1 * s.1)

private lemma zeta_prim : IsPrimitiveRoot (zeta P) P := Complex.isPrimitiveRoot_exp P (NeZero.ne P)

omit [NeZero P] in
lemma exp_eq_chi (n s : Fin P) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (P : ℂ)) = chi n s := by
  rw [chi, zeta, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma zeta_pow_mod (j : ℕ) : zeta P ^ (j % P) = zeta P ^ j := by
  conv_rhs => rw [← Nat.mod_add_div j P, pow_add, pow_mul, zeta_prim.pow_eq_one, one_pow, mul_one]

omit [NeZero P] in
lemma chi_comm (n s : Fin P) : chi n s = chi s n := by
  unfold chi
  rw [mul_comm]

lemma chi_zero_left (s : Fin P) : chi 0 s = 1 := by simp [chi]

lemma chi_add (n s t : Fin P) : chi n (s + t) = chi n s * chi n t := by
  unfold chi
  rw [Fin.val_add, mul_comm, pow_mul, zeta_pow_mod, ← pow_mul, ← pow_add]
  congr 1
  ring

lemma chi_add_left (n m s : Fin P) : chi (n + m) s = chi n s * chi m s := by
  rw [chi_comm, chi_add, chi_comm s n, chi_comm s m]

lemma norm_chi (n s : Fin P) : ‖chi n s‖ = 1 := by
  rw [chi, norm_pow, zeta_prim.norm'_eq_one (NeZero.ne P), one_pow]

lemma conj_chi_mul (n s : Fin P) : conj (chi n s) * chi n s = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chi]
  norm_num

lemma chi_neg_left (n s : Fin P) : chi (-n) s = conj (chi n s) := by
  have hne : chi n s ≠ 0 := by
    intro h
    have := norm_chi n s
    simp [h] at this
  apply mul_right_cancel₀ hne
  rw [conj_chi_mul, ← chi_add_left, neg_add_cancel, chi_zero_left]

lemma sum_chi (j : Fin P) : ∑ s, chi j s = if j = 0 then (P : ℂ) else 0 := by
  split_ifs with hj
  · subst hj
    simp [chi_zero_left]
  · have hj' : j.1 ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
    have h1 : zeta P ^ j.1 ≠ 1 := zeta_prim.pow_ne_one_of_pos_of_lt hj' j.2
    have h2 : ∑ s : Fin P, chi j s = ∑ i ∈ Finset.range P, (zeta P ^ j.1) ^ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun s _ => by rw [chi, pow_mul]
    rw [h2, geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, zeta_prim.pow_eq_one, one_pow, sub_self,
      zero_div]

lemma sum_chi_mul_conj (n m : Fin P) :
    ∑ s, chi n s * conj (chi m s) = if n = m then (P : ℂ) else 0 := by
  have : ∀ s, chi n s * conj (chi m s) = chi (n - m) s := fun s => by
    rw [← chi_neg_left, ← chi_add_left, sub_eq_add_neg]
  simp_rw [this, sum_chi, sub_eq_zero]

omit [NeZero P] in
lemma dft_eq (f : Fin P → ℝ) (n : Fin P) :
    dftCoeff f n = (P : ℂ)⁻¹ * ∑ s, chi n s * (f s : ℂ) := by
  unfold dftCoeff
  simp_rw [exp_eq_chi]

omit [NeZero P] in
lemma dft_zero (n : Fin P) : dftCoeff (fun _ : Fin P => (0 : ℝ)) n = 0 := by simp [dft_eq]

omit [NeZero P] in
lemma dft_add (f g : Fin P → ℝ) (n : Fin P) :
    dftCoeff (fun s => f s + g s) n = dftCoeff f n + dftCoeff g n := by
  simp only [dft_eq, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

omit [NeZero P] in
lemma dft_sub (f g : Fin P → ℝ) (n : Fin P) :
    dftCoeff (fun s => f s - g s) n = dftCoeff f n - dftCoeff g n := by
  simp only [dft_eq, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]

omit [NeZero P] in
lemma dft_const_mul (c : ℝ) (f : Fin P → ℝ) (n : Fin P) :
    dftCoeff (fun s => c * f s) n = c * dftCoeff f n := by
  simp only [dft_eq, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma dft_shift (f : Fin P → ℝ) (n : Fin P) :
    dftCoeff (fun s => f (s + 1)) n = conj (chi n 1) * dftCoeff f n := by
  rw [dft_eq, dft_eq, ← Equiv.sum_comp (Equiv.addRight (1 : Fin P)) (fun s => chi n s * (f s : ℂ))]
  simp only [Equiv.coe_addRight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [chi_add]
  linear_combination (-(P : ℂ)⁻¹ * chi n s * (f (s + 1) : ℂ)) * conj_chi_mul n 1

omit [NeZero P] in
lemma sum_sum_ite (g : Fin P → Fin P → ℂ) :
    ∑ s, ∑ t, g s t * (if s = t then (P : ℂ) else 0) = P * ∑ s, g s s := by
  simp [Finset.mul_sum, mul_comm]

/-- Parseval for `P` beads. -/
lemma parseval (f : Fin P → ℝ) : ∑ s, f s ^ 2 = P * ∑ n, ‖dftCoeff f n‖ ^ 2 := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ n, ((‖dftCoeff f n‖ : ℂ)) ^ 2 =
      ((P : ℂ)⁻¹) ^ 2 * ∑ s, ∑ t, ((f s : ℂ) * f t) * (chi n s * conj (chi n t)) := fun n => by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, dft_eq]
    simp only [map_mul, map_sum, map_inv₀, Complex.conj_natCast, Complex.conj_ofReal]
    rw [show ∀ a b : ℂ, (P : ℂ)⁻¹ * a * ((P : ℂ)⁻¹ * b) = ((P : ℂ)⁻¹) ^ 2 * (a * b) from
      fun a b => by ring, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  have h2 : ∑ n, ∑ s, ∑ t, ((f s : ℂ) * f t) * (chi n s * conj (chi n t)) =
      P * ∑ s, (f s : ℂ) * f s := by
    rw [← sum_sum_ite fun s t => (f s : ℂ) * f t, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← sum_chi_mul_conj s t]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by rw [chi_comm n s, chi_comm n t]
  simp_rw [h1]
  rw [← Finset.mul_sum, h2]
  simp_rw [← pow_two]
  field_simp

lemma chi_one_right (n : Fin P) : chi n 1 = zeta P ^ n.1 := by
  have h : ((1 : Fin P) : ℕ) = 1 % P := Fin.val_one' P
  rw [chi, h, mul_comm, pow_mul, zeta_pow_mod, pow_one]

lemma norm_chi_sub_one (n : Fin P) :
    ‖conj (chi n 1) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * n.1 / P) ^ 2 := by
  have h1 : conj (chi n 1) - 1 = conj (chi n 1 - 1) := by simp
  have h2 : chi n 1 = Complex.exp (Complex.I * ((2 * (Real.pi * n.1 / P) : ℝ) : ℂ)) := by
    rw [chi_one_right, zeta, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1, Complex.norm_conj, h2, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  ring

/-- The cyclic difference has symbol `4 sin²(π n / P)`. -/
lemma sum_diff_sq (f : Fin P → ℝ) : ∑ s, (f (s + 1) - f s) ^ 2 =
    P * ∑ n : Fin P, 4 * Real.sin (Real.pi * n.1 / P) ^ 2 * ‖dftCoeff f n‖ ^ 2 := by
  rw [parseval]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dft_sub (fun s => f (s + 1)) f, dft_shift, ← norm_chi_sub_one, ← mul_pow, ← norm_mul]
  congr 2
  ring

/-- The springs in the Fourier basis. -/
lemma springExponent_eq {β hbar : ℝ} (hβ : 0 < β) (hħ : 0 < hbar) (m : ℝ) (z : Fin P → ℝ) :
    springExponent β hbar P m z =
      ∑ n : Fin P, β / 2 * m * ringPolymerFreq P β hbar n ^ 2 * ‖dftCoeff z n‖ ^ 2 := by
  rw [springExponent, sum_diff_sq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold ringPolymerFreq
  field_simp
  ring

/-- A bead average of squares in the Fourier basis. -/
lemma avg_sq_eq (β : ℝ) (f : Fin P → ℝ) :
    β / P * ∑ s, f s ^ 2 = ∑ n, β * ‖dftCoeff f n‖ ^ 2 := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [parseval, ← Finset.mul_sum]
  field_simp

/-! ### Convolution matrices -/

/-- The real matrix that multiplies the `n`-th Fourier coefficient by `c n`, for even `c`. -/
noncomputable def mult (c : Fin P → ℝ) : Matrix (Fin P) (Fin P) ℝ := fun s t =>
  ((P : ℂ)⁻¹ * ∑ m, (c m : ℂ) * (conj (chi m s) * chi m t)).re

lemma mult_ofReal {c : Fin P → ℝ} (hc : ∀ m, c (-m) = c m) (s t : Fin P) :
    (mult c s t : ℂ) = (P : ℂ)⁻¹ * ∑ m, (c m : ℂ) * (conj (chi m s) * chi m t) := by
  rw [mult]
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← Equiv.sum_comp (Equiv.neg (Fin P)) fun m => (c m : ℂ) * (conj (chi m s) * chi m t)]
  simp only [map_mul, map_sum, map_inv₀, Complex.conj_natCast, Complex.conj_ofReal, Equiv.neg_apply,
    hc, chi_neg_left, Complex.conj_conj]
  rw [← Equiv.sum_comp (Equiv.neg (Fin P)) fun m => (c m : ℂ) * (conj (chi m s) * chi m t)]
  simp only [Equiv.neg_apply, hc, chi_neg_left, Complex.conj_conj]

lemma dft_mult {c : Fin P → ℝ} (hc : ∀ m, c (-m) = c m) (f : Fin P → ℝ) (n : Fin P) :
    dftCoeff (fun s => ∑ t, mult c s t * f t) n = c n * dftCoeff f n := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  rw [dft_eq]
  push_cast
  simp_rw [mult_ofReal hc]
  have h1 : ∀ s, chi n s * ∑ t, (P : ℂ)⁻¹ * (∑ m, (c m : ℂ) * (conj (chi m s) * chi m t)) * f t =
      ∑ m, ((c m : ℂ) * dftCoeff f m) * (chi n s * conj (chi m s)) := fun s => by
    simp only [dft_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chi_mul_conj]
  simp
  field_simp

lemma mult_col_sum {c : Fin P → ℝ} (hc : ∀ m, c (-m) = c m) (t : Fin P) :
    ∑ s, mult c s t = c 0 := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  apply Complex.ofReal_injective
  push_cast
  simp_rw [mult_ofReal hc]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ m, ∑ s, (c m : ℂ) * (conj (chi m s) * chi m t) =
      (c m : ℂ) * chi m t * (if 0 = m then (P : ℂ) else 0) := fun m => by
    rw [← sum_chi_mul_conj 0 m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [chi_zero_left]; ring
  simp_rw [h1]
  simp [chi_zero_left]
  field_simp

/-! ### The ring-polymer frequencies -/

lemma freq_zero (β hbar : ℝ) : ringPolymerFreq P β hbar (0 : Fin P) = 0 := by
  simp [ringPolymerFreq]

lemma freq_nonneg {β hbar : ℝ} (hβ : 0 < β) (hħ : 0 < hbar) (n : Fin P) :
    0 ≤ ringPolymerFreq P β hbar n := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  refine mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
  rw [div_le_iff₀ hP]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr n.2.le) Real.pi_pos.le

lemma freq_neg (β hbar : ℝ) (n : Fin P) :
    ringPolymerFreq P β hbar (-n : Fin P) = ringPolymerFreq P β hbar n := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  by_cases hn : n = 0
  · simp [hn]
  have hn' : n.1 ≠ 0 := fun h => hn (Fin.ext (by simpa using h))
  have h1 : ((-n : Fin P) : ℕ) = P - n.1 := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos P) (Nat.pos_of_ne_zero hn'))]
  unfold ringPolymerFreq
  rw [h1, Nat.cast_sub n.2.le, ← Real.sin_pi_sub]
  congr 2
  field_simp
  ring

end OpticalCavityChemistryParadox.BeadFourier
