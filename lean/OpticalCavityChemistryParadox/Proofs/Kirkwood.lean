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

private lemma sum_sq_diff_eq {N : ℕ} (x : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 =
      2 * (N : ℝ) * (∑ i : Fin N, (x i) ^ 2) - 2 * (∑ i : Fin N, x i) ^ 2 := by
  have h1 : ∀ i : Fin N,
      ∑ j : Fin N, (x i - x j) ^ 2 =
        (N : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin N, x j) + ∑ j : Fin N, (x j) ^ 2 := by
    intro i
    calc
      ∑ j : Fin N, (x i - x j) ^ 2
          = ∑ j : Fin N, ((x i) ^ 2 - 2 * x i * x j + (x j) ^ 2) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ = (∑ _j : Fin N, (x i) ^ 2) - (∑ j : Fin N, 2 * x i * x j) + ∑ j : Fin N, (x j) ^ 2 := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (N : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin N, x j) + ∑ j : Fin N, (x j) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  calc
    ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2
        = ∑ i : Fin N, ((N : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin N, x j) +
            ∑ j : Fin N, (x j) ^ 2) := Finset.sum_congr rfl fun i _ => h1 i
    _ = (∑ i : Fin N, (N : ℝ) * (x i) ^ 2) -
        (∑ i : Fin N, 2 * x i * (∑ j : Fin N, x j)) +
        (∑ _i : Fin N, ∑ j : Fin N, (x j) ^ 2) := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (N : ℝ) * (∑ i : Fin N, (x i) ^ 2) -
        2 * (∑ i : Fin N, x i) * (∑ j : Fin N, x j) +
        (N : ℝ) * (∑ j : Fin N, (x j) ^ 2) := by
          rw [← Finset.mul_sum]
          have hmid : ∑ i : Fin N, 2 * x i * (∑ j : Fin N, x j) =
              2 * (∑ i : Fin N, x i) * (∑ j : Fin N, x j) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [hmid]
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (N : ℝ) * (∑ i : Fin N, (x i) ^ 2) - 2 * (∑ i : Fin N, x i) ^ 2 := by ring

private lemma kirkwood_quad_form {Ncorr : ℕ} (hN : 0 < Ncorr) (ω_mol K_dom : ℝ)
    (x : Fin Ncorr → ℝ) :
    (1 / 2 : ℝ) * (x ⬝ᵥ (kirkwoodHessian Ncorr ω_mol K_dom).mulVec x) =
      (ω_mol ^ 2 / 2) * (∑ i : Fin Ncorr, (x i) ^ 2) + kirkwoodAlignPotential K_dom x := by
  have hNne : (Ncorr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hmv : ∀ i : Fin Ncorr,
      (kirkwoodHessian Ncorr ω_mol K_dom).mulVec x i =
        (ω_mol ^ 2 + K_dom) * x i - (K_dom / (Ncorr : ℝ)) * (∑ j : Fin Ncorr, x j) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, kirkwoodHessian, Matrix.of_apply]
    calc
      ∑ j : Fin Ncorr, ((if i = j then ω_mol ^ 2 + K_dom else 0) - K_dom / (Ncorr : ℝ)) * x j
          = ∑ j : Fin Ncorr, ((if i = j then (ω_mol ^ 2 + K_dom) * x j else 0) -
              (K_dom / (Ncorr : ℝ)) * x j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
      _ = (∑ j : Fin Ncorr, if i = j then (ω_mol ^ 2 + K_dom) * x j else 0) -
          (∑ j : Fin Ncorr, (K_dom / (Ncorr : ℝ)) * x j) := Finset.sum_sub_distrib _ _
      _ = (ω_mol ^ 2 + K_dom) * x i - (K_dom / (Ncorr : ℝ)) * (∑ j : Fin Ncorr, x j) := by
          simp [Finset.mul_sum]
  have hdot : x ⬝ᵥ (kirkwoodHessian Ncorr ω_mol K_dom).mulVec x =
      (ω_mol ^ 2 + K_dom) * (∑ i : Fin Ncorr, (x i) ^ 2) -
        (K_dom / (Ncorr : ℝ)) * (∑ i : Fin Ncorr, x i) ^ 2 := by
    simp only [dotProduct]
    calc
      ∑ i : Fin Ncorr, x i * (kirkwoodHessian Ncorr ω_mol K_dom).mulVec x i
          = ∑ i : Fin Ncorr,
              ((ω_mol ^ 2 + K_dom) * (x i) ^ 2 -
                (K_dom / (Ncorr : ℝ)) * (∑ j : Fin Ncorr, x j) * x i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hmv i]; ring
      _ = (∑ i : Fin Ncorr, (ω_mol ^ 2 + K_dom) * (x i) ^ 2) -
          (∑ i : Fin Ncorr, (K_dom / (Ncorr : ℝ)) * (∑ j : Fin Ncorr, x j) * x i) :=
            Finset.sum_sub_distrib _ _
      _ = (ω_mol ^ 2 + K_dom) * (∑ i : Fin Ncorr, (x i) ^ 2) -
          (K_dom / (Ncorr : ℝ)) * (∑ i : Fin Ncorr, x i) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hdot, kirkwoodAlignPotential, sum_sq_diff_eq]
  field_simp [hNne]
  ring

theorem thm_3_3b_kirkwood_no_amplification
    (Ncorr : ℕ) (hN : 0 < Ncorr) (ω_mol K_dom β : ℝ)
    (hω : 0 < ω_mol) (hK : 0 ≤ K_dom) (hβ : 0 < β) :
    (∀ x : Fin Ncorr → ℝ,
      (1 / 2 : ℝ) * (x ⬝ᵥ (kirkwoodHessian Ncorr ω_mol K_dom).mulVec x) =
        (ω_mol ^ 2 / 2) * ∑ i : Fin Ncorr, (x i) ^ 2 + kirkwoodAlignPotential K_dom x) ∧
    (kirkwoodHessian Ncorr ω_mol K_dom).mulVec (fun _ => 1) = (ω_mol ^ 2) • (fun _ => 1) ∧
    (∀ v : Fin Ncorr → ℝ, ∑ i : Fin Ncorr, v i = 0 →
      (kirkwoodHessian Ncorr ω_mol K_dom).mulVec v = (ω_mol ^ 2 + K_dom) • v) ∧
    (kirkwoodHessian Ncorr ω_mol K_dom).PosDef ∧
    kirkwoodHessian Ncorr ω_mol K_dom * kirkwoodHessianInv Ncorr ω_mol K_dom = 1 ∧
    β⁻¹ * ((fun _ => 1) ⬝ᵥ (kirkwoodHessianInv Ncorr ω_mol K_dom).mulVec (fun _ => 1)) =
      (Ncorr : ℝ) / (β * ω_mol ^ 2) ∧
    (∀ i : Fin Ncorr,
      β⁻¹ * kirkwoodHessianInv Ncorr ω_mol K_dom i i =
        (β * (Ncorr : ℝ))⁻¹ *
          ((ω_mol ^ 2)⁻¹ + ((Ncorr : ℝ) - 1) * (ω_mol ^ 2 + K_dom)⁻¹) ∧
      ((fun _ => 1) ⬝ᵥ (kirkwoodHessianInv Ncorr ω_mol K_dom).mulVec (fun _ => 1)) /
        ((Ncorr : ℝ) * kirkwoodHessianInv Ncorr ω_mol K_dom i i) =
        kirkwoodGFactor Ncorr ω_mol K_dom) ∧
    kirkwoodGFactor Ncorr ω_mol 0 = 1 ∧
    (2 ≤ Ncorr → ∀ K1 K2 : ℝ, 0 ≤ K1 → K1 < K2 →
      kirkwoodGFactor Ncorr ω_mol K1 < kirkwoodGFactor Ncorr ω_mol K2) ∧
    (∀ (z γ : ℂ) (y : Fin Ncorr → ℂ),
      z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2 ≠ 0 →
      (((z ^ 2 + z * γ) • (1 : Matrix (Fin Ncorr) (Fin Ncorr) ℂ) +
        (kirkwoodHessian Ncorr ω_mol K_dom).map Complex.ofReal).mulVec y = fun _ => 1) →
      ((Ncorr : ℂ)⁻¹ * ∑ i : Fin Ncorr, y i) = (z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2)⁻¹) ∧
    (∀ a J1 J2 : ℝ, 0 < J1 → J1 < J2 → J2 < a →
      let H_soft : ℝ → Matrix (Fin Ncorr) (Fin Ncorr) ℝ := fun J =>
        Matrix.of fun i j => (if i = j then a else 0) - J / (Ncorr : ℝ)
      (H_soft J1).mulVec (fun _ => 1) = (a - J1) • (fun _ => 1) ∧
      (β * (Ncorr : ℝ))⁻¹ * ((a - J1)⁻¹ + ((Ncorr : ℝ) - 1) * a⁻¹) <
        (β * (Ncorr : ℝ))⁻¹ * ((a - J2)⁻¹ + ((Ncorr : ℝ) - 1) * a⁻¹)) := by
  have hNpos : (0 : ℝ) < (Ncorr : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (Ncorr : ℝ) ≠ 0 := ne_of_gt hNpos
  have hω2pos : 0 < ω_mol ^ 2 := sq_pos_of_pos hω
  have hω2ne : ω_mol ^ 2 ≠ 0 := ne_of_gt hω2pos
  have hωKpos : 0 < ω_mol ^ 2 + K_dom := by linarith
  have hωKne : ω_mol ^ 2 + K_dom ≠ 0 := ne_of_gt hωKpos
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hquad : ∀ x : Fin Ncorr → ℝ,
      (1 / 2 : ℝ) * (x ⬝ᵥ (kirkwoodHessian Ncorr ω_mol K_dom).mulVec x) =
        (ω_mol ^ 2 / 2) * ∑ i : Fin Ncorr, (x i) ^ 2 + kirkwoodAlignPotential K_dom x :=
    fun x => kirkwood_quad_form hN ω_mol K_dom x
  have hcom : (kirkwoodHessian Ncorr ω_mol K_dom).mulVec (fun _ => 1) =
      (ω_mol ^ 2) • (fun _ => 1) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, kirkwoodHessian, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, mul_one]
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp [hNne]
    ring
  have hrel : ∀ v : Fin Ncorr → ℝ, ∑ i : Fin Ncorr, v i = 0 →
      (kirkwoodHessian Ncorr ω_mol K_dom).mulVec v = (ω_mol ^ 2 + K_dom) • v := by
    intro v hv
    funext i
    simp only [Matrix.mulVec, dotProduct, kirkwoodHessian, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul]
    calc
      ∑ j : Fin Ncorr, ((if i = j then ω_mol ^ 2 + K_dom else 0) - K_dom / (Ncorr : ℝ)) * v j
          = ∑ j : Fin Ncorr, ((if i = j then (ω_mol ^ 2 + K_dom) * v j else 0) -
              (K_dom / (Ncorr : ℝ)) * v j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
      _ = (∑ j : Fin Ncorr, if i = j then (ω_mol ^ 2 + K_dom) * v j else 0) -
          (∑ j : Fin Ncorr, (K_dom / (Ncorr : ℝ)) * v j) := Finset.sum_sub_distrib _ _
      _ = (ω_mol ^ 2 + K_dom) * v i := by
          rw [← Finset.mul_sum, hv, mul_zero, sub_zero]
          simp
  have hposdef : (kirkwoodHessian Ncorr ω_mol K_dom).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, kirkwoodHessian, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · intro x hx
      have hsum_pos : 0 < ∑ i : Fin Ncorr, (x i) ^ 2 := by
        obtain ⟨i0, hi0⟩ : ∃ i0, x i0 ≠ 0 := by
          by_contra h
          push Not at h
          exact hx (funext h)
        exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
          ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
      have halign_nn : 0 ≤ kirkwoodAlignPotential K_dom x := by
        unfold kirkwoodAlignPotential
        exact mul_nonneg (div_nonneg hK (by positivity))
          (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      have hq := hquad x
      simp only [star_trivial]
      linarith [mul_pos (div_pos hω2pos two_pos) hsum_pos]
  have hmul : kirkwoodHessian Ncorr ω_mol K_dom * kirkwoodHessianInv Ncorr ω_mol K_dom = 1 := by
    ext i j
    simp only [Matrix.mul_apply, kirkwoodHessian, kirkwoodHessianInv, Matrix.of_apply,
      Matrix.one_apply]
    set a : ℝ := ω_mol ^ 2 + K_dom
    set b : ℝ := K_dom / (Ncorr : ℝ)
    set c : ℝ := a⁻¹
    set d : ℝ := ((ω_mol ^ 2)⁻¹ - a⁻¹) / (Ncorr : ℝ)
    have hsplit : ∀ k : Fin Ncorr,
        ((if i = k then a else 0) - b) * ((if k = j then c else 0) + d) =
          (if i = k then (if k = j then a * c else 0) else 0) +
          (if i = k then a * d else 0) -
          (if k = j then b * c else 0) - b * d := by
      intro k
      split_ifs <;> ring
    calc
      ∑ k : Fin Ncorr, ((if i = k then a else 0) - b) * ((if k = j then c else 0) + d)
          = ∑ k : Fin Ncorr,
              ((if i = k then (if k = j then a * c else 0) else 0) +
               (if i = k then a * d else 0) -
               (if k = j then b * c else 0) - b * d) :=
            Finset.sum_congr rfl fun k _ => hsplit k
      _ = (if i = j then a * c else 0) + a * d - b * c - (Ncorr : ℝ) * (b * d) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = if i = j then 1 else 0 := by
          have hac : a * c = 1 := mul_inv_cancel₀ hωKne
          have hrem : a * d - b * c - (Ncorr : ℝ) * (b * d) = 0 := by
            simp only [a, b, c, d]
            field_simp [hNne, hω2ne, hωKne]
            ring
          split_ifs
          · linarith
          · linarith
  have hinv_com : (kirkwoodHessianInv Ncorr ω_mol K_dom).mulVec (fun _ => 1) =
      (ω_mol ^ 2)⁻¹ • (fun _ => 1) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, kirkwoodHessianInv, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNne, hω2ne, hωKne]
    ring
  have hdot_inv : ((fun _ : Fin Ncorr => (1 : ℝ)) ⬝ᵥ
      (kirkwoodHessianInv Ncorr ω_mol K_dom).mulVec (fun _ => 1)) = (Ncorr : ℝ) / ω_mol ^ 2 := by
    rw [hinv_com]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, one_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcoll : β⁻¹ * ((fun _ => 1) ⬝ᵥ (kirkwoodHessianInv Ncorr ω_mol K_dom).mulVec (fun _ => 1)) =
      (Ncorr : ℝ) / (β * ω_mol ^ 2) := by
    rw [hdot_inv]
    field_simp [hβne, hω2ne]
  have hsingle : ∀ i : Fin Ncorr,
      β⁻¹ * kirkwoodHessianInv Ncorr ω_mol K_dom i i =
        (β * (Ncorr : ℝ))⁻¹ *
          ((ω_mol ^ 2)⁻¹ + ((Ncorr : ℝ) - 1) * (ω_mol ^ 2 + K_dom)⁻¹) ∧
      ((fun _ => 1) ⬝ᵥ (kirkwoodHessianInv Ncorr ω_mol K_dom).mulVec (fun _ => 1)) /
        ((Ncorr : ℝ) * kirkwoodHessianInv Ncorr ω_mol K_dom i i) =
        kirkwoodGFactor Ncorr ω_mol K_dom := by
    intro i
    have hdiag : kirkwoodHessianInv Ncorr ω_mol K_dom i i =
        (ω_mol ^ 2 + K_dom)⁻¹ + ((ω_mol ^ 2)⁻¹ - (ω_mol ^ 2 + K_dom)⁻¹) / (Ncorr : ℝ) := by
      simp [kirkwoodHessianInv]
    refine ⟨?_, ?_⟩
    · rw [hdiag]
      field_simp [hβne, hNne, hω2ne, hωKne]
      ring
    · rw [hdot_inv, hdiag, kirkwoodGFactor]
      have hden_ne : (Ncorr : ℝ) * ω_mol ^ 2 + K_dom ≠ 0 := by positivity
      field_simp [hNne, hω2ne, hωKne, hden_ne]
      ring
  have hg0 : kirkwoodGFactor Ncorr ω_mol 0 = 1 := by
    unfold kirkwoodGFactor
    field_simp [hNne, hω2ne]
    ring
  have hgmono : 2 ≤ Ncorr → ∀ K1 K2 : ℝ, 0 ≤ K1 → K1 < K2 →
      kirkwoodGFactor Ncorr ω_mol K1 < kirkwoodGFactor Ncorr ω_mol K2 := by
    intro hN2 K1 K2 hK1 hK12
    unfold kirkwoodGFactor
    have hN2r : (2 : ℝ) ≤ (Ncorr : ℝ) := by exact_mod_cast hN2
    have hd1 : 0 < (Ncorr : ℝ) * ω_mol ^ 2 + K1 := by positivity
    have hd2 : 0 < (Ncorr : ℝ) * ω_mol ^ 2 + K2 := by linarith
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff : 0 < (Ncorr : ℝ) * ((Ncorr : ℝ) - 1) * ω_mol ^ 2 * (K2 - K1) :=
      mul_pos (mul_pos (mul_pos hNpos (by linarith)) hω2pos) (by linarith)
    linarith
  have hsusc : ∀ (z γ : ℂ) (y : Fin Ncorr → ℂ),
      z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2 ≠ 0 →
      (((z ^ 2 + z * γ) • (1 : Matrix (Fin Ncorr) (Fin Ncorr) ℂ) +
        (kirkwoodHessian Ncorr ω_mol K_dom).map Complex.ofReal).mulVec y = fun _ => 1) →
      ((Ncorr : ℂ)⁻¹ * ∑ i : Fin Ncorr, y i) = (z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2)⁻¹ := by
    intro z γ y hden hy
    have hsum_eq : ∑ i : Fin Ncorr,
        (((z ^ 2 + z * γ) • (1 : Matrix (Fin Ncorr) (Fin Ncorr) ℂ) +
          (kirkwoodHessian Ncorr ω_mol K_dom).map Complex.ofReal).mulVec y i) =
        (Ncorr : ℂ) := by
      simp [hy]
    have hcol : ∀ j : Fin Ncorr,
        ∑ i : Fin Ncorr, ((kirkwoodHessian Ncorr ω_mol K_dom i j : ℝ) : ℂ) = (ω_mol : ℂ) ^ 2 := by
      intro j
      have hreal : ∑ i : Fin Ncorr, kirkwoodHessian Ncorr ω_mol K_dom i j = ω_mol ^ 2 := by
        have hrow := congr_fun hcom j
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one] at hrow
        convert hrow using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [kirkwoodHessian, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [← Complex.ofReal_sum, hreal]
      push_cast
      rfl
    have hlhs : ∑ i : Fin Ncorr,
        (((z ^ 2 + z * γ) • (1 : Matrix (Fin Ncorr) (Fin Ncorr) ℂ) +
          (kirkwoodHessian Ncorr ω_mol K_dom).map Complex.ofReal).mulVec y i) =
        (z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2) * (∑ j : Fin Ncorr, y j) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hHy : ∑ i : Fin Ncorr,
          ((kirkwoodHessian Ncorr ω_mol K_dom).map Complex.ofReal).mulVec y i =
          (ω_mol : ℂ) ^ 2 * ∑ j : Fin Ncorr, y j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [Finset.sum_comm]
        calc
          ∑ j : Fin Ncorr, ∑ i : Fin Ncorr,
              ((kirkwoodHessian Ncorr ω_mol K_dom i j : ℝ) : ℂ) * y j
              = ∑ j : Fin Ncorr,
                  (∑ i : Fin Ncorr, ((kirkwoodHessian Ncorr ω_mol K_dom i j : ℝ) : ℂ)) * y j := by
                refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
          _ = ∑ j : Fin Ncorr, (ω_mol : ℂ) ^ 2 * y j := by
                refine Finset.sum_congr rfl fun j _ => by rw [hcol j]
          _ = (ω_mol : ℂ) ^ 2 * ∑ j : Fin Ncorr, y j := by rw [← Finset.mul_sum]
      rw [hHy]; ring
    have hprod : (z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2) * ∑ j : Fin Ncorr, y j = (Ncorr : ℂ) := by
      rw [← hlhs, hsum_eq]
    have hNneC : (Ncorr : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    calc
      (Ncorr : ℂ)⁻¹ * ∑ i : Fin Ncorr, y i
          = (Ncorr : ℂ)⁻¹ * ((z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2)⁻¹ * (Ncorr : ℂ)) := by
              congr 1
              rw [← hprod, inv_mul_cancel_left₀ hden]
      _ = (z ^ 2 + z * γ + (ω_mol : ℂ) ^ 2)⁻¹ := by
              field_simp [hNneC, hden]
  have hsoft : ∀ a J1 J2 : ℝ, 0 < J1 → J1 < J2 → J2 < a →
      let H_soft : ℝ → Matrix (Fin Ncorr) (Fin Ncorr) ℝ := fun J =>
        Matrix.of fun i j => (if i = j then a else 0) - J / (Ncorr : ℝ)
      (H_soft J1).mulVec (fun _ => 1) = (a - J1) • (fun _ => 1) ∧
      (β * (Ncorr : ℝ))⁻¹ * ((a - J1)⁻¹ + ((Ncorr : ℝ) - 1) * a⁻¹) <
        (β * (Ncorr : ℝ))⁻¹ * ((a - J2)⁻¹ + ((Ncorr : ℝ) - 1) * a⁻¹) := by
    intro a J1 J2 hJ1 hJ12 hJ2a
    dsimp only
    refine ⟨?_, ?_⟩
    · funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp [hNne]
    · have h1 : 0 < a - J2 := by linarith
      have h2 : a - J2 < a - J1 := by linarith
      have hinv : (a - J1)⁻¹ < (a - J2)⁻¹ := inv_strictAnti₀ h1 h2
      have hpos : 0 < (β * (Ncorr : ℝ))⁻¹ := inv_pos.mpr (mul_pos hβ hNpos)
      exact mul_lt_mul_of_pos_left (by linarith) hpos
  exact ⟨hquad, hcom, hrel, hposdef, hmul, hcoll, hsingle, hg0, hgmono, hsusc, hsoft⟩

end OpticalCavityChemistryParadox.Proofs
