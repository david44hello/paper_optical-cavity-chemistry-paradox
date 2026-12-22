-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Core
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace OpticalCavityChemistryParadox.Proofs

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ## Helpers for Theorem 3.1(a): Classical Invariance -/

/-- Helper: rewriting `modeBoltzmann` to the decoupled free cavity + free bath integral. -/
private lemma modeBoltzmann_eq_decoupled (β ω lam M_k : ℝ) (b : CavityBathMode) :
    modeBoltzmann β ω lam M_k b =
      ∫ qc : ℝ, ∫ pc : ℝ, ∫ y : Fin b.B → ℝ, ∫ py : Fin b.B → ℝ,
        Real.exp (-β * (freeCavityModeHamiltonian ω qc pc + freeBathHamiltonian b y py)) := by
  unfold modeBoltzmann
  have hinner : ∀ qc pc : ℝ,
      (∫ y : Fin b.B → ℝ, ∫ py : Fin b.B → ℝ,
        Real.exp (-β * (cavityModeHamiltonian ω lam M_k qc pc + bathHamiltonian b qc y py))) =
      (∫ y : Fin b.B → ℝ, ∫ py : Fin b.B → ℝ,
        Real.exp (-β * (cavityModeHamiltonian ω lam M_k qc pc + freeBathHamiltonian b y py))) := by
    intro qc pc
    let shift_y : Fin b.B → ℝ := fun α => b.c α / (b.m α * b.ω α ^ 2) * qc
    have htr := integral_add_right_eq_self (μ := (volume : Measure (Fin b.B → ℝ)))
      (fun y : Fin b.B → ℝ => ∫ py : Fin b.B → ℝ,
        Real.exp (-β * (cavityModeHamiltonian ω lam M_k qc pc + freeBathHamiltonian b y py)))
      (-shift_y)
    rw [← htr]
    congr 1
    ext y
    congr 1
    ext py
    congr 1
    congr 1
    congr 1
    unfold bathHamiltonian freeBathHamiltonian
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp [shift_y]
    ring
  simp_rw [hinner]
  have htr_qc := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun qc : ℝ => ∫ pc : ℝ, ∫ y : Fin b.B → ℝ, ∫ py : Fin b.B → ℝ,
      Real.exp (-β * (freeCavityModeHamiltonian ω qc pc + freeBathHamiltonian b y py)))
    ((lam / ω) * M_k)
  exact htr_qc

/-- Exact classical bath + cavity translation invariance: `modeBoltzmann` is independent of
`(lam, M_k)` and equals `freeModeBoltzmann`. -/
private lemma modeBoltzmann_eq_free (β ω lam M_k : ℝ) (b : CavityBathMode) :
    modeBoltzmann β ω lam M_k b = freeModeBoltzmann β ω b := by
  unfold freeModeBoltzmann
  rw [modeBoltzmann_eq_decoupled β ω lam M_k b, modeBoltzmann_eq_decoupled β ω 0 0 b]

/-- Strictly positive uncoupled single-mode classical cavity + bath partition factor. -/
private lemma freeModeBoltzmann_pos {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω)
    {b : CavityBathMode} (hb : b.IsPhysical) :
    0 < freeModeBoltzmann β ω b := by
  unfold freeModeBoltzmann
  rw [modeBoltzmann_eq_decoupled]
  have hsplit : ∀ qc pc y py,
      Real.exp (-β * (freeCavityModeHamiltonian ω qc pc + freeBathHamiltonian b y py)) =
        Real.exp (-(β * ω ^ 2 / 2) * qc ^ 2) *
        (Real.exp (-(β / 2) * pc ^ 2) *
        ((∏ α : Fin b.B, Real.exp (-(β * b.m α * b.ω α ^ 2 / 2) * (y α) ^ 2)) *
         (∏ α : Fin b.B, Real.exp (-(β / (2 * b.m α)) * (py α) ^ 2)))) := by
    intro qc pc y py
    unfold freeCavityModeHamiltonian freeBathHamiltonian bathHamiltonian
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    have hsum :
        (∑ α : Fin b.B,
          (-β * (py α ^ 2 / (2 * b.m α) +
            (1 / 2 : ℝ) * b.m α * b.ω α ^ 2 * (y α - b.c α / (b.m α * b.ω α ^ 2) * 0) ^ 2))) =
        ∑ α : Fin b.B,
          (-(β * b.m α * b.ω α ^ 2 / 2) * (y α) ^ 2 + -(β / (2 * b.m α)) * (py α) ^ 2) := by
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hsum]
    ring
  simp_rw [hsplit, integral_const_mul, integral_mul_const]
  have h1 : 0 < ∫ qc : ℝ, Real.exp (-(β * ω ^ 2 / 2) * qc ^ 2) := by
    rw [integral_gaussian]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))
  have h2 : 0 < ∫ pc : ℝ, Real.exp (-(β / 2) * pc ^ 2) := by
    rw [integral_gaussian]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))
  have h3 : 0 < ∫ y : Fin b.B → ℝ,
      ∏ α : Fin b.B, Real.exp (-(β * b.m α * b.ω α ^ 2 / 2) * (y α) ^ 2) := by
    rw [integral_fintype_prod_volume_eq_prod (fun α (q : ℝ) => Real.exp (-(β * b.m α * b.ω α ^ 2 / 2) * q ^ 2))]
    refine Finset.prod_pos fun α _ => ?_
    rw [integral_gaussian]
    have hm := hb.1 α
    have hωα := hb.2 α
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))
  have h4 : 0 < ∫ py : Fin b.B → ℝ,
      ∏ α : Fin b.B, Real.exp (-(β / (2 * b.m α)) * (py α) ^ 2) := by
    rw [integral_fintype_prod_volume_eq_prod (fun α (q : ℝ) => Real.exp (-(β / (2 * b.m α)) * q ^ 2))]
    refine Finset.prod_pos fun α _ => ?_
    rw [integral_gaussian]
    have hm := hb.1 α
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))
  positivity

/-- Theorem 3.1(a): Exact classical equilibrium invariance under the untruncated multimode
Pauli--Fierz Hamiltonian with counterterm-complete Caldeira--Leggett cavity baths (Eq. (4)). -/
theorem thm_3_1a_classical_invariance
    {α : Type*} [MeasurableSpace α] (μ_mat : Measure α)
    (β : ℝ) (hβ : 0 < β) (H_mat : α → ℝ)
    {M : ℕ} (ω lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (M_dip : Fin M → α → ℝ) (bath : Fin M → CavityBathMode)
    (hbath : ∀ k, (bath k).IsPhysical) :
    0 < zCavFree β ω bath ∧
    (∀ x : α, pfMarginalWeight β H_mat ω lam M_dip bath x =
      Real.exp (-β * H_mat x) * zCavFree β ω bath) ∧
    (∀ A : Set α, ∫ x in A, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat =
      (∫ x in A, Real.exp (-β * H_mat x) ∂μ_mat) * zCavFree β ω bath) ∧
    (0 < ∫ x, Real.exp (-β * H_mat x) ∂μ_mat →
      (∀ A : Set α,
        (∫ x in A, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat) /
          (∫ x, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat) =
        (∫ x in A, Real.exp (-β * H_mat x) ∂μ_mat) /
          (∫ x, Real.exp (-β * H_mat x) ∂μ_mat)) ∧
      (-(1 / β) * Real.log
        ((∫ x, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat) /
          ((∫ x, Real.exp (-β * H_mat x) ∂μ_mat) * zCavFree β ω bath)) = 0)) ∧
    (∀ Q_ts Q_R : Set α,
      0 < ∫ x in Q_ts, Real.exp (-β * H_mat x) ∂μ_mat →
      0 < ∫ x in Q_R, Real.exp (-β * H_mat x) ∂μ_mat →
      (-(1 / β) * Real.log
        ((∫ x in Q_ts, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat) /
          (∫ x in Q_R, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat))) -
      (-(1 / β) * Real.log
        ((∫ x in Q_ts, Real.exp (-β * H_mat x) ∂μ_mat) /
          (∫ x in Q_R, Real.exp (-β * H_mat x) ∂μ_mat))) = 0) := by
  have hz_pos : 0 < zCavFree β ω bath := by
    unfold zCavFree
    exact Finset.prod_pos fun k _ => freeModeBoltzmann_pos hβ (hω k) (hbath k)
  have hweight : ∀ x : α, pfMarginalWeight β H_mat ω lam M_dip bath x =
      Real.exp (-β * H_mat x) * zCavFree β ω bath := by
    intro x
    unfold pfMarginalWeight zCavFree
    congr 1
    exact Finset.prod_congr rfl fun k _ => modeBoltzmann_eq_free β (ω k) (lam k) (M_dip k x) (bath k)
  have hset : ∀ A : Set α, ∫ x in A, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat =
      (∫ x in A, Real.exp (-β * H_mat x) ∂μ_mat) * zCavFree β ω bath := by
    intro A
    simp_rw [hweight]
    exact integral_mul_const _ _
  have htot : ∫ x, pfMarginalWeight β H_mat ω lam M_dip bath x ∂μ_mat =
      (∫ x, Real.exp (-β * H_mat x) ∂μ_mat) * zCavFree β ω bath := by
    simp_rw [hweight]
    exact integral_mul_const _ _
  refine ⟨hz_pos, hweight, hset, ?_, ?_⟩
  · intro hZ_pos
    constructor
    · intro A
      rw [hset A, htot, mul_div_mul_right _ _ hz_pos.ne']
    · rw [htot, div_self (mul_pos hZ_pos hz_pos).ne', Real.log_one, mul_zero]
  · intro Q_ts Q_R hts hR
    rw [hset Q_ts, hset Q_R, mul_div_mul_right _ _ hz_pos.ne', sub_self]

/-! ## Theorem 3.1(b): Nuclear Matsubara Action, Free-Energy Bound, Condensation No-Go -/

/-- Helper: Discrete Parseval identity for `dftCoeff`. -/
private lemma dftCoeff_parseval (P : ℕ) (f : Fin (P + 1) → ℝ) :
    (∑ n : Fin (P + 1), ‖dftCoeff f n‖ ^ 2) =
      ((P + 1 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (P + 1), (f s) ^ 2 := by
  have hP_pos : (0 : ℝ) < (P + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos P)
  have hP_neC : ((P + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero P)
  let N : ℕ := P + 1
  -- Show the complex identity and take real parts
  have hC :
      (∑ n : Fin N, ((‖dftCoeff f n‖ ^ 2 : ℝ) : ℂ)) =
        (((N : ℝ)⁻¹ * ∑ s : Fin N, (f s) ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ n : Fin N,
        ((‖dftCoeff f n‖ ^ 2 : ℝ) : ℂ) =
          ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
            ∑ s : Fin N, ∑ t : Fin N,
              (f s : ℂ) * (f t : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ)) ^ n.1 := by
      intro n
      have hsq : ((‖dftCoeff f n‖ ^ 2 : ℝ) : ℂ) = dftCoeff f n * star (dftCoeff f n) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      unfold dftCoeff
      rw [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
      change (((N : ℂ)⁻¹ * ∑ s : Fin N,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) * (f s : ℂ)) *
          ((N : ℂ)⁻¹ * ∑ t : Fin N,
            (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (t.1 : ℂ) / (N : ℂ)) *
              (f t : ℂ)))) = _
      have h1 :
          (((N : ℂ)⁻¹ * ∑ s : Fin N,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) * (f s : ℂ)) *
          ((N : ℂ)⁻¹ * ∑ t : Fin N,
            (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (t.1 : ℂ) / (N : ℂ)) *
              (f t : ℂ)))) =
          ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
            ((∑ s : Fin N,
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) * (f s : ℂ)) *
             (∑ t : Fin N,
              (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (t.1 : ℂ) / (N : ℂ)) *
                (f t : ℂ)))) := by ring
      rw [h1, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj :
          (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (t.1 : ℂ) / (N : ℂ)) =
            -(2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (t.1 : ℂ) / (N : ℂ)) := by
        simp [Complex.conj_I, map_ofNat]
        ring
      rw [hconj]
      have hexp_mul :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (t.1 : ℂ) / (N : ℂ))) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ)) ^ n.1 := by
        rw [← Complex.exp_add, ← Complex.exp_nat_mul]
        congr 1
        ring
      calc
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) * (f s : ℂ) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (t.1 : ℂ) / (N : ℂ))) * (f t : ℂ))
            = (f s : ℂ) * (f t : ℂ) *
                (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (s.1 : ℂ) / (N : ℂ)) *
                  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (t.1 : ℂ) / (N : ℂ)))) := by ring
        _ = (f s : ℂ) * (f t : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ)) ^ n.1 := by
              rw [hexp_mul]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap :
        (∑ s : Fin N, ∑ n : Fin N, ∑ t : Fin N,
          (f s : ℂ) * (f t : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ)) ^ n.1) =
        ∑ s : Fin N, ∑ t : Fin N,
          (f s : ℂ) * (f t : ℂ) *
            ∑ n : Fin N,
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ)) ^ n.1 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]
    rw [hswap]
    have horth : ∀ s t : Fin N,
        (∑ n : Fin N,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ)) ^ n.1) =
          if s = t then (N : ℂ) else 0 := by
      intro s t
      set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ))
      by_cases hst : s = t
      · subst hst
        simp [ζ]
      · simp only [hst, ↓reduceIte]
        have hζ_ne1 : ζ ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨k, hk⟩
          have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hdiv : ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ) = (k : ℂ) := by
            have hk' : (2 * (Real.pi : ℂ) * Complex.I) * (((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ)) =
                (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
              calc
                (2 * (Real.pi : ℂ) * Complex.I) * (((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ))
                    = 2 * (Real.pi : ℂ) * Complex.I * ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ) := by ring
                _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
                _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
            exact mul_left_cancel₀ h2piI hk'
          have hint : ((s.1 : ℤ) - (t.1 : ℤ)) = k * (N : ℤ) := by
            have hCeq : ((s.1 : ℂ) - (t.1 : ℂ)) = (k : ℂ) * (N : ℂ) := by
              rwa [div_eq_iff hP_neC] at hdiv
            have hZ : (((s.1 : ℤ) - (t.1 : ℤ) : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
              push_cast; exact hCeq
            exact Int.cast_injective hZ
          have hlt1 : -(N : ℤ) < (s.1 : ℤ) - (t.1 : ℤ) := by omega
          have hlt2 : (s.1 : ℤ) - (t.1 : ℤ) < (N : ℤ) := by omega
          have hk0 : k = 0 := by
            by_contra hk_ne
            have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
            have hNpos : (0 : ℤ) < (N : ℤ) := by omega
            have habs : |(s.1 : ℤ) - (t.1 : ℤ)| = |k| * (N : ℤ) := by
              rw [hint, abs_mul, abs_of_pos hNpos]
            have hge : (N : ℤ) ≤ |(s.1 : ℤ) - (t.1 : ℤ)| := by
              nlinarith
            have hlt_abs : |(s.1 : ℤ) - (t.1 : ℤ)| < (N : ℤ) := abs_lt.mpr ⟨hlt1, hlt2⟩
            omega
          subst hk0
          have hs_eq : s.1 = t.1 := by omega
          exact hst (Fin.ext hs_eq)
        have hζN : ζ ^ N = 1 := by
          dsimp [ζ]
          rw [← Complex.exp_nat_mul]
          have hexp : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((s.1 : ℂ) - (t.1 : ℂ)) / (N : ℂ)) =
              (((s.1 : ℤ) - (t.1 : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            push_cast
            rw [← mul_div_assoc, mul_comm (N : ℂ), mul_div_assoc, div_self hP_neC, mul_one]
            ring
          rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
        rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i), geom_sum_eq hζ_ne1, hζN, sub_self, zero_div]
    simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul]
    push_cast
    have hsq_cast : (∑ s : Fin N, (f s : ℂ) * (f s : ℂ)) = ∑ s : Fin N, (f s : ℂ) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsq_cast]
    field_simp [hP_neC]
  have hre := congr_arg Complex.re hC
  have hL : (∑ n : Fin N, ((‖dftCoeff f n‖ ^ 2 : ℝ) : ℂ)).re = ∑ n : Fin N, ‖dftCoeff f n‖ ^ 2 := by
    rw [Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [hL, Complex.ofReal_re] at hre
  simpa [N] using hre

/-- Theorem 3.1(b) (Part 1): Nuclear Matsubara effective action weights `w_k(0) = 0`,
`0 < w_k(ν) < 1` for `ν ≠ 0`, exact quadratic completion and Gaussian cavity integration (Eqs.
(5)--(6)), zero mean `⟨q_{c,k} + (λ_k/ω_k) M_k⟩ = 0` of the shifted field at a fixed dipole value,
and finite-`P` Parseval sufficiency bound. -/
theorem thm_3_1b_matsubara_action :
    (∀ ω γ : ℝ, 0 < ω → 0 ≤ γ →
      matsubaraWeight ω γ 0 = 0 ∧
      ∀ ν : ℝ, ν ≠ 0 → 0 < matsubaraWeight ω γ ν ∧ matsubaraWeight ω γ ν < 1) ∧
    (∀ β hbar ω γ lam ν : ℝ, 0 < ω → 0 ≤ γ → ∀ q M : ℂ,
      let A : ℝ := ν ^ 2 + |ν| * γ + ω ^ 2
      0 < A ∧
      cavityMatsubaraAction β hbar ω γ lam ν q M =
        (β * hbar / 2) *
          (A * ‖q + ((ω * lam / A : ℝ) : ℂ) * M‖ ^ 2 +
            lam ^ 2 * matsubaraWeight ω γ ν * ‖M‖ ^ 2)) ∧
    (∀ β hbar ω γ lam ν : ℝ, 0 < β → 0 < hbar → 0 < ω → 0 ≤ γ → ∀ M : ℂ,
      (∫ qr : ℝ, ∫ qi : ℝ,
        Real.exp (-(cavityMatsubaraAction β hbar ω γ lam ν ((qr : ℂ) + (qi : ℂ) * Complex.I) M) / hbar)) =
      (∫ qr : ℝ, ∫ qi : ℝ,
        Real.exp (-(cavityMatsubaraAction β hbar ω γ 0 ν ((qr : ℂ) + (qi : ℂ) * Complex.I) 0) / hbar)) *
        Real.exp (-(β / 2) * lam ^ 2 * matsubaraWeight ω γ ν * ‖M‖ ^ 2)) ∧
    (∀ β ω lam M0 : ℝ, 0 < β → 0 < ω →
      (∫ q : ℝ, (q + (lam / ω) * M0) *
        Real.exp (-(β * ω ^ 2 / 2) * (q + (lam / ω) * M0) ^ 2)) = 0) ∧
    (∀ (P : ℕ) (f : Fin (P + 1) → ℝ) (ω : ℝ) (γ ν : Fin (P + 1) → ℝ),
      0 < ω → (∀ n, 0 ≤ γ n) →
      (∑ n : Fin (P + 1),
        if n = 0 then (0 : ℝ) else matsubaraWeight ω (γ n) (ν n) * ‖dftCoeff f n‖ ^ 2) ≤
      ((P + 1 : ℕ) : ℝ)⁻¹ * (∑ s : Fin (P + 1), (f s) ^ 2) - ‖dftCoeff f 0‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: matsubaraWeight bounds
    intro ω γ hω hγ
    constructor
    · unfold matsubaraWeight; simp
    · intro ν hν
      unfold matsubaraWeight
      have hnum : 0 < ν ^ 2 + |ν| * γ := by
        have h1 : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
        have h2 : 0 ≤ |ν| * γ := mul_nonneg (abs_nonneg ν) hγ
        linarith
      have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
      have hden : 0 < ω ^ 2 + ν ^ 2 + |ν| * γ := by linarith
      constructor
      · exact div_pos hnum hden
      · exact (div_lt_one hden).mpr (by linarith)
  · -- Part 2: Quadratic completion
    intro β hbar ω γ lam ν hω hγ q M
    dsimp only
    set A : ℝ := ν ^ 2 + |ν| * γ + ω ^ 2
    have hA_pos : 0 < A := by
      have : 0 < ω ^ 2 := sq_pos_of_pos hω
      have : 0 ≤ ν ^ 2 := sq_nonneg ν
      have : 0 ≤ |ν| * γ := mul_nonneg (abs_nonneg ν) hγ
      linarith
    refine ⟨hA_pos, ?_⟩
    unfold cavityMatsubaraAction matsubaraWeight
    congr 1
    set c : ℝ := ω * lam / A
    have hnorm : ‖q + (c : ℂ) * M‖ ^ 2 =
        ‖q‖ ^ 2 + 2 * c * (star q * M).re + c ^ 2 * ‖M‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal]
      have hcross : (q * (starRingEnd ℂ) ((c : ℂ) * M)).re = c * (star q * M).re := by
        rw [map_mul, Complex.conj_ofReal]
        have h1 : q * ((c : ℂ) * (starRingEnd ℂ) M) = (c : ℂ) * (q * (starRingEnd ℂ) M) := by ring
        rw [h1, Complex.re_ofReal_mul]
        congr 1
        have hconj : (starRingEnd ℂ) (q * (starRingEnd ℂ) M) = star q * M := by
          simp
        rw [← Complex.conj_re (q * (starRingEnd ℂ) M), hconj]
      rw [hcross]
      ring
    rw [hnorm]
    have hA_eq : ω ^ 2 + ν ^ 2 + |ν| * γ = A := by dsimp [A]; ring
    rw [hA_eq]
    dsimp [c]
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hnum_eq : ν ^ 2 + |ν| * γ = A - ω ^ 2 := by dsimp [A]; ring
    rw [hnum_eq]
    field_simp [hA_ne]
    ring
  · -- Part 3: Complex Gaussian integration
    intro β hbar ω γ lam ν hβ hhbar hω hγ M
    set A : ℝ := ν ^ 2 + |ν| * γ + ω ^ 2
    have hA_pos : 0 < A := by
      have : 0 < ω ^ 2 := sq_pos_of_pos hω
      have : 0 ≤ ν ^ 2 := sq_nonneg ν
      have : 0 ≤ |ν| * γ := mul_nonneg (abs_nonneg ν) hγ
      linarith
    set c : ℝ := ω * lam / A
    have hquad : ∀ q : ℂ,
        cavityMatsubaraAction β hbar ω γ lam ν q M =
          (β * hbar / 2) *
            (A * ‖q + (c : ℂ) * M‖ ^ 2 + lam ^ 2 * matsubaraWeight ω γ ν * ‖M‖ ^ 2) := by
      intro q
      unfold cavityMatsubaraAction matsubaraWeight
      congr 1
      have hnorm : ‖q + (c : ℂ) * M‖ ^ 2 =
          ‖q‖ ^ 2 + 2 * c * (star q * M).re + c ^ 2 * ‖M‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal]
        have hcross : (q * (starRingEnd ℂ) ((c : ℂ) * M)).re = c * (star q * M).re := by
          rw [map_mul, Complex.conj_ofReal]
          have h1 : q * ((c : ℂ) * (starRingEnd ℂ) M) = (c : ℂ) * (q * (starRingEnd ℂ) M) := by ring
          rw [h1, Complex.re_ofReal_mul]
          congr 1
          have hconj : (starRingEnd ℂ) (q * (starRingEnd ℂ) M) = star q * M := by
            simp
          rw [← Complex.conj_re (q * (starRingEnd ℂ) M), hconj]
        rw [hcross]
        ring
      rw [hnorm]
      have hA_eq : ω ^ 2 + ν ^ 2 + |ν| * γ = A := by dsimp [A]; ring
      rw [hA_eq]
      dsimp [c]
      have hA_ne : A ≠ 0 := hA_pos.ne'
      have hnum_eq : ν ^ 2 + |ν| * γ = A - ω ^ 2 := by dsimp [A]; ring
      rw [hnum_eq]
      field_simp [hA_ne]
      ring
    have hquad0 : ∀ q : ℂ,
        cavityMatsubaraAction β hbar ω γ 0 ν q 0 = (β * hbar / 2) * (A * ‖q‖ ^ 2) := by
      intro q
      unfold cavityMatsubaraAction
      simp [A]
    have hsplit : ∀ qr qi : ℝ,
        Real.exp (-(cavityMatsubaraAction β hbar ω γ lam ν ((qr : ℂ) + (qi : ℂ) * Complex.I) M) / hbar) =
          Real.exp (-(β / 2) * A * ((qr + ((c : ℂ) * M).re) ^ 2 + (qi + ((c : ℂ) * M).im) ^ 2)) *
          Real.exp (-(β / 2) * lam ^ 2 * matsubaraWeight ω γ ν * ‖M‖ ^ 2) := by
      intro qr qi
      rw [hquad, ← Real.exp_add]
      congr 1
      have hnorm2 :
          ‖((qr : ℂ) + (qi : ℂ) * Complex.I) + (c : ℂ) * M‖ ^ 2 =
            (qr + ((c : ℂ) * M).re) ^ 2 + (qi + ((c : ℂ) * M).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [hnorm2]
      field_simp [hhbar.ne']
      ring
    have hsplit0 : ∀ qr qi : ℝ,
        Real.exp (-(cavityMatsubaraAction β hbar ω γ 0 ν ((qr : ℂ) + (qi : ℂ) * Complex.I) 0) / hbar) =
          Real.exp (-(β / 2) * A * (qr ^ 2 + qi ^ 2)) := by
      intro qr qi
      rw [hquad0]
      congr 1
      have hnorm2 : ‖(qr : ℂ) + (qi : ℂ) * Complex.I‖ ^ 2 = qr ^ 2 + qi ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [hnorm2]
      field_simp [hhbar.ne']
    simp_rw [hsplit, hsplit0, integral_mul_const]
    congr 1
    have hinner : ∀ qr : ℝ,
        (∫ qi : ℝ, Real.exp (-(β / 2) * A * ((qr + ((c : ℂ) * M).re) ^ 2 + (qi + ((c : ℂ) * M).im) ^ 2))) =
          ∫ qi : ℝ, Real.exp (-(β / 2) * A * ((qr + ((c : ℂ) * M).re) ^ 2 + qi ^ 2)) := by
      intro qr
      exact integral_add_right_eq_self
        (fun qi : ℝ => Real.exp (-(β / 2) * A * ((qr + ((c : ℂ) * M).re) ^ 2 + qi ^ 2)))
        ((c : ℂ) * M).im
    simp_rw [hinner]
    exact integral_add_right_eq_self
      (fun qr : ℝ => ∫ qi : ℝ, Real.exp (-(β / 2) * A * (qr ^ 2 + qi ^ 2)))
      ((c : ℂ) * M).re
  · -- Part 4: Shifted-field zero mean
    intro β ω lam M0 hβ hω
    have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun q : ℝ => q * Real.exp (-(β * ω ^ 2 / 2) * q ^ 2)) ((lam / ω) * M0)
    rw [hshift]
    have hodd :
        (∫ q : ℝ, q * Real.exp (-(β * ω ^ 2 / 2) * q ^ 2)) =
          -(∫ q : ℝ, q * Real.exp (-(β * ω ^ 2 / 2) * q ^ 2)) := by
      have hneg := Measure.integral_comp_mul_left
        (fun q : ℝ => q * Real.exp (-(β * ω ^ 2 / 2) * q ^ 2)) (-1 : ℝ)
      simp only [neg_mul, one_mul, neg_sq, inv_neg, inv_one, abs_neg, abs_one,
        one_smul, integral_neg] at hneg
      simpa [neg_mul] using hneg.symm
    linarith
  · -- Part 5: Finite-P Parseval sufficiency
    intro P f ω γ ν hω hγ
    have hw_le1 : ∀ n : Fin (P + 1), matsubaraWeight ω (γ n) (ν n) ≤ 1 := by
      intro n
      unfold matsubaraWeight
      have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
      have hnum : 0 ≤ (ν n) ^ 2 + |ν n| * γ n := by
        have := sq_nonneg (ν n)
        have := mul_nonneg (abs_nonneg (ν n)) (hγ n)
        linarith
      have hden : 0 < ω ^ 2 + (ν n) ^ 2 + |ν n| * γ n := by linarith
      exact (div_le_one hden).mpr (by linarith)
    have h1 :
        (∑ n : Fin (P + 1),
          if n = 0 then (0 : ℝ) else matsubaraWeight ω (γ n) (ν n) * ‖dftCoeff f n‖ ^ 2) ≤
        ∑ n : Fin (P + 1), if n = 0 then (0 : ℝ) else ‖dftCoeff f n‖ ^ 2 := by
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs
      · exact le_rfl
      · calc
          matsubaraWeight ω (γ n) (ν n) * ‖dftCoeff f n‖ ^ 2
              ≤ 1 * ‖dftCoeff f n‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hw_le1 n) (sq_nonneg _)
          _ = ‖dftCoeff f n‖ ^ 2 := one_mul _
    have h2 :
        (∑ n : Fin (P + 1), if n = 0 then (0 : ℝ) else ‖dftCoeff f n‖ ^ 2) =
          (∑ n : Fin (P + 1), ‖dftCoeff f n‖ ^ 2) - ‖dftCoeff f 0‖ ^ 2 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun n : Fin (P + 1) => ‖dftCoeff f n‖ ^ 2)
        (Finset.mem_univ (0 : Fin (P + 1)))
      have herase :
          (∑ n : Fin (P + 1), if n = 0 then (0 : ℝ) else ‖dftCoeff f n‖ ^ 2) =
            ∑ n ∈ Finset.univ.erase (0 : Fin (P + 1)), ‖dftCoeff f n‖ ^ 2 := by
        have hif : (∑ n : Fin (P + 1), if n = 0 then (0 : ℝ) else ‖dftCoeff f n‖ ^ 2) =
            ∑ n : Fin (P + 1), if n ≠ 0 then ‖dftCoeff f n‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun n _ => by split_ifs <;> tauto
        rw [hif, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp
      rw [herase]
      linarith
    rw [h2, dftCoeff_parseval P f] at h1
    exact h1

/-- Theorem 3.1(b) (Part 2): For `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max` and weighted bare
fluctuations of every mode at most `C_mat N`: cavity free-energy shift bound `0 ≤ ΔF_PF ≤ O(M)` (Eq.
(7)) and full-DSE centroid-condensation bound (Eq. (8)), with explicit pathwise and expectation
summability (excluding divergent-series artifacts) and minimal measurability for the conditioned
bound. Given the bare basin `c₀ m² - eps`, the gap `[F_PF(m) - F_PF]/N` is at least
`c₀ m² - C_mat (∑_k α_k)/(2N) - eps`. For `c₀ > 0` and `M > 0` it is positive if this lower bound
is. For `M = o(N)` the last part is about numbers only: for `c₀ > 0`, `m ≠ 0` and `eps_n → 0`, the
lower bound `c₀ m² - (C_mat α_max/2) M_n/n - eps_n` is positive for large `n`. -/
theorem thm_3_1b_free_energy_and_condensation_nogo
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β hbar : ℝ) (hβ : 0 < β) (hhbar : 0 < hbar)
    {M N : ℕ} (hN : 0 < N)
    (ω α lam : Fin M → ℝ) (hω : ∀ k, 0 < ω k)
    (hα_nn : ∀ k, 0 ≤ α k) (α_max : ℝ) (hα_le : ∀ k, α k ≤ α_max)
    (hlam_sq : ∀ k, (lam k) ^ 2 = α k / (N : ℝ))
    (γ : Fin M → ι → ℝ) (hγ : ∀ k n, 0 ≤ γ k n) (ν : ι → ℝ)
    (M_dip : Fin M → ι → Ω → ℂ)
    (hint_term : ∀ k n, Integrable (fun x => ‖M_dip k n x‖ ^ 2) μ)
    (_hsum_x : ∀ k x, Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n x‖ ^ 2))
    (hsum_int : ∀ k,
      Summable (fun n : ι => matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ))
    (hint_ΔS : Integrable (matsubaraEffectiveAction β hbar ω lam γ ν M_dip) μ)
    (C_mat : ℝ) (hC_nn : 0 ≤ C_mat)
    (hfluct : ∀ k : Fin M,
      (∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ) ≤
        C_mat * (N : ℝ)) :
    let ΔS := matsubaraEffectiveAction β hbar ω lam γ ν M_dip
    let ΔF := freeEnergyShift β hbar μ ΔS
    0 ≤ ΔF ∧
    ΔF ≤ (1 / 2 : ℝ) * ∑ k : Fin M, (lam k) ^ 2 *
      ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ ∧
    ΔF ≤ (C_mat / 2) * ∑ k : Fin M, α k ∧
    ΔF ≤ (C_mat * α_max / 2) * (M : ℝ) ∧
    (∀ (μ_m : Measure Ω) [IsProbabilityMeasure μ_m],
      AEMeasurable ΔS μ_m → 0 ≤ freeEnergyShift β hbar μ_m ΔS) ∧
    (∀ (μ_m : Measure Ω) [IsProbabilityMeasure μ_m],
      AEMeasurable ΔS μ_m →
      ∀ (F_mat_m F_mat c0 eps m : ℝ),
        c0 * m ^ 2 - eps ≤ (F_mat_m - F_mat) / (N : ℝ) →
        c0 * m ^ 2 - (C_mat * (∑ k : Fin M, α k)) / (2 * (N : ℝ)) - eps ≤
          ((F_mat_m + freeEnergyShift β hbar μ_m ΔS) - (F_mat + ΔF)) / (N : ℝ)) ∧
    (∀ (μ_m : Measure Ω) [IsProbabilityMeasure μ_m],
      AEMeasurable ΔS μ_m →
      ∀ (F_mat_m F_mat c0 eps m : ℝ),
        0 < c0 → 0 < M →
        c0 * m ^ 2 - eps ≤ (F_mat_m - F_mat) / (N : ℝ) →
        (C_mat * ((∑ k : Fin M, α k) / (M : ℝ)) * ((M : ℝ) / (N : ℝ)) / 2 + eps < c0 * m ^ 2 →
          0 < ((F_mat_m + freeEnergyShift β hbar μ_m ΔS) - (F_mat + ΔF)) / (N : ℝ)) ∧
        (eps ≤ 0 →
          Real.sqrt (C_mat * ((∑ k : Fin M, α k) / (M : ℝ)) * ((M : ℝ) / (N : ℝ)) / (2 * c0)) < |m| →
          0 < ((F_mat_m + freeEnergyShift β hbar μ_m ΔS) - (F_mat + ΔF)) / (N : ℝ))) ∧
    (∀ (M_seq : ℕ → ℕ) (eps_seq : ℕ → ℝ) (c0 m : ℝ),
      0 < c0 → m ≠ 0 →
      Tendsto (fun n : ℕ => (M_seq n : ℝ) / (n : ℝ)) atTop (nhds 0) →
      Tendsto eps_seq atTop (nhds 0) →
      ∀ᶠ n : ℕ in atTop,
        0 < c0 * m ^ 2 - (C_mat * α_max / 2) * ((M_seq n : ℝ) / (n : ℝ)) - eps_seq n) := by
  dsimp only
  set ΔS : Ω → ℝ := matsubaraEffectiveAction β hbar ω lam γ ν M_dip
  set ΔF : ℝ := freeEnergyShift β hbar μ ΔS
  have hw_nn : ∀ k n, 0 ≤ matsubaraWeight (ω k) (γ k n) (ν n) := by
    intro k n
    unfold matsubaraWeight
    have hω2 : 0 < (ω k) ^ 2 := sq_pos_of_pos (hω k)
    have hnum : 0 ≤ (ν n) ^ 2 + |ν n| * γ k n := by
      have := sq_nonneg (ν n)
      have := mul_nonneg (abs_nonneg (ν n)) (hγ k n)
      linarith
    exact div_nonneg hnum (by linarith)
  have hΔS_nn : ∀ x : Ω, 0 ≤ ΔS x := by
    intro x
    unfold ΔS matsubaraEffectiveAction
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (sq_nonneg _) (tsum_nonneg fun n => mul_nonneg (hw_nn k n) (sq_nonneg _))
  -- General non-negativity of freeEnergyShift requiring only AEMeasurable ΔS μ'
  have hF_nn : ∀ (μ' : Measure Ω) [IsProbabilityMeasure μ'],
      AEMeasurable ΔS μ' → 0 ≤ freeEnergyShift β hbar μ' ΔS := by
    intro μ' _ hmeas'
    have hint_exp : Integrable (fun x => Real.exp (-(ΔS x) / hbar)) μ' := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Real.continuous_exp.comp (continuous_neg.div_const hbar)).comp_aestronglyMeasurable
          hmeas'.aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hΔS_nn x)) hhbar.le)
    have hle1 : (∫ x, Real.exp (-(ΔS x) / hbar) ∂μ') ≤ 1 := by
      have h := integral_mono hint_exp (integrable_const (1 : ℝ)) fun x =>
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hΔS_nn x)) hhbar.le)
      simpa using h
    have hpos : 0 < ∫ x, Real.exp (-(ΔS x) / hbar) ∂μ' :=
      MeasureTheory.integral_exp_pos hint_exp
    unfold freeEnergyShift
    have hlog : Real.log (∫ x, Real.exp (-(ΔS x) / hbar) ∂μ') ≤ 0 := by
      have := Real.log_le_log hpos hle1
      rwa [Real.log_one] at this
    have hinv_pos : 0 ≤ 1 / β := by positivity
    nlinarith
  -- Tonelli interchange for each mode k
  have hmode_tonelli : ∀ k : Fin M,
      Integrable (fun x => ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n x‖ ^ 2) μ ∧
      (∫ x, (∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n x‖ ^ 2) ∂μ) =
        ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ := by
    intro k
    let f : ι → Ω → ℝ := fun n x => matsubaraWeight (ω k) (γ k n) (ν n) * ‖M_dip k n x‖ ^ 2
    have hf_int : ∀ n, Integrable (f n) μ := fun n =>
      (hint_term k n).const_mul (matsubaraWeight (ω k) (γ k n) (ν n))
    have hf_nn : ∀ n x, 0 ≤ f n x := fun n x => mul_nonneg (hw_nn k n) (sq_nonneg _)
    have hf_lint : ∀ n, (∫⁻ x, ‖f n x‖ₑ ∂μ) =
        ENNReal.ofReal (matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ) := by
      intro n
      have h1 := ofReal_integral_eq_lintegral_ofReal (hf_int n) (Eventually.of_forall (hf_nn n))
      rw [← integral_const_mul, h1]
      refine lintegral_congr fun x => ?_
      dsimp [f]
      rw [Real.enorm_eq_ofReal (hf_nn n x)]
    have htsum_ne_top : (∑' n : ι, ∫⁻ x, ‖f n x‖ₑ ∂μ) ≠ ⊤ := by
      simp_rw [hf_lint]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (hw_nn k n) (integral_nonneg fun _ => sq_nonneg _)) (hsum_int k)]
      exact ENNReal.ofReal_ne_top
    have hint_k : Integrable (fun x => ∑' n : ι, f n x) μ := by
      have hmeas_n : ∀ n, AEStronglyMeasurable (f n) μ := fun n => (hf_int n).1
      have hmeas_en : ∀ n, AEMeasurable (fun x => ‖f n x‖ₑ) μ := fun n => (hmeas_n n).enorm
      have hfin_sum : (∫⁻ x, ∑' n : ι, ‖f n x‖ₑ ∂μ) < ⊤ := by
        rwa [lintegral_tsum hmeas_en, lt_top_iff_ne_top]
      have hle_en : ∀ x : Ω, ‖∑' n : ι, f n x‖ₑ ≤ ∑' n : ι, ‖f n x‖ₑ := by
        intro x
        rw [Real.enorm_eq_ofReal (tsum_nonneg (fun n => hf_nn n x))]
        by_cases hs : Summable (fun n : ι => f n x)
        · rw [ENNReal.ofReal_tsum_of_nonneg (fun n => hf_nn n x) hs]
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [Real.enorm_eq_ofReal (hf_nn n x)]
        · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
          exact zero_le
      have hmeas_tsum : AEStronglyMeasurable (fun x => ∑' n : ι, f n x) μ := by
        have h1 : AEStronglyMeasurable (fun x => (∑' n : ι, ‖f n x‖ₑ).toReal) μ :=
          (AEMeasurable.tsum hmeas_en).ennreal_toReal.aestronglyMeasurable
        refine h1.congr ?_
        filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_en) hfin_sum.ne] with x hx
        have hsumm_x : Summable (fun n : ι => f n x) := by
          have h2 : Summable (fun n : ι => (‖f n x‖₊ : ℝ)) :=
            ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne
          refine h2.congr fun n => ?_
          rw [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hf_nn n x)]
        have heq_x : (∑' n : ι, ‖f n x‖ₑ) = ENNReal.ofReal (∑' n : ι, f n x) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => hf_nn n x) hsumm_x]
          exact tsum_congr fun n => Real.enorm_eq_ofReal (hf_nn n x)
        rw [heq_x, ENNReal.toReal_ofReal (tsum_nonneg fun n => hf_nn n x)]
      exact ⟨hmeas_tsum, (lintegral_mono hle_en).trans_lt hfin_sum⟩
    have heq_k : (∫ x, ∑' n : ι, f n x ∂μ) = ∑' n : ι, ∫ x, f n x ∂μ :=
      integral_tsum (fun n => (hf_int n).1) htsum_ne_top
    refine ⟨hint_k, ?_⟩
    rw [heq_k]
    refine tsum_congr fun n => ?_
    dsimp [f]
    exact integral_const_mul _ _
  have hΔS_int :
      (∫ x, ΔS x ∂μ) =
        (β * hbar / 2) * ∑ k : Fin M, (lam k) ^ 2 *
          ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ := by
    unfold ΔS matsubaraEffectiveAction
    rw [integral_const_mul, integral_finsetSum Finset.univ
      (fun k _ => (hmode_tonelli k).1.const_mul ((lam k) ^ 2))]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (hmode_tonelli k).2]
  -- Upper bound on ΔF by Jensen
  have hΔF_le1 : ΔF ≤ (1 / 2 : ℝ) * ∑ k : Fin M, (lam k) ^ 2 *
      ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ := by
    have hint_exp : Integrable (fun x => Real.exp (-(ΔS x) / hbar)) μ := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Real.continuous_exp.comp (continuous_neg.div_const hbar)).comp_aestronglyMeasurable hint_ΔS.1
      · refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hΔS_nn x)) hhbar.le)
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _) (hint_ΔS.neg.div_const hbar) hint_exp
    have hlog := Real.log_le_log (Real.exp_pos _) hj
    simp only [Pi.neg_apply] at hlog
    rw [Real.log_exp, integral_div, integral_neg, hΔS_int] at hlog
    unfold ΔF freeEnergyShift
    have hinv_pos : 0 ≤ 1 / β := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog hinv_pos
    have hsimp : -(1 / β) * (-((β * hbar / 2) *
        ∑ k : Fin M, (lam k) ^ 2 *
          ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ) / hbar) =
        (1 / 2 : ℝ) * ∑ k : Fin M, (lam k) ^ 2 *
          ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ := by
      field_simp [hβ.ne', hhbar.ne']
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hΔF_le2 : ΔF ≤ (C_mat / 2) * ∑ k : Fin M, α k := by
    refine hΔF_le1.trans ?_
    have hsum_le :
        (∑ k : Fin M, (lam k) ^ 2 *
          ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ) ≤
        C_mat * ∑ k : Fin M, α k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hlam_sq k]
      calc
        (α k / (N : ℝ)) *
            ∑' n : ι, matsubaraWeight (ω k) (γ k n) (ν n) * ∫ x, ‖M_dip k n x‖ ^ 2 ∂μ
            ≤ (α k / (N : ℝ)) * (C_mat * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (hfluct k) (div_nonneg (hα_nn k) hN_pos.le)
        _ = C_mat * α k := by field_simp [hN_pos.ne']
    linarith
  have hΔF_le3 : ΔF ≤ (C_mat * α_max / 2) * (M : ℝ) := by
    refine hΔF_le2.trans ?_
    have hsum_α : (∑ k : Fin M, α k) ≤ (M : ℝ) * α_max := by
      calc
        (∑ k : Fin M, α k) ≤ ∑ _k : Fin M, α_max := Finset.sum_le_sum fun k _ => hα_le k
        _ = (M : ℝ) * α_max := by simp
    have hC2_nn : 0 ≤ C_mat / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hsum_α hC2_nn
    linarith
  have hdiv_F : ΔF / (N : ℝ) ≤ (C_mat * ∑ k : Fin M, α k) / (2 * (N : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hΔF_le2 hN_pos.le
    linarith [show (C_mat / 2) * (∑ k : Fin M, α k) / (N : ℝ) =
      (C_mat * ∑ k : Fin M, α k) / (2 * (N : ℝ)) by ring]
  refine ⟨hF_nn μ hint_ΔS.aemeasurable, hΔF_le1, hΔF_le2, hΔF_le3, hF_nn, ?_, ?_, ?_⟩
  · -- Condensation no-go general margin
    intro μ_m _ hmeas_m F_mat_m F_mat c0 eps m hbasin
    have hFm_nn := hF_nn μ_m hmeas_m
    have hdiff : ((F_mat_m + freeEnergyShift β hbar μ_m ΔS) - (F_mat + ΔF)) / (N : ℝ) =
        (F_mat_m - F_mat) / (N : ℝ) + freeEnergyShift β hbar μ_m ΔS / (N : ℝ) - ΔF / (N : ℝ) := by
      ring
    rw [hdiff]
    have hFm_div : 0 ≤ freeEnergyShift β hbar μ_m ΔS / (N : ℝ) := div_nonneg hFm_nn hN_pos.le
    linarith
  · -- Fixed intensive density η = M / N exclusion with basin error eps
    intro μ_m _ hmeas_m F_mat_m F_mat c0 eps m hc0 hM hbasin
    have hFm_nn := hF_nn μ_m hmeas_m
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hFm_div : 0 ≤ freeEnergyShift β hbar μ_m ΔS / (N : ℝ) := div_nonneg hFm_nn hN_pos.le
    have hdiff : ((F_mat_m + freeEnergyShift β hbar μ_m ΔS) - (F_mat + ΔF)) / (N : ℝ) =
        (F_mat_m - F_mat) / (N : ℝ) + freeEnergyShift β hbar μ_m ΔS / (N : ℝ) - ΔF / (N : ℝ) := by
      ring
    have hterm_eq : C_mat * ((∑ k : Fin M, α k) / (M : ℝ)) * ((M : ℝ) / (N : ℝ)) / 2 =
        (C_mat * ∑ k : Fin M, α k) / (2 * (N : ℝ)) := by
      field_simp [hM_pos.ne', hN_pos.ne']
    constructor
    · intro hstrict
      rw [hterm_eq] at hstrict
      rw [hdiff]
      linarith
    · intro heps hrad
      have hsum_α_nn : 0 ≤ ∑ k : Fin M, α k := Finset.sum_nonneg fun k _ => hα_nn k
      have hrad_nn : 0 ≤ C_mat * ((∑ k : Fin M, α k) / (M : ℝ)) * ((M : ℝ) / (N : ℝ)) / (2 * c0) := by
        positivity
      have hsq : C_mat * ((∑ k : Fin M, α k) / (M : ℝ)) * ((M : ℝ) / (N : ℝ)) / (2 * c0) < m ^ 2 := by
        have h1 := pow_lt_pow_left₀ hrad (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt hrad_nn, sq_abs] at h1
        exact h1
      have hsimp : C_mat * ((∑ k : Fin M, α k) / (M : ℝ)) * ((M : ℝ) / (N : ℝ)) / (2 * c0) =
          (C_mat * ∑ k : Fin M, α k) / (2 * (N : ℝ)) / c0 := by
        field_simp [hM_pos.ne', hN_pos.ne', hc0.ne']
      rw [hsimp, div_lt_iff₀ hc0] at hsq
      rw [hdiff]
      linarith
  · -- Asymptotic M = o(N) exclusion
    intro M_seq eps_seq c0 m hc0 hm hM_tend heps_tend
    have hlim : Tendsto (fun n : ℕ => c0 * m ^ 2 - (C_mat * α_max / 2) * ((M_seq n : ℝ) / (n : ℝ)) - eps_seq n)
        atTop (nhds (c0 * m ^ 2)) := by
      have h1 : Tendsto (fun n : ℕ => (C_mat * α_max / 2) * ((M_seq n : ℝ) / (n : ℝ)))
          atTop (nhds 0) := by
        simpa using hM_tend.const_mul (C_mat * α_max / 2)
      have h2 := (tendsto_const_nhds (x := c0 * m ^ 2)).sub h1
      have h3 := h2.sub heps_tend
      simpa using h3
    have hpos : 0 < c0 * m ^ 2 := mul_pos hc0 (sq_pos_of_ne_zero hm)
    exact hlim.eventually (Ioi_mem_nhds hpos)

/-! ## Theorem 3.1(c): Two-Sided Quantum Centroid Barrier-Shift Bound -/

/-- Theorem 3.1(c): Non-perturbative two-sided quantum centroid barrier-shift bound (Eqs. (9)--(11))
for cavity-only reaction--environment coupling (`V_int(x_C, x_env) = 0`) and a sub-Gaussian dressed
environment with constant `C_env`, deriving `E_{P̃_env}[B_k^{(n)}] = 0` from an explicit
measure-preserving imaginary-time shift leaving `envAction` invariant and rotating `B_k^{(n)}` by a
nontrivial phase, proving both `2 C_env ≤ 1` and `2 C_env > 1` regimes, and deducing the explicit
`O(M N_TS / N)` bound from mean-action bounds of this order. If `2 C_env > 1`, the bound also
contains the larger of the two cumulants `Λ_R(2 C_env - 1)` and `Λ_TS(2 C_env - 1)`. -/
theorem thm_3_1c_quantum_barrier_bound
    {Ω_C Ω_env ι : Type*} [MeasurableSpace Ω_C] [MeasurableSpace Ω_env] [Countable ι]
    (μ_R μ_TS : Measure Ω_C) [IsProbabilityMeasure μ_R] [IsProbabilityMeasure μ_TS]
    (μ_env : Measure Ω_env) [IsProbabilityMeasure μ_env]
    (β : ℝ) (hβ : 0 < β) {M : ℕ}
    (A : Fin M → ι → Ω_C → ℂ) (B : Fin M → ι → Ω_env → ℂ)
    (hZ_env_pos : 0 < ∫ xE, Real.exp (-(envAction B xE)) ∂μ_env)
    (hint_env_B : ∀ k n, Integrable (fun xE => (Real.exp (-(envAction B xE)) : ℂ) * B k n xE) μ_env)
    (hint_cross_tsum : ∀ xC,
      Integrable (fun xE => Real.exp (-(envAction B xE)) * crossAction A B xC xE) μ_env ∧
      ∫ xE, Real.exp (-(envAction B xE)) * crossAction A B xC xE ∂μ_env =
        ∑ k : Fin M, ∑' n : ι,
          (star (A k n xC) * ∫ xE, (Real.exp (-(envAction B xE)) : ℂ) * B k n xE ∂μ_env).re)
    (hshift_inv : ∀ k n, ∃ (T : Ω_env → Ω_env) (θ : ℝ),
      MeasurePreserving T μ_env μ_env ∧
      (∀ xE, envAction B (T xE) = envAction B xE) ∧
      Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 ∧
      ∀ xE, B k n (T xE) = Complex.exp (Complex.I * (θ : ℂ)) * B k n xE)
    (hint_exp_cross : ∀ xC,
      Integrable (fun xE => Real.exp (-(envAction B xE)) * Real.exp (-2 * crossAction A B xC xE)) μ_env)
    (hint_A_R : Integrable (reactingAction A) μ_R)
    (hint_A_TS : Integrable (reactingAction A) μ_TS)
    (hint_ratio_R : Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μ_R)
    (hint_ratio_TS : Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μ_TS)
    (C_env : ℝ)
    (hsubG : ∀ xC : Ω_C,
      dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE)) ≤
        Real.exp (2 * C_env * reactingAction A xC)) :
    let ΔF_R := -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B)
    let ΔF_TS := -(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B)
    let ΔΔF := ΔF_TS - ΔF_R
    (∀ k n, ∫ xE, (Real.exp (-(envAction B xE)) : ℂ) * B k n xE ∂μ_env = 0) ∧
    (∀ xC, 1 ≤ dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) ∧
    ΔF_R ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μ_R ∧
    ΔF_TS ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS ∧
    (2 * C_env ≤ 1 →
      -(1 / β) * ∫ xC, reactingAction A xC ∂μ_R ≤ ΔΔF ∧
      ΔΔF ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS) ∧
    (1 < 2 * C_env →
      Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_R →
      Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_TS →
      0 ≤ cumulantGenFun β (2 * C_env - 1) μ_R A ∧
      0 ≤ cumulantGenFun β (2 * C_env - 1) μ_TS A ∧
      -(1 / β) * ∫ xC, reactingAction A xC ∂μ_R - cumulantGenFun β (2 * C_env - 1) μ_TS A ≤ ΔΔF ∧
      ΔΔF ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS + cumulantGenFun β (2 * C_env - 1) μ_R A) ∧
    (∀ (N N_TS : ℕ) (α_max C_C : ℝ),
      0 < N → 0 ≤ α_max → 0 ≤ C_C →
      (∫ xC, reactingAction A xC ∂μ_R) ≤ (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) →
      (∫ xC, reactingAction A xC ∂μ_TS) ≤ (β / 2) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) →
      (2 * C_env ≤ 1 → |ΔΔF| ≤ (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ))) ∧
      (1 < 2 * C_env →
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_R →
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_TS →
        |ΔΔF| ≤ (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) +
          max (cumulantGenFun β (2 * C_env - 1) μ_R A)
              (cumulantGenFun β (2 * C_env - 1) μ_TS A))) := by
  dsimp only
  -- Step 1: Zero mean of B_k^{(n)} from measure-preserving shift T
  have hB_zero : ∀ k n, ∫ xE, (Real.exp (-(envAction B xE)) : ℂ) * B k n xE ∂μ_env = 0 := by
    intro k n
    rcases hshift_inv k n with ⟨T, θ, hT, henv, hne1, hB_rot⟩
    let g : Ω_env → ℂ := fun xE => (Real.exp (-(envAction B xE)) : ℂ) * B k n xE
    have hcomp : ∫ xE, g xE ∂μ_env = ∫ xE, g (T xE) ∂μ_env := by
      have hmap := integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact (hint_env_B k n).1)
      rw [hT.map_eq] at hmap
      exact hmap
    have hgT : ∀ xE, g (T xE) = Complex.exp (Complex.I * (θ : ℂ)) * g xE := by
      intro xE
      dsimp [g]
      rw [henv xE, hB_rot xE]
      ring
    have heq : ∫ xE, g xE ∂μ_env = Complex.exp (Complex.I * (θ : ℂ)) * ∫ xE, g xE ∂μ_env :=
      calc
        ∫ xE, g xE ∂μ_env = ∫ xE, g (T xE) ∂μ_env := hcomp
        _ = ∫ xE, Complex.exp (Complex.I * (θ : ℂ)) * g xE ∂μ_env := by simp_rw [hgT]
        _ = Complex.exp (Complex.I * (θ : ℂ)) * ∫ xE, g xE ∂μ_env :=
              integral_const_mul (Complex.exp (Complex.I * (θ : ℂ))) g
    have hmul : (1 - Complex.exp (Complex.I * (θ : ℂ))) * ∫ xE, g xE ∂μ_env = 0 := by
      rw [sub_mul, one_mul, ← heq, sub_self]
    have hsub_ne : (1 - Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 :=
      sub_ne_zero.mpr hne1.symm
    exact (mul_eq_zero.mp hmul).resolve_left hsub_ne
  -- Step 2: Inner Jensen via exp(u) ≥ 1 + u
  have hint_Zenv : Integrable (fun xE => Real.exp (-(envAction B xE))) μ_env := by
    by_contra h
    exact hZ_env_pos.ne' (integral_undef h)
  have hinner_ge1 : ∀ xC,
      1 ≤ dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE)) := by
    intro xC
    unfold dressedEnvExpect
    have hcross0 : ∫ xE, Real.exp (-(envAction B xE)) * crossAction A B xC xE ∂μ_env = 0 := by
      rw [(hint_cross_tsum xC).2]
      simp_rw [hB_zero]
      simp
    have hpt : ∀ xE,
        Real.exp (-(envAction B xE)) + (-2) * (Real.exp (-(envAction B xE)) * crossAction A B xC xE) ≤
          Real.exp (-(envAction B xE)) * Real.exp (-2 * crossAction A B xC xE) := by
      intro xE
      have hexp := Real.add_one_le_exp (-2 * crossAction A B xC xE)
      have hpos := (Real.exp_pos (-(envAction B xE))).le
      have hmul := mul_le_mul_of_nonneg_left hexp hpos
      linarith
    have hint_lhs : Integrable (fun xE =>
        Real.exp (-(envAction B xE)) +
          (-2) * (Real.exp (-(envAction B xE)) * crossAction A B xC xE)) μ_env :=
      hint_Zenv.add ((hint_cross_tsum xC).1.const_mul (-2))
    have hint_le := integral_mono hint_lhs (hint_exp_cross xC) hpt
    rw [integral_add hint_Zenv ((hint_cross_tsum xC).1.const_mul (-2)),
      integral_const_mul, hcross0, mul_zero, add_zero] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hZ_env_pos.le)
    rwa [inv_mul_cancel₀ hZ_env_pos.ne'] at hmul
  -- Helper: non-negativity of reactingAction
  have hA_nn : ∀ xC, 0 ≤ reactingAction A xC := by
    intro xC
    unfold reactingAction
    exact Finset.sum_nonneg fun k _ => tsum_nonneg fun n => sq_nonneg _
  -- Helper: outer Jensen upper bound on ΔF_Q and positivity of barrierZRatio
  have hupper : ∀ (μC : Measure Ω_C) [IsProbabilityMeasure μC],
      Integrable (reactingAction A) μC →
      Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
        dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μC →
      0 < barrierZRatio μC μ_env A B ∧
      -(1 / β) * Real.log (barrierZRatio μC μ_env A B) ≤ (1 / β) * ∫ xC, reactingAction A xC ∂μC := by
    intro μC _ hintA hintR
    have hint_expA : Integrable (fun xC => Real.exp (-(reactingAction A xC))) μC := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Real.continuous_exp.comp continuous_neg).comp_aestronglyMeasurable hintA.1
      · refine Eventually.of_forall fun xC => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hA_nn xC))
    have hle1 : (∫ xC, Real.exp (-(reactingAction A xC)) ∂μC) ≤ barrierZRatio μC μ_env A B := by
      unfold barrierZRatio
      refine integral_mono hint_expA hintR fun xC => ?_
      calc
        Real.exp (-(reactingAction A xC)) = Real.exp (-(reactingAction A xC)) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-(reactingAction A xC)) *
              dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE)) :=
            mul_le_mul_of_nonneg_left (hinner_ge1 xC) (Real.exp_pos _).le
    have hjensen : Real.exp (-(∫ xC, reactingAction A xC ∂μC)) ≤
        ∫ xC, Real.exp (-(reactingAction A xC)) ∂μC := by
      have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => Set.mem_univ _) hintA.neg hint_expA
      simpa [integral_neg] using h
    have hZ_ge : Real.exp (-(∫ xC, reactingAction A xC ∂μC)) ≤ barrierZRatio μC μ_env A B :=
      hjensen.trans hle1
    have hZ_pos : 0 < barrierZRatio μC μ_env A B := lt_of_lt_of_le (Real.exp_pos _) hZ_ge
    refine ⟨hZ_pos, ?_⟩
    have hlog := Real.log_le_log (Real.exp_pos _) hZ_ge
    rw [Real.log_exp] at hlog
    have hinv_pos : 0 ≤ 1 / β := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog hinv_pos
    linarith
  have hR_up := hupper μ_R hint_A_R hint_ratio_R
  have hTS_up := hupper μ_TS hint_A_TS hint_ratio_TS
  have hreg1 : 2 * C_env ≤ 1 →
      -(1 / β) * ∫ xC, reactingAction A xC ∂μ_R ≤
        (-(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B) -
          -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B)) ∧
      (-(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B) -
          -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B)) ≤
        (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS := by
    intro hle1
    have hnonneg : ∀ (μC : Measure Ω_C) [IsProbabilityMeasure μC],
        0 < barrierZRatio μC μ_env A B →
        Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
          dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μC →
        0 ≤ -(1 / β) * Real.log (barrierZRatio μC μ_env A B) := by
      intro μC _ hpos hintR
      have hle_one : barrierZRatio μC μ_env A B ≤ 1 := by
        unfold barrierZRatio
        have hpt : ∀ xC,
            Real.exp (-(reactingAction A xC)) *
              dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE)) ≤ 1 := by
          intro xC
          calc
            Real.exp (-(reactingAction A xC)) *
                dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))
                ≤ Real.exp (-(reactingAction A xC)) * Real.exp (2 * C_env * reactingAction A xC) :=
                  mul_le_mul_of_nonneg_left (hsubG xC) (Real.exp_pos _).le
            _ = Real.exp ((2 * C_env - 1) * reactingAction A xC) := by
                  rw [← Real.exp_add]; congr 1; ring
            _ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hA_nn xC))
        have h := integral_mono hintR (integrable_const (1 : ℝ)) hpt
        simpa using h
      have hlog : Real.log (barrierZRatio μC μ_env A B) ≤ 0 := by
        have := Real.log_le_log hpos hle_one
        rwa [Real.log_one] at this
      have hinv_pos : 0 ≤ 1 / β := by positivity
      nlinarith
    have hR_nn := hnonneg μ_R hR_up.1 hint_ratio_R
    have hTS_nn := hnonneg μ_TS hTS_up.1 hint_ratio_TS
    exact ⟨by linarith [hR_up.2, hTS_nn], by linarith [hTS_up.2, hR_nn]⟩
  have hreg2 : 1 < 2 * C_env →
      Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_R →
      Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μ_TS →
      0 ≤ cumulantGenFun β (2 * C_env - 1) μ_R A ∧
      0 ≤ cumulantGenFun β (2 * C_env - 1) μ_TS A ∧
      -(1 / β) * ∫ xC, reactingAction A xC ∂μ_R - cumulantGenFun β (2 * C_env - 1) μ_TS A ≤
        (-(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B) -
          -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B)) ∧
      (-(1 / β) * Real.log (barrierZRatio μ_TS μ_env A B) -
          -(1 / β) * Real.log (barrierZRatio μ_R μ_env A B)) ≤
        (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS + cumulantGenFun β (2 * C_env - 1) μ_R A := by
    intro hgt1 hint_cgf_R hint_cgf_TS
    have hcgf_bounds : ∀ (μC : Measure Ω_C) [IsProbabilityMeasure μC],
        0 < barrierZRatio μC μ_env A B →
        Integrable (fun xC => Real.exp (-(reactingAction A xC)) *
          dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))) μC →
        Integrable (fun xC => Real.exp ((2 * C_env - 1) * reactingAction A xC)) μC →
        0 ≤ cumulantGenFun β (2 * C_env - 1) μC A ∧
        -cumulantGenFun β (2 * C_env - 1) μC A ≤
          -(1 / β) * Real.log (barrierZRatio μC μ_env A B) := by
      intro μC _ hpos hintR hintC
      have hge1 : 1 ≤ ∫ xC, Real.exp ((2 * C_env - 1) * reactingAction A xC) ∂μC := by
        have hpt : ∀ xC, (1 : ℝ) ≤ Real.exp ((2 * C_env - 1) * reactingAction A xC) := by
          intro xC
          exact Real.one_le_exp (mul_nonneg (by linarith) (hA_nn xC))
        have h := integral_mono (integrable_const (1 : ℝ)) hintC hpt
        simpa using h
      have hcgf_nn : 0 ≤ cumulantGenFun β (2 * C_env - 1) μC A := by
        unfold cumulantGenFun
        have hlog : 0 ≤ Real.log (∫ xC, Real.exp ((2 * C_env - 1) * reactingAction A xC) ∂μC) := by
          have := Real.log_le_log zero_lt_one hge1
          rwa [Real.log_one] at this
        exact mul_nonneg (by positivity) hlog
      have hZ_le : barrierZRatio μC μ_env A B ≤
          ∫ xC, Real.exp ((2 * C_env - 1) * reactingAction A xC) ∂μC := by
        unfold barrierZRatio
        refine integral_mono hintR hintC fun xC => ?_
        calc
          Real.exp (-(reactingAction A xC)) *
              dressedEnvExpect μ_env B (fun xE => Real.exp (-2 * crossAction A B xC xE))
              ≤ Real.exp (-(reactingAction A xC)) * Real.exp (2 * C_env * reactingAction A xC) :=
                mul_le_mul_of_nonneg_left (hsubG xC) (Real.exp_pos _).le
          _ = Real.exp ((2 * C_env - 1) * reactingAction A xC) := by
                rw [← Real.exp_add]; congr 1; ring
      have hlog_le := Real.log_le_log hpos hZ_le
      unfold cumulantGenFun
      have hinv_pos : 0 ≤ 1 / β := by positivity
      refine ⟨hcgf_nn, ?_⟩
      nlinarith
    have hR_lb := hcgf_bounds μ_R hR_up.1 hint_ratio_R hint_cgf_R
    have hTS_lb := hcgf_bounds μ_TS hTS_up.1 hint_ratio_TS hint_cgf_TS
    exact ⟨hR_lb.1, hTS_lb.1, by linarith [hR_up.2, hTS_lb.2], by linarith [hTS_up.2, hR_lb.2]⟩
  refine ⟨hB_zero, hinner_ge1, hR_up.2, hTS_up.2, hreg1, hreg2, ?_⟩
  · -- Explicit O(M N_TS / N) scaling corollary in both regimes
    intro N N_TS α_max C_C _ _ _ hR_sc hTS_sc
    have hinv_nn : 0 ≤ 1 / β := by positivity
    have hR_div : (1 / β) * ∫ xC, reactingAction A xC ∂μ_R ≤
        (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hR_sc hinv_nn
      refine h.trans (le_of_eq ?_)
      field_simp [hβ.ne']
    have hTS_div : (1 / β) * ∫ xC, reactingAction A xC ∂μ_TS ≤
        (1 / 2 : ℝ) * α_max * C_C * ((M : ℝ) * (N_TS : ℝ) / (N : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hTS_sc hinv_nn
      refine h.trans (le_of_eq ?_)
      field_simp [hβ.ne']
    constructor
    · intro hle1
      have h1 := hreg1 hle1
      exact abs_le.mpr ⟨by linarith [h1.1, hR_div], by linarith [h1.2, hTS_div]⟩
    · intro hgt1 hint_cgf_R hint_cgf_TS
      have h2 := hreg2 hgt1 hint_cgf_R hint_cgf_TS
      have hmR : cumulantGenFun β (2 * C_env - 1) μ_R A ≤
          max (cumulantGenFun β (2 * C_env - 1) μ_R A) (cumulantGenFun β (2 * C_env - 1) μ_TS A) :=
        le_max_left _ _
      have hmTS : cumulantGenFun β (2 * C_env - 1) μ_TS A ≤
          max (cumulantGenFun β (2 * C_env - 1) μ_R A) (cumulantGenFun β (2 * C_env - 1) μ_TS A) :=
        le_max_right _ _
      exact abs_le.mpr ⟨by linarith [h2.2.2.1, hR_div, hmTS], by linarith [h2.2.2.2, hTS_div, hmR]⟩

/-- Theorem 3.1(c) (Gaussian/RPA screening matrix bound): For any Hermitian PSD Matsubara
covariance matrix `G ≽ 0` with largest eigenvalue bound `λ_max ≥ 0`, `I + G` is positive
definite and `G (I + G)⁻¹` obeys the strict sub-unity bound `λ_max / (1 + λ_max) < 1`. -/
theorem thm_3_1c_gaussian_rpa_norm {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (hG : G.PosSemidef)
    (lam_max : ℝ) (hlam_nn : 0 ≤ lam_max)
    (hspec : ∀ v : Fin M → ℂ, (star v ⬝ᵥ G.mulVec v).re ≤ lam_max * (star v ⬝ᵥ v).re) :
    (1 + G).PosDef ∧
    lam_max / (1 + lam_max) < 1 ∧
    ∀ v : Fin M → ℂ,
      0 ≤ (star v ⬝ᵥ (G * (1 + G)⁻¹).mulVec v).re ∧
      (star v ⬝ᵥ (G * (1 + G)⁻¹).mulVec v).re ≤
        (lam_max / (1 + lam_max)) * (star v ⬝ᵥ v).re := by
  have h1G_pd : (1 + G).PosDef := Matrix.PosDef.one.add_posSemidef hG
  have hfrac_lt1 : lam_max / (1 + lam_max) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨h1G_pd, hfrac_lt1, fun v => ?_⟩
  have hdet_unit : IsUnit (1 + G).det :=
    isUnit_iff_ne_zero.mpr (by
      have hpos : (0 : ℂ) < (1 + G).det := h1G_pd.det_pos
      exact hpos.ne')
  have hmul_inv : (1 + G) * (1 + G)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + G) hdet_unit
  set w : Fin M → ℂ := (1 + G)⁻¹.mulVec v
  have h1Gw : (1 + G).mulVec w = v := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hGw_eq : G.mulVec w = v - w := by
    have h : w + G.mulVec w = v := by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec] using h1Gw
    exact eq_sub_of_add_eq' h
  have hprod_eq : (G * (1 + G)⁻¹).mulVec v = G.mulVec w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec]
  rw [hprod_eq]
  have hvv_nn : ∀ x : Fin M → ℂ, 0 ≤ (star x ⬝ᵥ x).re := by
    intro x
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_self_nonneg (x i).re, mul_self_nonneg (x i).im]
  have h1G_herm : (1 + G).IsHermitian := h1G_pd.isHermitian
  constructor
  · have hv_eq : v = w + G.mulVec w := by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec] using h1Gw.symm
    conv_rhs => rw [hv_eq]
    rw [star_add, add_dotProduct, Complex.add_re]
    have h1 : 0 ≤ (star w ⬝ᵥ G.mulVec w).re :=
      (Complex.le_def.mp (hG.dotProduct_mulVec_nonneg w)).1
    have h2 : 0 ≤ (star (G.mulVec w) ⬝ᵥ G.mulVec w).re := hvv_nn (G.mulVec w)
    linarith
  · set c : ℝ := (1 + lam_max)⁻¹
    set u : Fin M → ℂ := c • v
    have hquad_nn : 0 ≤ (star (w - u) ⬝ᵥ (1 + G).mulVec (w - u)).re :=
      (Complex.le_def.mp (h1G_pd.posSemidef.dotProduct_mulVec_nonneg (w - u))).1
    have hexpand :
        star (w - u) ⬝ᵥ (1 + G).mulVec (w - u) =
          star w ⬝ᵥ v - star w ⬝ᵥ (1 + G).mulVec u - star u ⬝ᵥ v +
            star u ⬝ᵥ (1 + G).mulVec u := by
      rw [Matrix.mulVec_sub, h1Gw, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      ring
    have hcross1 : star w ⬝ᵥ (1 + G).mulVec u = star v ⬝ᵥ u := by
      have hleft : star w ᵥ* (1 + G) = star ((1 + G).mulVec w) := by
        conv_rhs => rw [Matrix.star_mulVec, h1G_herm.eq]
      rw [Matrix.dotProduct_mulVec, hleft, h1Gw]
    have hcross2 : (star w ⬝ᵥ v).re = (star v ⬝ᵥ w).re := by
      have hconj : star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
        simp [dotProduct, mul_comm]
      rw [← hconj, Complex.star_def, Complex.conj_re]
    have hvu : (star v ⬝ᵥ u).re = c * (star v ⬝ᵥ v).re := by
      dsimp [u]
      rw [dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
    have huv : (star u ⬝ᵥ v).re = c * (star v ⬝ᵥ v).re := by
      dsimp [u]
      rw [star_smul, star_trivial, smul_dotProduct, Complex.real_smul, Complex.re_ofReal_mul]
    have hu1Gu : (star u ⬝ᵥ (1 + G).mulVec u).re ≤ c * (star v ⬝ᵥ v).re := by
      dsimp [u]
      rw [Matrix.mulVec_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
        Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
      have h1Gv : (star v ⬝ᵥ (1 + G).mulVec v).re ≤ (1 + lam_max) * (star v ⬝ᵥ v).re := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re]
        linarith [hspec v]
      calc
        c * c * (star v ⬝ᵥ (1 + G).mulVec v).re
            ≤ c * c * ((1 + lam_max) * (star v ⬝ᵥ v).re) :=
              mul_le_mul_of_nonneg_left h1Gv (mul_self_nonneg c)
        _ = c * (star v ⬝ᵥ v).re := by
              dsimp [c]
              have h1l : (1 + lam_max) ≠ 0 := by linarith
              field_simp [h1l]
    rw [hexpand, hcross1] at hquad_nn
    simp only [Complex.add_re, Complex.sub_re] at hquad_nn
    rw [hcross2, hvu, huv] at hquad_nn
    have hvw_ge : c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ w).re := by linarith
    rw [hGw_eq, dotProduct_sub, Complex.sub_re]
    have h1mc : 1 - c = lam_max / (1 + lam_max) := by
      dsimp [c]
      have h1l : (1 + lam_max) ≠ 0 := by linarith
      field_simp [h1l]
      ring
    rw [← h1mc]
    linarith

end OpticalCavityChemistryParadox.Proofs
