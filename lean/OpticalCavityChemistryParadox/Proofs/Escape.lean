-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Core
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace OpticalCavityChemistryParadox.Proofs

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-- Helper: Gaussian second moment `∫ q, q^2 * exp (-b * q^2) = (2 * b)⁻¹ * ∫ q, exp (-b * q^2)`
for `b > 0`, proved via integration by parts on `q * exp (-b * q^2)`. -/
private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    (∫ q : ℝ, q ^ 2 * Real.exp (-b * q ^ 2)) =
      (2 * b)⁻¹ * ∫ q : ℝ, Real.exp (-b * q ^ 2) := by
  have hderiv : ∀ q : ℝ,
      HasDerivAt (fun x : ℝ => x * Real.exp (-b * x ^ 2))
        ((1 - 2 * b * q ^ 2) * Real.exp (-b * q ^ 2)) q := by
    intro q
    have h1 : HasDerivAt (fun x : ℝ => x) 1 q := hasDerivAt_id q
    have h2 : HasDerivAt (fun x : ℝ => -b * x ^ 2) (-b * (2 * q)) q := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * q) q := by
        simpa using hasDerivAt_pow 2 q
      exact hsq.const_mul (-b)
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-b * x ^ 2))
        (Real.exp (-b * q ^ 2) * (-b * (2 * q))) q := h2.exp
    convert h1.mul h3 using 1
    ring
  have hbot : Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atBot (nhds 0) := by
    have h0 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (1 : ℝ)
    have h1 : Tendsto (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) atBot (nhds 0) := by
      have := h0.mono_left atBot_le_cocompact
      simpa [Real.rpow_one] using this
    refine squeeze_zero_norm' (Eventually.of_forall fun x => ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htop : Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atTop (nhds 0) := by
    have h0 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (1 : ℝ)
    have h1 : Tendsto (fun x : ℝ => |x| * Real.exp (-b * x ^ 2)) atTop (nhds 0) := by
      have := h0.mono_left atTop_le_cocompact
      simpa [Real.rpow_one] using this
    refine squeeze_zero_norm' (Eventually.of_forall fun x => ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hint_sq : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp
  have hint_diff : Integrable (fun x : ℝ => (1 - 2 * b * x ^ 2) * Real.exp (-b * x ^ 2)) := by
    have : (fun x : ℝ => (1 - 2 * b * x ^ 2) * Real.exp (-b * x ^ 2)) =
        (fun x : ℝ => Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) := by
      ext x; ring
    rw [this]
    exact hint_exp.sub (hint_sq.const_mul (2 * b))
  have hzero : ∫ x : ℝ, (1 - 2 * b * x ^ 2) * Real.exp (-b * x ^ 2) = 0 := by
    have := integral_of_hasDerivAt_of_tendsto hderiv hint_diff hbot htop
    simpa using this
  have hsplit : (∫ x : ℝ, Real.exp (-b * x ^ 2)) -
      (2 * b) * (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = 0 := by
    have h1 : (∫ x : ℝ, (1 - 2 * b * x ^ 2) * Real.exp (-b * x ^ 2)) =
        ∫ x : ℝ, (Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) := by
      congr 1; ext x; ring
    rw [h1, integral_sub hint_exp (hint_sq.const_mul (2 * b)), integral_const_mul] at hzero
    exact hzero
  have h2b : (2 * b : ℝ) ≠ 0 := by positivity
  have heq : (2 * b) * (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) =
      ∫ x : ℝ, Real.exp (-b * x ^ 2) := by linarith
  calc
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2))
        = (2 * b)⁻¹ * ((2 * b) * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2b, one_mul]
    _ = (2 * b)⁻¹ * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by rw [heq]

/-- Proposition 3.4(i): Dark equilibrium scaling criteria (Channels A & B): upper bounds of order
`ω_k^{-2}`, at fixed `P`, `β` and `ħ`, for the finite-`P` Matsubara weight sum and the multimode
weighted sum under uniformly bounded cavity damping and, for the multimode sum, unweighted
fluctuation sums of at most `C_C N_TS` per mode (the constant grows with `P`), explicit `N_TS`
scaling factor entering planar linear-response bounds, fixed-`(M, N_TS)` large-`N` dilution, and the
continuous-time non-implication (`w_k(ω_k) = 1/2` at `γ = 0`). -/
theorem prop_3_4i_dark_escape_scaling :
    (∀ (P : ℕ) (β hbar ω γ_max : ℝ) (γ f : Fin P → ℝ),
      0 < β → 0 < hbar → 0 < ω → 0 ≤ γ_max →
      (∀ n, 0 ≤ γ n ∧ γ n ≤ γ_max) → (∀ n, 0 ≤ f n) →
      let ν_max : ℝ := 2 * (P : ℝ) / (β * hbar)
      (∑ n : Fin P, matsubaraWeight ω (γ n) (ringPolymerFreq P β hbar n.1) * f n) ≤
        ((ν_max ^ 2 + ν_max * γ_max) / ω ^ 2) * ∑ n : Fin P, f n) ∧
    (∀ {M : ℕ} (P N : ℕ) (β hbar γ_max C_C N_TS : ℝ) (ω α : Fin M → ℝ)
      (γ f : Fin M → Fin P → ℝ),
      0 < N → 0 < β → 0 < hbar → 0 ≤ γ_max → 0 ≤ C_C → 0 ≤ N_TS →
      (∀ k, 0 < ω k) → (∀ k, 0 ≤ α k) →
      (∀ k n, 0 ≤ γ k n ∧ γ k n ≤ γ_max) →
      (∀ k n, 0 ≤ f k n) →
      (∀ k, (∑ n : Fin P, f k n) ≤ C_C * N_TS) →
      let ν_max : ℝ := 2 * (P : ℝ) / (β * hbar)
      (∑ k : Fin M, (α k / (N : ℝ)) *
        ∑ n : Fin P, matsubaraWeight (ω k) (γ k n) (ringPolymerFreq P β hbar n.1) * f k n) ≤
      (ν_max ^ 2 + ν_max * γ_max) * C_C * (N_TS / (N : ℝ)) *
        ∑ k : Fin M, α k / (ω k) ^ 2) ∧
    (∀ (N_TS m0 μ0' lam u ω_k : ℝ),
      0 < N_TS → 0 < m0 →
      let MC : ℝ := N_TS * m0
      let v_k : ℝ := lam * (u * N_TS * μ0')
      (v_k ^ 2) / (MC * ω_k ^ 2) = (N_TS * μ0' ^ 2 / m0) * (u ^ 2 * lam ^ 2 / ω_k ^ 2)) ∧
    (∀ (M N_TS : ℕ), Tendsto (fun N : ℕ => ((M : ℝ) * (N_TS : ℝ)) / (N : ℝ)) atTop (nhds 0)) ∧
    (∀ ω : ℝ, 0 < ω → matsubaraWeight ω 0 ω = 1 / 2) := by
  have hsingle : ∀ (P : ℕ) (β hbar ω γ_max : ℝ) (γ f : Fin P → ℝ),
      0 < β → 0 < hbar → 0 < ω → 0 ≤ γ_max →
      (∀ n, 0 ≤ γ n ∧ γ n ≤ γ_max) → (∀ n, 0 ≤ f n) →
      let ν_max : ℝ := 2 * (P : ℝ) / (β * hbar)
      (∑ n : Fin P, matsubaraWeight ω (γ n) (ringPolymerFreq P β hbar n.1) * f n) ≤
        ((ν_max ^ 2 + ν_max * γ_max) / ω ^ 2) * ∑ n : Fin P, f n := by
    intro P β hbar ω γ_max γ f hβ hhbar hω hγ_max hγ hf
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hν_max_nn : 0 ≤ 2 * (P : ℝ) / (β * hbar) := by positivity
    have hν_abs : |ringPolymerFreq P β hbar n.1| ≤ 2 * (P : ℝ) / (β * hbar) := by
      unfold ringPolymerFreq
      rw [abs_mul, abs_of_nonneg hν_max_nn]
      calc
        (2 * (P : ℝ) / (β * hbar)) * |Real.sin (Real.pi * (n.1 : ℝ) / (P : ℝ))|
            ≤ (2 * (P : ℝ) / (β * hbar)) * 1 := by
              exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hν_max_nn
        _ = 2 * (P : ℝ) / (β * hbar) := mul_one _
    have hw_le : matsubaraWeight ω (γ n) (ringPolymerFreq P β hbar n.1) ≤
        ((2 * (P : ℝ) / (β * hbar)) ^ 2 + (2 * (P : ℝ) / (β * hbar)) * γ_max) / ω ^ 2 := by
      unfold matsubaraWeight
      set ν := ringPolymerFreq P β hbar n.1
      have hγn_nn : 0 ≤ γ n := (hγ n).1
      have hγn_le : γ n ≤ γ_max := (hγ n).2
      have hnum_nn : 0 ≤ ν ^ 2 + |ν| * γ n := by positivity
      have hden_ge : ω ^ 2 ≤ ω ^ 2 + ν ^ 2 + |ν| * γ n := by linarith
      have hω2_pos : 0 < ω ^ 2 := sq_pos_of_pos hω
      have h1 : (ν ^ 2 + |ν| * γ n) / (ω ^ 2 + ν ^ 2 + |ν| * γ n) ≤ (ν ^ 2 + |ν| * γ n) / ω ^ 2 :=
        div_le_div_of_nonneg_left hnum_nn hω2_pos hden_ge
      have hsq : ν ^ 2 ≤ (2 * (P : ℝ) / (β * hbar)) ^ 2 := by
        rw [← sq_abs ν]
        exact pow_le_pow_left₀ (abs_nonneg ν) hν_abs 2
      have hmul : |ν| * γ n ≤ (2 * (P : ℝ) / (β * hbar)) * γ_max :=
        mul_le_mul hν_abs hγn_le hγn_nn hν_max_nn
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hω2_pos.le)
    exact mul_le_mul_of_nonneg_right hw_le (hf n)
  refine ⟨hsingle, ?_, ?_, ?_, ?_⟩
  · intro M P N β hbar γ_max C_C N_TS ω α γ f hN hβ hhbar hγ_max hCC hNTS hω hα hγ hf hsum_f
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk1 := hsingle P β hbar (ω k) γ_max (γ k) (f k) hβ hhbar (hω k) hγ_max (hγ k) (hf k)
    dsimp only at hk1
    have hcoeff_nn : 0 ≤ ((2 * (P : ℝ) / (β * hbar)) ^ 2 + (2 * (P : ℝ) / (β * hbar)) * γ_max) / (ω k) ^ 2 := by
      have hωk := hω k
      positivity
    have hk2 :
        (∑ n : Fin P, matsubaraWeight (ω k) (γ k n) (ringPolymerFreq P β hbar n.1) * f k n) ≤
          (((2 * (P : ℝ) / (β * hbar)) ^ 2 + (2 * (P : ℝ) / (β * hbar)) * γ_max) / (ω k) ^ 2) *
            (C_C * N_TS) :=
      hk1.trans (mul_le_mul_of_nonneg_left (hsum_f k) hcoeff_nn)
    have hαN_nn : 0 ≤ α k / (N : ℝ) := div_nonneg (hα k) (Nat.cast_nonneg N)
    calc
      (α k / (N : ℝ)) *
          (∑ n : Fin P, matsubaraWeight (ω k) (γ k n) (ringPolymerFreq P β hbar n.1) * f k n)
          ≤ (α k / (N : ℝ)) *
              ((((2 * (P : ℝ) / (β * hbar)) ^ 2 + (2 * (P : ℝ) / (β * hbar)) * γ_max) / (ω k) ^ 2) *
                (C_C * N_TS)) :=
            mul_le_mul_of_nonneg_left hk2 hαN_nn
      _ = ((2 * (P : ℝ) / (β * hbar)) ^ 2 + (2 * (P : ℝ) / (β * hbar)) * γ_max) *
            C_C * (N_TS / (N : ℝ)) * (α k / (ω k) ^ 2) := by ring
  · intro N_TS m0 μ0' lam u ω_k hNTS hm0
    dsimp only
    have hNTS' : N_TS ≠ 0 := hNTS.ne'
    have hm0' : m0 ≠ 0 := hm0.ne'
    by_cases hω : ω_k = 0
    · simp [hω]
    · field_simp [hNTS', hm0', hω]
  · intro M N_TS
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  · intro ω hω
    unfold matsubaraWeight
    have hω_ne : ω ≠ 0 := hω.ne'
    field_simp [hω_ne]
    ring

/-- Proposition 3.4(ii): Non-equilibrium macroscopic polariton excitation (Channel C, Eq. (22)):
classical equilibrium shifted-displacement equipartition `⟨q̃_{c,k}²⟩ = (β ω_k²)⁻¹`, for a driven
second moment `c_exc f_exc N` (a hypothesis) the value `α c_exc f_exc` of `λ²` times it, with a
positive lower bound if `α`, `c_exc` and `f_exc` have positive lower bounds, isolated single-donor
bound `W_inj/(N-1)` on the mean energy per acceptor, given exact energy balance with a nonnegative
residual energy, and `O(M/N)` upper bounds on the mean molecular heating for two continuous
thermostats (the one in `T_cav - T_mol` if all `T_{c,k} ≥ T_mol`), given their steady-state energy
balance as a hypothesis (`steady_state_balance` derives it). -/
theorem prop_3_4ii_nonequilibrium_escape :
    (∀ β ω M_shift : ℝ, 0 < β → 0 < ω →
      (∫ q : ℝ, (q + M_shift) ^ 2 * Real.exp (-(β * ω ^ 2 / 2) * (q + M_shift) ^ 2)) /
        (∫ q : ℝ, Real.exp (-(β * ω ^ 2 / 2) * (q + M_shift) ^ 2)) =
      (β * ω ^ 2)⁻¹) ∧
    (∀ (N : ℕ) (lam_sq α c_exc f_exc q_neq_sq : ℝ),
      0 < N → lam_sq = α / (N : ℝ) → q_neq_sq = c_exc * f_exc * (N : ℝ) →
      lam_sq * q_neq_sq = α * c_exc * f_exc ∧
      ∀ α_min c_min f_min : ℝ,
        0 < α_min → α_min ≤ α → 0 < c_min → c_min ≤ c_exc → 0 < f_min → f_min ≤ f_exc →
        0 < α_min * c_min * f_min ∧ α_min * c_min * f_min ≤ lam_sq * q_neq_sq) ∧
    (∀ (N : ℕ) (ΔE : Fin (N - 1) → ℝ) (E_res W_inj : ℝ),
      2 ≤ N → (∀ j, 0 ≤ ΔE j) → 0 ≤ E_res →
      (∑ j : Fin (N - 1), ΔE j) + E_res = W_inj →
      0 ≤ ((N - 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (N - 1), ΔE j) ∧
      ((N - 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (N - 1), ΔE j) ≤ W_inj / ((N - 1 : ℕ) : ℝ)) ∧
    (∀ (N M : ℕ) (γ_m γ_c kB T_mol T_cav : ℝ) (T_i : Fin N → ℝ) (T_c : Fin M → ℝ),
      0 < N → 0 < γ_m → 0 ≤ γ_c → 0 < kB →
      (∑ i : Fin N, γ_m * kB * (T_i i - T_mol)) = (∑ k : Fin M, γ_c * kB * (T_cav - T_c k)) →
      ((∀ k, 0 ≤ T_c k) →
        (N : ℝ)⁻¹ * (∑ i : Fin N, (T_i i - T_mol)) ≤
          ((M : ℝ) * γ_c / ((N : ℝ) * γ_m)) * T_cav) ∧
      ((∀ k, T_mol ≤ T_c k) →
        (N : ℝ)⁻¹ * (∑ i : Fin N, (T_i i - T_mol)) ≤
          ((M : ℝ) * γ_c / ((N : ℝ) * γ_m)) * (T_cav - T_mol))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β ω M_shift hβ hω
    set b : ℝ := β * ω ^ 2 / 2
    have hb : 0 < b := by positivity
    have hshift1 :
        (∫ q : ℝ, (q + M_shift) ^ 2 * Real.exp (-b * (q + M_shift) ^ 2)) =
          ∫ q : ℝ, q ^ 2 * Real.exp (-b * q ^ 2) :=
      integral_add_right_eq_self (fun q : ℝ => q ^ 2 * Real.exp (-b * q ^ 2)) M_shift
    have hshift2 :
        (∫ q : ℝ, Real.exp (-b * (q + M_shift) ^ 2)) =
          ∫ q : ℝ, Real.exp (-b * q ^ 2) :=
      integral_add_right_eq_self (fun q : ℝ => Real.exp (-b * q ^ 2)) M_shift
    rw [hshift1, hshift2, integral_sq_mul_exp_neg_mul_sq hb]
    have hgauss_pos : 0 < ∫ q : ℝ, Real.exp (-b * q ^ 2) := by
      rw [integral_gaussian b]
      exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
    have hgauss_ne : (∫ q : ℝ, Real.exp (-b * q ^ 2)) ≠ 0 := hgauss_pos.ne'
    have h2b : 2 * b = β * ω ^ 2 := by dsimp [b]; ring
    rw [mul_div_cancel_right₀ _ hgauss_ne, h2b]
  · intro N lam_sq α c_exc f_exc q_neq_sq hN hlam hq
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have heq : lam_sq * q_neq_sq = α * c_exc * f_exc := by
      rw [hlam, hq]
      field_simp [hN']
    refine ⟨heq, fun α_min c_min f_min hαm hα hcm hc hfm hf => ?_⟩
    rw [heq]
    refine ⟨by positivity, ?_⟩
    have h1 : α_min * c_min ≤ α * c_exc :=
      mul_le_mul hα hc hcm.le (hαm.le.trans hα)
    exact mul_le_mul h1 hf hfm.le (mul_nonneg (hαm.le.trans hα) (hcm.le.trans hc))
  · intro N ΔE E_res W_inj hN hΔE hEres hbal
    have hpos : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hsum_nn : 0 ≤ ∑ j : Fin (N - 1), ΔE j := Finset.sum_nonneg fun j _ => hΔE j
    have hsum_le : (∑ j : Fin (N - 1), ΔE j) ≤ W_inj := by linarith
    refine ⟨mul_nonneg hpos hsum_nn, ?_⟩
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum_le hpos
  · intro N M γ_m γ_c kB T_mol T_cav T_i T_c hN hγm hγc hkB hbal
    have hbal' : γ_m * (∑ i : Fin N, (T_i i - T_mol)) = γ_c * (∑ k : Fin M, (T_cav - T_c k)) := by
      have hL : (∑ i : Fin N, γ_m * kB * (T_i i - T_mol)) =
          kB * (γ_m * ∑ i : Fin N, (T_i i - T_mol)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hR : (∑ k : Fin M, γ_c * kB * (T_cav - T_c k)) =
          kB * (γ_c * ∑ k : Fin M, (T_cav - T_c k)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hL, hR] at hbal
      exact mul_left_cancel₀ hkB.ne' hbal
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNγ_pos : 0 < (N : ℝ) * γ_m := mul_pos hN_pos hγm
    have hsum_eq : (N : ℝ)⁻¹ * (∑ i : Fin N, (T_i i - T_mol)) =
        (γ_c / ((N : ℝ) * γ_m)) * (∑ k : Fin M, (T_cav - T_c k)) := by
      have h1 : (∑ i : Fin N, (T_i i - T_mol)) =
          (γ_c / γ_m) * (∑ k : Fin M, (T_cav - T_c k)) := by
        field_simp [hγm.ne']
        linarith
      rw [h1]
      field_simp [hN_pos.ne', hγm.ne']
    constructor
    · intro hTc
      rw [hsum_eq]
      have hle : (∑ k : Fin M, (T_cav - T_c k)) ≤ (M : ℝ) * T_cav := by
        calc
          (∑ k : Fin M, (T_cav - T_c k)) ≤ ∑ _k : Fin M, T_cav :=
            Finset.sum_le_sum fun k _ => by linarith [hTc k]
          _ = (M : ℝ) * T_cav := by simp
      calc
        (γ_c / ((N : ℝ) * γ_m)) * (∑ k : Fin M, (T_cav - T_c k))
            ≤ (γ_c / ((N : ℝ) * γ_m)) * ((M : ℝ) * T_cav) :=
              mul_le_mul_of_nonneg_left hle (div_nonneg hγc hNγ_pos.le)
        _ = ((M : ℝ) * γ_c / ((N : ℝ) * γ_m)) * T_cav := by ring
    · intro hTc
      rw [hsum_eq]
      have hle : (∑ k : Fin M, (T_cav - T_c k)) ≤ (M : ℝ) * (T_cav - T_mol) := by
        calc
          (∑ k : Fin M, (T_cav - T_c k)) ≤ ∑ _k : Fin M, (T_cav - T_mol) :=
            Finset.sum_le_sum fun k _ => by linarith [hTc k]
          _ = (M : ℝ) * (T_cav - T_mol) := by simp; ring
      calc
        (γ_c / ((N : ℝ) * γ_m)) * (∑ k : Fin M, (T_cav - T_c k))
            ≤ (γ_c / ((N : ℝ) * γ_m)) * ((M : ℝ) * (T_cav - T_mol)) :=
              mul_le_mul_of_nonneg_left hle (div_nonneg hγc hNγ_pos.le)
        _ = ((M : ℝ) * γ_c / ((N : ℝ) * γ_m)) * (T_cav - T_mol) := by ring

/-- Section 4.3 (Zero-DSE classical condensation lower bound): Let the single-molecule law have
`μ₀(0,∞) = 1/2` and `∫_{q>0} q dμ₀ = a/2`. Restricting the i.i.d. classical partition function
`Z_t = E_0[exp(t D² / N)]`, if it is finite, to the all-positive-well event `{q_i > 0 ∀ i}` yields
`ln Z_t ≥ N (t a² - ln 2)` for `t ≥ 0`. The second part is about any functions `Z` and `χ_D`: if
`Z_0 = 1`, `Z_t > 0`, `ln Z_t` is convex on `t ≥ 0`, its derivative at `t = Ω_R²/2` is
`χ_D(Ω_R²/2) ≥ 0`, and the first bound holds there, then
`χ_D(Ω_R²/2) ≥ max(0, N (a² - 2 ln 2 / Ω_R²))`. The convexity and the derivative are hypotheses. -/
theorem sec4_3_zero_dse_condensation_lower_bound :
    (∀ (N : ℕ) (μ0 : Measure ℝ) [IsProbabilityMeasure μ0] (t a : ℝ),
      0 < N → 0 ≤ t →
      μ0 (Set.Ioi (0 : ℝ)) = ENNReal.ofReal (1 / 2 : ℝ) →
      (∫ q in Set.Ioi (0 : ℝ), q ∂μ0) = a / 2 →
      IntegrableOn (fun q : ℝ => q) (Set.Ioi (0 : ℝ)) μ0 →
      Integrable (fun x : Fin N → ℝ => Real.exp (t * (∑ i : Fin N, x i) ^ 2 / (N : ℝ)))
        (Measure.pi fun _ : Fin N => μ0) →
      (N : ℝ) * (t * a ^ 2 - Real.log 2) ≤
        Real.log (∫ x : Fin N → ℝ, Real.exp (t * (∑ i : Fin N, x i) ^ 2 / (N : ℝ))
          ∂(Measure.pi fun _ : Fin N => μ0))) ∧
    (∀ (N : ℕ) (a ΩR : ℝ) (Z χ_D : ℝ → ℝ),
      0 < N → 0 < ΩR →
      Z 0 = 1 →
      (∀ t : ℝ, 0 ≤ t → 0 < Z t) →
      0 ≤ χ_D (ΩR ^ 2 / 2) →
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => Real.log (Z t)) →
      HasDerivAt (fun t => Real.log (Z t)) (χ_D (ΩR ^ 2 / 2)) (ΩR ^ 2 / 2) →
      (N : ℝ) * ((ΩR ^ 2 / 2) * a ^ 2 - Real.log 2) ≤ Real.log (Z (ΩR ^ 2 / 2)) →
      max 0 ((N : ℝ) * (a ^ 2 - 2 * Real.log 2 / ΩR ^ 2)) ≤ χ_D (ΩR ^ 2 / 2)) := by
  constructor
  · intro N μ0 hprob t a hN ht hmeas hint_val hint_q hint_exp
    let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => μ0
    let S : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N => Set.Ioi (0 : ℝ)
    have hμN_S : μN S = ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
      dsimp [μN, S]
      rw [Measure.pi_pi]
      simp only [hmeas, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hμN_S_real : μN.real S = (1 / 2 : ℝ) ^ N := by
      rw [Measure.real, hμN_S, ENNReal.toReal_ofReal (by positivity)]
    have hμN_S_ne0 : μN S ≠ 0 := by
      rw [hμN_S]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hμN_S_ne_top : μN S ≠ ⊤ := by
      rw [hμN_S]
      exact ENNReal.ofReal_ne_top
    have hrestrict_le :
        (∫ x in S, Real.exp (t * (∑ i : Fin N, x i) ^ 2 / (N : ℝ)) ∂μN) ≤
          ∫ x, Real.exp (t * (∑ i : Fin N, x i) ^ 2 / (N : ℝ)) ∂μN :=
      setIntegral_le_integral hint_exp (Eventually.of_forall fun x => (Real.exp_pos _).le)
    have hpi_res : μN.restrict S = Measure.pi (fun _ : Fin N => μ0.restrict (Set.Ioi (0 : ℝ))) := by
      dsimp [μN, S]
      exact Measure.restrict_pi_pi (fun _ : Fin N => μ0) (fun _ : Fin N => Set.Ioi (0 : ℝ))
    have hcoord_int : ∀ i : Fin N, IntegrableOn (fun x : Fin N → ℝ => x i) S μN := by
      intro i
      rw [IntegrableOn, hpi_res]
      exact integrable_eval (μ := fun _ : Fin N => μ0.restrict (Set.Ioi (0 : ℝ))) (i := i) hint_q
    have hcoord_val : ∀ i : Fin N, (∫ x in S, x i ∂μN) = a * (1 / 2 : ℝ) ^ N := by
      intro i
      rw [hpi_res]
      let f_i : Fin N → ℝ → ℝ := fun j q => if j = i then q else (1 : ℝ)
      have h1 : (fun x : Fin N → ℝ => x i) = fun x : Fin N → ℝ => ∏ j : Fin N, f_i j (x j) := by
        ext x; dsimp [f_i]; simp [Finset.prod_ite_eq']
      rw [h1, integral_fintype_prod_eq_prod f_i]
      have hprod :
          (∏ j : Fin N, ∫ q, f_i j q ∂(μ0.restrict (Set.Ioi (0 : ℝ)))) =
          (∫ q in Set.Ioi (0 : ℝ), q ∂μ0) *
            ∏ j ∈ Finset.univ.erase i, μ0.real (Set.Ioi (0 : ℝ)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · dsimp [f_i]; simp
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          dsimp [f_i]
          simp [hji, Measure.real]
      rw [hprod, hint_val]
      have hμ0_real : μ0.real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
        rw [Measure.real, hmeas, ENNReal.toReal_ofReal (by positivity)]
      simp only [hμ0_real, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
      conv_rhs => rw [hN1, pow_succ]
      ring
    have hsum_int : IntegrableOn (fun x : Fin N → ℝ => ∑ i : Fin N, x i) S μN :=
      integrable_finsetSum Finset.univ fun i _ => hcoord_int i
    have hsum_avg : ⨍ x in S, (∑ i : Fin N, x i) ∂μN = (N : ℝ) * a := by
      rw [setAverage_eq, hμN_S_real, integral_finsetSum Finset.univ (fun i _ => hcoord_int i)]
      simp only [hcoord_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow_ne : ((1 / 2 : ℝ) ^ N) ≠ 0 := by positivity
      rw [smul_eq_mul]
      field_simp [hpow_ne]
    let g : ℝ → ℝ := fun u => Real.exp (t * u ^ 2 / (N : ℝ))
    have hg_conv : ConvexOn ℝ Set.univ g := by
      have hquad : ConvexOn ℝ Set.univ (fun u : ℝ => t * u ^ 2 / (N : ℝ)) := by
        refine ⟨convex_univ, fun x _ y _ c d hc hd hcd => ?_⟩
        simp only [smul_eq_mul]
        have hsq : (c * x + d * y) ^ 2 ≤ c * x ^ 2 + d * y ^ 2 := by
          have hdiff : c * x ^ 2 + d * y ^ 2 - (c * x + d * y) ^ 2 = c * d * (x - y) ^ 2 := by
            have hd' : d = 1 - c := by linarith
            rw [hd']; ring
          nlinarith [mul_nonneg hc hd, sq_nonneg (x - y)]
        have hc_nn : 0 ≤ t / (N : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hsq hc_nn
        linarith [show t * (c * x + d * y) ^ 2 / (N : ℝ) = (t / (N : ℝ)) * (c * x + d * y) ^ 2 by ring,
          show c * (t * x ^ 2 / (N : ℝ)) + d * (t * y ^ 2 / (N : ℝ)) =
            (t / (N : ℝ)) * (c * x ^ 2 + d * y ^ 2) by ring]
      refine ⟨convex_univ, fun x hx y hy c d hc hd hcd => ?_⟩
      have hq_le := hquad.2 hx hy hc hd hcd
      have hexp_le := convexOn_exp.2 (Set.mem_univ (t * x ^ 2 / (N : ℝ)))
        (Set.mem_univ (t * y ^ 2 / (N : ℝ))) hc hd hcd
      dsimp only [g] at *
      exact (Real.exp_le_exp.mpr hq_le).trans hexp_le
    have hg_cont : ContinuousOn g Set.univ := by
      dsimp [g]
      fun_prop
    have hjensen := hg_conv.map_set_average_le hg_cont isClosed_univ hμN_S_ne0 hμN_S_ne_top
      (Eventually.of_forall fun _ => Set.mem_univ _) hsum_int hint_exp.integrableOn
    rw [hsum_avg] at hjensen
    have hset_avg :
        ⨍ x in S, g (∑ i : Fin N, x i) ∂μN =
          ((1 / 2 : ℝ) ^ N)⁻¹ * ∫ x in S, g (∑ i : Fin N, x i) ∂μN := by
      rw [setAverage_eq, hμN_S_real, smul_eq_mul]
    rw [hset_avg] at hjensen
    have hpos_half : 0 < (1 / 2 : ℝ) ^ N := by positivity
    have hmul_le : (1 / 2 : ℝ) ^ N * g ((N : ℝ) * a) ≤
        ∫ x in S, g (∑ i : Fin N, x i) ∂μN := by
      have := mul_le_mul_of_nonneg_left hjensen hpos_half.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos_half.ne', one_mul] at this
    have htot_le : (1 / 2 : ℝ) ^ N * g ((N : ℝ) * a) ≤
        ∫ x, g (∑ i : Fin N, x i) ∂μN :=
      hmul_le.trans hrestrict_le
    have hLHS_pos : 0 < (1 / 2 : ℝ) ^ N * g ((N : ℝ) * a) := mul_pos hpos_half (Real.exp_pos _)
    have hlog := Real.log_le_log hLHS_pos htot_le
    have hlog_lhs :
        Real.log ((1 / 2 : ℝ) ^ N * g ((N : ℝ) * a)) = (N : ℝ) * (t * a ^ 2 - Real.log 2) := by
      dsimp [g]
      rw [Real.log_mul hpos_half.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
        Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hN']
      ring
    rw [hlog_lhs] at hlog
    exact hlog
  · intro N a ΩR Z χ_D hN hΩR hZ0 hZpos hχ_nn hconv hderiv hbound
    set t1 : ℝ := ΩR ^ 2 / 2
    have ht1_pos : 0 < t1 := by positivity
    let f : ℝ → ℝ := fun t => Real.log (Z t)
    have hf0 : f 0 = 0 := by dsimp [f]; rw [hZ0, Real.log_one]
    have hsec_le : (f t1 - f 0) / (t1 - 0) ≤ χ_D t1 := by
      have hslope_tendsto :
          Tendsto (fun s : ℝ => (f s - f t1) / (s - t1)) (𝓝[<] t1) (nhds (χ_D t1)) := by
        have h1 := hderiv.tendsto_slope_zero_left
        have h2 : Tendsto (fun s : ℝ => s - t1) (𝓝[<] t1) (𝓝[<] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have := ((continuous_sub_right t1).continuousAt (x := t1)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Iio t1))
            simpa using this
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact sub_neg.mpr hs
        have h3 := h1.comp h2
        refine h3.congr fun s => ?_
        dsimp only [Function.comp_apply, f]
        rw [add_sub_cancel, smul_eq_mul, div_eq_inv_mul]
      refine ge_of_tendsto hslope_tendsto ?_
      filter_upwards [Ioo_mem_nhdsLT ht1_pos] with s hs
      have hsec := hconv.secant_mono (show t1 ∈ Set.Ici 0 from ht1_pos.le)
        (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show s ∈ Set.Ici 0 from hs.1.le)
        ht1_pos.ne hs.2.ne hs.1.le
      have heq1 : (f 0 - f t1) / (0 - t1) = (f t1 - f 0) / (t1 - 0) := by
        field_simp [ht1_pos.ne']
        ring
      rw [heq1] at hsec
      exact hsec
    rw [hf0, sub_zero, sub_zero] at hsec_le
    have hdiv : (N : ℝ) * (a ^ 2 - 2 * Real.log 2 / ΩR ^ 2) ≤ f t1 / t1 := by
      have h1 := div_le_div_of_nonneg_right hbound ht1_pos.le
      refine le_trans (le_of_eq ?_) h1
      dsimp [t1]
      have hΩ2 : ΩR ^ 2 ≠ 0 := (sq_pos_of_pos hΩR).ne'
      field_simp [hΩ2]
    exact max_le hχ_nn (hdiv.trans hsec_le)

/-- Section 4.3 (Shifted-field reverse-triangle equilibrium consistency bound): Under conditional
Gaussian equipartition of the shifted cavity coordinate `q̃_c = q_c + (Ω_R / (ω_c √N)) D`, the exact
Gaussian first absolute moment is `√(2 / π) / (ω_c √β)`, and the reverse triangle inequality yields
`|m_c - (Ω_R / ω_c) m_D| ≤ √(2 / π) / (ω_c √(β N))`. The second part assumes that the first absolute
moment of `q̃_c` on the joint law has the Gaussian value of the first part. -/
theorem sec4_3_shifted_field_reverse_triangle :
    (∀ β ω_c : ℝ, 0 < β → 0 < ω_c →
      (∫ q : ℝ, |q| * Real.exp (-(β * ω_c ^ 2 / 2) * q ^ 2)) /
        (∫ q : ℝ, Real.exp (-(β * ω_c ^ 2 / 2) * q ^ 2)) =
      Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt β)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (N : ℕ) (β ω_c Ω_R : ℝ) (q_c D : Ω → ℝ),
      0 < N → 0 < β → 0 < ω_c → 0 ≤ Ω_R →
      Integrable (fun x => |q_c x|) μ →
      Integrable (fun x => |D x|) μ →
      Integrable (fun x => |q_c x + (Ω_R / (ω_c * Real.sqrt (N : ℝ))) * D x|) μ →
      (∫ x, |q_c x + (Ω_R / (ω_c * Real.sqrt (N : ℝ))) * D x| ∂μ) =
        Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt β) →
      let m_c : ℝ := (∫ x, |q_c x| ∂μ) / Real.sqrt (N : ℝ)
      let m_D : ℝ := (∫ x, |D x| ∂μ) / (N : ℝ)
      |m_c - (Ω_R / ω_c) * m_D| ≤ Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt (β * (N : ℝ)))) := by
  constructor
  · intro β ω_c hβ hωc
    set b : ℝ := β * ω_c ^ 2 / 2
    have hb : 0 < b := by positivity
    -- Compute ∫_{Ioi 0} q * exp(-b * q^2) = (2 * b)⁻¹ via FTC on (0, ∞)
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(2 * b)⁻¹ * Real.exp (-b * t ^ 2))
          (x * Real.exp (-b * x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-b)
      have h2 := h1.exp.const_mul (-(2 * b)⁻¹)
      convert h2 using 1
      have hb_ne : b ≠ 0 := hb.ne'
      field_simp [hb_ne]
    have hcont : ContinuousWithinAt (fun t : ℝ => -(2 * b)⁻¹ * Real.exp (-b * t ^ 2))
        (Set.Ici 0) 0 :=
      (by fun_prop : Continuous (fun t : ℝ => -(2 * b)⁻¹ * Real.exp (-b * t ^ 2))).continuousWithinAt
    have htop : Tendsto (fun t : ℝ => -(2 * b)⁻¹ * Real.exp (-b * t ^ 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun t : ℝ => Real.exp (-b * t ^ 2)) atTop (nhds 0) := by
        have h1 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (0 : ℝ)
        have h2 := h1.mono_left atTop_le_cocompact
        simpa [Real.rpow_zero] using h2
      simpa using h0.const_mul (-(2 * b)⁻¹)
    have hint_pos : IntegrableOn (fun x : ℝ => x * Real.exp (-b * x ^ 2)) (Set.Ioi 0) :=
      (integrable_mul_exp_neg_mul_sq hb).integrableOn
    have hIoi : (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2)) = (2 * b)⁻¹ := by
      have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_pos htop
      simpa using h
    have hint_abs : Integrable (fun q : ℝ => |q| * Real.exp (-b * q ^ 2)) := by
      have h := (integrable_mul_exp_neg_mul_sq hb).abs
      refine h.congr (Eventually.of_forall fun q => ?_)
      simp [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hnum : (∫ q : ℝ, |q| * Real.exp (-b * q ^ 2)) = b⁻¹ := by
      have hsplit : (∫ q : ℝ, |q| * Real.exp (-b * q ^ 2)) =
          (∫ q in Set.Ioi (0 : ℝ), |q| * Real.exp (-b * q ^ 2)) +
          (∫ q in (Set.Ioi (0 : ℝ))ᶜ, |q| * Real.exp (-b * q ^ 2)) :=
        (integral_add_compl measurableSet_Ioi hint_abs).symm
      have hIoi_abs : (∫ q in Set.Ioi (0 : ℝ), |q| * Real.exp (-b * q ^ 2)) =
          ∫ q in Set.Ioi (0 : ℝ), q * Real.exp (-b * q ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
        rw [abs_of_pos hq]
      have hIic_eq : (∫ q in (Set.Ioi (0 : ℝ))ᶜ, |q| * Real.exp (-b * q ^ 2)) = (2 * b)⁻¹ := by
        rw [Set.compl_Ioi]
        have hIic_abs : (∫ q in Set.Iic (0 : ℝ), |q| * Real.exp (-b * q ^ 2)) =
            ∫ q in Set.Iic (0 : ℝ), (-q) * Real.exp (-b * q ^ 2) := by
          refine setIntegral_congr_fun measurableSet_Iic fun q hq => ?_
          rw [abs_of_nonpos hq]
        rw [hIic_abs]
        have hderiv_neg : ∀ x ∈ Set.Iio (0 : ℝ),
            HasDerivAt (fun t : ℝ => (2 * b)⁻¹ * Real.exp (-b * t ^ 2))
              ((-x) * Real.exp (-b * x ^ 2)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x)) x := by
            simpa using (hasDerivAt_pow 2 x).const_mul (-b)
          have h2 := h1.exp.const_mul (2 * b)⁻¹
          convert h2 using 1
          have hb_ne : b ≠ 0 := hb.ne'
          field_simp [hb_ne]
        have hcont_neg : ContinuousWithinAt (fun t : ℝ => (2 * b)⁻¹ * Real.exp (-b * t ^ 2))
            (Set.Iic 0) 0 :=
          (by fun_prop : Continuous (fun t : ℝ => (2 * b)⁻¹ * Real.exp (-b * t ^ 2))).continuousWithinAt
        have hbot_neg : Tendsto (fun t : ℝ => (2 * b)⁻¹ * Real.exp (-b * t ^ 2)) atBot (nhds 0) := by
          have h0 : Tendsto (fun t : ℝ => Real.exp (-b * t ^ 2)) atBot (nhds 0) := by
            have h1 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (0 : ℝ)
            have h2 := h1.mono_left atBot_le_cocompact
            simpa [Real.rpow_zero] using h2
          simpa using h0.const_mul (2 * b)⁻¹
        have hint_neg : IntegrableOn (fun x : ℝ => (-x) * Real.exp (-b * x ^ 2)) (Set.Iic 0) := by
          have h := (integrable_mul_exp_neg_mul_sq hb).neg.integrableOn (s := Set.Iic 0)
          refine h.congr (Eventually.of_forall fun x => ?_)
          simp [neg_mul]
        have h := integral_Iic_of_hasDerivAt_of_tendsto hcont_neg hderiv_neg hint_neg hbot_neg
        simpa using h
      rw [hsplit, hIic_eq, hIoi_abs, hIoi]
      have hb_ne : b ≠ 0 := hb.ne'
      field_simp [hb_ne]
      ring
    rw [hnum, integral_gaussian b]
    -- Algebra: b⁻¹ / √(π / b) = √(2 / π) / (ω_c * √β)
    have hLHS_pos : 0 < b⁻¹ / Real.sqrt (Real.pi / b) := by positivity
    have hRHS_pos : 0 < Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt β) := by positivity
    have hsq_eq : (b⁻¹ / Real.sqrt (Real.pi / b)) ^ 2 =
        (Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt β)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt hβ.le]
      dsimp [b]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hβ.ne', hωc.ne', hpi]
    exact (sq_eq_sq₀ hLHS_pos.le hRHS_pos.le).mp hsq_eq
  · intro Ω _ μ N β ω_c Ω_R q_c D hN hβ hωc hΩR hint_qc hint_D hint_sum hval
    dsimp only
    set sN : ℝ := Real.sqrt (N : ℝ)
    have hsN_pos : 0 < sN := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    set c : ℝ := Ω_R / (ω_c * sN)
    have hc_nn : 0 ≤ c := by positivity
    have hdiff_eq :
        (∫ x, |q_c x| ∂μ) / sN - (Ω_R / ω_c) * ((∫ x, |D x| ∂μ) / (N : ℝ)) =
          (∫ x, (|q_c x| - |c * D x|) ∂μ) / sN := by
      have h1 : (∫ x, (|q_c x| - |c * D x|) ∂μ) =
          (∫ x, |q_c x| ∂μ) - c * (∫ x, |D x| ∂μ) := by
        simp_rw [abs_mul, abs_of_nonneg hc_nn]
        rw [integral_sub hint_qc (hint_D.const_mul c), integral_const_mul]
      rw [h1]
      have hsN_sq : sN ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      dsimp [c]
      rw [← hsN_sq]
      field_simp [hsN_pos.ne', hωc.ne']
    rw [hdiff_eq, abs_div, abs_of_pos hsN_pos]
    have habs_int :
        |∫ x, (|q_c x| - |c * D x|) ∂μ| ≤ ∫ x, |(|q_c x| - |c * D x|)| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => |q_c x| - |c * D x|)
    have hint_diff_abs : Integrable (fun x => |(|q_c x| - |c * D x|)|) μ := by
      have hsub : Integrable (fun x => |q_c x| - |c * D x|) μ := by
        simp_rw [abs_mul, abs_of_nonneg hc_nn]
        exact hint_qc.sub (hint_D.const_mul c)
      exact hsub.abs
    have hrev : (∫ x, |(|q_c x| - |c * D x|)| ∂μ) ≤ ∫ x, |q_c x + c * D x| ∂μ := by
      refine integral_mono hint_diff_abs hint_sum fun x => ?_
      have h1 : |(|q_c x| - |-(c * D x)|)| ≤ |q_c x - -(c * D x)| := abs_abs_sub_abs_le_abs_sub _ _
      simpa [abs_neg, sub_neg_eq_add] using h1
    have hle : |∫ x, (|q_c x| - |c * D x|) ∂μ| / sN ≤
        (Real.sqrt (2 / Real.pi) / (ω_c * Real.sqrt β)) / sN := by
      refine div_le_div_of_nonneg_right ((habs_int.trans hrev).trans_eq hval) hsN_pos.le
    refine hle.trans (le_of_eq ?_)
    rw [Real.sqrt_mul hβ.le]
    dsimp [sN]
    ring

end OpticalCavityChemistryParadox.Proofs
