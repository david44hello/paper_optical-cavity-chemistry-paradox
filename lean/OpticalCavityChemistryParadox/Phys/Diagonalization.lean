-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory Filter

/-! ### Operator norm and Frobenius norm -/

/-- The `L²` operator norm is at most the Frobenius norm. -/
private lemma l2_opNorm_sq_le_sum {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    ‖A‖ ^ 2 ≤ ∑ k, ∑ k', ‖A k k'‖ ^ 2 := by
  have hS : 0 ≤ ∑ k, ∑ k', ‖A k k'‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun k' _ => sq_nonneg _
  have hle : ‖A‖ ≤ Real.sqrt (∑ k, ∑ k', ‖A k k'‖ ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hrow : ∀ k, ‖(A *ᵥ x.ofLp) k‖ ^ 2 ≤ (∑ k', ‖A k k'‖ ^ 2) * ∑ k', ‖x.ofLp k'‖ ^ 2 := by
      intro k
      have htri : ‖(A *ᵥ x.ofLp) k‖ ≤ ∑ k', ‖A k k'‖ * ‖x.ofLp k'‖ := by
        simp only [Matrix.mulVec, dotProduct]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k' _ => norm_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k' => ‖A k k'‖) fun k' => ‖x.ofLp k'‖)
    have hsum : ∑ k, ‖(A *ᵥ x.ofLp) k‖ ^ 2 ≤
        (∑ k, ∑ k', ‖A k k'‖ ^ 2) * ∑ k', ‖x.ofLp k'‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hrow k
    rw [EuclideanSpace.norm_eq x, ← Real.sqrt_mul hS, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt hsum
  calc ‖A‖ ^ 2 ≤ Real.sqrt (∑ k, ∑ k', ‖A k k'‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := Real.sq_sqrt hS

/-- An entrywise bound `b` gives the operator norm bound `M b`. -/
private lemma l2_opNorm_le_of_entry {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (b : ℝ)
    (hA : ∀ k k', ‖A k k'‖ ≤ b) : ‖A‖ ≤ M * b := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have : A = 0 := Subsingleton.elim _ _
    simp [this]
  · have hb : 0 ≤ b := (norm_nonneg _).trans (hA ⟨0, hM⟩ ⟨0, hM⟩)
    have hsum : ∑ k, ∑ k', ‖A k k'‖ ^ 2 ≤ ((M : ℝ) * b) ^ 2 := by
      calc ∑ k, ∑ k', ‖A k k'‖ ^ 2 ≤ ∑ _k : Fin M, ∑ _k' : Fin M, b ^ 2 :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hA k k') 2
        _ = _ := by simp; ring
    exact le_of_sq_le_sq ((l2_opNorm_sq_le_sum A).trans hsum) (by positivity)

/-! ### Second moments of uncorrelated sums -/

/-- Second moments of uncorrelated square-integrable complex variables add. -/
private lemma integral_norm_sq_sum_uncorrelated {ι Ω : Type*} [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (s : Finset ι) (c : ι → ℝ) (X : ι → Ω → ℂ)
    (hX : ∀ j ∈ s, MemLp (X j) 2 μ)
    (hun : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → ∫ w, X j w * star (X j' w) ∂μ = 0) :
    ∫ w, ‖∑ j ∈ s, (c j : ℂ) * X j w‖ ^ 2 ∂μ = ∑ j ∈ s, c j ^ 2 * ∫ w, ‖X j w‖ ^ 2 ∂μ := by
  have hint : ∀ j ∈ s, ∀ j' ∈ s, Integrable (fun w => X j w * star (X j' w)) μ :=
    fun j hj j' hj' => (hX j hj).integrable_mul (hX j' hj').star
  have hpt : ∀ w, ((‖∑ j ∈ s, (c j : ℂ) * X j w‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ j' ∈ s, ((c j * c j' : ℝ) : ℂ) * (X j w * star (X j' w)) := by
    intro w
    have h1 : ((‖∑ j ∈ s, (c j : ℂ) * X j w‖ ^ 2 : ℝ) : ℂ) =
        (∑ j ∈ s, (c j : ℂ) * X j w) * star (∑ j ∈ s, (c j : ℂ) * X j w) := by
      rw [Complex.star_def, Complex.mul_conj']
      push_cast; rfl
    rw [h1, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hdiag : ∀ j, ∫ w, X j w * star (X j w) ∂μ = ((∫ w, ‖X j w‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro j
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Complex.star_def, Complex.mul_conj']
    push_cast; rfl
  have key : ((∫ w, ‖∑ j ∈ s, (c j : ℂ) * X j w‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ((∑ j ∈ s, c j ^ 2 * ∫ w, ‖X j w‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    calc ∫ w, ((‖∑ j ∈ s, (c j : ℂ) * X j w‖ ^ 2 : ℝ) : ℂ) ∂μ
        = ∫ w, ∑ j ∈ s, ∑ j' ∈ s, ((c j * c j' : ℝ) : ℂ) * (X j w * star (X j' w)) ∂μ :=
          integral_congr_ae (Eventually.of_forall hpt)
      _ = ∑ j ∈ s, ∑ j' ∈ s, ((c j * c j' : ℝ) : ℂ) * ∫ w, X j w * star (X j' w) ∂μ := by
          rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun j' hj' =>
            (hint j hj j' hj').const_mul _]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [integral_finsetSum _ fun j' hj' => (hint j hj j' hj').const_mul _]
          exact Finset.sum_congr rfl fun j' _ => integral_const_mul _ _
      _ = ∑ j ∈ s, ((c j * c j : ℝ) : ℂ) * ∫ w, X j w * star (X j w) ∂μ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          refine Finset.sum_eq_single_of_mem j hj fun j' hj' hne => ?_
          rw [hun j hj j' hj' (Ne.symm hne), mul_zero]
      _ = _ := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hdiag j]
          push_cast; ring
  exact_mod_cast key

namespace DisorderedSpectators

variable {α_max u_max : ℝ} (D : DisorderedSpectators α_max u_max)

private lemma N_pos_real : (0 : ℝ) < D.N := by exact_mod_cast D.N_pos

private lemma sqrt_mul_sqrt (k k' : Fin D.M) :
    Real.sqrt (D.α k / D.N) * Real.sqrt (D.α k' / D.N) =
      (D.N : ℝ)⁻¹ * Real.sqrt (D.α k * D.α k') := by
  have hN := D.N_pos_real
  rw [← Real.sqrt_mul (div_nonneg (D.α_nonneg k) hN.le),
    show D.α k / D.N * (D.α k' / D.N) = ((D.N : ℝ)⁻¹) ^ 2 * (D.α k * D.α k') by
      field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hN.le)]

private lemma α_max_nonneg (k : Fin D.M) : 0 ≤ α_max := (D.α_nonneg k).trans (D.α_le k)

private lemma sqrt_α_le (k k' : Fin D.M) : Real.sqrt (D.α k * D.α k') ≤ α_max := by
  have hm := D.α_max_nonneg k
  calc Real.sqrt (D.α k * D.α k') ≤ Real.sqrt (α_max * α_max) :=
        Real.sqrt_le_sqrt (mul_le_mul (D.α_le k) (D.α_le k') (D.α_nonneg k') hm)
    _ = α_max := Real.sqrt_mul_self hm

private lemma abs_u_mul_le (k k' : Fin D.M) (j : Fin D.N) : |D.u k j * D.u k' j| ≤ u_max ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (D.u_le k j) (D.u_le k' j) (abs_nonneg _) ((abs_nonneg _).trans (D.u_le k j))

private lemma sum_compl (k k' : Fin D.M) (hk : k ≠ k') :
    ∑ j ∈ D.Cᶜ, ((D.u k j * D.u k' j : ℝ) : ℂ) = -∑ j ∈ D.C, ((D.u k j * D.u k' j : ℝ) : ℂ) := by
  have h : ∑ j ∈ D.C, ((D.u k j * D.u k' j : ℝ) : ℂ) +
      ∑ j ∈ D.Cᶜ, ((D.u k j * D.u k' j : ℝ) : ℂ) = 0 := by
    rw [Finset.sum_add_sum_compl, ← Complex.ofReal_sum, D.orthogonal k k' hk, Complex.ofReal_zero]
  linear_combination h

private lemma memLp_centered (j : Fin D.N) (hj : j ∉ D.C) :
    MemLp (fun w => D.χ j w - D.χbar) 2 D.law :=
  (D.memLp j hj).sub (memLp_const _)

private lemma integral_Loff (k k' : Fin D.M) : ∫ w, D.Loff w k k' ∂D.law = D.Ldel k k' := by
  by_cases hk : k = k'
  · simp [Loff, Ldel, hk]
  · have hint : ∀ j ∈ D.Cᶜ, Integrable (fun w => ((D.u k j * D.u k' j : ℝ) : ℂ) * D.χ j w) D.law :=
      fun j hj => ((D.memLp j (Finset.mem_compl.1 hj)).integrable one_le_two).const_mul _
    simp only [Loff, Ldel, Matrix.of_apply, ite_eq_right hk]
    rw [integral_const_mul, integral_finsetSum _ hint]
    have hterm : ∀ j ∈ D.Cᶜ, ∫ w, ((D.u k j * D.u k' j : ℝ) : ℂ) * D.χ j w ∂D.law =
        ((D.u k j * D.u k' j : ℝ) : ℂ) * D.χbar := by
      intro j hj
      rw [integral_const_mul, D.mean j (Finset.mem_compl.1 hj)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, D.sum_compl k k' hk, D.sqrt_mul_sqrt k k']
    push_cast; ring

/-- Entries of the centered off-diagonal part. -/
private lemma sub_apply (w : D.Ω) (k k' : Fin D.M) (hk : k ≠ k') :
    (D.Loff w - D.Ldel) k k' =
      ∑ j ∈ D.Cᶜ, (((D.N : ℝ)⁻¹ * Real.sqrt (D.α k * D.α k') * (D.u k j * D.u k' j) : ℝ) : ℂ) *
        (D.χ j w - D.χbar) := by
  have hsplit : ∑ j ∈ D.Cᶜ,
      (((D.N : ℝ)⁻¹ * Real.sqrt (D.α k * D.α k') * (D.u k j * D.u k' j) : ℝ) : ℂ) *
        (D.χ j w - D.χbar) =
      (((D.N : ℝ)⁻¹ * Real.sqrt (D.α k * D.α k') : ℝ) : ℂ) *
          ∑ j ∈ D.Cᶜ, ((D.u k j * D.u k' j : ℝ) : ℂ) * D.χ j w -
        (((D.N : ℝ)⁻¹ * Real.sqrt (D.α k * D.α k') : ℝ) : ℂ) * D.χbar *
          ∑ j ∈ D.Cᶜ, ((D.u k j * D.u k' j : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsplit, D.sum_compl k k' hk]
  simp only [Matrix.sub_apply, Loff, Ldel, Matrix.of_apply, ite_eq_right hk]
  rw [D.sqrt_mul_sqrt k k']
  push_cast; ring

private lemma sub_apply_self (w : D.Ω) (k : Fin D.M) : (D.Loff w - D.Ldel) k k = 0 := by
  simp [Loff, Ldel]

private lemma memLp_entry (k k' : Fin D.M) :
    MemLp (fun w => (D.Loff w - D.Ldel) k k') 2 D.law := by
  by_cases hk : k = k'
  · subst hk
    simp only [D.sub_apply_self]
    exact memLp_const _
  · simp only [D.sub_apply _ k k' hk]
    exact memLp_finsetSum _ fun j hj => (D.memLp_centered j (Finset.mem_compl.1 hj)).const_mul _

private lemma entry_second_moment (k k' : Fin D.M) :
    ∫ w, ‖(D.Loff w - D.Ldel) k k'‖ ^ 2 ∂D.law ≤ α_max ^ 2 * u_max ^ 4 * D.v / D.N := by
  have hN := D.N_pos_real
  have hv := D.v_nonneg
  by_cases hk : k = k'
  · subst hk
    simp only [D.sub_apply_self]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  · simp only [D.sub_apply _ k k' hk]
    rw [integral_norm_sq_sum_uncorrelated D.law D.Cᶜ _ (fun j w => D.χ j w - D.χbar)
      (fun j hj => D.memLp_centered j (Finset.mem_compl.1 hj))
      (fun j hj j' hj' hne =>
        D.uncorrelated j j' (Finset.mem_compl.1 hj) (Finset.mem_compl.1 hj') hne)]
    have hcoef : ∀ j, ((D.N : ℝ)⁻¹ * Real.sqrt (D.α k * D.α k') * (D.u k j * D.u k' j)) ^ 2 ≤
        ((D.N : ℝ)⁻¹ * α_max * u_max ^ 2) ^ 2 := by
      intro j
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D.N : ℝ)⁻¹ * Real.sqrt (D.α k * D.α k'))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (D.sqrt_α_le k k') (by positivity))
        (D.abs_u_mul_le k k' j) (abs_nonneg _)
        (mul_nonneg (by positivity) (D.α_max_nonneg k))
    calc ∑ j ∈ D.Cᶜ, ((D.N : ℝ)⁻¹ * Real.sqrt (D.α k * D.α k') * (D.u k j * D.u k' j)) ^ 2 *
          ∫ w, ‖D.χ j w - D.χbar‖ ^ 2 ∂D.law
        ≤ ∑ _j ∈ D.Cᶜ, ((D.N : ℝ)⁻¹ * α_max * u_max ^ 2) ^ 2 * D.v :=
          Finset.sum_le_sum fun j hj => mul_le_mul (hcoef j) (D.variance j (Finset.mem_compl.1 hj))
            (integral_nonneg fun w => sq_nonneg _) (sq_nonneg _)
      _ = (D.Cᶜ.card : ℝ) * (((D.N : ℝ)⁻¹ * α_max * u_max ^ 2) ^ 2 * D.v) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D.N : ℝ) * (((D.N : ℝ)⁻¹ * α_max * u_max ^ 2) ^ 2 * D.v) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_univ D.Cᶜ).trans_eq (Fintype.card_fin _)
      _ = _ := by field_simp

private lemma integrable_frobenius :
    Integrable (fun w => ∑ k, ∑ k', ‖(D.Loff w - D.Ldel) k k'‖ ^ 2) D.law :=
  integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
    (D.memLp_entry k k').integrable_norm_pow two_ne_zero

private lemma aestronglyMeasurable_sub :
    AEStronglyMeasurable (fun w => ‖D.Loff w - D.Ldel‖ ^ 2) D.law := by
  have hpi : AEStronglyMeasurable (fun w => D.Loff w - D.Ldel) D.law := by
    have h : AEMeasurable (fun w => fun k k' => (D.Loff w - D.Ldel) k k') D.law :=
      AEMeasurable.of_eval fun k => AEMeasurable.of_eval fun k' =>
        (D.memLp_entry k k').aestronglyMeasurable.aemeasurable
    exact h.aestronglyMeasurable
  exact (continuous_norm.comp_aestronglyMeasurable hpi).pow 2

private lemma integrable_opNorm_sq : Integrable (fun w => ‖D.Loff w - D.Ldel‖ ^ 2) D.law := by
  refine D.integrable_frobenius.mono' D.aestronglyMeasurable_sub (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact l2_opNorm_sq_le_sum _

private lemma second_moment :
    ∫ w, ‖D.Loff w - D.Ldel‖ ^ 2 ∂D.law ≤ α_max ^ 2 * u_max ^ 4 * D.v * (D.M ^ 2 / D.N) := by
  calc ∫ w, ‖D.Loff w - D.Ldel‖ ^ 2 ∂D.law
      ≤ ∫ w, ∑ k, ∑ k', ‖(D.Loff w - D.Ldel) k k'‖ ^ 2 ∂D.law :=
        integral_mono D.integrable_opNorm_sq D.integrable_frobenius fun w => l2_opNorm_sq_le_sum _
    _ = ∑ k, ∑ k', ∫ w, ‖(D.Loff w - D.Ldel) k k'‖ ^ 2 ∂D.law := by
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
          (D.memLp_entry k k').integrable_norm_pow two_ne_zero]
        exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun k' _ =>
          (D.memLp_entry k k').integrable_norm_pow two_ne_zero
    _ ≤ ∑ _k : Fin D.M, ∑ _k' : Fin D.M, α_max ^ 2 * u_max ^ 4 * D.v / D.N :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => D.entry_second_moment k k'
    _ = _ := by simp; ring

private lemma norm_Ldel_le :
    ‖D.Ldel‖ ≤ α_max * u_max ^ 2 * ‖D.χbar‖ * (D.M * D.C.card / D.N) := by
  have hN := D.N_pos_real
  have hentry : ∀ k k', ‖D.Ldel k k'‖ ≤ (D.N : ℝ)⁻¹ * α_max * ‖D.χbar‖ * (D.C.card * u_max ^ 2) := by
    intro k k'
    have hm := D.α_max_nonneg k
    by_cases hk : k = k'
    · simp only [Ldel, Matrix.of_apply, ite_eq_left hk, norm_zero]
      positivity
    · simp only [Ldel, Matrix.of_apply, ite_eq_right hk, norm_neg, norm_mul, norm_inv, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsum : ‖∑ j ∈ D.C, ((D.u k j * D.u k' j : ℝ) : ℂ)‖ ≤ D.C.card * u_max ^ 2 := by
        rw [← nsmul_eq_mul]
        refine norm_sum_le_of_le _ (fun j _ => ?_) |>.trans_eq (Finset.sum_const _)
        rw [Complex.norm_real]
        exact D.abs_u_mul_le k k' j
      have h1 := D.sqrt_α_le k k'
      gcongr
  refine (l2_opNorm_le_of_entry _ _ hentry).trans_eq ?_
  ring

end DisorderedSpectators

/-- **Theorem 3.3(a), finite-`N` bounds.** Let `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max` and
`|u_kj| ≤ u_max`. Let the full rows `u_k` be orthogonal, and let the spectator susceptibilities have
a common mean `χ̄`, pairwise uncorrelated fluctuations and variance at most `v`. Then `Λ_del` is the
mean of `Λ_off`, and in operator norm `‖Λ_del‖ ≤ α_max u_max² |χ̄| M N_TS/N` and
`(E‖Λ_off - Λ_del‖²)^{1/2} ≤ α_max u_max² √v M/√N`. -/
theorem offdiagonal_bounds {α_max u_max : ℝ} (D : DisorderedSpectators α_max u_max) :
    (∀ k k', ∫ w, D.Loff w k k' ∂D.law = D.Ldel k k') ∧
      ‖D.Ldel‖ ≤ α_max * u_max ^ 2 * ‖D.χbar‖ * (D.M * D.C.card / D.N) ∧
      Integrable (fun w => ‖D.Loff w - D.Ldel‖ ^ 2) D.law ∧
      Real.sqrt (∫ w, ‖D.Loff w - D.Ldel‖ ^ 2 ∂D.law) ≤
        α_max * u_max ^ 2 * Real.sqrt D.v * (D.M / Real.sqrt D.N) := by
  refine ⟨D.integral_Loff, D.norm_Ldel_le, D.integrable_opNorm_sq, ?_⟩
  have hN := D.N_pos_real
  have hnonneg : 0 ≤ α_max * u_max ^ 2 * Real.sqrt D.v * (D.M / Real.sqrt D.N) := by
    rcases Nat.eq_zero_or_pos D.M with hM | hM
    · simp [hM]
    · have := D.α_max_nonneg ⟨0, hM⟩
      positivity
  refine Real.sqrt_le_iff.2 ⟨hnonneg, D.second_moment.trans_eq ?_⟩
  rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt D.v_nonneg, Real.sq_sqrt hN.le]
  ring

/-- **Theorem 3.3(a), convergence in probability at fixed spectral argument**, for a sequence of
systems with `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, `|u_kj| ≤ u_max`, orthogonal full rows, and
spectators with a common mean `χ̄_N`, pairwise uncorrelated fluctuations and variance at most
`v_max`. If `α_max u_max² |χ̄_N| M N_TS/N → 0` and `α_max² u_max⁴ v_max M²/N → 0`, then
`‖Λ_off‖ → 0` in probability. The constants `α_max`, `u_max` may depend on the member of the
sequence. -/
theorem offdiagonal_tendsto_in_probability (α_max u_max : ℕ → ℝ)
    (D : ∀ n, DisorderedSpectators (α_max n) (u_max n))
    (h1 : Tendsto (fun n => α_max n * u_max n ^ 2 * ‖(D n).χbar‖ *
      ((D n).M * (D n).C.card / (D n).N)) atTop (nhds 0))
    (h2 : Tendsto (fun n => α_max n ^ 2 * u_max n ^ 4 * (D n).v * ((D n).M ^ 2 / (D n).N))
      atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (D n).law {w | ε ≤ ‖(D n).Loff w‖}) atTop (nhds 0) := by
  intro ε hε
  have hε2 : 0 < (ε / 2) ^ 2 := by positivity
  have hbound : ∀ᶠ n in atTop, (D n).law {w | ε ≤ ‖(D n).Loff w‖} ≤
      ENNReal.ofReal (α_max n ^ 2 * u_max n ^ 4 * (D n).v * ((D n).M ^ 2 / (D n).N) /
        (ε / 2) ^ 2) := by
    filter_upwards [h1.eventually_lt_const (half_pos hε)] with n hn
    have hdel : ‖(D n).Ldel‖ ≤ ε / 2 := (D n).norm_Ldel_le.trans hn.le
    have hsub : {w | ε ≤ ‖(D n).Loff w‖} ⊆
        {w | (ε / 2) ^ 2 ≤ ‖(D n).Loff w - (D n).Ldel‖ ^ 2} := by
      intro w hw
      have hw' : ε ≤ ‖(D n).Loff w‖ := hw
      have htri := norm_sub_norm_le ((D n).Loff w) (D n).Ldel
      exact pow_le_pow_left₀ (half_pos hε).le (by linarith) 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun w => sq_nonneg ‖(D n).Loff w - (D n).Ldel‖)
      (D n).integrable_opNorm_sq ((ε / 2) ^ 2)
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hε2).2 ?_)
    rw [mul_comm]
    exact hmarkov.trans (D n).second_moment
  have hlim : Tendsto (fun n => ENNReal.ofReal
      (α_max n ^ 2 * u_max n ^ 4 * (D n).v * ((D n).M ^ 2 / (D n).N) / (ε / 2) ^ 2))
      atTop (nhds 0) := by
    have := ENNReal.tendsto_ofReal (h2.div_const ((ε / 2) ^ 2))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

/-- **Theorem 3.3(a), Sylvester--Hadamard rows.** For `U Uᵀ = N 1` with entries `±1`, deleting the
reacting unit leaves the Gram matrix `N 1 - U_C U_Cᵀ`, and the off-diagonal part of the homogeneous
`Λ = (α/N) χ̄ G_spec` has operator norm at most `α |χ̄| M N_TS/N`. -/
theorem hadamard_deletion {M N : ℕ} (hN : 0 < N) (U : Matrix (Fin M) (Fin N) ℝ)
    (hU : U * Uᵀ = (N : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)) (hU1 : ∀ k j, U k j = 1 ∨ U k j = -1)
    (C : Finset (Fin N)) (α : ℝ) (hα : 0 ≤ α) (χbar : ℂ) :
    (Matrix.of fun k k' => ∑ j ∈ Cᶜ, U k j * U k' j) =
        (N : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) -
          Matrix.of (fun k k' => ∑ j ∈ C, U k j * U k' j) ∧
      ‖(Matrix.of fun k k' => if k = k' then 0 else
          ((α / N : ℝ) : ℂ) * χbar * ((∑ j ∈ Cᶜ, U k j * U k' j : ℝ) : ℂ) :
            Matrix (Fin M) (Fin M) ℂ)‖ ≤ α * ‖χbar‖ * (M * C.card / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hgram : ∀ k k', ∑ j ∈ C, U k j * U k' j + ∑ j ∈ Cᶜ, U k j * U k' j =
      (N : ℝ) * (1 : Matrix (Fin M) (Fin M) ℝ) k k' := by
    intro k k'
    rw [Finset.sum_add_sum_compl]
    have := congrFun (congrFun hU k) k'
    simpa [Matrix.mul_apply] using this
  refine ⟨?_, ?_⟩
  · ext k k'
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [hgram k k']
  · have habs : ∀ k j, |U k j| = 1 := by
      intro k j
      rcases hU1 k j with h | h <;> simp [h]
    refine (l2_opNorm_le_of_entry _ (α / N * ‖χbar‖ * C.card) fun k k' => ?_).trans_eq (by ring)
    by_cases hk : k = k'
    · simp only [Matrix.of_apply, ite_eq_left hk, norm_zero]
      positivity
    · have hoff : ∑ j ∈ Cᶜ, U k j * U k' j = -∑ j ∈ C, U k j * U k' j := by
        have := hgram k k'
        rw [Matrix.one_apply_ne hk, mul_zero] at this
        linarith
      have hsum : |∑ j ∈ C, U k j * U k' j| ≤ C.card := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp [abs_mul, habs]
      simp only [Matrix.of_apply, ite_eq_right hk]
      rw [hoff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg (by positivity : 0 ≤ α / N), Real.norm_eq_abs]
      gcongr

end OpticalCavityChemistryParadox
