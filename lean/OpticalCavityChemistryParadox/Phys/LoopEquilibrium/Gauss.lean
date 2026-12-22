-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.LoopEquilibrium.Circle
import Mathlib

@[expose] public section

/-! # Gaussian averages over the free cavity loops

Matsubara weights, the exponential moment of a linear functional of the cavity loops, and the
light--matter exponent as such a functional. -/

namespace OpticalCavityChemistryParadox

namespace LoopAux

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory Filter ProbabilityTheory PFSystem

/-! ### Matsubara weights -/

/-- Variance `1 / (β (ν_n² + |ν_n| γ̂_k(|ν_n|) + ω_k²))` of the free cavity Matsubara component. -/
noncomputable def cavVar (S : PFSystem) (β hbar : ℝ) (k : Fin S.M) (n : ℤ) : ℝ :=
  (β * (matsubaraFreq β hbar n ^ 2 +
    |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| + S.ω k ^ 2))⁻¹

variable {S : PFSystem} {β hbar : ℝ}

theorem damping_nonneg (hS : S.IsPhysical) (k : Fin S.M) (n : ℤ) :
    0 ≤ |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| :=
  mul_nonneg (abs_nonneg _) (hS.γhat_nonneg k _ (abs_nonneg _))

theorem denom_pos (hS : S.IsPhysical) (k : Fin S.M) (n : ℤ) :
    0 < matsubaraFreq β hbar n ^ 2 +
      |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| + S.ω k ^ 2 := by
  have h1 := damping_nonneg (β := β) (hbar := hbar) hS k n
  have h2 := pow_pos (hS.ω_pos k) 2
  positivity

theorem cavVar_nonneg (hS : S.IsPhysical) (hβ : 0 < β) (k : Fin S.M) (n : ℤ) :
    0 ≤ cavVar S β hbar k n :=
  inv_nonneg.mpr (mul_nonneg hβ.le (denom_pos hS k n).le)

theorem cavVar_zero (k : Fin S.M) : cavVar S β hbar k 0 = (β * S.ω k ^ 2)⁻¹ := by
  simp [cavVar, matsubaraFreq]

theorem summable_cavVar (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) (k : Fin S.M) :
    Summable (cavVar S β hbar k) := by
  have hc : 0 < 2 * Real.pi / (β * hbar) := by positivity
  have h := (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually
    (h.mul_left (β * (2 * Real.pi / (β * hbar)) ^ 2)⁻¹) ?_
  have hev : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
    simpa using (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  filter_upwards [hev] with n hn
  rw [Real.norm_of_nonneg (cavVar_nonneg hS hβ k n), one_div, ← mul_inv]
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  refine inv_anti₀ (by positivity) ?_
  have h1 := damping_nonneg (β := β) (hbar := hbar) hS k n
  have h2 := pow_pos (hS.ω_pos k) 2
  have h3 : matsubaraFreq β hbar n ^ 2 = (2 * Real.pi / (β * hbar)) ^ 2 * (n : ℝ) ^ 2 := by
    unfold matsubaraFreq; ring
  rw [mul_assoc, ← h3]
  exact mul_le_mul_of_nonneg_left (by linarith) hβ.le

theorem loopWeight_eq (hS : S.IsPhysical) (hβ : 0 < β) (k : Fin S.M) (n : ℤ) :
    S.loopWeight β hbar k n = 1 - β * S.ω k ^ 2 * cavVar S β hbar k n := by
  have h := denom_pos (β := β) (hbar := hbar) hS k n
  have h' : S.ω k ^ 2 + matsubaraFreq β hbar n ^ 2 +
      |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| ≠ 0 := by
    have : S.ω k ^ 2 + matsubaraFreq β hbar n ^ 2 +
      |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| = matsubaraFreq β hbar n ^ 2 +
      |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| + S.ω k ^ 2 := by ring
    rw [this]; exact h.ne'
  unfold loopWeight matsubaraWeight cavVar
  rw [div_eq_iff h', mul_inv]
  have h2 := h.ne'
  field_simp
  ring

theorem loopWeight_nonneg (hS : S.IsPhysical) (k : Fin S.M) (n : ℤ) :
    0 ≤ S.loopWeight β hbar k n := by
  have h1 := damping_nonneg (β := β) (hbar := hbar) hS k n
  unfold loopWeight matsubaraWeight
  positivity

theorem loopWeight_le_one (hS : S.IsPhysical) (hβ : 0 < β) (k : Fin S.M) (n : ℤ) :
    S.loopWeight β hbar k n ≤ 1 := by
  rw [loopWeight_eq hS hβ]
  have := mul_nonneg (mul_nonneg hβ.le (sq_nonneg (S.ω k)))
    (cavVar_nonneg (hbar := hbar) hS hβ k n)
  linarith

theorem loopWeight_zero (k : Fin S.M) : S.loopWeight β hbar k 0 = 0 := by
  simp [loopWeight, matsubaraWeight, matsubaraFreq]

/-! ### Exponential moments of the cavity loops -/

variable [Fact (0 < β * hbar)]

theorem measurable_smeared (Q : S.CavityLoops β hbar) (k : Fin S.M)
    (f : C(AddCircle (β * hbar), ℝ)) :
    Measurable fun v => ∫ t, Q.path k v t * f t ∂AddCircle.haarAddCircle := by
  have h : Measurable fun z : Q.Ω × AddCircle (β * hbar) => Q.path k z.1 z.2 * f z.2 :=
    (Q.measurable_path k).mul (f.continuous.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := AddCircle.haarAddCircle)).measurable

theorem integrable_path_mul (Q : S.CavityLoops β hbar) (k : Fin S.M) (v : Q.Ω)
    {f : AddCircle (β * hbar) → ℝ} (hf : Continuous f) :
    Integrable (fun t => Q.path k v t * f t) AddCircle.haarAddCircle := by
  have h1 : Integrable (Q.path k v) AddCircle.haarAddCircle :=
    (Q.memLp_path k v).integrable (by norm_num)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact h1.mul_bdd (c := C) hf.aestronglyMeasurable (ae_of_all _ fun t => hC t (Set.mem_univ t))

/-- Exponential moment of a linear functional of the free cavity loops. -/
theorem exp_linear (hS : S.IsPhysical) (hβ : 0 < β) (Q : S.CavityLoops β hbar)
    (g : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    Integrable (fun v => Real.exp (∑ j, ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle))
        Q.law ∧
      ∫ v, Real.exp (∑ j, ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle) ∂Q.law =
        Real.exp (∑ j, (∑' n, cavVar S β hbar j n * ‖matsubaraCoeff (g j) n‖ ^ 2) / 2) := by
  set Y : Fin S.M → Q.Ω → ℝ :=
    fun j v => ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle with hY
  have hmeas : ∀ j, Measurable (Y j) := fun j => measurable_smeared Q j (g j)
  have hlaw : ∀ j, HasLaw (Y j) (gaussianReal 0 (Real.toNNReal (∑' n : ℤ,
      ‖matsubaraCoeff (g j) n‖ ^ 2 / (β * (matsubaraFreq β hbar n ^ 2 +
        |matsubaraFreq β hbar n| * S.γhat j |matsubaraFreq β hbar n| + S.ω j ^ 2))))) Q.law :=
    fun j => ⟨(hmeas j).aemeasurable, Q.gaussian j (g j)⟩
  have hmgf : ∀ j, mgf (Y j) Q.law 1 =
      Real.exp ((∑' n, cavVar S β hbar j n * ‖matsubaraCoeff (g j) n‖ ^ 2) / 2) := by
    intro j
    rw [mgf_gaussianReal (hlaw j)]
    congr 1
    rw [Real.coe_toNNReal _ (tsum_nonneg fun n => div_nonneg (sq_nonneg _)
      (mul_nonneg hβ.le (denom_pos hS j n).le))]
    simp only [zero_add, one_pow, mul_one]
    congr 2
    ext n
    rw [div_eq_inv_mul]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin S.M)),
      Integrable (fun v => Real.exp (1 * Y j v)) Q.law := by
    intro j _
    rw [← mgf_pos_iff, hmgf j]
    exact Real.exp_pos _
  have hind : iIndepFun Y Q.law := Q.indep g
  have h1 := hind.integrable_exp_mul_sum hmeas hint
  have h2 := hind.mgf_sum (t := 1) hmeas Finset.univ
  simp only [Finset.sum_apply, one_mul] at h1
  refine ⟨h1, ?_⟩
  unfold mgf at h2
  simp only [Finset.sum_apply, one_mul] at h2
  rw [h2, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hmgf j]
  simp only [mgf, one_mul]

/-! ### The light--matter exponent -/

omit [Fact (0 < β * hbar)] in
theorem continuous_dipPath (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar)
    (k : Fin S.M) (w : X.Ω) : Continuous (X.dipPath k w) :=
  (hdip k).comp (X.continuous_path w)

omit [Fact (0 < β * hbar)] in
theorem measurable_dipPath (hS : S.IsPhysical) (hdip : ∀ k, Continuous (S.dip k))
    (X : S.MatterLoops β hbar) (k : Fin S.M) :
    Measurable fun z : X.Ω × AddCircle (β * hbar) => X.dipPath k z.1 z.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : AddCircle (β * hbar)) (w : X.Ω) => X.dipPath k w t)
    (fun w => continuous_dipPath hdip X k w)
    (fun t => (hS.measurable_dip k).comp (X.measurable_path t))
  exact h.comp measurable_swap

omit [Fact (0 < β * hbar)] in
theorem dipPath_rot (X : S.MatterLoops β hbar) (k : Fin S.M) (a : AddCircle (β * hbar))
    (w : X.Ω) (t : AddCircle (β * hbar)) : X.dipPath k (X.rot a w) t = X.dipPath k w (t + a) := by
  unfold MatterLoops.dipPath
  rw [X.path_rot]

theorem couplingExponent_eq (hS : S.IsPhysical) (hdip : ∀ k, Continuous (S.dip k))
    (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) (w : X.Ω) (v : Q.Ω) :
    -couplingExponent X Q (w, v) =
      (∑ k, ∫ t, Q.path k v t * (-(β * S.ω k * S.lam k) * X.dipPath k w t)
        ∂AddCircle.haarAddCircle) -
      β / 2 * ∑ k, S.lam k ^ 2 * ∫ t, X.dipPath k w t ^ 2 ∂AddCircle.haarAddCircle := by
  unfold couplingExponent
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := continuous_dipPath hdip X k w
  have hω := (hS.ω_pos k).ne'
  have h1 : ∀ t, S.ω k ^ 2 / 2 * (Q.path k v t + S.lam k / S.ω k * X.dipPath k w t) ^ 2 -
      S.ω k ^ 2 / 2 * Q.path k v t ^ 2 =
      S.ω k * S.lam k * (Q.path k v t * X.dipPath k w t) +
        S.lam k ^ 2 / 2 * X.dipPath k w t ^ 2 := by
    intro t
    field_simp
    ring
  simp only [h1]
  rw [integral_add ((integrable_path_mul Q k v hc).const_mul _)
    (integrable_circle (by fun_prop)), integral_const_mul, integral_const_mul]
  have h2 : ∀ t, Q.path k v t * (-(β * S.ω k * S.lam k) * X.dipPath k w t) =
      -(β * S.ω k * S.lam k) * (Q.path k v t * X.dipPath k w t) := fun t => by ring
  simp only [h2]
  rw [integral_const_mul]
  ring

theorem measurable_couplingExponent (hS : S.IsPhysical) (hdip : ∀ k, Continuous (S.dip k))
    (X : S.MatterLoops β hbar) (Q : S.CavityLoops β hbar) :
    Measurable (couplingExponent X Q) := by
  unfold couplingExponent
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  have hq : Measurable fun y : (X.Ω × Q.Ω) × AddCircle (β * hbar) => Q.path k y.1.2 y.2 :=
    (Q.measurable_path k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hd : Measurable fun y : (X.Ω × Q.Ω) × AddCircle (β * hbar) => X.dipPath k y.1.1 y.2 :=
    (measurable_dipPath hS hdip X k).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h : Measurable fun y : (X.Ω × Q.Ω) × AddCircle (β * hbar) =>
      S.ω k ^ 2 / 2 * (Q.path k y.1.2 y.2 + S.lam k / S.ω k * X.dipPath k y.1.1 y.2) ^ 2 -
        S.ω k ^ 2 / 2 * Q.path k y.1.2 y.2 ^ 2 := by
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := AddCircle.haarAddCircle)).measurable

/-- The effective action in terms of the cavity variances. -/
theorem effectiveAction_eq (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (w : X.Ω) :
    -(loopEffectiveAction X w) / hbar =
      (∑ k, (∑' n, cavVar S β hbar k n *
        ‖matsubaraCoeff (fun t => -(β * S.ω k * S.lam k) * X.dipPath k w t) n‖ ^ 2) / 2) -
      β / 2 * ∑ k, S.lam k ^ 2 * ∫ t, X.dipPath k w t ^ 2 ∂AddCircle.haarAddCircle := by
  have h0 : -(loopEffectiveAction X w) / hbar = ∑ k, -(β / 2 * (S.lam k ^ 2 *
      ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2)) := by
    unfold loopEffectiveAction
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    field_simp
  rw [h0, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := continuous_dipPath hdip X k w
  have hpar := parseval (X.dipPath k w) hc
  have hV := (summable_quad (summable_cavVar hS hβ hħ k) (cavVar_nonneg hS hβ k)
    (X.dipPath k w)).hasSum
  have hW : HasSum (fun n : ℤ => S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2)
      ((∫ t, X.dipPath k w t ^ 2 ∂AddCircle.haarAddCircle) - β * S.ω k ^ 2 *
        ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (X.dipPath k w) n‖ ^ 2) := by
    refine (hpar.sub (hV.mul_left (β * S.ω k ^ 2))).congr_fun fun n => ?_
    rw [loopWeight_eq hS hβ]
    unfold MatterLoops.dipMode
    ring
  have hsub : ∑' n : {n : ℤ // n ≠ 0}, S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2 =
      ∑' n : ℤ, S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2 := by
    refine tsum_subtype_eq_of_support_subset (s := {n : ℤ | n ≠ 0})
      (f := fun n : ℤ => S.loopWeight β hbar k n * ‖X.dipMode k n w‖ ^ 2) ?_
    intro n hn h
    subst h
    exact hn (by simp [loopWeight_zero])
  rw [hsub, hW.tsum_eq]
  have h3 : ∑' n, cavVar S β hbar k n *
      ‖matsubaraCoeff (fun t => -(β * S.ω k * S.lam k) * X.dipPath k w t) n‖ ^ 2 =
      (β * S.ω k * S.lam k) ^ 2 *
        ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (X.dipPath k w) n‖ ^ 2 := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [matsubaraCoeff_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  rw [h3]
  ring

end LoopAux

end OpticalCavityChemistryParadox
