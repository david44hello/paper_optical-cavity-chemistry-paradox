-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.LoopBath
public import OpticalCavityChemistryParadox.Phys.LoopEquilibrium.Gauss
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib

@[expose] public section

/-! # Free cavity loops with a quadratic weight in the Matsubara components

For weights `b_k(n) ≥ 0`, even in `n`, bounded and zero at `n = 0`, let
`A(q) = ½ ∑_k ∑_n b_k(n) |q_k^{(n)}|²`. The free cavity loop measure with density proportional to
`e^{-A}` has the exponential moments of independent centered Gaussian loops, in which the variance
`v` of each Matsubara component is replaced by `v / (1 + b v)`. -/

namespace OpticalCavityChemistryParadox

namespace LoopTilt

open scoped BigOperators ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter ProbabilityTheory PFSystem LoopAux

/-! ### Real Fourier modes on the circle -/

section Circle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- `cos (2πnt/T)` for `true` and `sin (2πnt/T)` for `false`. -/
noncomputable def trig : Bool → ℤ → C(AddCircle T, ℝ)
  | true, n => ⟨fun t => (fourier n t : ℂ).re, Complex.continuous_re.comp (fourier n).continuous⟩
  | false, n => ⟨fun t => (fourier n t : ℂ).im, Complex.continuous_im.comp (fourier n).continuous⟩

omit hT in
lemma trig_true (n : ℤ) (t : AddCircle T) : trig true n t = (fourier n t : ℂ).re := rfl

omit hT in
lemma trig_false (n : ℤ) (t : AddCircle T) : trig false n t = (fourier n t : ℂ).im := rfl

lemma integral_fourier (j : ℤ) :
    ∫ t : AddCircle T, (fourier j t : ℂ) ∂AddCircle.haarAddCircle = if j = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [fourier_zero]
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index h hT.out)

lemma integral_trig (c : Bool) (j : ℤ) :
    ∫ t : AddCircle T, trig c j t ∂AddCircle.haarAddCircle =
      if c = true ∧ j = 0 then 1 else 0 := by
  have hi := integrable_circle (T := T) (fourier j).continuous
  cases c
  · have h := integral_im (𝕜 := ℂ) hi
    simp only [RCLike.im_to_complex] at h
    simp only [trig_false]
    rw [h, integral_fourier]
    split_ifs <;> simp_all
  · have h := integral_re (𝕜 := ℂ) hi
    simp only [RCLike.re_to_complex] at h
    simp only [trig_true]
    rw [h, integral_fourier]
    split_ifs <;> simp_all

/-- Orthogonality of the real modes with positive index. -/
lemma integral_trig_mul (c c' : Bool) {n m : ℤ} (hn : 0 < n) (hm : 0 < m) :
    ∫ t : AddCircle T, trig c n t * trig c' m t ∂AddCircle.haarAddCircle =
      if c = c' ∧ n = m then 1 / 2 else 0 := by
  have hlin : ∀ (c₀ : Bool) (x y : ℝ), ∫ t : AddCircle T,
      (x * trig c₀ (n + m) t + y * trig c₀ (n - m) t) ∂AddCircle.haarAddCircle =
        if c₀ = true ∧ n = m then y else 0 := by
    intro c₀ x y
    rw [integral_add (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_trig, integral_trig,
      ite_eq_right (by omega : ¬(c₀ = true ∧ n + m = 0))]
    simp only [sub_eq_zero]
    split_ifs <;> simp
  have hp : ∀ t : AddCircle T, (fourier (n + m) t : ℂ) = fourier n t * fourier m t :=
    fun t => fourier_add
  have hq : ∀ t : AddCircle T, (fourier (n - m) t : ℂ) = fourier n t * conj (fourier m t : ℂ) :=
    fun t => by rw [sub_eq_add_neg, fourier_add, fourier_neg]
  cases c <;> cases c'
  · have h : ∀ t : AddCircle T, trig false n t * trig false m t =
        -(1 / 2) * trig true (n + m) t + 1 / 2 * trig true (n - m) t := by
      intro t
      simp only [trig_true, trig_false, hp, hq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp only [h, hlin, true_and]
  · have h : ∀ t : AddCircle T, trig false n t * trig true m t =
        1 / 2 * trig false (n + m) t + 1 / 2 * trig false (n - m) t := by
      intro t
      simp only [trig_true, trig_false, hp, hq, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    simp only [h, hlin]
  · have h : ∀ t : AddCircle T, trig true n t * trig false m t =
        1 / 2 * trig false (n + m) t + -(1 / 2) * trig false (n - m) t := by
      intro t
      simp only [trig_true, trig_false, hp, hq, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    simp only [h, hlin]
    simp
  · have h : ∀ t : AddCircle T, trig true n t * trig true m t =
        1 / 2 * trig true (n + m) t + 1 / 2 * trig true (n - m) t := by
      intro t
      simp only [trig_true, hp, hq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp only [h, hlin, true_and]

/-- Real and imaginary part of a Matsubara coefficient. -/
lemma matsubaraCoeff_eq_trig {f : AddCircle T → ℝ} (hf : Integrable f AddCircle.haarAddCircle)
    (n : ℤ) :
    matsubaraCoeff f n = ((∫ t, f t * trig true n t ∂AddCircle.haarAddCircle : ℝ) : ℂ) +
      ((∫ t, f t * trig false n t ∂AddCircle.haarAddCircle : ℝ) : ℂ) * Complex.I := by
  have hi : ∀ c, Integrable (fun t => f t * trig c n t) AddCircle.haarAddCircle := by
    intro c
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (trig (T := T) c n).continuous.continuousOn
    exact hf.mul_bdd (c := C) (trig c n).continuous.aestronglyMeasurable
      (ae_of_all _ fun t => hC t (Set.mem_univ t))
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add (hi true).ofReal ((hi false).ofReal.mul_const _)]
  unfold matsubaraCoeff
  congr 1
  ext t
  rw [trig_true, trig_false]
  conv_lhs => rw [← Complex.re_add_im (fourier n t : ℂ)]
  push_cast
  ring

lemma norm_sq_matsubaraCoeff {f : AddCircle T → ℝ} (hf : Integrable f AddCircle.haarAddCircle)
    (n : ℤ) :
    ‖matsubaraCoeff f n‖ ^ 2 = (∫ t, f t * trig true n t ∂AddCircle.haarAddCircle) ^ 2 +
      (∫ t, f t * trig false n t ∂AddCircle.haarAddCircle) ^ 2 := by
  rw [matsubaraCoeff_eq_trig hf, Complex.sq_norm, Complex.normSq_add_mul_I]

lemma norm_matsubaraCoeff_neg (f : AddCircle T → ℝ) (n : ℤ) :
    ‖matsubaraCoeff f (-n)‖ = ‖matsubaraCoeff f n‖ := by
  have h : matsubaraCoeff f (-n) = conj (matsubaraCoeff f n) := by
    unfold matsubaraCoeff
    rw [← integral_conj]
    congr 1
    ext t
    rw [fourier_neg, map_mul, Complex.conj_ofReal]
  rw [h, RCLike.norm_conj]

/-- The Matsubara coefficients of a square integrable function are square summable. -/
lemma summable_sq_matsubaraCoeff {f : AddCircle T → ℝ}
    (hf : MemLp f 2 (AddCircle.haarAddCircle : Measure (AddCircle T))) :
    Summable fun n : ℤ => ‖matsubaraCoeff f n‖ ^ 2 := by
  have hfc : MemLp (fun t => ((f t : ℝ) : ℂ)) 2
    (AddCircle.haarAddCircle : Measure (AddCircle T)) := hf.ofReal
  have h := (hasSum_sq_fourierCoeff (hfc.toLp _)).summable
  rw [fourierCoeff_congr_ae hfc.coeFn_toLp] at h
  refine ((Equiv.neg ℤ).summable_iff.mpr h).congr fun n => ?_
  simp only [Function.comp, Equiv.neg_apply, matsubaraCoeff_eq_fourierCoeff]

/-- Matsubara coefficients of a real mode. -/
lemma matsubaraCoeff_trig (c : Bool) (n m : ℤ) :
    matsubaraCoeff (trig (T := T) c n) m = if c = true
      then ((if m = -n then 1 else 0) + (if m = n then 1 else 0)) / 2
      else ((if m = n then 1 else 0) - (if m = -n then 1 else 0)) * Complex.I / 2 := by
  have hlin : ∀ x y : ℂ, ∫ t : AddCircle T, (x * fourier (m + n) t + y * fourier (m - n) t)
      ∂AddCircle.haarAddCircle = x * (if m = -n then 1 else 0) + y * (if m = n then 1 else 0) := by
    intro x y
    rw [integral_add (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_fourier, integral_fourier]
    simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hp : ∀ t : AddCircle T, (fourier (m + n) t : ℂ) = fourier m t * fourier n t :=
    fun t => fourier_add
  have hq : ∀ t : AddCircle T, (fourier (m - n) t : ℂ) = fourier m t * conj (fourier n t : ℂ) :=
    fun t => by rw [sub_eq_add_neg, fourier_add, fourier_neg]
  unfold matsubaraCoeff
  cases c
  · have h : ∀ t : AddCircle T, (fourier m t : ℂ) * (trig false n t : ℂ) =
        -(Complex.I / 2) * fourier (m + n) t + Complex.I / 2 * fourier (m - n) t := by
      intro t
      rw [trig_false, hp, hq, Complex.im_eq_sub_conj]
      field_simp
      rw [Complex.I_sq]
      ring
    simp only [h, hlin]
    simp only [Bool.false_eq_true, ite_false]
    ring
  · have h : ∀ t : AddCircle T, (fourier m t : ℂ) * (trig true n t : ℂ) =
        1 / 2 * fourier (m + n) t + 1 / 2 * fourier (m - n) t := by
      intro t
      rw [trig_true, hp, hq, Complex.re_eq_add_conj]
      ring
    simp only [h, hlin]
    simp only [ite_true]
    ring

/-- The real modes are eigenfunctions of the kernel of an even weight. -/
lemma kern_trig {b : ℤ → ℝ} (hb : ∀ n, b (-n) = b n) (c : Bool) {n : ℤ} (hn : 0 < n)
    (t : AddCircle T) : kern b (trig c n) t = b n * trig c n t := by
  unfold kern
  have hne : n ≠ -n := by omega
  have hne' : -n ≠ n := by omega
  rw [tsum_eq_sum (s := {n, -n})]
  · rw [Finset.sum_pair hne, hb, fourier_neg]
    cases c
    · simp only [matsubaraCoeff_trig, hne, hne', ite_true, ite_false, trig_false,
        Bool.false_eq_true]
      simp [Complex.conj_ofNat]
      ring
    · simp only [matsubaraCoeff_trig, hne, hne', ite_true, ite_false, trig_true]
      simp
      ring
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp only [matsubaraCoeff_trig, hm.1, hm.2, ite_false]
    simp

/-- A summable even family that vanishes at zero, summed over the positive integers. -/
lemma hasSum_half {c : ℤ → ℝ} (hc : Summable c) (he : ∀ n, c (-n) = c n) (h0 : c 0 = 0) :
    HasSum (fun j : ℕ => c ((j : ℤ) + 1)) (1 / 2 * ∑' n, c n) := by
  have h1 : Summable fun j : ℕ => c ((j : ℤ) + 1) :=
    hc.comp_injective (i := fun j : ℕ => (j : ℤ) + 1) fun x y h => by simpa using h
  have h2 : HasSum (fun j : ℕ => c (-((j : ℤ) + 1))) (∑' j : ℕ, c ((j : ℤ) + 1)) := by
    simpa only [he] using h1.hasSum
  have h3 := HasSum.of_add_one_of_neg_add_one h1.hasSum h2
  rw [h3.tsum_eq, h0]
  convert h1.hasSum using 1
  ring

end Circle

/-! ### Quadratic damping of independent Gaussian coordinates -/

/-- Completing the square for one centered Gaussian coordinate. -/
lemma gaussian_damped (s : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    ∫ x, Real.exp (a * x - b / 2 * x ^ 2) ∂gaussianReal 0 s =
      Real.exp (a ^ 2 * (s / (1 + b * s)) / 2) *
        ∫ x, Real.exp (0 * x - b / 2 * x ^ 2) ∂gaussianReal 0 s := by
  by_cases hs : s = 0
  · subst hs
    simp [gaussianReal_zero_var]
  have hs0 : (0 : ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs
  have h1 : (0 : ℝ) < 1 + b * s := by positivity
  rw [integral_gaussianReal_eq_integral_smul hs, integral_gaussianReal_eq_integral_smul hs,
    ← integral_const_mul,
    ← integral_add_right_eq_self (μ := volume) (fun x : ℝ =>
      Real.exp (a ^ 2 * (s / (1 + b * s)) / 2) *
        (gaussianPDFReal 0 s x • Real.exp (0 * x - b / 2 * x ^ 2))) (-(a * s / (1 + b * s)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal, smul_eq_mul, sub_zero]
  have key : Real.exp (-x ^ 2 / (2 * s)) * Real.exp (a * x - b / 2 * x ^ 2) =
      Real.exp (a ^ 2 * (s / (1 + b * s)) / 2) *
        (Real.exp (-(x + -(a * s / (1 + b * s))) ^ 2 / (2 * s)) *
          Real.exp (0 * (x + -(a * s / (1 + b * s))) -
            b / 2 * (x + -(a * s / (1 + b * s))) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  linear_combination (√(2 * Real.pi * s))⁻¹ * key

/-- Quadratic damping of finitely many coordinates `X_i` that are independent of each other and of
`G - ∑ a_i X_i`. -/
theorem damped_exp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Ω → ℝ} {X : ι → Ω → ℝ} (hG : Measurable G)
    (hX : ∀ i, Measurable (X i)) {a : ι → ℝ} {s : ι → ℝ≥0}
    (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 (s i))
    (hind : iIndepFun (fun (o : Option ι) w =>
      o.elim (G w - ∑ i, a i * X i w) fun i => X i w) μ)
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) :
    ∫ w, Real.exp (G w - ∑ i, b i / 2 * X i w ^ 2) ∂μ =
      (∫ w, Real.exp (-∑ i, b i / 2 * X i w ^ 2) ∂μ) * ((∫ w, Real.exp (G w) ∂μ) *
        Real.exp (∑ i, a i ^ 2 * (s i / (1 + b i * s i)) / 2 - ∑ i, a i ^ 2 * s i / 2)) := by
  set R : Ω → ℝ := fun w => G w - ∑ i, a i * X i w with hR
  have hRm : Measurable R := hG.sub (Finset.measurable_fun_sum _ fun i _ => (hX i).const_mul _)
  have key : ∀ (r : ℝ) (α b' : ι → ℝ),
      ∫ w, Real.exp (r * R w + ∑ i, (α i * X i w - b' i / 2 * X i w ^ 2)) ∂μ =
        (∫ w, Real.exp (r * R w) ∂μ) *
          ∏ i, ∫ x, Real.exp (α i * x - b' i / 2 * x ^ 2) ∂gaussianReal 0 (s i) := by
    intro r α b'
    have hc : ∀ i, Continuous fun x : ℝ => Real.exp (α i * x - b' i / 2 * x ^ 2) :=
      fun i => by fun_prop
    have hc0 : Continuous fun x : ℝ => Real.exp (r * x) := by fun_prop
    have h := hind.integral_fun_prod_comp
      (f := fun o x => o.elim (Real.exp (r * x)) fun i => Real.exp (α i * x - b' i / 2 * x ^ 2))
      (fun o => by cases o with
        | none => exact hRm.aemeasurable
        | some i => exact (hX i).aemeasurable)
      (fun o => by cases o with
        | none => exact hc0.aestronglyMeasurable
        | some i => exact (hc i).aestronglyMeasurable)
    simp only [Fintype.prod_option, Option.elim_none, Option.elim_some] at h
    simp only [Real.exp_add, Real.exp_sum]
    rw [h]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hlaw i, integral_map (hX i).aemeasurable (hc i).aestronglyMeasurable]
  have h1 := key 1 a b
  have h2 := key 0 (fun _ => 0) b
  have h3 := key 1 a (fun _ => 0)
  have e1 : ∀ w, 1 * R w + ∑ i, (a i * X i w - b i / 2 * X i w ^ 2) =
      G w - ∑ i, b i / 2 * X i w ^ 2 := by
    intro w
    rw [Finset.sum_sub_distrib, hR]
    ring
  have e2 : ∀ w, 0 * R w + ∑ i, (0 * X i w - b i / 2 * X i w ^ 2) =
      -∑ i, b i / 2 * X i w ^ 2 := by
    intro w
    simp only [zero_mul, zero_add, zero_sub, Finset.sum_neg_distrib]
  have e3 : ∀ w, 1 * R w + ∑ i, (a i * X i w - 0 / 2 * X i w ^ 2) = G w := by
    intro w
    simp only [zero_div, zero_mul, sub_zero, hR]
    ring
  simp only [e1] at h1
  simp only [e2] at h2
  have h5 : ∫ w, Real.exp (0 * R w) ∂μ = 1 := by simp
  rw [h5, one_mul] at h2
  simp only [e3] at h3
  have h4 : ∀ i, ∫ x, Real.exp (a i * x - 0 / 2 * x ^ 2) ∂gaussianReal 0 (s i) =
      Real.exp (a i ^ 2 * s i / 2) := by
    intro i
    rw [gaussian_damped (s i) le_rfl (a i)]
    simp
  simp only [h4] at h3
  rw [h1, h2, h3]
  simp only [gaussian_damped (s _) (hb _) (a _), Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [Real.exp_sub]
  have hne := (Real.exp_pos (∑ i, a i ^ 2 * s i / 2)).ne'
  field_simp
  ring_nf

/-! ### Smeared cavity loops -/

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- The smeared coordinate `∑_k ∫ q_k G_k` of a cavity loop, linear in the test functions. -/
noncomputable def smear (Q : S.CavityLoops β hbar) (w : Q.Ω) :
    (Fin S.M → C(AddCircle (β * hbar), ℝ)) →ₗ[ℝ] ℝ where
  toFun G := ∑ k, ∫ t, Q.path k w t * G k t ∂AddCircle.haarAddCircle
  map_add' G H := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_add (integrable_path_mul Q k w (G k).continuous)
      (integrable_path_mul Q k w (H k).continuous)]
    congr 1
    ext t
    simp only [Pi.add_apply, ContinuousMap.add_apply]
    ring
  map_smul' r G := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    congr 1
    ext t
    simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring

lemma smear_apply (Q : S.CavityLoops β hbar) (w : Q.Ω)
    (G : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    smear Q w G = ∑ k, ∫ t, Q.path k w t * G k t ∂AddCircle.haarAddCircle := rfl

lemma smear_single (Q : S.CavityLoops β hbar) (w : Q.Ω) (k : Fin S.M)
    (f : C(AddCircle (β * hbar), ℝ)) :
    smear Q w (Pi.single k f) = ∫ t, Q.path k w t * f t ∂AddCircle.haarAddCircle := by
  rw [smear_apply, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · simp

lemma measurable_smear (Q : S.CavityLoops β hbar) (G : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    Measurable fun w => smear Q w G := by
  simp only [smear_apply]
  exact Finset.measurable_fun_sum _ fun k _ => measurable_smeared Q k (G k)

lemma hasGaussianLaw_smear (Q : S.CavityLoops β hbar)
    (G : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    HasGaussianLaw (fun w => smear Q w G) Q.law := by
  have h : ∀ k, HasGaussianLaw
      (fun w => ∫ t, Q.path k w t * G k t ∂AddCircle.haarAddCircle) Q.law := fun k =>
    ⟨(measurable_smeared Q k (G k)).aemeasurable, by rw [Q.gaussian]; infer_instance⟩
  exact ((Q.indep G).hasGaussianLaw h).fun_sum

lemma integral_smear (Q : S.CavityLoops β hbar) (G : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    ∫ w, smear Q w G ∂Q.law = 0 := by
  simp only [smear_apply]
  have h : ∀ k, HasGaussianLaw
      (fun w => ∫ t, Q.path k w t * G k t ∂AddCircle.haarAddCircle) Q.law := fun k =>
    ⟨(measurable_smeared Q k (G k)).aemeasurable, by rw [Q.gaussian]; infer_instance⟩
  rw [integral_finsetSum _ fun k _ => (h k).memLp_two.integrable (by norm_num)]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h2 := integral_map (μ := Q.law) (measurable_smeared Q k (G k)).aemeasurable
    (f := fun x : ℝ => x) (by fun_prop)
  rw [← h2, Q.gaussian]
  exact integral_id_gaussianReal

lemma variance_smear (hS : S.IsPhysical) (hβ : 0 < β) (Q : S.CavityLoops β hbar)
    (G : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    Var[fun w => smear Q w G; Q.law] =
      ∑ k, ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (G k) n‖ ^ 2 := by
  have h1 := mgf_gaussianReal
    (⟨(measurable_smear Q G).aemeasurable, (hasGaussianLaw_smear Q G).map_eq_gaussianReal⟩ :
      HasLaw (fun w => smear Q w G) (gaussianReal _ _) Q.law) 1
  rw [integral_smear, Real.coe_toNNReal _ (variance_nonneg _ _)] at h1
  simp only [mgf, one_mul] at h1
  have h2 := (exp_linear hS hβ Q G).2
  simp only [smear_apply] at h1
  rw [h2, Real.exp_eq_exp, ← Finset.sum_div] at h1
  simp only [smear_apply]
  linarith

/-- Covariance of two smeared coordinates. -/
lemma covariance_smear (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (Q : S.CavityLoops β hbar) (G H : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    cov[fun w => smear Q w G, fun w => smear Q w H; Q.law] =
      ∑ k, ∫ t, G k t * kern (cavVar S β hbar k) (H k) t ∂AddCircle.haarAddCircle := by
  have h1 := variance_fun_add (hasGaussianLaw_smear Q G).memLp_two
    (hasGaussianLaw_smear Q H).memLp_two
  simp only [← map_add] at h1
  rw [variance_smear hS hβ, variance_smear hS hβ, variance_smear hS hβ] at h1
  have h2 : ∀ k, ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff ((G + H) k) n‖ ^ 2 =
      ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (G k) n‖ ^ 2 +
        2 * (∫ t, G k t * kern (cavVar S β hbar k) (H k) t ∂AddCircle.haarAddCircle) +
        ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (H k) n‖ ^ 2 := by
    intro k
    have h3 := quad_add (summable_cavVar (β := β) (hbar := hbar) hS hβ hħ k)
      (cavVar_nonneg hS hβ k) (H k).continuous (G k).continuous 1
    simp only [one_mul, one_pow, mul_one] at h3
    exact h3
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

omit [Fact (0 < β * hbar)] in
lemma cavVar_neg (k : Fin S.M) (n : ℤ) : cavVar S β hbar k (-n) = cavVar S β hbar k n := by
  have h : matsubaraFreq β hbar (-n) = -matsubaraFreq β hbar n := by
    unfold matsubaraFreq
    push_cast
    ring
  unfold cavVar
  rw [h, neg_sq, abs_neg]

/-- Covariance of a smeared coordinate with one real mode. -/
lemma covariance_smear_single (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (Q : S.CavityLoops β hbar) (G : Fin S.M → C(AddCircle (β * hbar), ℝ)) (k : Fin S.M)
    (c : Bool) {n : ℤ} (hn : 0 < n) :
    cov[fun w => smear Q w G, fun w => smear Q w (Pi.single k (trig c n)); Q.law] =
      cavVar S β hbar k n * ∫ t, G k t * trig c n t ∂AddCircle.haarAddCircle := by
  rw [covariance_smear hS hβ hħ, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, ← integral_const_mul]
    congr 1
    ext t
    rw [kern_trig (cavVar_neg k) c hn]
    ring
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp [kern, matsubaraCoeff]
  · simp

/-- A smeared Gaussian family is jointly Gaussian. -/
lemma hasGaussianLaw_smear_family (Q : S.CavityLoops β hbar) {ι : Type*} [Fintype ι]
    (G : ι → Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    HasGaussianLaw (fun w i => smear Q w (G i)) Q.law := by
  classical
  have hm : Measurable fun w (i : ι) => smear Q w (G i) :=
    Measurable.of_eval fun i => measurable_smear Q (G i)
  refine ⟨hm.aemeasurable, isGaussian_of_isGaussian_map fun L => ?_⟩
  rw [Measure.map_map L.continuous.measurable hm]
  have hL : ∀ (i : ι) (r : ℝ), L (Pi.single i r) = L (Pi.single i 1) * r := by
    intro i r
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h : (L ∘ fun w (i : ι) => smear Q w (G i)) =
      fun w => smear Q w (∑ i, L (Pi.single i 1) • G i) := by
    ext w
    rw [map_sum]
    simp only [Function.comp, map_smul, smul_eq_mul]
    conv_lhs => rw [← Finset.univ_sum_single (fun i => smear Q w (G i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => hL i _
  rw [h]
  exact (hasGaussianLaw_smear Q _).isGaussian_map

/-! ### Finitely many modes -/

/-- Reduction `v - v / (1 + b v)` of the variance `v` of a Matsubara component by the weight `b`. -/
noncomputable def varDrop (S : PFSystem) (β hbar : ℝ) (b : Fin S.M → ℤ → ℝ) (k : Fin S.M)
    (n : ℤ) : ℝ :=
  cavVar S β hbar k n - cavVar S β hbar k n / (1 + b k n * cavVar S β hbar k n)

/-- Sum over the real modes with index `1, …, K` in terms of Matsubara components. -/
lemma sum_modes (K : ℕ) (φ : Fin S.M → ℤ → ℝ) {f : Fin S.M → AddCircle (β * hbar) → ℝ}
    (hf : ∀ k, Integrable (f k) AddCircle.haarAddCircle) :
    ∑ i : Fin S.M × Bool × Fin K, φ i.1 (((i.2.2 : ℕ) : ℤ) + 1) *
        (∫ t, f i.1 t * trig i.2.1 (((i.2.2 : ℕ) : ℤ) + 1) t ∂AddCircle.haarAddCircle) ^ 2 =
      ∑ k, ∑ j ∈ Finset.range K, φ k ((j : ℤ) + 1) * ‖matsubaraCoeff (f k) ((j : ℤ) + 1)‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => φ k ((j : ℤ) + 1) * ‖matsubaraCoeff (f k) ((j : ℤ) + 1)‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sq_matsubaraCoeff (hf k)]
  ring

/-- The exponential moment with the weight of the modes `1 ≤ |n| ≤ K`. -/
lemma finite_mgf (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) (Q : S.CavityLoops β hbar)
    {b : Fin S.M → ℤ → ℝ} (hb0 : ∀ k n, 0 ≤ b k n) (g : Fin S.M → C(AddCircle (β * hbar), ℝ))
    (K : ℕ) :
    ∫ w, Real.exp (smear Q w g - ∑ k, ∑ j ∈ Finset.range K,
        b k ((j : ℤ) + 1) * ‖matsubaraCoeff (Q.path k w) ((j : ℤ) + 1)‖ ^ 2) ∂Q.law =
      (∫ w, Real.exp (-∑ k, ∑ j ∈ Finset.range K,
        b k ((j : ℤ) + 1) * ‖matsubaraCoeff (Q.path k w) ((j : ℤ) + 1)‖ ^ 2) ∂Q.law) *
        Real.exp (1 / 2 * ∑ k, ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (g k) n‖ ^ 2 -
          ∑ k, ∑ j ∈ Finset.range K,
            varDrop S β hbar b k ((j : ℤ) + 1) * ‖matsubaraCoeff (g k) ((j : ℤ) + 1)‖ ^ 2) := by
  classical
  let ν : Fin S.M × Bool × Fin K → ℤ := fun i => ((i.2.2 : ℕ) : ℤ) + 1
  let e : Fin S.M × Bool × Fin K → Fin S.M → C(AddCircle (β * hbar), ℝ) :=
    fun i => Pi.single i.1 (trig i.2.1 (ν i))
  let γ : Fin S.M × Bool × Fin K → ℝ :=
    fun i => ∫ t, g i.1 t * trig i.2.1 (ν i) t ∂AddCircle.haarAddCircle
  have hν : ∀ i, 0 < ν i := fun i => by simp only [ν]; omega
  have hv0 : ∀ i, 0 ≤ cavVar S β hbar i.1 (ν i) := fun i => cavVar_nonneg hS hβ _ _
  let s : Fin S.M × Bool × Fin K → ℝ≥0 := fun i => Real.toNNReal (cavVar S β hbar i.1 (ν i) / 2)
  have hs : ∀ i, (s i : ℝ) = cavVar S β hbar i.1 (ν i) / 2 := fun i =>
    Real.coe_toNNReal _ (div_nonneg (hv0 i) (by norm_num))
  have hcov : ∀ G i, cov[fun w => smear Q w G, fun w => smear Q w (e i); Q.law] =
      cavVar S β hbar i.1 (ν i) *
        ∫ t, G i.1 t * trig i.2.1 (ν i) t ∂AddCircle.haarAddCircle := fun G i =>
    covariance_smear_single hS hβ hħ Q G i.1 i.2.1 (hν i)
  have hpair : ∀ i j, ∫ t, e i j.1 t * trig j.2.1 (ν j) t ∂AddCircle.haarAddCircle =
      if i = j then 1 / 2 else 0 := by
    rintro ⟨k, c, m⟩ ⟨k', c', m'⟩
    simp only [e]
    by_cases hk : k = k'
    · subst hk
      rw [Pi.single_eq_same, integral_trig_mul c c' (hν _) (hν _)]
      refine if_congr ?_ rfl rfl
      simp only [ν, Prod.mk.injEq, true_and, Fin.ext_iff]
      refine and_congr_right fun _ => ?_
      omega
    · rw [Pi.single_eq_of_ne (Ne.symm hk)]
      simp [hk]
  have hlaw : ∀ i, Q.law.map (fun w => smear Q w (e i)) = gaussianReal 0 (s i) := by
    intro i
    rw [(hasGaussianLaw_smear Q (e i)).map_eq_gaussianReal, integral_smear,
      ← covariance_self (measurable_smear Q (e i)).aemeasurable, hcov, hpair]
    simp only [ite_true, s]
    congr 2
    ring
  have hcross : ∀ j, ∫ t, (g - ∑ i, (2 * γ i) • e i) j.1 t * trig j.2.1 (ν j) t
      ∂AddCircle.haarAddCircle = 0 := by
    intro j
    have h : ∀ t, (g - ∑ i, (2 * γ i) • e i) j.1 t * trig j.2.1 (ν j) t =
        g j.1 t * trig j.2.1 (ν j) t -
          ∑ i, 2 * γ i * (e i j.1 t * trig j.2.1 (ν j) t) := by
      intro t
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, ContinuousMap.sub_apply,
        ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, sub_mul, Finset.sum_mul,
        mul_assoc]
    simp only [h]
    rw [integral_sub (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop)),
      integral_finsetSum _ fun i _ => integrable_circle (by fun_prop)]
    simp only [integral_const_mul, hpair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simp only [γ]
    ring
  have hind : iIndepFun (fun (o : Option (Fin S.M × Bool × Fin K)) w =>
      o.elim (smear Q w g - ∑ i, 2 * γ i * smear Q w (e i)) fun i => smear Q w (e i)) Q.law := by
    have heq : (fun (o : Option (Fin S.M × Bool × Fin K)) w =>
        o.elim (smear Q w g - ∑ i, 2 * γ i * smear Q w (e i)) fun i => smear Q w (e i)) =
        fun o w => smear Q w (o.elim (g - ∑ i, (2 * γ i) • e i) e) := by
      funext o w
      cases o
      · simp only [Option.elim_none, map_sub, map_sum, map_smul, smul_eq_mul]
      · rfl
    rw [heq]
    refine (hasGaussianLaw_smear_family Q _).iIndepFun_of_covariance_eq_zero fun o o' hne => ?_
    rcases o with _ | i <;> rcases o' with _ | j
    · exact absurd rfl hne
    · exact (hcov _ j).trans (by rw [Option.elim_none, hcross, mul_zero])
    · rw [covariance_comm]
      exact (hcov _ i).trans (by rw [Option.elim_none, hcross, mul_zero])
    · refine (hcov _ j).trans ?_
      rw [Option.elim_some, hpair, ite_eq_right fun h => hne (congrArg some h), mul_zero]
  have hD := damped_exp (measurable_smear Q g) (fun i => measurable_smear Q (e i)) hlaw hind
    (b := fun i => 2 * b i.1 (ν i)) fun i => mul_nonneg (by norm_num) (hb0 _ _)
  have hA : ∀ w, ∑ i, 2 * b i.1 (ν i) / 2 * smear Q w (e i) ^ 2 =
      ∑ k, ∑ j ∈ Finset.range K,
        b k ((j : ℤ) + 1) * ‖matsubaraCoeff (Q.path k w) ((j : ℤ) + 1)‖ ^ 2 := by
    intro w
    rw [← sum_modes K b fun k => (Q.memLp_path k w).integrable (by norm_num)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e, smear_single, ν]
    ring
  simp only [hA] at hD
  rw [hD]
  congr 1
  have hE : ∫ w, Real.exp (smear Q w g) ∂Q.law =
      Real.exp (1 / 2 * ∑ k, ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (g k) n‖ ^ 2) := by
    refine (exp_linear hS hβ Q g).2.trans ?_
    rw [← Finset.sum_div]
    congr 1
    ring
  rw [hE, ← Real.exp_add, ← sum_modes K (varDrop S β hbar b) fun k =>
    integrable_circle (g k).continuous, ← Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (0 : ℝ) < 1 + b i.1 (ν i) * cavVar S β hbar i.1 (ν i) := by
    have := mul_nonneg (hb0 i.1 (ν i)) (hv0 i)
    linarith
  have h2 : 1 + 2 * b i.1 (ν i) * (cavVar S β hbar i.1 (ν i) / 2) =
      1 + b i.1 (ν i) * cavVar S β hbar i.1 (ν i) := by ring
  rw [hs, h2]
  simp only [varDrop, γ, ν]
  ring

/-! ### All modes -/

/-- `A(q) = ½ ∑_k ∑_n b_k(n) |q_k^{(n)}|²`. -/
noncomputable def pathAction (Q : S.CavityLoops β hbar) (b : Fin S.M → ℤ → ℝ) (w : Q.Ω) : ℝ :=
  1 / 2 * ∑ k, ∑' n : ℤ, b k n * ‖matsubaraCoeff (Q.path k w) n‖ ^ 2

/-- Convergence of the sums over the modes `1 ≤ |n| ≤ K`. -/
lemma tendsto_modes {φ : Fin S.M → ℤ → ℝ} {f : Fin S.M → AddCircle (β * hbar) → ℝ}
    (hs : ∀ k, Summable fun n => φ k n * ‖matsubaraCoeff (f k) n‖ ^ 2)
    (he : ∀ k n, φ k (-n) = φ k n) (h0 : ∀ k, φ k 0 = 0) :
    Tendsto (fun K => ∑ k, ∑ j ∈ Finset.range K,
        φ k ((j : ℤ) + 1) * ‖matsubaraCoeff (f k) ((j : ℤ) + 1)‖ ^ 2) atTop
      (𝓝 (1 / 2 * ∑ k, ∑' n, φ k n * ‖matsubaraCoeff (f k) n‖ ^ 2)) := by
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (hasSum_half (hs k) (fun n => by rw [he, norm_matsubaraCoeff_neg])
    (by rw [h0, zero_mul])).tendsto_sum_nat

lemma measurable_modes (Q : S.CavityLoops β hbar) (b : Fin S.M → ℤ → ℝ) (K : ℕ) :
    Measurable fun w => ∑ k, ∑ j ∈ Finset.range K,
      b k ((j : ℤ) + 1) * ‖matsubaraCoeff (Q.path k w) ((j : ℤ) + 1)‖ ^ 2 := by
  refine Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun j _ => ?_
  have h : ∀ w, ‖matsubaraCoeff (Q.path k w) ((j : ℤ) + 1)‖ ^ 2 =
      (∫ t, Q.path k w t * trig true ((j : ℤ) + 1) t ∂AddCircle.haarAddCircle) ^ 2 +
        (∫ t, Q.path k w t * trig false ((j : ℤ) + 1) t ∂AddCircle.haarAddCircle) ^ 2 :=
    fun w => norm_sq_matsubaraCoeff ((Q.memLp_path k w).integrable (by norm_num)) _
  simp only [h]
  exact (((measurable_smeared Q k _).pow_const 2).add
    ((measurable_smeared Q k _).pow_const 2)).const_mul _

/-- **Exponential moments of the free cavity loops with a quadratic weight.** For weights `b_k(n) ≥ 0`
that are even in `n`, bounded for each `k` and zero at `n = 0`,
`E[exp(∑_k ∫ q_k g_k - A(q))] = E[e^{-A}] exp(½ ∑_k ∑_n v_k(n) / (1 + b_k(n) v_k(n)) |g_k^{(n)}|²)`,
where `v_k(n)` is the variance of the Matsubara component `n` of the free loops. -/
theorem weighted_mgf (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) (Q : S.CavityLoops β hbar)
    {b : Fin S.M → ℤ → ℝ} (hb0 : ∀ k n, 0 ≤ b k n) (hbz : ∀ k, b k 0 = 0)
    (hbe : ∀ k n, b k (-n) = b k n) (hbd : ∀ k, ∃ B : ℝ, ∀ n, b k n ≤ B)
    (g : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    Integrable (fun w => Real.exp ((∑ k, ∫ t, Q.path k w t * g k t ∂AddCircle.haarAddCircle) -
        pathAction Q b w)) Q.law ∧
      ∫ w, Real.exp ((∑ k, ∫ t, Q.path k w t * g k t ∂AddCircle.haarAddCircle) -
          pathAction Q b w) ∂Q.law =
        (∫ w, Real.exp (-pathAction Q b w) ∂Q.law) *
          Real.exp (1 / 2 * ∑ k, ∑' n, cavVar S β hbar k n / (1 + b k n * cavVar S β hbar k n) *
            ‖matsubaraCoeff (g k) n‖ ^ 2) := by
  have hv0 : ∀ k n, 0 ≤ cavVar S β hbar k n := fun k n => cavVar_nonneg hS hβ k n
  have h1 : ∀ k n, 1 ≤ 1 + b k n * cavVar S β hbar k n := fun k n => by
    have := mul_nonneg (hb0 k n) (hv0 k n)
    linarith
  -- the partial sums of the action
  let A : ℕ → Q.Ω → ℝ := fun K w => ∑ k, ∑ j ∈ Finset.range K,
    b k ((j : ℤ) + 1) * ‖matsubaraCoeff (Q.path k w) ((j : ℤ) + 1)‖ ^ 2
  have hAm : ∀ K, Measurable (A K) := fun K => measurable_modes Q b K
  have hA0 : ∀ K w, 0 ≤ A K w := fun K w => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hb0 k _) (sq_nonneg _)
  have hAlim : ∀ w, Tendsto (fun K => A K w) atTop (𝓝 (pathAction Q b w)) := by
    intro w
    refine tendsto_modes (fun k => ?_) hbe hbz
    obtain ⟨B, hB⟩ := hbd k
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (hb0 k n) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right (hB n) (sq_nonneg _))
      ((summable_sq_matsubaraCoeff (Q.memLp_path k w)).mul_left B)
  have hpos : ∀ w, 0 ≤ pathAction Q b w := fun w =>
    ge_of_tendsto' (hAlim w) fun K => hA0 K w
  have hmeas : Measurable (pathAction Q b) :=
    measurable_of_tendsto_metrizable hAm (tendsto_pi_nhds.2 hAlim)
  have hgi : Integrable (fun w => Real.exp (smear Q w g)) Q.law := (exp_linear hS hβ Q g).1
  have hgm := measurable_smear Q g
  -- the two averages
  have hL1 : Tendsto (fun K => ∫ w, Real.exp (smear Q w g - A K w) ∂Q.law) atTop
      (𝓝 (∫ w, Real.exp (smear Q w g - pathAction Q b w) ∂Q.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => Real.exp (smear Q w g))
      (fun K => (hgm.sub (hAm K)).exp.aestronglyMeasurable) hgi
      (fun K => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (sub_le_self _ (hA0 K w))
    · exact (Real.continuous_exp.tendsto _).comp ((hAlim w).const_sub _)
  have hL2 : Tendsto (fun K => ∫ w, Real.exp (-A K w) ∂Q.law) atTop
      (𝓝 (∫ w, Real.exp (-pathAction Q b w) ∂Q.law)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun K => (hAm K).neg.exp.aestronglyMeasurable) (integrable_const _)
      (fun K => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hA0 K w))
    · exact (Real.continuous_exp.tendsto _).comp (hAlim w).neg
  -- the variances
  have hsv : ∀ k, Summable fun n => cavVar S β hbar k n * ‖matsubaraCoeff (g k) n‖ ^ 2 :=
    fun k => summable_quad (summable_cavVar hS hβ hħ k) (hv0 k) (g k)
  have hsr : ∀ k, Summable fun n => cavVar S β hbar k n / (1 + b k n * cavVar S β hbar k n) *
      ‖matsubaraCoeff (g k) n‖ ^ 2 := fun k =>
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (div_nonneg (hv0 k n) (zero_le_one.trans (h1 k n))) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right (div_le_self (hv0 k n) (h1 k n)) (sq_nonneg _)) (hsv k)
  have hsd : ∀ k, HasSum (fun n => varDrop S β hbar b k n * ‖matsubaraCoeff (g k) n‖ ^ 2)
      (∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (g k) n‖ ^ 2 -
        ∑' n, cavVar S β hbar k n / (1 + b k n * cavVar S β hbar k n) *
          ‖matsubaraCoeff (g k) n‖ ^ 2) := fun k =>
    ((hsv k).hasSum.sub (hsr k).hasSum).congr_fun fun n => by
      unfold varDrop
      ring
  have hL3 := tendsto_modes (φ := varDrop S β hbar b) (f := fun k => g k)
    (fun k => (hsd k).summable) (fun k n => by simp only [varDrop, hbe, cavVar_neg])
    (fun k => by simp [varDrop, hbz])
  have hL4 := hL2.mul ((Real.continuous_exp.tendsto _).comp
    (hL3.const_sub (1 / 2 * ∑ k, ∑' n, cavVar S β hbar k n * ‖matsubaraCoeff (g k) n‖ ^ 2)))
  have hfin := tendsto_nhds_unique hL1
    (hL4.congr fun K => (finite_mgf hS hβ hħ Q hb0 g K).symm)
  refine ⟨?_, hfin.trans ?_⟩
  · refine hgi.mono' (hgm.sub hmeas).exp.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (sub_le_self _ (hpos w))
  · congr 2
    simp only [fun k => (hsd k).tsum_eq, Finset.sum_sub_distrib]
    ring

end LoopTilt

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem ProbabilityTheory

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

omit [Fact (0 < β * hbar)] in
/-- The damping term turns the undamped variance `v₀` into the damped one, `v₀ / (1 + b v₀)` with
`b = β |ν_n| γ̂_k(|ν_n|)`. -/
private lemma cavVar_undamped_div (hS : S.IsPhysical) (hβ : 0 < β) (k : Fin S.M) (n : ℤ) :
    LoopAux.cavVar S.undamped β hbar k n /
        (1 + β * (|matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n|) *
          LoopAux.cavVar S.undamped β hbar k n) = LoopAux.cavVar S β hbar k n := by
  have h1 := LoopAux.damping_nonneg (β := β) (hbar := hbar) hS k n
  have h2 := pow_pos (hS.ω_pos k) 2
  have h3 : 0 < matsubaraFreq β hbar n ^ 2 + S.ω k ^ 2 := by positivity
  have h4 := LoopAux.denom_pos (β := β) (hbar := hbar) hS k n
  simp only [LoopAux.cavVar, mul_zero, add_zero]
  have h5 : 0 < 1 + β * (|matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n|) *
      (β * (matsubaraFreq β hbar n ^ 2 + S.ω k ^ 2))⁻¹ := by positivity
  rw [div_eq_iff h5.ne']
  field_simp
  ring

/-- **Exponential moments of the undamped cavity loops with the weight left by the baths.** With
`A(q) = ½ ∑_k ∑_n β |ν_n| γ̂_k(|ν_n|) |q_k^{(n)}|²`, the average of `exp(∑_k ∫ q_k g_k - A(q))` over the
undamped loops is the average of `e^{-A}` times the exponential moment of the damped loops. -/
theorem loop_bath_mgf (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hb : ∀ k, ∃ B : ℝ, ∀ n : ℤ,
      |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| ≤ B)
    (Q₀ : S.undamped.CavityLoops β hbar) (g : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    Integrable (fun v => Real.exp ((∑ k : Fin S.M, ∫ t, Q₀.path k v t * g k t
        ∂AddCircle.haarAddCircle) - 1 / 2 * ∑ k : Fin S.M, ∑' n : ℤ,
          β * (|matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n|) *
            ‖matsubaraCoeff (Q₀.path k v) n‖ ^ 2)) Q₀.law ∧
      ∫ v, Real.exp ((∑ k : Fin S.M, ∫ t, Q₀.path k v t * g k t
        ∂AddCircle.haarAddCircle) - 1 / 2 * ∑ k : Fin S.M, ∑' n : ℤ,
          β * (|matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n|) *
            ‖matsubaraCoeff (Q₀.path k v) n‖ ^ 2) ∂Q₀.law =
        (∫ v, Real.exp (-(1 / 2 * ∑ k : Fin S.M, ∑' n : ℤ,
          β * (|matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n|) *
            ‖matsubaraCoeff (Q₀.path k v) n‖ ^ 2)) ∂Q₀.law) *
          Real.exp (∑ k, (∑' n, LoopAux.cavVar S β hbar k n *
            ‖matsubaraCoeff (g k) n‖ ^ 2) / 2) := by
  have hS₀ : S.undamped.IsPhysical :=
    ⟨hS.mass_pos, hS.ω_pos, hS.lam_nonneg, fun _ _ _ => le_rfl, hS.measurable_V,
      hS.measurable_dip⟩
  have hneg : ∀ n : ℤ, |matsubaraFreq β hbar (-n)| = |matsubaraFreq β hbar n| := fun n => by
    rw [← abs_neg]
    congr 1
    unfold matsubaraFreq
    push_cast
    ring
  obtain ⟨h1, h2⟩ := LoopTilt.weighted_mgf hS₀ hβ hħ Q₀
    (b := fun k n => β * (|matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n|))
    (fun k n => mul_nonneg hβ.le (LoopAux.damping_nonneg hS k n))
    (fun k => by simp [matsubaraFreq]) (fun k n => by simp only [hneg])
    (fun k => (hb k).imp' (fun B => β * B) fun B hB n => mul_le_mul_of_nonneg_left (hB n) hβ.le) g
  refine ⟨h1, h2.trans ?_⟩
  simp only [cavVar_undamped_div hS hβ]
  rw [← Finset.sum_div]
  refine congrArg₂ (· * ·) rfl (congrArg Real.exp ?_)
  ring

end OpticalCavityChemistryParadox
