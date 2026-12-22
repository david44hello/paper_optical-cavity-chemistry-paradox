-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.LoopBath
public import OpticalCavityChemistryParadox.Phys.LoopEquilibrium.Gauss
import OpticalCavityChemistryParadox.Phys.LoopEquilibrium
import OpticalCavityChemistryParadox.Phys.CavityLoopMeasure
import OpticalCavityChemistryParadox.Phys.LoopBathMain
import Mathlib

@[expose] public section

/-! # Explicit baths in continuous imaginary time

Theorem 3.1(b): the average over explicit Caldeira--Leggett baths turns the undamped cavity loops
into the free loops of the damped cavity, whose damping kernel is that of the baths. -/

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter PFSystem ProbabilityTheory

namespace LoopBathAux

/-! ### Laws from exponential moments -/

section Laws

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A random variable with the moment generating function of a centered Gaussian is Gaussian. -/
theorem map_eq_of_exp {X : Ω → ℝ} (hX : Measurable X) {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ∀ t : ℝ, Integrable (fun w => Real.exp (t * X w)) μ ∧
      ∫ w, Real.exp (t * X w) ∂μ = Real.exp (t ^ 2 * σ / 2)) :
    μ.map X = gaussianReal 0 (Real.toNNReal σ) := by
  have h1 : mgf X μ = mgf (id : ℝ → ℝ) (gaussianReal 0 (Real.toNNReal σ)) := by
    rw [mgf_id_gaussianReal]
    ext t
    rw [mgf, (h t).2, Real.coe_toNNReal σ hσ]
    congr 1
    ring
  have h2 := eqOn_complexMGF_of_mgf h1
  have h3 : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall fun t => (h t).1
  have h4 : complexMGF X μ = complexMGF id (gaussianReal 0 (Real.toNNReal σ)) := by
    ext z
    exact h2 (by simp [h3])
  simpa using Measure.ext_of_complexMGF_eq hX.aemeasurable aemeasurable_id h4

/-- Random variables with the joint moment generating function of independent centered Gaussians are
independent centered Gaussians. -/
theorem joint_of_exp {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (h : ∀ s : ι → ℝ, Integrable (fun w => Real.exp (∑ i, s i * X i w)) μ ∧
      ∫ w, Real.exp (∑ i, s i * X i w) ∂μ = Real.exp ((∑ i, s i ^ 2 * σ i) / 2)) :
    (∀ i, μ.map (X i) = gaussianReal 0 (Real.toNNReal (σ i))) ∧ iIndepFun X μ := by
  classical
  have h0 : ∀ s : ι → ℝ, μ.map (fun w => ∑ i, s i * X i w) =
      gaussianReal 0 (Real.toNNReal (∑ i, s i ^ 2 * σ i)) := by
    intro s
    refine map_eq_of_exp (by fun_prop)
      (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hσ i)) fun t => ?_
    have := h fun i => t * s i
    simpa only [mul_assoc, ← Finset.mul_sum, mul_pow] using this
  have h1 : ∀ i, μ.map (X i) = gaussianReal 0 (Real.toNNReal (σ i)) := by
    intro i
    have := h0 (Pi.single i 1)
    simpa [Pi.single_apply, ite_mul, ite_pow] using this
  refine ⟨h1, (iIndepFun_iff_charFun_pi fun i => (hX i).aemeasurable).2 fun t => ?_⟩
  have h2 : charFun (μ.map fun w => WithLp.toLp 2 fun i => X i w) t =
      charFun (μ.map fun w => ∑ i, t i * X i w) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp [PiLp.inner_apply]
  rw [h2, h0]
  simp_rw [h1, charFun_gaussianReal]
  rw [← Complex.exp_sum, Real.coe_toNNReal _
    (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hσ i))]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_one, one_pow,
    mul_one, Finset.sum_neg_distrib, Complex.ofReal_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.coe_toNNReal _ (hσ i)]
  push_cast
  ring

/-- A pointwise limit of centered Gaussians whose variances converge is a centered Gaussian. -/
theorem map_eq_of_tendsto {X : Ω → ℝ} {Xn : ℕ → Ω → ℝ} (hX : Measurable X)
    (hXn : ∀ j, Measurable (Xn j)) {σ : ℝ} {σn : ℕ → ℝ}
    (hlaw : ∀ j, μ.map (Xn j) = gaussianReal 0 (Real.toNNReal (σn j)))
    (hlim : ∀ w, Tendsto (fun j => Xn j w) atTop (𝓝 (X w))) (hs : Tendsto σn atTop (𝓝 σ)) :
    μ.map X = gaussianReal 0 (Real.toNNReal σ) := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have h1 : Tendsto (fun j => charFun (μ.map (Xn j)) u) atTop (𝓝 (charFun (μ.map X) u)) := by
    simp_rw [charFun_apply_real]
    rw [integral_map (by fun_prop) (by fun_prop)]
    have h2 : ∀ j, ∫ x, Complex.exp (u * x * Complex.I) ∂(μ.map (Xn j)) =
        ∫ w, Complex.exp (u * Xn j w * Complex.I) ∂μ := fun j => by
      rw [integral_map (hXn j).aemeasurable (by fun_prop)]
    simp_rw [h2]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun j => ?_)
      (integrable_const _) (fun j => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · have := hXn j
      fun_prop
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · have hc : Continuous fun x : ℝ => Complex.exp (u * x * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp (hlim w)
  have h3 : Tendsto (fun j => charFun (μ.map (Xn j)) u) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal σ)) u)) := by
    simp_rw [hlaw, charFun_gaussianReal]
    have hc : Continuous fun x : ℝ => Complex.exp (u * ((0 : ℝ) : ℂ) * Complex.I -
        ((Real.toNNReal x : ℝ) : ℂ) * u ^ 2 / 2) := by
      have := NNReal.continuous_coe.comp continuous_real_toNNReal
      have h4 := Complex.continuous_ofReal.comp this
      simp only [Function.comp_def] at h4
      fun_prop
    exact (hc.tendsto _).comp hs
  exact tendsto_nhds_unique h1 h3

end Laws

/-! ### Square-integrable test functions on the circle -/

section Circle

variable {T : ℝ} [Fact (0 < T)]

theorem memLp_circle {f : AddCircle T → ℝ} (hf : Continuous f) :
    MemLp f 2 AddCircle.haarAddCircle :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integrable_fourier_mul {f : AddCircle T → ℝ} (hf : MemLp f 2 AddCircle.haarAddCircle)
    (n : ℤ) : Integrable (fun t : AddCircle T => (fourier n t : ℂ) * (f t : ℂ))
      AddCircle.haarAddCircle :=
  (hf.integrable (by norm_num)).ofReal.bdd_mul (c := 1)
    (fourier n).continuous.aestronglyMeasurable
    (ae_of_all _ fun t => (LoopAux.norm_fourier_apply n t).le)

theorem matsubaraCoeff_eq_re_im {f : AddCircle T → ℝ} (hf : MemLp f 2 AddCircle.haarAddCircle)
    (n : ℤ) : matsubaraCoeff f n =
      ((∫ t : AddCircle T, (fourier n t : ℂ).re * f t ∂AddCircle.haarAddCircle : ℝ) : ℂ) +
        ((∫ t : AddCircle T, (fourier n t : ℂ).im * f t ∂AddCircle.haarAddCircle : ℝ) : ℂ) *
          Complex.I := by
  have h := integral_re_add_im (𝕜 := ℂ) (integrable_fourier_mul hf n)
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex,
    Complex.re_mul_ofReal, Complex.im_mul_ofReal] at h
  exact h.symm

theorem memLp_re_fourier (n : ℤ) :
    MemLp (fun t : AddCircle T => (fourier n t : ℂ).re) 2 AddCircle.haarAddCircle :=
  memLp_circle (Complex.continuous_re.comp (fourier n).continuous)

theorem memLp_im_fourier (n : ℤ) :
    MemLp (fun t : AddCircle T => (fourier n t : ℂ).im) 2 AddCircle.haarAddCircle :=
  memLp_circle (Complex.continuous_im.comp (fourier n).continuous)

/-- Parseval for square-integrable real functions. -/
theorem parseval_memLp {f : AddCircle T → ℝ} (hf : MemLp f 2 AddCircle.haarAddCircle) :
    HasSum (fun n : ℤ => ‖matsubaraCoeff f n‖ ^ 2) (∫ t, f t ^ 2 ∂AddCircle.haarAddCircle) := by
  have hF : MemLp (fun t => (f t : ℂ)) 2 AddCircle.haarAddCircle := hf.ofReal
  have h := hasSum_sq_fourierCoeff hF.toLp
  have h2 : ∫ t, ‖(hF.toLp _) t‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ t, f t ^ 2 ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with t ht
    rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h2] at h
  refine ((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun fun n => ?_
  simp only [Function.comp, Equiv.neg_apply]
  rw [fourierCoeff_congr_ae hF.coeFn_toLp, LoopAux.matsubaraCoeff_eq_fourierCoeff]

/-- Continuous functions approximate a square-integrable one weakly, with convergence of all
summable diagonal quadratic forms in the Matsubara coefficients. -/
theorem exists_approx {f : AddCircle T → ℝ} (hf : MemLp f 2 AddCircle.haarAddCircle) :
    ∃ F : ℕ → C(AddCircle T, ℝ),
      (∀ a : AddCircle T → ℝ, MemLp a 2 AddCircle.haarAddCircle →
        Tendsto (fun j => ∫ t, a t * F j t ∂AddCircle.haarAddCircle) atTop
          (𝓝 (∫ t, a t * f t ∂AddCircle.haarAddCircle))) ∧
      ∀ v : ℤ → ℝ, Summable v → (∀ n, 0 ≤ v n) →
        Tendsto (fun j => ∑' n, v n * ‖matsubaraCoeff (F j) n‖ ^ 2) atTop
          (𝓝 (∑' n, v n * ‖matsubaraCoeff f n‖ ^ 2)) := by
  have hinner : ∀ {a g : AddCircle T → ℝ} (ha : MemLp a 2 AddCircle.haarAddCircle)
      (hg : MemLp g 2 AddCircle.haarAddCircle),
      inner ℝ ha.toLp hg.toLp = ∫ t, a t * g t ∂AddCircle.haarAddCircle := by
    intro a g ha hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have hd := ContinuousMap.toLp_denseRange ℝ (AddCircle.haarAddCircle : Measure (AddCircle T)) ℝ
    (p := 2) (by norm_num)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hd hf.toLp)
  choose F hF using hu
  have hFu : ∀ j, u j = (memLp_circle (F j).continuous).toLp := by
    intro j
    rw [← hF j]
    refine Lp.ext ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
      (AddCircle.haarAddCircle : Measure (AddCircle T)) (F j),
      (memLp_circle (F j).continuous).coeFn_toLp] with t h1 h2
    rw [h1, h2]
  have hweak : ∀ a : AddCircle T → ℝ, MemLp a 2 AddCircle.haarAddCircle →
      Tendsto (fun j => ∫ t, a t * F j t ∂AddCircle.haarAddCircle) atTop
        (𝓝 (∫ t, a t * f t ∂AddCircle.haarAddCircle)) := by
    intro a ha
    have h1 : Tendsto (fun j => inner ℝ ha.toLp (u j)) atTop (𝓝 (inner ℝ ha.toLp hf.toLp)) :=
      tendsto_const_nhds.inner hlim
    simp_rw [hFu, hinner] at h1
    exact h1
  refine ⟨F, hweak, fun v hv hv0 => ?_⟩
  obtain ⟨C, hC⟩ := hlim.norm.bddAbove_range
  have hC' : ∀ j, ‖u j‖ ≤ C := fun j => hC ⟨j, rfl⟩
  have hbound : ∀ j n, ‖matsubaraCoeff (F j) n‖ ^ 2 ≤ C ^ 2 := by
    intro j n
    refine (le_hasSum (LoopAux.parseval (F j) (F j).continuous) n fun m _ => sq_nonneg _).trans ?_
    have h1 : ∫ t, F j t ^ 2 ∂AddCircle.haarAddCircle = ‖u j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hFu, hinner]
      simp only [sq]
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC' j) 2
  have hcoeff : ∀ n, Tendsto (fun j => matsubaraCoeff (F j) n) atTop
      (𝓝 (matsubaraCoeff f n)) := by
    intro n
    simp_rw [matsubaraCoeff_eq_re_im hf, fun j => matsubaraCoeff_eq_re_im
      (memLp_circle (F j).continuous)]
    exact ((Complex.continuous_ofReal.tendsto _).comp (hweak _ (memLp_re_fourier n))).add
      (((Complex.continuous_ofReal.tendsto _).comp (hweak _ (memLp_im_fourier n))).mul_const _)
  refine tendsto_tsum_of_dominated_convergence (hv.mul_right (C ^ 2)) (fun n => ?_)
    (Eventually.of_forall fun j n => ?_)
  · exact ((hcoeff n).norm.pow 2).const_mul _
  · rw [Real.norm_of_nonneg (mul_nonneg (hv0 n) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hbound j n) (hv0 n)

end Circle

/-! ### Smearing with square-integrable functions -/

section Smearing

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- Exponential moment of a linear functional of the cavity loops with square-integrable test
functions. -/
theorem exp_linear_memLp (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (Q : S.CavityLoops β hbar) {g : Fin S.M → AddCircle (β * hbar) → ℝ}
    (hg : ∀ k, MemLp (g k) 2 AddCircle.haarAddCircle) :
    Integrable (fun v => Real.exp (∑ j, ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle))
        Q.law ∧
      ∫ v, Real.exp (∑ j, ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle) ∂Q.law =
        Real.exp (∑ j, (∑' n, LoopAux.cavVar S β hbar j n * ‖matsubaraCoeff (g j) n‖ ^ 2) / 2)
      := by
  have hvar0 : ∀ g' : Fin S.M → AddCircle (β * hbar) → ℝ,
      0 ≤ ∑ j, ∑' n, LoopAux.cavVar S β hbar j n * ‖matsubaraCoeff (g' j) n‖ ^ 2 := fun g' =>
    Finset.sum_nonneg fun j _ => tsum_nonneg fun n =>
      mul_nonneg (LoopAux.cavVar_nonneg hS hβ j n) (sq_nonneg _)
  have hmeas : ∀ F : Fin S.M → C(AddCircle (β * hbar), ℝ),
      Measurable fun v => ∑ j, ∫ t, Q.path j v t * F j t ∂AddCircle.haarAddCircle := fun F =>
    Finset.measurable_sum _ fun j _ => LoopAux.measurable_smeared Q j (F j)
  have hcont : ∀ F : Fin S.M → C(AddCircle (β * hbar), ℝ),
      Q.law.map (fun v => ∑ j, ∫ t, Q.path j v t * F j t ∂AddCircle.haarAddCircle) =
        gaussianReal 0 (Real.toNNReal
          (∑ j, ∑' n, LoopAux.cavVar S β hbar j n * ‖matsubaraCoeff (F j) n‖ ^ 2)) := by
    intro F
    refine map_eq_of_exp (hmeas F) (hvar0 fun j => F j) fun s => ?_
    have h := LoopAux.exp_linear hS hβ Q fun j => s • F j
    have h1 : ∀ v, ∑ j, ∫ t, Q.path j v t * (s • F j) t ∂AddCircle.haarAddCircle =
        s * ∑ j, ∫ t, Q.path j v t * F j t ∂AddCircle.haarAddCircle := by
      intro v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      ring
    have h2 : ∑ j, (∑' n, LoopAux.cavVar S β hbar j n * ‖matsubaraCoeff (⇑(s • F j)) n‖ ^ 2) / 2 =
        s ^ 2 * (∑ j, ∑' n, LoopAux.cavVar S β hbar j n * ‖matsubaraCoeff (F j) n‖ ^ 2) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← tsum_mul_left]
      congr 2
      ext n
      have h3 : matsubaraCoeff (⇑(s • F j)) n = s * matsubaraCoeff (F j) n :=
        LoopAux.matsubaraCoeff_const_mul (F j) s n
      rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp only [h1, h2] at h
    exact h
  choose F hF1 hF2 using fun k => exists_approx (hg k)
  have hlim : ∀ v, Tendsto (fun i => ∑ j, ∫ t, Q.path j v t * F j i t ∂AddCircle.haarAddCircle)
      atTop (𝓝 (∑ j, ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle)) := fun v =>
    tendsto_finsetSum _ fun j _ => hF1 j _ (Q.memLp_path j v)
  have hXm : Measurable fun v => ∑ j, ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle :=
    measurable_of_tendsto_metrizable (fun i => hmeas fun j => F j i) (tendsto_pi_nhds.2 hlim)
  have hlaw := map_eq_of_tendsto (μ := Q.law) hXm (fun i => hmeas fun j => F j i)
    (fun i => hcont fun j => F j i) hlim (tendsto_finsetSum _ fun j _ =>
      hF2 j _ (LoopAux.summable_cavVar hS hβ hħ j) (LoopAux.cavVar_nonneg hS hβ j))
  have hmgf := mgf_gaussianReal ⟨hXm.aemeasurable, hlaw⟩ 1
  rw [Real.coe_toNNReal _ (hvar0 g)] at hmgf
  have hint : Integrable (fun v => Real.exp (1 *
      ∑ j, ∫ t, Q.path j v t * g j t ∂AddCircle.haarAddCircle)) Q.law := by
    rw [← mgf_pos_iff, hmgf]
    exact Real.exp_pos _
  simp only [mgf, one_mul] at hmgf hint
  refine ⟨hint, hmgf.trans ?_⟩
  congr 1
  rw [← Finset.sum_div]
  ring

/-- A cavity coordinate smeared with a square-integrable function is measurable. -/
theorem measurable_smeared_memLp (Q : S.CavityLoops β hbar) (k : Fin S.M)
    {f : AddCircle (β * hbar) → ℝ} (hf : MemLp f 2 AddCircle.haarAddCircle) :
    Measurable fun v => ∫ t, Q.path k v t * f t ∂AddCircle.haarAddCircle := by
  obtain ⟨F, hF, -⟩ := exists_approx hf
  exact measurable_of_tendsto_metrizable (fun i => LoopAux.measurable_smeared Q k (F i))
    (tendsto_pi_nhds.2 fun v => hF _ (Q.memLp_path k v))

/-- Smeared cavity coordinates with square-integrable test functions are independent centered
Gaussians with the free cavity variances. -/
theorem law_memLp (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) (Q : S.CavityLoops β hbar)
    {f : Fin S.M → AddCircle (β * hbar) → ℝ} (hf : ∀ k, MemLp (f k) 2 AddCircle.haarAddCircle) :
    (∀ k, Q.law.map (fun v => ∫ t, Q.path k v t * f k t ∂AddCircle.haarAddCircle) =
        gaussianReal 0 (Real.toNNReal
          (∑' n, LoopAux.cavVar S β hbar k n * ‖matsubaraCoeff (f k) n‖ ^ 2))) ∧
      iIndepFun (fun k v => ∫ t, Q.path k v t * f k t ∂AddCircle.haarAddCircle) Q.law := by
  refine joint_of_exp (fun k => measurable_smeared_memLp Q k (hf k)) (fun k => tsum_nonneg fun n =>
    mul_nonneg (LoopAux.cavVar_nonneg hS hβ k n) (sq_nonneg _)) fun s => ?_
  have h := exp_linear_memLp hS hβ hħ Q (g := fun k t => s k * f k t) fun k => (hf k).const_mul _
  have h1 : ∀ v, ∑ j, ∫ t, Q.path j v t * (s j * f j t) ∂AddCircle.haarAddCircle =
      ∑ j, s j * ∫ t, Q.path j v t * f j t ∂AddCircle.haarAddCircle := by
    intro v
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    ring
  have h2 : ∑ j, (∑' n, LoopAux.cavVar S β hbar j n *
      ‖matsubaraCoeff (fun t => s j * f j t) n‖ ^ 2) / 2 =
      (∑ j, s j ^ 2 * ∑' n, LoopAux.cavVar S β hbar j n * ‖matsubaraCoeff (f j) n‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_mul_left]
    congr 2
    ext n
    rw [LoopAux.matsubaraCoeff_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  simp only [h1, h2] at h
  exact h

end Smearing

/-! ### The bath oscillators as an undamped cavity -/

section Flat

/-- Numbering of the bath oscillators `(k, α)`. -/
noncomputable def oscEquiv {M : ℕ} (bath : Fin M → CavityBathMode) :
    ((k : Fin M) × Fin (bath k).B) ≃ Fin (Fintype.card ((k : Fin M) × Fin (bath k).B)) :=
  Fintype.equivFin _

/-- Mass `m_{k,α}`. -/
def oscMass {M : ℕ} (bath : Fin M → CavityBathMode) (p : (k : Fin M) × Fin (bath k).B) : ℝ :=
  (bath p.1).m p.2

/-- Frequency `ω_{k,α}`. -/
def oscFreq {M : ℕ} (bath : Fin M → CavityBathMode) (p : (k : Fin M) × Fin (bath k).B) : ℝ :=
  (bath p.1).ω p.2

/-- An undamped cavity whose modes are the bath oscillators `(k, α)`, without matter. -/
noncomputable abbrev bathSystem {M : ℕ} (bath : Fin M → CavityBathMode) : PFSystem where
  N := 0
  M := Fintype.card ((k : Fin M) × Fin (bath k).B)
  d := fun _ => 0
  mass := fun _ _ => 1
  Vmol := fun _ _ => 0
  Vint := fun _ => 0
  u := fun _ _ => 0
  dipole := fun _ _ _ => 0
  ω := fun j => oscFreq bath ((oscEquiv bath).symm j)
  lam := fun _ => 0
  γhat := fun _ _ => 0

theorem bathSystem_isPhysical {M : ℕ} {bath : Fin M → CavityBathMode}
    (hbath : ∀ k, (bath k).IsPhysical) : (bathSystem bath).IsPhysical where
  mass_pos := fun _ _ => one_pos
  ω_pos := fun j => (hbath _).2 _
  lam_nonneg := fun _ => le_rfl
  γhat_nonneg := fun _ _ _ => le_rfl
  measurable_V := by
    change Measurable fun _ : (bathSystem bath).Conf => (∑ _i : Fin 0, (0 : ℝ)) + 0
    exact measurable_const
  measurable_dip := fun k => by
    change Measurable fun _ : (bathSystem bath).Conf => ∑ _i : Fin 0, (0 : ℝ) * 0
    exact measurable_const

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)] {bath : Fin S.M → CavityBathMode}

/-- Variance `1 / (β m_α (ν_n² + ω_α²))` of the Matsubara component of a free bath oscillator. -/
noncomputable def bathVar (bath : Fin S.M → CavityBathMode) (β hbar : ℝ)
    (p : (k : Fin S.M) × Fin (bath k).B) (n : ℤ) : ℝ :=
  (β * (oscMass bath p * (matsubaraFreq β hbar n ^ 2 + oscFreq bath p ^ 2)))⁻¹

theorem oscMass_pos (hbath : ∀ k, (bath k).IsPhysical) (p : (k : Fin S.M) × Fin (bath k).B) :
    0 < oscMass bath p := (hbath p.1).1 p.2

theorem oscFreq_pos (hbath : ∀ k, (bath k).IsPhysical) (p : (k : Fin S.M) × Fin (bath k).B) :
    0 < oscFreq bath p := (hbath p.1).2 p.2

omit [Fact (0 < β * hbar)] in
theorem bathVar_nonneg (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β)
    (p : (k : Fin S.M) × Fin (bath k).B) (n : ℤ) : 0 ≤ bathVar bath β hbar p n := by
  have h := oscMass_pos hbath p
  unfold bathVar
  positivity

omit [Fact (0 < β * hbar)] in
theorem cavVar_bathSystem (hbath : ∀ k, (bath k).IsPhysical)
    (p : (k : Fin S.M) × Fin (bath k).B) (n : ℤ) :
    LoopAux.cavVar (bathSystem bath) β hbar (oscEquiv bath p) n =
      oscMass bath p * bathVar bath β hbar p n := by
  have h := oscMass_pos hbath p
  unfold LoopAux.cavVar bathVar
  simp only [Equiv.symm_apply_apply]
  rw [mul_zero, add_zero, mul_left_comm β, mul_inv (oscMass bath p), mul_inv_cancel_left₀ h.ne']

/-- The path of the oscillator `p = (k, α)`. -/
def oscPath (Y : S.BathLoops β hbar bath) (p : (k : Fin S.M) × Fin (bath k).B) :
    Y.Ω → AddCircle (β * hbar) → ℝ := Y.path p.1 p.2

theorem gaussian_oscPath (Y : S.BathLoops β hbar bath) (p : (k : Fin S.M) × Fin (bath k).B)
    (f : C(AddCircle (β * hbar), ℝ)) :
    Y.law.map (fun w => ∫ t, oscPath Y p w t * f t ∂AddCircle.haarAddCircle) =
      gaussianReal 0 (Real.toNNReal
        (∑' n, ‖matsubaraCoeff f n‖ ^ 2 * bathVar bath β hbar p n)) := by
  simp only [bathVar, ← div_eq_mul_inv]
  exact Y.gaussian p.1 p.2 f

theorem indep_oscPath (Y : S.BathLoops β hbar bath)
    (f : ((k : Fin S.M) × Fin (bath k).B) → C(AddCircle (β * hbar), ℝ)) :
    iIndepFun (fun p w => ∫ t, oscPath Y p w t * f p t ∂AddCircle.haarAddCircle) Y.law :=
  Y.indep f

theorem integral_scale (q : AddCircle (β * hbar) → ℝ) (c : ℝ) (f : C(AddCircle (β * hbar), ℝ)) :
    ∫ t, c * q t * f t ∂AddCircle.haarAddCircle =
      ∫ t, q t * (c • f) t ∂AddCircle.haarAddCircle := by
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem norm_coeff_scale (c : ℝ) (f : AddCircle (β * hbar) → ℝ) (n : ℤ) :
    ‖matsubaraCoeff (fun t => c * f t) n‖ ^ 2 = c ^ 2 * ‖matsubaraCoeff f n‖ ^ 2 := by
  rw [LoopAux.matsubaraCoeff_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- The mass-weighted bath paths are the free loops of the undamped cavity `bathSystem`. -/
noncomputable def flatLoops (hbath : ∀ k, (bath k).IsPhysical) (Y : S.BathLoops β hbar bath) :
    (bathSystem bath).CavityLoops β hbar where
  Ω := Y.Ω
  mΩ := Y.mΩ
  law := Y.law
  prob := Y.prob
  path := fun j w t => √(oscMass bath ((oscEquiv bath).symm j)) *
    oscPath Y ((oscEquiv bath).symm j) w t
  measurable_path := fun _ => (Y.measurable_path _ _).const_mul _
  memLp_path := fun _ w => (Y.memLp_path _ _ w).const_mul _
  gaussian := fun j f => by
    obtain ⟨p, rfl⟩ := (oscEquiv bath).surjective j
    simp only [Equiv.symm_apply_apply, integral_scale]
    rw [gaussian_oscPath]
    congr 3
    ext n
    have h3 : ‖matsubaraCoeff (⇑(√(oscMass bath p) • f)) n‖ ^ 2 =
        √(oscMass bath p) ^ 2 * ‖matsubaraCoeff f n‖ ^ 2 := norm_coeff_scale _ f n
    have h4 := cavVar_bathSystem (β := β) (hbar := hbar) hbath p n
    unfold LoopAux.cavVar at h4
    simp only [Equiv.symm_apply_apply] at h4
    rw [h3, Real.sq_sqrt (oscMass_pos hbath p).le, div_eq_mul_inv, h4]
    ring
  indep := fun f => by
    have h := (indep_oscPath Y fun p => √(oscMass bath p) • f (oscEquiv bath p)).precomp
      (oscEquiv bath).symm.injective
    simp only [Equiv.apply_symm_apply, ← integral_scale] at h
    exact h

/-- Existence of the bath loops. -/
theorem exists_bathLoops (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    Nonempty (S.BathLoops β hbar bath) := by
  obtain ⟨Q⟩ := cavityLoops_nonempty (β := β) (hbar := hbar) (bathSystem bath)
    (bathSystem_isPhysical hbath) hβ hħ
  let path : ((k : Fin S.M) × Fin (bath k).B) → Q.Ω → AddCircle (β * hbar) → ℝ := fun p w t =>
    (√(oscMass bath p))⁻¹ * Q.path (oscEquiv bath p) w t
  have hgauss : ∀ (p : (k : Fin S.M) × Fin (bath k).B) (f : C(AddCircle (β * hbar), ℝ)),
      Q.law.map (fun w => ∫ t, path p w t * f t ∂AddCircle.haarAddCircle) =
        gaussianReal 0 (Real.toNNReal (∑' n : ℤ, ‖matsubaraCoeff f n‖ ^ 2 /
          (β * (oscMass bath p * (matsubaraFreq β hbar n ^ 2 + oscFreq bath p ^ 2))))) := by
    intro p f
    simp only [path, integral_scale]
    rw [Q.gaussian]
    congr 3
    ext n
    have hm := oscMass_pos hbath p
    have h3 : ‖matsubaraCoeff (⇑((√(oscMass bath p))⁻¹ • f)) n‖ ^ 2 =
        (√(oscMass bath p))⁻¹ ^ 2 * ‖matsubaraCoeff f n‖ ^ 2 := norm_coeff_scale _ f n
    have h4 := cavVar_bathSystem (β := β) (hbar := hbar) hbath p n
    unfold LoopAux.cavVar bathVar at h4
    rw [h3, inv_pow, Real.sq_sqrt hm.le, div_eq_mul_inv, div_eq_mul_inv, h4]
    field_simp
  have hindep : ∀ f : ((k : Fin S.M) × Fin (bath k).B) → C(AddCircle (β * hbar), ℝ),
      iIndepFun (fun p w => ∫ t, path p w t * f p t ∂AddCircle.haarAddCircle) Q.law := by
    intro f
    have h := (Q.indep fun j => (√(oscMass bath ((oscEquiv bath).symm j)))⁻¹ •
      f ((oscEquiv bath).symm j)).precomp (oscEquiv bath).injective
    simp only [Equiv.symm_apply_apply, ← integral_scale] at h
    exact h
  exact ⟨{
    Ω := Q.Ω
    mΩ := Q.mΩ
    law := Q.law
    prob := Q.prob
    path := fun k a => path ⟨k, a⟩
    measurable_path := fun _ _ => (Q.measurable_path _).const_mul _
    memLp_path := fun _ _ w => (Q.memLp_path _ w).const_mul _
    gaussian := fun k a => hgauss ⟨k, a⟩
    indep := hindep }⟩

/-! ### Exponential moments of the bath loops -/

theorem integral_path_flat (hbath : ∀ k, (bath k).IsPhysical) (Y : S.BathLoops β hbar bath)
    (f : AddCircle (β * hbar) → ℝ) (p : (k : Fin S.M) × Fin (bath k).B) (w : Y.Ω) :
    ∫ t, (flatLoops hbath Y).path (oscEquiv bath p) w t * ((√(oscMass bath p))⁻¹ * f t)
        ∂AddCircle.haarAddCircle =
      ∫ t, oscPath Y p w t * f t ∂AddCircle.haarAddCircle := by
  have hm := (Real.sqrt_pos.2 (oscMass_pos hbath p)).ne'
  have h : ∀ t, (flatLoops hbath Y).path (oscEquiv bath p) w t =
      √(oscMass bath p) * oscPath Y p w t := fun t =>
    congrArg (fun p => √(oscMass bath p) * oscPath Y p w t) ((oscEquiv bath).symm_apply_apply p)
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [h]
  field_simp

theorem tsum_cavVar_flat (hbath : ∀ k, (bath k).IsPhysical) (f : AddCircle (β * hbar) → ℝ)
    (p : (k : Fin S.M) × Fin (bath k).B) :
    ∑' n, LoopAux.cavVar (bathSystem bath) β hbar (oscEquiv bath p) n *
        ‖matsubaraCoeff (fun t => (√(oscMass bath p))⁻¹ * f t) n‖ ^ 2 =
      ∑' n, bathVar bath β hbar p n * ‖matsubaraCoeff f n‖ ^ 2 := by
  have hm := oscMass_pos hbath p
  congr 1
  ext n
  rw [cavVar_bathSystem hbath, norm_coeff_scale, inv_pow, Real.sq_sqrt hm.le]
  field_simp

/-- Exponential moment of a linear functional of the bath loops with square-integrable test
functions. -/
theorem bath_exp_linear (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (Y : S.BathLoops β hbar bath)
    {f : ((k : Fin S.M) × Fin (bath k).B) → AddCircle (β * hbar) → ℝ}
    (hf : ∀ p, MemLp (f p) 2 AddCircle.haarAddCircle) :
    Integrable (fun w => Real.exp (∑ p, ∫ t, oscPath Y p w t * f p t
        ∂AddCircle.haarAddCircle)) Y.law ∧
      ∫ w, Real.exp (∑ p, ∫ t, oscPath Y p w t * f p t ∂AddCircle.haarAddCircle) ∂Y.law =
        Real.exp (∑ p, (∑' n, bathVar bath β hbar p n * ‖matsubaraCoeff (f p) n‖ ^ 2) / 2) := by
  let g : Fin (bathSystem bath).M → AddCircle (β * hbar) → ℝ := fun j t =>
    (√(oscMass bath ((oscEquiv bath).symm j)))⁻¹ * f ((oscEquiv bath).symm j) t
  have hg : ∀ p, g (oscEquiv bath p) = fun t => (√(oscMass bath p))⁻¹ * f p t := by
    intro p
    simp only [g, Equiv.symm_apply_apply]
  have h := exp_linear_memLp (bathSystem_isPhysical hbath) hβ hħ (flatLoops hbath Y) (g := g)
    fun j => (hf _).const_mul _
  have h1 : ∀ w, ∑ j, ∫ t, (flatLoops hbath Y).path j w t * g j t ∂AddCircle.haarAddCircle =
      ∑ p, ∫ t, oscPath Y p w t * f p t ∂AddCircle.haarAddCircle := by
    intro w
    refine ((oscEquiv bath).sum_comp fun j =>
      ∫ t, (flatLoops hbath Y).path j w t * g j t ∂AddCircle.haarAddCircle).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hg]
    exact integral_path_flat hbath Y (f p) p w
  have h2 : ∑ j, (∑' n, LoopAux.cavVar (bathSystem bath) β hbar j n *
      ‖matsubaraCoeff (g j) n‖ ^ 2) / 2 =
      ∑ p, (∑' n, bathVar bath β hbar p n * ‖matsubaraCoeff (f p) n‖ ^ 2) / 2 := by
    refine ((oscEquiv bath).sum_comp fun j => (∑' n, LoopAux.cavVar (bathSystem bath) β hbar j n *
      ‖matsubaraCoeff (g j) n‖ ^ 2) / 2).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hg, tsum_cavVar_flat hbath]
  rw [h2] at h
  simp only [h1] at h
  exact h

/-- Bath coordinates smeared with square-integrable functions are independent centered Gaussians
with the free oscillator variances. -/
theorem bath_law_memLp (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (Y : S.BathLoops β hbar bath)
    {f : ((k : Fin S.M) × Fin (bath k).B) → AddCircle (β * hbar) → ℝ}
    (hf : ∀ p, MemLp (f p) 2 AddCircle.haarAddCircle) :
    (∀ p, Y.law.map (fun w => ∫ t, oscPath Y p w t * f p t ∂AddCircle.haarAddCircle) =
        gaussianReal 0 (Real.toNNReal
          (∑' n, bathVar bath β hbar p n * ‖matsubaraCoeff (f p) n‖ ^ 2))) ∧
      iIndepFun (fun p w => ∫ t, oscPath Y p w t * f p t ∂AddCircle.haarAddCircle) Y.law := by
  have hm : ∀ p, Measurable fun w => ∫ t, oscPath Y p w t * f p t ∂AddCircle.haarAddCircle := by
    intro p
    have h := measurable_smeared_memLp (flatLoops hbath Y) (oscEquiv bath p)
      ((hf p).const_mul (√(oscMass bath p))⁻¹)
    exact (congrArg Measurable (funext fun w => integral_path_flat hbath Y (f p) p w)).mp h
  refine joint_of_exp hm (fun p => tsum_nonneg fun n =>
    mul_nonneg (bathVar_nonneg hbath hβ p n) (sq_nonneg _)) fun s => ?_
  have h := bath_exp_linear hbath hβ hħ Y (f := fun p t => s p * f p t)
    fun p => (hf p).const_mul _
  have h1 : ∀ w, ∑ p, ∫ t, oscPath Y p w t * (s p * f p t) ∂AddCircle.haarAddCircle =
      ∑ p, s p * ∫ t, oscPath Y p w t * f p t ∂AddCircle.haarAddCircle := by
    intro w
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    ring
  have h2 : ∑ p, (∑' n, bathVar bath β hbar p n *
      ‖matsubaraCoeff (fun t => s p * f p t) n‖ ^ 2) / 2 =
      (∑ p, s p ^ 2 * ∑' n, bathVar bath β hbar p n * ‖matsubaraCoeff (f p) n‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← tsum_mul_left]
    congr 2
    ext n
    rw [norm_coeff_scale]
    ring
  simp only [h1, h2] at h
  exact h

end Flat

/-! ### Average over the baths at a fixed cavity path -/

section Average

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)] {bath : Fin S.M → CavityBathMode}

/-- Quadratic action `½ ∑_k ∑_n β |ν_n| γ̂_k(|ν_n|) |q_k^{(n)}|²` of the damping. -/
noncomputable def dampingAction (S : PFSystem) (β hbar : ℝ) [Fact (0 < β * hbar)]
    (q : Fin S.M → AddCircle (β * hbar) → ℝ) : ℝ :=
  1 / 2 * ∑ k : Fin S.M, ∑' n : ℤ,
    β * (|matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n|) *
      ‖matsubaraCoeff (q k) n‖ ^ 2

theorem dampingAction_nonneg (hS : S.IsPhysical) (hβ : 0 < β)
    (q : Fin S.M → AddCircle (β * hbar) → ℝ) : 0 ≤ dampingAction S β hbar q := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => tsum_nonneg fun n => ?_)
  exact mul_nonneg (mul_nonneg hβ.le (LoopAux.damping_nonneg hS k n)) (sq_nonneg _)

omit [Fact (0 < β * hbar)] in
/-- The damping term of a finite bath is bounded in the Matsubara index. -/
theorem damping_bounded (hbath : ∀ k, (bath k).IsPhysical)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν) (k : Fin S.M) :
    ∃ B : ℝ, ∀ n : ℤ, |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| ≤ B := by
  refine ⟨∑ a, (bath k).c a ^ 2 / ((bath k).m a * (bath k).ω a ^ 2), fun n => ?_⟩
  rw [hγ, bathKernel, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hm := (hbath k).1 a
  have hw := (hbath k).2 a
  set ν := |matsubaraFreq β hbar n|
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (bath k).c a ^ 2 * ((bath k).m a * (bath k).ω a ^ 2) * (bath k).ω a ^ 2 := by
    positivity
  linarith

/-- The cavity--bath exponent is linear in the bath path. -/
theorem neg_coupling_eq (hbath : ∀ k, (bath k).IsPhysical) (Q₀ : S.undamped.CavityLoops β hbar)
    (Y : S.BathLoops β hbar bath) (v : Q₀.Ω) (y : Y.Ω) :
    -bathCouplingExponent Q₀ Y (v, y) =
      (∑ p : (k : Fin S.M) × Fin (bath k).B, ∫ t, oscPath Y p y t *
        (β * (bath p.1).c p.2 * Q₀.path p.1 v t) ∂AddCircle.haarAddCircle) -
      ∑ p : (k : Fin S.M) × Fin (bath k).B, β * (bath p.1).c p.2 ^ 2 /
        (2 * (oscMass bath p * oscFreq bath p ^ 2)) *
          ∫ t, Q₀.path p.1 v t ^ 2 ∂AddCircle.haarAddCircle := by
  unfold bathCouplingExponent
  rw [← Finset.sum_sub_distrib, Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm := (hbath k).1 a
  have hw := (hbath k).2 a
  have hq : MemLp (Q₀.path k v) 2 AddCircle.haarAddCircle := Q₀.memLp_path k v
  have hy : MemLp (Y.path k a y) 2 AddCircle.haarAddCircle := Y.memLp_path k a y
  have h1 : ∀ t, (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 *
        (Y.path k a y t - (bath k).c a / ((bath k).m a * (bath k).ω a ^ 2) * Q₀.path k v t) ^ 2 -
      (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 * Y.path k a y t ^ 2 =
      -(bath k).c a * (Y.path k a y t * Q₀.path k v t) +
        (bath k).c a ^ 2 / (2 * ((bath k).m a * (bath k).ω a ^ 2)) * Q₀.path k v t ^ 2 := by
    intro t
    field_simp
    ring
  have h2 : ∀ t, oscPath Y ⟨k, a⟩ y t * (β * (bath k).c a * Q₀.path k v t) =
      β * (bath k).c a * (Y.path k a y t * Q₀.path k v t) := by
    intro t
    simp only [oscPath]
    ring
  have hyq : Integrable (fun t => Y.path k a y t * Q₀.path k v t) AddCircle.haarAddCircle :=
    hy.integrable_mul hq
  simp only [h1, h2, oscMass, oscFreq]
  rw [integral_add (hyq.const_mul _) (hq.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- Completing the square, one oscillator and one Matsubara index at a time, produces the damping
kernel of the bath. -/
theorem average_exponent (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    {q : Fin S.M → AddCircle (β * hbar) → ℝ} (hq : ∀ k, MemLp (q k) 2 AddCircle.haarAddCircle) :
    (∑ p : (k : Fin S.M) × Fin (bath k).B, (∑' n, bathVar bath β hbar p n *
        ‖matsubaraCoeff (fun t => β * (bath p.1).c p.2 * q p.1 t) n‖ ^ 2) / 2) -
      ∑ p : (k : Fin S.M) × Fin (bath k).B, β * (bath p.1).c p.2 ^ 2 /
        (2 * (oscMass bath p * oscFreq bath p ^ 2)) *
          ∫ t, q p.1 t ^ 2 ∂AddCircle.haarAddCircle = -dampingAction S β hbar q := by
  unfold dampingAction
  rw [← Finset.sum_sub_distrib, Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpar := parseval_memLp (hq k)
  have hterm : ∀ a : Fin (bath k).B, HasSum (fun n : ℤ => (bathVar bath β hbar ⟨k, a⟩ n *
      (β * (bath k).c a) ^ 2 / 2 - β * (bath k).c a ^ 2 / (2 * ((bath k).m a * (bath k).ω a ^ 2))) *
        ‖matsubaraCoeff (q k) n‖ ^ 2)
      ((∑' n, bathVar bath β hbar ⟨k, a⟩ n *
        ‖matsubaraCoeff (fun t => β * (bath k).c a * q k t) n‖ ^ 2) / 2 -
        β * (bath k).c a ^ 2 / (2 * (oscMass bath ⟨k, a⟩ * oscFreq bath ⟨k, a⟩ ^ 2)) *
          ∫ t, q k t ^ 2 ∂AddCircle.haarAddCircle) := by
    intro a
    have hm := (hbath k).1 a
    have hw := (hbath k).2 a
    have hs : Summable fun n : ℤ => bathVar bath β hbar ⟨k, a⟩ n *
        ‖matsubaraCoeff (fun t => β * (bath k).c a * q k t) n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le
        (fun n => mul_nonneg (bathVar_nonneg hbath hβ _ n) (sq_nonneg _)) (fun n => ?_)
        ((hpar.summable.mul_left ((β * (bath k).c a) ^ 2)).mul_left
          (β * ((bath k).m a * (bath k).ω a ^ 2))⁻¹)
      rw [norm_coeff_scale]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine inv_anti₀ (by positivity) ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hm.le) hβ.le
      exact le_add_of_nonneg_left (sq_nonneg _)
    refine ((hs.hasSum.div_const 2).sub (hpar.mul_left (β * (bath k).c a ^ 2 /
      (2 * (oscMass bath ⟨k, a⟩ * oscFreq bath ⟨k, a⟩ ^ 2))))).congr_fun fun n => ?_
    rw [norm_coeff_scale]
    simp only [oscMass, oscFreq]
    ring
  have hsum := hasSum_sum (s := Finset.univ) fun a _ => hterm a
  rw [← hsum.tsum_eq, ← mul_neg, ← tsum_neg, ← tsum_mul_left]
  congr 1
  ext n
  rw [← Finset.sum_mul, ← neg_mul, ← mul_assoc]
  congr 1
  rw [hγ, bathKernel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm := (hbath k).1 a
  have hw := (hbath k).2 a
  have habs : |matsubaraFreq β hbar n| ^ 2 = matsubaraFreq β hbar n ^ 2 := sq_abs _
  have hpos : 0 < (bath k).ω a ^ 2 + |matsubaraFreq β hbar n| ^ 2 := by positivity
  have hpos' : 0 < |matsubaraFreq β hbar n| ^ 2 + (bath k).ω a ^ 2 := by positivity
  simp only [bathVar, oscMass, oscFreq]
  rw [← habs]
  field_simp
  ring

/-- **Average over the baths at a fixed cavity path.** -/
theorem bath_average (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν) (Q₀ : S.undamped.CavityLoops β hbar)
    (Y : S.BathLoops β hbar bath) (v : Q₀.Ω) :
    Integrable (fun y => Real.exp (-bathCouplingExponent Q₀ Y (v, y))) Y.law ∧
      ∫ y, Real.exp (-bathCouplingExponent Q₀ Y (v, y)) ∂Y.law =
        Real.exp (-dampingAction S β hbar fun k => Q₀.path k v) := by
  have hq : ∀ k : Fin S.M, MemLp (Q₀.path k v) 2 AddCircle.haarAddCircle := fun k =>
    Q₀.memLp_path k v
  obtain ⟨h1, h2⟩ := bath_exp_linear hbath hβ hħ Y
    (f := fun p t => β * (bath p.1).c p.2 * Q₀.path p.1 v t) fun p => (hq p.1).const_mul _
  simp only [neg_coupling_eq hbath, sub_eq_add_neg, Real.exp_add]
  refine ⟨h1.mul_const _, ?_⟩
  rw [integral_mul_const, h2, ← Real.exp_add, ← sub_eq_add_neg,
    average_exponent hbath hβ hγ (q := fun k => Q₀.path k v) hq]

theorem measurable_bathCoupling (Q₀ : S.undamped.CavityLoops β hbar)
    (Y : S.BathLoops β hbar bath) : Measurable (bathCouplingExponent Q₀ Y) := by
  unfold bathCouplingExponent
  refine measurable_const.mul
    (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun a _ => ?_)
  have hq : Measurable fun z : (Q₀.Ω × Y.Ω) × AddCircle (β * hbar) => Q₀.path k z.1.1 z.2 :=
    (Q₀.measurable_path k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hy : Measurable fun z : (Q₀.Ω × Y.Ω) × AddCircle (β * hbar) => Y.path k a z.1.2 z.2 :=
    (Y.measurable_path k a).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h : Measurable fun z : (Q₀.Ω × Y.Ω) × AddCircle (β * hbar) =>
      (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 * (Y.path k a z.1.2 z.2 -
        (bath k).c a / ((bath k).m a * (bath k).ω a ^ 2) * Q₀.path k z.1.1 z.2) ^ 2 -
      (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 * Y.path k a z.1.2 z.2 ^ 2 := by
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := AddCircle.haarAddCircle)).measurable

end Average

/-! ### The damped cavity as the marginal of cavity and baths -/

section Damped

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)] {bath : Fin S.M → CavityBathMode}

/-- Free average of the cavity--bath weight. -/
noncomputable def bathZ (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) : ℝ :=
  ∫ z, Real.exp (-bathCouplingExponent Q₀ Y z) ∂(Q₀.law.prod Y.law)

/-- Weight of a cavity path after the average over the baths. -/
noncomputable def dampingWeight (Q₀ : S.undamped.CavityLoops β hbar) (v : Q₀.Ω) : ℝ :=
  Real.exp (-dampingAction S β hbar fun k => Q₀.path k v)

theorem measurable_dampingWeight (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν) (Q₀ : S.undamped.CavityLoops β hbar)
    (Y : S.BathLoops β hbar bath) : Measurable (dampingWeight Q₀) := by
  have h := (Real.measurable_exp.comp (measurable_bathCoupling Q₀ Y).neg
    ).stronglyMeasurable.integral_prod_right' (ν := Y.law)
  have h1 : dampingWeight Q₀ = fun v => ∫ y, Real.exp (-bathCouplingExponent Q₀ Y (v, y)) ∂Y.law :=
    funext fun v => (bath_average hbath hβ hħ hγ Q₀ Y v).2.symm
  rw [h1]
  exact h.measurable

theorem integrable_dampingWeight (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    Integrable (dampingWeight Q₀) Q₀.law := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_dampingWeight hbath hβ hħ hγ Q₀ Y).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [dampingWeight, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (dampingAction_nonneg hS hβ _))

theorem integrable_bathWeight (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    Integrable (fun z => Real.exp (-bathCouplingExponent Q₀ Y z)) (Q₀.law.prod Y.law) := by
  have hm : Measurable fun z => Real.exp (-bathCouplingExponent Q₀ Y z) :=
    Real.measurable_exp.comp (measurable_bathCoupling Q₀ Y).neg
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun v => (bath_average hbath hβ hħ hγ Q₀ Y v).1, ?_⟩
  refine (integrable_dampingWeight hS hbath hβ hħ hγ Q₀ Y).congr (ae_of_all _ fun v => ?_)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (bath_average hbath hβ hħ hγ Q₀ Y v).2.symm

theorem bathZ_eq (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    bathZ Q₀ Y = ∫ v, dampingWeight Q₀ v ∂Q₀.law := by
  unfold bathZ
  rw [integral_prod _ (integrable_bathWeight hS hbath hβ hħ hγ Q₀ Y)]
  exact integral_congr_ae (ae_of_all _ fun v => (bath_average hbath hβ hħ hγ Q₀ Y v).2)

theorem bathZ_pos (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) : 0 < bathZ Q₀ Y :=
  integral_exp_pos (integrable_bathWeight hS hbath hβ hħ hγ Q₀ Y)

/-- Law of the cavity paths in the joint measure of cavity and baths. -/
noncomputable def dampedLaw (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    Measure Q₀.Ω :=
  (ENNReal.ofReal (bathZ Q₀ Y))⁻¹ • ((Q₀.law.prod Y.law).withDensity fun z =>
    ENNReal.ofReal (Real.exp (-bathCouplingExponent Q₀ Y z))).map fun z => z.1

theorem dampedLaw_eq (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    dampedLaw Q₀ Y = (ENNReal.ofReal (bathZ Q₀ Y))⁻¹ •
      Q₀.law.withDensity fun v => ENNReal.ofReal (dampingWeight Q₀ v) := by
  unfold dampedLaw
  congr 1
  ext E hE
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (-bathCouplingExponent Q₀ Y z)) :=
    (Real.measurable_exp.comp (measurable_bathCoupling Q₀ Y).neg).ennreal_ofReal
  have hpre : (fun z : Q₀.Ω × Y.Ω => z.1) ⁻¹' E = E ×ˢ Set.univ := Set.prod_univ.symm
  rw [Measure.map_apply measurable_fst hE, withDensity_apply _ (measurable_fst hE),
    withDensity_apply _ hE, hpre, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  obtain ⟨h1, h2⟩ := bath_average hbath hβ hħ hγ Q₀ Y v
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun y => (Real.exp_pos _).le), h2]
  rfl

/-- Averages over the marginal law are weighted averages over the undamped cavity. -/
theorem dampedLaw_integral (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) (F : Q₀.Ω → ℝ) :
    (Integrable F (dampedLaw Q₀ Y) ↔ Integrable (fun v => dampingWeight Q₀ v * F v) Q₀.law) ∧
      ∫ v, F v ∂dampedLaw Q₀ Y = (bathZ Q₀ Y)⁻¹ * ∫ v, dampingWeight Q₀ v * F v ∂Q₀.law := by
  have hZ := bathZ_pos hS hbath hβ hħ hγ Q₀ Y
  have hm := (measurable_dampingWeight hbath hβ hħ hγ Q₀ Y).ennreal_ofReal
  have hfin : ∀ᵐ v ∂Q₀.law, ENNReal.ofReal (dampingWeight Q₀ v) < ∞ :=
    ae_of_all _ fun v => ENNReal.ofReal_lt_top
  have htoReal : ∀ v, (ENNReal.ofReal (dampingWeight Q₀ v)).toReal = dampingWeight Q₀ v :=
    fun v => ENNReal.toReal_ofReal (Real.exp_pos _).le
  rw [dampedLaw_eq hbath hβ hħ hγ Q₀ Y]
  constructor
  · rw [integrable_smul_measure (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hZ).ne'),
      integrable_withDensity_iff_integrable_smul' hm hfin]
    simp only [htoReal, smul_eq_mul]
  · rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm hfin,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le]
    simp only [htoReal, smul_eq_mul]

theorem dampedLaw_prob (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    IsProbabilityMeasure (dampedLaw Q₀ Y) := by
  have hZ := bathZ_pos hS hbath hβ hħ hγ Q₀ Y
  constructor
  rw [dampedLaw_eq hbath hβ hħ hγ Q₀ Y, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_dampingWeight hS hbath hβ hħ hγ Q₀ Y) (ae_of_all _ fun v => (Real.exp_pos _).le),
    ← bathZ_eq hS hbath hβ hħ hγ Q₀ Y, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top

/-- Under the marginal law the smeared cavity coordinates are independent centered Gaussians with
the damped variances. -/
theorem dampedLaw_gaussian (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath)
    (f : Fin S.M → C(AddCircle (β * hbar), ℝ)) :
    (∀ k : Fin S.M, (dampedLaw Q₀ Y).map
        (fun v => ∫ t, Q₀.path k v t * f k t ∂AddCircle.haarAddCircle) =
        gaussianReal 0 (Real.toNNReal
          (∑' n, LoopAux.cavVar S β hbar k n * ‖matsubaraCoeff (f k) n‖ ^ 2))) ∧
      iIndepFun (fun (k : Fin S.M) v => ∫ t, Q₀.path k v t * f k t ∂AddCircle.haarAddCircle)
        (dampedLaw Q₀ Y) := by
  have := dampedLaw_prob hS hbath hβ hħ hγ Q₀ Y
  have hZ := bathZ_pos hS hbath hβ hħ hγ Q₀ Y
  refine joint_of_exp (fun k => LoopAux.measurable_smeared Q₀ k (f k))
    (fun k => tsum_nonneg fun n =>
      mul_nonneg (LoopAux.cavVar_nonneg hS hβ k n) (sq_nonneg _)) fun s => ?_
  obtain ⟨h1, h2⟩ := loop_bath_mgf hS hβ hħ (damping_bounded hbath hγ) Q₀ fun k => s k • f k
  have e1 : ∀ v, Real.exp ((∑ k : Fin S.M, ∫ t, Q₀.path k v t * (s k • f k) t
      ∂AddCircle.haarAddCircle) - dampingAction S β hbar fun k => Q₀.path k v) =
      dampingWeight Q₀ v * Real.exp (∑ k : Fin S.M, s k * ∫ t, Q₀.path k v t * f k t
        ∂AddCircle.haarAddCircle) := by
    intro v
    rw [dampingWeight, ← Real.exp_add]
    congr 1
    rw [sub_eq_neg_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_scale, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    ring
  have e2 : ∑ k, (∑' n, LoopAux.cavVar S β hbar k n * ‖matsubaraCoeff (⇑(s k • f k)) n‖ ^ 2) / 2 =
      (∑ k, s k ^ 2 * ∑' n, LoopAux.cavVar S β hbar k n * ‖matsubaraCoeff (f k) n‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← tsum_mul_left]
    congr 2
    ext n
    have h3 : ‖matsubaraCoeff (⇑(s k • f k)) n‖ ^ 2 = s k ^ 2 * ‖matsubaraCoeff (f k) n‖ ^ 2 :=
      norm_coeff_scale _ (f k) n
    rw [h3]
    ring
  have h1' := h1.congr (ae_of_all _ e1)
  have h2' := (integral_congr_ae (μ := Q₀.law) (ae_of_all _ e1)).symm.trans h2
  rw [e2] at h2'
  obtain ⟨i1, i2⟩ := dampedLaw_integral hS hbath hβ hħ hγ Q₀ Y fun v =>
    Real.exp (∑ k : Fin S.M, s k * ∫ t, Q₀.path k v t * f k t ∂AddCircle.haarAddCircle)
  refine ⟨i1.2 h1', i2.trans ?_⟩
  rw [h2']
  change (bathZ Q₀ Y)⁻¹ * ((∫ v, dampingWeight Q₀ v ∂Q₀.law) * _) = _
  rw [← bathZ_eq hS hbath hβ hħ hγ Q₀ Y, inv_mul_cancel_left₀ hZ.ne']

/-- The free loops of the damped cavity, realized on the sample space of the undamped one. -/
noncomputable def dampedLoops (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    S.CavityLoops β hbar where
  Ω := Q₀.Ω
  mΩ := Q₀.mΩ
  law := dampedLaw Q₀ Y
  prob := dampedLaw_prob hS hbath hβ hħ hγ Q₀ Y
  path := Q₀.path
  measurable_path := Q₀.measurable_path
  memLp_path := Q₀.memLp_path
  gaussian := fun k f => by
    have h := (dampedLaw_gaussian hS hbath hβ hħ hγ Q₀ Y fun _ => f).1 k
    simp only [div_eq_inv_mul]
    exact h
  indep := fun f => (dampedLaw_gaussian hS hbath hβ hħ hγ Q₀ Y f).2

/-- Average over cavity and baths at a fixed matter loop. -/
theorem fiber_average (hS : S.IsPhysical) (hbath : ∀ k, (bath k).IsPhysical)
    (hβ : 0 < β) (hħ : 0 < hbar) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) (w : X.Ω) :
    Integrable (fun z : Q₀.Ω × Y.Ω => Real.exp (-(undampedCouplingExponent X Q₀ (w, z.1) +
        bathCouplingExponent Q₀ Y z))) (Q₀.law.prod Y.law) ∧
      ∫ z : Q₀.Ω × Y.Ω, Real.exp (-(undampedCouplingExponent X Q₀ (w, z.1) +
        bathCouplingExponent Q₀ Y z)) ∂(Q₀.law.prod Y.law) =
        bathZ Q₀ Y * Real.exp (-(loopEffectiveAction X w) / hbar) := by
  have hZ := bathZ_pos hS hbath hβ hħ hγ Q₀ Y
  let Q := dampedLoops hS hbath hβ hħ hγ Q₀ Y
  obtain ⟨h1, h2⟩ := loop_matsubara_identity hS hβ hħ hdip X Q w
  obtain ⟨i1, i2⟩ := dampedLaw_integral hS hbath hβ hħ hγ Q₀ Y fun v =>
    Real.exp (-undampedCouplingExponent X Q₀ (w, v))
  have h1' := i1.1 h1
  have h2' := i2.symm.trans h2
  have hmC : Measurable fun v => undampedCouplingExponent X Q₀ (w, v) :=
    (LoopAux.measurable_couplingExponent hS hdip X Q).comp measurable_prodMk_left
  have hm : Measurable fun z : Q₀.Ω × Y.Ω => Real.exp (-(undampedCouplingExponent X Q₀ (w, z.1) +
      bathCouplingExponent Q₀ Y z)) :=
    Real.measurable_exp.comp ((hmC.comp measurable_fst).add (measurable_bathCoupling Q₀ Y)).neg
  have hsplit : ∀ v y, Real.exp (-(undampedCouplingExponent X Q₀ (w, v) +
      bathCouplingExponent Q₀ Y (v, y))) = Real.exp (-undampedCouplingExponent X Q₀ (w, v)) *
        Real.exp (-bathCouplingExponent Q₀ Y (v, y)) := by
    intro v y
    rw [neg_add, Real.exp_add]
  have hinner : ∀ v, ∫ y, Real.exp (-(undampedCouplingExponent X Q₀ (w, v) +
      bathCouplingExponent Q₀ Y (v, y))) ∂Y.law =
      dampingWeight Q₀ v * Real.exp (-undampedCouplingExponent X Q₀ (w, v)) := by
    intro v
    simp only [hsplit]
    rw [integral_const_mul, (bath_average hbath hβ hħ hγ Q₀ Y v).2, mul_comm]
    rfl
  have hint : Integrable (fun z : Q₀.Ω × Y.Ω => Real.exp (-(undampedCouplingExponent X Q₀
      (w, z.1) + bathCouplingExponent Q₀ Y z))) (Q₀.law.prod Y.law) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun v => ?_, ?_⟩
    · simp only [hsplit]
      exact (bath_average hbath hβ hħ hγ Q₀ Y v).1.const_mul _
    · simp only [Real.norm_of_nonneg (Real.exp_pos _).le, hinner]
      exact h1'
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp only [hinner]
  rw [← h2', mul_inv_cancel_left₀ hZ.ne']

end Damped

end LoopBathAux

/-! ### Theorem 3.1(b) with explicit baths -/

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)] {bath : Fin S.M → CavityBathMode}

/-- The free loop measure of the bath oscillators exists. -/
theorem bathLoops_nonempty (hbath : ∀ k, (bath k).IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar) :
    Nonempty (S.BathLoops β hbar bath) :=
  LoopBathAux.exists_bathLoops hbath hβ hħ

/-- **Theorem 3.1(b), baths, continuous imaginary time.** Integrating explicit Caldeira--Leggett
baths out of the undamped cavity loops leaves the free loops of the damped cavity, with
`γ̂_k = bathKernel (bath k)`. -/
theorem loop_bath_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hbath : ∀ k, (bath k).IsPhysical) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath) :
    let W := fun z : Q₀.Ω × Y.Ω => Real.exp (-bathCouplingExponent Q₀ Y z)
    let Z := ∫ z, W z ∂(Q₀.law.prod Y.law)
    Integrable W (Q₀.law.prod Y.law) ∧ 0 < Z ∧
      ∃ (Q : S.CavityLoops β hbar) (r : Q₀.Ω → Q.Ω), Measurable r ∧
        (∀ (k : Fin S.M) w t, Q.path k (r w) t = Q₀.path k w t) ∧
        Q.law = (ENNReal.ofReal Z)⁻¹ • ((Q₀.law.prod Y.law).withDensity fun z =>
          ENNReal.ofReal (W z)).map fun z => r z.1 :=
  ⟨LoopBathAux.integrable_bathWeight hS hbath hβ hħ hγ Q₀ Y,
    LoopBathAux.bathZ_pos hS hbath hβ hħ hγ Q₀ Y,
    LoopBathAux.dampedLoops hS hbath hβ hħ hγ Q₀ Y, id, measurable_id, fun _ _ _ => rfl, rfl⟩

/-- **Theorem 3.1(b), Eqs. (5)--(6), continuous imaginary time with explicit baths.** Let
`γ̂_k = bathKernel (bath k)` be the damping kernels of the given baths. Averaging the light--matter
and the cavity--bath weight over the undamped cavity loops and the bath loops gives `e^{-ΔS_eff/ħ}`,
up to a factor `Z` that depends neither on the matter nor on the couplings `λ_k`. -/
theorem loop_bath_partition_identity (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (hbath : ∀ k, (bath k).IsPhysical) (hγ : ∀ k ν, S.γhat k ν = bathKernel (bath k) ν)
    (Q₀ : S.undamped.CavityLoops β hbar) (Y : S.BathLoops β hbar bath)
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) :
    ∃ Z : ℝ, 0 < Z ∧ Z = ∫ z, Real.exp (-bathCouplingExponent Q₀ Y z) ∂(Q₀.law.prod Y.law) ∧
      ∀ E, MeasurableSet E →
        ∫ z in E ×ˢ Set.univ, Real.exp (-(undampedCouplingExponent X Q₀ (z.1, z.2.1) +
            bathCouplingExponent Q₀ Y z.2)) ∂(X.law.prod (Q₀.law.prod Y.law)) =
          Z * ∫ w in E, Real.exp (-(loopEffectiveAction X w) / hbar) ∂X.law := by
  refine ⟨LoopBathAux.bathZ Q₀ Y, LoopBathAux.bathZ_pos hS hbath hβ hħ hγ Q₀ Y, rfl,
    fun E _ => ?_⟩
  let Q := LoopBathAux.dampedLoops hS hbath hβ hħ hγ Q₀ Y
  have hfib := LoopBathAux.fiber_average hS hbath hβ hħ hγ hdip X Q₀ Y
  have hmC : Measurable (undampedCouplingExponent X Q₀) :=
    LoopAux.measurable_couplingExponent hS hdip X Q
  have hm : Measurable fun z : X.Ω × Q₀.Ω × Y.Ω =>
      Real.exp (-(undampedCouplingExponent X Q₀ (z.1, z.2.1) + bathCouplingExponent Q₀ Y z.2)) :=
    Real.measurable_exp.comp ((hmC.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      ).add ((LoopBathAux.measurable_bathCoupling Q₀ Y).comp measurable_snd)).neg
  have hle : ∀ w, Real.exp (-(loopEffectiveAction X w) / hbar) ≤ 1 := by
    intro w
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    exact div_nonneg ((loop_partition_identity hS hβ hħ hdip X Q).1 w) hħ.le
  have hwm := hm.stronglyMeasurable.integral_prod_right' (ν := Q₀.law.prod Y.law)
  simp only [(hfib _).2] at hwm
  have hwi : Integrable (fun w => LoopBathAux.bathZ Q₀ Y *
      Real.exp (-(loopEffectiveAction X w) / hbar)) X.law := by
    refine (integrable_const (LoopBathAux.bathZ Q₀ Y)).mono' hwm.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    have hZ := (LoopBathAux.bathZ_pos hS hbath hβ hħ hγ Q₀ Y).le
    rw [Real.norm_of_nonneg (mul_nonneg hZ (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hZ (hle w)
  have hint : Integrable (fun z : X.Ω × Q₀.Ω × Y.Ω =>
      Real.exp (-(undampedCouplingExponent X Q₀ (z.1, z.2.1) + bathCouplingExponent Q₀ Y z.2)))
      (X.law.prod (Q₀.law.prod Y.law)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun w => (hfib w).1, ?_⟩
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le, (hfib _).2]
    exact hwi
  have hr : (X.law.prod (Q₀.law.prod Y.law)).restrict (E ×ˢ Set.univ) =
      (X.law.restrict E).prod (Q₀.law.prod Y.law) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint2 := hint.restrict (s := E ×ˢ Set.univ)
  rw [hr] at hint2 ⊢
  rw [integral_prod _ hint2]
  simp only [(hfib _).2]
  rw [integral_const_mul]

end OpticalCavityChemistryParadox
