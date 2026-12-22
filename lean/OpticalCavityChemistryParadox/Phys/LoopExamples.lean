-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Loops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators
open MeasureTheory Filter

/-! ### Fourier coefficients of a single real harmonic -/

section Harmonic

variable {T : ℝ} [Fact (0 < T)]

private lemma continuous_integrable_circle {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle T → E} (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_memLp_circle {f : AddCircle T → ℝ} (hf : Continuous f) :
    MemLp f 2 AddCircle.haarAddCircle :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_fourier_mul_fourier (n m : ℤ) :
    ∫ t : AddCircle T, (fourier n t : ℂ) * fourier m t ∂AddCircle.haarAddCircle =
      if m = -n then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := T) m) (-n)
  rw [Pi.single_apply] at h
  simp only [fourierCoeff, neg_neg, smul_eq_mul] at h
  rw [h]
  simp only [eq_comm]

/-- Matsubara coefficients of the real harmonic `t ↦ Re (c e^{i ν_m t})`. -/
private lemma matsubaraCoeff_re (c : ℂ) (m n : ℤ) :
    matsubaraCoeff (fun t : AddCircle T => (c * fourier m t).re) n =
      ((if m = -n then c else 0) + (if m = n then (starRingEnd ℂ) c else 0)) / 2 := by
  have hpt : ∀ t : AddCircle T, (fourier n t : ℂ) * (((c * fourier m t).re : ℝ) : ℂ) =
      c / 2 * (fourier n t * fourier m t) +
        (starRingEnd ℂ) c / 2 * (fourier n t * fourier (-m) t) := by
    intro t
    rw [Complex.re_eq_add_conj, map_mul, fourier_neg]
    ring
  have hi : ∀ a b : ℤ, Integrable (fun t : AddCircle T => (fourier a t : ℂ) * fourier b t)
      AddCircle.haarAddCircle := fun a b =>
    continuous_integrable_circle ((map_continuous (fourier a)).mul (map_continuous (fourier b)))
  unfold matsubaraCoeff
  simp_rw [hpt]
  rw [integral_add ((hi n m).const_mul _) ((hi n (-m)).const_mul _), integral_const_mul,
    integral_const_mul, integral_fourier_mul_fourier, integral_fourier_mul_fourier]
  simp only [neg_inj]
  split_ifs <;> ring

/-- Mean square of a real harmonic over the circle. -/
private lemma integral_re_fourier_sq {m : ℤ} (hm : m ≠ 0) :
    ∫ t : AddCircle T, (fourier m t : ℂ).re ^ 2 ∂AddCircle.haarAddCircle = 1 / 2 := by
  have hpt : ∀ t : AddCircle T, (((fourier m t : ℂ).re ^ 2 : ℝ) : ℂ) =
      1 / 2 * (fourier m t * (((1 * fourier m t : ℂ).re : ℝ) : ℂ)) +
        1 / 2 * (fourier (-m) t * (((1 * fourier m t : ℂ).re : ℝ) : ℂ)) := by
    intro t
    rw [one_mul, fourier_neg, Complex.ofReal_pow]
    have h := Complex.re_eq_add_conj (fourier m t : ℂ)
    linear_combination ((fourier m t : ℂ).re : ℂ) * h
  have hc : ∀ a : ℤ, Integrable (fun t : AddCircle T =>
      (fourier a t : ℂ) * (((1 * fourier m t : ℂ).re : ℝ) : ℂ)) AddCircle.haarAddCircle := by
    intro a
    refine continuous_integrable_circle ((map_continuous (fourier a)).mul ?_)
    exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_const.mul (map_continuous (fourier m))))
  have h1 := matsubaraCoeff_re (T := T) 1 m m
  have h2 := matsubaraCoeff_re (T := T) 1 m (-m)
  have hne : m ≠ -m := by omega
  unfold matsubaraCoeff at h1 h2
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_add ((hc m).const_mul _) ((hc (-m)).const_mul _), integral_const_mul,
    integral_const_mul, h1, h2]
  simp [hne]
  norm_num

end Harmonic

/-! ### Proposition 3.4(i) -/

/-- One molecule with one coordinate `x`, dipole `x`, and one lossless mode of frequency `w`. -/
private noncomputable def tailSystem (w : ℝ) : PFSystem where
  N := 1
  M := 1
  d := fun _ => 1
  mass := fun _ _ => 1
  Vmol := fun _ _ => 0
  Vint := fun _ => 0
  u := fun _ _ => 1
  dipole := fun _ _ x => x 0
  ω := fun _ => w
  lam := fun _ => 1
  γhat := fun _ _ => 0

private lemma tailSystem_dip (w : ℝ) (k : Fin (tailSystem w).M) (x : (tailSystem w).Conf) :
    (tailSystem w).dip k x = x (0 : Fin 1) (0 : Fin 1) := by
  change ∑ i : Fin 1, (1 : ℝ) * x i (0 : Fin 1) = _
  simp

private lemma tailSystem_dip_add (w : ℝ) (k : Fin (tailSystem w).M) (x x' : (tailSystem w).Conf) :
    (tailSystem w).dip k (x + x') = (tailSystem w).dip k x + (tailSystem w).dip k x' := by
  rw [tailSystem_dip, tailSystem_dip, tailSystem_dip]
  rfl

private lemma tailSystem_isPhysical{w : ℝ} (hw : 0 < w) : (tailSystem w).IsPhysical where
  mass_pos := fun _ _ => one_pos
  ω_pos := fun _ => hw
  lam_nonneg := fun _ => zero_le_one
  γhat_nonneg := fun _ _ _ => le_rfl
  measurable_V := by
    change Measurable fun _ : (tailSystem w).Conf => (∑ _i : Fin 1, (0 : ℝ)) + 0
    exact measurable_const
  measurable_dip := fun k => by
    rw [show (tailSystem w).dip k = fun x => x (0 : Fin 1) (0 : Fin 1) from
      funext (tailSystem_dip w k)]
    exact (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (0 : Fin 1))

/-- The random loop `x(τ) = A cos(ν_m τ + φ)` with uniform phase `φ`. -/
private noncomputable def tailLoops (β hbar : ℝ) [Fact (0 < β * hbar)] (w A : ℝ) (m : ℤ) :
    (tailSystem w).MatterLoops β hbar where
  Ω := AddCircle (β * hbar)
  mΩ := inferInstance
  law := AddCircle.haarAddCircle
  prob := inferInstance
  path := fun a t _ _ => A * (fourier m (t + a) : ℂ).re
  continuous_path := fun a => continuous_pi fun _ => continuous_pi fun _ =>
    continuous_const.mul (Complex.continuous_re.comp
      ((map_continuous (fourier m)).comp (continuous_id.add continuous_const)))
  measurable_path := fun t => by
    have h : Measurable fun a : AddCircle (β * hbar) => A * (fourier m (t + a) : ℂ).re :=
      (continuous_const.mul (Complex.continuous_re.comp
        ((map_continuous (fourier m)).comp (continuous_const.add continuous_id)))).measurable
    exact measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => h
  rot := fun a w => w + a
  measurePreserving_rot := fun a => measurePreserving_add_right _ a
  path_rot := fun a w t => by
    have h : t + (w + a) = t + a + w := by abel
    simp only [h]

section Tail

variable (β hbar : ℝ) [Fact (0 < β * hbar)] (w A : ℝ) (m : ℤ)

private lemma tailLoops_dipPath (k : Fin (tailSystem w).M) (a : (tailLoops β hbar w A m).Ω)
    (t : AddCircle (β * hbar)) :
    (tailLoops β hbar w A m).dipPath k a t =
      A * (fourier m (t + (show AddCircle (β * hbar) from a)) : ℂ).re :=
  tailSystem_dip w k _

private lemma norm_fourier_apply {T : ℝ} (n : ℤ) (t : AddCircle T) : ‖(fourier n t : ℂ)‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma fourier_apply_add {T : ℝ} (n : ℤ) (t s : AddCircle T) :
    (fourier n (t + s) : ℂ) = fourier n t * fourier n s := by
  rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

private lemma tailLoops_fluct(hm : m ≠ 0) (k : Fin (tailSystem w).M) (t : AddCircle (β * hbar)) :
    Integrable (fun a => (tailLoops β hbar w A m).dipPath k a t ^ 2)
        (tailLoops β hbar w A m).law ∧
      ∫ a, (tailLoops β hbar w A m).dipPath k a t ^ 2 ∂(tailLoops β hbar w A m).law =
        A ^ 2 / 2 := by
  simp_rw [tailLoops_dipPath]
  change Integrable (fun a : AddCircle (β * hbar) => (A * (fourier m (t + a) : ℂ).re) ^ 2)
      AddCircle.haarAddCircle ∧
    ∫ a : AddCircle (β * hbar), (A * (fourier m (t + a) : ℂ).re) ^ 2 ∂AddCircle.haarAddCircle = _
  constructor
  · exact continuous_integrable_circle ((continuous_const.mul (Complex.continuous_re.comp
      ((map_continuous (fourier m)).comp (continuous_const.add continuous_id)))).pow 2)
  · rw [integral_add_left_eq_self
      (fun a : AddCircle (β * hbar) => (A * (fourier m a : ℂ).re) ^ 2) t]
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_re_fourier_sq hm]
    ring

private lemma tailLoops_dipMode (hm : m ≠ 0) (k : Fin (tailSystem w).M) (n : ℤ)
    (a : (tailLoops β hbar w A m).Ω) :
    ‖(tailLoops β hbar w A m).dipMode k n a‖ ^ 2 =
      if n = m ∨ n = -m then A ^ 2 / 4 else 0 := by
  have hpath : (tailLoops β hbar w A m).dipPath k a = fun t : AddCircle (β * hbar) =>
      ((A * fourier m (show AddCircle (β * hbar) from a) : ℂ) * fourier m t).re := by
    funext t
    rw [tailLoops_dipPath, mul_assoc, Complex.re_ofReal_mul, fourier_apply_add, mul_comm
      (fourier m t : ℂ)]
  have hc : ‖(A * fourier m (show AddCircle (β * hbar) from a) : ℂ)‖ ^ 2 = A ^ 2 := by
    rw [norm_mul, norm_fourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold PFSystem.MatterLoops.dipMode
  rw [hpath, matsubaraCoeff_re, norm_div, div_pow]
  generalize (A * fourier m (show AddCircle (β * hbar) from a) : ℂ) = c at hc
  by_cases h1 : n = m
  · have h2 : ¬ m = -n := by omega
    have h3 : ¬ n = -n := by omega
    subst h1
    simp [h3, hc]
    norm_num
  · by_cases h2 : n = -m
    · have h3 : m = -n := by omega
      have h4 : ¬ m = n := by omega
      rw [ite_eq_left h3, ite_eq_right h4, ite_eq_left (Or.inr h2), add_zero, hc]
      norm_num
    · have h3 : ¬ m = -n := by omega
      have h4 : ¬ m = n := by omega
      rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right (by tauto)]
      simp

private lemma tailLoops_tsum {m : ℤ} (hm : 0 < m) (hν : matsubaraFreq β hbar m = w) (hw : 0 < w)
    (k : Fin (tailSystem w).M) :
    ∑' n : {n : ℤ // n ≠ 0}, (tailSystem w).loopWeight β hbar k n *
        ∫ a, ‖(tailLoops β hbar w A m).dipMode k n a‖ ^ 2 ∂(tailLoops β hbar w A m).law =
      A ^ 2 / 4 := by
  have hm0 : m ≠ 0 := hm.ne'
  have hneg : matsubaraFreq β hbar (-m) = -w := by
    rw [← hν]; unfold matsubaraFreq; push_cast; ring
  have hint : ∀ n : ℤ, ∫ a, ‖(tailLoops β hbar w A m).dipMode k n a‖ ^ 2
      ∂(tailLoops β hbar w A m).law = if n = m ∨ n = -m then A ^ 2 / 4 else 0 := by
    intro n
    simp_rw [tailLoops_dipMode β hbar w A m hm0 k n]
    simp
  have hweight : ∀ n : ℤ, matsubaraFreq β hbar n ^ 2 = w ^ 2 →
      (tailSystem w).loopWeight β hbar k n = 1 / 2 := by
    intro n hn
    change matsubaraWeight w 0 (matsubaraFreq β hbar n) = 1 / 2
    unfold matsubaraWeight
    rw [hn]
    field_simp
    ring
  simp_rw [hint]
  have hne : (⟨m, hm0⟩ : {n : ℤ // n ≠ 0}) ≠ ⟨-m, neg_ne_zero.mpr hm0⟩ := by
    intro h
    have := congrArg Subtype.val h
    simp only at this
    omega
  rw [tsum_eq_sum (s := {(⟨m, hm0⟩ : {n : ℤ // n ≠ 0}), ⟨-m, neg_ne_zero.mpr hm0⟩}) ?_,
    Finset.sum_pair hne]
  · simp only [true_or, or_true, ite_true]
    rw [hweight m (by rw [hν]), hweight (-m) (by rw [hneg]; ring)]
    ring
  · intro n hn
    rw [ite_eq_right, mul_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hn
    exact hn

end Tail

private lemma exists_large_matsubaraFreq {β hbar : ℝ} (hT : 0 < β * hbar) {C : ℝ} (hC : 0 < C)
    (K : ℝ) : ∃ m : ℤ, 0 < m ∧ 0 < matsubaraFreq β hbar m ∧
      K / matsubaraFreq β hbar m ^ 2 < C := by
  have ha : 0 < 2 * Real.pi / (β * hbar) := by positivity
  have hν : ∀ j : ℕ, matsubaraFreq β hbar ((j : ℤ)) = 2 * Real.pi / (β * hbar) * j := by
    intro j; unfold matsubaraFreq; push_cast; ring
  have h1 : Tendsto (fun j : ℕ => matsubaraFreq β hbar (j : ℤ)) atTop atTop := by
    simp_rw [hν]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h2 : Tendsto (fun j : ℕ => K / matsubaraFreq β hbar (j : ℤ) ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp h1)
  obtain ⟨j, hj1, hj2, hj3⟩ := ((eventually_gt_atTop 0).and
    ((h1.eventually_gt_atTop 0).and (h2.eventually_lt_const hC))).exists
  exact ⟨j, by exact_mod_cast hj1, hj2, hj3⟩

/-- **Proposition 3.4(i), continuous imaginary time.** The fluctuation hypothesis alone gives no
`O(ω_k⁻²)` tail. For every `C > 0` and every constant `K` there is a system of one molecule with a
linear dipole (one mode in the proof) and a rotation-invariant matter loop law whose equal-time
dipole fluctuation equals `C` and whose weighted Matsubara sum exceeds `K/ω²`. -/
theorem no_uniform_matsubara_tail (β hbar : ℝ) (hβ : 0 < β) (hħ : 0 < hbar)
    [Fact (0 < β * hbar)] (C : ℝ) (hC : 0 < C) (K : ℝ) :
    ∃ (S : PFSystem) (_ : S.IsPhysical) (k : Fin S.M) (X : S.MatterLoops β hbar), S.N = 1 ∧
      (∀ x x' : S.Conf, S.dip k (x + x') = S.dip k x + S.dip k x') ∧
      (∀ t, Integrable (fun w => X.dipPath k w t ^ 2) X.law ∧
        ∫ w, X.dipPath k w t ^ 2 ∂X.law = C) ∧
      K / S.ω k ^ 2 < ∑' n : {n : ℤ // n ≠ 0},
        S.loopWeight β hbar k n * ∫ w, ‖X.dipMode k n w‖ ^ 2 ∂X.law := by
  obtain ⟨m, hm, hν, hK⟩ := exists_large_matsubaraFreq (mul_pos hβ hħ) (half_pos hC) K
  have hA : Real.sqrt (2 * C) ^ 2 = 2 * C := Real.sq_sqrt (by positivity)
  refine ⟨tailSystem (matsubaraFreq β hbar m), tailSystem_isPhysical hν, (0 : Fin 1),
    tailLoops β hbar _ (Real.sqrt (2 * C)) m, rfl, tailSystem_dip_add _ _, ?_, ?_⟩
  · intro t
    have h := tailLoops_fluct β hbar (matsubaraFreq β hbar m) (Real.sqrt (2 * C)) m hm.ne'
      (0 : Fin 1) t
    rw [hA] at h
    exact ⟨h.1, h.2.trans (by ring)⟩
  · have h := tailLoops_tsum β hbar (matsubaraFreq β hbar m) (Real.sqrt (2 * C)) hm rfl hν
      (0 : Fin 1)
    rw [hA] at h
    exact lt_of_lt_of_eq hK (Eq.trans (by ring) h.symm)

/-! ### Proposition 3.4(ii) -/

private lemma summable_one_div_int_sq_add {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => 1 / ((n : ℝ) ^ 2 + a ^ 2) := by
  have h1 : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have h2 : Summable fun n : ℤ => if n = 0 then 1 / a ^ 2 else 0 :=
    (hasSum_ite_eq (0 : ℤ) (1 / a ^ 2)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn; simp
  · have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [ite_eq_right hn, add_zero]
    exact one_div_le_one_div_of_le hn' (by nlinarith [sq_nonneg a])

/-- Partial fractions of the hyperbolic cotangent. -/
private lemma tsum_one_div_int_sq_add {a : ℝ} (ha : 0 < a) :
    ∑' n : ℤ, 1 / ((n : ℝ) ^ 2 + a ^ 2) =
      Real.pi / a * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) := by
  have hz : ((a : ℂ) * Complex.I) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have h := congrArg Complex.im hn
    simp at h
    exact ha.ne h
  have h := cot_series_rep hz
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hterm : ∀ n : ℕ+, 1 / ((a : ℂ) * Complex.I - n) + 1 / ((a : ℂ) * Complex.I + n) =
      -(2 * a * Complex.I) * ((1 / (((n : ℕ) : ℝ) ^ 2 + a ^ 2) : ℝ) : ℂ) := by
    intro n
    have hd1 : (a : ℂ) * Complex.I - n ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact ha.ne' this
    have hd2 : (a : ℂ) * Complex.I + n ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact ha.ne' this
    have hd3 : (((n : ℕ) : ℂ)) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 2 + a ^ 2 := by positivity
      exact_mod_cast this.ne'
    push_cast
    rw [one_div_add_one_div hd1 hd2, mul_one_div, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
    linear_combination (2 * (a : ℂ) ^ 3 * Complex.I) * Complex.I_sq
  simp_rw [hterm] at h
  rw [tsum_mul_left, ← Complex.ofReal_tsum] at h
  have hsinh : Real.sinh (Real.pi * a) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hcot : Complex.cot ((Real.pi : ℂ) * ((a : ℂ) * Complex.I)) =
      -Complex.I * ((Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a) : ℝ) : ℂ) := by
    have hs : ((Real.sinh (Real.pi * a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsinh
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I,
      Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.ofReal_div,
      div_eq_iff (mul_ne_zero hs Complex.I_ne_zero)]
    field_simp
    rw [Complex.I_sq]; ring
  rw [hcot] at h
  have hreal : Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) =
      1 / a + 2 * a * ∑' n : ℕ+, 1 / (((n : ℕ) : ℝ) ^ 2 + a ^ 2) := by
    apply Complex.ofReal_injective
    have hinv : 1 / ((a : ℂ) * Complex.I) = -Complex.I * (1 / (a : ℂ)) := by
      rw [div_eq_iff (mul_ne_zero hac Complex.I_ne_zero)]
      field_simp
      rw [Complex.I_sq]; ring
    rw [hinv] at h
    rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div 1 a,
      Complex.ofReal_mul 2 a, Complex.ofReal_one, Complex.ofReal_ofNat]
    refine mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) ?_
    linear_combination h
  have heven : Function.Even fun n : ℤ => 1 / ((n : ℝ) ^ 2 + a ^ 2) := by
    intro n; simp
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_one_div_int_sq_add ha)]
  simp only [Int.cast_natCast, Int.cast_zero]
  rw [div_mul_eq_mul_div, hreal]
  field_simp
  ring

namespace PFSystem

section Moments

variable {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]

/-- Second moment of a smeared cavity coordinate. -/
private lemma CavityLoops.smeared_sq (Y : S.CavityLoops β hbar) (k : Fin S.M)
    (f : C(AddCircle (β * hbar), ℝ)) :
    Integrable (fun w => (∫ t, Y.path k w t * f t ∂AddCircle.haarAddCircle) ^ 2) Y.law ∧
      ∫ w, (∫ t, Y.path k w t * f t ∂AddCircle.haarAddCircle) ^ 2 ∂Y.law =
        (Real.toNNReal (∑' n : ℤ, ‖matsubaraCoeff f n‖ ^ 2 /
          (β * (matsubaraFreq β hbar n ^ 2 +
            |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| + S.ω k ^ 2))) : ℝ) := by
  have hmeas : Measurable fun w => ∫ t, Y.path k w t * f t ∂AddCircle.haarAddCircle := by
    have h : Measurable fun z : Y.Ω × AddCircle (β * hbar) => Y.path k z.1 z.2 * f z.2 :=
      (Y.measurable_path k).mul ((map_continuous f).measurable.comp measurable_snd)
    exact (h.stronglyMeasurable.integral_prod_right'
      (ν := (AddCircle.haarAddCircle : Measure (AddCircle (β * hbar))))).measurable
  have hmap := Y.gaussian k f
  set v := Real.toNNReal (∑' n : ℤ, ‖matsubaraCoeff f n‖ ^ 2 /
          (β * (matsubaraFreq β hbar n ^ 2 +
            |matsubaraFreq β hbar n| * S.γhat k |matsubaraFreq β hbar n| + S.ω k ^ 2)))
  have hint : Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal 0 v) :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hval : ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = v := by
    have h := ProbabilityTheory.variance_of_integral_eq_zero (X := id)
      (μ := ProbabilityTheory.gaussianReal 0 v) aemeasurable_id
      (by simp)
    rw [ProbabilityTheory.variance_id_gaussianReal] at h
    exact h.symm
  rw [← hmap] at hint hval
  refine ⟨hint.comp_measurable hmeas, ?_⟩
  rw [← hval, integral_map hmeas.aemeasurable (by fun_prop)]

/-- `t ↦ cos(ν_n t)` on the circle. -/
private noncomputable def cosMode (n : ℤ) : C(AddCircle (β * hbar), ℝ) :=
  ⟨fun t => (1 * fourier n t : ℂ).re,
    Complex.continuous_re.comp (continuous_const.mul (map_continuous (fourier n)))⟩

/-- `t ↦ sin(ν_n t)` on the circle. -/
private noncomputable def sinMode (n : ℤ) : C(AddCircle (β * hbar), ℝ) :=
  ⟨fun t => (-Complex.I * fourier n t : ℂ).re,
    Complex.continuous_re.comp (continuous_const.mul (map_continuous (fourier n)))⟩

private lemma norm_sq_cos_add_sin (n j : ℤ) :
    ‖matsubaraCoeff (cosMode (β := β) (hbar := hbar) n) j‖ ^ 2 +
      ‖matsubaraCoeff (sinMode (β := β) (hbar := hbar) n) j‖ ^ 2 =
      (if j = -n then 1 / 2 else 0) + (if j = n then 1 / 2 else 0) := by
  have h1 : matsubaraCoeff (cosMode (β := β) (hbar := hbar) n) j = _ := matsubaraCoeff_re 1 n j
  have h2 : matsubaraCoeff (sinMode (β := β) (hbar := hbar) n) j = _ :=
    matsubaraCoeff_re (-Complex.I) n j
  rw [h1, h2]
  by_cases ha : j = -n <;> by_cases hb : j = n
  · have ha' : n = -j := by omega
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha', ite_eq_left hb.symm, ite_eq_left ha', ite_eq_left hb.symm]
    simp
    norm_num
  · have ha' : n = -j := by omega
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha', ite_eq_right (Ne.symm hb), ite_eq_left ha', ite_eq_right (Ne.symm hb)]
    simp
    norm_num
  · have ha' : ¬ n = -j := by omega
    rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha', ite_eq_left hb.symm, ite_eq_right ha', ite_eq_left hb.symm]
    simp
    norm_num
  · have ha' : ¬ n = -j := by omega
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha', ite_eq_right (Ne.symm hb), ite_eq_right ha', ite_eq_right (Ne.symm hb)]
    simp

omit [Fact (0 < β * hbar)] in
private lemma matsubaraFreq_neg_sq(n : ℤ) :
    matsubaraFreq β hbar (-n) ^ 2 = matsubaraFreq β hbar n ^ 2 := by
  unfold matsubaraFreq; push_cast; ring

/-- The two variances that belong to the index `n` add up to `1/(β(ν_n² + ω²))`. -/
private lemma tsum_cos_add_tsum_sin (w : ℝ) (n : ℤ) :
    (∑' j : ℤ, ‖matsubaraCoeff (cosMode (β := β) (hbar := hbar) n) j‖ ^ 2 /
        (β * (matsubaraFreq β hbar j ^ 2 + w ^ 2))) +
      ∑' j : ℤ, ‖matsubaraCoeff (sinMode (β := β) (hbar := hbar) n) j‖ ^ 2 /
        (β * (matsubaraFreq β hbar j ^ 2 + w ^ 2)) =
      1 / (β * (matsubaraFreq β hbar n ^ 2 + w ^ 2)) := by
  have hzero : ∀ j ∉ ({-n, n} : Finset ℤ),
      ‖matsubaraCoeff (cosMode (β := β) (hbar := hbar) n) j‖ ^ 2 = 0 ∧
      ‖matsubaraCoeff (sinMode (β := β) (hbar := hbar) n) j‖ ^ 2 = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h := norm_sq_cos_add_sin (β := β) (hbar := hbar) n j
    rw [ite_eq_right hj.1, ite_eq_right hj.2, add_zero] at h
    exact (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h
  have hs1 : Summable fun j : ℤ => ‖matsubaraCoeff (cosMode (β := β) (hbar := hbar) n) j‖ ^ 2 /
        (β * (matsubaraFreq β hbar j ^ 2 + w ^ 2)) :=
    summable_of_ne_finset_zero (s := {-n, n}) fun j hj => by rw [(hzero j hj).1, zero_div]
  have hs2 : Summable fun j : ℤ => ‖matsubaraCoeff (sinMode (β := β) (hbar := hbar) n) j‖ ^ 2 /
        (β * (matsubaraFreq β hbar j ^ 2 + w ^ 2)) :=
    summable_of_ne_finset_zero (s := {-n, n}) fun j hj => by rw [(hzero j hj).2, zero_div]
  rw [← hs1.tsum_add hs2]
  set x := 1 / 2 / (β * (matsubaraFreq β hbar n ^ 2 + w ^ 2)) with hx
  have hsum := (hasSum_ite_eq (-n) x).add (hasSum_ite_eq n x)
  have heq : ∀ j : ℤ, ‖matsubaraCoeff (cosMode (β := β) (hbar := hbar) n) j‖ ^ 2 /
        (β * (matsubaraFreq β hbar j ^ 2 + w ^ 2)) +
      ‖matsubaraCoeff (sinMode (β := β) (hbar := hbar) n) j‖ ^ 2 /
        (β * (matsubaraFreq β hbar j ^ 2 + w ^ 2)) =
      (if j = -n then x else 0) + (if j = n then x else 0) := by
    intro j
    rw [← add_div, norm_sq_cos_add_sin, add_div]
    congr 1
    · split_ifs with h
      · rw [h, matsubaraFreq_neg_sq]
      · exact zero_div _
    · split_ifs with h
      · rw [h]
      · exact zero_div _
  simp_rw [heq]
  rw [hsum.tsum_eq, hx, ← add_div]
  norm_num

/-- Parseval for one cavity path, in terms of the smeared coordinates. -/
private lemma CavityLoops.hasSum_smeared_sq (Y : S.CavityLoops β hbar) (k : Fin S.M) (w : Y.Ω) :
    HasSum (fun n : ℤ => (∫ t, Y.path k w t * cosMode n t ∂AddCircle.haarAddCircle) ^ 2 +
        (∫ t, Y.path k w t * sinMode n t ∂AddCircle.haarAddCircle) ^ 2)
      (∫ t, Y.path k w t ^ 2 ∂AddCircle.haarAddCircle) := by
  have hL := Y.memLp_path k w
  have hLc : MemLp (fun t => ((Y.path k w t : ℝ) : ℂ)) 2 AddCircle.haarAddCircle := hL.ofReal
  have hP := hasSum_sq_fourierCoeff (hLc.toLp _)
  have hright : ∫ t, ‖(hLc.toLp _) t‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ t, Y.path k w t ^ 2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hLc.coeFn_toLp] with t ht
    rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hright, fourierCoeff_congr_ae hLc.coeFn_toLp] at hP
  convert hP using 2 with n
  have hic : Integrable (fun t => Y.path k w t * cosMode n t) AddCircle.haarAddCircle :=
    hL.integrable_mul (continuous_memLp_circle (map_continuous (cosMode n)))
  have his : Integrable (fun t => Y.path k w t * sinMode n t) AddCircle.haarAddCircle :=
    hL.integrable_mul (continuous_memLp_circle (map_continuous (sinMode n)))
  have hcoeff : fourierCoeff (fun t => ((Y.path k w t : ℝ) : ℂ)) n =
      ((∫ t, Y.path k w t * cosMode n t ∂AddCircle.haarAddCircle : ℝ) : ℂ) -
        Complex.I * ((∫ t, Y.path k w t * sinMode n t ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_sub hic.ofReal (his.ofReal.const_mul _)]
    unfold fourierCoeff
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hre : cosMode n t = (fourier n t : ℂ).re := by
      change (1 * fourier n t : ℂ).re = _
      rw [one_mul]
    have him : sinMode n t = (fourier n t : ℂ).im := by
      change (-Complex.I * fourier n t : ℂ).re = _
      simp [Complex.mul_re]
    have hconj : (fourier (-n) t : ℂ) = ((fourier n t : ℂ).re : ℂ) -
        ((fourier n t : ℂ).im : ℂ) * Complex.I := by
      rw [fourier_neg]
      apply Complex.ext <;> simp
    simp only [smul_eq_mul]
    rw [hconj, hre, him]
    push_cast
    ring
  rw [hcoeff, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

end Moments

end PFSystem

/-- **Proposition 3.4(ii), quantum second moment of an uncoupled mode.** For a lossless mode, the
average of `q²` over the free cavity loop measure and over imaginary time is `ħ/(2ω) coth(βħω/2)`. -/
theorem quantum_second_moment (S : PFSystem) (hS : S.IsPhysical) (β hbar : ℝ) (hβ : 0 < β)
    (hħ : 0 < hbar) [Fact (0 < β * hbar)] (Y : S.CavityLoops β hbar) (k : Fin S.M)
    (hγ : ∀ ν, S.γhat k ν = 0) :
    ∫ w, (∫ t, Y.path k w t ^ 2 ∂AddCircle.haarAddCircle) ∂Y.law =
      hbar / (2 * S.ω k) *
        (Real.cosh (β * hbar * S.ω k / 2) / Real.sinh (β * hbar * S.ω k / 2)) := by
  have hω := hS.ω_pos k
  have hπ := Real.pi_pos
  set a : ℝ := β * hbar * S.ω k / (2 * Real.pi) with ha_def
  have ha : 0 < a := by positivity
  -- the variance that belongs to the Matsubara index `n`
  have hvar : ∀ n : ℤ, 1 / (β * (matsubaraFreq β hbar n ^ 2 + S.ω k ^ 2)) =
      β * hbar ^ 2 / (4 * Real.pi ^ 2) * (1 / ((n : ℝ) ^ 2 + a ^ 2)) := by
    intro n
    have h1 : matsubaraFreq β hbar n ^ 2 + S.ω k ^ 2 =
        (2 * Real.pi / (β * hbar)) ^ 2 * ((n : ℝ) ^ 2 + a ^ 2) := by
      rw [ha_def]; unfold matsubaraFreq; field_simp
    have h2 : 0 < (n : ℝ) ^ 2 + a ^ 2 := by positivity
    rw [h1]
    field_simp
    ring
  have hmom : ∀ n : ℤ,
      Integrable (fun w => (∫ t, Y.path k w t * PFSystem.cosMode n t ∂AddCircle.haarAddCircle) ^ 2 +
        (∫ t, Y.path k w t * PFSystem.sinMode n t ∂AddCircle.haarAddCircle) ^ 2) Y.law ∧
      ∫ w, ((∫ t, Y.path k w t * PFSystem.cosMode n t ∂AddCircle.haarAddCircle) ^ 2 +
        (∫ t, Y.path k w t * PFSystem.sinMode n t ∂AddCircle.haarAddCircle) ^ 2) ∂Y.law =
      1 / (β * (matsubaraFreq β hbar n ^ 2 + S.ω k ^ 2)) := by
    intro n
    obtain ⟨hi1, he1⟩ := Y.smeared_sq k (PFSystem.cosMode n)
    obtain ⟨hi2, he2⟩ := Y.smeared_sq k (PFSystem.sinMode n)
    refine ⟨hi1.add hi2, ?_⟩
    rw [integral_add hi1 hi2, he1, he2, ← PFSystem.tsum_cos_add_tsum_sin (S.ω k) n]
    simp only [hγ, mul_zero, add_zero]
    rw [Real.coe_toNNReal _ (tsum_nonneg fun j => by positivity),
      Real.coe_toNNReal _ (tsum_nonneg fun j => by positivity)]
  have hsum : Summable fun n : ℤ => 1 / (β * (matsubaraFreq β hbar n ^ 2 + S.ω k ^ 2)) := by
    simp_rw [hvar]
    exact (summable_one_div_int_sq_add ha).mul_left _
  have hswap := hasSum_integral_of_summable_integral_norm (μ := Y.law) (fun n => (hmom n).1) (by
    refine hsum.congr fun n => ?_
    rw [← (hmom n).2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    exact (Real.norm_of_nonneg (by positivity)).symm)
  simp_rw [fun w => (Y.hasSum_smeared_sq k w).tsum_eq, fun n => (hmom n).2, hvar] at hswap
  rw [← hswap.tsum_eq, tsum_mul_left, tsum_one_div_int_sq_add ha]
  have hπa : Real.pi * a = β * hbar * S.ω k / 2 := by
    rw [ha_def]; field_simp
  rw [hπa, ← mul_assoc]
  congr 1
  rw [ha_def]
  field_simp
  ring

end OpticalCavityChemistryParadox
