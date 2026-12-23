-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Core
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace OpticalCavityChemistryParadox.Proofs

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ### Part A: Complex Hermitian Loewner Monotonicity and Matrix Accretivity -/

private lemma star_dotProduct_eq {M : ℕ} (u v : Fin M → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma re_star_dot_comm {M : ℕ} (u v : Fin M → ℂ) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  rw [← star_dotProduct_eq u v, Complex.star_def, Complex.conj_re]

private lemma posDef_isUnit_complex {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosDef) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv_ne
    rw [hv_eq, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact IsUnit.mk0 _ hdet

private lemma hermitian_dot_comm_re {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (u w : Fin M → ℂ) :
    (star u ⬝ᵥ A.mulVec w).re = (star w ⬝ᵥ A.mulVec u).re := by
  have h1 : star u ⬝ᵥ A.mulVec w = star (A.mulVec u) ⬝ᵥ w := by
    rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
  rw [h1, re_star_dot_comm (A.mulVec u) w]

private lemma hermitian_quad_im_zero {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (u : Fin M → ℂ) :
    (star u ⬝ᵥ A.mulVec u).im = 0 := by
  have hconj : star (star u ⬝ᵥ A.mulVec u) = star u ⬝ᵥ A.mulVec u := by
    rw [star_dotProduct_eq u (A.mulVec u), Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
  have him := congr_arg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma loewner_inv_le_complex {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ x : Fin M → ℂ, (star x ⬝ᵥ A.mulVec x).re ≤ (star x ⬝ᵥ B.mulVec x).re)
    (v : Fin M → ℂ) :
    (star v ⬝ᵥ B⁻¹.mulVec v).re ≤ (star v ⬝ᵥ A⁻¹.mulVec v).re := by
  have hAu : A.mulVec (A⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_isUnit_complex hA)),
      Matrix.one_mulVec]
  have hBw : B.mulVec (B⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_isUnit_complex hB)),
      Matrix.one_mulVec]
  set u := A⁻¹.mulVec v
  set w := B⁻¹.mulVec v
  have hquad_nn : 0 ≤ (star (u - w) ⬝ᵥ A.mulVec (u - w)).re := by
    by_cases h0 : u - w = 0
    · simp [h0]
    · exact le_of_lt (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 h0)).1
  have hcross1 : (star u ⬝ᵥ A.mulVec w).re = (star w ⬝ᵥ v).re := by
    rw [hermitian_dot_comm_re hA.isHermitian u w, hAu]
  have hexp : (star (u - w) ⬝ᵥ A.mulVec (u - w)).re =
      (star u ⬝ᵥ v).re - 2 * (star w ⬝ᵥ v).re + (star w ⬝ᵥ A.mulVec w).re := by
    rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, hAu, hcross1]
    ring
  have hle : (star w ⬝ᵥ A.mulVec w).re ≤ (star w ⬝ᵥ v).re := by
    have := hAB w
    rwa [hBw] at this
  rw [← re_star_dot_comm u v, ← re_star_dot_comm w v]
  linarith

private lemma accretivity_re_bounds {M : ℕ} (Z H S : Matrix (Fin M) (Fin M) ℂ)
    (hZeq : Z = H + Complex.I • S) (hH : H.PosDef) (hS : S.IsHermitian) :
    IsUnit Z ∧
    ∀ v : Fin M → ℂ,
      0 ≤ (star v ⬝ᵥ Z⁻¹.mulVec v).re ∧
      (star v ⬝ᵥ Z⁻¹.mulVec v).re ≤ (star v ⬝ᵥ H⁻¹.mulVec v).re := by
  have hS_re_zero : ∀ u : Fin M → ℂ, (star u ⬝ᵥ (Complex.I • S).mulVec u).re = 0 := by
    intro u
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, hermitian_quad_im_zero hS u, neg_zero]
  have hZre : ∀ u : Fin M → ℂ, (star u ⬝ᵥ Z.mulVec u).re = (star u ⬝ᵥ H.mulVec u).re := by
    intro u
    rw [hZeq, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hS_re_zero u, add_zero]
  have hZunit : IsUnit Z := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : Z.det ≠ 0 := by
      intro h0
      obtain ⟨u, hu_ne, hu_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have h1 := hZre u
      rw [hu_eq, dotProduct_zero, Complex.zero_re] at h1
      have hpos := (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hu_ne)).1
      linarith
    exact IsUnit.mk0 _ hdet
  refine ⟨hZunit, fun v => ?_⟩
  set u := Z⁻¹.mulVec v
  have hZu : Z.mulVec u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZunit),
      Matrix.one_mulVec]
  have hv_re : (star v ⬝ᵥ u).re = (star u ⬝ᵥ H.mulVec u).re := by
    rw [re_star_dot_comm v u, ← hZu, hZre u]
  have hnn : 0 ≤ (star v ⬝ᵥ u).re := by
    rw [hv_re]
    by_cases hu0 : u = 0
    · simp [hu0]
    · exact le_of_lt (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hu0)).1
  have hHinv_mul : H⁻¹ * H = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_isUnit_complex hH))
  have hH_mul_inv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_isUnit_complex hH))
  have hHinv_pd : H⁻¹.PosDef := hH.inv
  have hSu_nn : 0 ≤ (star (S.mulVec u) ⬝ᵥ H⁻¹.mulVec (S.mulVec u)).re := by
    by_cases h0 : S.mulVec u = 0
    · simp [h0]
    · exact le_of_lt (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hHinv_pd).2 h0)).1
  have hexp : (star v ⬝ᵥ H⁻¹.mulVec v).re =
      (star u ⬝ᵥ H.mulVec u).re + (star (S.mulVec u) ⬝ᵥ H⁻¹.mulVec (S.mulVec u)).re := by
    have hv_eq : v = H.mulVec u + Complex.I • S.mulVec u := by
      rw [← hZu, hZeq, Matrix.add_mulVec, Matrix.smul_mulVec]
    have hHinv_v : H⁻¹.mulVec v = u + Complex.I • H⁻¹.mulVec (S.mulVec u) := by
      rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hHinv_mul, Matrix.one_mulVec,
        Matrix.mulVec_smul]
    have hstar_v : star v = star (H.mulVec u) + (-Complex.I) • star (S.mulVec u) := by
      rw [hv_eq, star_add, star_smul, Complex.star_def, Complex.conj_I]
    have hdot_expand : star v ⬝ᵥ H⁻¹.mulVec v =
        (star (H.mulVec u) ⬝ᵥ u) +
        Complex.I * (star (H.mulVec u) ⬝ᵥ H⁻¹.mulVec (S.mulVec u)) +
        (-Complex.I) * (star (S.mulVec u) ⬝ᵥ u) +
        ((-Complex.I) * Complex.I) * (star (S.mulVec u) ⬝ᵥ H⁻¹.mulVec (S.mulVec u)) := by
      rw [hstar_v, hHinv_v, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    have ht1 : star (H.mulVec u) ⬝ᵥ u = star u ⬝ᵥ H.mulVec u := by
      rw [Matrix.star_mulVec, hH.isHermitian.eq, ← Matrix.dotProduct_mulVec]
    have ht2 : star (H.mulVec u) ⬝ᵥ H⁻¹.mulVec (S.mulVec u) = star u ⬝ᵥ S.mulVec u := by
      rw [Matrix.star_mulVec, hH.isHermitian.eq, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hH_mul_inv, Matrix.one_mulVec]
    have ht3 : star (S.mulVec u) ⬝ᵥ u = star u ⬝ᵥ S.mulVec u := by
      rw [Matrix.star_mulVec, hS.eq, ← Matrix.dotProduct_mulVec]
    have hI2 : (-Complex.I) * Complex.I = 1 := by simp
    rw [hdot_expand, ht1, ht2, ht3, hI2, one_mul]
    have hcancel : star u ⬝ᵥ H.mulVec u + Complex.I * (star u ⬝ᵥ S.mulVec u) +
        -Complex.I * (star u ⬝ᵥ S.mulVec u) + star (S.mulVec u) ⬝ᵥ H⁻¹.mulVec (S.mulVec u) =
        star u ⬝ᵥ H.mulVec u + star (S.mulVec u) ⬝ᵥ H⁻¹.mulVec (S.mulVec u) := by ring
    rw [hcancel, Complex.add_re]
  exact ⟨hnn, by linarith⟩

/-! ### Part B: Exact Hyperbolic Integrals `∫_0^∞ x² sech² x dx` and `∫_0^∞ x⁴ sech² x dx` -/

private lemma summable_nat_add_one_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n + 1 : ℝ) * r ^ n) := by
  let s : ℝ := (1 + r) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_lt : s < 1 := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  have hratio : r / s < 1 := (div_lt_one hs_pos).mpr hrs
  have h1 : ∀ n : ℕ, (n + 1 : ℝ) * (r / s) ^ n ≤ 1 / (1 - r / s) := by
    intro n
    have hq : 0 < 1 - r / s := by linarith
    have hs_div_r_sub_nn : 0 ≤ s / r - 1 := sub_nonneg.mpr (le_of_lt ((one_lt_div hr0).mpr hrs))
    have hge : 1 + (n : ℝ) * (s / r - 1) ≤ (s / r) ^ n := by
      have hber := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ s / r - 1) n
      simpa [add_sub_cancel] using hber
    have hpos1 : 0 < 1 + (n : ℝ) * (s / r - 1) := by positivity
    have hpow : (r / s) ^ n ≤ (1 + (n : ℝ) * (s / r - 1))⁻¹ := by
      rw [show (r / s) ^ n = ((s / r) ^ n)⁻¹ by rw [← inv_pow, inv_div]]
      exact inv_anti₀ hpos1 hge
    have hbound : (n + 1 : ℝ) * (r / s) ^ n ≤ (n + 1 : ℝ) / (1 + (n : ℝ) * (s / r - 1)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    refine hbound.trans ?_
    rw [div_le_div_iff₀ hpos1 hq]
    have hdiff : (s / r - 1) - (1 - r / s) = (s - r) ^ 2 / (r * s) := by
      field_simp [ne_of_gt hr0, ne_of_gt hs_pos]
    have hge' : 1 - r / s ≤ s / r - 1 := by
      have : 0 ≤ (s - r) ^ 2 / (r * s) := by positivity
      linarith
    have hmul : (n : ℝ) * (1 - r / s) ≤ (n : ℝ) * (s / r - 1) :=
      mul_le_mul_of_nonneg_left hge' (Nat.cast_nonneg n)
    have hlt1 : 1 - r / s ≤ 1 := by
      have : 0 < r / s := div_pos hr0 hs_pos
      linarith
    nlinarith
  have hgeom : Summable (fun n : ℕ => (1 / (1 - r / s)) * s ^ n) :=
    (summable_geometric_of_lt_one (le_of_lt hs_pos) hs_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hrew : (n + 1 : ℝ) * r ^ n = ((n + 1 : ℝ) * (r / s) ^ n) * s ^ n := by
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n (ne_of_gt hs_pos))]
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (h1 n) (pow_nonneg (le_of_lt hs_pos) n)

private lemma hasSum_one_div_cosh_sq (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => 4 * (-1 : ℝ) ^ n * (n + 1 : ℝ) * Real.exp (-2 * (n + 1 : ℝ) * x))
      (1 / (Real.cosh x) ^ 2) := by
  set r : ℝ := Real.exp (-2 * x)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_abs : |(-r)| < 1 := by
    rw [abs_neg, abs_of_pos hr_pos]; exact hr_lt
  have h1r_ne : 1 + r ≠ 0 := by linarith
  have hgeom : HasSum (fun n : ℕ => (-r) ^ n) (1 + r)⁻¹ := by
    have h := hasSum_geometric_of_abs_lt_one hr_abs
    simpa [sub_neg_eq_add] using h
  have hsumm_g : Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n + 1 : ℝ) * r ^ n)
      (summable_nat_add_one_mul_pow hr_pos hr_lt) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)),
      abs_of_nonneg (pow_nonneg (le_of_lt hr_pos) n)]
  have hshift : (1 + r) * (∑' n : ℕ, (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ n) = (1 + r)⁻¹ := by
    have hsum1 : ∑' n : ℕ, (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ n =
        1 + ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (n + 2 : ℝ) * r ^ (n + 1) := by
      rw [hsumm_g.tsum_eq_zero_add]
      simp only [pow_zero, Nat.cast_zero, zero_add, mul_one, Nat.cast_add, Nat.cast_one]
      congr 1; apply tsum_congr; intro n; ring
    have hmul_r : r * (∑' n : ℕ, (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ n) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ (n + 1) := by
      rw [← tsum_mul_left]
      apply tsum_congr; intro n; rw [pow_succ]; ring
    have hs1 : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * (n + 2 : ℝ) * r ^ (n + 1)) := by
      have := hsumm_g.comp_injective Nat.succ_injective
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      ring
    have hs2 : Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ (n + 1)) := by
      have := hsumm_g.mul_left r
      refine this.congr fun n => by rw [pow_succ]; ring
    have hadd : (1 + r) * (∑' n : ℕ, (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ n) =
        1 + ∑' n : ℕ, (-r) ^ (n + 1) := by
      rw [add_mul, one_mul, hmul_r, hsum1, add_assoc, ← hs1.tsum_add hs2]
      congr 1; apply tsum_congr; intro n
      have hpow : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
      rw [hpow, show -r = (-1 : ℝ) * r by ring, mul_pow, pow_succ (-1 : ℝ)]
      ring
    rw [hadd]
    have hgeo_shift : 1 + ∑' n : ℕ, (-r) ^ (n + 1) = ∑' n : ℕ, (-r) ^ n := by
      rw [hgeom.summable.tsum_eq_zero_add, pow_zero]
    rw [hgeo_shift, hgeom.tsum_eq]
  have hval : ∑' n : ℕ, (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ n = (1 + r)⁻¹ ^ 2 := by
    apply mul_left_cancel₀ h1r_ne
    rw [hshift, sq, ← mul_assoc, mul_inv_cancel₀ h1r_ne, one_mul]
  have hcosh_eq : 1 / (Real.cosh x) ^ 2 = 4 * r * (1 + r)⁻¹ ^ 2 := by
    rw [Real.cosh_eq]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have h1 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    have h2 : r = (Real.exp x)⁻¹ ^ 2 := by
      simp only [r]
      rw [show -2 * x = (-x) + (-x) by ring, Real.exp_add, Real.exp_neg, sq]
    rw [h1, h2]
    have hexp_ne : Real.exp x ≠ 0 := ne_of_gt hexp_pos
    have hden_ne : 1 + (Real.exp x)⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp [hexp_ne, hden_ne]
    ring
  have hfinal := hsumm_g.hasSum.mul_left (4 * r)
  rw [hval, ← hcosh_eq] at hfinal
  refine hfinal.congr_fun fun n => ?_
  have hexp_pow : r ^ (n + 1) = Real.exp (-2 * (n + 1 : ℝ) * x) := by
    simp only [r, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [show 4 * r * ((-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ n) =
    4 * (-1 : ℝ) ^ n * (n + 1 : ℝ) * r ^ (n + 1) by rw [pow_succ]; ring, hexp_pow]

private lemma tendsto_pow_mul_exp_neg (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-a * x)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hcomp : Tendsto (fun x : ℝ => (a * x) ^ k * Real.exp (-(a * x))) atTop (nhds 0) :=
    h.comp (tendsto_id.const_mul_atTop ha)
  have hdiv := hcomp.div_const (a ^ k)
  rw [zero_div] at hdiv
  refine hdiv.congr fun x => ?_
  have hane : a ^ k ≠ 0 := pow_ne_zero k (ne_of_gt ha)
  rw [mul_pow, show -(a * x) = -a * x by ring]
  field_simp [hane]

private lemma integrable_and_integral_sq_mul_exp_neg (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-a * x)) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-a * x) = 2 / a ^ 3 := by
  let F : ℝ → ℝ := fun x => -(x ^ 2 / a + 2 * x / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (x ^ 2 * Real.exp (-a * x)) x := by
    intro x _
    have hpoly : HasDerivAt (fun t : ℝ => -(t ^ 2 / a + 2 * t / a ^ 2 + 2 / a ^ 3))
        (-(2 * x / a + 2 / a ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / a) (2 * x / a) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).div_const a
      have h2 : HasDerivAt (fun t : ℝ => 2 * t / a ^ 2) (2 / a ^ 2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).div_const (a ^ 2)
      have h3 : HasDerivAt (fun _ : ℝ => 2 / a ^ 3) 0 x := hasDerivAt_const x _
      convert ((h1.add h2).add h3).neg using 1
      ring
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
      have hlin : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      simpa [mul_comm] using hlin.exp
    convert hpoly.mul hexp using 1
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp [hane]; ring
  have htend : Tendsto F atTop (nhds 0) := by
    have h2 := (tendsto_pow_mul_exp_neg 2 a ha).div_const a
    have h1 := ((tendsto_pow_mul_exp_neg 1 a ha).const_mul 2).div_const (a ^ 2)
    have h0 := ((tendsto_pow_mul_exp_neg 0 a ha).const_mul 2).div_const (a ^ 3)
    have hsum := ((h2.add h1).add h0).neg
    simp only [zero_div, mul_zero, add_zero, neg_zero] at hsum
    refine hsum.congr fun x => ?_
    simp only [F, pow_zero, pow_one, one_mul]; ring
  have hint : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-a * x)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun x _ => mul_nonneg (sq_nonneg x) (le_of_lt (Real.exp_pos _))) htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hF0 : F 0 = -(2 / a ^ 3) := by
    simp [F]
  rw [hF0, zero_sub, neg_neg] at hval
  exact ⟨hint, hval⟩

private lemma integrable_and_integral_pow_four_mul_exp_neg (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ 4 * Real.exp (-a * x)) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-a * x) = 24 / a ^ 5 := by
  let F : ℝ → ℝ := fun x =>
    -(x ^ 4 / a + 4 * x ^ 3 / a ^ 2 + 12 * x ^ 2 / a ^ 3 + 24 * x / a ^ 4 + 24 / a ^ 5) *
      Real.exp (-a * x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (x ^ 4 * Real.exp (-a * x)) x := by
    intro x _
    have hpoly : HasDerivAt
        (fun t : ℝ => -(t ^ 4 / a + 4 * t ^ 3 / a ^ 2 + 12 * t ^ 2 / a ^ 3 +
          24 * t / a ^ 4 + 24 / a ^ 5))
        (-(4 * x ^ 3 / a + 12 * x ^ 2 / a ^ 2 + 24 * x / a ^ 3 + 24 / a ^ 4)) x := by
      have h4 : HasDerivAt (fun t : ℝ => t ^ 4 / a) (4 * x ^ 3 / a) x := by
        simpa using (hasDerivAt_pow 4 x).div_const a
      have h3 : HasDerivAt (fun t : ℝ => 4 * t ^ 3 / a ^ 2) (12 * x ^ 2 / a ^ 2) x := by
        convert ((hasDerivAt_pow 3 x).const_mul 4).div_const (a ^ 2) using 1; ring
      have h2 : HasDerivAt (fun t : ℝ => 12 * t ^ 2 / a ^ 3) (24 * x / a ^ 3) x := by
        convert ((hasDerivAt_pow 2 x).const_mul 12).div_const (a ^ 3) using 1; ring
      have h1 : HasDerivAt (fun t : ℝ => 24 * t / a ^ 4) (24 / a ^ 4) x := by
        simpa using ((hasDerivAt_id x).const_mul 24).div_const (a ^ 4)
      have h0 : HasDerivAt (fun _ : ℝ => 24 / a ^ 5) 0 x := hasDerivAt_const x _
      convert ((((h4.add h3).add h2).add h1).add h0).neg using 1
      ring
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
      have hlin : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      simpa [mul_comm] using hlin.exp
    convert hpoly.mul hexp using 1
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp [hane]; ring
  have htend : Tendsto F atTop (nhds 0) := by
    have h4 := (tendsto_pow_mul_exp_neg 4 a ha).div_const a
    have h3 := ((tendsto_pow_mul_exp_neg 3 a ha).const_mul 4).div_const (a ^ 2)
    have h2 := ((tendsto_pow_mul_exp_neg 2 a ha).const_mul 12).div_const (a ^ 3)
    have h1 := ((tendsto_pow_mul_exp_neg 1 a ha).const_mul 24).div_const (a ^ 4)
    have h0 := ((tendsto_pow_mul_exp_neg 0 a ha).const_mul 24).div_const (a ^ 5)
    have hsum := ((((h4.add h3).add h2).add h1).add h0).neg
    simp only [zero_div, mul_zero, add_zero, neg_zero] at hsum
    refine hsum.congr fun x => ?_
    simp only [F, pow_zero, pow_one, one_mul]; ring
  have hint : IntegrableOn (fun x : ℝ => x ^ 4 * Real.exp (-a * x)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun x _ => mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))) htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hF0 : F 0 = -(24 / a ^ 5) := by
    simp [F]
  rw [hF0, zero_sub, neg_neg] at hval
  exact ⟨hint, hval⟩

private lemma tsum_alt_zeta_from_zeta (k : ℕ) (hk : 2 ≤ k) (S : ℝ)
    (hZ : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) S) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ k = (1 - 2 / (2 : ℝ) ^ k) * S := by
  have hk0 : k ≠ 0 := by omega
  have hshift : HasSum (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ) ^ k) S := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k)).mpr hZ
    have hsum0 : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ k = 0 := by
      simp [zero_pow hk0]
    rw [hsum0, sub_zero] at h1
    exact h1.congr_fun fun n => by push_cast; rfl
  let g : ℕ → ℝ := fun n => (1 : ℝ) / (n + 1 : ℝ) ^ k
  let a : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ k
  have hg_sum : Summable g := hshift.summable
  have hg_even : Summable (fun m : ℕ => g (2 * m)) :=
    hg_sum.comp_injective (fun x y (h : 2 * x = 2 * y) => by omega)
  have hg_odd : Summable (fun m : ℕ => g (2 * m + 1)) :=
    hg_sum.comp_injective (fun x y (h : 2 * x + 1 = 2 * y + 1) => by omega)
  have ha_even : Summable (fun m : ℕ => a (2 * m)) :=
    hg_even.congr fun m => by simp only [a, g, pow_mul, neg_one_sq, one_pow]
  have ha_odd : Summable (fun m : ℕ => a (2 * m + 1)) :=
    hg_odd.neg.congr fun m => by
      simp only [a, g]
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_div]
  have hodd_val : ∑' m : ℕ, g (2 * m + 1) = S / (2 : ℝ) ^ k := by
    have h := hshift.div_const ((2 : ℝ) ^ k)
    rw [← h.tsum_eq]
    apply tsum_congr; intro m
    simp only [g]
    have hbase : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * ((m : ℝ) + 1) := by push_cast; ring
    rw [hbase, mul_pow, div_div, mul_comm]
  have hsplit_pos : (∑' m : ℕ, g (2 * m)) + (∑' m : ℕ, g (2 * m + 1)) = S := by
    rw [← hshift.tsum_eq, ← tsum_even_add_odd hg_even hg_odd]
  have hsplit_alt : ∑' n : ℕ, a n = (∑' m : ℕ, g (2 * m)) - (∑' m : ℕ, g (2 * m + 1)) := by
    rw [← tsum_even_add_odd ha_even ha_odd, sub_eq_add_neg]
    congr 1
    · apply tsum_congr; intro m; simp only [a, g, pow_mul, neg_one_sq, one_pow]
    · rw [← tsum_neg]; apply tsum_congr; intro m
      simp only [a, g]
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_div]
  change ∑' n : ℕ, a n = (1 - 2 / (2 : ℝ) ^ k) * S
  rw [hsplit_alt]
  have heven_val : ∑' m : ℕ, g (2 * m) = S - S / (2 : ℝ) ^ k := by linarith
  rw [heven_val, hodd_val]
  ring

private lemma integral_sq_div_cosh_sq :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 2 / (Real.cosh x) ^ 2 = Real.pi ^ 2 / 12 := by
  let f : ℕ → ℝ → ℝ := fun n x =>
    4 * (-1 : ℝ) ^ n * (n + 1 : ℝ) * (x ^ 2 * Real.exp (-2 * (n + 1 : ℝ) * x))
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n =>
    (by fun_prop : Continuous (f n)).aestronglyMeasurable
  have hf_int_norm : ∀ n : ℕ,
      ∫⁻ x in Set.Ioi (0 : ℝ), ‖f n x‖ₑ = ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ) ^ 2) := by
    intro n
    have ha : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    have hnorm : ∀ x ∈ Set.Ioi (0 : ℝ),
        ‖f n x‖ = (4 * (n + 1 : ℝ)) * (x ^ 2 * Real.exp (-(2 * (n + 1 : ℝ)) * x)) := by
      intro x _
      simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ)),
        abs_of_nonneg (sq_nonneg x), abs_of_pos (Real.exp_pos _)]
      congr 1; ring_nf
    have hbi := integrable_and_integral_sq_mul_exp_neg (2 * (n + 1 : ℝ)) ha
    calc
      ∫⁻ x in Set.Ioi (0 : ℝ), ‖f n x‖ₑ
          = ∫⁻ x in Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((4 * (n + 1 : ℝ)) * (x ^ 2 * Real.exp (-(2 * (n + 1 : ℝ)) * x))) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
            rw [← ofReal_norm, hnorm x hx]
      _ = ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ),
            (4 * (n + 1 : ℝ)) * (x ^ 2 * Real.exp (-(2 * (n + 1 : ℝ)) * x))) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hbi.1.const_mul _)]
            exact ae_of_all _ fun x => by positivity
      _ = ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ) ^ 2) := by
            rw [integral_const_mul, hbi.2]
            congr 1
            have hn : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hn]; ring
  have hsum_ne_top : (∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖f n x‖ₑ) ≠ ⊤ := by
    simp_rw [hf_int_norm]
    have hs : Summable (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ) ^ 2) := by
      have h0 : (1 : ℝ) / (0 : ℝ) ^ 2 = 0 := by norm_num
      have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
        have := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hasSum_zeta_two
        simpa [Finset.sum_range_one, h0] using this
      exact h1.summable.congr fun n => by push_cast; rfl
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hpw : ∀ x ∈ Set.Ioi (0 : ℝ), x ^ 2 / (Real.cosh x) ^ 2 = ∑' n : ℕ, f n x := by
    intro x hx
    have h := (hasSum_one_div_cosh_sq x hx).mul_left (x ^ 2)
    rw [show x ^ 2 * (1 / (Real.cosh x) ^ 2) = x ^ 2 / (Real.cosh x) ^ 2 by ring] at h
    rw [← h.tsum_eq]
    apply tsum_congr; intro n; simp only [f]; ring
  calc
    ∫ x in Set.Ioi (0 : ℝ), x ^ 2 / (Real.cosh x) ^ 2
        = ∫ x in Set.Ioi (0 : ℝ), ∑' n : ℕ, f n x :=
          setIntegral_congr_fun measurableSet_Ioi hpw
    _ = ∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), f n x :=
          integral_tsum hf_meas hsum_ne_top
    _ = ∑' n : ℕ, (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 2 := by
          apply tsum_congr; intro n
          simp only [f]
          have hrew : (fun x : ℝ => 4 * (-1 : ℝ) ^ n * (n + 1 : ℝ) *
              (x ^ 2 * Real.exp (-2 * (n + 1 : ℝ) * x))) =
              fun x : ℝ => (4 * (-1 : ℝ) ^ n * (n + 1 : ℝ)) *
                (x ^ 2 * Real.exp (-(2 * (n + 1 : ℝ)) * x)) := by
            ext x; ring_nf
          rw [hrew, integral_const_mul, (integrable_and_integral_sq_mul_exp_neg (2 * (n + 1 : ℝ)) (by positivity)).2]
          have hn : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hn]; ring
    _ = Real.pi ^ 2 / 12 := by
          rw [tsum_alt_zeta_from_zeta 2 (le_refl 2) (Real.pi ^ 2 / 6) hasSum_zeta_two]
          ring

private lemma integral_pow_four_div_cosh_sq :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (Real.cosh x) ^ 2 = 7 * Real.pi ^ 4 / 240 := by
  let f : ℕ → ℝ → ℝ := fun n x =>
    4 * (-1 : ℝ) ^ n * (n + 1 : ℝ) * (x ^ 4 * Real.exp (-2 * (n + 1 : ℝ) * x))
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n =>
    (by fun_prop : Continuous (f n)).aestronglyMeasurable
  have hf_int_norm : ∀ n : ℕ,
      ∫⁻ x in Set.Ioi (0 : ℝ), ‖f n x‖ₑ = ENNReal.ofReal ((3 : ℝ) / (n + 1 : ℝ) ^ 4) := by
    intro n
    have ha : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    have hnorm : ∀ x ∈ Set.Ioi (0 : ℝ),
        ‖f n x‖ = (4 * (n + 1 : ℝ)) * (x ^ 4 * Real.exp (-(2 * (n + 1 : ℝ)) * x)) := by
      intro x _
      simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4), abs_of_pos (Real.exp_pos _)]
      congr 1; ring_nf
    have hbi := integrable_and_integral_pow_four_mul_exp_neg (2 * (n + 1 : ℝ)) ha
    calc
      ∫⁻ x in Set.Ioi (0 : ℝ), ‖f n x‖ₑ
          = ∫⁻ x in Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((4 * (n + 1 : ℝ)) * (x ^ 4 * Real.exp (-(2 * (n + 1 : ℝ)) * x))) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
            rw [← ofReal_norm, hnorm x hx]
      _ = ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ),
            (4 * (n + 1 : ℝ)) * (x ^ 4 * Real.exp (-(2 * (n + 1 : ℝ)) * x))) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hbi.1.const_mul _)]
            exact ae_of_all _ fun x => by positivity
      _ = ENNReal.ofReal ((3 : ℝ) / (n + 1 : ℝ) ^ 4) := by
            rw [integral_const_mul, hbi.2]
            congr 1
            have hn : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hn]; ring
  have hsum_ne_top : (∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖f n x‖ₑ) ≠ ⊤ := by
    simp_rw [hf_int_norm]
    have hs : Summable (fun n : ℕ => (3 : ℝ) / (n + 1 : ℝ) ^ 4) := by
      have h0 : (1 : ℝ) / (0 : ℝ) ^ 4 = 0 := by norm_num
      have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
        have := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4)).mpr hasSum_zeta_four
        simpa [Finset.sum_range_one, h0] using this
      have hs1 := h1.summable.congr fun n => by push_cast; rfl
      exact (hs1.mul_left 3).congr fun n => by ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hpw : ∀ x ∈ Set.Ioi (0 : ℝ), x ^ 4 / (Real.cosh x) ^ 2 = ∑' n : ℕ, f n x := by
    intro x hx
    have h := (hasSum_one_div_cosh_sq x hx).mul_left (x ^ 4)
    rw [show x ^ 4 * (1 / (Real.cosh x) ^ 2) = x ^ 4 / (Real.cosh x) ^ 2 by ring] at h
    rw [← h.tsum_eq]
    apply tsum_congr; intro n; simp only [f]; ring
  calc
    ∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (Real.cosh x) ^ 2
        = ∫ x in Set.Ioi (0 : ℝ), ∑' n : ℕ, f n x :=
          setIntegral_congr_fun measurableSet_Ioi hpw
    _ = ∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), f n x :=
          integral_tsum hf_meas hsum_ne_top
    _ = ∑' n : ℕ, 3 * ((-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 4) := by
          apply tsum_congr; intro n
          simp only [f]
          have hrew : (fun x : ℝ => 4 * (-1 : ℝ) ^ n * (n + 1 : ℝ) *
              (x ^ 4 * Real.exp (-2 * (n + 1 : ℝ) * x))) =
              fun x : ℝ => (4 * (-1 : ℝ) ^ n * (n + 1 : ℝ)) *
                (x ^ 4 * Real.exp (-(2 * (n + 1 : ℝ)) * x)) := by
            ext x; ring_nf
          rw [hrew, integral_const_mul, (integrable_and_integral_pow_four_mul_exp_neg (2 * (n + 1 : ℝ)) (by positivity)).2]
          have hn : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hn]; ring
    _ = 3 * ∑' n : ℕ, (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 4 := tsum_mul_left
    _ = 7 * Real.pi ^ 4 / 240 := by
          rw [tsum_alt_zeta_from_zeta 4 (by norm_num) (Real.pi ^ 4 / 90) hasSum_zeta_four]
          ring

private lemma continuous_pow_div_cosh_sq (k : ℕ) :
    Continuous (fun x : ℝ => x ^ k / (Real.cosh x) ^ 2) :=
  (continuous_pow k).div (Real.continuous_cosh.pow 2) fun x =>
    ne_of_gt (sq_pos_of_pos (Real.cosh_pos x))

private lemma integrable_sq_div_cosh_sq :
    IntegrableOn (fun x : ℝ => x ^ 2 / (Real.cosh x) ^ 2) (Set.Ioi 0) := by
  have hdom : ∀ x ∈ Set.Ioi (0 : ℝ), ‖x ^ 2 / (Real.cosh x) ^ 2‖ ≤ 4 * (x ^ 2 * Real.exp (-2 * x)) := by
    intro x _
    have hcosh : Real.exp x / 2 ≤ Real.cosh x := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
    have hpos : 0 < Real.exp x / 2 := by positivity
    have hsq : (Real.exp x / 2) ^ 2 ≤ (Real.cosh x) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hpos) hcosh 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      x ^ 2 / (Real.cosh x) ^ 2 ≤ x ^ 2 / (Real.exp x / 2) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos hpos) hsq
      _ = 4 * (x ^ 2 * Real.exp (-2 * x)) := by
        rw [show -2 * x = -(x + x) by ring, Real.exp_neg, Real.exp_add]
        field_simp [ne_of_gt (Real.exp_pos x)]; ring
  refine ((integrable_and_integral_sq_mul_exp_neg 2 two_pos).1.const_mul 4).mono'
    (continuous_pow_div_cosh_sq 2).aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi hdom

private lemma integrable_pow_four_div_cosh_sq :
    IntegrableOn (fun x : ℝ => x ^ 4 / (Real.cosh x) ^ 2) (Set.Ioi 0) := by
  have hdom : ∀ x ∈ Set.Ioi (0 : ℝ), ‖x ^ 4 / (Real.cosh x) ^ 2‖ ≤ 4 * (x ^ 4 * Real.exp (-2 * x)) := by
    intro x _
    have hcosh : Real.exp x / 2 ≤ Real.cosh x := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
    have hpos : 0 < Real.exp x / 2 := by positivity
    have hsq : (Real.exp x / 2) ^ 2 ≤ (Real.cosh x) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hpos) hcosh 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      x ^ 4 / (Real.cosh x) ^ 2 ≤ x ^ 4 / (Real.exp x / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) hsq
      _ = 4 * (x ^ 4 * Real.exp (-2 * x)) := by
        rw [show -2 * x = -(x + x) by ring, Real.exp_neg, Real.exp_add]
        field_simp [ne_of_gt (Real.exp_pos x)]; ring
  refine ((integrable_and_integral_pow_four_mul_exp_neg 2 two_pos).1.const_mul 4).mono'
    (continuous_pow_div_cosh_sq 4).aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi hdom

/-! ### Main Theorem: Theorem 3.3(a) Part 3 -/

theorem thm_3_3a_pgh_accretivity_bound
    {M Nspec : ℕ} (MC ω_b : ℝ) (hMC : 0 < MC) (hω_b : 0 < ω_b)
    (ω γ lam v : Fin M → ℝ) (hω : ∀ k, 0 < ω k) (hγ : ∀ k, 0 < γ k)
    (u : Fin M → Fin Nspec → ℝ)
    (χ : Fin Nspec → ℝ → ℂ)
    (hpassive : ∀ j w, 0 < w → 0 ≤ w * (χ j w).im) :
    let K_re : ℝ → ℝ := fun w =>
      (matrixDysonKernel MC v
        (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u (fun j => χ j w))
        (-Complex.I * (w : ℂ))).re
    (∀ w : ℝ, 0 < w →
      IsUnit (1 + cavityDysonDiag ω γ (-Complex.I * (w : ℂ)) *
        spectatorLambda lam u (fun j => χ j w)) ∧
      0 ≤ K_re w ∧
      K_re w ≤ MC⁻¹ * ∑ k : Fin M, (v k) ^ 2 * ((γ k ^ 2 + w ^ 2) / (γ k * ω k ^ 2))) ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 / (Real.cosh x) ^ 2 = Real.pi ^ 2 / 12) ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (Real.cosh x) ^ 2 = 7 * Real.pi ^ 4 / 240) ∧
    (AEStronglyMeasurable K_re (volume.restrict (Set.Ioi (0 : ℝ))) →
      0 ≤ (1 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w * K_re w ∧
      (1 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w * K_re w ≤
        ∑ k : Fin M, ((v k) ^ 2 / (MC * ω k ^ 2)) *
          ((4 / 3 : ℝ) * ω_b * γ k + (28 / 15 : ℝ) * ω_b ^ 3 / γ k)) := by
  dsimp only
  have hpoint : ∀ w : ℝ, 0 < w →
      IsUnit (1 + cavityDysonDiag ω γ (-Complex.I * (w : ℂ)) *
        spectatorLambda lam u (fun j => χ j w)) ∧
      0 ≤ (matrixDysonKernel MC v
        (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u (fun j => χ j w))
        (-Complex.I * (w : ℂ))).re ∧
      (matrixDysonKernel MC v
        (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u (fun j => χ j w))
        (-Complex.I * (w : ℂ))).re ≤
        MC⁻¹ * ∑ k : Fin M, (v k) ^ 2 * ((γ k ^ 2 + w ^ 2) / (γ k * ω k ^ 2)) := by
    intro w hw
    set z : ℂ := -Complex.I * (w : ℂ)
    have hz_sq : z ^ 2 = -((w ^ 2 : ℝ) : ℂ) := by
      simp only [z, mul_pow, neg_sq, Complex.I_sq, neg_one_mul]
      push_cast; rfl
    have hz_ne : z ≠ 0 := by
      simp only [z, ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
        false_or]
      exact ne_of_gt hw
    set D : Matrix (Fin M) (Fin M) ℂ := cavityDysonDiag ω γ z
    set Λ : Matrix (Fin M) (Fin M) ℂ := spectatorLambda lam u (fun j => χ j w)
    have hnum_ne : ∀ k : Fin M, z ^ 2 + z * (γ k : ℂ) ≠ 0 := by
      intro k h0
      have him := congr_arg Complex.im h0
      rw [hz_sq] at him
      simp only [z, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, Complex.ofReal_re, Complex.zero_im, neg_zero, zero_add] at him
      nlinarith [hγ k]
    have hden_ne : ∀ k : Fin M, z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2 ≠ 0 := by
      intro k h0
      have him := congr_arg Complex.im h0
      rw [hz_sq, ← Complex.ofReal_pow] at him
      simp only [z, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, Complex.ofReal_re, Complex.zero_im, neg_zero, zero_add,
        add_zero] at him
      nlinarith [hγ k]
    have hd_ne : ∀ k : Fin M, cavityDysonScalar (ω k) (γ k) z ≠ 0 := fun k =>
      div_ne_zero (hnum_ne k) (hden_ne k)
    have hDinv_re : ∀ k : Fin M,
        (z * (cavityDysonScalar (ω k) (γ k) z)⁻¹).re = γ k * ω k ^ 2 / (γ k ^ 2 + w ^ 2) := by
      intro k
      unfold cavityDysonScalar
      have hzg_ne : z + (γ k : ℂ) ≠ 0 := by
        intro h0
        have hre := congr_arg Complex.re h0
        simp only [z, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
        linarith [hγ k]
      have hgw : (γ k ^ 2 + w ^ 2 : ℝ) ≠ 0 := by positivity
      have hgwC : ((γ k ^ 2 + w ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgw
      have hprod : (z + (γ k : ℂ)) * ((γ k : ℂ) + Complex.I * (w : ℂ)) =
          ((γ k ^ 2 + w ^ 2 : ℝ) : ℂ) := by
        simp only [z]
        push_cast
        linear_combination -(w : ℂ) ^ 2 * Complex.I_sq
      have halg : z * ((z ^ 2 + z * (γ k : ℂ)) / (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2))⁻¹ =
          z + (ω k : ℂ) ^ 2 * ((γ k : ℂ) + Complex.I * (w : ℂ)) / ((γ k ^ 2 + w ^ 2 : ℝ) : ℂ) := by
        rw [inv_div]
        have h1 : z * ((z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2) / (z ^ 2 + z * (γ k : ℂ))) =
            z + (ω k : ℂ) ^ 2 / (z + (γ k : ℂ)) := by
          apply mul_right_cancel₀ (hnum_ne k)
          rw [mul_assoc, div_mul_cancel₀ _ (hnum_ne k), add_mul]
          have hfac : z ^ 2 + z * (γ k : ℂ) = (z + (γ k : ℂ)) * z := by ring
          have hcancel : (ω k : ℂ) ^ 2 / (z + (γ k : ℂ)) * ((z + (γ k : ℂ)) * z) =
              (ω k : ℂ) ^ 2 * z := by
            rw [← mul_assoc, div_mul_cancel₀ _ hzg_ne]
          calc
            z * (z ^ 2 + z * (γ k : ℂ) + (ω k : ℂ) ^ 2)
                = z * (z ^ 2 + z * (γ k : ℂ)) + (ω k : ℂ) ^ 2 * z := by ring
            _ = z * (z ^ 2 + z * (γ k : ℂ)) + (ω k : ℂ) ^ 2 / (z + (γ k : ℂ)) * ((z + (γ k : ℂ)) * z) := by
                  rw [hcancel]
            _ = z * (z ^ 2 + z * (γ k : ℂ)) + (ω k : ℂ) ^ 2 / (z + (γ k : ℂ)) * (z ^ 2 + z * (γ k : ℂ)) := by
                  rw [← hfac]
        rw [h1]
        congr 1
        apply mul_right_cancel₀ hzg_ne
        apply mul_right_cancel₀ hgwC
        have hL : (ω k : ℂ) ^ 2 / (z + (γ k : ℂ)) * (z + (γ k : ℂ)) * ((γ k ^ 2 + w ^ 2 : ℝ) : ℂ) =
            (ω k : ℂ) ^ 2 * ((γ k ^ 2 + w ^ 2 : ℝ) : ℂ) := by
          rw [div_mul_cancel₀ _ hzg_ne]
        have hR : (ω k : ℂ) ^ 2 * ((γ k : ℂ) + Complex.I * (w : ℂ)) / ((γ k ^ 2 + w ^ 2 : ℝ) : ℂ) *
            (z + (γ k : ℂ)) * ((γ k ^ 2 + w ^ 2 : ℝ) : ℂ) =
            (ω k : ℂ) ^ 2 * ((γ k : ℂ) + Complex.I * (w : ℂ)) * (z + (γ k : ℂ)) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hgwC]
        rw [hL, hR, ← hprod]
        ring
      rw [halg, Complex.add_re]
      have hzre : z.re = 0 := by simp [z]
      rw [hzre, zero_add, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
      ring
    set Dinv : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.diagonal (fun k => (cavityDysonScalar (ω k) (γ k) z)⁻¹)
    have hDDinv : D * Dinv = 1 := by
      ext i j
      simp only [D, Dinv, cavityDysonDiag, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd_ne i)]
      · simp [hij]
    have hDinvD : Dinv * D = 1 := by
      ext i j
      simp only [D, Dinv, cavityDysonDiag, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hd_ne i)]
      · simp [hij]
    set Z : Matrix (Fin M) (Fin M) ℂ := z • (Dinv + Λ)
    set H : Matrix (Fin M) (Fin M) ℂ := ((1 / 2 : ℝ) : ℂ) • (Z + Zᴴ)
    set S : Matrix (Fin M) (Fin M) ℂ := (-(Complex.I / 2)) • (Z - Zᴴ)
    have hZeq : Z = H + Complex.I • S := by
      ext i j
      simp only [H, S, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast
      linear_combination ((1 / 2 : ℂ) * (Z i j - Zᴴ i j)) * Complex.I_sq
    have hH_herm : H.IsHermitian := by
      ext i j
      simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        star_mul', star_add, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    have hS_herm : S.IsHermitian := by
      ext i j
      simp only [S, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        star_mul', star_sub, Complex.star_def, starRingEnd_self_apply]
      have hconj : (starRingEnd ℂ) (-(Complex.I / 2)) = Complex.I / 2 := by
        simp [map_neg, map_div₀, map_ofNat]; ring
      rw [hconj]; ring
    set h_cav : Fin M → ℝ := fun k => γ k * ω k ^ 2 / (γ k ^ 2 + w ^ 2)
    have h_cav_pos : ∀ k, 0 < h_cav k := fun k =>
      div_pos (mul_pos (hγ k) (sq_pos_of_pos (hω k))) (by positivity)
    set H_cav : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun k => (h_cav k : ℂ))
    have hH_cav_pd : H_cav.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext i j
        simp only [H_cav, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · intro x hx
        obtain ⟨k0, hk0⟩ : ∃ k0, x k0 ≠ 0 := by
          by_contra h; push Not at h; exact hx (funext h)
        have hval : star x ⬝ᵥ H_cav.mulVec x =
            ((∑ k : Fin M, h_cav k * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
          simp only [H_cav, dotProduct, Matrix.mulVec_diagonal, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        rw [hval, Complex.pos_iff]
        refine ⟨?_, (Complex.ofReal_im (∑ k : Fin M, h_cav k * ‖x k‖ ^ 2)).symm⟩
        rw [Complex.ofReal_re]
        exact Finset.sum_pos' (fun k _ => mul_nonneg (le_of_lt (h_cav_pos k)) (sq_nonneg _))
          ⟨k0, Finset.mem_univ k0,
            mul_pos (h_cav_pos k0) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk0))⟩
    have hH_ge : ∀ x : Fin M → ℂ, (star x ⬝ᵥ H_cav.mulVec x).re ≤ (star x ⬝ᵥ H.mulVec x).re := by
      intro x
      have hHre : (star x ⬝ᵥ H.mulVec x).re = (star x ⬝ᵥ Z.mulVec x).re := by
        have h1 : star x ⬝ᵥ H.mulVec x =
            ((1 / 2 : ℝ) : ℂ) * (star x ⬝ᵥ Z.mulVec x + star (star x ⬝ᵥ Z.mulVec x)) := by
          simp only [H, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
            smul_eq_mul]
          congr 2
          calc
            star x ⬝ᵥ Zᴴ.mulVec x = (star x ᵥ* Zᴴ) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
            _ = star (Z.mulVec x) ⬝ᵥ x := by rw [← Matrix.star_mulVec]
            _ = star (star x ⬝ᵥ Z.mulVec x) := (star_dotProduct_eq x (Z.mulVec x)).symm
        rw [h1, Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      rw [hHre]
      have hZsplit : star x ⬝ᵥ Z.mulVec x =
          (star x ⬝ᵥ (z • Dinv).mulVec x) + (star x ⬝ᵥ (z • Λ).mulVec x) := by
        simp only [Z, smul_add, Matrix.add_mulVec, dotProduct_add]
      rw [hZsplit, Complex.add_re]
      have h1 : (star x ⬝ᵥ (z • Dinv).mulVec x).re = (star x ⬝ᵥ H_cav.mulVec x).re := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        simp only [Dinv, H_cav, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply,
          Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hn : star (x k) * x k = ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hL : z * (star (x k) * ((cavityDysonScalar (ω k) (γ k) z)⁻¹ * x k)) =
            (z * (cavityDysonScalar (ω k) (γ k) z)⁻¹) * ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
          rw [← hn]; ring
        have hR : star (x k) * ((h_cav k : ℂ) * x k) = ((h_cav k * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← hn]; ring
        rw [hL, hR, Complex.re_mul_ofReal, hDinv_re k, Complex.ofReal_re]
      have h2 : 0 ≤ (star x ⬝ᵥ (z • Λ).mulVec x).re := by
        have hrew : star x ⬝ᵥ (z • Λ).mulVec x =
            ∑ j : Fin Nspec,
              (z * χ j w) * ((‖∑ k : Fin M, ((lam k * u k j : ℝ) : ℂ) * x k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          have hnorm_j : ∀ j : Fin Nspec,
              ((‖∑ k : Fin M, ((lam k * u k j : ℝ) : ℂ) * x k‖ ^ 2 : ℝ) : ℂ) =
              ∑ k : Fin M, ∑ k' : Fin M,
                (lam k : ℂ) * (lam k' : ℂ) * (u k j : ℂ) * (u k' j : ℂ) * star (x k) * x k' := by
            intro j
            have hn : ((‖∑ k : Fin M, ((lam k * u k j : ℝ) : ℂ) * x k‖ ^ 2 : ℝ) : ℂ) =
                star (∑ k : Fin M, ((lam k * u k j : ℝ) : ℂ) * x k) *
                  (∑ k' : Fin M, ((lam k' * u k' j : ℝ) : ℂ) * x k') := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
            rw [hn, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ => ?_
            rw [star_mul', Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          simp_rw [hnorm_j, Finset.mul_sum]
          calc
            z * (star x ⬝ᵥ Λ.mulVec x)
                = ∑ k : Fin M, ∑ k' : Fin M, ∑ j : Fin Nspec,
                    (z * χ j w) * ((lam k : ℂ) * (lam k' : ℂ) * (u k j : ℂ) * (u k' j : ℂ) * star (x k) * x k') := by
                  simp only [Λ, spectatorLambda, dotProduct, Matrix.mulVec, Matrix.of_apply,
                    Pi.star_apply]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k' _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin Nspec, ∑ k : Fin M, ∑ k' : Fin M,
                  (z * χ j w) * ((lam k : ℂ) * (lam k' : ℂ) * (u k j : ℂ) * (u k' j : ℂ) * star (x k) * x k') := by
                  trans ∑ k : Fin M, ∑ j : Fin Nspec, ∑ k' : Fin M,
                    (z * χ j w) * ((lam k : ℂ) * (lam k' : ℂ) * (u k j : ℂ) * (u k' j : ℂ) * star (x k) * x k')
                  · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
                  · exact Finset.sum_comm
        rw [hrew, Complex.re_sum]
        refine Finset.sum_nonneg fun j _ => ?_
        rw [Complex.re_mul_ofReal]
        have hzχ : (z * χ j w).re = w * (χ j w).im := by
          simp [z, Complex.mul_re]
        rw [hzχ]
        exact mul_nonneg (hpassive j w hw) (sq_nonneg _)
      linarith
    have hH_pd : H.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hH_herm, fun x hx => ?_⟩
      have hpos := (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hH_cav_pd).2 hx)).1
      exact Complex.pos_iff.mpr ⟨lt_of_lt_of_le hpos (hH_ge x), (hermitian_quad_im_zero hH_herm x).symm⟩
    obtain ⟨hZunit, hZacc⟩ := accretivity_re_bounds Z H S hZeq hH_pd hS_herm
    have hfac : 1 + D * Λ = z⁻¹ • (D * Z) := by
      simp only [Z, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz_ne, one_smul,
        Matrix.mul_add, hDDinv]
    have hDunit : IsUnit D := ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩
    have h1DL_unit : IsUnit (1 + D * Λ) := by
      rw [hfac]
      have hsmul : z⁻¹ • (D * Z) = (z⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) * (D * Z) := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [hsmul]
      refine IsUnit.mul ?_ (hDunit.mul hZunit)
      exact ⟨⟨z⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ), z • (1 : Matrix (Fin M) (Fin M) ℂ),
        by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hz_ne, one_smul],
        by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]⟩, rfl⟩
    have hinv_eq : (1 + D * Λ)⁻¹ * D = z • Z⁻¹ := by
      have hmul : (1 + D * Λ) * ((z • Z⁻¹) * Dinv) = 1 := by
        rw [hfac, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ hz_ne, one_smul, Matrix.mul_assoc D Z, ← Matrix.mul_assoc Z,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZunit), Matrix.one_mul, hDDinv]
      have hinv : (1 + D * Λ)⁻¹ = (z • Z⁻¹) * Dinv := Matrix.inv_eq_right_inv hmul
      rw [hinv, Matrix.mul_assoc, hDinvD, Matrix.mul_one]
    have hK_eq : matrixDysonKernel MC v D Λ z =
        (MC : ℂ)⁻¹ * (star (fun k => (v k : ℂ)) ⬝ᵥ Z⁻¹.mulVec (fun k => (v k : ℂ))) := by
      unfold matrixDysonKernel
      rw [hinv_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hstarv : star (fun k : Fin M => (v k : ℂ)) = fun k => (v k : ℂ) := by
        ext k; simp
      rw [hstarv]
      have hMCne : (MC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hMC)
      field_simp [hz_ne, hMCne]
    have hKre_eq : (matrixDysonKernel MC v D Λ z).re =
        MC⁻¹ * (star (fun k => (v k : ℂ)) ⬝ᵥ Z⁻¹.mulVec (fun k => (v k : ℂ))).re := by
      rw [hK_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hH_cav_inv : H_cav⁻¹ = Matrix.diagonal (fun k => ((h_cav k)⁻¹ : ℂ)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      simp only [H_cav, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (h_cav_pos i)))
      · simp [hij]
    have hacc := hZacc (fun k => (v k : ℂ))
    have hloew := loewner_inv_le_complex hH_cav_pd hH_pd hH_ge (fun k => (v k : ℂ))
    have hdiag_val : (star (fun k => (v k : ℂ)) ⬝ᵥ H_cav⁻¹.mulVec (fun k => (v k : ℂ))).re =
        ∑ k : Fin M, (v k) ^ 2 * ((γ k ^ 2 + w ^ 2) / (γ k * ω k ^ 2)) := by
      rw [hH_cav_inv]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hstar : star (v k : ℂ) = (v k : ℂ) := by simp
      rw [hstar]
      have hrew : (v k : ℂ) * (((h_cav k)⁻¹ : ℂ) * (v k : ℂ)) =
          (((v k) ^ 2 * (h_cav k)⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, Complex.ofReal_re]
      simp only [h_cav, inv_div]
    refine ⟨h1DL_unit, ?_, ?_⟩
    · rw [hKre_eq]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hMC)) hacc.1
    · rw [hKre_eq]
      exact mul_le_mul_of_nonneg_left (hacc.2.trans (hloew.trans_eq hdiag_val))
        (inv_nonneg.mpr (le_of_lt hMC))
  refine ⟨hpoint, integral_sq_div_cosh_sq, integral_pow_four_div_cosh_sq, ?_⟩
  intro hmeas
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hωb_ne : ω_b ≠ 0 := ne_of_gt hω_b
  have hscale : 0 < Real.pi / (2 * ω_b) := div_pos Real.pi_pos (by linarith)
  have hcont_sep : Continuous (separatrixVelSq ω_b) := by
    unfold separatrixVelSq
    exact (continuous_const.mul (continuous_pow 2)).div
      (continuous_const.mul ((Real.continuous_cosh.comp
        ((continuous_const.mul continuous_id).div_const _)).pow 2))
      fun w => ne_of_gt (mul_pos (sq_pos_of_pos hω_b) (sq_pos_of_pos (Real.cosh_pos _)))
  have hint_v0 : IntegrableOn (fun w : ℝ => separatrixVelSq ω_b w) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w = (4 / 3 : ℝ) * Real.pi * ω_b := by
    have hcomp : ∀ w : ℝ, separatrixVelSq ω_b w =
        8 * ((Real.pi / (2 * ω_b) * w) ^ 2 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2) := by
      intro w
      unfold separatrixVelSq
      field_simp [hpi_ne, hωb_ne]; ring
    have hint1 : IntegrableOn
        (fun w : ℝ => (Real.pi / (2 * ω_b) * w) ^ 2 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2)
        (Set.Ioi 0) := by
      have hdom : ∀ w ∈ Set.Ioi (0 : ℝ),
          ‖(Real.pi / (2 * ω_b) * w) ^ 2 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2‖ ≤
            (4 * (Real.pi / (2 * ω_b)) ^ 2) * (w ^ 2 * Real.exp (-(2 * (Real.pi / (2 * ω_b))) * w)) := by
        intro w _
        set u := Real.pi / (2 * ω_b) * w
        have hcosh : Real.exp u / 2 ≤ Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
        have hpos : 0 < Real.exp u / 2 := by positivity
        have hsq : (Real.exp u / 2) ^ 2 ≤ (Real.cosh u) ^ 2 := pow_le_pow_left₀ (le_of_lt hpos) hcosh 2
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          u ^ 2 / (Real.cosh u) ^ 2 ≤ u ^ 2 / (Real.exp u / 2) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg u) (sq_pos_of_pos hpos) hsq
          _ = 4 * (u ^ 2 * Real.exp (-2 * u)) := by
            rw [show -2 * u = -(u + u) by ring, Real.exp_neg, Real.exp_add]
            field_simp [ne_of_gt (Real.exp_pos u)]; ring
          _ = (4 * (Real.pi / (2 * ω_b)) ^ 2) * (w ^ 2 * Real.exp (-(2 * (Real.pi / (2 * ω_b))) * w)) := by
            simp only [u]; rw [mul_pow, show -2 * (Real.pi / (2 * ω_b) * w) = -(2 * (Real.pi / (2 * ω_b))) * w by ring]; ring
      refine ((integrable_and_integral_sq_mul_exp_neg (2 * (Real.pi / (2 * ω_b))) (by positivity)).1.const_mul
          (4 * (Real.pi / (2 * ω_b)) ^ 2)).mono'
        ((continuous_pow_div_cosh_sq 2).comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioi hdom
    have hint_eq : IntegrableOn (fun w : ℝ => separatrixVelSq ω_b w) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint1.const_mul 8) (fun w _ => (hcomp w).symm) measurableSet_Ioi
    refine ⟨hint_eq, ?_⟩
    calc
      ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w
          = ∫ w in Set.Ioi (0 : ℝ),
              8 * ((Real.pi / (2 * ω_b) * w) ^ 2 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2) :=
            setIntegral_congr_fun measurableSet_Ioi fun w _ => hcomp w
      _ = 8 * ∫ w in Set.Ioi (0 : ℝ),
            (Real.pi / (2 * ω_b) * w) ^ 2 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2 :=
            integral_const_mul _ _
      _ = 8 * ((Real.pi / (2 * ω_b))⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 / (Real.cosh x) ^ 2) := by
            congr 1
            have h := integral_comp_mul_left_Ioi
              (fun x : ℝ => x ^ 2 / (Real.cosh x) ^ 2) (0 : ℝ) hscale
            simpa [mul_zero] using h
      _ = (4 / 3 : ℝ) * Real.pi * ω_b := by
            rw [integral_sq_div_cosh_sq]
            field_simp [hpi_ne, hωb_ne]; ring
  have hint_v2 : IntegrableOn (fun w : ℝ => separatrixVelSq ω_b w * w ^ 2) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w * w ^ 2 = (28 / 15 : ℝ) * Real.pi * ω_b ^ 3 := by
    have hcomp : ∀ w : ℝ, separatrixVelSq ω_b w * w ^ 2 =
        (32 * ω_b ^ 2 / Real.pi ^ 2) *
          ((Real.pi / (2 * ω_b) * w) ^ 4 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2) := by
      intro w
      unfold separatrixVelSq
      field_simp [hpi_ne, hωb_ne]; ring
    have hint1 : IntegrableOn
        (fun w : ℝ => (Real.pi / (2 * ω_b) * w) ^ 4 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2)
        (Set.Ioi 0) := by
      have hdom : ∀ w ∈ Set.Ioi (0 : ℝ),
          ‖(Real.pi / (2 * ω_b) * w) ^ 4 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2‖ ≤
            (4 * (Real.pi / (2 * ω_b)) ^ 4) * (w ^ 4 * Real.exp (-(2 * (Real.pi / (2 * ω_b))) * w)) := by
        intro w _
        set u := Real.pi / (2 * ω_b) * w
        have hcosh : Real.exp u / 2 ≤ Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
        have hpos : 0 < Real.exp u / 2 := by positivity
        have hsq : (Real.exp u / 2) ^ 2 ≤ (Real.cosh u) ^ 2 := pow_le_pow_left₀ (le_of_lt hpos) hcosh 2
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          u ^ 4 / (Real.cosh u) ^ 2 ≤ u ^ 4 / (Real.exp u / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) hsq
          _ = 4 * (u ^ 4 * Real.exp (-2 * u)) := by
            rw [show -2 * u = -(u + u) by ring, Real.exp_neg, Real.exp_add]
            field_simp [ne_of_gt (Real.exp_pos u)]; ring
          _ = (4 * (Real.pi / (2 * ω_b)) ^ 4) * (w ^ 4 * Real.exp (-(2 * (Real.pi / (2 * ω_b))) * w)) := by
            simp only [u]; rw [mul_pow, show -2 * (Real.pi / (2 * ω_b) * w) = -(2 * (Real.pi / (2 * ω_b))) * w by ring]; ring
      refine ((integrable_and_integral_pow_four_mul_exp_neg (2 * (Real.pi / (2 * ω_b))) (by positivity)).1.const_mul
          (4 * (Real.pi / (2 * ω_b)) ^ 4)).mono'
        ((continuous_pow_div_cosh_sq 4).comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioi hdom
    have hint_eq : IntegrableOn (fun w : ℝ => separatrixVelSq ω_b w * w ^ 2) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hint1.const_mul _) (fun w _ => (hcomp w).symm) measurableSet_Ioi
    refine ⟨hint_eq, ?_⟩
    calc
      ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w * w ^ 2
          = ∫ w in Set.Ioi (0 : ℝ), (32 * ω_b ^ 2 / Real.pi ^ 2) *
              ((Real.pi / (2 * ω_b) * w) ^ 4 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2) :=
            setIntegral_congr_fun measurableSet_Ioi fun w _ => hcomp w
      _ = (32 * ω_b ^ 2 / Real.pi ^ 2) * ∫ w in Set.Ioi (0 : ℝ),
            (Real.pi / (2 * ω_b) * w) ^ 4 / (Real.cosh (Real.pi / (2 * ω_b) * w)) ^ 2 :=
            integral_const_mul _ _
      _ = (32 * ω_b ^ 2 / Real.pi ^ 2) *
            ((Real.pi / (2 * ω_b))⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ 4 / (Real.cosh x) ^ 2) := by
            congr 1
            have h := integral_comp_mul_left_Ioi
              (fun x : ℝ => x ^ 4 / (Real.cosh x) ^ 2) (0 : ℝ) hscale
            simpa [mul_zero] using h
      _ = (28 / 15 : ℝ) * Real.pi * ω_b ^ 3 := by
            rw [integral_pow_four_div_cosh_sq]
            field_simp [hpi_ne, hωb_ne]; ring
  let g_up : ℝ → ℝ := fun w =>
    separatrixVelSq ω_b w * (MC⁻¹ * ∑ k : Fin M, (v k) ^ 2 * ((γ k ^ 2 + w ^ 2) / (γ k * ω k ^ 2)))
  have hg_rewrite : ∀ w : ℝ, g_up w =
      ∑ k : Fin M,
        (((v k) ^ 2 * γ k / (MC * ω k ^ 2)) * separatrixVelSq ω_b w +
         ((v k) ^ 2 / (MC * γ k * ω k ^ 2)) * (separatrixVelSq ω_b w * w ^ 2)) := by
    intro w
    simp only [g_up]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hMCne : MC ≠ 0 := ne_of_gt hMC
    have hγne : γ k ≠ 0 := ne_of_gt (hγ k)
    have hωne : ω k ≠ 0 := ne_of_gt (hω k)
    field_simp [hMCne, hγne, hωne]
  have hg_int : IntegrableOn g_up (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (integrable_finsetSum Finset.univ fun k _ =>
        (hint_v0.1.const_mul _).add (hint_v2.1.const_mul _))
      (fun w _ => (hg_rewrite w).symm) measurableSet_Ioi
  have hfg_int : IntegrableOn (fun w => separatrixVelSq ω_b w *
      (matrixDysonKernel MC v
        (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u (fun j => χ j w))
        (-Complex.I * (w : ℂ))).re) (Set.Ioi 0) := by
    refine hg_int.mono' (hcont_sep.aestronglyMeasurable.mul hmeas) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
    have hpt := hpoint w hw
    have hv_nn : 0 ≤ separatrixVelSq ω_b w := by unfold separatrixVelSq; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv_nn hpt.2.1)]
    exact mul_le_mul_of_nonneg_left hpt.2.2 hv_nn
  have hnn : 0 ≤ (1 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w *
      (matrixDysonKernel MC v
        (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u (fun j => χ j w))
        (-Complex.I * (w : ℂ))).re := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun w hw => ?_)
    have hv_nn : 0 ≤ separatrixVelSq ω_b w := by unfold separatrixVelSq; positivity
    exact mul_nonneg hv_nn (hpoint w hw).2.1
  have hle_int : ∫ w in Set.Ioi (0 : ℝ), separatrixVelSq ω_b w *
      (matrixDysonKernel MC v
        (cavityDysonDiag ω γ (-Complex.I * (w : ℂ)))
        (spectatorLambda lam u (fun j => χ j w))
        (-Complex.I * (w : ℂ))).re ≤ ∫ w in Set.Ioi (0 : ℝ), g_up w := by
    refine setIntegral_mono_on hfg_int hg_int measurableSet_Ioi fun w hw => ?_
    have hv_nn : 0 ≤ separatrixVelSq ω_b w := by unfold separatrixVelSq; positivity
    exact mul_le_mul_of_nonneg_left (hpoint w hw).2.2 hv_nn
  have hg_val : (1 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ), g_up w =
      ∑ k : Fin M, ((v k) ^ 2 / (MC * ω k ^ 2)) *
        ((4 / 3 : ℝ) * ω_b * γ k + (28 / 15 : ℝ) * ω_b ^ 3 / γ k) := by
    have hsum_int : ∫ w in Set.Ioi (0 : ℝ), g_up w =
        ∑ k : Fin M, ∫ w in Set.Ioi (0 : ℝ),
          (((v k) ^ 2 * γ k / (MC * ω k ^ 2)) * separatrixVelSq ω_b w +
           ((v k) ^ 2 / (MC * γ k * ω k ^ 2)) * (separatrixVelSq ω_b w * w ^ 2)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun w _ => hg_rewrite w]
      exact integral_finsetSum Finset.univ fun k _ =>
        (hint_v0.1.const_mul _).add (hint_v2.1.const_mul _)
    rw [hsum_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_add (hint_v0.1.const_mul _) (hint_v2.1.const_mul _),
      integral_const_mul, integral_const_mul, hint_v0.2, hint_v2.2]
    have hMCne : MC ≠ 0 := ne_of_gt hMC
    have hγne : γ k ≠ 0 := ne_of_gt (hγ k)
    have hωne : ω k ≠ 0 := ne_of_gt (hω k)
    field_simp [hpi_ne, hMCne, hγne, hωne]
  exact ⟨hnn, (mul_le_mul_of_nonneg_left hle_int (by positivity)).trans_eq hg_val⟩

end OpticalCavityChemistryParadox.Proofs
