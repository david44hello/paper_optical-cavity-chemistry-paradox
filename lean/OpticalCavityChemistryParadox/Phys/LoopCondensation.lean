-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.LoopEquilibrium
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory Filter PFSystem

/-- The centroid polarization of a matter loop is measurable. -/
private theorem measurable_centroidPolarization {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (k : Fin S.M) :
    Measurable fun w => X.centroidPolarization k w := by
  have hjoint : StronglyMeasurable (Function.uncurry fun (t : AddCircle (β * hbar)) (w : X.Ω) =>
      X.dipPath k w t) := by
    refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable ?_ ?_
    · intro w
      exact (hdip k).comp (X.continuous_path w)
    · intro t
      exact ((hdip k).measurable.comp (X.measurable_path t)).stronglyMeasurable
  have hint := hjoint.integral_prod_left (μ := AddCircle.haarAddCircle)
  exact hint.measurable.div_const _

private theorem measurableSet_window {S : PFSystem} {β hbar : ℝ} [Fact (0 < β * hbar)]
    (hdip : ∀ k, Continuous (S.dip k)) (X : S.MatterLoops β hbar) (K : Finset (Fin S.M))
    (m δ : ℝ) : MeasurableSet {w | ∀ k ∈ K, |X.centroidPolarization k w - m| ≤ δ} := by
  have : {w | ∀ k ∈ K, |X.centroidPolarization k w - m| ≤ δ} =
      ⋂ k ∈ K, {w | |X.centroidPolarization k w - m| ≤ δ} := by
    ext w; simp
  rw [this]
  refine Finset.measurableSet_biInter K fun k _ => ?_
  exact measurableSet_le ((measurable_centroidPolarization hdip X k).sub_const m).abs
    measurable_const

/-- One member of the sequence: the excess is at least `c₀ m² - ε_n - C_mat ∑α/(2N)`. -/
private theorem excess_lower {C_mat α_max c0 : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (n : ℕ) {m : ℝ} (hm : m ∈ 𝓜)
    (h0 : (F.X n).law {w | ∀ k ∈ F.K n, |(F.X n).centroidPolarization k w - m| ≤ F.δ n} ≠ 0) :
    c0 * m ^ 2 - F.ε n - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) ≤ F.excess n m := by
  have hE := measurableSet_window (F.dip_continuous n) (F.X n) (F.K n) m (F.δ n)
  have h1 := (loop_condensation_inequality (F.physical n) (F.β_pos n) (F.hbar_pos n)
    (F.dip_continuous n) (F.X n) (F.Y n) (F.scaling n) (F.integrable n) (F.summable n)
    (F.fluct n) _ hE h0).2.2
  have h2 := F.basin n m hm h0
  unfold LoopCondensationFamily.excess
  linarith

private theorem mode_term_le {C_mat α_max c0 : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (n : ℕ) :
    C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) ≤
      C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) := by
  have h := (loop_free_energy_bound (F.physical n) (F.β_pos n) (F.hbar_pos n)
    (F.dip_continuous n) (F.X n) (F.Y n) (F.scaling n) (F.integrable n) (F.summable n)
    (F.fluct n)).2.2.2.2
  have hN : (0 : ℝ) < (F.S n).N := by exact_mod_cast (F.scaling n).N_pos
  have e1 : C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) =
      (C_mat / 2 * ∑ k, F.α n k) / (F.S n).N := by field_simp
  have e2 : C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) =
      (C_mat * α_max / 2 * (F.S n).M) / (F.S n).N := by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h hN.le

/-- **Theorem 3.1(b), Eq. (8): condensation no-go for `M = o(N)`, continuous imaginary time.** Three
hypotheses are fields of `F`, with the same constants along the whole sequence: `λ_k² = α_k/N` with
`0 ≤ α_k ≤ α_max`, the bound `C_mat N` on the weighted bare dipole fluctuations of every mode, and
the bare basin over `𝓜` with an error `ε_n → 0`. Let `c₀ > 0` and `|m| ≥ m₀ > 0` for all `m ∈ 𝓜`.
Then for large `N` and every centroid window at `m ∈ 𝓜` of positive probability,
`[F_PF(m) - F_PF]/N ≥ c₀ m² - ½ C_mat α_max M/N - ε_n > 0`. -/
theorem loop_condensation_nogo {C_mat α_max c0 m0 : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm0 : 0 < m0)
    (h𝓜 : ∀ m ∈ 𝓜, m0 ≤ |m|)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds 0)) :
    ∀ᶠ n in atTop, ∀ m ∈ 𝓜,
      (F.X n).law {w | ∀ k ∈ F.K n, |(F.X n).centroidPolarization k w - m| ≤ F.δ n} ≠ 0 →
        c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) - F.ε n := by
  have hlim : Tendsto (fun n => C_mat * α_max / 2 * (((F.S n).M : ℝ) / (F.S n).N) + F.ε n) atTop
      (nhds (C_mat * α_max / 2 * 0 + 0)) := (hM.const_mul _).add F.tendsto_ε
  have hpos : C_mat * α_max / 2 * 0 + 0 < c0 * m0 ^ 2 := by
    have := mul_pos hc0 (pow_pos hm0 2); simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with n hn m hm h0
  have h1 := excess_lower F n hm h0
  have h2 := mode_term_le F n
  have h3 : m0 ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs m]; exact pow_le_pow_left₀ hm0.le (h𝓜 m hm) 2
  have h4 := mul_le_mul_of_nonneg_left h3 hc0.le
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 3.1(b): fixed mode density, continuous imaginary time.** Three hypotheses are fields
of `F`, with the same constants along the whole sequence: `λ_k² = α_k/N` with `0 ≤ α_k ≤ α_max`, the
bound `C_mat N` on the weighted bare dipole fluctuations of every mode, and the bare basin over `𝓜`
with an error `ε_n → 0`. Let `c₀ > 0`, `M/N → η > 0` and `(∑_k α_k)/M → ᾱ`, and let `m ∈ 𝓜` with
`|m| > √(C_mat ᾱ η / (2 c₀))`. For large `N`, if the centroid window at `m` has positive bare
weight, `[F_PF(m) - F_PF]/N ≥ c₀ m² - C_mat ∑_k α_k/(2N) - ε_n > 0`. By the hypotheses this lower
bound tends to `c₀ m² - ½ C_mat ᾱ η > 0`. -/
theorem loop_condensation_fixed_density {C_mat α_max c0 η αbar m : ℝ} {𝓜 : Set ℝ}
    (F : LoopCondensationFamily C_mat α_max c0 𝓜) (hc0 : 0 < c0) (hm𝓜 : m ∈ 𝓜) (hη : 0 < η)
    (hM : Tendsto (fun n => ((F.S n).M : ℝ) / (F.S n).N) atTop (nhds η))
    (hα : Tendsto (fun n => (∑ k, F.α n k) / ((F.S n).M : ℝ)) atTop (nhds αbar))
    (hm : Real.sqrt (C_mat * αbar * η / (2 * c0)) < |m|) :
    ∀ᶠ n in atTop,
      (F.X n).law {w | ∀ k ∈ F.K n, |(F.X n).centroidPolarization k w - m| ≤ F.δ n} ≠ 0 →
        c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n ≤ F.excess n m ∧
          0 < c0 * m ^ 2 - C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) - F.ε n := by
  have hgap : C_mat * αbar * η / 2 < c0 * m ^ 2 := by
    have hsq : C_mat * αbar * η / (2 * c0) < m ^ 2 := by
      by_cases hneg : C_mat * αbar * η / (2 * c0) < 0
      · exact lt_of_lt_of_le hneg (sq_nonneg m)
      · have h := pow_lt_pow_left₀ hm (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (not_lt.mp hneg), sq_abs] at h
    have := mul_lt_mul_of_pos_left hsq hc0
    have e : c0 * (C_mat * αbar * η / (2 * c0)) = C_mat * αbar * η / 2 := by field_simp
    linarith
  have hlim : Tendsto (fun n => C_mat * ((∑ k, F.α n k) / ((F.S n).M : ℝ)) *
      (((F.S n).M : ℝ) / (F.S n).N) / 2 + F.ε n) atTop (nhds (C_mat * αbar * η / 2 + 0)) :=
    (((hα.const_mul C_mat).mul hM).div_const 2).add F.tendsto_ε
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hgap), hM.eventually (lt_mem_nhds hη)]
    with n hn hMn h0
  have h1 := excess_lower F n hm𝓜 h0
  have hN : (0 : ℝ) < (F.S n).N := by exact_mod_cast (F.scaling n).N_pos
  have hMpos : (0 : ℝ) < (F.S n).M := by
    by_contra hcon
    have : ((F.S n).M : ℝ) / (F.S n).N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hN.le
    linarith
  have e : C_mat * ((∑ k, F.α n k) / ((F.S n).M : ℝ)) * (((F.S n).M : ℝ) / (F.S n).N) / 2 =
      C_mat * (∑ k, F.α n k) / (2 * (F.S n).N) := by field_simp
  rw [e] at hn
  exact ⟨by linarith, by linarith⟩

end OpticalCavityChemistryParadox
