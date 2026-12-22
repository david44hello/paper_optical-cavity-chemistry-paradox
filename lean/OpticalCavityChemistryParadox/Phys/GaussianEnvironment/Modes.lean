-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Phys.BeadPartition.Fourier
public import OpticalCavityChemistryParadox.Phys.GaussianEnvironment.Tilt
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib

@[expose] public section

/-! # Second moments of the Matsubara modes of a bead path

The matter path law is invariant under cyclic relabeling of the beads. Hence modes with different
Matsubara index are uncorrelated. For jointly Gaussian dipole paths this gives the Gaussian integral
with a source in terms of the covariance matrices of the single Matsubara indices. -/

namespace OpticalCavityChemistryParadox.GaussianEnv

open MeasureTheory ProbabilityTheory BeadFourier
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal

variable {β hbar : ℝ} {P : ℕ} [NeZero P]

/-! ### Cyclic relabeling of the beads -/

lemma volume_shift {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)] :
    MeasurePreserving (fun (x : Fin P → X) s => x (s + 1)) volume volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : Fin P => X)
    (Equiv.addRight (1 : Fin P)).symm using 1
  funext x s
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin P => X) (Equiv.addRight (1 : Fin P)).symm x
    (s + 1)
  rw [MeasurableEquiv.coe_piCongrLeft]
  simpa using this.symm

lemma measurable_matterExponent {S : PFSystem} (hS : S.IsPhysical) :
    Measurable (S.matterExponent β hbar P) := by
  unfold PFSystem.matterExponent springExponent
  have := hS.measurable_V
  fun_prop

lemma matterExponent_shift (S : PFSystem) (x : Fin P → S.Conf) :
    S.matterExponent β hbar P (fun s => x (s + 1)) = S.matterExponent β hbar P x := by
  unfold PFSystem.matterExponent springExponent
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin P)) fun s => (x (s + 1) i a - x s i a) ^ 2
  · congr 1
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin P)) fun s => S.V (x s)

/-- The matter path law is invariant under cyclic relabeling of the beads. -/
lemma matterLaw_shift {S : PFSystem} (hS : S.IsPhysical) :
    MeasurePreserving (fun (x : Fin P → S.Conf) s => x (s + 1))
      (S.matterLaw β hbar P) (S.matterLaw β hbar P) := by
  have hm : Measurable fun x : Fin P → S.Conf =>
      ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x)) := by
    have := measurable_matterExponent (β := β) (hbar := hbar) (P := P) hS
    fun_prop
  have h : MeasurePreserving (fun (x : Fin P → S.Conf) s => x (s + 1))
      (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x)))
      (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-S.matterExponent β hbar P x))) := by
    have hv := volume_shift (P := P) (X := S.Conf)
    refine ⟨hv.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hv.measurable hs, withDensity_apply _ (hv.measurable hs),
      withDensity_apply _ hs, ← hv.setLIntegral_comp_preimage hs hm]
    simp_rw [matterExponent_shift]
  exact (h.smul_measure _).smul_measure _

lemma isProbabilityMeasure_matterLaw {S : PFSystem} (hZ0 : S.Zmat β hbar P ≠ 0)
    (hZ : S.Zmat β hbar P ≠ ∞) : IsProbabilityMeasure (S.matterLaw β hbar P) := by
  refine ⟨?_⟩
  rw [PFSystem.matterLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hZ0 hZ

/-- An observable that picks up a phase `c ≠ 1` under cyclic relabeling has mean zero. -/
lemma integral_eq_zero_of_shift {S : PFSystem} (hS : S.IsPhysical) {f : (Fin P → S.Conf) → ℂ}
    (hf : Measurable f) {c : ℂ} (hc : c ≠ 1) (h : ∀ x, f (fun s => x (s + 1)) = c * f x) :
    ∫ x, f x ∂S.matterLaw β hbar P = 0 := by
  have hsh := matterLaw_shift (β := β) (hbar := hbar) (P := P) hS
  have h1 : ∫ x, f x ∂S.matterLaw β hbar P = c * ∫ x, f x ∂S.matterLaw β hbar P := by
    rw [← integral_const_mul]
    simp_rw [← h]
    conv_lhs => rw [← hsh.map_eq]
    exact integral_map hsh.measurable.aemeasurable hf.aestronglyMeasurable
  have h2 : (1 - c) * ∫ x, f x ∂S.matterLaw β hbar P = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hc))

lemma chi_one_ne_one {n : Fin P} (hn : n ≠ 0) : chi n 1 ≠ 1 := by
  rw [chi_one_right]
  exact (Complex.isPrimitiveRoot_exp P (NeZero.ne P)).pow_ne_one_of_pos_of_lt
    (fun h => hn (Fin.ext (by simpa using h))) n.2

/-! ### The vector of scaled modes -/

/-- The vector `(n, k) ↦ A_k^{(n)}` of scaled Matsubara modes of the molecules in `C`. -/
noncomputable def modeVec (S : PFSystem) (β hbar : ℝ) (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    Fin P × Fin S.M → ℂ := fun nk => S.scaledMode β hbar P C nk.2 nk.1 x

section ModeVec

variable (S : PFSystem) (C : Finset (Fin S.N))

lemma modeVec_shift (x : Fin P → S.Conf) (n : Fin P) (k : Fin S.M) :
    modeVec S β hbar C (fun s => x (s + 1)) (n, k) =
      conj (chi n 1) * modeVec S β hbar C x (n, k) := by
  simp only [modeVec, PFSystem.scaledMode]
  rw [dft_shift fun s => S.dipOn C k (x s)]
  ring

lemma beadWeight_zero (k : Fin S.M) : S.beadWeight β hbar P k 0 = 0 := by
  simp only [PFSystem.beadWeight, freq_zero]
  simp [matsubaraWeight]

lemma beadWeight_neg (k : Fin S.M) (n : Fin P) :
    S.beadWeight β hbar P k (-n) = S.beadWeight β hbar P k n := by
  simp only [PFSystem.beadWeight, freq_neg]

lemma beadWeight_nonneg {S : PFSystem} (hS : S.IsPhysical) (hβ : 0 < β) (hħ : 0 < hbar)
    (k : Fin S.M) (n : Fin P) : 0 ≤ S.beadWeight β hbar P k n := by
  have hν := freq_nonneg hβ hħ n
  have hγ := hS.γhat_nonneg k _ hν
  unfold PFSystem.beadWeight matsubaraWeight
  positivity

lemma modeVec_zero (x : Fin P → S.Conf) (k : Fin S.M) : modeVec S β hbar C x (0, k) = 0 := by
  simp [modeVec, PFSystem.scaledMode, beadWeight_zero]

lemma dft_neg_index (f : Fin P → ℝ) (n : Fin P) : dftCoeff f (-n) = conj (dftCoeff f n) := by
  rw [dft_eq, dft_eq]
  simp only [map_mul, map_sum, map_inv₀, Complex.conj_natCast, Complex.conj_ofReal, chi_neg_left]

lemma modeVec_neg (x : Fin P → S.Conf) (n : Fin P) (k : Fin S.M) :
    modeVec S β hbar C x (-n, k) = conj (modeVec S β hbar C x (n, k)) := by
  simp only [modeVec, PFSystem.scaledMode, beadWeight_neg, dft_neg_index, map_mul,
    Complex.conj_ofReal]

lemma nsq_modeVec (x : Fin P → S.Conf) :
    nsq (modeVec S β hbar C x) = S.quadAction β hbar P C x := by
  rw [nsq, Fintype.sum_prod_type_right, PFSystem.quadAction]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin P)), modeVec_zero]
  simp [modeVec]

lemma pair_modeVec (x x' : Fin P → S.Conf) :
    pair (modeVec S β hbar C x) (modeVec S β hbar Cᶜ x') = S.crossTerm β hbar P C x x' := by
  rw [pair_apply, Fintype.sum_prod_type_right, PFSystem.crossTerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin P)), modeVec_zero]
  simp [modeVec]

/-- The dipole path `(s, k) ↦ M_{k,C}(x_s)` of the molecules in `C`. -/
noncomputable def dipVec (S : PFSystem) (C : Finset (Fin S.N)) (x : Fin P → S.Conf) :
    Fin P × Fin S.M → ℝ := fun sk => S.dipOn C sk.2 (x sk.1)

omit [NeZero P] in
variable {S C} in
lemma measurable_dipVec (hdip : ∀ k, Measurable (S.dipOn C k)) :
    Measurable (dipVec (P := P) S C) :=
  Measurable.of_eval fun sk => (hdip sk.2).comp (measurable_pi_apply sk.1)

/-- The modes as a linear image of the dipole path. -/
noncomputable def modeMap (S : PFSystem) (β hbar : ℝ) (P : ℕ) [NeZero P] :
    (Fin P × Fin S.M → ℝ) →L[ℝ] (Fin P × Fin S.M → ℂ) :=
  ContinuousLinearMap.pi fun nk =>
    ((Real.sqrt (β / 2 * S.lam nk.2 ^ 2 * S.beadWeight β hbar P nk.2 nk.1) : ℂ) * (P : ℂ)⁻¹) •
      ∑ s, chi nk.1 s • Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P × Fin S.M => ℝ) (s, nk.2))

lemma modeMap_apply (x : Fin P → S.Conf) :
    modeMap S β hbar P (dipVec S C x) = modeVec S β hbar C x := by
  ext nk
  simp [modeMap, modeVec, dipVec, PFSystem.scaledMode, dft_eq, _root_.sum_apply, mul_assoc]

variable {S C}

lemma measurable_modeVec (hdip : ∀ k, Measurable (S.dipOn C k)) :
    Measurable (modeVec (P := P) S β hbar C) := by
  have h2 := (modeMap S β hbar P).continuous.measurable.comp (measurable_dipVec hdip)
  simpa only [Function.comp_def, modeMap_apply] using h2

lemma isGaussian_modeVec (hdip : ∀ k, Measurable (S.dipOn C k))
    (hG : IsGaussian ((S.matterLaw β hbar P).map (dipVec S C))) :
    IsGaussian ((S.matterLaw β hbar P).map (modeVec S β hbar C)) := by
  have h2 := isGaussian_map (μ := (S.matterLaw β hbar P).map (dipVec S C)) (modeMap S β hbar P)
  rw [Measure.map_map (modeMap S β hbar P).continuous.measurable (measurable_dipVec hdip)] at h2
  simpa only [Function.comp_def, modeMap_apply] using h2

lemma memLp_modeVec (hdip : ∀ k, Measurable (S.dipOn C k))
    (hG : IsGaussian ((S.matterLaw β hbar P).map (dipVec S C)))
    (nk : Fin P × Fin S.M) :
    MemLp (fun x => modeVec S β hbar C x nk) 2 (S.matterLaw β hbar P) := by
  have h1 := isGaussian_modeVec hdip hG
  have h2 : MemLp (fun b : Fin P × Fin S.M → ℂ => b) 2
      ((S.matterLaw β hbar P).map (modeVec S β hbar C)) := IsGaussian.memLp_two_id
  rw [memLp_map_measure_iff (by fun_prop) (measurable_modeVec hdip).aemeasurable] at h2
  exact h2.eval nk

/-! ### Second moments -/

lemma integral_modeVec (hS : S.IsPhysical) (hdip : ∀ k, Measurable (S.dipOn C k))
    (n : Fin P) (k : Fin S.M) : ∫ x, modeVec S β hbar C x (n, k) ∂S.matterLaw β hbar P = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [modeVec_zero]
  refine integral_eq_zero_of_shift hS ((measurable_pi_apply (n, k)).comp (measurable_modeVec hdip))
    (c := conj (chi n 1)) ?_ fun x => modeVec_shift S C x n k
  rw [← chi_neg_left]
  exact chi_one_ne_one (neg_ne_zero.mpr hn)

lemma integral_modeVec_mul (hS : S.IsPhysical) (hdip : ∀ k, Measurable (S.dipOn C k))
    {n m : Fin P} (hnm : n ≠ -m) (k k' : Fin S.M) :
    ∫ x, modeVec S β hbar C x (n, k) * modeVec S β hbar C x (m, k') ∂S.matterLaw β hbar P = 0 := by
  have hm := fun nk => (measurable_pi_apply nk).comp
    (measurable_modeVec (P := P) (β := β) (hbar := hbar) hdip)
  refine integral_eq_zero_of_shift hS ((hm (n, k)).mul (hm (m, k'))) (c := chi (-n + -m) 1)
    (chi_one_ne_one ?_) fun x => ?_
  · intro h
    apply hnm
    rw [← neg_neg n, neg_eq_of_add_eq_zero_right h]
  · rw [modeVec_shift, modeVec_shift, chi_add_left, chi_neg_left, chi_neg_left]
    ring

lemma integral_modeVec_mul_conj (hS : S.IsPhysical) (hdip : ∀ k, Measurable (S.dipOn C k))
    {n m : Fin P} (hnm : n ≠ m) (k k' : Fin S.M) :
    ∫ x, modeVec S β hbar C x (n, k) * conj (modeVec S β hbar C x (m, k'))
      ∂S.matterLaw β hbar P = 0 := by
  simp_rw [← modeVec_neg]
  exact integral_modeVec_mul hS hdip (by simpa using hnm) k k'

/-- The covariance vector of a real linear functional of the modes. Only the covariance matrix of the
same Matsubara index enters. -/
lemma integral_pair_mul (hS : S.IsPhysical) (hdip : ∀ k, Measurable (S.dipOn C k))
    (hG : IsGaussian ((S.matterLaw β hbar P).map (dipVec S C)))
    (l : Fin P × Fin S.M → ℂ) (hl : ∀ n k, l (-n, k) = conj (l (n, k))) (m : Fin P) (k : Fin S.M) :
    ∫ x, ((pair l (modeVec S β hbar C x) : ℝ) : ℂ) * modeVec S β hbar C x (m, k)
        ∂S.matterLaw β hbar P =
      ∑ k', (∫ x, modeVec S β hbar C x (m, k) * conj (modeVec S β hbar C x (m, k'))
        ∂S.matterLaw β hbar P) * l (m, k') := by
  have hL := memLp_modeVec hdip hG
  have hLc : ∀ nk, MemLp (fun x => conj (modeVec S β hbar C x nk)) 2 (S.matterLaw β hbar P) :=
    fun nk => (hL nk).star
  have e1 : ∀ x, ((pair l (modeVec S β hbar C x) : ℝ) : ℂ) * modeVec S β hbar C x (m, k) =
      ∑ nk, (conj (l nk) / 2 * (modeVec S β hbar C x nk * modeVec S β hbar C x (m, k)) +
        l nk / 2 * (modeVec S β hbar C x (m, k) * conj (modeVec S β hbar C x nk))) := fun x => by
    rw [pair_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun nk _ => ?_
    rw [Complex.re_eq_add_conj]
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  have i1 : ∀ nk, Integrable (fun x => conj (l nk) / 2 *
      (modeVec S β hbar C x nk * modeVec S β hbar C x (m, k))) (S.matterLaw β hbar P) := fun nk =>
    ((hL nk).integrable_mul (hL (m, k))).const_mul _
  have i2 : ∀ nk, Integrable (fun x => l nk / 2 *
      (modeVec S β hbar C x (m, k) * conj (modeVec S β hbar C x nk))) (S.matterLaw β hbar P) :=
    fun nk => ((hL (m, k)).integrable_mul (hLc nk)).const_mul _
  have i3 : ∀ nk, Integrable (fun x => conj (l nk) / 2 *
      (modeVec S β hbar C x nk * modeVec S β hbar C x (m, k)) + l nk / 2 *
      (modeVec S β hbar C x (m, k) * conj (modeVec S β hbar C x nk))) (S.matterLaw β hbar P) :=
    fun nk => (i1 nk).add (i2 nk)
  simp_rw [e1]
  rw [integral_finsetSum _ fun nk _ => i3 nk]
  simp_rw [fun nk => integral_add (i1 nk) (i2 nk), integral_const_mul]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single (-m), Finset.sum_eq_single m, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun k' _ => ?_
    simp_rw [modeVec_neg, hl, Complex.conj_conj, mul_comm (conj (modeVec S β hbar C _ (m, k')))]
    ring
  · intro n _ hn
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [integral_modeVec_mul_conj hS hdip (Ne.symm hn), mul_zero]
  · simp
  · intro n _ hn
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [integral_modeVec_mul hS hdip hn, mul_zero]
  · simp

end ModeVec

end OpticalCavityChemistryParadox.GaussianEnv
