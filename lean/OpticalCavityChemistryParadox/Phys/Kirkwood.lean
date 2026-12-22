-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators
open MeasureTheory

/-! ### The quadratic energies -/

private lemma sum_pairs_sq {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (x i - x j) ^ 2 =
      n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 := by
  have h1 : ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (x i - x j) ^ 2 =
      ∑ i, ∑ j, if i < j then (x i - x j) ^ 2 else 0 := by
    simp only [Finset.sum_filter]
  have h2 : ∑ i, ∑ j, (if i < j then (x i - x j) ^ 2 else 0) =
      ∑ i, ∑ j, if j < i then (x i - x j) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (x j - x i) ^ 2 = (x i - x j) ^ 2 by ring]
  have h3 : ∑ i, ∑ j, (x i - x j) ^ 2 = 2 * (n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) := by
    have hrow : ∀ i, ∑ j, (x i - x j) ^ 2 =
        n * x i ^ 2 - 2 * (∑ j, x j) * x i + ∑ j, x j ^ 2 := by
      intro i
      have : ∀ j, (x i - x j) ^ 2 = x i ^ 2 - 2 * x i * x j + x j ^ 2 := fun j => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h4 : ∑ i, ∑ j, (x i - x j) ^ 2 =
      (∑ i, ∑ j, if i < j then (x i - x j) ^ 2 else 0) +
        ∑ i, ∑ j, if j < i then (x i - x j) ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  linarith

/-- The aligned cluster is the mean-field cluster with `a = ω² + K` and `J = K`. -/
private lemma alignedCluster_eq {n : ℕ} (hn : 0 < n) (ω_mol K : ℝ) :
    alignedCluster n ω_mol K = softenedCluster n (ω_mol ^ 2 + K) K := by
  funext x
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold alignedCluster softenedCluster
  rw [sum_pairs_sq]
  field_simp
  ring

/-- Force on coordinate `i` in the mean-field cluster. -/
private lemma softened_hasDerivAt (n : ℕ) (a J : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s => softenedCluster n a J (Function.update x i s))
      (a * x i - J / n * ∑ j, x j) (x i) := by
  have hc : ∀ k, HasDerivAt (fun s => Function.update x i s k)
      ((Pi.single i (1 : ℝ) : Fin n → ℝ) k) (x i) := fun k =>
    hasDerivAt_pi.1 (hasDerivAt_update x i (x i)) k
  have h1 : HasDerivAt (fun s => ∑ k, Function.update x i s k ^ 2) (2 * x i) (x i) := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hc k).fun_pow 2
    convert! h using 1
    simp [Pi.single_apply]
  have h2 : HasDerivAt (fun s => ∑ k, Function.update x i s k) 1 (x i) := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hc k
    convert! h using 1
    simp
  have h := (h1.const_mul (a / 2)).sub ((h2.fun_pow 2).const_mul (J / (2 * n)))
  unfold softenedCluster
  convert! h using 1
  simp only [Function.update_eq_self]
  rcases eq_or_ne (n : ℝ) 0 with hn | hn
  · simp only [hn, div_zero, mul_zero, zero_mul, sub_zero]
    ring
  · field_simp
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    ring

private lemma softened_continuous (n : ℕ) (a J : ℝ) : Continuous (softenedCluster n a J) := by
  unfold softenedCluster
  fun_prop

private lemma softened_lower {n : ℕ} (hn : 0 < n) {a J : ℝ} (hJ : 0 ≤ J) (x : Fin n → ℝ) :
    (a - J) / 2 * ∑ i, x i ^ 2 ≤ softenedCluster n a J x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs : (∑ i, x i) ^ 2 ≤ n * ∑ i, x i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x)
  have h : J / (2 * n) * (∑ i, x i) ^ 2 ≤ J / (2 * n) * (n * ∑ i, x i ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have h' : J / (2 * n) * (n * ∑ i, x i ^ 2) = J / 2 * ∑ i, x i ^ 2 := by
    field_simp
  unfold softenedCluster
  linarith

/-! ### Integrability -/

private lemma integrable_gauss (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin n → ℝ => Real.exp (-b * ∑ i, x i ^ 2)) := by
  have h := Integrable.fintype_prod (ι := Fin n) (𝕜 := ℝ)
    (f := fun _ t => Real.exp (-b * t ^ 2)) (μ := fun _ => (volume : Measure ℝ))
    (fun _ => integrable_exp_neg_mul_sq hb)
  rw [← volume_pi] at h
  simpa only [Finset.mul_sum, Real.exp_sum] using h

/-- Continuous functions of at most quadratic growth are integrable against the Boltzmann weight. -/
private lemma integrable_quad {n : ℕ} (hn : 0 < n) {β a J : ℝ} (hβ : 0 < β) (hJ : 0 ≤ J)
    (hJa : J < a) {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ 1 + ∑ i, x i ^ 2) :
    Integrable (fun x => f x * Real.exp (-β * softenedCluster n a J x)) := by
  set b : ℝ := β * (a - J) / 2 with hbdef
  have hbpos : 0 < b := by have := sub_pos.2 hJa; positivity
  refine ((integrable_gauss n (half_pos hbpos)).const_mul (1 + 2 / b)).mono' ?_ ?_
  · exact (hf.mul (Real.continuous_exp.comp
      (continuous_const.mul (softened_continuous n a J)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    set s : ℝ := ∑ i, x i ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hE : Real.exp (-β * softenedCluster n a J x) ≤ Real.exp (-b * s) := by
      refine Real.exp_le_exp.2 ?_
      have h := mul_le_mul_of_nonneg_left (softened_lower hn (a := a) hJ x) hβ.le
      rw [hbdef]
      linarith
    have hpoly : 1 + s ≤ (1 + 2 / b) * Real.exp (b / 2 * s) := by
      have h1 : 1 ≤ Real.exp (b / 2 * s) := Real.one_le_exp (by positivity)
      have h2 : b / 2 * s ≤ Real.exp (b / 2 * s) := by
        linarith [Real.add_one_le_exp (b / 2 * s)]
      have h3 : s ≤ 2 / b * Real.exp (b / 2 * s) := by
        calc s = 2 / b * (b / 2 * s) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    calc |f x| * Real.exp (-β * softenedCluster n a J x)
        ≤ (1 + s) * Real.exp (-b * s) :=
          mul_le_mul (hb x) hE (Real.exp_pos _).le (by positivity)
      _ ≤ (1 + 2 / b) * Real.exp (b / 2 * s) * Real.exp (-b * s) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (1 + 2 / b) * Real.exp (-(b / 2) * s) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

private lemma sq_le_sum {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
  Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

section Moments

variable {n : ℕ} (hn : 0 < n) {β a J : ℝ} (hβ : 0 < β) (hJ : 0 ≤ J) (hJa : J < a)

include hn hβ hJ hJa

private lemma integrable_boltzmann :
    Integrable (fun x => Real.exp (-β * softenedCluster n a J x)) := by
  have h := integrable_quad hn hβ hJ hJa (f := fun _ => 1) continuous_const fun x => by
    rw [abs_one]
    linarith [Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) => sq_nonneg (x i)]
  simpa using h

private lemma integrable_coord (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => x i * Real.exp (-β * softenedCluster n a J x)) := by
  refine integrable_quad hn hβ hJ hJa (f := fun x => x i) (by fun_prop) fun x => ?_
  have h := sq_le_sum x i
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]

private lemma integrable_coord_mul (i j : Fin n) :
    Integrable (fun x : Fin n → ℝ => x i * x j * Real.exp (-β * softenedCluster n a J x)) := by
  refine integrable_quad hn hβ hJ hJa (f := fun x => x i * x j) (by fun_prop) fun x => ?_
  have hi := sq_le_sum x i
  have hj := sq_le_sum x j
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]

/-- Unnormalized second moments satisfy `β ∑_k H_{ik} ⟨x_k x_j⟩ = δ_{ij}`, by integration by parts. -/
private lemma moment_eq (i j : Fin n) :
    β * (a * (∫ x : Fin n → ℝ, x i * x j * Real.exp (-β * softenedCluster n a J x)) -
      J / n * ∑ k, ∫ x : Fin n → ℝ, x k * x j * Real.exp (-β * softenedCluster n a J x)) =
    (if i = j then 1 else 0) * ∫ x, Real.exp (-β * softenedCluster n a J x) := by
  set E : (Fin n → ℝ) → ℝ := fun x => Real.exp (-β * softenedCluster n a J x) with hE
  have hsum : Integrable (fun x : Fin n → ℝ => ∑ k, x k * x j * E x) :=
    integrable_finsetSum _ fun k _ => integrable_coord_mul hn hβ hJ hJa k j
  have hexp : ∀ x : Fin n → ℝ, x j * (E x * (-β * (a * x i - J / n * ∑ k, x k))) =
      -β * (a * (x i * x j * E x) - J / n * ∑ k, x k * x j * E x) := by
    intro x
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hint : Integrable (fun x : Fin n → ℝ =>
      -β * (a * (x i * x j * E x) - J / n * ∑ k, x k * x j * E x)) :=
    (((integrable_coord_mul hn hβ hJ hJa i j).const_mul a).sub (hsum.const_mul _)).const_mul _
  have hE' : ∀ x, HasLineDerivAt ℝ E (E x * (-β * (a * x i - J / n * ∑ k, x k))) x
      (Pi.single i 1) := by
    intro x
    have h0 : HasDerivAt (fun s => softenedCluster n a J (Function.update x i s))
        (a * x i - J / n * ∑ k, x k) (x i + 0) := by
      rw [add_zero]
      exact softened_hasDerivAt n a J x i
    have h1 := ((h0.comp_const_add (x i) 0).const_mul (-β)).exp
    have hu : ∀ t : ℝ, Function.update x i (x i + t) = x + t • Pi.single i (1 : ℝ) := by
      intro t
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp
      · simp [hk]
    simp only [hu, add_zero, Function.update_eq_self] at h1
    exact h1
  have hf' : ∀ x : Fin n → ℝ, HasLineDerivAt ℝ (fun x : Fin n → ℝ => x j)
      (if i = j then 1 else 0) x (Pi.single i 1) := by
    intro x
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const
      ((Pi.single i (1 : ℝ) : Fin n → ℝ) j)).const_add (x j))
    unfold HasLineDerivAt
    convert! h using 1
    simp [Pi.single_apply, eq_comm]
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Fin n → ℝ))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun x : Fin n → ℝ => x j) (f' := fun _ => if i = j then 1 else 0) (g := E)
    (g' := fun x => E x * (-β * (a * x i - J / n * ∑ k, x k))) (v := Pi.single i 1)
    (by simpa only [ContinuousLinearMap.mul_apply'] using
      (integrable_boltzmann hn hβ hJ hJa).const_mul (if i = j then (1 : ℝ) else 0))
    (by simpa only [ContinuousLinearMap.mul_apply', hexp] using hint)
    (by simpa only [ContinuousLinearMap.mul_apply'] using integrable_coord hn hβ hJ hJa j)
    (fun x _ => hf' x) (fun x _ => hE' x)
  simp only [ContinuousLinearMap.mul_apply', hexp] at hibp
  rw [integral_const_mul, integral_const_mul,
    integral_sub ((integrable_coord_mul hn hβ hJ hJa i j).const_mul a) (hsum.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => integrable_coord_mul hn hβ hJ hJa k j] at hibp
  linarith

private lemma boltzmann_pos : 0 < ∫ x, Real.exp (-β * softenedCluster n a J x) :=
  integral_exp_pos (integrable_boltzmann hn hβ hJ hJa)

/-- Summing the moment equations over `i` gives the row sums `⟨(∑_k x_k) x_j⟩`. -/
private lemma moment_row (j : Fin n) :
    ∑ k, ∫ x : Fin n → ℝ, x k * x j * Real.exp (-β * softenedCluster n a J x) =
      (∫ x, Real.exp (-β * softenedCluster n a J x)) / (β * (a - J)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd : a - J ≠ 0 := (sub_pos.2 hJa).ne'
  have h := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    moment_eq hn hβ hJ hJa i j
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [eq_div_iff (mul_ne_zero hβ.ne' hd), ← h]
  field_simp

private lemma variance_sum :
    thermalAvg β (softenedCluster n a J) (fun x => (∑ i, x i) ^ 2) = n / (β * (a - J)) := by
  have hZ := boltzmann_pos hn hβ hJ hJa
  have hexp : ∀ x : Fin n → ℝ, (∑ i, x i) ^ 2 * Real.exp (-β * softenedCluster n a J x) =
      ∑ j, ∑ k, x k * x j * Real.exp (-β * softenedCluster n a J x) := by
    intro x
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  unfold thermalAvg
  simp only [hexp]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_coord_mul hn hβ hJ hJa k j]
  simp only [integral_finsetSum _ fun k (_ : k ∈ Finset.univ) =>
    integrable_coord_mul hn hβ hJ hJa k _, moment_row hn hβ hJ hJa]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc, div_right_comm, div_self hZ.ne', mul_one_div]

private lemma variance_coord (i : Fin n) :
    thermalAvg β (softenedCluster n a J) (fun x => x i ^ 2) =
      1 / (β * n) * (1 / (a - J) + (n - 1) / a) := by
  have hZ := boltzmann_pos hn hβ hJ hJa
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd : a - J ≠ 0 := (sub_pos.2 hJa).ne'
  have ha : a ≠ 0 := (hJ.trans_lt hJa).ne'
  have h := moment_eq hn hβ hJ hJa i i
  rw [moment_row hn hβ hJ hJa, ite_eq_left rfl, one_mul] at h
  unfold thermalAvg
  simp only [pow_two]
  set Z := ∫ x, Real.exp (-β * softenedCluster n a J x) with hZdef
  set I := ∫ x : Fin n → ℝ, x i * x i * Real.exp (-β * softenedCluster n a J x) with hI
  have hI' : I = (Z / β + J / n * (Z / (β * (a - J)))) / a := by
    rw [eq_div_iff ha]
    field_simp at h ⊢
    linarith
  rw [hI']
  field_simp
  ring

end Moments

/-- **Theorem 3.3(b), thermal averages in the aligned cluster.** For identical harmonic oscillators
with difference-squared alignment of strength `K ≥ 0`, the collective fluctuation
`⟨(∑ x_i)²⟩ = n/(β ω²)` does not depend on `K`, while
`⟨x_i²⟩ = (1/(β n)) (1/ω² + (n-1)/(ω² + K))`. -/
theorem aligned_cluster_averages (n : ℕ) (hn : 0 < n) (β ω_mol K : ℝ) (hβ : 0 < β)
    (hω : 0 < ω_mol) (hK : 0 ≤ K) :
    Integrable (fun x => Real.exp (-β * alignedCluster n ω_mol K x)) ∧
      0 < ∫ x, Real.exp (-β * alignedCluster n ω_mol K x) ∧
      thermalAvg β (alignedCluster n ω_mol K) (fun x => (∑ i, x i) ^ 2) = n / (β * ω_mol ^ 2) ∧
      ∀ i, thermalAvg β (alignedCluster n ω_mol K) (fun x => x i ^ 2) =
        1 / (β * n) * (1 / ω_mol ^ 2 + (n - 1) / (ω_mol ^ 2 + K)) := by
  have hJa : K < ω_mol ^ 2 + K := by linarith [pow_pos hω 2]
  rw [alignedCluster_eq hn]
  refine ⟨integrable_boltzmann hn hβ hK hJa, boltzmann_pos hn hβ hK hJa, ?_, fun i => ?_⟩
  · rw [variance_sum hn hβ hK hJa, add_sub_cancel_right]
  · rw [variance_coord hn hβ hK hJa, add_sub_cancel_right]

/-- **Theorem 3.3(b), `g_K` grows only through the single-molecule variance.** For `n ≥ 2` the static
factor `g_K` strictly increases and `⟨x_i²⟩` strictly decreases with the alignment strength, with
`g_K = 1` at `K = 0`, while `⟨(∑ x_i)²⟩` stays fixed. -/
theorem kirkwood_factor_monotone (n : ℕ) (hn : 2 ≤ n) (β ω_mol : ℝ) (hβ : 0 < β) (hω : 0 < ω_mol)
    (i : Fin n) :
    kirkwoodFactor n β (alignedCluster n ω_mol 0) i = 1 ∧
      ∀ K1 K2 : ℝ, 0 ≤ K1 → K1 < K2 →
        kirkwoodFactor n β (alignedCluster n ω_mol K1) i <
            kirkwoodFactor n β (alignedCluster n ω_mol K2) i ∧
          thermalAvg β (alignedCluster n ω_mol K2) (fun x => x i ^ 2) <
            thermalAvg β (alignedCluster n ω_mol K1) (fun x => x i ^ 2) ∧
          thermalAvg β (alignedCluster n ω_mol K2) (fun x => (∑ j, x j) ^ 2) =
            thermalAvg β (alignedCluster n ω_mol K1) (fun x => (∑ j, x j) ^ 2) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hω2 : 0 < ω_mol ^ 2 := pow_pos hω 2
  constructor
  · obtain ⟨-, -, hS, hx⟩ := aligned_cluster_averages n hn0 β ω_mol 0 hβ hω le_rfl
    unfold kirkwoodFactor
    rw [hS, hx i]
    field_simp
    ring
  · intro K1 K2 hK1 hK12
    obtain ⟨-, -, hS1, hx1⟩ := aligned_cluster_averages n hn0 β ω_mol K1 hβ hω hK1
    obtain ⟨-, -, hS2, hx2⟩ :=
      aligned_cluster_averages n hn0 β ω_mol K2 hβ hω (hK1.trans hK12.le)
    have hlt : thermalAvg β (alignedCluster n ω_mol K2) (fun x => x i ^ 2) <
        thermalAvg β (alignedCluster n ω_mol K1) (fun x => x i ^ 2) := by
      rw [hx1 i, hx2 i]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      have : ((n : ℝ) - 1) / (ω_mol ^ 2 + K2) < (n - 1) / (ω_mol ^ 2 + K1) :=
        div_lt_div_of_pos_left hn1 (by linarith) (by linarith)
      linarith
    have hpos : 0 < thermalAvg β (alignedCluster n ω_mol K2) (fun x => x i ^ 2) := by
      rw [hx2 i]
      have : 0 < ((n : ℝ) - 1) / (ω_mol ^ 2 + K2) := div_pos hn1 (by linarith)
      positivity
    refine ⟨?_, hlt, by rw [hS1, hS2]⟩
    unfold kirkwoodFactor
    rw [hS1, hS2]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left hlt hnR)

/-- **Theorem 3.3(b), softening interaction.** For `0 ≤ J < a` the collective variance is
`n/(β (a - J))`, so it diverges as `J → a⁻`, and the single-molecule variance strictly increases with
`J` on `0 < J < a`. -/
theorem softened_cluster_averages (n : ℕ) (hn : 0 < n) (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) :
    (∀ J, 0 ≤ J → J < a →
      Integrable (fun x => Real.exp (-β * softenedCluster n a J x)) ∧
      0 < ∫ x, Real.exp (-β * softenedCluster n a J x) ∧
      thermalAvg β (softenedCluster n a J) (fun x => (∑ i, x i) ^ 2) = n / (β * (a - J)) ∧
      ∀ i, thermalAvg β (softenedCluster n a J) (fun x => x i ^ 2) =
        1 / (β * n) * (1 / (a - J) + (n - 1) / a)) ∧
    ∀ J1 J2, 0 < J1 → J1 < J2 → J2 < a → ∀ i,
      thermalAvg β (softenedCluster n a J1) (fun x => x i ^ 2) <
        thermalAvg β (softenedCluster n a J2) (fun x => x i ^ 2) := by
  constructor
  · intro J hJ hJa
    exact ⟨integrable_boltzmann hn hβ hJ hJa, boltzmann_pos hn hβ hJ hJa,
      variance_sum hn hβ hJ hJa, variance_coord hn hβ hJ hJa⟩
  · intro J1 J2 hJ1 hJ12 hJ2a i
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [variance_coord hn hβ hJ1.le (hJ12.trans hJ2a),
      variance_coord hn hβ (hJ1.trans hJ12).le hJ2a]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have : 1 / (a - J1) < 1 / (a - J2) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith

/-- **Theorem 3.3(b), collective response.** The alignment does not change the restoring frequency
`ω_mol` of the center of mass. If the displacements `y_i(z)` solve the damped linear response
equations of the aligned cluster under a uniform unit force, at a `z` with `z² + zγ + ω_mol² ≠ 0`,
their mean is `1/(z² + zγ + ω_mol²)`. So the mean response does not depend on the alignment
strength. -/
theorem aligned_cluster_response (n : ℕ) (hn : 0 < n) (ω_mol K : ℝ) (z g : ℂ)
    (hres : z ^ 2 + z * g + (ω_mol : ℂ) ^ 2 ≠ 0) (y : Fin n → ℂ)
    (hy : ∀ i, (z ^ 2 + z * g + (ω_mol : ℂ) ^ 2) * y i + K / n * ∑ j, (y i - y j) = 1) :
    (∀ (x : Fin n → ℝ) i, HasDerivAt (fun s => alignedCluster n ω_mol K (Function.update x i s))
      (ω_mol ^ 2 * x i + K / n * ∑ j, (x i - x j)) (x i)) ∧
    (n : ℂ)⁻¹ * ∑ i, y i = (z ^ 2 + z * g + (ω_mol : ℂ) ^ 2)⁻¹ := by
  constructor
  · intro x i
    have hnR : (n : ℝ) ≠ 0 := by positivity
    rw [alignedCluster_eq hn]
    convert! softened_hasDerivAt n (ω_mol ^ 2 + K) K x i using 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hy i
    have hanti : ∑ i, ∑ j, (y i - y j) = 0 := by
      simp only [Finset.sum_sub_distrib]
      rw [Finset.sum_comm, sub_self]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hanti, mul_zero, add_zero]
      at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      at hsum
    rw [inv_mul_eq_iff_eq_mul₀ hnC, eq_mul_inv_iff_mul_eq₀ hres, mul_comm]
    exact hsum

/-- The single-molecule numerator of Eq. (13). If all molecules contribute equally to Eq. (3), then
`λ_k² u_k(r_1)² (μ')²/m = Ω_{R,k}²/N`. -/
theorem single_molecule_numerator (N : ℕ) (hN : 0 < N) (lam ΩR s : ℝ) (strength : Fin N → ℝ)
    (heq : ∀ i, strength i = s) (hΩ : ΩR ^ 2 = lam ^ 2 * ∑ i, strength i) :
    lam ^ 2 * s = ΩR ^ 2 / N := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [hΩ]
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end OpticalCavityChemistryParadox
