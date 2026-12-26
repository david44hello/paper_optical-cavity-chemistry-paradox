-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics

import OpticalCavityChemistryParadox.Phys.Donor.Flow
import OpticalCavityChemistryParadox.Phys.Donor.Thermal
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators Matrix
open MeasureTheory
open DonorThermal (IsQuad)

/-- For a symmetric interaction `K_int`, every initial condition has exactly one trajectory, and the
full energy is conserved. -/
theorem harmonic_flow (H : HarmonicPF) (hK : H.Kint.IsSymm) :
    (∀ z0 : H.Phase, ∃! z : ℝ → H.Phase, H.IsTrajectory z ∧ z 0 = z0) ∧
      ∀ z : ℝ → H.Phase, H.IsTrajectory z → ∀ t, H.energy (z t) = H.energy (z 0) := by
  refine ⟨fun z0 => ⟨fun t => DonorFlow.flow H t z0,
    ⟨DonorFlow.flow_isTrajectory H z0, DonorFlow.flow_zero H z0⟩, fun w hw => ?_⟩,
    fun z hz t => DonorFlow.energy_const H hK hz t⟩
  exact DonorFlow.trajectory_unique H hw.1 (DonorFlow.flow_isTrajectory H z0)
    (hw.2.trans (DonorFlow.flow_zero H z0).symm)

/-! ### Quadratic energies on phase space -/

private lemma phase_isAddHaar (H : HarmonicPF) : (volume : Measure H.Phase).IsAddHaarMeasure := by
  have h : ∀ n : ℕ, (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).IsAddHaarMeasure := fun n =>
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n → ℝ)) volume
  have h1 := h H.N
  have h2 := h H.M
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure ((Fin H.N → ℝ) × (Fin H.N → ℝ)))
    (volume : Measure ((Fin H.M → ℝ) × (Fin H.M → ℝ)))

/-- Coordinate of molecule `i`. -/
private noncomputable def cx (H : HarmonicPF) (i : Fin H.N) : H.Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (Fin H.N → ℝ) (Fin H.N → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _))

/-- Momentum of molecule `i`. -/
private noncomputable def cp (H : HarmonicPF) (i : Fin H.N) : H.Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ (Fin H.N → ℝ) (Fin H.N → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _))

/-- Momentum of mode `k`. -/
private noncomputable def cpc (H : HarmonicPF) (k : Fin H.M) : H.Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.snd ℝ (Fin H.M → ℝ) (Fin H.M → ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Field variable of mode `k` as a linear functional. -/
private noncomputable def cfield (H : HarmonicPF) (k : Fin H.M) : H.Phase →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => H.field z k
      map_add' := fun z w => DonorFlow.field_add H z w k
      map_smul' := fun r z => DonorFlow.field_smul H r z k }

private lemma molEnergy_isQuad (H : HarmonicPF) (i : Fin H.N) : IsQuad (H.molEnergy i) := by
  have h := ((IsQuad.linMul (cp H i) (cp H i)).const_mul (1 / 2)).add
    ((IsQuad.linMul (cx H i) (cx H i)).const_mul (H.Ω i ^ 2 / 2))
  have e : H.molEnergy i = fun z => 1 / 2 * (cp H i z * cp H i z) +
      H.Ω i ^ 2 / 2 * (cx H i z * cx H i z) := by
    funext z
    change z.1.2 i ^ 2 / 2 + H.Ω i ^ 2 / 2 * z.1.1 i ^ 2 =
      1 / 2 * (z.1.2 i * z.1.2 i) + H.Ω i ^ 2 / 2 * (z.1.1 i * z.1.1 i)
    ring
  rw [e]
  exact h

private lemma energy_isQuad (H : HarmonicPF) : IsQuad H.energy := by
  have h := ((IsQuad.sum Finset.univ fun i => molEnergy_isQuad H i).add
    ((IsQuad.sum Finset.univ fun i => IsQuad.sum Finset.univ fun j =>
      (IsQuad.linMul (cx H i) (cx H j)).const_mul (H.Kint i j)).const_mul (1 / 2))).add
    (IsQuad.sum Finset.univ fun k => ((IsQuad.linMul (cpc H k) (cpc H k)).const_mul (1 / 2)).add
      ((IsQuad.linMul (cfield H k) (cfield H k)).const_mul (1 / 2)))
  have e : H.energy = fun z => ((∑ i, H.molEnergy i z) +
      1 / 2 * ∑ i, ∑ j, H.Kint i j * (cx H i z * cx H j z)) +
      ∑ k, (1 / 2 * (cpc H k z * cpc H k z) + 1 / 2 * (cfield H k z * cfield H k z)) := by
    funext z
    change (∑ i, H.molEnergy i z) + 1 / 2 * ∑ i, ∑ j, H.Kint i j * z.1.1 i * z.1.1 j +
        ∑ k, (z.2.2 k ^ 2 / 2 + H.field z k ^ 2 / 2) = ((∑ i, H.molEnergy i z) +
      1 / 2 * ∑ i, ∑ j, H.Kint i j * (z.1.1 i * z.1.1 j)) +
      ∑ k, (1 / 2 * (z.2.2 k * z.2.2 k) + 1 / 2 * (H.field z k * H.field z k))
    congr 1
    · simp only [mul_assoc]
    · exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact h

private lemma molEnergy_nonneg (H : HarmonicPF) (i : Fin H.N) (z : H.Phase) :
    0 ≤ H.molEnergy i z := by
  unfold HarmonicPF.molEnergy
  positivity

/-- The energy dominates `(1 - κ)` times the molecular energies plus the field energy. -/
private lemma mol_add_cav_le {H : HarmonicPF} {κ : ℝ} (hH : H.IsPhysical κ) (z : H.Phase) :
    (1 - κ) * ∑ i, H.molEnergy i z + ∑ k, (z.2.2 k ^ 2 / 2 + H.field z k ^ 2 / 2) ≤
      H.energy z := by
  have h1 := hH.Kint_lower z.1.1
  have h2 : ∑ i, H.molEnergy i z =
      (∑ i, z.1.2 i ^ 2) / 2 + (∑ i, H.Ω i ^ 2 * z.1.1 i ^ 2) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      unfold HarmonicPF.molEnergy
      ring
  have h3 : 0 ≤ κ * ∑ i, z.1.2 i ^ 2 :=
    mul_nonneg hH.κ_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
  unfold HarmonicPF.energy
  rw [h2]
  linarith

private lemma cav_nonneg (H : HarmonicPF) (z : H.Phase) :
    0 ≤ ∑ k, (z.2.2 k ^ 2 / 2 + H.field z k ^ 2 / 2) :=
  Finset.sum_nonneg fun k _ => by positivity

private lemma mol_sum_le {H : HarmonicPF} {κ : ℝ} (hH : H.IsPhysical κ) (z : H.Phase) :
    (1 - κ) * ∑ i, H.molEnergy i z ≤ H.energy z :=
  (le_add_of_nonneg_right (cav_nonneg H z)).trans (mol_add_cav_le hH z)

private lemma energy_pos {H : HarmonicPF} {κ : ℝ} (hH : H.IsPhysical κ) (z : H.Phase)
    (hz : z ≠ 0) : 0 < H.energy z := by
  by_contra hneg
  apply hz
  have h1 := mol_add_cav_le hH z
  have h2 := cav_nonneg H z
  have h3 : 0 ≤ ∑ i, H.molEnergy i z := Finset.sum_nonneg fun i _ => molEnergy_nonneg H i z
  have hκ : 0 < 1 - κ := sub_pos.2 hH.κ_lt
  have h4 := mul_nonneg hκ.le h3
  have hmol : ∑ i, H.molEnergy i z = 0 := by
    have : (1 - κ) * ∑ i, H.molEnergy i z = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hκ.ne'
  have hcav : ∑ k, (z.2.2 k ^ 2 / 2 + H.field z k ^ 2 / 2) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => molEnergy_nonneg H i z] at hmol
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity] at hcav
  have hx : ∀ i, z.1.1 i = 0 := fun i => by
    have h := hmol i (Finset.mem_univ i)
    unfold HarmonicPF.molEnergy at h
    have hΩ := hH.Ω_pos i
    have : H.Ω i ^ 2 / 2 * z.1.1 i ^ 2 = 0 := by
      have a1 : 0 ≤ z.1.2 i ^ 2 / 2 := by positivity
      have a2 : 0 ≤ H.Ω i ^ 2 / 2 * z.1.1 i ^ 2 := by positivity
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (by positivity))
  have hp : ∀ i, z.1.2 i = 0 := fun i => by
    have h := hmol i (Finset.mem_univ i)
    unfold HarmonicPF.molEnergy at h
    rw [hx i] at h
    simpa using h
  have hf : ∀ k, H.field z k = 0 ∧ z.2.2 k = 0 := fun k => by
    have h := hcav k (Finset.mem_univ k)
    have a1 := sq_nonneg (z.2.2 k)
    have a2 := sq_nonneg (H.field z k)
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
  have hq : ∀ k, z.2.1 k = 0 := fun k => by
    have h := (hf k).1
    unfold HarmonicPF.field at h
    simp only [hx, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (hH.ω_pos k).ne'
  exact Prod.ext (Prod.ext (funext hx) (funext hp)) (Prod.ext (funext hq) (funext fun k => (hf k).2))

/-- The acceptors carry at most `energy z / (1 - κ)`. -/
private lemma acceptor_average_le {H : HarmonicPF} {κ : ℝ} (hH : H.IsPhysical κ) (hN : 2 ≤ H.N)
    (donor : Fin H.N) (z : H.Phase) :
    1 / ((H.N : ℝ) - 1) * ∑ i ∈ Finset.univ.erase donor, H.molEnergy i z ≤
      H.energy z / ((1 - κ) * ((H.N : ℝ) - 1)) := by
  have hN' : (0 : ℝ) < (H.N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ H.N := by exact_mod_cast hN
    linarith
  have hκ : 0 < 1 - κ := sub_pos.2 hH.κ_lt
  have h1 : ∑ i ∈ Finset.univ.erase donor, H.molEnergy i z ≤ ∑ i, H.molEnergy i z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun i _ _ => molEnergy_nonneg H i z
  have h2 := mol_sum_le hH z
  rw [one_div_mul_eq_div, div_le_div_iff₀ hN' (mul_pos hκ hN')]
  calc (∑ i ∈ Finset.univ.erase donor, H.molEnergy i z) * ((1 - κ) * ((H.N : ℝ) - 1))
      ≤ (∑ i, H.molEnergy i z) * ((1 - κ) * ((H.N : ℝ) - 1)) := by gcongr
    _ = ((1 - κ) * ∑ i, H.molEnergy i z) * ((H.N : ℝ) - 1) := by ring
    _ ≤ H.energy z * ((H.N : ℝ) - 1) := by gcongr

/-- **Proposition 3.4(ii), single-donor bound in the isolated harmonic system.** All frequencies are
positive, and the symmetric interaction obeys `xᵀ K_int x ≥ -κ ∑_i Ω_i² x_i²` with `0 ≤ κ < 1`. The
system starts in thermal equilibrium at inverse temperature `β` (first statement) or at rest at zero
temperature (second statement). A displacement `d` of the coordinate and momentum of the donor alone
injects the work `W_inj`. In the first statement `W_inj` and all energies are thermal averages. At
every later time the excess of the bare energy `p_i²/2 + Ω_i² x_i²/2` of each acceptor is
nonnegative and the excesses of all acceptors sum to at most `W_inj/(1-κ)`. Their average is
therefore at most `W_inj/((1-κ)(N-1))`. For a positive semidefinite interaction `κ` may be chosen as
`0`, and the bound is then `W_inj/(N-1)`. -/
theorem single_donor_bound (H : HarmonicPF) {κ : ℝ} (hH : H.IsPhysical κ) (hN : 2 ≤ H.N) (donor : Fin H.N)
    (a b : ℝ) (Φ : ℝ → H.Phase → H.Phase)
    (hΦ : ∀ z0, H.IsTrajectory (fun t => Φ t z0) ∧ Φ 0 z0 = z0) :
    let d : H.Phase := ((Pi.single donor a, Pi.single donor b), (0, 0))
    (∀ β : ℝ, 0 < β →
      let G := gibbsMeasure β H.energy
      let ρ := (G Set.univ)⁻¹ • G
      let avg : (H.Phase → ℝ) → ℝ := fun f => ∫ z, f z ∂ρ
      let W := avg (fun z => H.energy (z + d)) - avg H.energy
      IsProbabilityMeasure ρ ∧ Integrable H.energy ρ ∧
        ∀ t, (∀ i, Integrable (fun z => H.molEnergy i (Φ t (z + d))) ρ ∧
            0 ≤ avg (fun z => H.molEnergy i (Φ t (z + d))) - avg (H.molEnergy i)) ∧
          1 / ((H.N : ℝ) - 1) * ∑ i ∈ Finset.univ.erase donor,
            (avg (fun z => H.molEnergy i (Φ t (z + d))) - avg (H.molEnergy i)) ≤
              W / ((1 - κ) * ((H.N : ℝ) - 1))) ∧
      ∀ t, 1 / ((H.N : ℝ) - 1) * ∑ i ∈ Finset.univ.erase donor, H.molEnergy i (Φ t d) ≤
        H.energy d / ((1 - κ) * ((H.N : ℝ) - 1)) := by
  intro d
  have := phase_isAddHaar H
  have hK := hH.Kint_symm
  have hflow : ∀ t z, Φ t z = DonorFlow.flow H t z := fun t z => by
    have h := DonorFlow.trajectory_eq_flow H (hΦ z).1 t
    simp only [(hΦ z).2] at h
    exact h
  have henergy : ∀ t, H.energy (Φ t d) = H.energy d := fun t => by
    rw [hflow, DonorFlow.energy_flow H hK]
  have hbound : ∀ t, 1 / ((H.N : ℝ) - 1) * ∑ i ∈ Finset.univ.erase donor, H.molEnergy i (Φ t d) ≤
      H.energy d / ((1 - κ) * ((H.N : ℝ) - 1)) := fun t => by
    rw [← henergy t]
    exact acceptor_average_le hH hN donor (Φ t d)
  refine ⟨fun β hβ => ?_, hbound⟩
  intro G ρ avg W
  have hU := energy_isQuad H
  have hpos := energy_pos hH
  have hprob : IsProbabilityMeasure ρ := DonorThermal.law_isProbability hU hpos hβ
  have hint : Integrable H.energy ρ := by
    have h := DonorThermal.law_integrable hU hpos hβ hU 0
    simp only [add_zero] at h
    exact h
  have hW : W = H.energy d := by
    have h := (DonorThermal.law_shift hU hpos hβ hU (ContinuousLinearMap.id ℝ H.Phase)
      (fun _ => rfl) d).2
    change avg (fun z => H.energy (z + d)) = avg H.energy + H.energy d at h
    change avg (fun z => H.energy (z + d)) - avg H.energy = H.energy d
    rw [h, add_sub_cancel_left]
  have hmol : ∀ t i, Integrable (fun z => H.molEnergy i (Φ t (z + d))) ρ ∧
      avg (fun z => H.molEnergy i (Φ t (z + d))) - avg (H.molEnergy i) =
        H.molEnergy i (Φ t d) := fun t i => by
    have h := DonorThermal.law_shift hU hpos hβ (molEnergy_isQuad H i) (DonorFlow.flow H t)
      (DonorFlow.energy_flow H hK t) (DonorFlow.flow H t d)
    have e : (fun z => H.molEnergy i (Φ t (z + d))) =
        fun z => H.molEnergy i (DonorFlow.flow H t z + DonorFlow.flow H t d) := by
      funext z
      rw [hflow, map_add]
    rw [e, hflow]
    obtain ⟨ha, hb⟩ := h
    refine ⟨ha, ?_⟩
    change avg (fun z => H.molEnergy i (DonorFlow.flow H t z + DonorFlow.flow H t d)) =
      avg (H.molEnergy i) + H.molEnergy i (DonorFlow.flow H t d) at hb
    rw [hb, add_sub_cancel_left]
  refine ⟨hprob, hint, fun t => ⟨fun i => ⟨(hmol t i).1, ?_⟩, ?_⟩⟩
  · rw [(hmol t i).2]
    exact molEnergy_nonneg H i _
  · rw [hW, Finset.sum_congr rfl fun i _ => (hmol t i).2]
    exact hbound t

/-! ### Reduction of the block-Hadamard system to pairs -/

/-- Two molecules coupled with strength `g` to one mode. -/
private noncomputable def pairPF (Ω ω g : ℝ) : HarmonicPF where
  N := 2
  M := 1
  Ω := fun _ => Ω
  ω := fun _ => ω
  lam := fun _ => g
  u := fun _ _ => 1
  Kint := 0

private lemma pair_field (Ω ω g : ℝ) (w : (pairPF Ω ω g).Phase) (k : Fin 1) :
    (pairPF Ω ω g).field w k = ω * w.2.1 (0 : Fin 1) + g * (w.1.1 (0 : Fin 2) + w.1.1 (1 : Fin 2)) := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  change ω * w.2.1 (0 : Fin 1) + g * ∑ i : Fin 2, 1 * w.1.1 i = _
  rw [Fin.sum_univ_two]
  ring

/-- The equations of motion of the pair system, written out. -/
private lemma pair_isTrajectory_iff (Ω ω g : ℝ) (w : ℝ → (pairPF Ω ω g).Phase) :
    (pairPF Ω ω g).IsTrajectory w ↔ ∀ t,
      (∀ i : Fin 2, HasDerivAt (fun s => (w s).1.1 i) ((w t).1.2 i) t) ∧
      (∀ i : Fin 2, HasDerivAt (fun s => (w s).1.2 i)
        (-(Ω ^ 2 * (w t).1.1 i) - g * (pairPF Ω ω g).field (w t) (0 : Fin 1)) t) ∧
      HasDerivAt (fun s => (w s).2.1 (0 : Fin 1)) ((w t).2.2 (0 : Fin 1)) t ∧
      HasDerivAt (fun s => (w s).2.2 (0 : Fin 1))
        (-(ω * (pairPF Ω ω g).field (w t) (0 : Fin 1))) t := by
  have hforce : ∀ t (i : Fin 2), -(Ω ^ 2 * (w t).1.1 i) -
      ∑ j : Fin 2, (0 : Matrix (Fin 2) (Fin 2) ℝ) i j * (w t).1.1 j -
        ∑ k : Fin 1, g * 1 * (pairPF Ω ω g).field (w t) k =
      -(Ω ^ 2 * (w t).1.1 i) - g * (pairPF Ω ω g).field (w t) (0 : Fin 1) := fun t i => by
    simp
  constructor
  · intro h t
    obtain ⟨h1, h2, h3, h4⟩ := h t
    exact ⟨h1, fun i => (h2 i).congr_deriv (hforce t i), h3 (0 : Fin 1), h4 (0 : Fin 1)⟩
  · intro h t
    obtain ⟨h1, h2, h3, h4⟩ := h t
    refine ⟨h1, fun i => (h2 i).congr_deriv (hforce t i).symm, fun k => ?_, fun k => ?_⟩
    · have hk : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst hk
      exact h3
    · have hk : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst hk
      exact h4

/-- A function that vanishes for positive times has zero derivative there. -/
private lemma deriv_zero_of_pos {f : ℝ → ℝ} {f' t : ℝ} (hf : ∀ s, 0 < s → f s = 0) (ht : 0 < t)
    (h : HasDerivAt f f' t) : f' = 0 := by
  have h0 : f =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs using hf s hs
  exact h.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0)

/-- In the pair system a kick of the first molecule reaches the second one. -/
private lemma pair_excited {Ω ω g : ℝ} (hΩ : Ω ≠ 0) (hg : g ≠ 0) {w : ℝ → (pairPF Ω ω g).Phase}
    (hw : (pairPF Ω ω g).IsTrajectory w) (hp : (w 0).1.2 (0 : Fin 2) ≠ 0) :
    ∃ t0 > 0, 0 < (pairPF Ω ω g).molEnergy (1 : Fin 2) (w t0) := by
  by_contra hcon
  push Not at hcon
  have ht := (pair_isTrajectory_iff Ω ω g w).1 hw
  have hmol : ∀ t, 0 < t → (w t).1.2 (1 : Fin 2) ^ 2 / 2 + Ω ^ 2 / 2 * (w t).1.1 (1 : Fin 2) ^ 2 ≤ 0 :=
    hcon
  have hx1 : ∀ t, 0 < t → (w t).1.1 (1 : Fin 2) = 0 := fun t h => by
    have a1 : 0 ≤ (w t).1.2 (1 : Fin 2) ^ 2 / 2 := by positivity
    have a2 : 0 ≤ Ω ^ 2 / 2 * (w t).1.1 (1 : Fin 2) ^ 2 := by positivity
    have a3 : Ω ^ 2 / 2 * (w t).1.1 (1 : Fin 2) ^ 2 = 0 := by linarith [hmol t h]
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 a3).resolve_left (by positivity))
  have hp1 : ∀ t, 0 < t → (w t).1.2 (1 : Fin 2) = 0 := fun t h =>
    deriv_zero_of_pos hx1 h ((ht t).1 1)
  have hfield : ∀ t, 0 < t → (pairPF Ω ω g).field (w t) (0 : Fin 1) = 0 := fun t h => by
    have h1 := deriv_zero_of_pos hp1 h ((ht t).2.1 1)
    rw [hx1 t h] at h1
    have h2 : g * (pairPF Ω ω g).field (w t) (0 : Fin 1) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left hg
  have hfield' : ∀ t, 0 < t → ω * (w t).2.2 (0 : Fin 1) +
      g * ((w t).1.2 (0 : Fin 2) + (w t).1.2 (1 : Fin 2)) = 0 := fun t h => by
    refine deriv_zero_of_pos (fun s hs => ?_) h
      (((ht t).2.2.1.const_mul ω).add ((((ht t).1 0).add ((ht t).1 1)).const_mul g))
    have := hfield s hs
    rw [pair_field] at this
    exact this
  have hx0 : ∀ t, 0 < t → (w t).1.1 (0 : Fin 2) = 0 := fun t h => by
    have h1 := deriv_zero_of_pos hfield' h
      (((ht t).2.2.2.const_mul ω).add ((((ht t).2.1 0).add ((ht t).2.1 1)).const_mul g))
    rw [hfield t h, hx1 t h] at h1
    have h2 : g * Ω ^ 2 * (w t).1.1 (0 : Fin 2) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hg (pow_ne_zero 2 hΩ))
  have hp0 : ∀ t, 0 < t → (w t).1.2 (0 : Fin 2) = 0 := fun t h =>
    deriv_zero_of_pos hx0 h ((ht t).1 0)
  have hlim : Filter.Tendsto (fun s => (w s).1.2 (0 : Fin 2)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((w 0).1.2 (0 : Fin 2))) :=
    ((ht 0).2.1 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Filter.Tendsto (fun s => (w s).1.2 (0 : Fin 2)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hp0 s hs).symm
  exact hp (tendsto_nhds_unique hlim hlim0)

section Block

variable {M : ℕ} {Had : Matrix (Fin M) (Fin M) ℝ} {Ω ω α : ℝ}

/-- Coordinates of the pair `(j, j + M)` and of its collective mode `M^{-1/2} ∑_k H_{kj} q_k`. -/
private noncomputable def pairProj (j : Fin M) (z : (blockHadamard M Had Ω ω α).Phase) :
    (pairPF Ω ω (Real.sqrt (α / 2))).Phase :=
  ((![z.1.1 (Fin.castAdd M j), z.1.1 (Fin.natAdd M j)],
    ![z.1.2 (Fin.castAdd M j), z.1.2 (Fin.natAdd M j)]),
    (fun _ => (Real.sqrt M)⁻¹ * ∑ k : Fin M, Had k j * z.2.1 k,
      fun _ => (Real.sqrt M)⁻¹ * ∑ k : Fin M, Had k j * z.2.2 k))

private lemma block_field (z : (blockHadamard M Had Ω ω α).Phase) (k : Fin M) :
    (blockHadamard M Had Ω ω α).field z k = ω * z.2.1 k + Real.sqrt (α / (2 * M)) *
      ∑ l : Fin M, Had k l * (z.1.1 (Fin.castAdd M l) + z.1.1 (Fin.natAdd M l)) := by
  change ω * z.2.1 k + Real.sqrt (α / (2 * M)) *
    ∑ i : Fin (M + M), Fin.append (Had k) (Had k) i * z.1.1 i = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_add, Finset.sum_add_distrib]

/-- Columns of a Hadamard-type matrix are orthogonal. -/
private lemma column_orthogonal (hM : 0 < M)
    (hHad : Had * Hadᵀ = (M : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)) (j l : Fin M) :
    ∑ k, Had k j * Had k l = if j = l then (M : ℝ) else 0 := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 : Had * ((M : ℝ)⁻¹ • Hadᵀ) = 1 := by
    rw [Matrix.mul_smul, hHad, smul_smul, inv_mul_cancel₀ hM', one_smul]
  have h2 := mul_eq_one_comm.1 h1
  have h3 := congrFun (congrFun h2 j) l
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Matrix.one_apply] at h3
  have h4 : ∑ k, Had k j * Had k l = (M : ℝ) * ∑ k, (M : ℝ)⁻¹ * Had k j * Had k l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  rw [h4, h3]
  split_ifs <;> simp

private lemma coupling_scale (hM : 0 < M) :
    Real.sqrt M * Real.sqrt (α / (2 * M)) = Real.sqrt (α / 2) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← Real.sqrt_mul hM'.le]
  congr 1
  field_simp

/-- The Hadamard transform of the field variables is the field variable of the pair. -/
private lemma field_transform (hM : 0 < M)
    (hHad : Had * Hadᵀ = (M : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)) (j : Fin M)
    (z : (blockHadamard M Had Ω ω α).Phase) :
    ∑ k : Fin M, Had k j * (blockHadamard M Had Ω ω α).field z k =
      Real.sqrt M * (pairPF Ω ω (Real.sqrt (α / 2))).field (pairProj j z) (0 : Fin 1) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM').ne'
  set y : Fin M → ℝ := fun l => z.1.1 (Fin.castAdd M l) + z.1.1 (Fin.natAdd M l) with hy
  have h1 : ∑ k : Fin M, Had k j * ∑ l : Fin M, Had k l * y l = M * y j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ k, Had k j * (Had k l * y l) = (if j = l then (M : ℝ) else 0) * y l := fun l => by
      rw [← column_orthogonal hM hHad j l, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp [this]
  have h2 : ∑ k : Fin M, Had k j * (blockHadamard M Had Ω ω α).field z k =
      ω * (∑ k : Fin M, Had k j * z.2.1 k) + Real.sqrt (α / (2 * M)) * (M * y j) := by
    rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [block_field]
    ring
  rw [h2, pair_field]
  change _ = Real.sqrt M * (ω * ((Real.sqrt M)⁻¹ * ∑ k : Fin M, Had k j * z.2.1 k) +
    Real.sqrt (α / 2) * y j)
  rw [← coupling_scale hM]
  have h3 : (M : ℝ) = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM'.le).symm
  generalize (∑ k : Fin M, Had k j * z.2.1 k) = S
  generalize y j = b
  have h4 : Real.sqrt M * (ω * ((Real.sqrt M)⁻¹ * S)) = ω * S := by
    field_simp
  linear_combination (Real.sqrt (α / (2 * M)) * b) * h3 - h4

/-- Each pair follows the equations of motion of the pair system. -/
private lemma pairProj_isTrajectory (hM : 0 < M)
    (hHad : Had * Hadᵀ = (M : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ)) (j : Fin M)
    {z : ℝ → (blockHadamard M Had Ω ω α).Phase} (hz : (blockHadamard M Had Ω ω α).IsTrajectory z) :
    (pairPF Ω ω (Real.sqrt (α / 2))).IsTrajectory fun t => pairProj j (z t) := by
  rw [pair_isTrajectory_iff]
  intro t
  obtain ⟨h1, h2, h3, h4⟩ := hz t
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM').ne'
  have hforce : ∀ i : Fin (M + M), (∀ k, Fin.append (Had k) (Had k) i = Had k j) →
      HasDerivAt (fun s => (z s).1.2 i) (-(Ω ^ 2 * (z t).1.1 i) - Real.sqrt (α / 2) *
        (pairPF Ω ω (Real.sqrt (α / 2))).field (pairProj j (z t)) (0 : Fin 1)) t := by
    intro i hi
    refine (h2 i).congr_deriv ?_
    change -(Ω ^ 2 * (z t).1.1 i) - ∑ l : Fin (M + M), (0 : Matrix (Fin (M + M)) (Fin (M + M)) ℝ) i l *
      (z t).1.1 l - ∑ k : Fin M, Real.sqrt (α / (2 * M)) * Fin.append (Had k) (Had k) i *
        (blockHadamard M Had Ω ω α).field (z t) k = _
    have e : ∑ k : Fin M, Real.sqrt (α / (2 * M)) * Fin.append (Had k) (Had k) i *
        (blockHadamard M Had Ω ω α).field (z t) k = Real.sqrt (α / (2 * M)) *
          ∑ k : Fin M, Had k j * (blockHadamard M Had Ω ω α).field (z t) k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hi k]; ring
    rw [e, field_transform hM hHad, ← mul_assoc, mul_comm (Real.sqrt (α / (2 * M))),
      coupling_scale hM]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨h1 (Fin.castAdd M j), h1 (Fin.natAdd M j)⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hforce (Fin.castAdd M j) fun k => Fin.append_left _ _ _,
      hforce (Fin.natAdd M j) fun k => Fin.append_right _ _ _⟩
  · exact (HasDerivAt.fun_sum fun (k : Fin M) _ => (h3 k).const_mul (Had k j)).const_mul _
  · refine ((HasDerivAt.fun_sum fun (k : Fin M) _ =>
      (h4 k).const_mul (Had k j)).const_mul (Real.sqrt M)⁻¹).congr_deriv ?_
    have e : ∑ k : Fin M, Had k j * -(ω * (blockHadamard M Had Ω ω α).field (z t) k) =
        -(ω * ∑ k : Fin M, Had k j * (blockHadamard M Had Ω ω α).field (z t) k) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    change (Real.sqrt M)⁻¹ * ∑ k : Fin M, Had k j * -(ω * (blockHadamard M Had Ω ω α).field (z t) k) = _
    rw [e, field_transform hM hHad]
    field_simp

end Block

/-- **Proposition 3.4(ii), block-Hadamard example.** Let `U = [H, H]` with `H Hᵀ = M 1`, equal
molecular frequencies, equal mode frequencies, `λ² = α/N` with `α > 0` and no direct interaction,
and let the system start at rest. Then a momentum kick of the donor concentrates energy in its
single paired acceptor. That acceptor reaches an energy `e > 0` at a time `t₀`, where `e` and `t₀`
do not depend on `M`, while all other acceptors stay at zero energy forever. The average over the
acceptors is nevertheless `O(1/N)` by the bound above. -/
theorem block_hadamard_pairing (Ω ω α p0 : ℝ) (hΩ : 0 < Ω) (hω : 0 < ω) (hα : 0 < α) (hp : p0 ≠ 0) :
    ∃ e > 0, ∃ t0 > 0, ∀ (M : ℕ) (Had : Matrix (Fin M) (Fin M) ℝ),
      Had * Hadᵀ = (M : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) →
      ∀ (i : Fin M) (z : ℝ → (blockHadamard M Had Ω ω α).Phase),
        (blockHadamard M Had Ω ω α).IsTrajectory z →
        z 0 = ((0, Pi.single (Fin.castAdd M i) p0), (0, 0)) →
        (blockHadamard M Had Ω ω α).molEnergy (Fin.natAdd M i) (z t0) = e ∧
          ∀ t j, j ≠ Fin.castAdd M i → j ≠ Fin.natAdd M i →
            (blockHadamard M Had Ω ω α).molEnergy j (z t) = 0 := by
  classical
  set g := Real.sqrt (α / 2) with hg
  have hg0 : g ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  let w0 : (pairPF Ω ω g).Phase := ((![0, 0], ![p0, 0]), (fun _ => 0, fun _ => 0))
  have hw := DonorFlow.flow_isTrajectory (pairPF Ω ω g) w0
  have hw0 : DonorFlow.flow (pairPF Ω ω g) 0 w0 = w0 := DonorFlow.flow_zero _ _
  obtain ⟨t0, ht0, he⟩ := pair_excited hΩ.ne' hg0 hw (by rw [hw0]; exact hp)
  refine ⟨_, he, t0, ht0, fun M Had hHad i z hz hz0 => ?_⟩
  have hM : 0 < M := i.pos
  have hproj := fun j => pairProj_isTrajectory hM hHad j hz
  have hx0 : ∀ l : Fin (M + M), (z 0).1.1 l = 0 := fun l => by rw [hz0]; rfl
  have hp0 : ∀ l : Fin (M + M), (z 0).1.2 l =
      (Pi.single (Fin.castAdd M i) p0 : Fin (M + M) → ℝ) l := fun l => by rw [hz0]
  have hq0 : ∀ k : Fin M, (z 0).2.1 k = 0 := fun k => by rw [hz0]; rfl
  have hpc0 : ∀ k : Fin M, (z 0).2.2 k = 0 := fun k => by rw [hz0]; rfl
  have hne : ∀ a b : Fin M, Fin.natAdd M a ≠ Fin.castAdd M b := fun a b h => by
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hinit : ∀ j, pairProj j (z 0) =
      ((![0, 0], ![if j = i then p0 else 0, 0]), (fun _ => 0, fun _ => 0)) := fun j => by
    unfold pairProj
    simp only [hx0, hp0, hq0, hpc0, mul_zero, Finset.sum_const_zero, Pi.single_apply, hne, ite_false,
      Fin.castAdd_inj]
    rfl
  constructor
  · have h := congrFun (DonorFlow.trajectory_unique _ (hproj i) hw
      (by rw [hw0, hinit i, ite_eq_left rfl]; rfl)) t0
    rw [← h]
    rfl
  · intro t j hj1 hj2
    have hzero : ∀ j', j' ≠ i → pairProj j' (z t) = 0 := fun j' hj' => by
      have h0 : (pairPF Ω ω g).IsTrajectory fun _ => 0 := by
        have h := DonorFlow.flow_isTrajectory (pairPF Ω ω g) 0
        simpa using h
      refine congrFun (DonorFlow.trajectory_unique _ (hproj j') h0 ?_) t
      change pairProj j' (z 0) = 0
      rw [hinit j', ite_eq_right hj']
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · funext a; fin_cases a <;> rfl
      · funext a; fin_cases a <;> rfl
    have hsplit : ∀ j : Fin (M + M),
        (∃ j', j = Fin.castAdd M j') ∨ ∃ j', j = Fin.natAdd M j' := fun j =>
      Fin.addCases (fun a => Or.inl ⟨a, rfl⟩) (fun a => Or.inr ⟨a, rfl⟩) j
    have hmol0 : ∀ a : Fin 2, (pairPF Ω ω g).molEnergy a 0 = 0 := fun a =>
      (molEnergy_isQuad (pairPF Ω ω g) a).map_zero
    rcases hsplit j with ⟨j', rfl⟩ | ⟨j', rfl⟩
    · have hj' : j' ≠ i := fun h => hj1 (by rw [h])
      have h := hmol0 0
      rw [← hzero j' hj'] at h
      exact h
    · have hj' : j' ≠ i := fun h => hj2 (by rw [h])
      have h := hmol0 1
      rw [← hzero j' hj'] at h
      exact h

end OpticalCavityChemistryParadox
