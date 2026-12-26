-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Dynamics

import Mathlib

@[expose] public section

/-! # The linear flow of the harmonic Pauli--Fierz system

Hamilton's equations are `z' = A z` with a linear map `A` on phase space. Trajectories are therefore
`t ↦ exp(t A) z₀`, they are unique, and for a symmetric interaction the energy is
constant along them. -/

namespace OpticalCavityChemistryParadox.DonorFlow

open scoped BigOperators

variable (H : HarmonicPF)

lemma field_add (z w : H.Phase) (k : Fin H.M) :
    H.field (z + w) k = H.field z k + H.field w k := by
  simp only [HarmonicPF.field, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  ring

lemma field_smul (r : ℝ) (z : H.Phase) (k : Fin H.M) :
    H.field (r • z) k = r * H.field z k := by
  simp only [HarmonicPF.field, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Force on the coordinate of molecule `i`. -/
noncomputable def force (z : H.Phase) (i : Fin H.N) : ℝ :=
  -(H.Ω i ^ 2 * z.1.1 i) - ∑ j, H.Kint i j * z.1.1 j - ∑ k, H.lam k * H.u k i * H.field z k

/-- The linear vector field of Hamilton's equations. -/
noncomputable def genLin : H.Phase →ₗ[ℝ] H.Phase where
  toFun z := ((z.1.2, force H z), (z.2.2, fun k => -(H.ω k * H.field z k)))
  map_add' z w := by
    refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Prod.ext rfl (funext fun k => ?_))
    · simp only [force, field_add, Prod.fst_add, Pi.add_apply, Prod.mk_add_mk, mul_add,
        Finset.sum_add_distrib]
      ring
    · simp only [field_add, Pi.add_apply, Prod.mk_add_mk]
      ring
  map_smul' r z := by
    refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Prod.ext rfl (funext fun k => ?_))
    · simp only [force, field_smul, Prod.smul_fst, Pi.smul_apply, Prod.smul_mk, smul_eq_mul,
        RingHom.id_apply, mul_sub, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [field_smul, Pi.smul_apply, Prod.smul_mk, smul_eq_mul, RingHom.id_apply]
      ring

/-- The vector field as a continuous linear map. -/
noncomputable def gen : H.Phase →L[ℝ] H.Phase := LinearMap.toContinuousLinearMap (genLin H)

lemma gen_apply (z : H.Phase) :
    gen H z = ((z.1.2, force H z), (z.2.2, fun k => -(H.ω k * H.field z k))) := rfl

lemma isTrajectory_iff (z : ℝ → H.Phase) :
    H.IsTrajectory z ↔ ∀ t, HasDerivAt z (gen H (z t)) t := by
  constructor
  · intro h t
    obtain ⟨h1, h2, h3, h4⟩ := h t
    exact ((hasDerivAt_pi.2 h1).prodMk (hasDerivAt_pi.2 h2)).prodMk
      ((hasDerivAt_pi.2 h3).prodMk (hasDerivAt_pi.2 h4))
  · intro h t
    have hx := hasDerivAt_pi.1
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt.comp_hasDerivAt
        t (h t))
    have hp := hasDerivAt_pi.1
      (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt.comp_hasDerivAt
        t (h t))
    have hq := hasDerivAt_pi.1
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.comp_hasDerivAt
        t (h t))
    have hpc := hasDerivAt_pi.1
      (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.comp_hasDerivAt
        t (h t))
    exact ⟨hx, hp, hq, hpc⟩

/-- The flow `exp(t A)`. -/
noncomputable def flow (t : ℝ) : H.Phase →L[ℝ] H.Phase := NormedSpace.exp (t • gen H)

lemma flow_zero (z : H.Phase) : flow H 0 z = z := by
  simp [flow]

lemma flow_isTrajectory (z0 : H.Phase) : H.IsTrajectory fun t => flow H t z0 := by
  rw [isTrajectory_iff]
  intro t
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (gen H) t).clm_apply (hasDerivAt_const t z0)
  simpa [flow] using h

/-- Trajectories are determined by their value at time zero. -/
lemma trajectory_unique {z w : ℝ → H.Phase} (hz : H.IsTrajectory z) (hw : H.IsTrajectory w)
    (h0 : z 0 = w 0) : z = w := by
  rw [isTrajectory_iff] at hz hw
  exact ODE_solution_unique_univ (v := fun _ => gen H) (s := fun _ => Set.univ) (t₀ := 0)
    (fun _ => (gen H).lipschitzWith.lipschitzOnWith) (fun t => ⟨hz t, trivial⟩)
    (fun t => ⟨hw t, trivial⟩) h0

lemma trajectory_eq_flow {z : ℝ → H.Phase} (hz : H.IsTrajectory z) (t : ℝ) :
    z t = flow H t (z 0) :=
  congrFun (trajectory_unique H hz (flow_isTrajectory H (z 0)) (flow_zero H _).symm) t

/-- Power balance: the energy of a trajectory has zero derivative. -/
lemma energy_hasDerivAt (hK : H.Kint.IsSymm) {z : ℝ → H.Phase} (hz : H.IsTrajectory z) (t : ℝ) :
    HasDerivAt (fun s => H.energy (z s)) 0 t := by
  obtain ⟨hx, hp, hq, hpc⟩ := hz t
  have hfield : ∀ k, HasDerivAt (fun s => H.field (z s) k)
      (H.ω k * (z t).2.2 k + H.lam k * ∑ i, H.u k i * (z t).1.2 i) t := fun k =>
    ((hq k).const_mul _).add
      ((HasDerivAt.fun_sum fun i _ => (hx i).const_mul (H.u k i)).const_mul _)
  have hmol : HasDerivAt (fun s => ∑ i, H.molEnergy i (z s))
      (∑ i, ((z t).1.2 i * force H (z t) i + H.Ω i ^ 2 * ((z t).1.1 i * (z t).1.2 i))) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (((hp i).pow 2).div_const 2).add (((hx i).pow 2).const_mul (H.Ω i ^ 2 / 2))
    refine h.congr_deriv ?_
    simp only [force]
    push_cast
    ring
  have hint : HasDerivAt (fun s => 1 / 2 * ∑ i, ∑ j, H.Kint i j * (z s).1.1 i * (z s).1.1 j)
      (1 / 2 * ∑ i, ∑ j, (H.Kint i j * (z t).1.2 i * (z t).1.1 j +
        H.Kint i j * (z t).1.1 i * (z t).1.2 j)) t := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_)
    exact ((hx i).const_mul (H.Kint i j)).mul (hx j)
  have hcav : HasDerivAt (fun s => ∑ k, ((z s).2.2 k ^ 2 / 2 + H.field (z s) k ^ 2 / 2))
      (∑ k, H.field (z t) k * (H.lam k * ∑ i, H.u k i * (z t).1.2 i)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine ((((hpc k).pow 2).div_const 2).add (((hfield k).pow 2).div_const 2)).congr_deriv ?_
    push_cast
    ring
  refine ((hmol.add hint).add hcav).congr_deriv ?_
  have hsymm : ∑ i, ∑ j, H.Kint i j * (z t).1.1 i * (z t).1.2 j =
      ∑ i, ∑ j, H.Kint i j * (z t).1.2 i * (z t).1.1 j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hK.apply i j]
    ring
  have hcavsum : ∑ k, H.field (z t) k * (H.lam k * ∑ i, H.u k i * (z t).1.2 i) =
      ∑ i, (z t).1.2 i * ∑ k, H.lam k * H.u k i * H.field (z t) k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hmolsum : ∑ i, ((z t).1.2 i * force H (z t) i + H.Ω i ^ 2 * ((z t).1.1 i * (z t).1.2 i)) =
      -(∑ i, ∑ j, H.Kint i j * (z t).1.2 i * (z t).1.1 j) -
        ∑ i, (z t).1.2 i * ∑ k, H.lam k * H.u k i * H.field (z t) k := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, H.Kint i j * (z t).1.2 i * (z t).1.1 j =
        (z t).1.2 i * ∑ j, H.Kint i j * (z t).1.1 j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, force]
    ring
  simp only [Finset.sum_add_distrib] at hmolsum ⊢
  rw [hmolsum, hsymm, hcavsum]
  ring

lemma energy_const (hK : H.Kint.IsSymm) {z : ℝ → H.Phase} (hz : H.IsTrajectory z) (t : ℝ) :
    H.energy (z t) = H.energy (z 0) :=
  is_const_of_deriv_eq_zero (fun s => (energy_hasDerivAt H hK hz s).differentiableAt)
    (fun s => (energy_hasDerivAt H hK hz s).deriv) t 0

lemma energy_flow (hK : H.Kint.IsSymm) (t : ℝ) (z : H.Phase) :
    H.energy (flow H t z) = H.energy z := by
  have h := energy_const H hK (flow_isTrajectory H z) t
  simpa only [flow_zero] using h

end OpticalCavityChemistryParadox.DonorFlow
