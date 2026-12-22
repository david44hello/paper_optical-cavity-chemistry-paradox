-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Defs.Dynamics
import OpticalCavityChemistryParadox.Proofs.FabryPerot
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators
open MeasureTheory Filter

/-! ### The mode count as a lattice sum -/

/-- The two polarizations double the lattice sum, also when the sum diverges. -/
private lemma modeCount_eq_two_mul (ω0 c nr L : ℝ) (W : ℝ → ℝ) :
    modeCount ω0 c nr L W = 2 * ∑' n : ℤ × ℤ, W (planarFreq ω0 c nr L n) := by
  unfold modeCount
  by_cases hs : Summable fun n : ℤ × ℤ => W (planarFreq ω0 c nr L n)
  · have hs2 : Summable fun n : (ℤ × ℤ) × Fin 2 => W (planarFreq ω0 c nr L n.1) := by
      refine Summable.of_abs ((summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨fun _ => ?_, ?_⟩)
      · exact (hasSum_fintype _).summable
      · simpa using hs.abs.mul_left 2
    rw [hs2.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp
  · have hs2 : ¬ Summable fun n : (ℤ × ℤ) × Fin 2 => W (planarFreq ω0 c nr L n.1) := fun h =>
      hs (h.comp_injective (i := fun n : ℤ × ℤ => (n, (0 : Fin 2)))
        fun _ _ hab => (Prod.mk.inj hab).1)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs2, mul_zero]

/-- The band edge is the lowest frequency of the branch. -/
private lemma le_planarFreq (ω0 c nr L : ℝ) (n : ℤ × ℤ) :
    ω0 ≤ planarFreq ω0 c nr L n := by
  unfold planarFreq fpDispersion
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))

/-- The full-band weight is nonnegative. -/
private lemma fpWeightFB_nonneg (ω0 ωUV ω : ℝ) : 0 ≤ fpWeightFB ω0 ωUV ω := by
  unfold fpWeightFB
  split_ifs <;> positivity

/-- Below the cutoff each transverse index is bounded. -/
private lemma abs_le_of_planarFreq_le {ω0 c nr L ωUV : ℝ} (hω0 : 0 < ω0) (hc : 0 < c)
    (hnr : 0 < nr) (hL : 0 < L) {n : ℤ × ℤ} (hn : planarFreq ω0 c nr L n ≤ ωUV) :
    |(n.1 : ℝ)| ≤ ωUV / (c / nr * (2 * Real.pi / L)) ∧
      |(n.2 : ℝ)| ≤ ωUV / (c / nr * (2 * Real.pi / L)) := by
  have hUV : 0 < ωUV := lt_of_lt_of_le hω0 ((le_planarFreq ω0 c nr L n).trans hn)
  have hs : 0 < c / nr * (2 * Real.pi / L) := by positivity
  set s : ℝ := c / nr * (2 * Real.pi / L) with hsdef
  have h1 : ω0 ^ 2 + (c / nr) ^ 2 * ((2 * Real.pi / L) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))
      ≤ ωUV ^ 2 := (Real.sqrt_le_left hUV.le).mp hn
  have h2 : s ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ≤ ωUV ^ 2 := by
    have : s ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) =
        (c / nr) ^ 2 * ((2 * Real.pi / L) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) := by
      rw [hsdef]; ring
    rw [this]
    nlinarith [sq_nonneg ω0]
  have key : ∀ y : ℝ, s ^ 2 * y ^ 2 ≤ ωUV ^ 2 → |y| ≤ ωUV / s := fun y hy => by
    rw [le_div_iff₀ hs]
    refine abs_le_of_sq_le_sq' (a := |y| * s) (b := ωUV) ?_ hUV.le |>.2
    rw [mul_pow, sq_abs]
    linarith
  constructor
  · refine key _ (le_trans ?_ h2)
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (n.2 : ℝ))]
  · refine key _ (le_trans ?_ h2)
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (n.1 : ℝ))]

/-- Only finitely many modes lie below the cutoff, so the full-band mode count converges. -/
private lemma summable_fpWeightFB {ω0 c nr L : ℝ} (ωUV : ℝ) (hω0 : 0 < ω0) (hc : 0 < c)
    (hnr : 0 < nr) (hL : 0 < L) :
    Summable fun n : (ℤ × ℤ) × Fin 2 => fpWeightFB ω0 ωUV (planarFreq ω0 c nr L n.1) := by
  set K : ℤ := ⌈ωUV / (c / nr * (2 * Real.pi / L))⌉ with hK
  refine summable_of_ne_finset_zero
    (s := (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K) ×ˢ (Finset.univ : Finset (Fin 2))) fun n hn => ?_
  unfold fpWeightFB
  refine ite_eq_right fun hcon => hn ?_
  obtain ⟨h1, h2⟩ := abs_le_of_planarFreq_le hω0 hc hnr hL hcon.2
  have hint : ∀ j : ℤ, |(j : ℝ)| ≤ ωUV / (c / nr * (2 * Real.pi / L)) → j ∈ Finset.Icc (-K) K :=
    fun j hj => by
      have hj' : ((|j| : ℤ) : ℝ) ≤ (K : ℝ) := by
        rw [Int.cast_abs]
        exact hj.trans (Int.le_ceil _)
      exact Finset.mem_Icc.mpr (abs_le.mp (Int.cast_le.mp hj'))
  simp only [Finset.mem_product, Finset.mem_univ, and_true]
  exact ⟨hint _ h1, hint _ h2⟩

/-- Distinct modes contribute at most the full mode count. -/
private lemma sum_fpWeightFB_le {M : ℕ} {ω0 c nr L : ℝ} (ωUV : ℝ) (hω0 : 0 < ω0) (hc : 0 < c)
    (hnr : 0 < nr) (hL : 0 < L) (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e) :
    ∑ k, fpWeightFB ω0 ωUV (planarFreq ω0 c nr L (e k).1) ≤
      modeCount ω0 c nr L (fpWeightFB ω0 ωUV) := by
  have hs := summable_fpWeightFB ωUV hω0 hc hnr hL
  have h := hs.sum_le_tsum (Finset.univ.map ⟨e, he⟩) fun n _ => fpWeightFB_nonneg _ _ _
  simpa [modeCount, Finset.sum_map] using h

/-- One mode: `v_k²/(M_C ω_k²)` is at most `N_TS B W_FB(ω_k)/N`. -/
private lemma coupling_sq_le {ω0 ωUV ω nr ρ ε0 m0 μ0 u u_max N n : ℝ} (hω0 : 0 < ω0)
    (hω : ω0 ≤ ω) (hUV : ω ≤ ωUV) (hnr : 0 < nr) (hρ : 0 < ρ) (hε : 0 < ε0) (hm0 : 0 < m0)
    (hN : 0 < N) (hn : 0 < n) (hu : |u| ≤ u_max) :
    (Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (u * (n * μ0))) ^ 2 / (n * m0 * ω ^ 2) ≤
      n * (μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)) *
        (fpWeightFB ω0 ωUV ω / N) := by
  have hωpos : 0 < ω := lt_of_lt_of_le hω0 hω
  have hu2 : u ^ 2 ≤ u_max ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hW : fpWeightFB ω0 ωUV ω = (ω0 / ω) ^ 2 := ite_eq_left ⟨hω, hUV⟩
  have hleft : (Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (u * (n * μ0))) ^ 2 / (n * m0 * ω ^ 2) =
      n * μ0 ^ 2 * ρ / (m0 * ε0 * nr ^ 2 * ω ^ 2 * N) * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hright : n * (μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)) * ((ω0 / ω) ^ 2 / N) =
      n * μ0 ^ 2 * ρ / (m0 * ε0 * nr ^ 2 * ω ^ 2 * N) * u_max ^ 2 := by
    field_simp
  rw [hW, hleft, hright]
  exact mul_le_mul_of_nonneg_left hu2 (by positivity)

/-- The Grote--Hynes propagator weight is at most `(l0² + l0 γ_max)/ω²`. -/
private lemma propagator_le {l0 γ γ_max ω : ℝ} (hl0 : 0 < l0) (hγ : 0 < γ) (hγ' : γ ≤ γ_max)
    (hω : 0 < ω) :
    (l0 ^ 2 + l0 * γ) / (l0 ^ 2 + l0 * γ + ω ^ 2) ≤ (l0 ^ 2 + l0 * γ_max) / ω ^ 2 := by
  have h1 : 0 < l0 * γ := mul_pos hl0 hγ
  have h2 : l0 * γ ≤ l0 * γ_max := mul_le_mul_of_nonneg_left hγ' hl0.le
  exact div_le_div₀ (by nlinarith [sq_nonneg l0]) (by linarith) (by positivity)
    (by nlinarith [sq_nonneg l0])

/-- **Proposition 3.4(i), Channels A and B.** Take any finite set of modes of one longitudinal
branch of the planar cavity, with lower edge `ω₀`, below a cutoff `ω_UV`, with
`λ_k² = ρ/(ε₀ n_r² N)`, `N = ρ L² L_z`, damping rates between `γ_min > 0` and `γ_max`, profiles
bounded by `u_max`, and a reacting unit of `N_TS` concerted dipoles. The mode-weighted right-hand
sides of the Grote--Hynes bound (14) and of the dissipation bound (16) are at most
`N_TS · C · M_eff[W_FB]/N`, with explicit constants that do not depend on `L`, on `M` or on `N_TS`.
-/
theorem planar_mode_bounds {M : ℕ} (ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max l0 ω_b : ℝ)
    (N_TS : ℕ) (hω0 : 0 < ω0) (hc : 0 < c) (hnr : 0 < nr) (hL : 0 < L) (hLz : 0 < Lz) (hρ : 0 < ρ)
    (hε : 0 < ε0) (hm0 : 0 < m0) (hγ : 0 < γ_min) (hγ' : γ_min ≤ γ_max) (hl0 : 0 < l0) (hωb : 0 < ω_b) (hTS : 0 < N_TS)
    (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e)
    (hUV : ∀ k, planarFreq ω0 c nr L (e k).1 ≤ ωUV) (γ uC : Fin M → ℝ)
    (hγk : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (hu : ∀ k, |uC k| ≤ u_max) :
    let ω : Fin M → ℝ := fun k => planarFreq ω0 c nr L (e k).1
    let N : ℝ := ρ * L ^ 2 * Lz
    let v : Fin M → ℝ := fun k => Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (uC k * (N_TS * μ0))
    let MC : ℝ := N_TS * m0
    let B : ℝ := μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)
    1 / MC * ∑ k, v k ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2)) ≤
        N_TS * (B * (l0 ^ 2 + l0 * γ_max)) * (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) ∧
      ∑ k, v k ^ 2 / (MC * ω k ^ 2) * (4 / 3 * ω_b * γ k + 28 / 15 * ω_b ^ 3 / γ k) ≤
        N_TS * (B * (4 / 3 * ω_b * γ_max + 28 / 15 * ω_b ^ 3 / γ_min)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) := by
  intro ω N v MC B
  have hn : (0 : ℝ) < N_TS := Nat.cast_pos.mpr hTS
  have hN : 0 < N := by positivity
  have hB : 0 ≤ B := by positivity
  have hγmax : 0 < γ_max := lt_of_lt_of_le hγ hγ'
  have hωk : ∀ k, ω0 ≤ ω k := fun k => le_planarFreq ω0 c nr L (e k).1
  have hωpos : ∀ k, 0 < ω k := fun k => lt_of_lt_of_le hω0 (hωk k)
  have hγpos : ∀ k, 0 < γ k := fun k => lt_of_lt_of_le hγ (hγk k).1
  have hv : ∀ k, v k ^ 2 / (MC * ω k ^ 2) ≤ N_TS * B * (fpWeightFB ω0 ωUV (ω k) / N) := fun k =>
    coupling_sq_le hω0 (hωk k) (hUV k) hnr hρ hε hm0 hN hn (hu k)
  have hsum := sum_fpWeightFB_le ωUV hω0 hc hnr hL e he
  -- a modewise bound with a common factor sums to the mode count
  have total : ∀ (f : Fin M → ℝ) (C : ℝ), 0 ≤ C →
      (∀ k, f k ≤ v k ^ 2 / (MC * ω k ^ 2) * C) →
      ∑ k, f k ≤ N_TS * (B * C) * (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) := by
    intro f C hC hf
    calc ∑ k, f k ≤ ∑ k, N_TS * (B * C) / N * fpWeightFB ω0 ωUV (ω k) :=
          Finset.sum_le_sum fun k _ => (hf k).trans
            ((mul_le_mul_of_nonneg_right (hv k) hC).trans_eq (by ring))
      _ = N_TS * (B * C) / N * ∑ k, fpWeightFB ω0 ωUV (ω k) := (Finset.mul_sum _ _ _).symm
      _ ≤ N_TS * (B * C) / N * modeCount ω0 c nr L (fpWeightFB ω0 ωUV) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  have hMC : 0 < MC := by positivity
  constructor
  · rw [Finset.mul_sum]
    refine total _ _ (by positivity) fun k => ?_
    have hp := propagator_le hl0 (hγpos k) (hγk k).2 (hωpos k)
    calc 1 / MC * (v k ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2)))
        ≤ 1 / MC * (v k ^ 2 * ((l0 ^ 2 + l0 * γ_max) / ω k ^ 2)) := by gcongr
      _ = _ := by
          have := (hωpos k).ne'
          field_simp
  · refine total _ _ (by positivity) fun k => ?_
    have h1 := (hγk k).1
    have h2 := (hγk k).2
    have h3 := hγpos k
    gcongr

/-- **Theorem 3.3(c), Eq. (17), for the mode count itself, over one longitudinal branch with lower
edge `ω₀`.** Let `W ≥ 0` be Riemann integrable on every bounded interval `[ω₀, Λ]`, and let `W ≤ W̄`
with a non-increasing `W̄` that has `∫_{ω₀}^∞ ω W̄(ω) dω < ∞`. Then `M_eff[W]/N` tends to
`n_r²/(π ρ L_z c²) ∫_{ω₀}^∞ ω W(ω) dω` as the mirror area grows (`I_pol = 1`). -/
theorem modeCount_tendsto (nr ρ Lz c ω0 : ℝ) (hnr : 0 < nr) (hρ : 0 < ρ) (hLz : 0 < Lz)
    (hc : 0 < c) (hω0 : 0 < ω0) (W Wbar : ℝ → ℝ)
    (hW : ∀ ω : ℝ, ω0 ≤ ω → 0 ≤ W ω ∧ W ω ≤ Wbar ω) (hWbar : AntitoneOn Wbar (Set.Ici ω0))
    (hint : IntegrableOn (fun ω : ℝ => ω * Wbar ω) (Set.Ioi ω0))
    (hRiem : ∀ Λ : ℝ, ω0 < Λ → IsRiemannIntegrableOn W ω0 Λ) :
    Tendsto (fun L : ℝ => modeCount ω0 c nr L W / (ρ * L ^ 2 * Lz)) atTop
      (nhds (fpModeDensityIntegral nr 1 ρ Lz c ω0 W)) := by
  refine (Proofs.thm_3_3c_lattice_sum_limit nr 1 ρ Lz c ω0 hnr zero_le_one hρ hLz hc hω0 W Wbar
    hW hWbar hint hRiem).congr fun L => ?_
  rw [modeCount_eq_two_mul]
  simp only [planarFreq]
  ring

end OpticalCavityChemistryParadox
