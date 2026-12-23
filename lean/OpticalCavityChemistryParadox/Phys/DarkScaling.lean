-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Conditions
public import OpticalCavityChemistryParadox.Phys.ModeSums
public import OpticalCavityChemistryParadox.Phys.Dissipation
import OpticalCavityChemistryParadox.Proofs.FabryPerot
import OpticalCavityChemistryParadox.Proofs.MatrixDyson
import Mathlib

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators
open MeasureTheory Filter

/-! ### Truncated weights

All four weights of the paper have the form `f` on `[ω₀, ω_c]` and zero elsewhere, with `f`
continuous, nonnegative and non-increasing on `[ω₀, ∞)`. -/

/-- The weight `f` restricted to the band `[a, b]`. -/
private noncomputable def bandWeight (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then f x else 0

private theorem bandWeight_nonneg {a b : ℝ} {f : ℝ → ℝ} (hf0 : ∀ x, a ≤ x → 0 ≤ f x) (x : ℝ) :
    0 ≤ bandWeight a b f x := by
  unfold bandWeight
  split_ifs with h
  · exact hf0 x h.1
  · exact le_rfl

private theorem bandWeight_antitoneOn {a b : ℝ} {f : ℝ → ℝ} (hf0 : ∀ x, a ≤ x → 0 ≤ f x)
    (hf : AntitoneOn f (Set.Ici a)) : AntitoneOn (bandWeight a b f) (Set.Ici a) := by
  intro x hx y hy hxy
  by_cases hyb : y ≤ b
  · have h1 : bandWeight a b f y = f y := ite_eq_left ⟨hy, hyb⟩
    have h2 : bandWeight a b f x = f x := ite_eq_left ⟨hx, hxy.trans hyb⟩
    rw [h1, h2]
    exact hf hx hy hxy
  · have h1 : bandWeight a b f y = 0 := ite_eq_right fun h => hyb h.2
    rw [h1]
    exact bandWeight_nonneg hf0 x

private theorem integrableOn_mul_bandWeight {a b : ℝ} {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Ici a)) :
    IntegrableOn (fun x : ℝ => x * bandWeight a b f x) (Set.Ioi a) := by
  have hc : IntegrableOn (fun x : ℝ => x * f x) (Set.Icc a b) :=
    (continuousOn_id.mul (hfc.mono Set.Icc_subset_Ici_self)).integrableOn_compact isCompact_Icc
  have hi : Integrable ((Set.Icc a b).indicator fun x : ℝ => x * f x) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hc
  refine hi.integrableOn.congr (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ Set.Icc a b
  · have h1 : bandWeight a b f x = f x := ite_eq_left h
    simp only [Set.indicator_of_mem h, h1]
  · have h1 : bandWeight a b f x = 0 := ite_eq_right h
    simp only [Set.indicator_of_notMem h, h1, mul_zero]

/-- The clamp of `t` to `[0, 1]`. -/
private noncomputable def ramp (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

private theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := le_max_left _ _

private theorem ramp_le_one (t : ℝ) : ramp t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem ramp_of_nonpos {t : ℝ} (ht : t ≤ 0) : ramp t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)

private theorem ramp_of_one_le {t : ℝ} (ht : 1 ≤ t) : ramp t = 1 := by
  unfold ramp
  rw [min_eq_left ht, max_eq_right zero_le_one]

/-- The two ramps differ only within distance `δ` of the band edge. -/
private theorem ramp_gap_le {b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ramp (1 + (b - x) / δ) - ramp ((b - x) / δ) ≤
      (Set.Icc (b - δ) (b + δ)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ Set.Icc (b - δ) (b + δ)
  · rw [Set.indicator_of_mem h]
    linarith [ramp_le_one (1 + (b - x) / δ), ramp_nonneg ((b - x) / δ)]
  · rw [Set.indicator_of_notMem h]
    rcases lt_or_ge x (b - δ) with h1 | h1
    · have h2 : 1 ≤ (b - x) / δ := (one_le_div hδ).mpr (by linarith)
      rw [ramp_of_one_le h2, ramp_of_one_le (by linarith)]
      simp
    · have h3 : b + δ < x := by
        by_contra h4
        exact h ⟨h1, not_lt.mp h4⟩
      have h2 : (b - x) / δ ≤ -1 := by
        rw [div_le_iff₀ hδ]
        linarith
      rw [ramp_of_nonpos (by linarith : 1 + (b - x) / δ ≤ 0),
        ramp_of_nonpos (by linarith : (b - x) / δ ≤ 0)]
      simp

private theorem integral_edge_le {a Λ b δ : ℝ} (haΛ : a ≤ Λ) (hδ : 0 < δ) :
    ∫ x in a..Λ, (Set.Icc (b - δ) (b + δ)).indicator (fun _ => (1 : ℝ)) x ≤ 2 * δ := by
  have hi : Integrable ((Set.Icc (b - δ) (b + δ)).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (continuousOn_const.integrableOn_compact isCompact_Icc)
  rw [intervalIntegral.integral_of_le haΛ]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun x =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x)).trans ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by linarith)]
  linarith

private theorem isRiemannIntegrableOn_bandWeight {a b Λ : ℝ} {f : ℝ → ℝ} (haΛ : a < Λ)
    (hfc : ContinuousOn f (Set.Ici a)) (hf0 : ∀ x, a ≤ x → 0 ≤ f x)
    (hf : AntitoneOn f (Set.Ici a)) : IsRiemannIntegrableOn (bandWeight a b f) a Λ := by
  intro ε hε
  have hA : 0 ≤ f a := hf0 a le_rfl
  set δ : ℝ := ε / (2 * (f a + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hsub : Set.Icc a Λ ⊆ Set.Ici a := Set.Icc_subset_Ici_self
  have hlo : ContinuousOn (fun x => f x * ramp ((b - x) / δ)) (Set.Icc a Λ) :=
    (hfc.mono hsub).mul (continuous_ramp.comp (by fun_prop)).continuousOn
  have hhi : ContinuousOn (fun x => f x * ramp (1 + (b - x) / δ)) (Set.Icc a Λ) :=
    (hfc.mono hsub).mul (continuous_ramp.comp (by fun_prop)).continuousOn
  refine ⟨fun x => f x * ramp ((b - x) / δ), fun x => f x * ramp (1 + (b - x) / δ),
    hlo, hhi, fun x hx => ?_, ?_⟩
  · have hfx := hf0 x hx.1
    by_cases hxb : x ≤ b
    · have h1 : bandWeight a b f x = f x := ite_eq_left ⟨hx.1, hxb⟩
      have h2 : 0 ≤ (b - x) / δ := div_nonneg (by linarith) hδ.le
      rw [h1]
      refine ⟨mul_le_of_le_one_right hfx (ramp_le_one _), ?_⟩
      simp only [ramp_of_one_le (by linarith : 1 ≤ 1 + (b - x) / δ), mul_one, le_refl]
    · have h1 : bandWeight a b f x = 0 := ite_eq_right fun h => hxb h.2
      have h2 : (b - x) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp hxb]) hδ.le
      rw [h1]
      refine ⟨?_, mul_nonneg hfx (ramp_nonneg _)⟩
      simp only [ramp_of_nonpos h2, mul_zero, le_refl]
  · have hind : IntervalIntegrable ((Set.Icc (b - δ) (b + δ)).indicator fun _ => (1 : ℝ))
        volume a Λ :=
      ((integrable_indicator_iff measurableSet_Icc).mpr
        (continuousOn_const.integrableOn_compact isCompact_Icc)).intervalIntegrable
    have hgap : IntervalIntegrable
        (fun x => f x * ramp (1 + (b - x) / δ) - f x * ramp ((b - x) / δ)) volume a Λ :=
      (hhi.sub hlo).intervalIntegrable_of_Icc haΛ.le
    calc ∫ x in a..Λ, (f x * ramp (1 + (b - x) / δ) - f x * ramp ((b - x) / δ))
        ≤ ∫ x in a..Λ, f a * (Set.Icc (b - δ) (b + δ)).indicator (fun _ => (1 : ℝ)) x := by
          refine intervalIntegral.integral_mono_on haΛ.le hgap (hind.const_mul _) fun x hx => ?_
          rw [← mul_sub]
          exact (mul_le_mul_of_nonneg_left (ramp_gap_le hδ x) (hf0 x hx.1)).trans
            (mul_le_mul_of_nonneg_right (hf (Set.mem_Ici.mpr le_rfl) hx.1 hx.1)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) x))
      _ ≤ f a * (2 * δ) := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_edge_le haΛ.le hδ) hA
      _ < ε := by
          have h1 : f a * (2 * δ) = ε * (f a / (f a + 1)) := by
            rw [hδdef]
            field_simp
          rw [h1]
          exact mul_lt_of_lt_one_right hε ((div_lt_one (by linarith)).mpr (by linarith))

/-- The mode count of a truncated non-increasing weight tends to the continuum integral. -/
private theorem modeCount_bandWeight_tendsto {nr ρ Lz c ω0 b : ℝ} (hnr : 0 < nr) (hρ : 0 < ρ)
    (hLz : 0 < Lz) (hc : 0 < c) (hω0 : 0 < ω0) {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Ici ω0))
    (hf0 : ∀ x, ω0 ≤ x → 0 ≤ f x) (hf : AntitoneOn f (Set.Ici ω0)) :
    Tendsto (fun L : ℝ => modeCount ω0 c nr L (bandWeight ω0 b f) / (ρ * L ^ 2 * Lz)) atTop
      (nhds (fpModeDensityIntegral nr 1 ρ Lz c ω0 (bandWeight ω0 b f))) :=
  modeCount_tendsto nr ρ Lz c ω0 hnr hρ hLz hc hω0 _ (bandWeight ω0 b f)
    (fun x _ => ⟨bandWeight_nonneg hf0 x, le_rfl⟩) (bandWeight_antitoneOn hf0 hf)
    (integrableOn_mul_bandWeight hfc)
    fun _ hΛ => isRiemannIntegrableOn_bandWeight hΛ hfc hf0 hf

private theorem planarFreq_pos {ω0 c nr L : ℝ} (hω0 : 0 < ω0) (n : ℤ × ℤ) :
    0 < planarFreq ω0 c nr L n := by
  unfold planarFreq fpDispersion
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Theorem 3.3(c), Eqs. (18)--(20), as limits of the mode count.** One longitudinal branch is
counted, with lower edge `ω₀ = 2πc/λ_IR`. Let the side `L` of the planar cavity grow at fixed `ρ`
and `L_z`. Then `M_eff[W]/N` tends to the printed closed form for the resonant box (18), the
Lorentzian with cutoff (19), the full-band weight `(ω₀/ω)²` (20) and the Grote--Hynes weight
`a²/(ω²+a²)`, all with `I_pol = 1` and for cutoffs `ω_max` and `ω_UV` at or above `ω₀`. -/
theorem closed_form_limits (nr ρ Lz c lam_IR : ℝ) (hnr : 0 < nr) (hρ : 0 < ρ) (hLz : 0 < Lz)
    (hc : 0 < c) (hlam : 0 < lam_IR) :
    let ω0 : ℝ := 2 * Real.pi * c / lam_IR
    let A : ℝ := 4 * Real.pi * nr ^ 2 / (ρ * Lz * lam_IR ^ 2)
    let ratio : (ℝ → ℝ) → ℝ → ℝ := fun W L => modeCount ω0 c nr L W / (ρ * L ^ 2 * Lz)
    (∀ Δω : ℝ, 0 ≤ Δω → Tendsto (ratio (fpWeightBox ω0 Δω)) atTop
      (nhds (A * (Δω / ω0 + 1 / 2 * (Δω / ω0) ^ 2)))) ∧
    (∀ Γ ωmax : ℝ, 0 < Γ → ω0 ≤ ωmax → Tendsto (ratio (fpWeightLor ω0 Γ ωmax)) atTop
      (nhds (A * (Γ / ω0 * Real.arctan ((ωmax - ω0) / Γ) +
        Γ ^ 2 / (2 * ω0 ^ 2) * Real.log (1 + (ωmax - ω0) ^ 2 / Γ ^ 2))))) ∧
    (∀ ωUV : ℝ, ω0 ≤ ωUV → Tendsto (ratio (fpWeightFB ω0 ωUV)) atTop
      (nhds (A * Real.log (ωUV / ω0)))) ∧
    ∀ a ωUV : ℝ, 0 < a → ω0 ≤ ωUV → Tendsto (ratio (fpWeightGH ω0 a ωUV)) atTop
      (nhds (A / 2 * (a ^ 2 / ω0 ^ 2) * Real.log ((ωUV ^ 2 + a ^ 2) / (ω0 ^ 2 + a ^ 2)))) := by
  intro ω0 A ratio
  have hω0 : 0 < ω0 := by positivity
  have hI := Proofs.thm_3_3c_closed_form_integrals nr 1 ρ Lz c lam_IR hnr hρ hLz hc hlam
  dsimp only at hI
  obtain ⟨hbox, hlor, hfb, hgh⟩ := hI
  have hA : 4 * Real.pi * nr ^ 2 * 1 / (ρ * Lz * lam_IR ^ 2) = A := by
    simp only [A, mul_one]
  rw [hA] at hbox hlor hfb hgh
  refine ⟨fun Δω hΔ => ?_, fun Γ ωmax hΓ hle => ?_, fun ωUV hle => ?_, fun a ωUV ha hle => ?_⟩
  · have h := modeCount_bandWeight_tendsto (b := ω0 + Δω) (f := fun _ => (1 : ℝ)) hnr hρ hLz hc hω0
      continuousOn_const (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)
    rw [← hbox Δω hΔ]
    exact h
  · have h := modeCount_bandWeight_tendsto (b := ωmax)
      (f := fun x => Γ ^ 2 / ((x - ω0) ^ 2 + Γ ^ 2)) hnr hρ hLz hc hω0
      (Continuous.continuousOn (Continuous.div (by fun_prop) (by fun_prop)
        fun x => by positivity)) (fun x _ => by positivity) (fun x hx y _ hxy => by
        have h1 : 0 ≤ x - ω0 := sub_nonneg.mpr hx
        have h2 : (x - ω0) ^ 2 ≤ (y - ω0) ^ 2 := pow_le_pow_left₀ h1 (by linarith) 2
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    rw [← div_pow, ← hlor Γ ωmax hΓ hle]
    exact h
  · have h := modeCount_bandWeight_tendsto (b := ωUV)
      (f := fun x => (ω0 / x) ^ 2) hnr hρ hLz hc hω0
      ((continuousOn_const.div continuousOn_id fun x hx =>
        (hω0.trans_le hx).ne').pow 2) (fun x _ => by positivity) (fun x hx y _ hxy => by
        have h1 : 0 < x := hω0.trans_le hx
        have h2 : 0 < y := h1.trans_le hxy
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hω0.le h1 hxy) 2)
    rw [← hfb ωUV hle]
    exact h
  · have h := modeCount_bandWeight_tendsto (b := ωUV)
      (f := fun x => a ^ 2 / (x ^ 2 + a ^ 2)) hnr hρ hLz hc hω0
      (Continuous.continuousOn (Continuous.div (by fun_prop) (by fun_prop)
        fun x => by positivity)) (fun x _ => by positivity) (fun x hx y _ hxy => by
        have h1 : 0 ≤ x := hω0.le.trans hx
        have h2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1 hxy 2
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    rw [← hgh a ωUV ha hle]
    exact h

/-- **Proposition 3.4(i), Channels A and B, Grote--Hynes rates.** For any finite set of modes of one
longitudinal branch of the planar cavity, with lower edge `ω₀`, below the cutoff, with
`λ_k² = ρ/(ε₀ n_r² N)`, `N = ρ L² L_z`, damping rates between `γ_min > 0` and `γ_max`, a reacting
unit of `N_TS` concerted dipoles with a profile `|u_k(r_C)| ≤ u_max`, any passive spectators and any
passive matter bath, and given positive roots `l₀` and `l_GH` of the root equations without and with
the cavity, the relative reduction of the transmission coefficient is at most
`N_TS · C · M_eff[W_FB]/N` with `C = (1 + γ_max/l₀) μ₀² ρ u_max² / (m₀ ε₀ n_r² ω₀²)`. Here `l₀` is
the root of the bare problem without the cavity. So `C` is the same for every mirror area, every `M`
and every `N_TS` as long as these parameters are fixed. By `closed_form_limits` the last factor
tends to `η_FB(ω_UV)` as the mirror area grows, for `ω_UV ≥ ω₀`. Passive means here: `χ_j(λ) ≥ 0`
and non-increasing, and `λ K_mat(λ)` non-decreasing, for `λ > 0`. -/
theorem dark_grote_hynes_scaling {M J : ℕ}
    (ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max ω_ts l0 lGH : ℝ) (N_TS : ℕ)
    (hω0 : 0 < ω0) (hc : 0 < c) (hnr : 0 < nr) (hL : 0 < L) (hLz : 0 < Lz) (hρ : 0 < ρ)
    (hε : 0 < ε0) (hm0 : 0 < m0) (hγ : 0 < γ_min) (hγ' : γ_min ≤ γ_max) (hTS : 0 < N_TS)
    (hω_ts : 0 < ω_ts) (hl0 : 0 < l0) (hlGH : 0 < lGH)
    (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e)
    (hUV : ∀ k, planarFreq ω0 c nr L (e k).1 ≤ ωUV) (γ uC lam : Fin M → ℝ)
    (hγk : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (hu : ∀ k, |uC k| ≤ u_max)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ → ℝ) (hχ : ∀ j l, 0 < l → 0 ≤ χ j l)
    (hχ' : ∀ j l1 l2, 0 < l1 → l1 ≤ l2 → χ j l2 ≤ χ j l1) (K_mat : ℝ → ℝ)
    (hK : ∀ l1 l2, 0 < l1 → l1 ≤ l2 → l1 * K_mat l1 ≤ l2 * K_mat l2)
    (hroot0 : l0 ^ 2 + l0 * K_mat l0 = ω_ts ^ 2) :
    let ω : Fin M → ℝ := fun k => planarFreq ω0 c nr L (e k).1
    let N : ℝ := ρ * L ^ 2 * Lz
    let v : Fin M → ℝ := fun k => Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (uC k * (N_TS * μ0))
    let MC : ℝ := N_TS * m0
    let B : ℝ := μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)
    let κ0 := l0 / ω_ts
    let κGH := lGH / ω_ts
    lGH ^ 2 + lGH * K_mat lGH + lGH * matrixDysonKernelReal MC v (cavityDysonDiagReal ω γ lGH)
        (spectatorLambdaReal lam u fun j => χ j lGH) lGH = ω_ts ^ 2 →
      0 ≤ (κ0 - κGH) / κ0 ∧
        (κ0 - κGH) / κ0 ≤ N_TS * (B * (1 + γ_max / l0)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) := by
  intro ω N v MC B κ0 κGH hrootGH
  have hMC : 0 < MC := by positivity
  have hω : ∀ k, 0 < ω k := fun k => planarFreq_pos hω0 _
  have hγ0 : ∀ k, 0 < γ k := fun k => hγ.trans_le (hγk k).1
  obtain ⟨-, h0, h1, h2⟩ := (Proofs.thm_3_3a_global_grote_hynes MC ω_ts hMC hω_ts ω γ lam v hω hγ0
    u χ hχ hχ' K_mat l0 lGH hl0 hlGH hroot0 hrootGH).1 hK
  have hb := (planar_mode_bounds ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max l0 1 N_TS hω0 hc hnr
    hL hLz hρ hε hm0 hγ hγ' hl0 one_pos hTS e he hUV γ uC hγk hu).1
  refine ⟨h0, (h1.trans h2).trans ?_⟩
  have hl2 : 0 < l0 ^ 2 := by positivity
  calc (MC * l0 ^ 2)⁻¹ * ∑ k, v k ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2))
      = (l0 ^ 2)⁻¹ * (1 / MC *
          ∑ k, v k ^ 2 * ((l0 ^ 2 + l0 * γ k) / (l0 ^ 2 + l0 * γ k + ω k ^ 2))) := by
        rw [mul_inv, one_div]
        ring
    _ ≤ (l0 ^ 2)⁻¹ * (N_TS * (B * (l0 ^ 2 + l0 * γ_max)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hl2.le)
    _ = N_TS * (B * (1 + γ_max / l0)) * (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N) := by
        have h3 : (l0 ^ 2)⁻¹ * (l0 ^ 2 + l0 * γ_max) = 1 + γ_max / l0 := by
          field_simp
        rw [← h3]
        ring

/-- **Proposition 3.4(i), Channels A and B, bare-separatrix dissipation.** The same scaling for the
dissipation functional of Eq. (16), for modes, couplings and a reacting unit as there, damping rates
between `γ_min > 0` and `γ_max`, any passive spectators with measurable response, and a fixed
distance `q0` from the barrier top to either well, in the unit-mass coordinate. The wells are at
`±q0`, so their separation is `2 q0`. If this distance is fixed in the unscaled coordinate instead,
`q0²` carries another factor `N_TS`. -/
theorem dark_dissipation_scaling {M J : ℕ}
    (ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max q0 ω_b : ℝ) (N_TS : ℕ)
    (hω0 : 0 < ω0) (hc : 0 < c) (hnr : 0 < nr) (hL : 0 < L) (hLz : 0 < Lz) (hρ : 0 < ρ)
    (hε : 0 < ε0) (hm0 : 0 < m0) (hγ : 0 < γ_min) (hγ' : γ_min ≤ γ_max) (hTS : 0 < N_TS)
    (hωb : 0 < ω_b)
    (e : Fin M → (ℤ × ℤ) × Fin 2) (he : Function.Injective e)
    (hUV : ∀ k, planarFreq ω0 c nr L (e k).1 ≤ ωUV) (γ uC lam : Fin M → ℝ)
    (hγk : ∀ k, γ_min ≤ γ k ∧ γ k ≤ γ_max) (hu : ∀ k, |uC k| ≤ u_max)
    (u : Fin M → Fin J → ℝ) (χ : Fin J → ℝ → ℂ) (hχ : ∀ j, Measurable (χ j))
    (hpassive : ∀ j w, 0 < w → 0 ≤ w * (χ j w).im) :
    let ω : Fin M → ℝ := fun k => planarFreq ω0 c nr L (e k).1
    let N : ℝ := ρ * L ^ 2 * Lz
    let v : Fin M → ℝ := fun k => Real.sqrt (ρ / (ε0 * nr ^ 2 * N)) * (uC k * (N_TS * μ0))
    let B : ℝ := μ0 ^ 2 * ρ * u_max ^ 2 / (m0 * ε0 * nr ^ 2 * ω0 ^ 2)
    0 ≤ separatrixDissipation q0 ω_b (N_TS * m0) ω γ lam v u χ ∧
      separatrixDissipation q0 ω_b (N_TS * m0) ω γ lam v u χ ≤
        q0 ^ 2 * (N_TS * (B * (4 / 3 * ω_b * γ_max + 28 / 15 * ω_b ^ 3 / γ_min)) *
          (modeCount ω0 c nr L (fpWeightFB ω0 ωUV) / N)) := by
  intro ω N v B
  have hMC : 0 < (N_TS : ℝ) * m0 := by positivity
  have hω : ∀ k, 0 < ω k := fun k => planarFreq_pos hω0 _
  have hγ0 : ∀ k, 0 < γ k := fun k => hγ.trans_le (hγk k).1
  obtain ⟨-, h0, h1⟩ := separatrix_dissipation_bound q0 ω_b (N_TS * m0) hωb hMC ω γ lam v hω hγ0
    u χ hχ hpassive
  have hb := (planar_mode_bounds ω0 c nr L Lz ρ ε0 ωUV m0 μ0 u_max γ_min γ_max 1 ω_b N_TS hω0 hc hnr
    hL hLz hρ hε hm0 hγ hγ' one_pos hωb hTS e he hUV γ uC hγk hu).2
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg q0))⟩

end OpticalCavityChemistryParadox
