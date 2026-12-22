-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OpticalCavityChemistryParadox.Defs.Loops

@[expose] public section

namespace OpticalCavityChemistryParadox

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ## Explicit baths in continuous imaginary time, Theorem 3.1(b)

The free path measure of the bath oscillators, and the cavity--bath coupling of Eq. (1) along a pair
of paths. -/

namespace PFSystem

variable (S : PFSystem)

/-- The same system without damping. -/
abbrev undamped : PFSystem := { S with γhat := fun _ _ => 0 }

variable (β hbar : ℝ) [Fact (0 < β * hbar)] (bath : Fin S.M → CavityBathMode)

/-- A realization of the free path measure of the explicit bath oscillators by random
square-integrable closed paths `y_{k,α}(τ)`. As in `CavityLoops`, the laws are those of the smeared
coordinates `∫ y_{k,α} f` with continuous `f`. For a physical bath and `β > 0`, each of them is a
centered Gaussian with variance `∑_n |f^{(n)}|² / (β m_α (ν_n² + ω_α²))`, and those of different
oscillators are independent. Values on a null set of times are not constrained. -/
structure BathLoops where
  /-- Sample space. -/
  Ω : Type
  /-- Its σ-algebra. -/
  mΩ : MeasurableSpace Ω
  /-- The normalized free bath path measure. -/
  law : @Measure Ω mΩ
  /-- It is a probability measure. -/
  prob : @IsProbabilityMeasure Ω mΩ law
  /-- The path `τ ↦ y_{k,α}(τ)`. -/
  path : (k : Fin S.M) → Fin (bath k).B → Ω → AddCircle (β * hbar) → ℝ
  measurable_path : ∀ k a, @Measurable (Ω × AddCircle (β * hbar)) ℝ
    (@Prod.instMeasurableSpace _ _ mΩ _) _ fun z => path k a z.1 z.2
  memLp_path : ∀ k a w, MemLp (path k a w) 2 AddCircle.haarAddCircle
  /-- Every smeared coordinate is a centered Gaussian with the free oscillator covariance. -/
  gaussian : ∀ (k : Fin S.M) (a : Fin (bath k).B) (f : C(AddCircle (β * hbar), ℝ)),
    @Measure.map Ω ℝ mΩ _ (fun w => ∫ t, path k a w t * f t ∂AddCircle.haarAddCircle) law =
      gaussianReal 0 (Real.toNNReal (∑' n : ℤ, ‖matsubaraCoeff f n‖ ^ 2 /
        (β * ((bath k).m a * (matsubaraFreq β hbar n ^ 2 + (bath k).ω a ^ 2)))))
  /-- The smeared coordinates of different bath oscillators are independent. -/
  indep : ∀ f : ((k : Fin S.M) × Fin (bath k).B) → C(AddCircle (β * hbar), ℝ),
    @iIndepFun Ω ((k : Fin S.M) × Fin (bath k).B) mΩ (fun _ => ℝ) (fun _ => inferInstance)
      (fun p w => ∫ t, path p.1 p.2 w t * f p t ∂AddCircle.haarAddCircle) law

attribute [instance] BathLoops.mΩ BathLoops.prob

variable {S β hbar bath}

/-- Exponent of the cavity--bath coupling of Eq. (1) along a pair of paths, with the static
counterterm. It is the difference between the bath potential
`m_α ω_α²/2 (y_α - c_α/(m_α ω_α²) q_k)²` and the free one `m_α ω_α²/2 y_α²`, integrated over
imaginary time and divided by `ħ`. -/
noncomputable def bathCouplingExponent (Q₀ : S.undamped.CavityLoops β hbar)
    (Y : S.BathLoops β hbar bath) (z : Q₀.Ω × Y.Ω) : ℝ :=
  β * ∑ k : Fin S.M, ∑ a : Fin (bath k).B, ∫ t,
    ((1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 *
        (Y.path k a z.2 t -
          (bath k).c a / ((bath k).m a * (bath k).ω a ^ 2) * Q₀.path k z.1 t) ^ 2 -
      (1 / 2 : ℝ) * (bath k).m a * (bath k).ω a ^ 2 * Y.path k a z.2 t ^ 2) ∂AddCircle.haarAddCircle

/-- Exponent of the light--matter coupling along a matter loop and a loop of the undamped cavity. It
is `couplingExponent` with the undamped cavity path in place of the damped one. -/
noncomputable def undampedCouplingExponent (X : S.MatterLoops β hbar)
    (Q₀ : S.undamped.CavityLoops β hbar) (z : X.Ω × Q₀.Ω) : ℝ :=
  β * ∑ k : Fin S.M, ∫ t,
    (S.ω k ^ 2 / 2 * (Q₀.path k z.2 t + S.lam k / S.ω k * X.dipPath k z.1 t) ^ 2 -
      S.ω k ^ 2 / 2 * Q₀.path k z.2 t ^ 2) ∂AddCircle.haarAddCircle

end PFSystem

end OpticalCavityChemistryParadox
