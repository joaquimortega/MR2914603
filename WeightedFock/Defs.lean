/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import MarcoMassanedaOrtega.Defs
public import AnalysisToolkit.Complex.Wirtinger.Defs

/-!
# The distance `d_φ`

Definitions of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the
weighted Fock space*, J. Geom. Anal. **19** (2009), 890–910.

The weight is a pair `(φ, μ)` with `MMO.IsDoublingWeight φ μ`: `φ` is continuous and subharmonic on
`ℂ`, `Δφ = μ` in the sense of distributions (`Δ` is the standard Laplacian) and `μ` is a nonzero
doubling measure.  The radius `ρ(z)`, with `μ(D(z, ρ(z))) = 1`, is `AnalysisToolkit.massRadius μ z`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The restriction of `γ` to `[0, 1]` is a piecewise `C¹` curve: it is continuous, and it is of
class `C¹` on every closed subinterval whose interior avoids a finite set. -/
structure IsPiecewiseC1 (γ : ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  exists_finset : ∃ S : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Disjoint (Ioo a b) (S : Set ℝ) → ContDiffOn ℝ 1 γ (Icc a b)

/-- The length of the curve `γ : [0, 1] → ℂ` for the metric `ρ(z)⁻² dz ⊗ dz̄`. -/
def curveLength (μ : Measure ℂ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ / massRadius μ (γ t)

/-- The distance `d_φ(z, ζ)`: the infimum of the lengths, for the metric `ρ(z)⁻² dz ⊗ dz̄`, of the
piecewise `C¹` curves from `z` to `ζ`. -/
def phiDist (μ : Measure ℂ) (z ζ : ℂ) : ℝ :=
  sInf {l : ℝ | ∃ γ : ℝ → ℂ, IsPiecewiseC1 γ ∧ γ 0 = z ∧ γ 1 = ζ ∧ curveLength μ γ = l}

/-- A doubling weight is continuous. -/
theorem _root_.MMO.IsDoublingWeight.continuous {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : MMO.IsDoublingWeight φ μ) : Continuous φ :=
  continuousOn_univ.1 hφ.weight.continuousOn

end WeightedFock
