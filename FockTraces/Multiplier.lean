/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Lattice
public import MarcoMassanedaOrtega.MultiplierExistence

/-!
# Existence of multipliers (Theorem 7)

Theorem 7 is Theorem 17 of N. Marco, X. Massaneda and J. Ortega-Cerdà, *Interpolating and sampling
sequences for entire functions*, Geom. Funct. Anal. **13** (2003), 862–914.  It is taken in the
Euclidean form of the vendored `MMO.theorem17` and translated into `IsMultiplier` by
`isMultiplier_of_bounds`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- **Theorem 7.** Every doubling weight has a multiplier; one of its zeros can be prescribed. -/
theorem theorem7 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (z₀ : ℂ) :
    ∃ g : ℂ → ℂ, IsMultiplier φ μ g ∧ g z₀ = 0 := by
  obtain ⟨g, R, C, hd, hz₀, hC, hsep, hdense, hgrowth⟩ := theorem17 φ μ hφ z₀
  refine ⟨g, isMultiplier_of_bounds hφ hd hsep ⟨R, hdense⟩ ⟨C, hC, hgrowth⟩, hz₀⟩

end FockTraces
