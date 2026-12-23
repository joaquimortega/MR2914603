/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Beurling
public import FockTraces.Muckenhoupt
public import FockTraces.Potentials

/-!
# The discrete Beurling–Ahlfors transform (Theorem 15)

The operator `B_{λ'}(d) = ∑_{λ ≠ λ'} d_λ/(λ' - λ)²` of (18) is bounded from `ℓ^p(ρ⁻¹)` to
`ℓ^p(ρ)` if `ρ^{p-2}` is an `A_p` weight.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- **Theorem 15.** Let `1 < p < ∞` and let `ρ^{p-2}` be an `A_p` weight.  For `d ∈ ℓ^p(ρ⁻¹)` the
sums (18) converge absolutely, and `d ↦ (B_{λ'}(d))_{λ'}` is bounded from `ℓ^p(ρ⁻¹)` to `ℓ^p(ρ)`.
For `p > 2` the paper assumes in addition that `t > 1/2`; this hypothesis is not needed. -/
theorem theorem15 {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) {p : ℝ} (hp : 1 < p)
    (hA : IsMuckenhoupt p fun z ↦ massRadius μ z ^ (p - 2)) :
    ∃ C : ℝ≥0, ∀ d : ℂ → ℂ, ∑' l : Λ, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) < ∞ →
      (∀ b ∈ Λ, Summable fun l : ↥(Λ \ {b}) ↦ ‖d l / (b - l) ^ 2‖) ∧
      ∑' b : Λ, ENNReal.ofReal
          ((massRadius μ b * ‖∑' l : ↥(Λ \ {(b : ℂ)}), d l / ((b : ℂ) - l) ^ 2‖) ^ p) ≤
        C * ∑' l : Λ, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p) := by
  sorry

end FockTraces
