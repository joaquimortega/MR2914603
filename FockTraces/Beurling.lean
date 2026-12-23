/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.CalderonZygmundWeighted
public import AnalysisToolkit.Complex.CauchyTransform

/-!
# The Beurling–Ahlfors transform (15)

The operator `T f(ζ) = lim_{ε → 0} ∫_{|z - ζ| ≥ ε} f(z)/(ζ - z)² dm(z)` on `L²(ℂ)`, and its bound on
`L^p(ω)`, `ω ∈ A_p`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The Beurling–Ahlfors transform (15) extends to a bounded operator on `L²(ℂ)`, which is a
Calderón–Zygmund operator with kernel `1/(ζ - z)²`. -/
theorem exists_beurlingOperator :
    ∃ (T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)) (C : ℝ≥0),
      TauCeti.HasStandardKernel T (fun x y ↦ 1 / (x - y) ^ 2) C 1 ∧
      ∀ (f : ℂ → ℂ) (hf : MemLp f 2 volume), ContDiff ℝ 1 f → HasCompactSupport f →
        ∀ᵐ ζ, HasBeurlingTransformAt f ζ (T (hf.toLp f) ζ) := by
  sorry

/-- The boundedness of (15) from `L^p(ω)` to `L^p(ω)` for `ω ∈ A_p`, `1 < p < ∞`, on `C¹` functions
with compact support, for which the limit exists at every point.  (These functions are dense, so
this is the bound for the operator on `L^p(ω)`, which is not constructed here.) -/
theorem exists_weighted_beurling_bound {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ} (hw : IsMuckenhoupt p w) :
    ∃ A : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∃ u : ℂ → ℂ, (∀ ζ, HasBeurlingTransformAt f ζ (u ζ)) ∧
        ∫⁻ z, ‖u z‖ₑ ^ p * ENNReal.ofReal (w z) ≤
          A * ∫⁻ z, ‖f z‖ₑ ^ p * ENNReal.ofReal (w z) := by
  sorry

end FockTraces
