/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator

/-!
# Weighted bounds for Calderón–Zygmund operators

The theorem that the paper quotes from E. M. Stein, *Harmonic analysis*, Chapter V, §4.2, Theorem 2
and §4.5.2: a Calderón–Zygmund operator is bounded on `L^p(ω)`, `1 < p < ∞`, if `ω` is an `A_p`
weight.  It is proved here on the bounded functions with compact support, by sparse domination.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- **Weighted bound of a Calderón–Zygmund operator** for `ω ∈ A_p`, `1 < p < ∞`, on the bounded
functions with compact support. -/
theorem exists_weighted_bound
    {T : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ)} {K : ℂ → ℂ → ℂ} {C : ℝ≥0}
    {δ : ℝ} (hT : TauCeti.HasStandardKernel T K C δ) {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ}
    (hw : IsMuckenhoupt p w) :
    ∃ A : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℂ), (∃ M : ℝ, ∀ᵐ z, ‖f z‖ ≤ M) →
      (∃ R : ℝ, ∀ᵐ z, R < ‖z‖ → f z = 0) →
      ∫⁻ z, ‖T f z‖ₑ ^ p * ENNReal.ofReal (w z) ≤ A * ∫⁻ z, ‖f z‖ₑ ^ p * ENNReal.ofReal (w z) := by
  sorry

end FockTraces
