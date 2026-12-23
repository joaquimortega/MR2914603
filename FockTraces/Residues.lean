/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Estimates
public import AnalysisToolkit.Complex.CauchyTransform
public import MarcoMassanedaOrtega.Regularization

/-!
# Principal values by residues (proof of Lemma 14 and (24))

For `f ∈ F^∞_φ` and `a ∈ Λ`, `p.v. ∑_{λ ≠ a} d_λ/(λ - a)^n`, `d_λ = f(λ)/g'(λ)`, is minus the
residue at `a` of `f(w)/(g(w)(w - a)^n)`.  The paper integrates over a contour `γ(R)` close to the
circle of radius `R` that avoids small discs around the points of `Λ`.  Here the contour is replaced
by a cutoff function whose gradient is of size `1/ρ` on a layer of width `ρ` around the circle.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The residue at `a` of `f(w)/(g(w)(w - a)^n)`, for a simple zero `a` of `g`:
`(1/n!) (d/dw)^n ((w - a) f(w)/g(w))` at `w = a`. -/
def laurentCoeff (f g : ℂ → ℂ) (a : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun w ↦ f w / dslope g a w) a / (n.factorial : ℂ)

/-- The principal value for `n ≥ 2` and `f ∈ F^∞_φ`. -/
theorem hasPVSum_div_pow {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {a : ℂ} (ha : a ∈ zeroSet g)
    {n : ℕ} (hn : 2 ≤ n) :
    HasPVSum (zeroSet g \ {a}) (fun l ↦ f l / (deriv g l * (l - a) ^ n))
      (-laurentCoeff f g a n) := by
  sorry

/-- The principal value for `n ≥ 1` if `|f| e^{-φ} → 0` at infinity, in particular for
`f ∈ F^p_φ`, `p < ∞`. -/
theorem hasPVSum_div_pow_of_tendsto {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : Tendsto (fun z ↦ ‖f z‖ * Real.exp (-φ z)) (cocompact ℂ) (𝓝 0)) {a : ℂ}
    (ha : a ∈ zeroSet g) {n : ℕ} (hn : 1 ≤ n) :
    HasPVSum (zeroSet g \ {a}) (fun l ↦ f l / (deriv g l * (l - a) ^ n))
      (-laurentCoeff f g a n) := by
  sorry

end FockTraces
