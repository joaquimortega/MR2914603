/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Representation
public import FockTraces.Potentials

/-!
# Necessity (Section 6)

The conditions of Theorems 9–13 are necessary.  The representation formula is evaluated at the
points `λ' + δ ω^k ρ(λ')`, `ω = e^{2πi/N}`, and the powers are separated by linear combinations over
`k`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- Necessity for `1 ≤ p < ∞`, for every `N` for which Lemma 8 holds. -/
theorem transformSummable_of_hasTailBound {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (hN : HasTailBound μ (zeroSet g) p N) {f : ℂ → ℂ} (hf : MemFock φ μ (ENNReal.ofReal p) f)
    {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) : TransformSummable μ g (zeroSet g) p f n := by
  sorry

/-- Necessity of (iii) of Theorem 13, for every `n ≥ 2`. -/
theorem transformBounded_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {n : ℕ}
    (hn : 2 ≤ n) : TransformBounded μ g (zeroSet g) f n := by
  sorry

/-- Necessity of (ii) of Theorem 13. -/
theorem regularizedBounded_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) :
    RegularizedBounded g (zeroSet g) f := by
  sorry

end FockTraces
