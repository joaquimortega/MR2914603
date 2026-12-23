/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Estimates
public import FockTraces.Potentials

/-!
# Sufficiency (Section 6)

The conditions of Theorems 9–13 are sufficient: the function
`f(z) = g(z) p.v. ∑_λ c_λ/(g'(λ)(z - λ))` is entire, takes the values `c` on `Λ`, and is in
`F^p_φ`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- Sufficiency for `1 ≤ p < ∞`, for every `N ≥ 1` for which Lemma 8 holds. -/
theorem exists_memFock_of_transformSummable {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : HasTailBound μ (zeroSet g) p N) {c : ℂ → ℂ}
    (hc : seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞)
    (hS : ∀ n : ℕ, 1 ≤ n → n ≤ N → TransformSummable μ g (zeroSet g) p c n) :
    ∃ f, MemFock φ μ (ENNReal.ofReal p) f ∧ ∀ l ∈ zeroSet g, f l = c l := by
  sorry

/-- Sufficiency in Theorem 13 (its proof is omitted in the paper). -/
theorem exists_memFock_top_of_transformBounded {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {t : ℝ}
    (ht : IsLemma3Exponent μ t) {N : ℕ} (hN : 1 / t < N) {c : ℂ → ℂ}
    (hc : seqNorm φ ∞ (zeroSet g) c < ∞) (hreg : RegularizedBounded g (zeroSet g) c)
    (hS : ∀ n : ℕ, 2 ≤ n → n ≤ N → TransformBounded μ g (zeroSet g) c n) :
    ∃ f, MemFock φ μ ∞ f ∧ ∀ l ∈ zeroSet g, f l = c l := by
  sorry

end FockTraces
