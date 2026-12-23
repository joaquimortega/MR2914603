/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Lattice

/-!
# Discrete potentials (Section 2.4)

Lemma 8.  Its conclusion is `HasTailBound μ Λ p N`; this is what the proofs of the necessity and of
the sufficiency use.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- The conclusion of Lemma 8: `d ↦ (ρ(λ')^N ∑_{λ ≠ λ'} |d_λ| / |λ' - λ|^{N+1})_{λ'}` is bounded from
`ℓ^p(ρ⁻¹)` to `ℓ^p`, `p < ∞`. -/
def HasTailBound (μ : Measure ℂ) (Λ : Set ℂ) (p : ℝ) (N : ℕ) : Prop :=
  ∃ C : ℝ≥0, ∀ d : ℂ → ℂ,
    ∑' b : Λ, (ENNReal.ofReal (massRadius μ b ^ N) *
      ∑' l : ↥(Λ \ {(b : ℂ)}), ENNReal.ofReal (‖d l‖ / dist (b : ℂ) l ^ (N + 1))) ^ p ≤
    C * ∑' l : Λ, ENNReal.ofReal ((‖d l‖ / massRadius μ l) ^ p)

/-- **Lemma 8(i).** Let `Λ` be `ρ`-separated and `1 ≤ p ≤ 2`.  If `d ∈ ℓ^p(ρ⁻¹)`, then
`(∑_{λ ≠ λ'} d_λ / |λ' - λ|³)_{λ'} ∈ ℓ^p(ρ²)`. -/
theorem lemma8_i {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) : HasTailBound μ Λ p 2 := by
  sorry

/-- **Lemma 8(ii)**, `1 ≤ p < ∞`.  Let `Λ` be `ρ`-separated and let `N > 1/t`.  If
`d ∈ ℓ^p(ρ⁻¹)`, then `(∑_{λ ≠ λ'} d_λ / |λ' - λ|^{N+1})_{λ'} ∈ ℓ^p(ρ^N)`. -/
theorem lemma8_ii {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {t : ℝ}
    (ht : IsLemma3Exponent μ t) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (hN : 1 / t < N) : HasTailBound μ Λ p N := by
  sorry

/-- **Lemma 8(ii)**, `p = ∞`. -/
theorem lemma8_ii_top {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) {t : ℝ}
    (ht : IsLemma3Exponent μ t) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {N : ℕ} (hN : 1 / t < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℂ → ℂ) (M : ℝ), (∀ l ∈ Λ, ‖d l‖ ≤ M * massRadius μ l) → ∀ b ∈ Λ,
      Summable (fun l : ↥(Λ \ {b}) ↦ ‖d l‖ / dist b l ^ (N + 1)) ∧
        massRadius μ b ^ N * ∑' l : ↥(Λ \ {b}), ‖d l‖ / dist b l ^ (N + 1) ≤ C * M := by
  sorry

end FockTraces
