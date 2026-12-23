/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Lattice

/-!
# Functions of `F^p_φ` on a critical lattice (Section 2)

The inequalities (4), (5) and (6), and the decay of `|f| e^{-φ}`.  In terms of
`d_λ = c_λ/g'(λ)`, condition (a) says `(d_λ/ρ(λ))_λ ∈ ℓ^p`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- Condition (a) in terms of `d_λ = c_λ/g'(λ)`, `1 ≤ p < ∞` (this is how (6) follows from (4)). -/
theorem seqNorm_lt_top_iff {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) (c : ℂ → ℂ) :
    seqNorm φ (ENNReal.ofReal p) (zeroSet g) c < ∞ ↔
      ∑' l : zeroSet g, ENNReal.ofReal ((‖c l / deriv g l‖ / massRadius μ l) ^ p) < ∞ := by
  sorry

/-- Condition (i) of Theorem 13 in terms of `d_λ = c_λ/g'(λ)`. -/
theorem seqNorm_top_lt_top_iff {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (c : ℂ → ℂ) :
    seqNorm φ ∞ (zeroSet g) c < ∞ ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ l ∈ zeroSet g, ‖c l / deriv g l‖ ≤ M * massRadius μ l := by
  sorry

/-- The inequality (4): the restriction to a `ρ`-separated sequence of `f ∈ F^p_φ`, `1 ≤ p ≤ ∞`. -/
theorem seqNorm_lt_top_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {f : ℂ → ℂ}
    (hf : MemFock φ μ p f) : seqNorm φ p Λ f < ∞ := by
  sorry

/-- `|f(z)| e^{-φ(z)} → 0` as `|z| → ∞` for `f ∈ F^p_φ`, `1 ≤ p < ∞`. -/
theorem tendsto_norm_mul_exp_cocompact {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemFock φ μ (ENNReal.ofReal p) f) :
    Tendsto (fun z ↦ ‖f z‖ * Real.exp (-φ z)) (cocompact ℂ) (𝓝 0) := by
  sorry

/-- `F^p_φ ⊆ F^∞_φ`. -/
theorem memFock_top_of_memFock {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : MemFock φ μ p f) : MemFock φ μ ∞ f := by
  sorry

/-- The estimate (5): `∑ |f(z_n)/g(z_n)|^p < ∞` for `f ∈ F^p_φ`, `1 ≤ p < ∞`, and a `ρ`-separated
sequence `(z_n)` with `d_φ(z_n, Λ) ≥ c > 0`. -/
theorem tsum_quotient_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) {S : Set ℂ} (hS : IsRhoSeparated μ S) {c : ℝ}
    (hc : 0 < c) (hSc : ∀ z ∈ S, c ≤ phiInfDist μ z (zeroSet g)) {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) :
    ∑' z : S, ENNReal.ofReal (‖f z / g z‖ ^ p) < ∞ := by
  sorry

/-- The estimate (5) for points `z_λ` with `|z_λ - λ| = δ ρ(λ)`, `δ` small, `1 ≤ p < ∞`, and the
corresponding bound for `p = ∞`. -/
theorem exists_tsum_quotient_lt_top {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₂ → ∀ Z : ℂ → ℂ,
      (∀ b ∈ zeroSet g, dist (Z b) b = δ * massRadius μ b) →
      (∀ b ∈ zeroSet g, Z b ∉ zeroSet g ∧
        ∀ l ∈ zeroSet g, l ≠ b → dist l b ≤ 2 * dist (Z b) l) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ f, MemFock φ μ (ENNReal.ofReal p) f →
        ∑' b : zeroSet g, ENNReal.ofReal (‖f (Z b) / g (Z b)‖ ^ p) < ∞) ∧
      ∀ f, MemFock φ μ ∞ f → ∃ M : ℝ, ∀ b ∈ zeroSet g, ‖f (Z b) / g (Z b)‖ ≤ M := by
  sorry

end FockTraces
