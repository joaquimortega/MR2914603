/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Residues

/-!
# Representation formulas (Section 4)

Lemma 14 and the remarks after it.  As in the paper, `f/g` is compared with the series
`G(z) = d_a/(z - a) + ∑_{λ ≠ a} d_λ (z - a)^n / ((λ - a)^n (z - λ))`: the difference `h` is a
polynomial of degree `< n`, and its coefficients are principal values.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-- Formula (10) with an arbitrary point `a ∈ Λ` in place of `0`: for `f ∈ F^∞_φ` and `z ∉ Λ`,
`f(z)/g(z) = c + d_a/(z - a) + p.v. ∑_{λ ≠ a} d_λ (1/(z - λ) + 1/(λ - a))`,
`c = laurentCoeff f g a 1`. -/
theorem hasPVSum_of_memFock_top {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {a : ℂ} (ha : a ∈ zeroSet g)
    {z : ℂ} (hz : g z ≠ 0) :
    HasPVSum (zeroSet g \ {a}) (fun l ↦ f l / deriv g l * (1 / (z - l) + 1 / (l - a)))
      (f z / g z - laurentCoeff f g a 1 - f a / (deriv g a * (z - a))) := by
  sorry

/-- The number `w₀` of Lemma 14(i): `w₀ = f'(0)/g'(0) - f(0) g''(0)/(2 g'(0)²)`.  The factor `f(0)`
and the square are missing in the paper. -/
def lemma14Const (f g : ℂ → ℂ) : ℂ :=
  deriv f 0 / deriv g 0 - f 0 * iteratedDeriv 2 g 0 / (2 * deriv g 0 ^ 2)

/-- `w₀ = lim_{z → 0} (d/dz)(z f(z)/g(z))`. -/
theorem tendsto_deriv_lemma14Const {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Tendsto (deriv fun z ↦ z * f z / g z) (𝓝[≠] 0) (𝓝 (lemma14Const f g)) := by
  sorry

/-- **Lemma 14(i)**, formula (10).  Let `0 ∈ Λ`.  If `f ∈ F^∞_φ` then, for `z ∉ Λ`,
`f(z) = g(z) [w₀ + f(0)/(g'(0) z) + p.v. ∑_{λ ≠ 0} (f(λ)/g'(λ)) (1/(z - λ) + 1/λ)]`. -/
theorem lemma14_i {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) (h0 : g 0 = 0) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) {z : ℂ}
    (hz : g z ≠ 0) :
    ∃ s : ℂ, HasPVSum (zeroSet g \ {0}) (fun l ↦ f l / deriv g l * (1 / (z - l) + 1 / l)) s ∧
      f z = g z * (lemma14Const f g + f 0 / (deriv g 0 * z) + s) := by
  sorry

/-- **Lemma 14(ii)**, formula (11).  If `f ∈ F^p_φ`, `1 ≤ p < ∞`, then, for `z ∉ Λ`,
`f(z) = g(z) p.v. ∑_λ f(λ)/(g'(λ)(z - λ))`. -/
theorem lemma14_ii {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) {z : ℂ} (hz : g z ≠ 0) :
    ∃ s : ℂ, HasPVSum (zeroSet g) (fun l ↦ f l / (deriv g l * (z - l))) s ∧ f z = g z * s := by
  sorry

/-- **Remark 1.** `f + C g ∈ F^∞_φ` for `f ∈ F^∞_φ`, and two functions of `F^∞_φ` that agree on `Λ`
differ by a multiple of `g`. -/
theorem remark1 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ ∞ f) :
    (∀ C : ℂ, MemFock φ μ ∞ (fun z ↦ f z + C * g z)) ∧
      ∀ f' : ℂ → ℂ, MemFock φ μ ∞ f' → (∀ l ∈ zeroSet g, f l = f' l) →
        ∃ C : ℂ, ∀ z, f z - f' z = C * g z := by
  sorry

/-- **Remark 2.** `Λ` is a set of uniqueness for `F^p_φ`, `1 ≤ p < ∞`. -/
theorem remark2 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {p : ℝ} (hp : 1 ≤ p) {f f' : ℂ → ℂ}
    (hf : MemFock φ μ (ENNReal.ofReal p) f) (hf' : MemFock φ μ (ENNReal.ofReal p) f')
    (h : ∀ l ∈ zeroSet g, f l = f' l) : f = f' := by
  sorry

/-- **Remark 3.** For `p = 1` the sum in (11) converges absolutely. -/
theorem remark3 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {g : ℂ → ℂ}
    (hg : IsMultiplier φ μ g) {f : ℂ → ℂ} (hf : MemFock φ μ 1 f) {z : ℂ} (hz : g z ≠ 0) :
    Summable (fun l : zeroSet g ↦ ‖f l / (deriv g l * (z - l))‖) ∧
      f z = g z * ∑' l : zeroSet g, f l / (deriv g l * (z - l)) := by
  sorry

end FockTraces
