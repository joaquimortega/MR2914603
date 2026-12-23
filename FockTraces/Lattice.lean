/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FockTraces.Defs
public import MarcoMassanedaOrtega.Doubling.Basic
public import MarcoMassanedaOrtega.Metric
public import WeightedFock.Metric

/-!
# The radius `ρ`, separated sequences and critical lattices (Section 2)

Lemma 3, the sums over `ρ`-separated sequences that are used in Lemma 8 and in Lemma 14, the
Euclidean form of the definition of a multiplier, and the cells
`Q_λ = {z : d_φ(z, Λ) = d_φ(z, λ)}`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace FockTraces

/-! ## The radius `ρ` -/

/-- **Lemma 3.** The inequality `ρ(z)/ρ(ζ) ≲ (|z - ζ|/ρ(ζ))^{1-t}`, `ζ ∉ D(z)`, holds for some
`t ∈ (0, 1)` that depends only on the doubling constant.  (The constant in the inequality may be
taken uniform too, see `MMO.lemma2`; `IsLemma3Exponent` does not record it.) -/
theorem exists_isLemma3Exponent (Cd : ℝ≥0) :
    ∃ t : ℝ, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → IsLemma3Exponent μ t := by
  sorry

/-- `ρ` is comparable at points at distance `≤ K ρ`. -/
theorem exists_massRadius_comparable {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (K : ℝ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ z ζ : ℂ, dist z ζ ≤ K * massRadius μ z →
      massRadius μ ζ ≤ A * massRadius μ z ∧ massRadius μ z ≤ A * massRadius μ ζ := by
  sorry

/-- Lemma 3 for `|z - ζ| ≥ δ ρ(z)`: `ρ(z) ≤ A ρ(ζ)^t |z - ζ|^{1-t}`. -/
theorem IsLemma3Exponent.exists_massRadius_le {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {t : ℝ} (ht : IsLemma3Exponent μ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z ζ : ℂ, δ * massRadius μ z ≤ dist z ζ →
      massRadius μ z ≤ A * (massRadius μ ζ ^ t * dist z ζ ^ (1 - t)) := by
  sorry

/-! ## Sums over separated sequences -/

/-- A `ρ`-separated sequence has finitely many points in every disc. -/
theorem finite_inter_closedBall {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) (a : ℂ) (R : ℝ) : (Λ ∩ closedBall a R).Finite := by
  sorry

/-- `∑_{λ ≠ λ'} ρ(λ)² / |λ - λ'|^{2+s} ≲ ρ(λ')^{-s}` for `s > 0`. -/
theorem exists_tsum_massRadius_sq_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0, ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 2 / dist (l : ℂ) b ^ (2 + s)) ≤
        C * ENNReal.ofReal (massRadius μ b ^ (-s)) := by
  sorry

/-- `∑_{λ ≠ λ'} ρ(λ)³ / |λ - λ'|³ ≲ 1`. -/
theorem exists_tsum_massRadius_cube_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) :
    ∃ C : ℝ≥0, ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l ^ 3 / dist (l : ℂ) b ^ 3) ≤ C := by
  sorry

/-- `∑_{λ ≠ λ'} ρ(λ) / |λ - λ'|^{N+1} ≲ ρ(λ')^{-N}` for `N > 1/t`. -/
theorem IsLemma3Exponent.exists_tsum_massRadius_le {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {t : ℝ} (ht : IsLemma3Exponent μ t) {Λ : Set ℂ}
    (hΛ : IsRhoSeparated μ Λ) {N : ℕ} (hN : 1 / t < N) :
    ∃ C : ℝ≥0, ∀ b ∈ Λ, ∑' l : ↥(Λ \ {b}),
      ENNReal.ofReal (massRadius μ l / dist (l : ℂ) b ^ (N + 1)) ≤
        C * ENNReal.ofReal ((massRadius μ b ^ N)⁻¹) := by
  sorry

/-- `∑_{λ ≠ a} ρ(λ) / |λ - a|^n < ∞` for `n` large (proof of Lemma 14: `n > 2 + 2η + β`). -/
theorem exists_summable_massRadius_div_pow {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {Λ : Set ℂ} (hΛ : IsRhoSeparated μ Λ) (a : ℂ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Summable fun l : ↥(Λ \ {a}) ↦ massRadius μ l / dist (l : ℂ) a ^ n := by
  sorry

/-- `∑_{λ ≠ 0} |λ|^{-α} < ∞` for `α > 2 + 2η`, with `η` as in (2) (Section 2.3). -/
theorem exists_summable_norm_rpow_neg {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) :
    ∃ η : ℝ, 0 < η ∧ ∀ Λ : Set ℂ, IsRhoSeparated μ Λ → ∀ α : ℝ, 2 + 2 * η < α →
      Summable fun l : ↥(Λ \ {0}) ↦ ‖(l : ℂ)‖ ^ (-α) := by
  sorry

/-! ## Multipliers in terms of the Euclidean distance -/

/-- The Euclidean constants of a multiplier, by Lemma 4: `g` is entire, its zeros are `ρ`-separated
with constant `δ`, every `z` is at distance `≤ R ρ(z)` from a zero, and
`|g(z)| ≃ e^{φ(z)} d(z, Z(g))/ρ(z)`. -/
structure MultiplierBounds (φ : ℂ → ℝ) (μ : Measure ℂ) (g : ℂ → ℂ) (C R δ : ℝ) : Prop where
  one_le : 1 ≤ C
  R_pos : 0 < R
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  separated : ∀ a ∈ zeroSet g, ∀ b ∈ zeroSet g, a ≠ b →
    δ * max (massRadius μ a) (massRadius μ b) ≤ dist a b
  dense : ∀ z, ∃ l ∈ zeroSet g, dist z l ≤ R * massRadius μ z
  le_norm : ∀ z, C⁻¹ * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) ≤ ‖g z‖
  norm_le : ∀ z, ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z))
  le_deriv : ∀ a ∈ zeroSet g, C⁻¹ * (Real.exp (φ a) / massRadius μ a) ≤ ‖deriv g a‖
  deriv_le : ∀ a ∈ zeroSet g, ‖deriv g a‖ ≤ C * (Real.exp (φ a) / massRadius μ a)

/-- A multiplier has Euclidean bounds, and `|g'(λ)| ≃ e^{φ(λ)}/ρ(λ)` at its zeros. -/
theorem IsMultiplier.exists_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) : ∃ C R δ : ℝ, MultiplierBounds φ μ g C R δ := by
  sorry

/-- The converse: the Euclidean form of Theorem 7 gives a multiplier. -/
theorem isMultiplier_of_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hsep : IsRhoSeparated μ (zeroSet g))
    (hdense : ∃ R : ℝ, ∀ z, ∃ l ∈ zeroSet g, dist z l ≤ R * massRadius μ z)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z,
      C⁻¹ * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (Real.exp (φ z) * (infDist z (zeroSet g) / massRadius μ z))) :
    IsMultiplier φ μ g := by
  sorry

/-! ## The cells `Q_λ` -/

/-- The cell `Q_λ = {z : d_φ(z, Λ) = d_φ(z, λ)}`. -/
def cell (μ : Measure ℂ) (Λ : Set ℂ) (b : ℂ) : Set ℂ := {z | phiInfDist μ z Λ = phiDist μ z b}

/-- The properties of the cells `Q_λ` of a multiplier (Section 2.3): they cover the plane, they are
closed, `D^{δ₁}(λ) ⊆ Q_λ ⊆ D^{R₁}(λ)`, the discs `D^{δ₁}(λ)` are pairwise disjoint, the estimate
(7) `∫_{Q_λ} ρ⁻² dm ≲ 1` holds, and `|λ - λ'| ≲ |z - λ|` for `z ∈ Q_{λ'}`, `λ ≠ λ'`. -/
theorem IsMultiplier.exists_cell_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} (hg : IsMultiplier φ μ g) :
    (⋃ b ∈ zeroSet g, cell μ (zeroSet g) b) = univ ∧
    (∀ b, IsClosed (cell μ (zeroSet g) b)) ∧
    ∃ δ₁ R₁ C : ℝ, 0 < δ₁ ∧ 0 < R₁ ∧ 0 < C ∧
      (zeroSet g).PairwiseDisjoint (fun b ↦ rhoBall μ b δ₁) ∧
      ∀ b ∈ zeroSet g,
        rhoBall μ b δ₁ ⊆ cell μ (zeroSet g) b ∧ cell μ (zeroSet g) b ⊆ rhoBall μ b R₁ ∧
        sigmaMeasure μ (cell μ (zeroSet g) b) ≤ ENNReal.ofReal C ∧
        ∀ z ∈ cell μ (zeroSet g) b, ∀ l ∈ zeroSet g, l ≠ b → dist l b ≤ C * dist z l := by
  sorry

end FockTraces
